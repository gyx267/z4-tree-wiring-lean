import Lean.Replay
import Lean.Util.CollectAxioms
import Lean.Util.Path

/- This external verifier never imports the candidate modules into its base environment.
   The .olean inputs are rebuilt from source by the accompanying Python driver. -/
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let ns := args.toArray.map String.toName
  if ns.isEmpty then throw <| IO.userError "Supply at least one project module"
  let mut deps : Array Import := #[]
  let mut modules : Array (Name × ModuleData) := #[]
  for n in ns do
    let (md, _) ← readModuleData (← findOLean n)
    modules := modules.push (n, md)
    for imp in md.imports do
      if !ns.contains imp.module && !deps.any (fun d => d.module == imp.module) then
        deps := deps.push imp
  let mut env ← importModules deps {} 0
  for n in ns do
    if (env.getModuleIdx? n).isSome then throw <| IO.userError s!"unexpected import: {n}"
  IO.println s!"BASE imports={env.header.moduleNames.size}; direct={deps}; trust={env.header.trustLevel}"
  let allowed : Array Name := #["propext".toName, "Classical.choice".toName, "Quot.sound".toName]
  let mut all : CollectAxioms.State := {}
  let mut total := 0
  let mut numTheorems := 0
  for (n, md) in modules do
    let mut cs : Std.HashMap Name ConstantInfo := {}
    let mut copies := 0
    for ci in md.constants do
      if ci.isUnsafe || ci.isPartial then
        let key := ci.name.toString
        unless (ci.isUnsafe && (key.endsWith "._cstage1" || key.endsWith "._cstage2")) ||
               (ci.isPartial && key.endsWith "._unsafe_rec") do
          throw <| IO.userError s!"unexpected unsafe/partial: {ci.name}"
        IO.println s!"SKIP-COMPILER-SYMBOL\t{n}\t{key}"
        continue
      if ci matches .axiomInfo _ then throw <| IO.userError s!"project axiom: {ci.name}"
      if ci matches .quotInfo _ then throw <| IO.userError s!"project quotient primitive: {ci.name}"
      if cs.contains ci.name then throw <| IO.userError s!"duplicate inside module: {ci.name}"
      if let some old := env.find? ci.name then
        -- Imported modules may independently generate the same equation theorem.
        -- Unlike Lean's importer, insist even on identical proof expressions.
        match ci, old with
        | .thmInfo a, .thmInfo b =>
          unless a.type == b.type && a.value == b.value && a.levelParams == b.levelParams && a.all == b.all do
            throw <| IO.userError s!"nonidentical theorem: {ci.name}"
          IO.println s!"DUPLICATE-IDENTICAL\t{n}\t{ci.name}"
          copies := copies + 1
          continue
        | _, _ => throw <| IO.userError s!"unexpected duplicate: {ci.name}"
      cs := cs.insert ci.name ci
    env ← env.replay cs
    for ci in md.constants do
      if !cs.contains ci.name then continue
      let some reposted := env.find? ci.name | throw <| IO.userError s!"missing: {ci.name}"
      unless reposted.type == ci.type do throw <| IO.userError s!"changed type: {ci.name}"
      all := (((CollectAxioms.collect ci.name).run env).run all).2
      let direct := ci.getUsedConstantsAsSet.toList
      let kind := if ci matches .thmInfo _ then "theorem" else "declaration"
      if ci matches .thmInfo _ then numTheorems := numTheorems + 1
      IO.println s!"DECL\t{n}\t{kind}\t{ci.name}\t{direct}"
    total := total + cs.size
    IO.println s!"REPLAY {n} declarations={cs.size} compilerSymbolsSkipped={md.constants.size - cs.size - copies} identicalDuplicates={copies}"
  for ax in all.axioms do
    unless allowed.contains ax do throw <| IO.userError s!"unapproved axiom: {ax}"
  if numTheorems == 0 then throw <| IO.userError "no project theorem"
  IO.println s!"VERIFIED modules={ns.size} declarations={total} theoremDeclarations={numTheorems} axioms={all.axioms.qsort Name.lt}"

