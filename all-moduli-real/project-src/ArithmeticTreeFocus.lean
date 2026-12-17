import ArithmeticCanonicalRoutedLower
namespace ArithmeticAssembly.Recursive
open AddressTree (Address)
open ArithmeticWire (Residue4)

/- A selected vertex/subtree of the actual recursive shape. -/
mutual
inductive NodeFocus : {d m : Nat} → Shape d → Shape m → Type where
  | same (s : Shape d) : NodeFocus s s
  | down {ds m loc} {ss : Shapes ds} {sub : Shape m} :
      ForestFocus ss sub → NodeFocus (.mk loc ss) sub
inductive ForestFocus : {ds : List Nat} → {m : Nat} → Shapes ds → Shape m → Type where
  | head {d ds m} {s : Shape d} {ss : Shapes ds} {sub : Shape m} :
      NodeFocus s sub → ForestFocus (.cons s ss) sub
  | tail {d ds m} {s : Shape d} {ss : Shapes ds} {sub : Shape m} :
      ForestFocus ss sub → ForestFocus (.cons s ss) sub
end

mutual
def nodeFocusAddress : NodeFocus s sub → Address → Address
  | .same _, base => base
  | .down F, base => forestFocusAddress F base 0
def forestFocusAddress : ForestFocus ss sub → Address → Nat → Address
  | .head F, base, k => nodeFocusAddress F (base++[k])
  | .tail F, base, k => forestFocusAddress F base (k+1)
end

mutual
theorem locateNode :
    ∀ {d} (s : Shape d) (base e : Address), e ∈ nodeAddresses s base →
    ∃ m, ∃ sub : Shape m, ∃ f : NodeFocus s sub, nodeFocusAddress f base = e
  | _, .mk loc ss, base, e, h => by
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨_,_,.same _,rfl⟩
    · obtain ⟨m,sub,f,hf⟩ := locateForest ss base 0 e h
      exact ⟨m,sub,.down f,hf⟩
theorem locateForest :
    ∀ {ds} (ss : Shapes ds) (base : Address) (k : Nat) (e : Address),
      e ∈ forestAddresses ss base k →
      ∃ m, ∃ sub : Shape m, ∃ f : ForestFocus ss sub, forestFocusAddress f base k = e
  | _, .nil, _, _, _, h => False.elim (List.not_mem_nil h)
  | _, .cons s ss, base, k, e, h => by
    rcases List.mem_append.mp h with hl|hr
    · obtain ⟨m,sub,f,hf⟩ := locateNode s (base++[k]) e hl
      exact ⟨m,sub,.head f,hf⟩
    · obtain ⟨m,sub,f,hf⟩ := locateForest ss base (k+1) e hr
      exact ⟨m,sub,.tail f,hf⟩
end

mutual
def NodeCtx : NodeFocus s sub → Type
  | .same _ => Unit
  | @NodeFocus.down _ _ loc _ _ F => Fin loc × ForestCtx F
def ForestCtx : ForestFocus ss sub → Type
  | @ForestFocus.head _ ds _ _ _ _ F => NodeCtx F × Coords ds
  | @ForestFocus.tail d _ _ s _ _ F => Fin d × ForestCtx F
end

mutual
def nodePlug : (F : @NodeFocus d m s sub) → NodeCtx F → Fin m → Fin d
  | .same _, _, i => i
  | @NodeFocus.down ds _ loc _ _ F, ctx, i =>
    (canonicalCodec loc ds).encode (ctx.1,forestPlug F ctx.2 i)
def forestPlug : (F : @ForestFocus ds m ss sub) → ForestCtx F → Fin m → Coords ds
  | .head F, ctx, i => (nodePlug F ctx.1 i,ctx.2)
  | .tail F, ctx, i => (ctx.1,forestPlug F ctx.2 i)
end

mutual
def splitNodeFocus : (F : @NodeFocus d m s sub) → Fin d → NodeCtx F × Fin m
  | .same _, i => ((),i)
  | @NodeFocus.down ds _ loc _ _ F, i =>
    let j := (canonicalCodec loc ds).decode i
    let k := splitForestFocus F j.2
    ((j.1,k.1),k.2)
def splitForestFocus : (F : @ForestFocus ds m ss sub) → Coords ds → ForestCtx F × Fin m
  | .head F, i =>
    let j := splitNodeFocus F i.1
    ((j.1,i.2),j.2)
  | .tail F, i =>
    let j := splitForestFocus F i.2
    ((i.1,j.1),j.2)
end

mutual
theorem node_plug_split : ∀ {d m} {s : Shape d} {sub : Shape m}
    (F : NodeFocus s sub) (i : Fin d),
    nodePlug F (splitNodeFocus F i).1 (splitNodeFocus F i).2 = i
  | _, _, _, _, .same _, _ => rfl
  | _, _, _, _, @NodeFocus.down ds _ loc _ _ F, i => by
    simp only [nodePlug,splitNodeFocus,forest_plug_split]
    exact (canonicalCodec loc ds).inverse i
theorem forest_plug_split : ∀ {ds m} {ss : Shapes ds} {sub : Shape m}
    (F : ForestFocus ss sub) (i : Coords ds),
    forestPlug F (splitForestFocus F i).1 (splitForestFocus F i).2 = i
  | _, _, _, _, .head F, i => by simp only [forestPlug,splitForestFocus,node_plug_split]; exact Prod.eta _
  | _, _, _, _, .tail F, i => by simp only [forestPlug,splitForestFocus,forest_plug_split]; exact Prod.eta _
end

mutual
theorem node_split_plug : ∀ {d m} {s : Shape d} {sub : Shape m}
    (F : NodeFocus s sub) (ctx : NodeCtx F) (i : Fin m),
    splitNodeFocus F (nodePlug F ctx i) = (ctx,i)
  | _, _, _, _, .same _, ctx, i => by cases ctx; rfl
  | _, _, _, _, @NodeFocus.down ds _ loc _ _ F, ctx, i => by
    simp only [nodePlug,splitNodeFocus,(canonicalCodec loc ds).inverse',forest_split_plug]
    exact ArithmeticWire.pair_congr (Prod.eta _) rfl
theorem forest_split_plug : ∀ {ds m} {ss : Shapes ds} {sub : Shape m}
    (F : ForestFocus ss sub) (ctx : ForestCtx F) (i : Fin m),
    splitForestFocus F (forestPlug F ctx i) = (ctx,i)
  | _, _, _, _, .head F, ctx, i => by
    simp only [forestPlug,splitForestFocus,node_split_plug]
    exact ArithmeticWire.pair_congr (Prod.eta _) rfl
  | _, _, _, _, .tail F, ctx, i => by
    simp only [forestPlug,splitForestFocus,forest_split_plug]
    exact ArithmeticWire.pair_congr (Prod.eta _) rfl
end

mutual
def focusNodeFibers : (F : @NodeFocus d m s sub) → List (Fin d → Residue4) → List (Fin m → Residue4)
  | .same _, xs => xs
  | @NodeFocus.down ds _ loc _ _ F, xs =>
    focusForestFibers F (nodeSlices (canonicalCodec loc ds) xs)
def focusForestFibers : (F : @ForestFocus ds m ss sub) → List (Coords ds → Residue4) → List (Fin m → Residue4)
  | .head F, xs => focusNodeFibers F (headFibers xs)
  | .tail F, xs => focusForestFibers F (tailFibers xs)
end

mutual
theorem node_focus_mem :
    ∀ {d m} {s : Shape d} {sub : Shape m} (F : NodeFocus s sub)
      (xs : List (Fin d → Residue4)) (row : Fin m → Residue4),
      row ∈ focusNodeFibers F xs ↔ ∃ x ∈ xs, ∃ ctx, row = fun i => x (nodePlug F ctx i)
  | _, _, _, _, .same _, xs, row => by
    constructor
    · intro h; exact ⟨row,h,(),rfl⟩
    · rintro ⟨x,h,_,rfl⟩; exact h
  | _, _, _, _, @NodeFocus.down ds _ loc _ _ F, xs, row => by
    rw [focusNodeFibers,forest_focus_mem]
    constructor
    · rintro ⟨y,hy,ctx,rfl⟩
      obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp hy
      obtain ⟨l,rfl⟩ := List.mem_ofFn.mp h
      exact ⟨x,hx,(l,ctx),rfl⟩
    · rintro ⟨x,hx,ctx,rfl⟩
      exact ⟨_,mem_slice _ _ hx ctx.1,ctx.2,rfl⟩
theorem forest_focus_mem :
    ∀ {ds m} {ss : Shapes ds} {sub : Shape m} (F : ForestFocus ss sub)
      (xs : List (Coords ds → Residue4)) (row : Fin m → Residue4),
      row ∈ focusForestFibers F xs ↔ ∃ x ∈ xs, ∃ ctx, row = fun i => x (forestPlug F ctx i)
  | _, _, _, _, .head F, xs, row => by
    rw [focusForestFibers,node_focus_mem]
    constructor
    · rintro ⟨y,hy,ctx,rfl⟩
      obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp hy
      obtain ⟨is,_,rfl⟩ := List.mem_map.mp h
      exact ⟨x,hx,(ctx,is),rfl⟩
    · rintro ⟨x,hx,ctx,rfl⟩
      exact ⟨_,mem_head _ hx ctx.2,ctx.1,rfl⟩
  | _, _, _, _, .tail F, xs, row => by
    rw [focusForestFibers,forest_focus_mem]
    constructor
    · rintro ⟨y,hy,ctx,rfl⟩
      obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp hy
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
      exact ⟨x,hx,(i,ctx),rfl⟩
    · rintro ⟨x,hx,ctx,rfl⟩
      exact ⟨_,mem_tail _ hx ctx.1,ctx.2,rfl⟩
end

#print axioms node_focus_mem
#print axioms node_split_plug
end ArithmeticAssembly.Recursive
