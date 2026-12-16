import ArithmeticTreeWireLabels
import ArithmeticAddressCuts
namespace ArithmeticAssembly.Recursive
open ArithmeticWire (sumNetwork cutSum put CutScalar LocalBlock GoodBlock Separated localProduct)
open ArithmeticWire (Residue4 residue4Ops)
local notation "ao" => treeZ4Ops
local notation "wo" => residue4Ops

/-- Verifies a parent's actual flat local-contraction semantics on the same
finite labels used by the typed contraction. Child equalities are induction
inputs; neither a flat whole-tree witness nor its desired equality is assumed. -/
theorem typed_to_flat_parent {W : Type} [DecidableEq W] {dim : W → Nat}
    (s : CutScalar wo) {ds ws : List Nat}
    (hs : Wires Residue4 ds ws) (i : Coords ds) (G : Coords ws → Residue4)
    (ls : WireLabels dim ws) (hn : ls.keys.Nodup)
    (blocks : List (LocalBlock W Residue4))
    (good : ∀ b ∈ blocks, GoodBlock b) (sep : blocks.Pairwise Separated)
    (safe : ∀ w ∈ blocks.flatMap LocalBlock.internal, ∀ env q,
      G (ls.coords (put env w q)) = G (ls.coords env))
    (child : ∀ env,
      localProduct wo 1 (fun b => sumNetwork wo dim b.factor b.internal env) blocks =
        leafProduct treeZ4Unit (evalForest ao hs) i (ls.coords env))
    (e : W → Nat) :
    sumNetwork wo dim (fun env => treeZ4Ops.mul
      (localProduct wo 1 (fun b => b.factor env) blocks) (G (ls.coords env)))
      (ls.keys ++ blocks.flatMap LocalBlock.internal) e =
    act ao (evalForest ao hs) G i := by
  rw [act_eq_wire_sum treeZ4Laws.toLaws treeZ4Unit]
  rw [← sumNetwork_wireLabels s ls hn (fun js => treeZ4Ops.mul (leafProduct treeZ4Unit (evalForest ao hs) i js) (G js)) e]
  calc
    _ = sumNetwork wo dim (fun env => treeZ4Ops.mul
        (localProduct wo 1 (fun b => sumNetwork wo dim b.factor b.internal env) blocks)
        (G (ls.coords env))) ls.keys e :=
      ArithmeticWire.sumNetwork_parent_collapse ArithmeticWire.residue4Laws s dim
        blocks good sep (fun env => G (ls.coords env)) ls.keys safe e
    _ = _ := by
      apply ArithmeticWire.sumNetwork_congr
      intro env
      rw [child]

#print axioms typed_to_flat_parent
end ArithmeticAssembly.Recursive
