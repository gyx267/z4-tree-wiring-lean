import ArithmeticTreeFlatBlocks
import ArithmeticResidue4PositiveTree
namespace ArithmeticAssembly.Recursive
open ArithmeticWire (sumNetwork cutSum put CutScalar)
open ArithmeticWire (Residue4 residue4Ops)
local notation "ao" => treeZ4Ops
local notation "wo" => residue4Ops

theorem cutSum_fin (s : CutScalar wo) (n : Nat) (f : Nat → Residue4) :
    cutSum wo f (List.range n) = sum ao n (fun i => f i.val) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, ArithmeticWire.cutSum_append s, ih]
    change (treeZ4Ops.add (sum ao n (fun i => f i.val))
      (treeZ4Ops.add (f n) treeZ4Ops.zero)) =
      treeZ4Ops.add (sum ao n (fun i => f i.val)) (f n)
    rw [treeZ4Laws.add_zero]

theorem sumNetwork_congr_off {W : Type} [DecidableEq W] (dim : W → Nat)
    (f g : (W → Nat) → Residue4) (ws : List W) (env : W → Nat)
    (same : ∀ e, (∀ w ∉ ws, e w = env w) → f e = g e) :
    sumNetwork wo dim f ws env = sumNetwork wo dim g ws env := by
  induction ws generalizing env with
  | nil => exact same env (by simp)
  | cons w ws ih =>
    simp only [sumNetwork]
    apply ArithmeticWire.cutSum_congr
    intro i _
    apply ih
    intro e he
    apply same
    intro x hx
    have hn : x ≠ w := fun eq => hx (eq ▸ List.mem_cons_self)
    have ht : x ∉ ws := fun he => hx (List.mem_cons_of_mem _ he)
    rw [he x ht]
    simp [put,hn]

/-- An explicit ordered collection of wire IDs carrying each typed bond. -/
inductive WireLabels {W : Type} (dim : W → Nat) : List Nat → Type where
  | nil : WireLabels dim []
  | cons : (w : W) → 0 < dim w → WireLabels dim ds → WireLabels dim (dim w::ds)

def WireLabels.keys {W : Type} {dim : W → Nat} : WireLabels dim ds → List W
  | .nil => []
  | .cons w _ rest => w :: rest.keys

def WireLabels.coords {W : Type} {dim : W → Nat} :
    WireLabels dim ds → (W → Nat) → Coords ds
  | .nil, _ => ()
  | .cons w h rest, env => (⟨env w % dim w, Nat.mod_lt _ h⟩, rest.coords env)

theorem sumNetwork_wireLabels {W : Type} [DecidableEq W] {dim : W → Nat}
    (s : CutScalar wo) (ls : WireLabels dim ds) (hn : ls.keys.Nodup)
    (f : Coords ds → Residue4) (env : W → Nat) :
    sumNetwork wo dim (fun e => f (ls.coords e)) ls.keys env = sumCoords ao ds f := by
  induction ls generalizing env with
  | nil => rfl
  | @cons ds w h ls ih =>
    simp only [WireLabels.keys, sumNetwork, sumCoords]
    rw [cutSum_fin s]
    apply congrArg (sum ao (dim w))
    funext i
    have hn' : w ∉ ls.keys ∧ ls.keys.Nodup := List.nodup_cons.mp hn
    have keyAt : ∀ e : W → Nat, (∀ x ∉ ls.keys, e x = (put env w i.val) x) →
        e w = i.val := by
      intro e he
      simpa [put] using he w hn'.1
    calc
      _ = sumNetwork wo dim (fun e => f (i,ls.coords e)) ls.keys (put env w i.val) := by
        apply sumNetwork_congr_off
        intro e he
        change f (⟨e w % dim w,Nat.mod_lt _ h⟩,ls.coords e) = _
        have eq : (⟨e w % dim w,Nat.mod_lt _ h⟩ : Fin (dim w)) = i :=
          Fin.ext (by change e w % dim w = i.val; rw [keyAt e he, Nat.mod_eq_of_lt i.isLt])
        rw [eq]
      _ = _ := ih hn'.2 (fun is => f (i,is)) (put env w i.val)

#print axioms sumNetwork_wireLabels
end ArithmeticAssembly.Recursive
