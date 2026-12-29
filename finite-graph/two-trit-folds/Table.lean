import Std

/-!
AI-developed executable-free finite argument for the exterior of three blocks.
No Mathlib or native_decide. The proof terms reduce in the Lean kernel.
-/
namespace TwoTrits.Table

abbrev Letter := Fin 4
abbrev Bit := Fin 2
abbrev Trit := Fin 3

def r (a : Letter) : Bit := if a.val < 2 then 0 else 1
def s (a : Letter) : Trit := if a = 0 then 0 else if a = 3 then 2 else 1
def t (a : Letter) : Trit := if a = 1 then 0 else if a = 2 then 2 else 1

def Compatible (a b c : Letter) (x : Bit) (y z : Trit) : Prop :=
  (s a = y ∧ t a = z) ∧ (r b = x ∧ s b = y) ∧ (r c = x ∧ t c = z)

theorem projections :
    ∀ a b c : Letter, s a = s b → t a = t c → r b = r c → a = b ∧ a = c := by
  decide

theorem unique_rows (a b c : Letter) (x : Bit) (y z : Trit) :
    Compatible a b c x y z ↔
      a = b ∧ a = c ∧ x = r a ∧ y = s a ∧ z = t a := by
  constructor
  · rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,h₅,h₆⟩
    obtain ⟨ab,ac⟩ := projections a b c (h₁.trans h₄.symm)
      (h₂.trans h₆.symm) (h₃.trans h₅.symm)
    exact ⟨ab,ac,h₃.symm.trans (congrArg r ab.symm),h₁.symm,h₂.symm⟩
  · rintro ⟨rfl,rfl,rfl,rfl,rfl⟩
    unfold Compatible
    exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl,rfl⟩

def indicator (a b c : Letter) (x : Bit) (y z : Trit) : Nat :=
  if (s a = y ∧ t a = z) ∧ (r b = x ∧ s b = y) ∧ (r c = x ∧ t c = z)
  then 1 else 0

def sum3 (f : Trit → Nat) := f 0 + f 1 + f 2
def contraction (a b c : Letter) :=
  (sum3 fun y => sum3 fun z => indicator a b c 0 y z) +
  (sum3 fun y => sum3 fun z => indicator a b c 1 y z)

set_option maxHeartbeats 2000000 in
theorem contract_all :
    ∀ a b c : Letter, contraction a b c = if a = b ∧ a = c then 1 else 0 := by
  decide +kernel

end TwoTrits.Table

#print axioms TwoTrits.Table.unique_rows
#print axioms TwoTrits.Table.contract_all
