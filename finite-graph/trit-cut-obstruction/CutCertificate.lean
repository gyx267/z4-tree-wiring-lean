import Std

/-! Finite cut certificates for the mixed 2/3-dimensional obstruction.
    These certify the finite cut data, not the algebraic impossibility proof.
-/

namespace TritCutObstruction

def crossingFactor {α : Type} [DecidableEq α] (d : Nat) (a b : α) : Nat :=
  if a = b then 1 else d

def crossingProduct {α : Type} [DecidableEq α] (a b c x y : α) : Nat :=
  crossingFactor 2 a x *
  crossingFactor 2 a y *
  crossingFactor 2 x y *
  crossingFactor 2 b c *
  crossingFactor 3 x b *
  crossingFactor 3 y c

theorem two_cut_lower : ∀ b c x y : Fin 2,
    (b ≠ 0 ∨ c ≠ 0) → 4 ≤ crossingProduct (0 : Fin 2) b c x y := by decide

theorem two_cut_attained :
    crossingProduct (0 : Fin 2) 1 1 1 1 = 4 := by decide

theorem three_cut_lower : ∀ x y : Fin 3,
    16 ≤ crossingProduct (0 : Fin 3) 1 2 x y := by decide

theorem three_cut_attained :
    crossingProduct (0 : Fin 3) 1 2 1 2 = 16 := by decide

#print axioms two_cut_lower
#print axioms two_cut_attained
#print axioms three_cut_lower
#print axioms three_cut_attained

end TritCutObstruction
