import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic

open scoped BigOperators
namespace TriangleGap
noncomputable def contract {K : Type*} [CommSemiring K] {a b c : Nat}
    (A : Fin 4 → Fin a → Fin b → K) (B : Fin 4 → Fin a → Fin c → K)
    (C : Fin 4 → Fin b → Fin c → K) (x y z : Fin 4) : K :=
  ∑ i, ∑ j, ∑ k, A x i j * B y i k * C z j k

noncomputable def diagonal (K : Type*) [One K] [Zero K] (x y z : Fin 4) : K :=
  if x = y ∧ y = z then 1 else 0
end TriangleGap
