import TriangleModel
import Mathlib.Data.Matrix.Rank
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators

namespace TriangleGap
variable {K : Type*}

section Cuts
variable [CommRing K] [StrongRankCondition K]

theorem identityFactor_width {d : Type*} [Fintype d]
    (P : Fin 4 → d → K) (Q : d → Fin 4 → K)
    (h : ∀ x t, (∑ i, P x i * Q i t) = if x = t then 1 else 0) :
    4 ≤ Fintype.card d := by
  let M : Matrix (Fin 4) d K := P
  let N : Matrix d (Fin 4) K := Q
  have eq : M * N = 1 := by
    ext x t
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact h x t
  have h' := (Matrix.rank_mul_le_left M N).trans (Matrix.rank_le_card_width M)
  rw [eq, Matrix.rank_one] at h'
  simpa using h'

variable {a b c : Nat}
variable (A : Fin 4 → Fin a → Fin b → K)
  (B : Fin 4 → Fin a → Fin c → K) (C : Fin 4 → Fin b → Fin c → K)

theorem cutA_of_identity (u v : Fin 4 → Fin 4)
    (h : ∀ x t, contract A B C x (u t) (v t) = if x = t then 1 else 0) :
    4 ≤ a*b := by
  simpa using identityFactor_width (d := Fin a × Fin b)
    (fun x ij => A x ij.1 ij.2) (fun ij t => ∑ k, B (u t) ij.1 k * C (v t) ij.2 k)
    (by
      intro x t
      rw [← h]
      rw [Fintype.sum_prod_type]
      simp only [contract, Finset.mul_sum, mul_assoc])

theorem cutB_of_identity (u v : Fin 4 → Fin 4)
    (h : ∀ x t, contract A B C (u t) x (v t) = if x = t then 1 else 0) :
    4 ≤ a*c := by
  simpa using identityFactor_width (d := Fin a × Fin c)
    (fun x ik => B x ik.1 ik.2) (fun ik t => ∑ j, A (u t) ik.1 j * C (v t) j ik.2)
    (by
      intro x t
      rw [← h]
      rw [Fintype.sum_prod_type]
      simp only [contract, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring)

theorem cutC_of_identity (u v : Fin 4 → Fin 4)
    (h : ∀ x t, contract A B C (u t) (v t) x = if x = t then 1 else 0) :
    4 ≤ b*c := by
  simpa using identityFactor_width (d := Fin b × Fin c)
    (fun x jk => C x jk.1 jk.2) (fun jk t => ∑ i, A (u t) i jk.1 * B (v t) i jk.2)
    (by
      intro x t
      rw [← h]
      rw [Fintype.sum_prod_type]
      simp only [contract, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro k _
      ring)

theorem diagonal_cut_bounds
    (h : ∀ x y z, contract A B C x y z = diagonal K x y z) :
    4 ≤ a*b ∧ 4 ≤ a*c ∧ 4 ≤ b*c := by
  refine ⟨cutA_of_identity A B C id id ?_, cutB_of_identity A B C id id ?_,
    cutC_of_identity A B C id id ?_⟩ <;> intro x t <;> rw [h] <;>
    by_cases e : x = t <;> simp [diagonal, e, Ne.symm]

end Cuts
theorem diagonal_upper_witness [CommSemiring K] :
    ∃ (A : Fin 4 → Fin 4 → Fin 4 → K)
      (B : Fin 4 → Fin 4 → Fin 1 → K) (C : Fin 4 → Fin 4 → Fin 1 → K),
        ∀ x y z, contract A B C x y z = diagonal K x y z := by
  refine ⟨fun x i j => if i = x ∧ j = x then 1 else 0,
    fun y i _ => if i = y then 1 else 0,
    fun z j _ => if j = z then 1 else 0, ?_⟩
  intro x y z
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    simp [contract, diagonal, Fin.sum_univ_succ]

/-- Cut inequalities alone admit product eight, and cannot admit less. -/
theorem cut_only_product_min :
    (∀ a b c : Nat, 4 ≤ a*b → 4 ≤ a*c → 4 ≤ b*c → 8 ≤ a*b*c) ∧
    (∃ a b c : Nat, 4 ≤ a*b ∧ 4 ≤ a*c ∧ 4 ≤ b*c ∧ a*b*c = 8) := by
  refine ⟨?_, ⟨2, 2, 2, by decide⟩⟩
  intro a b c hab hac hbc
  have hc : 0 < c := by
    by_contra h
    have e : c = 0 := by omega
    simp [e] at hac
  by_cases hi : 2 ≤ c
  · exact Nat.mul_le_mul hab hi
  · have e : c = 1 := by omega
    subst c
    simp only [Nat.mul_one] at hac hbc ⊢
    exact (by decide : 8 ≤ 4*4).trans (Nat.mul_le_mul hac hbc)

end TriangleGap

