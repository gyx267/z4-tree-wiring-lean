import TriangleModel
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

open scoped BigOperators
namespace TriangleGap

private theorem diag_surj {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (L : V →ₗ[K] (Fin 4 → K)) (v : Fin 4 → V)
    (h : ∀ i j, L (v i) j = if j = i then 1 else 0) :
    Function.Surjective L := by
  intro u
  refine ⟨∑ i, u i • v i, ?_⟩
  funext j
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem rank_obstruction {K : Type*} [Field K] {a b c : Nat} (hab : a*b = 4)
    (A : Fin 4 → Fin a → Fin b → K) (B : Fin 4 → Fin a → Fin c → K)
    (C : Fin 4 → Fin b → Fin c → K)
    (h : ∀ x y z, contract A B C x y z = diagonal K x y z) : 4 ≤ c := by
  classical
  let M : Matrix (Fin 4) (Fin a × Fin b) K := fun x p => A x p.1 p.2
  let H : Fin 4 → Fin 4 → (Fin a × Fin b → K) := fun y z p => ∑ k, B y p.1 k * C z p.2 k
  let L := M.mulVecLin
  have hh (x y z : Fin 4) : L (H y z) x = diagonal K x y z := by
    change (∑ p : Fin a × Fin b, A x p.1 p.2 * (∑ k, B y p.1 k * C z p.2 k)) = _
    rw [Fintype.sum_prod_type]
    simp only [Finset.mul_sum, ← mul_assoc]
    exact h x y z
  have surj : Function.Surjective L :=
    diag_surj L (fun i => H i i) (fun i j => by simp [hh, diagonal])
  have dimEq : Module.finrank K (Fin a × Fin b → K) = Module.finrank K (Fin 4 → K) := by
    simpa [Module.finrank_pi, Fintype.card_prod] using hab
  have inj : Function.Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dimEq).mpr surj
  have zero (y z : Fin 4) (hne : y ≠ z) : H y z = 0 := by
    apply inj
    funext x
    rw [hh, map_zero]
    simp [diagonal, hne]
  have nonzero (z : Fin 4) : ∃ p, H z z p ≠ 0 := by
    by_contra! he
    have hz : H z z = 0 := funext he
    have eq := hh z z z
    rw [hz, map_zero] at eq
    simp [diagonal] at eq
  choose p hp using nonzero
  let N : Matrix (Fin 4) (Fin c) K := fun i k => B i (p i).1 k
  let V : Fin 4 → (Fin c → K) := fun j k => C j (p j).2 k
  let Q := N.mulVecLin
  have pq (i j : Fin 4) : Q (V j) i = H i j ((p i).1,(p j).2) := rfl
  have snz (i : Fin 4) : Q (V i) i ≠ 0 := by
    rw [pq]
    exact hp i
  have sQ : Function.Surjective Q := by
    apply diag_surj Q (fun i => (Q (V i) i)⁻¹ • V i)
    intro i j
    rw [map_smul]
    change (Q (V i) i)⁻¹ * Q (V i) j = _
    split <;> rename_i e
    · subst j
      simp [snz]
    · have qe : Q (V i) j = 0 := by rw [pq j i, zero j i e, Pi.zero_apply]
      rw [qe, mul_zero]
  have hr := Q.finrank_range_le
  rw [LinearMap.range_eq_top.mpr sQ, finrank_top] at hr
  simpa [Module.finrank_pi] using hr

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem bounded_profiles :
    ∀ a b c : Fin 16, 4 ≤ a.val*b.val → 4 ≤ a.val*c.val → 4 ≤ b.val*c.val →
      a.val*b.val*c.val < 16 →
      (a.val*b.val = 4 ∧ c.val < 4) ∨
      (a.val*c.val = 4 ∧ b.val < 4) ∨
      (b.val*c.val = 4 ∧ a.val < 4) := by
  decide +kernel

theorem triangle_lower_of_cuts {K : Type*} [Field K] {a b c : Nat}
    (A : Fin 4 → Fin a → Fin b → K) (B : Fin 4 → Fin a → Fin c → K)
    (C : Fin 4 → Fin b → Fin c → K)
    (h : ∀ x y z, contract A B C x y z = diagonal K x y z)
    (hab : 4 ≤ a*b) (hac : 4 ≤ a*c) (hbc : 4 ≤ b*c) : 16 ≤ a*b*c := by
  by_contra! hs
  have hb16 : b < 16 := by
    have H := Nat.mul_le_mul_right b (show 1 ≤ a*c by omega)
    rw [Nat.one_mul] at H
    have E : a*c*b = a*b*c := by ac_rfl
    omega
  have ha16 : a < 16 := by
    have H := Nat.mul_le_mul_left a (show 1 ≤ b*c by omega)
    rw [Nat.mul_one, ← Nat.mul_assoc] at H
    omega
  have hc16 : c < 16 := by
    have H := Nat.mul_le_mul_right c (show 1 ≤ a*b by omega)
    rw [Nat.one_mul] at H
    omega
  rcases bounded_profiles ⟨a, ha16⟩ ⟨b, hb16⟩ ⟨c, hc16⟩ hab hac hbc hs with
    ⟨e,k⟩ | ⟨e,k⟩ | ⟨e,k⟩
  · exact (Nat.not_le_of_gt k) (rank_obstruction e A B C h)
  · apply (Nat.not_le_of_gt k) (rank_obstruction e B A (fun z k j => C z j k) ?_)
    intro y x z
    have hd : diagonal K y x z = diagonal K x y z := by
      unfold diagonal
      have ha : (y = x ∧ x = z) ↔ (x = y ∧ y = z) := by
        constructor <;> rintro ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
      simp only [ha]
    rw [hd, ← h x y z]
    unfold contract
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    simp only [mul_assoc, mul_left_comm, mul_comm]
  · apply (Nat.not_le_of_gt k) (rank_obstruction e C (fun x j i => A x i j) (fun y k i => B y i k) ?_)
    intro z x y
    have hd : diagonal K z x y = diagonal K x y z := by
      unfold diagonal
      have ha : (z = x ∧ x = y) ↔ (x = y ∧ y = z) := by
        constructor <;> rintro ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
      simp only [ha]
    rw [hd, ← h x y z]
    unfold contract
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    simp only [mul_assoc, mul_left_comm, mul_comm]

#print axioms triangle_lower_of_cuts
#print axioms rank_obstruction
end TriangleGap
