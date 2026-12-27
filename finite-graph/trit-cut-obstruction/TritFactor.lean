import TriangleModuli
import Mathlib.Data.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

open scoped BigOperators
open TriangleGap
noncomputable section
namespace Mixed.Factor

abbrev Bit := Fin 2
abbrev Site := Fin 4
abbrev Pair := Bit × Bit
abbrev Trit := Fin 3

variable {K : Type*} [Field K]

/-- The two trit edges occur only in these contractions. -/
noncomputable def half {R : Type*} [CommSemiring R] (X : Bit → Bit → Trit → R)
    (L : Site → Trit → Bit → R) (a : Site) (i : Bit) (z : Pair) :=
  ∑ u, X i z.1 u * L a u z.2

noncomputable def prod {R : Type*} [CommSemiring R] (P Q : Site → Bit → Pair → R)
    (a b : Site) (t : Pair) := ∑ z, P a t.1 z * Q b t.2 z

structure Dual (P Q : Site → Bit → Pair → K) where
  α : Site → Bit → K
  β : Site → Bit → K
  p : Site → Pair → K
  q : Site → Pair → K
  p_factor : ∀ a i z, P a i z = α a i * p a z
  q_factor : ∀ a i z, Q a i z = β a i * q a z
  pq : ∀ a b, (∑ z, p a z * q b z) = if a = b then 1 else 0
  qp : ∀ z z', (∑ a, q a z * p a z') = if z = z' then 1 else 0

theorem reverse_id (P : Matrix Site Pair K) (Q : Matrix Pair Site K)
    (h : ∀ a b : Site, (∑ z, P a z * Q z b) = if a = b then 1 else 0) :
    Q * P = 1 := by
  apply (Matrix.mul_eq_one_comm_of_equiv
      (Fintype.equivOfCardEq (by simp [Pair,Site,Bit]) : Site ≃ Pair)).mp
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  exact h i j

/-- A slice orthogonal to three members of a dual basis is a multiple of the fourth. -/
theorem rebuild (p q : Site → Pair → K)
    (qp : ∀ z z', (∑ a, q a z * p a z') = if z = z' then 1 else 0)
    (a : Site) (x : Pair → K)
    (off : ∀ b, a ≠ b → (∑ z, x z * q b z) = 0) (z : Pair) :
    x z = (∑ t, x t * q a t) * p a z := by
  calc
    x z = ∑ t, x t * (∑ b, q b t * p b z) := by simp [qp]
    _ = ∑ b, (∑ t, x t * q b t) * p b z := by
      simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.sum_eq_single a]
      · intro b _ ne
        rw [off b (Ne.symm ne),zero_mul]
      · simp

theorem separate (A : Matrix Site Pair K) (P Q : Site → Bit → Pair → K)
    (h : ∀ a b c, (∑ t, A a t * prod P Q b c t) = diagonal K a b c)
    (b c : Site) (bc : b ≠ c) :
    prod P Q b c = 0 := by
  let H : Matrix Pair Site K := fun t a => prod P Q a a t
  have inv : H * A = 1 := by
    apply reverse_id
    intro a b
    simpa [diagonal,H] using h a b b
  have zero : A.mulVec (prod P Q b c) = 0 := by
    funext a
    change (∑ t, A a t * prod P Q b c t) = 0
    rw [h]
    simp [diagonal,bc]
  have h' := congrArg H.mulVec zero
  rwa [Matrix.mulVec_mulVec,inv,Matrix.one_mulVec,Matrix.mulVec_zero] at h'

theorem extract_dual (A : Matrix Site Pair K) (P Q : Site → Bit → Pair → K)
    (h : ∀ a b c, (∑ t, A a t * prod P Q b c t) = diagonal K a b c) :
    Nonempty (Dual P Q) := by
  have nz (a : Site) : ∃ t, prod P Q a a t ≠ 0 := by
    by_contra! e
    have ha := h a a a
    simp [e,diagonal] at ha
  choose u hu using nz
  let p : Site → Pair → K := fun a => P a (u a).1
  let q : Site → Pair → K := fun a z => Q a (u a).2 z * (prod P Q a a (u a))⁻¹
  have off (a b : Site) (ne : a ≠ b) (i j : Bit) :
      (∑ z, P a i z * Q b j z) = 0 :=
    congrFun (separate A P Q h a b ne) (i,j)
  have pq (a b : Site) : (∑ z, p a z * q b z) = if a = b then 1 else 0 := by
    simp only [p,q,← mul_assoc,← Finset.sum_mul]
    split
    · subst b
      exact mul_inv_cancel₀ (hu a)
    · rename_i ne
      rw [off a b ne,zero_mul]
  have qp (z t : Pair) : (∑ a, q a z * p a t) = if z = t then 1 else 0 := by
    have eq := reverse_id (fun a w => p a w) (fun w a => q a w) pq
    have e := congrArg (fun m : Matrix Pair Pair K => m z t) eq
    simpa only [Matrix.mul_apply,Matrix.one_apply] using e
  refine ⟨⟨(fun a i => ∑ t, P a i t * q a t), (fun a i => ∑ t, Q a i t * p a t),
    p,q,?_,?_,pq,qp⟩⟩
  · intro a i z
    apply rebuild p q qp
    intro b ne
    simp only [q,← mul_assoc,← Finset.sum_mul,off a b ne,zero_mul]
  · intro a i z
    apply rebuild q p
    · intro s t
      simpa only [mul_comm,eq_comm] using qp t s
    · intro b ne
      simpa only [p,mul_comm] using off b a (Ne.symm ne) (u b).1 i

theorem Dual.outer {A : Matrix Site Pair K} {P Q : Site → Bit → Pair → K}
    (d : Dual P Q) (h : ∀ a b c, (∑ t, A a t * prod P Q b c t) = diagonal K a b c)
    (a b : Site) :
    (∑ t : Pair, d.α a t.1 * d.β a t.2 * A b t) = if a = b then 1 else 0 := by
  have hdiag (t : Pair) : prod P Q a a t = d.α a t.1 * d.β a t.2 := by
    simp only [prod,d.p_factor,d.q_factor]
    calc
      _ = d.α a t.1 * d.β a t.2 * (∑ z, d.p a z * d.q a z) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ = _ := by rw [d.pq,if_pos rfl,mul_one]
  simpa only [hdiag,mul_comm,diagonal,eq_comm,and_true] using h b a a

/-- A dimension-three side cannot carry four independent input columns.
The transpose convention makes the resulting kernel act on α or β. -/
theorem trit_kernel (X : Bit → Bit → Trit → K) :
    ∃ R : Matrix Bit Bit K, R ≠ 0 ∧ ∀ u, (∑ k, ∑ i, R k i * X i k u) = 0 := by
  let M : Matrix Trit Pair K := fun u t => X t.2 t.1 u
  have h : ¬ Function.Injective M.mulVecLin := by
    intro inj
    have bound := LinearMap.finrank_le_finrank_of_injective inj
    simp [Module.finrank_pi,Trit,Pair,Bit] at bound
  have ne : LinearMap.ker M.mulVecLin ≠ ⊥ := mt LinearMap.ker_eq_bot.mp h
  obtain ⟨r,hr,rnz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  refine ⟨fun k i => r (k,i),?_,?_⟩
  · intro e
    apply rnz
    funext t
    exact congrArg (fun L : Matrix Bit Bit K => L t.1 t.2) e
  · intro u
    have h' := congrFun (LinearMap.mem_ker.mp hr) u
    change (∑ t : Pair, X t.2 t.1 u * r t) = 0 at h'
    simpa only [Fintype.sum_prod_type,mul_comm] using h'

theorem half_kernel (X : Bit → Bit → Trit → K) (L : Site → Trit → Bit → K)
    (a : Site) (α : Bit → K) (p : Pair → K)
    (h : ∀ i z, half X L a i z = α i * p z)
    (R : Matrix Bit Bit K) (hr : ∀ u, (∑ k, ∑ i, R k i * X i k u) = 0) (l : Bit) :
    (∑ k, (R.mulVec α) k * p (k,l)) = 0 := by
  calc
    _ = ∑ k, ∑ i, R k i * half X L a i (k,l) := by
      simp only [h,Matrix.mulVec,dotProduct,Finset.sum_mul,mul_assoc]
    _ = ∑ u, (∑ k, ∑ i, R k i * X i k u) * L a u l := by
      simp only [half,Finset.mul_sum,Finset.sum_mul,mul_assoc]
      rw [Finset.sum_comm (f := fun u k => ∑ i, R k i * (X i k u * L a u l))]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = 0 := by simp only [hr,zero_mul,Finset.sum_const_zero]

end Mixed.Factor
