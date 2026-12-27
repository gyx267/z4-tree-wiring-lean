import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Mixed-width obstruction, including singular kernel maps

Project the two sides of the resolution of the identity along R and S.
Every projected column is in an annihilator line, even for singular maps.
Comparison in the physical product basis forces Rᵀ S = 0. The same basis
detects a pair of nonzero images, contradicting the diagonal pairing.

AI-developed formal proof. No assumption on the characteristic of the field.
-/

set_option autoImplicit false
noncomputable section
namespace Mixed

abbrev B := Fin 2
abbrev F := Fin 4
abbrev J := B × B

variable {K : Type*} [Field K]

private noncomputable def turn (x : B → K) (i : B) : K := if i = 0 then -x 1 else x 0

private theorem line {x y : B → K} (hx : x ≠ 0) (h : (∑ k, x k * y k) = 0) :
    ∃ t : K, ∀ i, y i = turn x i * t := by
  rw [Fin.sum_univ_two] at h
  by_cases h₀ : x 0 = 0
  · have h₁ : x 1 ≠ 0 := by
      intro hh
      apply hx
      funext i
      fin_cases i <;> assumption
    rw [h₀,zero_mul,zero_add] at h
    have hy : y 1 = 0 := (mul_eq_zero.mp h).resolve_left h₁
    refine ⟨y 0 / (-x 1), ?_⟩
    intro i
    fin_cases i
    · exact (mul_div_cancel₀ _ (neg_ne_zero.mpr h₁)).symm
    · change y 1 = x 0 * _
      rw [h₀, zero_mul, hy]
  · refine ⟨y 1 / x 0, ?_⟩
    intro i
    fin_cases i
    · change y 0 = -x 1 * (y 1 / x 0)
      rw [← mul_div_assoc, eq_div_iff h₀, neg_mul, mul_comm (y 0)]
      exact eq_neg_of_add_eq_zero_left h
    · exact (mul_div_cancel₀ _ h₀).symm

private theorem double_line {x y u v : B → K}
    (hx : x ≠ 0) (hy : y ≠ 0) (h : (∑ k, x k * y k) = 0)
    (hu : (∑ k, x k * u k) = 0) (hv : (∑ k, y k * v k) = 0) :
    (∑ k, u k * v k) = 0 := by
  obtain ⟨r,hr⟩ := line hx hu
  obtain ⟨s,hs⟩ := line hy hv
  rw [Fin.sum_univ_two] at h ⊢
  rw [hr, hr, hs, hs]
  change -x 1 * r * (-y 1 * s) + x 0 * r * (y 0 * s) = 0
  calc
    _ = (x 0 * y 0 + x 1 * y 1) * (r * s) := by ring
    _ = 0 := by rw [h, zero_mul]

private noncomputable def products (α β : F → B → K) : Matrix F J K :=
  Matrix.of fun a z => α a z.1 * β a z.2

/-- A basis of product vectors cannot be contained in the union of
    the two kernels. A nonzero row of each map supplies a witness. -/
private theorem both_nonzero {R S : Matrix B B K} {α β : F → B → K}
    {G : Matrix J F K} (hr : R ≠ 0) (hs : S ≠ 0) (h : products α β * G = 1) :
    ∃ a, R.mulVec (α a) ≠ 0 ∧ S.mulVec (β a) ≠ 0 := by
  have gf : G * products α β = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq (by decide))).mp h
  have entry (M : Matrix B B K) (hm : M ≠ 0) : ∃ k i, M k i ≠ 0 := by
    by_contra! he
    exact hm (Matrix.ext he)
  obtain ⟨k,i,hki⟩ := entry R hr
  obtain ⟨l,j,hlj⟩ := entry S hs
  by_contra! all
  let y : J → K := fun z => R k z.1 * S l z.2
  have hzero : (products α β).mulVec y = 0 := by
    funext a
    calc
      _ = R.mulVec (α a) k * S.mulVec (β a) l := by
        simp only [Matrix.mulVec, dotProduct, products, Matrix.of_apply, y,
          Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro z _
        ring
      _ = 0 := by
        by_cases ha : R.mulVec (α a) = 0
        · simp [ha]
        · simp [all a ha]
  have hy : y = 0 := by
    simpa only [Matrix.mulVec_mulVec, gf, Matrix.one_mulVec, Matrix.mulVec_zero] using
      congrArg G.mulVec hzero
  exact (mul_ne_zero hki hlj) (congrFun hy (i,j))

/-- Rotation of both factors is just a signed permutation of the four
    columns, so the same coefficient uniqueness applies after rotation. -/
private theorem compare_coeff {α β : F → B → K} {G : Matrix J F K}
    (h : products α β * G = 1) (u v : F → K)
    (he : ∀ i j, (∑ a, turn (α a) i * turn (β a) j * u a) =
                  ∑ a, turn (α a) i * turn (β a) j * v a) : u = v := by
  have hvec : Matrix.vecMul u (products α β) = Matrix.vecMul v (products α β) := by
    funext z
    rcases z with ⟨i,j⟩
    simp only [Matrix.vecMul, dotProduct, products, Matrix.of_apply]
    have h₀ : ∀ x y : B, (∑ a, α a x * β a y * u a) = ∑ a, α a x * β a y * v a := by
      intro x y
      fin_cases x <;> fin_cases y
      · exact he 1 1
      · simpa [turn] using he 1 0
      · simpa [turn] using he 0 1
      · simpa [turn] using he 0 0
    simpa only [mul_comm (u _), mul_comm (v _)] using h₀ i j
  simpa only [Matrix.vecMul_vecMul, h, Matrix.vecMul_one] using
    congrArg (fun z => Matrix.vecMul z G) hvec

private noncomputable def proj (R : Matrix B B K) (p : F → J → K) (a : F) (l i : B) : K :=
  ∑ k : B, R k i * p a (k,l)

/-- Move the matrix onto the local column. This line argument only needs
    nonvanishing of α itself, never of R α. The multiplier can vanish. -/
private theorem project {R : Matrix B B K} {α : F → B → K} {p : F → J → K}
    (hn : ∀ a, α a ≠ 0)
    (h : ∀ a l, (∑ k : B, (R.mulVec (α a)) k * p a (k,l)) = 0) :
    ∃ t : F → B → K, ∀ a l i, proj R p a l i = turn (α a) i * t a l := by
  have each (a : F) (l : B) : ∃ t : K, ∀ i, proj R p a l i = turn (α a) i * t := by
    apply line (hn a)
    rw [← h a l]
    simp only [proj, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro i _
    ring
  choose t ht using each
  exact ⟨t,ht⟩

private theorem project_pair {p q : F → J → K}
    (qp : ∀ z z' : J, (∑ a : F, q a z * p a z') = if z = z' then 1 else 0)
    (R S : Matrix B B K) (l m i j : B) :
    (∑ a, proj R p a l i * proj S q a m j) =
    if l = m then ∑ k, R k i * S k j else 0 := by
  calc
    _ = ∑ a, ∑ k, ∑ h, R k i * S h j * (q a (h,m) * p a (k,l)) := by
      apply Finset.sum_congr rfl
      intro a _
      unfold proj
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h _
      ring
    _ = ∑ k, ∑ h, R k i * S h j * (if (h,m) = (k,l) then 1 else 0) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro h _
      rw [← Finset.mul_sum, qp]
    _ = _ := by
      by_cases he : l = m
      · subst l
        simp [Prod.mk.injEq]
      · simp [Prod.mk.injEq, Ne.symm he, he]

/-- Pairing on arbitrary projected columns. The two projections may be singular. -/
private theorem orthogonal {R S : Matrix B B K} {α β : F → B → K} {p q : F → J → K}
    {G : Matrix J F K} (fg : products α β * G = 1)
    (qp : ∀ z z' : J, (∑ a : F, q a z * p a z') = if z = z' then 1 else 0)
    (rc : ∀ a l, (∑ k : B, (R.mulVec (α a)) k * p a (k,l)) = 0)
    (sc : ∀ a l, (∑ k : B, (S.mulVec (β a)) k * q a (k,l)) = 0) :
    ∀ i j, (∑ k, R k i * S k j) = 0 := by
  have hn (a : F) : α a ≠ 0 ∧ β a ≠ 0 := by
    have he := congrArg (fun M : Matrix F F K => M a a) fg
    constructor
    · intro ha
      simp [Matrix.mul_apply, products, ha] at he
    · intro ha
      simp [Matrix.mul_apply, products, ha] at he
  obtain ⟨t,ht⟩ := project (fun a => (hn a).1) rc
  obtain ⟨z,hz⟩ := project (fun a => (hn a).2) sc
  have coeff (l m i j : B) :
      (∑ a, turn (α a) i * turn (β a) j * (t a l * z a m)) =
      if l = m then ∑ k, R k i * S k j else 0 := by
    rw [← project_pair qp R S l m i j]
    apply Finset.sum_congr rfl
    intro a _
    rw [ht,hz,mul_mul_mul_comm]
  -- A scalar multiple of I₂ cannot have rank one, even in characteristic two.
  -- It suffices to compare the diagonal and one off-diagonal coefficient.
  have off (l m : B) (hne : l ≠ m) : (fun a => t a l * z a m) = 0 := by
    apply compare_coeff fg
    intro i j
    simp only [coeff, if_neg hne, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  have same : (fun a => t a 0 * z a 0) = (fun a => t a 1 * z a 1) := by
    apply compare_coeff fg
    intro i j
    simp only [coeff, ↓reduceIte]
  have zero (a : F) : t a 0 * z a 0 = 0 := by
    have h₁ : t a 0 * z a 1 = 0 := congrFun (off 0 1 (by decide)) a
    rcases mul_eq_zero.mp h₁ with h | h
    · exact mul_eq_zero.mpr (.inl h)
    · exact (congrFun same a).trans (mul_eq_zero.mpr (.inr h))
  intro i j
  simpa only [zero, mul_zero, Finset.sum_const_zero, ↓reduceIte] using (coeff 0 0 i j).symm

private theorem image_dot {R S : Matrix B B K} (x y : B → K)
    (ho : ∀ i j, (∑ k, R k i * S k j) = 0) :
    (∑ k, (R.mulVec x) k * (S.mulVec y) k) = 0 := by
  calc
    _ = ∑ k, ∑ i, ∑ j, R k i * S k j * (x i * y j) := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => mul_mul_mul_comm _ _ _ _)
    _ = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro j _
      rw [← Finset.sum_mul, ho, zero_mul]

/-- No four dual pairs and independent binary product vectors can obey
both nontrivial kernel constraints. This includes all four rank cases. -/
theorem rank_false (R S : Matrix B B K) (α β : F → B → K) (p q : F → J → K)
    (G : Matrix J F K) (r : R ≠ 0) (s : S ≠ 0)
    (fg : ∀ a b : F, (∑ z : J, α a z.1 * β a z.2 * G z b) = if a = b then 1 else 0)
    (pq : ∀ a b : F, (∑ z : J, p a z * q b z) = if a = b then 1 else 0)
    (qp : ∀ z z' : J, (∑ a : F, q a z * p a z') = if z = z' then 1 else 0)
    (rc : ∀ a l, (∑ k : B, (R.mulVec (α a)) k * p a (k,l)) = 0)
    (sc : ∀ a l, (∑ k : B, (S.mulVec (β a)) k * q a (k,l)) = 0) : False := by
  have h : products α β * G = 1 := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact fg i j
  have ho := orthogonal h qp rc sc
  obtain ⟨a,hx,hy⟩ := both_nonzero r s h
  have ha := image_dot (α a) (β a) ho
  have pair : (∑ z : J, p a z * q a z) = 0 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro l _
    exact double_line (u := fun k => p a (k,l)) (v := fun k => q a (k,l))
      hx hy ha (rc a l) (sc a l)
  rw [pq, if_pos rfl] at pair
  exact one_ne_zero pair

end Mixed
end
