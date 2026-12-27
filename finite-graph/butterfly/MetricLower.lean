import Weighted

/-!
Weighted three-terminal cut lower bound. A finite layer decomposition avoids
integrating along edges and allows zero distances, zero rates and co-locations.
-/

noncomputable section
open scoped BigOperators

namespace TriangleGap.Branch
namespace MetricLower

private theorem subtract_floor {a x y : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (mx : 0 < x → a ≤ x) (my : 0 < y → a ≤ y) :
    |x - y| = |max (x-a) 0 - max (y-a) 0| +
      if decide (0 < x) ≠ decide (0 < y) then a else 0 := by
  rcases hx.eq_or_lt with h|h
  · subst x
    rcases hy.eq_or_lt with q|q
    · subst y
      simp
    · rw [max_eq_right (sub_nonpos.mpr ha),max_eq_left (sub_nonneg.mpr (my q))]
      simp only [zero_sub,abs_neg,abs_of_nonneg hy,abs_of_nonneg (sub_nonneg.mpr (my q))]
      simp [q]
  · rw [max_eq_left (sub_nonneg.mpr (mx h))]
    rcases hy.eq_or_lt with q|q
    · subst y
      rw [max_eq_right (sub_nonpos.mpr ha)]
      simp only [sub_zero,abs_of_nonneg hx,abs_of_nonneg (sub_nonneg.mpr (mx h))]
      simp [h]
    · rw [max_eq_left (sub_nonneg.mpr (my q)),sub_sub_sub_cancel_right]
      simp [h,q]

variable (N : Net) (l r : N.E → N.V)
    (ends : ∀ v e, N.G v e ↔ v = l e ∨ v = r e)
    {K : Type*} [CommRing K] [Nontrivial K] {T : Tensor K} {D : N.E → ℕ}

include ends in
/-- Layer-cake inequality for a potential vanishing at the other terminals.
Each step removes the least positive level and pays for it with a valid cut. -/
theorem layers (ht : cutsFour T) (hf : Fits N T D) (s : Key)
    (f : N.V → ℝ) (nn : ∀ v, 0 ≤ f v) (away : ∀ k, k ≠ s → f (N.pos k) = 0) :
    2 * f (N.pos s) ≤ ∑ e, |f (l e) - f (r e)| * bitsOf (D e) := by
  suffices main : ∀ S : Finset N.V, (∀ v, 0 < f v → v ∈ S) →
      2 * f (N.pos s) ≤ ∑ e, |f (l e) - f (r e)| * bitsOf (D e) from
    main Finset.univ (fun _ _ => Finset.mem_univ _)
  intro S
  induction S using Finset.strongInductionOn generalizing f with
  | _ S ih =>
    intro incl
    rcases (nn (N.pos s)).eq_or_lt with atZero|here
    · rw [← atZero,mul_zero]
      exact Finset.sum_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (bits_nonneg _))
    let P := S.filter (fun v => 0 < f v)
    obtain ⟨x,hx,least⟩ := Finset.exists_min_image P f
      ⟨N.pos s,Finset.mem_filter.mpr ⟨incl _ here,here⟩⟩
    have hpos := (Finset.mem_filter.mp hx).2
    have hm (v : N.V) (hv : 0 < f v) : f x ≤ f v :=
      least v (Finset.mem_filter.mpr ⟨incl _ hv,hv⟩)
    let g := fun v => max (f v - f x) 0
    have ga (k : Key) (hk : k ≠ s) : g (N.pos k) = 0 := by
      unfold g
      rw [away _ hk,max_eq_right (sub_nonpos.mpr hpos.le)]
    have gs (v : N.V) (hv : 0 < g v) : v ∈ S.erase x := by
      have hlt : f x < f v := sub_pos.mp ((lt_max_iff.mp hv).resolve_right (lt_irrefl _))
      refine Finset.mem_erase.mpr ⟨?_,incl _ (hpos.trans hlt)⟩
      exact fun eq => (ne_of_lt hlt) (congrArg f eq.symm)
    have rest := ih (S.erase x) (Finset.erase_ssubset (incl x hpos)) g
      (fun _ => le_max_right _ _) ga gs
    let col := fun v => decide (0 < f v)
    have sep (k : Key) : col (N.pos k) = col (N.pos s) ↔ k = s := by
      by_cases h : k = s
      · simp [h]
      · simp [col,here,away _ h,h]
    have cut := two_bound N hf ht col l r ends s sep
    have eq (e : N.E) :
        |f (l e) - f (r e)| * bitsOf (D e) =
        |g (l e) - g (r e)| * bitsOf (D e) +
        f x * (if col (l e) ≠ col (r e) then bitsOf (D e) else 0) := by
      rw [subtract_floor hpos.le (nn _) (nn _) (hm _) (hm _),add_mul]
      unfold col g
      split <;> simp
    simp_rw [eq]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_filter]
    have hv : f (N.pos s) = g (N.pos s) + f x := by
      unfold g
      rw [max_eq_left (sub_nonneg.mpr (hm _ here)),sub_add_cancel]
    rw [hv,mul_add]
    exact add_le_add rest ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left cut hpos.le))


/-- Only the pseudometric axioms are needed. Different vertices may have
distance zero. -/
structure Pseudo (N : Net) where
  d : N.V → N.V → ℝ
  zero : ∀ v, d v v = 0
  sym : ∀ v u, d v u = d u v
  tri : ∀ v u z, d v z ≤ d v u + d u z

namespace Pseudo
variable {N : Net} (g : Pseudo N)

theorem nn (v u : N.V) : 0 ≤ g.d v u := by
  linarith [g.tri v u v, g.zero v, g.sym u v]

/-- Radii of the three arms of the tripod metric on the three terminals. -/
noncomputable def radius : Key → ℝ :=
  ![(g.d (N.pos 0) (N.pos 1) + g.d (N.pos 0) (N.pos 2) - g.d (N.pos 1) (N.pos 2)) / 2,
    (g.d (N.pos 0) (N.pos 1) + g.d (N.pos 1) (N.pos 2) - g.d (N.pos 0) (N.pos 2)) / 2,
    (g.d (N.pos 0) (N.pos 2) + g.d (N.pos 1) (N.pos 2) - g.d (N.pos 0) (N.pos 1)) / 2]

theorem r0 : g.radius 0 =
    (g.d (N.pos 0) (N.pos 1) + g.d (N.pos 0) (N.pos 2) - g.d (N.pos 1) (N.pos 2)) / 2 :=
  rfl

theorem r1 : g.radius 1 =
    (g.d (N.pos 0) (N.pos 1) + g.d (N.pos 1) (N.pos 2) - g.d (N.pos 0) (N.pos 2)) / 2 :=
  rfl

theorem r2 : g.radius 2 =
    (g.d (N.pos 0) (N.pos 2) + g.d (N.pos 1) (N.pos 2) - g.d (N.pos 0) (N.pos 1)) / 2 :=
  rfl

private theorem cases3 : ∀ i : Key, i = 0 ∨ i = 1 ∨ i = 2 := by decide

theorem radius_nn (i : Key) : 0 ≤ g.radius i := by
  rcases cases3 i with rfl|rfl|rfl
  · rw [g.r0]
    linarith [g.tri (N.pos 1) (N.pos 0) (N.pos 2), g.sym (N.pos 1) (N.pos 0)]
  · rw [g.r1]
    linarith [g.tri (N.pos 0) (N.pos 1) (N.pos 2)]
  · rw [g.r2]
    linarith [g.tri (N.pos 0) (N.pos 2) (N.pos 1), g.sym (N.pos 2) (N.pos 1)]

theorem radius_pair {i j : Key} (h : i ≠ j) :
    g.radius i + g.radius j = g.d (N.pos i) (N.pos j) := by
  rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl <;>
    first | exact (h rfl).elim | (simp only [g.r0,g.r1,g.r2]; linarith [g.sym (N.pos 1) (N.pos 0), g.sym (N.pos 2) (N.pos 0), g.sym (N.pos 2) (N.pos 1)])

noncomputable def tent (i : Key) (v : N.V) : ℝ := max (g.radius i - g.d (N.pos i) v) 0

theorem tent_nn (i : Key) (v : N.V) : 0 ≤ g.tent i v := le_max_right _ _

theorem tent_owner (i : Key) : g.tent i (N.pos i) = g.radius i := by
  rw [tent,g.zero,sub_zero,max_eq_left (g.radius_nn i)]

theorem tent_away (i j : Key) (h : j ≠ i) : g.tent i (N.pos j) = 0 := by
  rw [tent,← g.radius_pair h.symm,max_eq_right]
  linarith [g.radius_nn j]

theorem tent_le (i : Key) (x y : N.V) : g.tent i x - g.tent i y ≤ g.d x y := by
  rw [sub_le_iff_le_add]
  apply max_le
  · have hh : g.radius i - g.d (N.pos i) y ≤ g.tent i y := le_max_left _ _
    linarith [g.tri (N.pos i) x y]
  · exact add_nonneg (g.nn x y) (g.tent_nn i y)

theorem tent_abs (i : Key) (x y : N.V) : |g.tent i x - g.tent i y| ≤ g.d x y := by
  exact abs_sub_le_iff.mpr ⟨g.tent_le i x y, (g.tent_le i y x).trans_eq (g.sym y x)⟩

/-- The open balls supporting the three potentials are disjoint. -/
theorem sparse (v : N.V) : ∃ i : Key, ∀ j, j ≠ i → g.tent j v = 0 := by
  by_cases ex : ∃ i, 0 < g.tent i v
  · obtain ⟨i,hi⟩ := ex
    refine ⟨i, fun j hj => ?_⟩
    have h : 0 < g.radius i - g.d (N.pos i) v :=
      (lt_max_iff.mp hi).resolve_right (lt_irrefl _)
    apply max_eq_right
    linarith [g.radius_pair hj.symm,g.tri (N.pos i) v (N.pos j),g.sym v (N.pos j)]
  · refine ⟨0, fun j _ => le_antisymm ?_ (g.tent_nn _ _)⟩
    exact le_of_not_gt (fun q => ex ⟨j,q⟩)

/-- Summing the absolute changes does not charge an edge twice. -/
theorem edge_bound (x y : N.V) : (∑ i, |g.tent i x - g.tent i y|) ≤ g.d x y := by
  obtain ⟨i,hx⟩ := g.sparse x
  obtain ⟨j,hy⟩ := g.sparse y
  by_cases h : i = j
  · subst j
    rw [Fintype.sum_eq_single i]
    · exact g.tent_abs i x y
    · intro k hk
      simp [hx k hk,hy k hk]
  calc
    _ ≤ ∑ k, (g.tent k x + g.tent k y) := by
      refine Finset.sum_le_sum fun k _ => abs_le.mpr ?_
      constructor <;> linarith [g.tent_nn k x,g.tent_nn k y]
    _ = g.tent i x + g.tent j y := by
      rw [Finset.sum_add_distrib,Fintype.sum_eq_single (f := fun k => g.tent k x) i hx,
        Fintype.sum_eq_single (f := fun k => g.tent k y) j hy]
    _ ≤ g.d x y := by
      have ax := g.tent_le i x y
      have ay := (g.tent_le j y x).trans_eq (g.sym y x)
      rw [hy i h,sub_zero] at ax
      rw [hx j (Ne.symm h),sub_zero] at ay
      rcases (g.tent_nn i x).eq_or_lt with a|a
      · simpa only [← a,zero_add] using ay
      rcases (g.tent_nn j y).eq_or_lt with b|b
      · simpa only [← b,add_zero] using ax
      rw [tent,tent,max_eq_left ((lt_max_iff.mp a).resolve_right (lt_irrefl _)).le,
        max_eq_left ((lt_max_iff.mp b).resolve_right (lt_irrefl _)).le]
      linarith [g.radius_pair h,g.tri (N.pos i) x (N.pos j),
        g.tri x y (N.pos j),g.sym y (N.pos j)]

theorem perimeter : g.d (N.pos 0) (N.pos 1) + g.d (N.pos 0) (N.pos 2) +
    g.d (N.pos 1) (N.pos 2) = ∑ i, 2 * g.tent i (N.pos i) := by
  simp only [Fin.sum_univ_three,tent_owner,r0,r1,r2]
  ring

end Pseudo
end MetricLower

/-- Three-terminal weighted perimeter bound from the three isolated-terminal
cuts. No positive-distance, distinct-terminal or simple-graph hypothesis. -/
theorem weighted_perimeter_bound (N : Net) (w : N.E → ℝ) (l r : N.E → N.V)
    (ends : ∀ v e, N.G v e ↔ v = l e ∨ v = r e)
    (hw : ∀ e, 0 ≤ w e)
    (d : N.V → N.V → ℝ)
    (zero : ∀ v, d v v = 0)
    (sym : ∀ v u, d v u = d u v)
    (tri : ∀ v u z, d v z ≤ d v u + d u z)
    (link : ∀ e, d (l e) (r e) ≤ w e)
    {K : Type*} [CommRing K] [Nontrivial K] {T : Tensor K} {D : N.E → ℕ}
    (ht : cutsFour T) (hf : Fits N T D) :
    d (N.pos 0) (N.pos 1) + d (N.pos 0) (N.pos 2) + d (N.pos 1) (N.pos 2) ≤ Charge N w D := by
  let g : MetricLower.Pseudo N := ⟨d,zero,sym,tri⟩
  calc
    _ = ∑ i, 2 * g.tent i (N.pos i) := g.perimeter
    _ ≤ ∑ i, ∑ e, |g.tent i (l e) - g.tent i (r e)| * bitsOf (D e) := by
      exact Finset.sum_le_sum fun i _ =>
        MetricLower.layers N l r ends ht hf i (g.tent i) (g.tent_nn i) (g.tent_away i)
    _ ≤ Charge N w D := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun e _ => ?_
      rw [← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ (bits_nonneg _)
      by_cases loop : l e = r e
      · simpa [loop] using hw e
      · exact (g.edge_bound _ _).trans (link e)

end TriangleGap.Branch
