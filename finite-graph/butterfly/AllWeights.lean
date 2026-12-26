import SteinerWeight
import ConeBound
noncomputable section
open scoped BigOperators Classical
namespace TriangleGap.Butterfly.Core
open Branch

/-- The eighteen achievable log-costs: a binary butterfly, and each of the
seventeen explicitly certified three-terminal trees with width four. -/
noncomputable def candidateCosts (w : Fin 9 → ℝ) : Finset ℝ :=
  insert (∑ e, w e)
    (Cone9.trees.toFinset.image (fun m => 2 * ∑ e ∈ Cone9.edges m, w e))

theorem candidate_nonempty (w : Fin 9 → ℝ) : (candidateCosts w).Nonempty :=
  ⟨_,Finset.mem_insert_self ..⟩

noncomputable def bestPrice (w : Fin 9 → ℝ) : ℝ :=
  (candidateCosts w).min' (candidate_nonempty w)

theorem best_mem (w : Fin 9 → ℝ) : bestPrice w ∈ candidateCosts w :=
  Finset.min'_mem _ _

theorem best_le_all (w : Fin 9 → ℝ) : bestPrice w ≤ ∑ e, w e :=
  Finset.min'_le _ _ (Finset.mem_insert_self ..)

theorem best_le_tree (w : Fin 9 → ℝ) (m : ℕ) (hm : m ∈ Cone9.trees) :
    bestPrice w ≤ 2 * ∑ e ∈ Cone9.edges m, w e :=
  Finset.min'_le _ _ (Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨m,List.mem_toFinset.mpr hm,rfl⟩))

theorem candidate_priced (R : Type*) [CommRing R] (w : Fin 9 → ℝ)
    (p : ℝ) (hp : p ∈ candidateCosts w) :
    Priced net (diagonal R) w p := by
  rcases Finset.mem_insert.mp hp with h|h
  · subst p
    exact priced_pair net ⟨fun _ => (by decide : 0 < (2:ℕ)),tables R,coefficients R⟩
  · obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨r,hr⟩ := routeWitness m (List.mem_toFinset.mp hm)
    simpa only [hr] using priced_route net (diagonal R) r w

/-- Exact ordinary-wire log cost, for all nine nonnegative real edge tariffs
and every nontrivial commutative coefficient ring. -/
theorem all_weights (R : Type*) [CommRing R] [Nontrivial R]
    (w : Fin 9 → ℝ) (hw : ∀ e, 0 ≤ w e) :
    OptCost net (diagonal R) w (bestPrice w) := by
  refine ⟨candidate_priced R w _ (best_mem w),?_⟩
  intro q hq
  obtain ⟨D,hD,rfl⟩ := (priced_iff net).mp hq
  exact Cone9.lower w (fun e => bitsOf (D e)) (bestPrice w) hw
    (fun _ => bits_nonneg _) (twoCutBound hD) (threeCutBound hD)
    (best_le_all w) (best_le_tree w)


theorem bestPrice_eq (w : Fin 9 → ℝ) :
    bestPrice w = min (∑ e, w e) (2 * steinerPrice w) := by
  apply le_antisymm
  · obtain ⟨m,hm,he⟩ := steinerPrice_attained w
    refine le_min (best_le_all w) ?_
    rw [he]
    exact best_le_tree w m hm
  · have h := best_mem w
    rcases Finset.mem_insert.mp h with he|he
    · rw [he]
      exact min_le_left _ _
    · obtain ⟨m,hm,he⟩ := Finset.mem_image.mp he
      rw [← he]
      have ht : steinerPrice w ≤ ∑ e ∈ Cone9.edges m, w e :=
        Finset.min'_le _ _ (Finset.mem_image.mpr ⟨m,hm,rfl⟩)
      exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left ht (by norm_num))

/-- Equivalently, the exact weighted optimum is the smaller of the total
edge tariff of the butterfly and twice the minimum Steiner subgraph tariff. -/
theorem all_weights_steiner (R : Type*) [CommRing R] [Nontrivial R]
    (w : Fin 9 → ℝ) (hw : ∀ e, 0 ≤ w e) :
    OptCost net (diagonal R) w (min (∑ e, w e) (2 * steinerPrice w)) := by
  rw [← bestPrice_eq]
  exact all_weights R w hw

#print axioms bestPrice_eq
#print axioms all_weights_steiner

#print axioms candidate_priced
#print axioms all_weights

end TriangleGap.Butterfly.Core

