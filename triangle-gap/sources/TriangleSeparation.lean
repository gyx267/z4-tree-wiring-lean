import TriangleEPRBound
import TriangleModuli
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-! Identical cut profiles do not determine optimal product cost in the
three-party, direct pairwise grouped triangle. No auxiliary sites are allowed. -/

namespace TriangleGap
section
variable {K : Type*} [CommRing K] [Nontrivial K]

/-- The reverse orientation uses the same minimum number: generating
the rows of the transpose is equivalent to a factorization of M. -/
theorem reverse_generator_count_of_rank_four
    (M : Matrix (Fin 4) (Fin 4 × Fin 4) K) (h : M.rank = 4) :
    (∃ (L : Matrix (Fin 4 × Fin 4) (Fin 4) K) (G : Matrix (Fin 4) (Fin 4) K),
      L * G = M.transpose) ∧
    ∀ d (L : Matrix (Fin 4 × Fin 4) (Fin d) K) (G : Matrix (Fin d) (Fin 4) K),
      L * G = M.transpose → 4 ≤ d := by
  refine ⟨⟨M.transpose, 1, Matrix.mul_one _⟩, ?_⟩
  intro d L G hLG
  refine (generator_count_of_rank_four M h).2 d ⟨G.transpose, L.transpose, ?_⟩
  rw [← Matrix.transpose_mul, hLG, Matrix.transpose_transpose]

omit [Nontrivial K] in
theorem productOptimum_unique {T : Fin 4 → Fin 4 → Fin 4 → K} {m n : ℕ}
    (hm : ProductOptimum T m) (hn : ProductOptimum T n) : m = n := by
  obtain ⟨a,b,c,A,B,C,_,_,_,hc,h⟩ := hm.1
  obtain ⟨p,q,r,X,Y,Z,_,_,_,hr,k⟩ := hn.1
  exact le_antisymm ((hm.2 X Y Z k).trans_eq hr) ((hn.2 A B C h).trans_eq hc)

end

theorem diagonal_optimum (K : Type*) [CommRing K] [Nontrivial K] :
    ProductOptimum (diagonal K) 16 := by
  obtain ⟨lo, ⟨A,B,C,h,cost⟩⟩ := diagonal_commRing_exact_product_min K
  exact ⟨⟨4,4,1,A,B,C,by decide,by decide,by decide,cost,h⟩,lo⟩

theorem triangle_separation (K : Type*) [CommRing K] [Nontrivial K] :
    cutsFour (epr K) ∧ cutsFour (diagonal K) ∧
    ProductOptimum (epr K) 8 ∧ ProductOptimum (diagonal K) 16 :=
  ⟨epr_cuts K, diagonal_cuts K, epr_optimum K, diagonal_optimum K⟩

/-- Even with graph, scalar ring and physical sizes fixed, no function of
the three singleton ranks computes the optimum for all tensors. -/
theorem no_cut_rank_formula (K : Type*) [CommRing K] [Nontrivial K] :
    ¬ ∃ f : ℕ → ℕ → ℕ → ℕ, ∀ T : Fin 4 → Fin 4 → Fin 4 → K,
      ProductOptimum T (f (flatA T).rank (flatB T).rank (flatC T).rank) := by
  rintro ⟨f,hf⟩
  obtain ⟨⟨Ea,Eb,Ec⟩,⟨Da,Db,Dc⟩,E,D⟩ := triangle_separation K
  have e := productOptimum_unique E (hf _)
  have d := productOptimum_unique D (hf _)
  rw [Ea,Eb,Ec] at e
  rw [Da,Db,Dc] at d
  exact (by decide : (8 : ℕ) ≠ 16) (e.trans d.symm)

#print axioms equal_cuts
#print axioms generator_count_of_rank_four
#print axioms reverse_generator_count_of_rank_four
#print axioms epr_optimum
#print axioms triangle_separation
#print axioms no_cut_rank_formula

end TriangleGap
