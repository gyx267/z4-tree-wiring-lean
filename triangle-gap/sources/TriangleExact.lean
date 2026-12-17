import TriangleCuts
import TriangleFieldLower

namespace TriangleGap

/-- In the direct same-pair grouped width model, the four-label copy
tensor has exact minimum width product sixteen, over any field. -/
theorem diagonal_exact_product_min (K : Type*) [Field K] :
    (∀ {a b c : Nat}
      (A : Fin 4 → Fin a → Fin b → K) (B : Fin 4 → Fin a → Fin c → K)
      (C : Fin 4 → Fin b → Fin c → K)
      (_ : ∀ x y z, contract A B C x y z = diagonal K x y z),
        16 ≤ a*b*c) ∧
    (∃ (A : Fin 4 → Fin 4 → Fin 4 → K)
      (B : Fin 4 → Fin 4 → Fin 1 → K) (C : Fin 4 → Fin 4 → Fin 1 → K),
      (∀ x y z, contract A B C x y z = diagonal K x y z) ∧ 4*4*1 = (16 : Nat)) := by
  refine ⟨?_, ?_⟩
  · intro a b c A B C h
    obtain ⟨hab, hac, hbc⟩ := diagonal_cut_bounds A B C h
    exact triangle_lower_of_cuts A B C h hab hac hbc
  · obtain ⟨A, B, C, h⟩ := diagonal_upper_witness (K := K)
    exact ⟨A, B, C, h, by decide⟩

#print axioms diagonal_exact_product_min
#print axioms cut_only_product_min

end TriangleGap
