import TriangleEPR
import TriangleCuts

namespace TriangleGap

theorem epr_lower {K : Type*} [CommRing K] [StrongRankCondition K]
    {a b c : Nat} (A : Fin 4 → Fin a → Fin b → K) (B : Fin 4 → Fin a → Fin c → K)
    (C : Fin 4 → Fin b → Fin c → K)
    (h : ∀ x y z, contract A B C x y z = epr K x y z) : 8 ≤ a*b*c := by
  apply cut_only_product_min.1
  · exact cutA_of_identity A B C colA₁ colA₂ (fun x t =>
      (h _ _ _).trans (epr_minorA K x t))
  · exact cutB_of_identity A B C colB₁ colB₂ (fun x t =>
      (h _ _ _).trans (epr_minorB K x t))
  · exact cutC_of_identity A B C colC₁ colC₂ (fun x t =>
      (h _ _ _).trans (epr_minorC K x t))

/-- One uniform family of local arrays, together with a bound against all
grouped competitors. The cost is the product of the AB, AC, BC widths. -/
def ProductOptimum {K : Type*} [CommSemiring K] (T : Fin 4 → Fin 4 → Fin 4 → K)
    (d : Nat) : Prop :=
  (∃ (a b c : Nat) (A : Fin 4 → Fin a → Fin b → K) (B : Fin 4 → Fin a → Fin c → K)
    (C : Fin 4 → Fin b → Fin c → K),
    0 < a ∧ 0 < b ∧ 0 < c ∧ a*b*c = d ∧ ∀ x y z, contract A B C x y z = T x y z) ∧
  ∀ {a b c : Nat} (A : Fin 4 → Fin a → Fin b → K) (B : Fin 4 → Fin a → Fin c → K)
    (C : Fin 4 → Fin b → Fin c → K),
    (∀ x y z, contract A B C x y z = T x y z) → d ≤ a*b*c

theorem epr_optimum (K : Type*) [CommRing K] [StrongRankCondition K] :
    ProductOptimum (epr K) 8 := by
  exact ⟨⟨2, 2, 2, eprLocal K, eprLocal K, eprLocal K,
    by decide, by decide, by decide, rfl, epr_witness K⟩,
    fun A B C h => epr_lower A B C h⟩

end TriangleGap
