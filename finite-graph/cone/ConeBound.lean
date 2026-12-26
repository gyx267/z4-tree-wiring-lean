import ConeDual
import ConePart7

open scoped BigOperators
namespace TriangleGap.Cone9

/-- The 48 separator inequalities on the nine-edge butterfly imply the
    cost bound for any nonnegative real weights and real edge loads.
    The upper certificates being compared are all ones and twice each
    of the seventeen listed tree indicators. -/
theorem lower (w x : Fin 9 → ℝ) (c : ℝ)
    (hw : ∀ e, 0 ≤ w e) (hx : ∀ e, 0 ≤ x e)
    (h₂ : ∀ m ∈ twoCuts, 2 ≤ ∑ e ∈ edges m, x e)
    (h₃ : ∀ m ∈ threeCuts, 4 ≤ ∑ e ∈ edges m, x e)
    (h₁ : c ≤ ∑ e, w e) (ht : ∀ m ∈ trees, c ≤ 2 * ∑ e ∈ edges m, w e) :
    c ≤ ∑ e, w e * x e :=
  lower_of_chain complete_chain terminal w x c hw hx h₂ h₃ h₁ ht

end TriangleGap.Cone9
