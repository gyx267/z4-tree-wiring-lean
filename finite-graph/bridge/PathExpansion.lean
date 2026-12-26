import PathTransfer
noncomputable section
open scoped BigOperators
open WireGraph
namespace TriangleGap.Bridge
open Cycle
variable {K : Type*} [CommSemiring K] {i j k : ℕ}

theorem expand_value
    (D : Dim i) (E : Dim j) (F : Dim k) (X : Inner K D) (Y : Inner K E) (Z : Inner K F)
    (A : Site K (D 0) (E 0)) (B : Site K (D (Fin.last i)) (F 0))
    (C : Site K (E (Fin.last j)) (F (Fin.last k))) (x y z : Fin 4) :
    value A B C (transfer D X) (transfer E Y) (transfer F Z) x y z =
    ∑ f : Lab D, ∑ g : Lab E, ∑ h : Lab F,
      A x (f 0) (g 0) * B y (f (Fin.last i)) (h 0) *
      C z (g (Fin.last j)) (h (Fin.last k)) *
      (weight D X f * weight E Y g * weight F Z h) := by
  let I := Fin (D 0) × Fin (E 0) × Fin (D (Fin.last i)) × Fin (F 0) ×
    Fin (E (Fin.last j)) × Fin (F (Fin.last k))
  let Q := Lab D × Lab E × Lab F
  let H : I → Q → K := fun ⟨a,b,u,c,v,w⟩ ⟨f,g,h⟩ =>
    A x a b * B y u c * C z v w *
    ((if f 0 = a ∧ f (Fin.last i) = u then weight D X f else 0) *
     (if g 0 = b ∧ g (Fin.last j) = v then weight E Y g else 0) *
     (if h 0 = c ∧ h (Fin.last k) = w then weight F Z h else 0))
  calc
    _ = ∑ p, ∑ q, H p q := by
      simp only [value,I,Q,Fintype.sum_prod_type,H]
      iterate 6
        apply Finset.sum_congr rfl
        intro _ _
      simp only [transfer,Matrix.of_apply]
      rw [mul_assoc _ _ (∑ _, _), mul_assoc _ _ ((∑ _, _) * (∑ _, _)),
        ← mul_assoc (∑ _, _) (∑ _, _) (∑ _, _),distribute]
      simp only [Finset.mul_sum]
    _ = ∑ q, ∑ p, H p q := Finset.sum_comm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro f _
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro g _
      apply Finset.sum_congr rfl
      intro h _
      rw [Finset.sum_eq_single (f 0,g 0,f (Fin.last i),h 0,g (Fin.last j),h (Fin.last k))]
      · simp [H]
      · rintro ⟨a,b,u,c,v,w⟩ _ hn
        simp only [H]
        split
        · next ha =>
          split
          · next hb =>
            split
            · next hc =>
              exact False.elim (hn (by rw [← ha.1,← ha.2,← hb.1,← hb.2,← hc.1,← hc.2]))
            · simp
          · simp
        · simp
      · simp

end TriangleGap.Bridge

