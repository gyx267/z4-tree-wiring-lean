import ArithmeticAddressTree

/-! Finite nonnegative rational edge lengths in explicit fraction form.
The comparison below is an integer comparison after clearing a positive
common denominator, not a formalization of real logarithms. -/
namespace AddressTree
open ArithmeticWire ArithmeticWeightedTree

structure FractionLength where
  numerator : Address → Nat
  denominator : Address → Nat
  positive : ∀ e, 0 < denominator e

def FractionLength.common (F : FractionLength) (T : Tree) : Nat :=
  product F.denominator T.edges

def FractionLength.scaled (F : FractionLength) (D : Nat) (e : Address) : Nat :=
  (D / F.denominator e) * F.numerator e

theorem product_pos_on {α : Type} (f : α → Nat) (xs : List α)
    (h : ∀ x ∈ xs, 0 < f x) : 0 < product f xs := by
  induction xs with
  | nil => simp [product]
  | cons x xs ih =>
    exact Nat.mul_pos (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem dvd_product_of_mem {α : Type} (f : α → Nat) {x : α} {xs : List α}
    (h : x ∈ xs) : f x ∣ product f xs := by
  induction xs with
  | nil => simp at h
  | cons y xs ih =>
    rw [List.mem_cons] at h
    change f x ∣ f y * product f xs
    rcases h with rfl | h
    · exact ⟨product f xs,rfl⟩
    · obtain ⟨k,hk⟩ := ih h
      exact ⟨f y * k, by rw [hk]; ac_rfl⟩

theorem FractionLength.common_pos (F : FractionLength) (T : Tree) : 0 < F.common T :=
  product_pos_on _ _ (fun e _ => F.positive e)

theorem FractionLength.common_dvd (F : FractionLength) (T : Tree) {e : Address}
    (he : e ∈ T.edges) : F.denominator e ∣ F.common T :=
  dvd_product_of_mem _ he

theorem FractionLength.clears (F : FractionLength) (D : Nat) {e : Address}
    (h : F.denominator e ∣ D) :
    F.scaled D e * F.denominator e = F.numerator e * D := by
  unfold FractionLength.scaled
  rw [Nat.mul_right_comm, Nat.div_mul_cancel h, Nat.mul_comm]

theorem FractionLength.cross_scale (F : FractionLength) (D E : Nat) {e : Address}
    (hD : F.denominator e ∣ D) (hE : F.denominator e ∣ E) :
    F.scaled D e * E = F.scaled E e * D := by
  apply Nat.eq_of_mul_eq_mul_right (F.positive e)
  calc
    F.scaled D e * E * F.denominator e =
        (F.scaled D e * F.denominator e) * E := by ac_rfl
    _ = (F.numerator e * D) * E := by rw [F.clears D hD]
    _ = (F.numerator e * E) * D := by ac_rfl
    _ = (F.scaled E e * F.denominator e) * D := by rw [F.clears E hE]
    _ = F.scaled E e * D * F.denominator e := by ac_rfl

theorem cross_total {α : Type} (a b : α → Nat) (u v : Nat) (xs : List α)
    (h : ∀ x ∈ xs, a x * u = b x * v) :
    total a xs * u = total b xs * v := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total,Nat.add_mul]
    rw [h x (by simp),ih (fun y hy => h y (by simp [hy]))]

theorem cross_product {α : Type} (base a b : α → Nat) (u v : Nat) (xs : List α)
    (h : ∀ x ∈ xs, a x * u = b x * v) :
    (product (fun x => base x ^ a x) xs)^u = (product (fun x => base x ^ b x) xs)^v := by
  rw [product_pow,product_pow]
  apply Nat.le_antisymm <;> apply product_mono <;> intro x hx <;>
    simp only [← Nat.pow_mul,h x hx,Nat.le_refl]

theorem pow_order_iff {a b k : Nat} (hk : 0 < k) : a^k ≤ b^k ↔ a ≤ b := by
  constructor
  · intro h
    by_cases good : a ≤ b
    · exact good
    · have hab : b < a := Nat.lt_of_not_ge good
      have hp := Nat.pow_lt_pow_left hab (Nat.ne_of_gt hk)
      omega
  · exact fun h => Nat.pow_le_pow_left h k

def rationalComparison {W : Type} (F : FractionLength) (D : Nat) (T : Tree)
    (ends : W → Address × Address) (d : W → Nat) (rk : Address → Nat) (ws : List W) : Prop :=
    product (fun e => (max 1 (rk e))^(F.scaled D e)) T.edges ≤
    product (fun w => (d w)^(total (F.scaled D) (simplePath (ends w).1 (ends w).2))) ws

theorem rationalComparison_invariant {W : Type} (F : FractionLength) (D E : Nat) (T : Tree)
    (ends : W → Address × Address) (d : W → Nat) (rk : Address → Nat) (ws : List W)
    (hend : ∀ w, (ends w).1 ∈ T.vertices ∧ (ends w).2 ∈ T.vertices)
    (hD : 0 < D) (hE : 0 < E)
    (dD : ∀ e ∈ T.edges, F.denominator e ∣ D)
    (dE : ∀ e ∈ T.edges, F.denominator e ∣ E) :
    rationalComparison F D T ends d rk ws ↔ rationalComparison F E T ends d rk ws := by
  have hcross e (he : e ∈ T.edges) := F.cross_scale D E (dD e he) (dE e he)
  have hL := cross_product (fun e => max 1 (rk e)) _ _ E D T.edges hcross
  have hR := cross_product d
    (fun w => total (F.scaled D) (simplePath (ends w).1 (ends w).2))
    (fun w => total (F.scaled E) (simplePath (ends w).1 (ends w).2)) E D ws (by
    intro w _
    apply cross_total
    intro e he
    exact hcross e (simplePath_subset_edges (hend w).1 (hend w).2 he))
  unfold rationalComparison
  rw [← pow_order_iff hE, hL, hR, pow_order_iff hD]

theorem FractionLength.scaled_representation {F G : FractionLength} (C : Nat) {e : Address}
    (hf : F.denominator e ∣ C) (hg : G.denominator e ∣ C)
    (h : F.numerator e * G.denominator e = G.numerator e * F.denominator e) :
    F.scaled C e = G.scaled C e := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (F.positive e) (G.positive e))
  calc
    F.scaled C e * (F.denominator e * G.denominator e) =
       (F.scaled C e * F.denominator e) * G.denominator e := by ac_rfl
    _ = (F.numerator e * C) * G.denominator e := by rw [F.clears C hf]
    _ = (F.numerator e * G.denominator e) * C := by ac_rfl
    _ = (G.numerator e * F.denominator e) * C := by rw [h]
    _ = (G.numerator e * C) * F.denominator e := by ac_rfl
    _ = (G.scaled C e * G.denominator e) * F.denominator e := by rw [G.clears C hg]
    _ = G.scaled C e * (F.denominator e * G.denominator e) := by ac_rfl

theorem rationalComparison_same_fractions {W : Type} (F G : FractionLength) (T : Tree)
    (ends : W → Address × Address) (d : W → Nat) (rk : Address → Nat) (ws : List W)
    (hend : ∀ w, (ends w).1 ∈ T.vertices ∧ (ends w).2 ∈ T.vertices)
    (h : ∀ e ∈ T.edges, F.numerator e * G.denominator e = G.numerator e * F.denominator e) :
    rationalComparison F (F.common T) T ends d rk ws ↔
    rationalComparison G (G.common T) T ends d rk ws := by
  let C := F.common T * G.common T
  have hc : 0 < C := Nat.mul_pos (F.common_pos T) (G.common_pos T)
  have hf : ∀ e ∈ T.edges, F.denominator e ∣ C := by
    intro e he
    obtain ⟨k,hk⟩ := F.common_dvd T he
    exact ⟨k * G.common T, by dsimp [C]; rw [hk]; ac_rfl⟩
  have hg : ∀ e ∈ T.edges, G.denominator e ∣ C := by
    intro e he
    obtain ⟨k,hk⟩ := G.common_dvd T he
    exact ⟨F.common T * k, by dsimp [C]; rw [hk]; ac_rfl⟩
  rw [rationalComparison_invariant F (F.common T) C T ends d rk ws hend (F.common_pos T) hc
      (fun _ he => F.common_dvd T he) hf,
    rationalComparison_invariant G (G.common T) C T ends d rk ws hend (G.common_pos T) hc
      (fun _ he => G.common_dvd T he) hg]
  have heq (e : Address) (he : e ∈ T.edges) :=
    FractionLength.scaled_representation C (hf e he) (hg e he) (h e he)
  have hp (w : W) :
      total (F.scaled C) (simplePath (ends w).1 (ends w).2) =
      total (G.scaled C) (simplePath (ends w).1 (ends w).2) := by
    have hh := cross_total (F.scaled C) (G.scaled C) 1 1
      (simplePath (ends w).1 (ends w).2) (fun e he => by
        simpa using heq e (simplePath_subset_edges (hend w).1 (hend w).2 he))
    simpa using hh
  have hL : product (fun e => (max 1 (rk e))^(F.scaled C e)) T.edges =
      product (fun e => (max 1 (rk e))^(G.scaled C e)) T.edges := by
    apply Nat.le_antisymm <;> apply product_mono <;> intro e he <;> simp only [heq e he,Nat.le_refl]
  unfold rationalComparison
  rw [hL]
  simp only [hp]

#print axioms FractionLength.common_pos
#print axioms FractionLength.common_dvd
#print axioms FractionLength.clears
#print axioms rationalComparison_invariant
#print axioms rationalComparison_same_fractions
end AddressTree
