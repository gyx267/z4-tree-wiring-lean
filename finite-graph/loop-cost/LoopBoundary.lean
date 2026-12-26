import FiniteWire

/-! Exact boundary between preservation of an individual price and of
every attainable budget when private loops may be charged. -/
noncomputable section
open scoped BigOperators
namespace WireGraph.LoopCost

variable {V E W : Type} [Fintype V] [Fintype E] [Fintype W]
  [DecidableEq V] [DecidableEq E]

noncomputable def paid (L : Layout V E W) (w : E → ℝ) (u : V → ℝ) :=
  ∑ i, Sum.elim w u (L.tag i) * Real.log (L.dim i)

noncomputable def extra (L : Layout V E W) (u : V → ℝ) (i : W) :=
  Sum.elim (fun _ => 0) u (L.tag i) * Real.log (L.dim i)

noncomputable def groupedPrice (D : E → ℕ) (w : E → ℝ) :=
  ∑ e, w e * Real.log (D e)

theorem decompose (L : Layout V E W) (w : E → ℝ) (u : V → ℝ) :
    paid L w u = groupedPrice (width L) w + ∑ i, extra L u i := by
  unfold groupedPrice
  rw [← log_eq]
  unfold paid logCost extra
  rw [← Finset.sum_add_distrib]
  apply Fintype.sum_congr
  intro i
  cases L.tag i <;> simp

omit [Fintype V] [Fintype E] [Fintype W] [DecidableEq V] [DecidableEq E] in
theorem extra_nonneg (L : Layout V E W) (u : V → ℝ) (hu : ∀ v, 0 ≤ u v) (i : W) :
    0 ≤ extra L u i := by
  apply mul_nonneg
  · cases L.tag i with
    | inl => exact le_rfl
    | inr v => exact hu v
  · exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ L.dim i from L.pos i))

theorem fixed_price_iff (L : Layout V E W) (w : E → ℝ) (u : V → ℝ) (hu : ∀ v, 0 ≤ u v) :
    paid L w u = groupedPrice (width L) w ↔
    ∀ i v, L.tag i = .inr v → u v = 0 ∨ L.dim i = 1 := by
  rw [decompose,add_eq_left,Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => extra_nonneg L u hu i)]
  constructor
  · intro h i v he
    have hz := h i (Finset.mem_univ _)
    simp only [extra,he,Sum.elim_inr,mul_eq_zero] at hz
    refine hz.imp_right fun hl => ?_
    by_contra hne
    have hi : 1 < L.dim i := lt_of_le_of_ne (L.pos i : 1 ≤ L.dim i) (Ne.symm hne)
    exact (Real.log_pos (by exact_mod_cast hi : (1:ℝ) < L.dim i)).ne' hl
  · intro h i _
    unfold extra
    cases he : L.tag i with
    | inl => simp
    | inr v =>
      rcases h i v he with hv | hv <;> simp [hv]

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem single_price (D : E → ℕ) (h : ∀ e, 0 < D e) (w : E → ℝ) (u : V → ℝ) :
    paid (single V D h) w u = groupedPrice D w := by
  simp [paid,single,groupedPrice]

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem loop_price (v : V) (w : E → ℝ) (u : V → ℝ) :
    paid (⟨fun _ => .inr v,fun _ => 2,fun _ => (by decide : 0 < 2)⟩ : Layout V E Unit) w u =
      u v * Real.log 2 := by
  simp [paid]

theorem universal_price (w : E → ℝ) (u : V → ℝ) :
    (∀ (I : Type) (_ : Fintype I) (M : Layout V E I),
      paid M w u = groupedPrice (width M) w) ↔ ∀ v, u v = 0 := by
  constructor
  · intro h v
    let M : Layout V E Unit := ⟨fun _ => .inr v,fun _ => 2,fun _ => (by decide : 0 < 2)⟩
    have hp := h Unit inferInstance M
    unfold groupedPrice at hp
    rw [← log_eq] at hp
    have hz : logCost M w = 0 := by simp [logCost,M]
    rw [hz] at hp
    have hh := (loop_price v w u).symm.trans hp
    exact (mul_eq_zero.mp hh).resolve_right (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  · intro hu I fi M
    exact (fixed_price_iff M w u (fun v => (hu v).ge)).mpr (fun _ v _ => Or.inl (hu v))

variable (inc : V → E → Prop) (X : V → Type) (K : Type*) [CommSemiring K]

noncomputable def RawBudget (w : E → ℝ) (u : V → ℝ) (T : (∀ v, X v) → K) (b : ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (M : Layout V E I)
    (A : RawLocal M inc X K), raw M inc A = T ∧ paid M w u ≤ b

noncomputable def GroupBudget (w : E → ℝ) (T : (∀ v, X v) → K) (b : ℝ) :=
  ∃ (D : E → ℕ) (_ : ∀ e, 0 < D e) (B : GroupLocal inc X K D),
    grouped inc D B = T ∧ groupedPrice D w ≤ b

theorem budget_iff (u : V → ℝ) :
    (∀ w T b, RawBudget inc X K w u T b ↔ GroupBudget inc X K w T b) ↔
    ∀ v, 0 ≤ u v := by
  constructor
  · intro h v
    by_contra hv
    let M : Layout V E Unit := ⟨fun _ => .inr v,fun _ => 2,fun _ => (by decide : 0 < 2)⟩
    let A : RawLocal M inc X K := fun _ _ _ _ => 1
    have ha : RawBudget inc X K 0 u (raw M inc A) (u v * Real.log 2) :=
      ⟨Unit,inferInstance,inferInstance,M,A,rfl,(loop_price v 0 u).le⟩
    obtain ⟨D,_,_,_,hp⟩ := (h _ _ _).mp ha
    simp only [groupedPrice,Pi.zero_apply,zero_mul,Finset.sum_const_zero] at hp
    exact (not_le_of_gt (mul_neg_of_neg_of_pos (lt_of_not_ge hv)
      (Real.log_pos (by norm_num : (1:ℝ) < 2)))) hp
  · intro hu w T b
    constructor
    · rintro ⟨I,fi,di,M,A,rfl,hp⟩
      refine ⟨width M,width_pos M,pack M inc A,(normalize M inc A).symm,?_⟩
      rw [decompose] at hp
      exact le_trans (le_add_of_nonneg_right
        (Finset.sum_nonneg (fun i _ => extra_nonneg M u hu i))) hp
    · rintro ⟨D,hd,B,rfl,hp⟩
      let M := single V D hd
      have hw : width M = D := single_width D hd
      have hb : ∃ C : GroupLocal inc X K (width M), grouped inc (width M) C = grouped inc D B := by
        rw [hw]
        exact ⟨B,rfl⟩
      obtain ⟨A,ha⟩ := (fixed_layout M inc _).mpr hb
      exact ⟨E,inferInstance,inferInstance,M,A,ha,(single_price D hd w u).trans_le hp⟩

end WireGraph.LoopCost
