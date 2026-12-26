import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Rank

/-! Finite undirected wiring: one edge ID per allowed unordered nonloop pair.
The proof uses only incidence. A position tagged inr v is private to v. -/
noncomputable section
open scoped BigOperators
namespace WireGraph

variable {V E W : Type} [DecidableEq V] [DecidableEq E] [DecidableEq W]
  [Fintype V] [Fintype E] [Fintype W]

structure Layout (V E W : Type) where
  tag : W → E ⊕ V
  dim : W → ℕ
  pos : ∀ i, 0 < dim i

variable (L : Layout V E W)
abbrev All := (i : W) → Fin (L.dim i)
abbrev Bundle (t : E ⊕ V) := (i : {i // L.tag i = t}) → Fin (L.dim i.val)
abbrev EdgeLabels := (e : E) → Bundle L (.inl e)
abbrev Loops := (v : V) → Bundle L (.inr v)
abbrev Labels (D : E → ℕ) := (e : E) → Fin (D e)

noncomputable def width (e : E) : ℕ := ∏ i : {i // L.tag i = .inl e}, L.dim i.val
omit [DecidableEq W] [Fintype V] [Fintype E] in
theorem width_pos (e : E) : 0 < width L e :=
  Finset.prod_pos (fun i _ => L.pos i.val)

omit [Fintype V] [Fintype E] in
theorem bundle_card (e : E) : Fintype.card (Bundle L (.inl e)) = width L e := by
  unfold Bundle width
  simp only [Fintype.card_pi,Fintype.card_fin]

noncomputable def code (e : E) : Bundle L (.inl e) ≃ Fin (width L e) :=
  Fintype.equivFinOfCardEq (bundle_card L e)

noncomputable def splitAll : All L ≃ EdgeLabels L × Loops L :=
  Equiv.trans (β := (t : E ⊕ V) → Bundle L t)
    { toFun := fun f _ i => f i.val
      invFun := fun g i => g (L.tag i) ⟨i,rfl⟩
      left_inv := fun _ => rfl
      right_inv := by
        intro g
        funext t i
        obtain ⟨i,rfl⟩ := i
        rfl }
    (Equiv.sumPiEquivProdPi (Bundle L))

variable (inc : V → E → Prop) (X : V → Type) (K : Type*)
abbrev RawLocal := (v : V) → X v →
  ((e : {e // inc v e}) → Bundle L (.inl e.val)) → Bundle L (.inr v) → K
abbrev GroupLocal (D : E → ℕ) := (v : V) → X v →
  ((e : {e // inc v e}) → Fin (D e.val)) → K

variable {X K} [CommSemiring K]
noncomputable def raw (A : RawLocal L inc X K) (x : ∀ v, X v) : K :=
  ∑ f : All L, ∏ v, A v (x v) (fun e => (splitAll L f).1 e.val) ((splitAll L f).2 v)

noncomputable def grouped (D : E → ℕ) (B : GroupLocal inc X K D) (x : ∀ v, X v) : K :=
  ∑ g : Labels D, ∏ v, B v (x v) (fun e => g e.val)

noncomputable def pack (A : RawLocal L inc X K) : GroupLocal inc X K (width L) :=
  fun v x i => ∑ u, A v x (fun e => (code L e.val).symm (i e)) u

theorem normalize (A : RawLocal L inc X K) :
    raw L inc A = grouped inc (width L) (pack L inc A) := by
  funext x
  let H : EdgeLabels L × Loops L → K :=
    fun p => ∏ v, A v (x v) (fun e => p.1 e.val) (p.2 v)
  have h : raw L inc A x = ∑ p, H p :=
    Fintype.sum_equiv (splitAll L) _ H (fun _ => rfl)
  rw [h,Fintype.sum_prod_type]
  unfold grouped
  apply Fintype.sum_equiv (Equiv.piCongrRight (code L))
  intro g
  unfold pack
  rw [Fintype.prod_sum]
  simp only [H,Equiv.piCongrRight_apply,Pi.map,Equiv.symm_apply_apply]

noncomputable def zeroLoop (v : V) : Bundle L (.inr v) := fun i => ⟨0,L.pos i.val⟩

omit [Fintype V] [Fintype E] in
theorem lift_arrays (B : GroupLocal inc X K (width L)) :
    ∃ A : RawLocal L inc X K, pack L inc A = B := by
  classical
  refine ⟨fun v x i u => if u = zeroLoop L v then B v x (fun e => code L e.val (i e))
    else 0, ?_⟩
  funext v x i
  simp [pack]

theorem fixed_layout (T : (∀ v, X v) → K) :
    (∃ A : RawLocal L inc X K, raw L inc A = T) ↔
    ∃ B : GroupLocal inc X K (width L), grouped inc (width L) B = T := by
  constructor
  · rintro ⟨A,rfl⟩
    exact ⟨_,(normalize L inc A).symm⟩
  · rintro ⟨B,rfl⟩
    obtain ⟨A,h⟩ := lift_arrays L inc B
    exact ⟨A,by rw [normalize,h]⟩

noncomputable def productCost : ℕ :=
  ∏ i, Sum.elim (fun _ => L.dim i) (fun _ => 1) (L.tag i)

noncomputable def logCost (w : E → ℝ) : ℝ :=
  ∑ i, Sum.elim (fun e => w e * Real.log (L.dim i)) (fun _ => 0) (L.tag i)

omit [DecidableEq W] in
theorem product_eq : productCost L = ∏ e, width L e := by
  unfold productCost
  rw [← Fintype.prod_fiberwise L.tag,Fintype.prod_sum_type]
  have aux (t : E ⊕ V) (i : {i // L.tag i = t}) : L.tag i.val = t := i.property
  simp only [aux,Sum.elim_inl,Sum.elim_inr,Finset.prod_const_one,mul_one,width]

omit [DecidableEq W] in
theorem log_eq (w : E → ℝ) : logCost L w = ∑ e, w e * Real.log (width L e) := by
  unfold logCost
  rw [← Fintype.sum_fiberwise L.tag,Fintype.sum_sum_type]
  have aux (t : E ⊕ V) (i : {i // L.tag i = t}) : L.tag i.val = t := i.property
  simp only [aux,Sum.elim_inl,Sum.elim_inr,Finset.sum_const_zero,add_zero]
  apply Fintype.sum_congr
  intro e
  unfold width
  rw [Nat.cast_prod,Real.log_prod,Finset.mul_sum]
  intro i _
  exact_mod_cast (L.pos i.val).ne'


noncomputable def single (V : Type) (D : E → ℕ) (h : ∀ e, 0 < D e) : Layout V E E :=
  ⟨Sum.inl,D,h⟩

omit [Fintype V] in
theorem single_width (D : E → ℕ) (h : ∀ e, 0 < D e) :
    width (single V D h) = D := by
  funext e
  unfold width
  rw [← Finset.prod_subtype (Finset.univ.filter (fun i => (single V D h).tag i = .inl e))
    (by simp) (single V D h).dim,Finset.prod_filter]
  simp [single]

/-- Simultaneous equality of attainable tensor, product and weighted log data.
One ordinary wire per permitted edge suffices for the reverse direction. -/
theorem attainable (T : (∀ v, X v) → K) (d : ℕ) (r : (E → ℝ) → ℝ) :
    (∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (M : Layout V E I)
       (A : RawLocal M inc X K), raw M inc A = T ∧ productCost M = d ∧ logCost M = r) ↔
    (∃ (D : E → ℕ) (_ : ∀ e, 0 < D e) (B : GroupLocal inc X K D),
      grouped inc D B = T ∧ (∏ e, D e) = d ∧ (fun w => ∑ e, w e * Real.log (D e)) = r) := by
  constructor
  · rintro ⟨I,fi,di,M,A,rfl,rfl,rfl⟩
    exact ⟨width M,width_pos M,pack M inc A,(normalize M inc A).symm,
      (product_eq M).symm,funext fun w => (log_eq M w).symm⟩
  · rintro ⟨D,h,B,rfl,rfl,rfl⟩
    let M := single V D h
    have he : width M = D := single_width D h
    have hB : ∃ B' : GroupLocal inc X K (width M),
        grouped inc (width M) B' = grouped inc D B := by rw [he]; exact ⟨B,rfl⟩
    obtain ⟨A,ha⟩ := (fixed_layout M inc _).mpr hB
    exact ⟨E,inferInstance,inferInstance,M,A,ha,by rw [product_eq,he],
      by funext w; rw [log_eq,he]⟩

/-- In particular take rows and columns to be complementary partial physical
assignments, and join to glue them. Arbitrary reindexings also work. -/
theorem cut_rank {R : Type*} [CommRing R] {I J : Type} [Fintype J]
    (join : I → J → (∀ v, X v)) (A : RawLocal L inc X R) :
    (Matrix.of fun i j => raw L inc A (join i j)).rank =
    (Matrix.of fun i j => grouped inc (width L) (pack L inc A) (join i j)).rank := by
  rw [normalize]

end WireGraph
