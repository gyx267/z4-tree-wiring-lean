import WireMetric
import Partitions
noncomputable section
open scoped BigOperators
open WireGraph

namespace TriangleGap.Branch

noncomputable def bitsOf (n : ℕ) : ℝ := Real.log n / Real.log 2

theorem logTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem bits_nonneg (n : ℕ) : 0 ≤ bitsOf n :=
  div_nonneg (Real.log_natCast_nonneg n) logTwo.le

theorem power_bits (n : ℕ) : bitsOf (2^n) = n := by
  unfold bitsOf
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,mul_div_cancel_right₀ _ logTwo.ne']

theorem bits_mono {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    bitsOf n ≤ bitsOf m ↔ n ≤ m := by
  rw [bitsOf,bitsOf,div_le_div_iff_of_pos_right logTwo,
    Real.log_le_log_iff (by exact_mod_cast hn) (by exact_mod_cast hm)]
  exact Nat.cast_le

theorem bits_prod {I : Type} (s : Finset I) (D : I → ℕ) (hd : ∀ i, 0 < D i) :
    bitsOf (∏ i ∈ s, D i) = ∑ i ∈ s, bitsOf (D i) := by
  unfold bitsOf
  rw [Nat.cast_prod, Real.log_prod _ _ (by intro x _; exact_mod_cast (hd x).ne')]
  simp only [div_eq_mul_inv,Finset.sum_mul]

theorem cut_bits {I : Type} (s : Finset I) (D : I → ℕ) (hd : ∀ i, 0 < D i)
    (b : ℕ) (h : 2^b ≤ ∏ i ∈ s, D i) : (b:ℝ) ≤ ∑ i ∈ s, bitsOf (D i) := by
  rw [← bits_prod s D hd,← power_bits b]
  exact (bits_mono (by positivity) (Finset.prod_pos (fun i _ => hd i))).mpr h

variable (N : Net) {K : Type*} [CommSemiring K]

noncomputable def Charge (w : N.E → ℝ) (D : N.E → ℕ) : ℝ :=
  ∑ e, w e * bitsOf (D e)

noncomputable def Priced (T : Tensor K) (w : N.E → ℝ) (p : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (L : Layout N.V N.E I)
    (U : RawLocal L N.G (Box N) K),
    raw L N.G U = (fun x => eval T (readWord N x)) ∧ logCost L w / Real.log 2 = p

noncomputable def OptCost (T : Tensor K) (w : N.E → ℝ) (p : ℝ) : Prop :=
  Priced N T w p ∧ ∀ q, Priced N T w q → p ≤ q

noncomputable def Fits (T : Tensor K) (D : N.E → ℕ) : Prop :=
  (∀ e, 0 < D e) ∧ ∃ U : Tables N D K, ∀ w, grouped N.G D U (view N w) = eval T w

theorem log_cost_bits {I : Type} [Fintype I] (L : Layout N.V N.E I)
    (w : N.E → ℝ) : logCost L w / Real.log 2 = Charge N w (width L) := by
  rw [log_eq]
  simp only [Charge,bitsOf,div_eq_mul_inv,Finset.sum_mul,mul_assoc]

theorem priced_iff {T : Tensor K} {w : N.E → ℝ} {p : ℝ} :
    Priced N T w p ↔ ∃ D, Fits N T D ∧ Charge N w D = p := by
  constructor
  · rintro ⟨I,fi,di,L,U,hu,rfl⟩
    refine ⟨width L,⟨width_pos L,pack L N.G U,fun t => ?_⟩,(log_cost_bits N L w).symm⟩
    rw [← WireGraph.normalize,hu]
    rfl
  · rintro ⟨D,⟨hd,U,hu⟩,rfl⟩
    let L := single N.V D hd
    have h : width L = D := single_width D hd
    have hf : ∃ V : GroupLocal N.G (Box N) K (width L),
        grouped N.G (width L) V = fun x => eval T (readWord N x) := by
      rw [h]
      refine ⟨U,?_⟩
      funext x
      simpa only [view_read] using hu (readWord N x)
    obtain ⟨A,ha⟩ := (fixed_layout L N.G _).mpr hf
    exact ⟨_,inferInstance,inferInstance,L,A,ha,by rw [log_cost_bits,h]⟩

theorem fits_real {T : Tensor K} {p : ℕ} :
    Real N T p ↔ ∃ D, Fits N T D ∧ (∏ e, D e) = p := by
  rw [form]
  constructor
  · rintro ⟨D,hd,A,c,h⟩
    exact ⟨D,⟨hd,A,h⟩,c⟩
  · rintro ⟨D,⟨hd,A,h⟩,c⟩
    exact ⟨D,hd,A,c,h⟩

theorem unit_bridge {T : Tensor K} {p : ℕ} (hp : 0 < p) :
    OptCost N T (fun _ => 1) (bitsOf p) ↔ Best N T p := by
  have h (D : N.E → ℕ) (hd : ∀ e, 0 < D e) :
      Charge N (fun _ => 1) D = bitsOf (∏ e, D e) := by
    simp [Charge,bits_prod Finset.univ D hd]
  constructor
  · rintro ⟨a,l⟩
    obtain ⟨D,hh,eq⟩ := (priced_iff N).mp a
    rw [h D hh.1] at eq
    have pos := Finset.prod_pos (s := Finset.univ) (f := D) (fun e _ => hh.1 e)
    refine ⟨(fits_real N).mpr ⟨D,hh,le_antisymm ((bits_mono pos hp).mp eq.le)
      ((bits_mono hp pos).mp eq.ge)⟩,?_⟩
    intro q hq
    obtain ⟨E,he,rfl⟩ := (fits_real N).mp hq
    refine (bits_mono hp (Finset.prod_pos (fun e _ => he.1 e))).mp (l _ ?_)
    exact (priced_iff N).mpr ⟨E,he,h E he.1⟩
  · rintro ⟨a,l⟩
    obtain ⟨D,hh,rfl⟩ := (fits_real N).mp a
    refine ⟨(priced_iff N).mpr ⟨D,hh,h D hh.1⟩,?_⟩
    intro q hq
    obtain ⟨E,he,rfl⟩ := (priced_iff N).mp hq
    rw [h _ he.1]
    exact (bits_mono hp (Finset.prod_pos (fun e _ => he.1 e))).mpr
      (l _ ((fits_real N).mpr ⟨E,he,rfl⟩))

theorem crossing_cut {C : Type} [DecidableEq C] (col : N.V → C) (l r : N.E → N.V)
    (ends : ∀ v e, N.G v e ↔ v = l e ∨ v = r e)
    (s : Key) (sep : ∀ k, col (N.pos k) = col (N.pos s) ↔ k = s) :
    ∃ cut : Cut N, cut.C = Finset.univ.filter (fun e => col (l e) ≠ col (r e)) := by
  let S := Finset.univ.filter (fun e => col (l e) ≠ col (r e))
  refine ⟨⟨s,fun v => col v = col (N.pos s),S,fun e => col (l e) = col (N.pos s),sep,?_⟩,rfl⟩
  intro v e hv he
  have eq : col (l e) = col (r e) := by
    by_contra hn
    exact he (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
  rcases (ends v e).mp hv with rfl|rfl
  · exact Iff.rfl
  · simp only [eq]

theorem two_bound {R : Type*} [CommRing R] [Nontrivial R] {T : Tensor R}
    {D : N.E → ℕ} (fit : Fits N T D) (ht : cutsFour T)
    {C : Type} [DecidableEq C] (col : N.V → C) (l r : N.E → N.V)
    (ends : ∀ v e, N.G v e ↔ v = l e ∨ v = r e)
    (s : Key) (sep : ∀ k, col (N.pos k) = col (N.pos s) ↔ k = s) :
    (2:ℝ) ≤ ∑ e ∈ Finset.univ.filter (fun e => col (l e) ≠ col (r e)), bitsOf (D e) := by
  obtain ⟨cut,eq⟩ := crossing_cut N col l r ends s sep
  obtain ⟨hd,U,hu⟩ := fit
  rw [← eq]
  simpa only [Nat.cast_ofNat] using cut_bits _ D hd 2 (cut_bound N cut D hd U ht hu)

theorem three_bound {R : Type*} [CommRing R] [Nontrivial R] {D : N.E → ℕ}
    (fit : Fits N (diagonal R) D) (col : N.V → Key) (l r : N.E → N.V)
    (ends : ∀ v e, N.G v e ↔ v = l e ∨ v = r e)
    (sep : ∀ k, col (N.pos k) = k) :
    (4:ℝ) ≤ ∑ e ∈ Finset.univ.filter (fun e => col (l e) ≠ col (r e)), bitsOf (D e) := by
  obtain ⟨hd,U,hu⟩ := fit
  simpa only [Nat.cast_ofNat] using cut_bits _ D hd 4
    (partition_bound N col l r sep ends D hd U hu)

theorem priced_route {R : Type*} [CommRing R] (T : Tensor R)
    (r : Route N) (w : N.E → ℝ) :
    Priced N T w (2 * ∑ e ∈ r.S, w e) := by
  refine (priced_iff _).mpr ⟨size N r,⟨?_,table N r T,table_eval N r T⟩,?_⟩
  · intro e
    unfold size
    split <;> decide
  · have four : bitsOf 4 = 2 := by simpa using power_bits 2
    have one : bitsOf 1 = 0 := by simpa using power_bits 0
    have t : (∑ e ∈ r.S, w e) = ∑ e, if e ∈ r.S then w e else 0 := by
      rw [← Finset.sum_filter]
      simp
    rw [Charge,t,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : e ∈ r.S <;> simp [size,he,four,one,mul_comm]

theorem priced_pair {w : N.E → ℝ} {T : Tensor K} (h : Fits N T (fun _ => 2)) :
    Priced N T w (∑ e, w e) := by
  refine (priced_iff _).mpr ⟨_,h,?_⟩
  have b : bitsOf 2 = 1 := by simpa using power_bits 1
  simp [Charge,b]

end TriangleGap.Branch
