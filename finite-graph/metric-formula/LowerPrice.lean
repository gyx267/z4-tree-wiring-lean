import Weighted
import LowerRounding

/-!
Real tariffs for both product and integer cut programs, and the map from
actual ordinary wire representations. No network coding sufficiency is
assumed. All logarithms are in base two.
-/
noncomputable section
open scoped BigOperators Classical
namespace TriangleGap.Branch.Lower

variable {N : Net} {l r : N.E → N.V} {D k : N.E → ℕ}
  {w : N.E → ℝ} {R : Type*} [CommRing R] [Nontrivial R]

theorem from_fit (ends : ∀ v e, N.G v e ↔ v = l e ∨ v = r e)
    (fit : Fits N (diagonal R) D) : ProductCuts l r N.pos D := by
  obtain ⟨hd,U,hu⟩ := fit
  refine ⟨hd,?_,?_⟩
  · rintro b ⟨i,sep⟩
    obtain ⟨cut,eq⟩ := crossing_cut N b l r ends i sep
    unfold width
    rw [← eq]
    exact cut_bound N cut D hd U (diagonal_cuts R) hu
  · exact fun c hc => partition_bound N c l r hc ends D hd U hu

theorem bits_bound (a b d : ℕ) (hd : 0 < d) (h : (2:ℕ)^a * 2^b ≤ d*d) :
    (a:ℝ) + (b:ℝ) ≤ bitsOf d + bitsOf d := by
  rw [← pow_add] at h
  have bound := (bits_mono (by positivity : 0 < (2:ℕ)^(a+b)) (Nat.mul_pos hd hd)).mpr h
  rw [power_bits,Nat.cast_add] at bound
  have mul : bitsOf (d*d) = bitsOf d + bitsOf d := by
    have nz : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    simp only [bitsOf,Nat.cast_mul,Real.log_mul nz nz,add_div]
  exact bound.trans_eq mul

theorem round_cost (hw : ∀ e, 0 ≤ w e) (h : ProductCuts l r N.pos D) :
    ∃ k, UnitCuts l r N.pos k ∧ (∑ e, w e * (k e : ℝ)) ≤ Charge N w D := by
  obtain ⟨a,b,ha,hb,prod⟩ := round_both h
  have avg : (∑ e, w e * (a e : ℝ)) + (∑ e, w e * (b e : ℝ)) ≤
      Charge N w D + Charge N w D := by
    unfold Charge
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro e _
    rw [← mul_add,← mul_add]
    exact mul_le_mul_of_nonneg_left (bits_bound _ _ _ (h.1 e) (prod e)) (hw e)
  by_cases ca : (∑ e, w e * (a e : ℝ)) ≤ Charge N w D
  · exact ⟨a,ha,ca⟩
  · refine ⟨b,hb,?_⟩
    linarith

theorem round_fit (ends : ∀ v e, N.G v e ↔ v = l e ∨ v = r e) (hw : ∀ e, 0 ≤ w e)
    (fit : Fits N (diagonal R) D) :
    ∃ k, UnitCuts l r N.pos k ∧ (∑ e, w e * (k e : ℝ)) ≤ Charge N w D :=
  round_cost hw (from_fit ends fit)

theorem round_priced (ends : ∀ v e, N.G v e ↔ v = l e ∨ v = r e) (hw : ∀ e, 0 ≤ w e)
    {p : ℝ} (priced : Priced N (diagonal R) w p) :
    ∃ k, UnitCuts l r N.pos k ∧ (∑ e, w e * (k e : ℝ)) ≤ p := by
  obtain ⟨D,fit,rfl⟩ := (priced_iff N).mp priced
  exact round_fit ends hw fit

theorem charged_units : Charge N w (fun e => 2^k e) = ∑ e, w e * (k e : ℝ) := by
  simp only [Charge,power_bits]

theorem power_cut {V E C : Type} [Fintype E] [DecidableEq C] (u v : E → V)
    (j : E → ℕ) (c : V → C) :
    width u v (fun e => 2^j e) c = 2 ^ cap u v j c := by
  rw [width,cap_filter,Finset.prod_pow_eq_pow_sum]

theorem powers_iff {V E : Type} [Fintype E] {u v : E → V} {p : Ink → V}
    {j : E → ℕ} (bd : ∀ e, j e ≤ 2) :
    UnitCuts u v p j ↔ ProductCuts u v p (fun e => 2 ^ j e) := by
  simp only [UnitCuts,DoubleCuts,ProductCuts,power_cut,show (4:ℕ) = 2^2 by decide,
    show (16:ℕ) = 2^(2^2) by decide,Nat.pow_le_pow_iff_right (by decide : 1 < 2)]
  exact ⟨fun h => ⟨fun _ => Nat.pow_pos (by decide),h.2⟩,fun h => ⟨bd,h.2⟩⟩

theorem split_or_constant : ∀ a b c : Bool, (a = b ∧ a = c) ∨
    (b ≠ a ∧ c ≠ a) ∨ (a ≠ b ∧ c ≠ b) ∨ (a ≠ c ∧ b ≠ c) := by decide

theorem split_from_separation {V : Type} {p : Ink → V} (c : V → Bool)
    (hc : ∃ i j, c (p i) ≠ c (p j)) : Split p c := by
  have cases : ∀ j : Ink, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases split_or_constant (c (p 0)) (c (p 1)) (c (p 2)) with
    ⟨ab,ac⟩|⟨ba,ca⟩|⟨ab,cb⟩|⟨ac,bc⟩
  · obtain ⟨i,j,hne⟩ := hc
    exfalso
    apply hne
    rcases cases i with rfl|rfl|rfl <;> rcases cases j with rfl|rfl|rfl <;> simp [← ab,← ac]
  · refine ⟨0,fun j => ?_⟩
    rcases cases j with rfl|rfl|rfl <;> simp [ba,ca]
  · refine ⟨1,fun j => ?_⟩
    rcases cases j with rfl|rfl|rfl <;> simp [ab,cb]
  · refine ⟨2,fun j => ?_⟩
    rcases cases j with rfl|rfl|rfl <;> simp [ac,bc]

theorem two_card (h : UnitCuts l r N.pos (fun _ => 1)) (c : N.V → Bool)
    (hc : ∃ i j, c (N.pos i) ≠ c (N.pos j)) :
    2 ≤ (Finset.univ.filter (fun e => c (l e) ≠ c (r e))).card := by
  simpa [cap_filter] using h.2.1 c (split_from_separation c hc)

theorem three_card (h : UnitCuts l r N.pos (fun _ => 1)) (c : N.V → Ink)
    (hc : Triple N.pos c) :
    4 ≤ (Finset.univ.filter (fun e => c (l e) ≠ c (r e))).card := by
  simpa [cap_filter] using h.2.2 c hc

/-- Every feasible product-cut instance has a minimum attained at binary
powers no larger than four, independently of realizability. -/
theorem cut_minimum (hw : ∀ e, 0 ≤ w e) (h : ProductCuts l r N.pos D) :
    ∃ k, UnitCuts l r N.pos k ∧ ProductCuts l r N.pos (fun e => 2 ^ k e) ∧
      ∀ D', ProductCuts l r N.pos D' → (∑ e, w e * (k e : ℝ)) ≤ Charge N w D' := by
  let family := Finset.univ.filter
    (fun a : N.E → Fin 3 => UnitCuts l r N.pos (fun e => (a e).val))
  let objective := fun a : N.E → Fin 3 => ∑ e, w e * ((a e).val : ℝ)
  have small (D' : N.E → ℕ) (hp : ProductCuts l r N.pos D') :
      ∃ a ∈ family, objective a ≤ Charge N w D' := by
    obtain ⟨k,hk,bound⟩ := round_cost hw hp
    exact ⟨fun e => ⟨k e,Nat.lt_succ_of_le (hk.1 e)⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩,bound⟩
  obtain ⟨b,hb,_⟩ := small _ h
  obtain ⟨a,ha,minimal⟩ := Finset.exists_min_image family objective ⟨b,hb⟩
  have hk := (Finset.mem_filter.mp ha).2
  refine ⟨_,hk,(powers_iff hk.1).mp hk,?_⟩
  intro D' hp
  obtain ⟨z,hz,hlt⟩ := small _ hp
  exact (minimal z hz).trans hlt

end TriangleGap.Branch.Lower
