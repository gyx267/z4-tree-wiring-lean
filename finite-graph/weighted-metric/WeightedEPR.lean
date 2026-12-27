import MetricLower

/-!
AI-developed independent completion of the weighted EPR distance theorem.
All graph distances below are defined by finite reachable edge sets; a
minimum admits a trail of equal weight, including zero-weight cases.
-/
noncomputable section
open scoped BigOperators Classical
open WireGraph

namespace TriangleGap.Branch
open Attach

namespace RealDistance

variable (N : Net) (w : N.E → ℝ)
variable (hw : ∀ e, 0 ≤ w e) (hc : Connected N)

noncomputable def weight (S : Finset N.E) : ℝ := ∑ e ∈ S, w e

include hw in
theorem weight_le {S T : Finset N.E} (h : S ⊆ T) :
    weight N w S ≤ weight N w T := by
  exact Finset.sum_le_sum_of_subset_of_nonneg h (by intro e _ _; exact hw e)

include hw in
theorem weight_union (S T : Finset N.E) :
    weight N w (S ∪ T) ≤ weight N w S + weight N w T := by
  unfold weight
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun e _ => hw e)

include hc in
theorem minimum_exists (x y : N.V) :
    ∃ S : Finset N.E, Reach N S x y ∧
      ∀ T : Finset N.E, Reach N T x y → weight N w S ≤ weight N w T := by
  let F := Finset.univ.filter (fun S : Finset N.E => Reach N S x y)
  obtain ⟨S,hs,lo⟩ := Finset.exists_min_image F (weight N w)
    ⟨Finset.univ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc x y⟩⟩
  exact ⟨S,(Finset.mem_filter.mp hs).2,fun T h =>
    lo T (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)⟩

def support (x y : N.V) : Finset N.E := (minimum_exists N w hc x y).choose

theorem support_reach (x y : N.V) : Reach N (support N w hc x y) x y :=
  (minimum_exists N w hc x y).choose_spec.1

def dist (x y : N.V) : ℝ := weight N w (support N w hc x y)

theorem dist_le {x y : N.V} {S : Finset N.E} (h : Reach N S x y) :
    dist N w hc x y ≤ weight N w S :=
  (minimum_exists N w hc x y).choose_spec.2 S h

include hw in
theorem dist_nn (x y : N.V) : 0 ≤ dist N w hc x y :=
  Finset.sum_nonneg fun e _ => hw e

include hw in
theorem dist_zero (x : N.V) : dist N w hc x x = 0 := by
  apply le_antisymm _ (dist_nn N w hw hc x x)
  simpa [weight] using dist_le N w hc (show Reach N ∅ x x from ⟨0,.nil⟩)

theorem dist_sym (x y : N.V) : dist N w hc x y = dist N w hc y x :=
  le_antisymm (dist_le N w hc (support_reach N w hc y x).rev)
    (dist_le N w hc (support_reach N w hc x y).rev)

include hw in
theorem dist_tri (x y z : N.V) :
    dist N w hc x z ≤ dist N w hc x y + dist N w hc y z := by
  let S := support N w hc x y
  let T := support N w hc y z
  have a : Reach N (S ∪ T) x y := (support_reach N w hc x y).mono Finset.subset_union_left
  have b : Reach N (S ∪ T) y z := (support_reach N w hc y z).mono Finset.subset_union_right
  exact (dist_le N w hc (a.trans b)).trans (weight_union N w hw S T)

theorem dist_link (e : N.E) (x y : N.V) (hx : N.G x e) (hy : N.G y e) :
    dist N w hc x y ≤ w e := by
  simpa [weight] using dist_le N w hc
    (show Reach N {e} x y from ⟨1,.step .nil e (Finset.mem_singleton_self e) hx hy⟩)

end RealDistance

variable {N : Net}

theorem Fed.mono {S T : Finset N.E} {c : N.E → Key} {e : N.E}
    (h : Fed N S c e) (sub : S ⊆ T) : Fed N T c e := by
  induction h with
  | start e he hv => exact .start e (sub he) hv
  | next e f v _ he eq a b ih => exact .next e f v ih (sub he) eq a b

theorem Trail.fed {a : Key} {S : Finset N.E} {y : N.V}
    (t : Trail N (N.pos a) S y) :
    (∀ e ∈ S, Fed N S (fun _ => a) e) ∧
    (y = N.pos a ∨ ∃ e ∈ S, N.G y e) := by
  induction t with
  | nil => simp
  | @step u v U t e he neq hu hv ih =>
    have new : Fed N (insert e U) (fun _ => a) e := by
      rcases ih.2 with eq|⟨f,hf,huf⟩
      · exact .start e (Finset.mem_insert_self ..) (eq ▸ hu)
      · exact .next e f u ((ih.1 f hf).mono (Finset.subset_insert _ _))
          (Finset.mem_insert_self ..) rfl hu huf
    refine ⟨?_,.inr ⟨e,Finset.mem_insert_self ..,hv⟩⟩
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl|hf
    · exact new
    · exact (ih.1 f hf).mono (Finset.subset_insert _ _)

noncomputable def Trail.lane {a b : Key} {S : Finset N.E}
    (t : Trail N (N.pos a) S (N.pos b)) : Lane N a b :=
  ⟨S,t.fed.1,t.fed.2.imp Eq.symm id⟩

theorem weighted_lane_exists (N : Net) (w : N.E → ℝ)
    (hw : ∀ e, 0 ≤ w e) (hc : Connected N) (a b : Key) :
    ∃ l : Lane N a b, RealDistance.weight N w l.S = RealDistance.dist N w hc (N.pos a) (N.pos b) := by
  obtain ⟨U,sub,t⟩ := (RealDistance.support_reach N w hc (N.pos a) (N.pos b)).trail
  refine ⟨t.lane,?_⟩
  exact le_antisymm (RealDistance.weight_le N w hw sub)
    (RealDistance.dist_le N w hc ⟨_,t.walk⟩)

variable (N : Net) {K : Type*} [CommRing K] {T U : Tensor K}

theorem fits_multiply {d f : N.E → ℕ} (h : Fits N T d) (g : Fits N U f) :
    Fits N (fun x y z => T x y z * U x y z) (fun e => d e * f e) := by
  obtain ⟨hd,A,hA⟩ := h
  obtain ⟨hf,B,hB⟩ := g
  let C : Tables N (fun e => d e * f e) K := fun v x u =>
    A v x (fun e => ((@finProdFinEquiv (d e.val) (f e.val)).symm (u e)).1) *
    B v x (fun e => ((@finProdFinEquiv (d e.val) (f e.val)).symm (u e)).2)
  refine ⟨fun e => Nat.mul_pos (hd e) (hf e),C,?_⟩
  intro w
  change _ = eval T w * eval U w
  rw [← hA,← hB]
  unfold grouped
  rw [← Equiv.sum_comp (zipLabels N d f),Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  simp only [C,zipLabels,Equiv.coe_fn_mk,Equiv.symm_apply_apply,Finset.prod_mul_distrib]

theorem fits_lane (R : Type*) [CommRing R] (a z : Key) (l : Lane N a z)
    (u v : Letter → Fin 2) :
    Fits N (fun x y t => if u (triple x y t a) = v (triple x y t z)
      then (1 : R) else 0) (bits N l) := by
  let A : Tables N (bits N l) R := fun i x g =>
    if ∃ t, test N l u v i x g t then 1 else 0
  refine ⟨?_,A,?_⟩
  · intro e
    unfold bits
    split <;> decide
  · intro w
    unfold grouped eval
    simp only [A,triple_eta,Finset.prod_boole,Finset.mem_univ,forall_true_left]
    rw [Fintype.sum_eq_single (broadcast N l (u (w a)))]
    · by_cases h : u (w a) = v (w z)
      · exact (if_pos ((signal N l u v w (broadcast N l (u (w a)))).mpr ⟨rfl,h⟩)).trans (if_pos h).symm
      · exact (if_neg (fun t => h (((signal N l u v w (broadcast N l (u (w a)))).mp t).2))).trans (if_neg h).symm
    · intro f hf
      exact if_neg (fun h => hf (((signal N l u v w f).mp h).1))

theorem fits_epr (R : Type*) [CommRing R] (ab : Lane N 0 1) (ac : Lane N 0 2)
    (bc : Lane N 1 2) :
    Fits N (epr R) (fun e => bits N ab e * bits N ac e * bits N bc e) := by
  have h := fits_multiply N (fits_multiply N (fits_lane N R 0 1 ab eHi eHi)
    (fits_lane N R 0 2 ac eLo eHi)) (fits_lane N R 1 2 bc eLo eLo)
  convert h using 1
  funext x y z
  change (if eHi x = eHi y ∧ eLo x = eHi z ∧ eLo y = eLo z then (1:R) else 0) =
    (if eHi x = eHi y then 1 else 0) * (if eLo x = eHi z then 1 else 0) *
      (if eLo y = eLo z then 1 else 0)
  split_ifs <;> simp_all

theorem bits_mul {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    bitsOf (x*y) = bitsOf x + bitsOf y := by
  unfold bitsOf
  rw [Nat.cast_mul,Real.log_mul (by exact_mod_cast hx.ne') (by exact_mod_cast hy.ne'),add_div]

theorem charge_mul (w : N.E → ℝ) (d f : N.E → ℕ)
    (hd : ∀ e, 0 < d e) (hf : ∀ e, 0 < f e) :
    Charge N w (fun e => d e * f e) = Charge N w d + Charge N w f := by
  unfold Charge
  simp_rw [bits_mul (hd _) (hf _),mul_add,Finset.sum_add_distrib]

theorem bits_positive {a z : Key} (l : Lane N a z) (e : N.E) : 0 < bits N l e := by
  unfold bits
  split <;> decide

theorem charge_lane (w : N.E → ℝ) {a z : Key} (l : Lane N a z) :
    Charge N w (bits N l) = RealDistance.weight N w l.S := by
  have one : bitsOf 1 = 0 := by simpa using power_bits 0
  have two : bitsOf 2 = 1 := by simpa using power_bits 1
  unfold Charge RealDistance.weight
  rw [show l.S = Finset.univ.filter (fun e => e ∈ l.S) by simp,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : e ∈ l.S <;> simp [bits,he,one,two]

theorem priced_epr_routes (R : Type*) [CommRing R] (w : N.E → ℝ)
    (ab : Lane N 0 1) (ac : Lane N 0 2) (bc : Lane N 1 2) :
    Priced N (epr R) w (RealDistance.weight N w ab.S + RealDistance.weight N w ac.S +
      RealDistance.weight N w bc.S) := by
  refine (priced_iff _).mpr ⟨_,fits_epr N R ab ac bc,?_⟩
  rw [charge_mul N w _ _ (fun e => Nat.mul_pos (bits_positive N ab e) (bits_positive N ac e))
    (bits_positive N bc),charge_mul N w _ _ (bits_positive N ab) (bits_positive N ac),
    charge_lane,charge_lane,charge_lane]

/-- EPR exact weighted log-cost on an arbitrary connected finite binary
incidence graph, with zero rates and co-located terminals allowed. -/
theorem weighted_epr_exact (R : Type*) [CommRing R] [Nontrivial R]
    (w : N.E → ℝ) (hw : ∀ e, 0 ≤ w e) (hc : Connected N)
    (l r : N.E → N.V) (ends : ∀ v e, N.G v e ↔ v = l e ∨ v = r e) :
    OptCost N (epr R) w (RealDistance.dist N w hc (N.pos 0) (N.pos 1) +
      RealDistance.dist N w hc (N.pos 0) (N.pos 2) +
      RealDistance.dist N w hc (N.pos 1) (N.pos 2)) := by
  obtain ⟨ab,hab⟩ := weighted_lane_exists N w hw hc 0 1
  obtain ⟨ac,hac⟩ := weighted_lane_exists N w hw hc 0 2
  obtain ⟨bc,hbc⟩ := weighted_lane_exists N w hw hc 1 2
  constructor
  · simpa only [hab,hac,hbc] using priced_epr_routes N R w ab ac bc
  · intro p hp
    obtain ⟨D,hD,rfl⟩ := (priced_iff N).mp hp
    exact weighted_perimeter_bound N w l r ends hw (RealDistance.dist N w hc)
      (RealDistance.dist_zero N w hw hc) (RealDistance.dist_sym N w hc)
      (RealDistance.dist_tri N w hw hc)
      (fun e => RealDistance.dist_link N w hc e _ _
        ((ends (l e) e).mpr (.inl rfl)) ((ends (r e) e).mpr (.inr rfl)))
      (epr_cuts R) hD

end TriangleGap.Branch
