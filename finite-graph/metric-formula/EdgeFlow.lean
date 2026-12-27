import PlacementLower
import LowerPrice
noncomputable section
open scoped BigOperators Classical
namespace TriangleGap.Branch.Placement.EdgeFlow

variable {N : Net} (l r : N.E → N.V)

noncomputable def src (e : N.E) (d : Bool) := if d then r e else l e
noncomputable def dst (e : N.E) (d : Bool) := if d then l e else r e
noncomputable def sign (d : Bool) : ℤ := if d then -1 else 1

inductive DWalk (allowed : N.E → Bool → Prop) (S : Finset N.E) (x : N.V) :
    N.V → Prop
  | nil : DWalk allowed S x x
  | step {y z} (w : DWalk allowed S x y) (e : N.E) (he : e ∈ S)
      (d : Bool) (ha : allowed e d) (hy : y = src l r e d) (hz : z = dst l r e d) :
      DWalk allowed S x z

variable {l r}
variable {allowed : N.E → Bool → Prop} {S T : Finset N.E} {x y : N.V}

theorem DWalk.first (h : DWalk l r allowed S x y) (T : Finset N.E) :
    DWalk l r allowed (S \ T) x y ∨
      ∃ e ∈ T, ∃ d, DWalk l r allowed (S \ T) x (src l r e d) := by
  induction h with
  | nil => exact .inl .nil
  | step _ e he d ha hy hz ih =>
    rcases ih with h|h
    · by_cases ht : e ∈ T
      · exact .inr ⟨e,ht,d,hy ▸ h⟩
      · exact .inl (h.step e (Finset.mem_sdiff.mpr ⟨he,ht⟩) d ha hy hz)
    · exact .inr h

inductive DTrail (l r : N.E → N.V) (allowed : N.E → Bool → Prop) (x : N.V) :
    Finset N.E → N.V → Prop
  | nil : DTrail l r allowed x ∅ x
  | step {U : Finset N.E} {y z : N.V} (w : DTrail l r allowed x U y)
      (e : N.E) (he : e ∉ U) (d : Bool) (ha : allowed e d)
      (hy : y = src l r e d) (hz : z = dst l r e d) :
      DTrail l r allowed x (insert e U) z

theorem DWalk.trail (h : DWalk l r allowed S x y) :
    ∃ U ⊆ S, DTrail l r allowed x U y := by
  induction S using Finset.strongInductionOn generalizing y with
  | _ S ih =>
    cases h with
    | nil => exact ⟨∅,Finset.empty_subset _, .nil⟩
    | @step a b w e he d ha hy hz =>
      have sub : S \ {e} ⊂ S := by
        refine ⟨Finset.sdiff_subset,fun hh => ?_⟩
        exact (Finset.mem_sdiff.mp (hh he)).2 (Finset.mem_singleton_self e)
      rcases (DWalk.first (DWalk.step w e he d ha hy hz) {e}) with g|⟨u,hu,c,g⟩
      · obtain ⟨U,hU,t⟩ := ih _ sub g
        exact ⟨U,hU.trans sub.1,t⟩
      · rw [Finset.mem_singleton] at hu
        subst u
        obtain ⟨U,hU,t⟩ := ih _ sub g
        by_cases eq : src l r e c = y
        · exact ⟨U,hU.trans sub.1,eq ▸ t⟩
        have hsrc : src l r e c = src l r e d := by
          cases c <;> cases d <;> simp_all [src,dst]
        have hn : e ∉ U := fun hh =>
          (Finset.mem_sdiff.mp (hU hh)).2 (Finset.mem_singleton_self e)
        exact ⟨insert e U,Finset.insert_subset he (hU.trans sub.1),t.step e hn d ha hsrc hz⟩

noncomputable def delta (b : N.V → Bool) (v : N.V) : ℤ := if b v then 1 else 0

noncomputable def contrib (l r : N.E → N.V) (f : N.E → ℤ) (b : N.V → Bool) (e : N.E) :=
  f e * (delta b (l e) - delta b (r e))

noncomputable def net (l r : N.E → N.V) (S : Finset N.E) (f : N.E → ℤ) (b : N.V → Bool) :=
  ∑ e ∈ S, contrib l r f b e

theorem DTrail.flow {U : Finset N.E} (t : DTrail l r allowed x U y) :
    ∃ f : N.E → ℤ, (∀ e∈U, ∃ d, f e = sign d ∧ allowed e d) ∧
      (∀ e∉U, f e = 0) ∧
      ∀ b, net l r U f b = delta b x - delta b y := by
  induction t with
  | nil => exact ⟨fun _ => 0, by simp, by simp, by simp [net]⟩
  | @step U v z t e he d ha hy hz ih =>
    obtain ⟨f,hmem,hnmem,hnet⟩ := ih
    let g := Function.update f e (sign d)
    refine ⟨g,?_,?_,?_⟩
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl|hu
      · exact ⟨d,by simp [g],ha⟩
      · obtain ⟨c,hc,hca⟩ := hmem u hu
        exact ⟨c,by simpa [g,show u ≠ e from fun h => he (h ▸ hu)] using hc,hca⟩
    · intro u hu
      have hn : u ∉ U := fun hm => hu (Finset.mem_insert_of_mem hm)
      have hne : u ≠ e := fun h => hu (h ▸ Finset.mem_insert_self _ _)
      simpa [g,hne] using hnmem u hn
    · intro b
      rw [net,Finset.sum_insert he]
      have hs : (∑ u ∈ U, contrib l r g b u) = net l r U f b := by
        unfold net
        apply Finset.sum_congr rfl
        intro u hu
        simp [contrib,g,show u ≠ e from fun h => he (h ▸ hu)]
      rw [hs,hnet]
      simp only [contrib,g,Function.update_self]
      cases d <;> simp_all [sign,src,dst]

theorem net_extend {U : Finset N.E} {f : N.E → ℤ} (hU : U ⊆ S)
    (hz : ∀ e ∉ U, f e = 0) (b : N.V → Bool) :
    net l r S f b = net l r U f b := by
  unfold net
  symm
  apply Finset.sum_subset hU
  intro e _ he
  simp [contrib,hz e he]

theorem net_add (f g : N.E → ℤ) (b : N.V → Bool) :
    net l r S (fun e => f e + g e) b = net l r S f b + net l r S g b := by
  simp only [net, contrib, add_mul, Finset.sum_add_distrib]

theorem net_sub (f g : N.E → ℤ) (b : N.V → Bool) :
    net l r S (fun e => f e - g e) b = net l r S f b - net l r S g b := by
  simp only [net, contrib, sub_mul, Finset.sum_sub_distrib]

noncomputable def reachColor (l r : N.E → N.V) (allowed : N.E → Bool → Prop)
    (S : Finset N.E) (x : N.V) (v : N.V) : Bool :=
  if DWalk l r allowed S x v then true else false

theorem reachColor_source : reachColor l r allowed S x x = true := by
  simp [reachColor,show DWalk l r allowed S x x from .nil]

theorem reachColor_closed (e : N.E) (he : e ∈ S) (d : Bool)
    (hs : reachColor l r allowed S x (src l r e d) = true)
    (ht : reachColor l r allowed S x (dst l r e d) = false) :
    ¬ allowed e d := by
  intro ha
  have h : DWalk l r allowed S x (src l r e d) := by simpa [reachColor] using hs
  have g := h.step e he d ha rfl rfl
  simp [reachColor,g] at ht

noncomputable def sep (T : N.V → Prop) (x : N.V) (b : N.V → Bool) :=
    b x = true ∧ ∀ v, T v → b v = false

noncomputable def flowValue (l r : N.E → N.V) (S : Finset N.E) (T : N.V → Prop)
    (x : N.V) (f : N.E → ℤ) (value : ℤ) :=
  ∀ b, sep T x b → net l r S f b = value

theorem no_path_sep {T : N.V → Prop} (h : ¬ ∃ y, T y ∧ DWalk l r allowed S x y) :
    sep T x (reachColor l r allowed S x) := by
  refine ⟨reachColor_source,?_⟩
  intro v hv
  have hn : ¬ DWalk l r allowed S x v := fun w => h ⟨v,hv,w⟩
  simp [reachColor,hn]

theorem DTrail.reach (ends : ∀ v e, N.G v e ↔ v = l e ∨ v = r e)
    {U : Finset N.E} (t : DTrail l r allowed x U y) : Reach N U x y := by
  induction t with
  | nil => exact ⟨0,.nil⟩
  | @step U v z t e he d ha hy hz ih =>
    apply (ih.mono (Finset.subset_insert _ _)).step e (Finset.mem_insert_self _ _)
    · apply (ends _ _).mpr
      cases d <;> simp_all [src]
    · apply (ends _ _).mpr
      cases d <;> simp_all [dst]

theorem path_flow {T : N.V → Prop} (h : ∃ y, T y ∧ DWalk l r allowed S x y) :
    ∃ y, T y ∧ ∃ U ⊆ S, ∃ f : N.E → ℤ,
      DTrail l r allowed x U y ∧
      (∀ e∈U, ∃ d, f e = sign d ∧ allowed e d) ∧
      (∀ e∉U, f e = 0) ∧ flowValue l r S T x f 1 := by
  obtain ⟨y,hy,h⟩ := h
  obtain ⟨U,hU,t⟩ := h.trail
  obtain ⟨f,hm,hz,hf⟩ := t.flow
  refine ⟨y,hy,U,hU,f,t,hm,hz,?_⟩
  intro b hb
  rw [net_extend hU hz, hf]
  simp [delta,hb.1,hb.2 y hy]

noncomputable def cut (l r : N.E → N.V) (S : Finset N.E) (b : N.V → Bool) :=
  S.filter (fun e => b (l e) ≠ b (r e))

noncomputable def Through (l r : N.E → N.V) (T : N.V → Prop) (e : N.E) (d : Bool) :=
  ¬ T (src l r e d)

noncomputable def Residual (l r : N.E → N.V) (T : N.V → Prop) (f : N.E → ℤ)
    (e : N.E) (d : Bool) :=
  Through l r T e d ∧ (if d then -1 < f e else f e < 1)

noncomputable def Positive (l r : N.E → N.V) (T : N.V → Prop) (f : N.E → ℤ)
    (e : N.E) (d : Bool) :=
  Through l r T e d ∧ f e = sign d

theorem residual_exists {T : N.V → Prop} {f : N.E → ℤ} {v : ℤ}
    (bd : ∀ e, -1 ≤ f e ∧ f e ≤ 1)
    (hf : flowValue l r S T x f v)
    (hc : ∀ b, sep T x b → v < ((cut l r S b).card : ℤ)) :
    ∃ y, T y ∧ DWalk l r (Residual l r T f) S x y := by
  by_contra h
  let b := reachColor l r (Residual l r T f) S x
  have hb : sep T x b := no_path_sep h
  have hcut : net l r S f b = ((cut l r S b).card : ℤ) := by
    unfold net cut
    calc
      _ = ∑ e ∈ S, if b (l e) ≠ b (r e) then (1 : ℤ) else 0 := by
        apply Finset.sum_congr rfl
        intro e he
        have hn (d : Bool) (hs : b (src l r e d) = true)
            (ht : b (dst l r e d) = false) :
            ¬ (if d then -1 < f e else f e < 1) := by
          intro hr
          exact reachColor_closed e he d hs ht
            ⟨fun hT => by rw [hb.2 _ hT] at hs; contradiction,hr⟩
        have heq (hl : b (l e) = true) (hr : b (r e) = false) : f e = 1 := by
          have hh := hn false (by simpa [src] using hl) (by simpa [dst] using hr)
          simp at hh
          have := bd e
          omega
        have heq' (hl : b (l e) = false) (hr : b (r e) = true) : f e = -1 := by
          have hh := hn true (by simpa [src] using hr) (by simpa [dst] using hl)
          simp at hh
          have := bd e
          omega
        cases hl : b (l e) <;> cases hr : b (r e)
        · simp [contrib,delta,hl,hr]
        · simp [contrib,delta,hl,hr,heq' hl hr]
        · simp [contrib,delta,hl,hr,heq hl hr]
        · simp [contrib,delta,hl,hr]
      _ = _ := by rw [← Finset.sum_filter]; simp
  rw [hf b hb] at hcut
  exact (lt_irrefl v) (hcut.symm ▸ hc b hb)

theorem positive_exists {T : N.V → Prop} {f : N.E → ℤ} {v : ℤ}
    (bd : ∀ e, -1 ≤ f e ∧ f e ≤ 1)
    (hf : flowValue l r S T x f v) (hv : 0 < v) :
    ∃ y, T y ∧ DWalk l r (Positive l r T f) S x y := by
  by_contra h
  let b := reachColor l r (Positive l r T f) S x
  have hb : sep T x b := no_path_sep h
  have hn : net l r S f b ≤ 0 := by
    unfold net
    apply Finset.sum_nonpos
    intro e he
    have hne (d : Bool) (hs : b (src l r e d) = true)
        (ht : b (dst l r e d) = false) : f e ≠ sign d := by
      intro hr
      exact reachColor_closed e he d hs ht
        ⟨fun hT => by rw [hb.2 _ hT] at hs; contradiction,hr⟩
    have hn0 (hl : b (l e) = true) (hr : b (r e) = false) : f e ≤ 0 := by
      have hh := hne false (by simpa [src] using hl) (by simpa [dst] using hr)
      simp [sign] at hh
      have := bd e
      omega
    have hn1 (hl : b (l e) = false) (hr : b (r e) = true) : 0 ≤ f e := by
      have hh := hne true (by simpa [src] using hr) (by simpa [dst] using hl)
      simp [sign] at hh
      have := bd e
      omega
    cases hl : b (l e) <;> cases hr : b (r e)
    · simp [contrib,delta,hl,hr]
    · simpa [contrib,delta,hl,hr] using hn1 hl hr
    · simpa [contrib,delta,hl,hr] using hn0 hl hr
    · simp [contrib,delta,hl,hr]
  rw [hf b hb] at hn
  omega

theorem DTrail.mono_allowed {U : Finset N.E} {allowed' : N.E → Bool → Prop}
    (t : DTrail l r allowed x U y) (h : ∀ e d, allowed e d → allowed' e d) :
    DTrail l r allowed' x U y := by
  induction t with
  | nil => exact .nil
  | step _ e he d ha hy hz ih => exact .step ih e he d (h _ _ ha) hy hz

theorem two_directed_trails (T : N.V → Prop)
    (hc : ∀ b, sep T x b → 2 ≤ (cut l r S b).card) :
    ∃ y z, T y ∧ T z ∧ ∃ U V, U ⊆ S ∧ V ⊆ S ∧ Disjoint U V ∧
      DTrail l r (Through l r T) x U y ∧ DTrail l r (Through l r T) x V z := by
  have h0 : flowValue l r S T x (fun _ => 0) 0 := by
    intro b _
    simp [net,contrib]
  have b0 : ∀ e : N.E, (-1:ℤ) ≤ 0 ∧ (0:ℤ) ≤ 1 := by simp
  have h1 := residual_exists b0 h0 (fun b hb => by have := hc b hb; exact_mod_cast (show 0 < (cut l r S b).card by omega))
  obtain ⟨p,hp,P,hP,f,tf,fm,fz,fv⟩ := path_flow h1
  have fb : ∀ e, -1 ≤ f e ∧ f e ≤ 1 := by
    intro e
    by_cases he : e ∈ P
    · obtain ⟨d,hd,_⟩ := fm e he
      cases d <;> simp [hd,sign]
    · simp [fz e he]
  have h2 := residual_exists fb fv (fun b hb => by have := hc b hb; exact_mod_cast (show 1 < (cut l r S b).card by omega))
  obtain ⟨q,hq,Q,hQ,g,tg,gm,gz,gv⟩ := path_flow h2
  let a := fun e => f e + g e
  have ab : ∀ e, -1 ≤ a e ∧ a e ≤ 1 := by
    intro e
    by_cases he : e ∈ Q
    · obtain ⟨d,hd,ha⟩ := gm e he
      have hb := fb e
      cases d <;> simp [a,hd,sign,Residual] at * <;> omega
    · simpa [a,gz e he] using fb e
  have av : flowValue l r S T x a 2 := by
    intro b hb
    dsimp [a]
    rw [net_add,fv b hb,gv b hb]
    norm_num
  obtain ⟨y,hy,U,hU,u,tu,um,uz,uv⟩ := path_flow (positive_exists ab av (by norm_num))
  let a' := fun e => a e - u e
  have a'b : ∀ e, -1 ≤ a' e ∧ a' e ≤ 1 := by
    intro e
    by_cases he : e ∈ U
    · obtain ⟨d,hd,ha⟩ := um e he
      have h := ha.2
      simp [a',hd,h]
    · simpa [a',uz e he] using ab e
  have a'v : flowValue l r S T x a' 1 := by
    intro b hb
    dsimp [a']
    rw [net_sub,av b hb,uv b hb]
    norm_num
  obtain ⟨z,hz,V,hV,v,tv,vm,vz,vv⟩ := path_flow (positive_exists a'b a'v (by norm_num))
  have dis : Disjoint U V := by
    apply Finset.disjoint_left.mpr
    intro e eu ev
    obtain ⟨d,hd,ha⟩ := um e eu
    obtain ⟨c,hd',ha'⟩ := vm e ev
    have heq := ha.2
    have heq' := ha'.2
    cases c <;> simp [a',hd,heq,sign] at heq'
  refine ⟨y,z,hy,hz,U,V,hU,hV,dis,?_,?_⟩
  · exact tu.mono_allowed (fun _ _ h => h.1)
  · exact tv.mono_allowed (fun _ _ h => h.1)

end TriangleGap.Branch.Placement.EdgeFlow
#print axioms TriangleGap.Branch.Placement.EdgeFlow.two_directed_trails

