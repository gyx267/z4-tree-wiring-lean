import PairTrails
noncomputable section
open scoped BigOperators Classical
namespace TriangleGap.Branch.Placement.EdgeFlow
variable {N : Net} {l r : N.E → N.V} {S U : Finset N.E}
variable {x y : N.V} {allowed : N.E → Bool → Prop}

noncomputable def multiColor (l r : N.E → N.V) (allowed : N.E → Bool → Prop)
    (S : Finset N.E) (L : N.V → Prop) (v : N.V) : Bool :=
  if ∃ x, L x ∧ DWalk l r allowed S x v then true else false

theorem multiColor_source {L : N.V → Prop} {v : N.V} (hv : L v) :
    multiColor l r allowed S L v = true := by
  simp [multiColor,show ∃ x, L x ∧ DWalk l r allowed S x v from ⟨v,hv,.nil⟩]

theorem multiColor_closed {L : N.V → Prop} (e : N.E) (he : e ∈ S) (d : Bool)
    (hs : multiColor l r allowed S L (src l r e d) = true)
    (ht : multiColor l r allowed S L (dst l r e d) = false) :
    ¬ allowed e d := by
  intro ha
  have h : ∃ x, L x ∧ DWalk l r allowed S x (src l r e d) := by
    simpa [multiColor] using hs
  obtain ⟨x,hx,h⟩ := h
  have g := h.step e he d ha rfl rfl
  have h' : ∃ x, L x ∧ DWalk l r allowed S x (dst l r e d) := ⟨x,hx,g⟩
  simp [multiColor,h'] at ht

noncomputable def sepSets (L R : N.V → Prop) (b : N.V → Bool) :=
    (∀ v, L v → b v = true) ∧ ∀ v, R v → b v = false

theorem multi_residual {L R : N.V → Prop} {f : N.E → ℤ}
    (bd : ∀ e, -1 ≤ f e ∧ f e ≤ 1)
    (hf : ∀ b, sepSets L R b → net l r S f b = 1) :
    (∃ z w, L z ∧ R w ∧ DWalk l r (Residual l r R f) S z w) ∨
      ∃ b, sepSets L R b ∧ (cut l r S b).card = 1 := by
  by_cases h : ∃ z w, L z ∧ R w ∧ DWalk l r (Residual l r R f) S z w
  · exact .inl h
  let b := multiColor l r (Residual l r R f) S L
  have hb : sepSets L R b := by
    refine ⟨fun v hv => multiColor_source hv,?_⟩
    intro v hv
    have hn : ¬ ∃ z, L z ∧ DWalk l r (Residual l r R f) S z v :=
      fun ⟨z,hz,g⟩ => h ⟨z,v,hz,hv,g⟩
    simp [b,multiColor,hn]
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
          exact multiColor_closed e he d hs ht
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
  exact .inr ⟨b,hb,by exact_mod_cast hcut.symm⟩

theorem Trail.directed (ends : ∀ v e, N.G v e ↔ v = l e ∨ v = r e)
    (t : Trail N x U y) : DTrail l r (fun _ _ => True) x U y := by
  induction t with
  | nil => exact .nil
  | @step a b U t e he hne p q ih =>
    rw [ends] at p q
    rcases p with hp|hp <;> rcases q with hq|hq
    · exact (hne (hp.trans hq.symm)).elim
    · exact .step ih e he false trivial (by simpa [src] using hp) (by simpa [dst] using hq)
    · exact .step ih e he true trivial (by simpa [src] using hp) (by simpa [dst] using hq)
    · exact (hne (hp.trans hq.symm)).elim

theorem trail_flow (t : DTrail l r allowed x U y) (hU : U ⊆ S) :
    ∃ f : N.E → ℤ, (∀ e∈U, ∃ d, f e = sign d ∧ allowed e d) ∧
      (∀ e∉U, f e = 0) ∧
      ∀ b, net l r S f b = delta b x - delta b y := by
  obtain ⟨f,hm,hz,hf⟩ := t.flow
  exact ⟨f,hm,hz,fun b => (net_extend hU hz b).trans (hf b)⟩

theorem path_flow_full {T : N.V → Prop} (h : ∃ y, T y ∧ DWalk l r allowed S x y) :
    ∃ y, T y ∧ ∃ U ⊆ S, ∃ f : N.E → ℤ,
      DTrail l r allowed x U y ∧
      (∀ e∈U, ∃ d, f e = sign d ∧ allowed e d) ∧
      (∀ e∉U, f e = 0) ∧ ∀ b, net l r S f b = delta b x - delta b y := by
  obtain ⟨y,hy,h⟩ := h
  obtain ⟨U,hU,t⟩ := h.trail
  obtain ⟨f,hm,hz,hf⟩ := trail_flow t hU
  exact ⟨y,hy,U,hU,f,t,hm,hz,hf⟩

theorem positive_exists_lower {T : N.V → Prop} {f : N.E → ℤ}
    (bd : ∀ e, -1 ≤ f e ∧ f e ≤ 1)
    (hf : ∀ b, sep T x b → 0 < net l r S f b) :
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
  exact (not_lt_of_ge hn) (hf b hb)

theorem anchored_two_or_cut {L R : N.V → Prop} {P : Finset N.E}
    (ends : ∀ v e, N.G v e ↔ v = l e ∨ v = r e)
    (loopless : ∀ e, l e ≠ r e)
    (p : Trail N x P y) (hP : P ⊆ S) (hx : L x) (hy : R y)
     :
    (∃ z w, L z ∧ R w ∧ ∃ U V, U ⊆ S ∧ V ⊆ S ∧ Disjoint U V ∧
       ((Trail N x U y ∧ Trail N z V w) ∨
        (Trail N x U w ∧ Trail N z V y))) ∨
      ∃ b, sepSets L R b ∧ (cut l r S b).card = 1 := by
  obtain ⟨f,fm,fz,fv⟩ := trail_flow (Trail.directed ends p) hP
  have fb : ∀ e, -1 ≤ f e ∧ f e ≤ 1 := by
    intro e
    by_cases he : e ∈ P
    · obtain ⟨d,hd,_⟩ := fm e he
      cases d <;> simp [hd,sign]
    · simp [fz e he]
  have fv' : ∀ b, sepSets L R b → net l r S f b = 1 := by
    intro b hb
    rw [fv]
    simp [delta,hb.1 _ hx,hb.2 _ hy]
  rcases multi_residual fb fv' with ⟨z,w,hz,hw,g⟩|h
  · obtain ⟨Q,hQ,tg⟩ := g.trail
    obtain ⟨g',gm,gz,gv⟩ := trail_flow tg hQ
    let a := fun e => f e + g' e
    have ab : ∀ e, -1 ≤ a e ∧ a e ≤ 1 := by
      intro e
      by_cases he : e ∈ Q
      · obtain ⟨d,hd,ha⟩ := gm e he
        have hb := fb e
        cases d <;> simp [a,hd,sign,Residual] at * <;> omega
      · simpa [a,gz e he] using fb e
    have av (b : N.V → Bool) :
        net l r S a b = delta b x - delta b y + (delta b z - delta b w) := by
      dsimp [a]
      rw [net_add,fv,gv]
    let T := fun v => v = y ∨ v = w
    have hv' (b : N.V → Bool) (hb : sep T x b) : 0 < net l r S a b := by
      rw [av]
      have hz0 : 0 ≤ delta b z := by simp [delta]; split <;> norm_num
      simp [delta,hb.1,hb.2 _ (.inl rfl),hb.2 _ (.inr rfl)] at *
      split <;> omega
    obtain ⟨t,ht,U,hU,u,tu,um,uz,uv⟩ := path_flow_full (positive_exists_lower ab hv')
    let a' := fun e => a e - u e
    have a'b : ∀ e, -1 ≤ a' e ∧ a' e ≤ 1 := by
      intro e
      by_cases he : e ∈ U
      · obtain ⟨d,hd,ha⟩ := um e he
        have h := ha.2
        simp [a',hd,h]
      · simpa [a',uz e he] using ab e
    have finish (v : N.V)
        (hv : ∀ b, delta b y + delta b w = delta b t + delta b v) :
        ∃ V ⊆ S, Disjoint U V ∧ Trail N z V v := by
      have a'v : flowValue l r S (fun j => j = v) z a' 1 := by
        intro b hb
        dsimp [a']
        rw [net_sub,av,uv]
        have eq := hv b
        have hx' : delta b z = 1 := by simp [delta,hb.1]
        have hv' : delta b v = 0 := by simp [delta,hb.2 _ rfl]
        omega
      obtain ⟨j,hj,V,hV,vf,tv,vm,vz,vv⟩ := path_flow_full (positive_exists a'b a'v (by norm_num))
      change j = v at hj
      subst j
      refine ⟨V,hV,?_,tv.undirected ends loopless⟩
      apply Finset.disjoint_left.mpr
      intro e eu ev
      obtain ⟨d,hd,ha⟩ := um e eu
      obtain ⟨c,hd',ha'⟩ := vm e ev
      have heq := ha.2
      have heq' := ha'.2
      cases c <;> simp [a',hd,heq,sign] at heq'
    have ht' : t = y ∨ t = w := ht
    rcases ht' with ht'|ht'
    · obtain ⟨V,hV,dis,tv⟩ := finish w (fun b => by rw [ht'])
      exact .inl ⟨z,w,hz,hw,U,V,hU,hV,dis,.inl ⟨ht' ▸ tu.undirected ends loopless,tv⟩⟩
    · obtain ⟨V,hV,dis,tv⟩ := finish y (fun b => by rw [ht',add_comm])
      exact .inl ⟨z,w,hz,hw,U,V,hU,hV,dis,.inr ⟨ht' ▸ tu.undirected ends loopless,tv⟩⟩
  · exact .inr h
end TriangleGap.Branch.Placement.EdgeFlow

#print axioms TriangleGap.Branch.Placement.EdgeFlow.anchored_two_or_cut

