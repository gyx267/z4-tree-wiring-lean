import AnchorFlow
noncomputable section
open scoped Classical
namespace TriangleGap.Branch.Placement.EdgeFlow
variable {N : Net} {l r : N.E → N.V} {A B C : N.V}
variable {S P Q R U V : Finset N.E}

noncomputable def PairSpan (N : Net) (A B C : N.V) (P : Finset N.E) :=
    Reach N P A B ∧ Reach N P A C

noncomputable def Pack4 (P Q R J : Finset N.E) :=
  Disjoint P Q ∧ Disjoint P R ∧ Disjoint P J ∧ Disjoint Q R ∧ Disjoint Q J ∧ Disjoint R J

noncomputable def Good (N : Net) (A B C : N.V) : Prop :=
    (∃ U V, Disjoint U V ∧ PairSpan N A B C U ∧ PairSpan N A B C V) ∨
    (∃ P Q R J : Finset N.E, Pack4 P Q R J ∧ ∃ a b c : N.V,
       Reach N P A a ∧ Reach N P B a ∧
       Reach N Q A b ∧ Reach N Q C b ∧
       Reach N R B c ∧ Reach N R C c ∧ Reach N J a b ∧ Reach N J a c)

theorem PairSpan.swap01 {S : Finset N.E} (h : PairSpan N A B C S) : PairSpan N B A C S :=
    ⟨h.1.rev,h.1.rev.trans h.2⟩
theorem PairSpan.swap12 {S : Finset N.E} (h : PairSpan N A B C S) : PairSpan N A C B S :=
    ⟨h.2,h.1⟩

theorem Good.swap01 (h : Good N A B C) : Good N B A C := by
  rcases h with ⟨U,V,d,hU,hV⟩|⟨P,Q,R,J,⟨dpq,dpr,dpj,dqr,dqj,drj⟩,a,b,c,ha,hb,hc,hd,he,hf,hg,hh⟩
  · exact .inl ⟨U,V,d,hU.swap01,hV.swap01⟩
  · exact .inr ⟨P,R,Q,J,⟨dpr,dpq,dpj,dqr.symm,drj,dqj⟩,a,c,b,hb,ha,he,hf,hc,hd,hh,hg⟩

theorem Good.swap12 (h : Good N A B C) : Good N A C B := by
  rcases h with ⟨U,V,d,hU,hV⟩|⟨P,Q,R,J,⟨dpq,dpr,dpj,dqr,dqj,drj⟩,a,b,c,ha,hb,hc,hd,he,hf,hg,hh⟩
  · exact .inl ⟨U,V,d,hU.swap12,hV.swap12⟩
  · exact .inr ⟨Q,P,R,J,⟨dpq.symm,dqr,dqj,dpr,dpj,drj⟩,b,a,c,hc,hd,ha,hb,hf,he,hg.rev,hg.rev.trans hh⟩

theorem Trail.reach_ends (bin : Binary N) (t : Trail N A P B) {v : N.V}
    (h : Vert N P A v) : Reach N P A v ∧ Reach N P B v := by
  obtain ⟨U,V,_,e,hu,hv⟩ := t.split bin h
  exact ⟨hu.mono (e ▸ Finset.subset_union_left),hv.mono (e ▸ Finset.subset_union_right)⟩

theorem connector (h : Reach N S A B) :
    ∃ a b, Vert N U B a ∧ Vert N V A b ∧ Reach N ((S \ U) \ V) a b := by
  have h1 : ∃ a, Vert N U B a ∧ Reach N (S \ U) A a := by
    rcases h.first U with g|⟨e,he,v,hv,g⟩
    · exact ⟨B,.inl rfl,g⟩
    · exact ⟨v,.inr ⟨e,he,hv⟩,g⟩
  obtain ⟨a,ha,g⟩ := h1
  rcases g.rev.first V with g'|⟨e,he,v,hv,g'⟩
  · exact ⟨a,A,ha,.inl rfl,g'⟩
  · exact ⟨a,v,ha,.inr ⟨e,he,hv⟩,g'⟩

noncomputable def unused (P Q R : Finset N.E) := (Finset.univ : Finset N.E) \ (P ∪ Q ∪ R)
noncomputable def arcNet (P Q R : Finset N.E) := P ∪ unused P Q R
noncomputable def anchor (P Q R : Finset N.E) (A B : N.V) (v : N.V) :=
  Vert N Q A v ∧ ∃ z, Vert N P B z ∧ Reach N (unused P Q R) v z

theorem unused_sym (P Q R : Finset N.E) :
    unused P Q R = unused Q P R := by simp [unused,Finset.union_comm P Q]
theorem unused_rot (P Q R : Finset N.E) :
    unused P Q R = unused R P Q := by
  simp [unused,Finset.union_assoc,Finset.union_left_comm,Finset.union_comm]

theorem arc_disjoint (dpq : Disjoint P Q) (dpr : Disjoint P R) :
    Disjoint (arcNet P Q R) Q ∧ Disjoint (arcNet P Q R) R := by
  constructor <;> apply Finset.disjoint_union_left.mpr
  · exact ⟨dpq,Finset.disjoint_left.mpr (fun e he hq =>
      (Finset.mem_sdiff.mp he).2 (by simp [hq]))⟩
  · exact ⟨dpr,Finset.disjoint_left.mpr (fun e he hr =>
      (Finset.mem_sdiff.mp he).2 (by simp [hr]))⟩

theorem cut_anchor (p : Trail N A P B) (q : Trail N A Q C) (r' : Trail N B R C)
    (dpq : Disjoint P Q) (dpr : Disjoint P R) (dqr : Disjoint Q R)
    (ends : ∀ v e, N.G v e ↔ v = l e ∨ v = r e)
    (loopless : ∀ e, l e ≠ r e) (bin : Binary N) :
    Good N A B C ∨
      ∃ b, sepSets (anchor P Q R A A) (anchor P R Q B A) b ∧
        (cut l r (arcNet P Q R) b).card = 1 := by
  let L := anchor P Q R A A
  let T := anchor P R Q B A
  have hs : unused P Q R = unused P R Q := by
    simp [unused,Finset.union_assoc,Finset.union_comm Q R]
  have hA : L A := ⟨.inl rfl,A,.inl rfl,⟨0,.nil⟩⟩
  have hB : T B := ⟨.inl rfl,B,Trail.end_vert p,⟨0,.nil⟩⟩
  have ⟨dSQ,dSR⟩ := arc_disjoint dpq dpr
  rcases anchored_two_or_cut ends loopless p Finset.subset_union_left hA hB with
    ⟨z,w,hz,hw,U,V,hU,hV,duv,h⟩|h
  · have hzq := Trail.reach_ends bin q hz.1
    have hwr := Trail.reach_ends bin r' hw.1
    have duq := dSQ.mono_left hU
    have dur := dSR.mono_left hU
    have dvq := dSQ.mono_left hV
    have dvr := dSR.mono_left hV
    have combine {U V : Finset N.E}
        (u : Reach N U A w) (v : Reach N V B z)
        (dis : Disjoint U V) (dur : Disjoint U Q) (dvq : Disjoint V R) :
        Good N A B C := by
      apply Or.inl
      refine ⟨U ∪ R,V ∪ Q,?_,?_,?_⟩
      · exact Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_right.mpr ⟨dis,dur⟩,
            Finset.disjoint_union_right.mpr ⟨dvq.symm,dqr.symm⟩⟩
      · exact ⟨(u.mono Finset.subset_union_left).trans (hwr.1.rev.mono Finset.subset_union_right),
          (u.mono Finset.subset_union_left).trans (hwr.2.rev.mono Finset.subset_union_right)⟩
      · have hA' := (v.mono Finset.subset_union_left).trans (hzq.1.rev.mono Finset.subset_union_right)
        have hC' := (v.mono Finset.subset_union_left).trans (hzq.2.rev.mono Finset.subset_union_right)
        exact ⟨hA'.rev,hA'.rev.trans hC'⟩
    rcases h with ⟨u,v⟩|⟨u,v⟩
    · by_cases meet : ∃ j, Vert N U A j ∧ Vert N V z j
      · obtain ⟨j,hu,hv⟩ := meet
        obtain ⟨F,G,dfg,eqU,hf,hg⟩ := u.split bin hu
        obtain ⟨H,K,dhk,eqV,hh,hk⟩ := v.split bin hv
        have hF : F ⊆ U := eqU ▸ Finset.subset_union_left
        have hG : G ⊆ U := eqU ▸ Finset.subset_union_right
        have hH : H ⊆ V := eqV ▸ Finset.subset_union_left
        have hK : K ⊆ V := eqV ▸ Finset.subset_union_right
        exact .inl (combine
          ((hf.mono Finset.subset_union_left).trans (hk.rev.mono Finset.subset_union_right))
          ((hg.mono Finset.subset_union_left).trans (hh.rev.mono Finset.subset_union_right))
          (Finset.disjoint_union_left.mpr
            ⟨Finset.disjoint_union_right.mpr ⟨dfg,(duv.mono hF hH)⟩,
              Finset.disjoint_union_right.mpr ⟨(duv.mono hG hK).symm,dhk.symm⟩⟩)
          (Finset.disjoint_union_left.mpr ⟨duq.mono_left hF,dvq.mono_left hK⟩)
          (Finset.disjoint_union_left.mpr ⟨dur.mono_left hG,dvr.mono_left hH⟩))
      · obtain ⟨a,ha,g⟩ := hz.2
        have path : Reach N (arcNet P Q R) z A :=
          (g.mono Finset.subset_union_right).trans
            ((Trail.reach_vert bin p ha).rev.mono Finset.subset_union_left)
        obtain ⟨a,b,ha,hb,g⟩ := connector (U := U) (V := V) path
        let W := (arcNet P Q R \ U) \ V
        let J := W ∪ V
        have hwS : W ⊆ arcNet P Q R :=
          Finset.sdiff_subset.trans Finset.sdiff_subset
        have hjS : J ⊆ arcNet P Q R := Finset.union_subset hwS hV
        have dUJ : Disjoint U J := Finset.disjoint_union_right.mpr
          ⟨Finset.disjoint_left.mpr (fun e hu hw => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw).1).2 hu),duv⟩
        have hv' := Trail.reach_ends bin v hb
        have hu' := Trail.reach_ends bin u ha
        have jz : Reach N J a z :=
          (g.mono Finset.subset_union_left).trans (hv'.1.rev.mono Finset.subset_union_right)
        have jw : Reach N J a w :=
          (g.mono Finset.subset_union_left).trans (hv'.2.rev.mono Finset.subset_union_right)
        exact .inl (.inr ⟨U,Q,R,J,⟨duq,dur,dUJ,dqr,(dSQ.mono_left hjS).symm,
          (dSR.mono_left hjS).symm⟩,a,z,w,hu'.1,hu'.2,hzq.1,hzq.2,hwr.1,hwr.2,jz,jw⟩)
    · exact .inl (combine ⟨_,u.walk⟩ ⟨_,v.walk.rev⟩ duv duq dvr)
  · exact .inr h

theorem Trail.prepend {a b c : N.V} {U : Finset N.E}
    (t : Trail N b U c) (e : N.E) (he : e ∉ U) (hne : a ≠ b)
    (ha : N.G a e) (hb : N.G b e) : Trail N a (insert e U) c := by
  induction t with
  | nil => exact .step .nil e (by simp) hne ha hb
  | @step v w T t f hf hne' hp hq ih =>
    have hef : e ≠ f := fun h => he (h ▸ Finset.mem_insert_self _ _)
    have heT : e ∉ T := fun h => he (Finset.mem_insert_of_mem h)
    rw [Finset.insert_comm]
    exact .step (ih heT) f (by simp [Ne.symm hef,hf]) hne' hp hq

theorem Trail.reverse {a b : N.V} {U : Finset N.E}
    (t : Trail N a U b) : Trail N b U a := by
  induction t with
  | nil => exact .nil
  | step _ e he hne p q ih => exact Trail.prepend ih e he hne.symm q p

theorem Trail.vert_reverse {a b v : N.V} {U : Finset N.E}
    (t : Trail N a U b) : Vert N U a v ↔ Vert N U b v := by
  constructor
  · rintro (rfl|h)
    · exact Trail.end_vert (Trail.reverse t)
    · exact .inr h
  · rintro (rfl|h)
    · exact Trail.end_vert t
    · exact .inr h

theorem reach_color {b : N.V → Bool} {x y : N.V}
    (ends : ∀ v e, N.G v e ↔ v = l e ∨ v = r e)
    (h : Reach N S x y) (mono : ∀ e∈S, b (l e) = b (r e)) :
    b x = b y := by
  obtain ⟨n,h⟩ := h
  induction h with
  | nil => rfl
  | step _ e he ha hb ih =>
    rw [ih]
    rw [ends] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp [mono e he]

theorem arc_cut_off_mono
    (p : Trail N A P B) (ends : ∀ v e, N.G v e ↔ v = l e ∨ v = r e)
    {b : N.V → Bool} (ha : b A = true) (hb : b B = false)
    (hc : (cut l r (arcNet P Q R) b).card = 1) :
    (∀ e∈unused P Q R, b (l e) = b (r e)) ∧
      (cut l r P b).card ≤ 1 := by
  have cross : ∃ e ∈ P, b (l e) ≠ b (r e) := by
    by_contra h
    push_neg at h
    have eq := reach_color ends (show Reach N P A B from ⟨_,p.walk⟩) h
    rw [ha,hb] at eq
    contradiction
  obtain ⟨e,he,hne⟩ := cross
  have hmem : e ∈ cut l r (arcNet P Q R) b :=
    Finset.mem_filter.mpr ⟨Finset.mem_union_left _ he,hne⟩
  have singleton : cut l r (arcNet P Q R) b = {e} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hmem)
    simp [hc]
  refine ⟨?_,?_⟩
  · intro f hf
    by_cases hn : b (l f) = b (r f)
    · exact hn
    exfalso
    have hmem' : f ∈ cut l r (arcNet P Q R) b :=
      Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hf,hn⟩
    rw [singleton,Finset.mem_singleton] at hmem'
    subst f
    exact (Finset.mem_sdiff.mp hf).2 (by simp [he])
  · rw [← hc]
    exact Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left)

noncomputable def Near (O P : Finset N.E) (A : N.V) (v : N.V) :=
  ∃ z, Vert N P A z ∧ Reach N O v z

noncomputable def ArcData (l r : N.E → N.V) (O P : Finset N.E) (A B : N.V)
    (L T : N.V → Prop) (b : N.V → Bool) :=
  b A = true ∧ b B = false ∧
  (∀ x y, Reach N O x y → b x = b y) ∧
  (cut l r P b).card ≤ 1 ∧
  (∀ v, Near O P A v → L v → b v = true) ∧
  (∀ v, Near O P A v → T v → b v = false)

theorem arc_data_or_good
    (p : Trail N A P B) (q : Trail N A Q C) (r' : Trail N B R C)
    (dpq : Disjoint P Q) (dpr : Disjoint P R) (dqr : Disjoint Q R)
    (ends : ∀ v e, N.G v e ↔ v = l e ∨ v = r e)
    (loopless : ∀ e, l e ≠ r e) (bin : Binary N) :
    Good N A B C ∨ ∃ b, ArcData l r (unused P Q R) P A B
        (Near (unused P Q R) Q A) (Near (unused P Q R) R B) b := by
  rcases cut_anchor p q r' dpq dpr dqr ends loopless bin with h|⟨b,hb,hc⟩
  · exact .inl h
  have hs : unused P Q R = unused P R Q := by
    simp [unused,Finset.union_assoc,Finset.union_comm Q R]
  have ha := hb.1 A ⟨.inl rfl,A,.inl rfl,⟨0,.nil⟩⟩
  have hb' := hb.2 B ⟨.inl rfl,B,Trail.end_vert p,⟨0,.nil⟩⟩
  obtain ⟨hm,hcard⟩ := arc_cut_off_mono p ends ha hb' hc
  have cm (x y : N.V) (h : Reach N (unused P Q R) x y) := reach_color ends h hm
  refine .inr ⟨b,ha,hb',cm,hcard,?_,?_⟩
  · intro v ⟨z,hz,g⟩ ⟨w,hw,g'⟩
    rw [cm _ _ g']
    exact hb.1 w ⟨hw,z,hz,g'.rev.trans g⟩
  · intro v ⟨z,hz,g⟩ ⟨w,hw,g'⟩
    rw [cm _ _ g']
    exact hb.2 w ⟨hw,z,hz,hs ▸ (g'.rev.trans g)⟩

theorem Near.reverse (O : Finset N.E) (p : Trail N A P B) :
    Near O P A = Near O P B := by
  funext v
  apply propext
  exact exists_congr (fun z => and_congr_left' (Trail.vert_reverse p))

noncomputable def hue (a b : Fin 3) (v : Bool) : Fin 3 := if v then a else b

theorem glue_colors
    {L M T : N.V → Prop} {p q r' : N.V → Bool}
    (hpq : ∀ v, L v → M v → p v = true)
    (hqp : ∀ v, M v → L v → q v = true)
    (hpr : ∀ v, L v → T v → p v = false)
    (hrp : ∀ v, T v → L v → r' v = true)
    (hqr : ∀ v, M v → T v → q v = false)
    (hrq : ∀ v, T v → M v → r' v = false) :
    ∃ c : N.V → Fin 3,
      (∀ v, L v → c v = hue 0 1 (p v)) ∧
      (∀ v, M v → c v = hue 0 2 (q v)) ∧
      (∀ v, T v → c v = hue 1 2 (r' v)) ∧
      ∀ x y, (L x ↔ L y) → (M x ↔ M y) → (T x ↔ T y) →
        p x = p y → q x = q y → r' x = r' y → c x = c y := by
  let c := fun v => if L v then hue 0 1 (p v) else
      if M v then hue 0 2 (q v) else if T v then hue 1 2 (r' v) else 0
  refine ⟨c,?_,?_,?_,?_⟩
  · intro v hv; simp [c,hv]
  · intro v hm
    by_cases hl : L v
    · simp [c,hl,hpq v hl hm,hqp v hm hl,hue]
    · simp [c,hl,hm]
  · intro v ht
    by_cases hl : L v
    · simp [c,hl,hpr v hl ht,hrp v ht hl,hue]
    · by_cases hm : M v
      · simp [c,hl,hm,hqr v hm ht,hrq v ht hm,hue]
      · simp [c,hl,hm,ht]
  · intro x y hl hm ht hp hq hr
    simp only [c,hl,hm,ht,hp,hq,hr]

theorem Near.equiv_of_reach {O Y : Finset N.E} {a x y : N.V}
    (h : Reach N O x y) : Near O Y a x ↔ Near O Y a y := by
  constructor
  · rintro ⟨z,hz,g⟩
    exact ⟨z,hz,h.rev.trans g⟩
  · rintro ⟨z,hz,g⟩
    exact ⟨z,hz,h.trans g⟩

theorem near_of_vert {O P : Finset N.E} {a v : N.V} (h : Vert N P a v) :
    Near O P a v := ⟨v,h,⟨0,.nil⟩⟩

theorem good_or_coloring
    (p : Trail N A P B) (q : Trail N A Q C) (r' : Trail N B R C)
    (dpq : Disjoint P Q) (dpr : Disjoint P R) (dqr : Disjoint Q R)
    (ends : ∀ v e, N.G v e ↔ v = l e ∨ v = r e)
    (loopless : ∀ e, l e ≠ r e) (bin : Binary N) :
    Good N A B C ∨ ∃ c : N.V → Fin 3, c A = 0 ∧ c B = 1 ∧ c C = 2 ∧
      (Finset.univ.filter (fun e => c (l e) ≠ c (r e))).card ≤ 3 := by
  rcases arc_data_or_good p q r' dpq dpr dqr ends loopless bin with h|⟨bP,hP⟩
  · exact .inl h
  rcases arc_data_or_good q p (Trail.reverse r') dpq.symm dqr dpr ends loopless bin with h|⟨bQ,hQ⟩
  · exact .inl h.swap12
  rcases arc_data_or_good r' (Trail.reverse p) (Trail.reverse q) dpr.symm dqr.symm dpq
    ends loopless bin with h|⟨bR,hR⟩
  · exact .inl h.swap12.swap01
  rw [← unused_sym P Q R] at hQ
  rw [← Near.reverse (unused P Q R) r'] at hQ
  rw [← unused_rot P Q R] at hR
  rw [← Near.reverse (unused P Q R) p,← Near.reverse (unused P Q R) q] at hR
  let O := unused P Q R
  let L := Near O P A
  let M := Near O Q A
  let T := Near O R B
  change ArcData l r O P A B M T bP at hP
  change ArcData l r O Q A C L T bQ at hQ
  change ArcData l r O R B C L M bR at hR
  obtain ⟨pa,pb,pm,pc,pl,pt⟩ := hP
  obtain ⟨qa,qc,qm,qcard,ql,qt⟩ := hQ
  obtain ⟨rb,rc,rm,rcard,rl,rt⟩ := hR
  obtain ⟨c,cl,cm,ct,ceq⟩ := glue_colors pl ql pt rl qt rt
  have ca : c A = 0 := by rw [cl _ (near_of_vert (.inl rfl)),pa]; rfl
  have cb : c B = 1 := by rw [cl _ (near_of_vert (Trail.end_vert p)),pb]; rfl
  have cc : c C = 2 := by rw [cm _ (near_of_vert (Trail.end_vert q)),qc]; rfl
  refine .inr ⟨c,ca,cb,cc,?_⟩
  have sub : (Finset.univ.filter (fun e => c (l e) ≠ c (r e))) ⊆
      cut l r P bP ∪ cut l r Q bQ ∪ cut l r R bR := by
    intro e he
    have hne := (Finset.mem_filter.mp he).2
    have hl := (ends (l e) e).mpr (.inl rfl)
    have hr := (ends (r e) e).mpr (.inr rfl)
    by_cases hP : e ∈ P
    · have hl' : L (l e) := near_of_vert (.inr ⟨e,hP,hl⟩)
      have hr' : L (r e) := near_of_vert (.inr ⟨e,hP,hr⟩)
      refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hP,?_⟩))
      intro eq
      exact hne (by rw [cl _ hl',cl _ hr',eq])
    by_cases hQ : e ∈ Q
    · have hl' : M (l e) := near_of_vert (.inr ⟨e,hQ,hl⟩)
      have hr' : M (r e) := near_of_vert (.inr ⟨e,hQ,hr⟩)
      refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hQ,?_⟩))
      intro eq
      exact hne (by rw [cm _ hl',cm _ hr',eq])
    by_cases hR : e ∈ R
    · have hl' : T (l e) := near_of_vert (.inr ⟨e,hR,hl⟩)
      have hr' : T (r e) := near_of_vert (.inr ⟨e,hR,hr⟩)
      refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hR,?_⟩)
      intro eq
      exact hne (by rw [ct _ hl',ct _ hr',eq])
    have heO : e ∈ O := by simp [O,unused,hP,hQ,hR]
    have g : Reach N O (l e) (r e) := ⟨1,.step .nil e heO hl hr⟩
    exact (hne (ceq _ _ (Near.equiv_of_reach g) (Near.equiv_of_reach g)
      (Near.equiv_of_reach g) (pm _ _ g) (qm _ _ g) (rm _ _ g))).elim
  have hsub := Finset.card_le_card sub
  have hu := Finset.card_union_le (cut l r P bP) (cut l r Q bQ)
  have hu' := Finset.card_union_le (cut l r P bP ∪ cut l r Q bQ) (cut l r R bR)
  omega

theorem disjoint_hit {U V : Finset N.E} (h : Disjoint U V) (e : N.E) :
    hit U e + hit V e ≤ 1 := by
  rw [← hit_add h]
  simp [hit]; split <;> omega

theorem Pack4.hit_le {P Q R J : Finset N.E} (h : Pack4 P Q R J) (e : N.E) :
    hit P e + hit Q e + hit R e + hit J e ≤ 1 := by
  obtain ⟨dpq,dpr,dpj,dqr,dqj,drj⟩ := h
  have h1 : Disjoint (P ∪ Q) R := Finset.disjoint_union_left.mpr ⟨dpr,dqr⟩
  have h2 : Disjoint (P ∪ Q ∪ R) J :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨dpj,dqj⟩,drj⟩
  rw [← hit_add dpq,← hit_add h1,← hit_add h2]
  simp [hit]; split <;> omega

theorem good_witness (bin : Binary N) (h : Good N (N.pos 0) (N.pos 1) (N.pos 2)) :
    Witness N (fun _ => 1) := by
  rcases h with ⟨U,V,d,hU,hV⟩|⟨P,Q,R,J,h,a,b,c,h1,h2,h3,h4,h5,h6,h7,h8⟩
  · exact .inl ⟨U,V,spans_of_two hU.1 hU.2,spans_of_two hV.1 hV.2,disjoint_hit d⟩
  · exact touching_witness N bin h1.rev h2.rev h3.rev h4.rev h5.rev h6.rev h7 h8 h.hit_le

/-- General loopless finite incidence graphs: the two/three terminal cut
bounds imply either a disjoint dual Steiner witness or a common-root witness.
No assumption of connectedness, simplicity, or distinct terminal marks. -/
theorem unit_witness (ends : ∀ v e, N.G v e ↔ v = l e ∨ v = r e)
    (loopless : ∀ e, l e ≠ r e)
    (hc : Lower.UnitCuts l r N.pos (fun _ => 1)) :
    Witness N (fun _ => 1) := by
  have bin : Binary N := by
    intro e x y z hx hy hz
    rw [ends] at hx hy hz
    rcases hx with rfl|rfl <;> rcases hy with h|h <;> rcases hz with h'|h' <;> simp_all
  rcases pair_or_double hc ends loopless with ⟨U,V,d,hu,hv⟩|⟨P,Q,R,dpq,dpqr,hp,hq,hr⟩
  · exact .inl ⟨U,V,hu,hv,disjoint_hit d⟩
  obtain ⟨P',hP,p⟩ := hp.trail
  obtain ⟨Q',hQ,q⟩ := hq.trail
  obtain ⟨R',hR,r'⟩ := hr.trail
  obtain ⟨dpr,dqr⟩ := Finset.disjoint_union_left.mp dpqr
  rcases good_or_coloring p q r' (dpq.mono hP hQ) (dpr.mono hP hR) (dqr.mono hQ hR)
    ends loopless bin with h|⟨c,ca,cb,cc,hc3⟩
  · exact good_witness bin h
  · have tri : Lower.Triple N.pos c := by
      intro i
      fin_cases i
      · exact ca
      · exact cb
      · exact cc
    have hh := Lower.three_card hc c tri
    omega

end TriangleGap.Branch.Placement.EdgeFlow

#print axioms TriangleGap.Branch.Placement.EdgeFlow.good_or_coloring
#print axioms TriangleGap.Branch.Placement.EdgeFlow.unit_witness

