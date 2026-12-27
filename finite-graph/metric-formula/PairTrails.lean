import EdgeFlow
noncomputable section
open scoped Classical
namespace TriangleGap.Branch.Placement.EdgeFlow
variable {N : Net} {l r : N.E → N.V} {x y : N.V}
variable {S U : Finset N.E}

noncomputable def Vert (N : Net) (S : Finset N.E) (x : N.V) (v : N.V) :=
  v = x ∨ ∃ e ∈ S, N.G v e

theorem DTrail.target_avoid {T : N.V → Prop}
    (t : DTrail l r (Through l r T) x U y) :
    ∀ e ∈ U, ¬ (T (l e) ∧ T (r e)) := by
  induction t with
  | nil => simp
  | step _ e he d ha hy hz ih =>
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · cases d <;> simp [Through,src] at ha <;> tauto
    · exact ih j hj

theorem DTrail.undirected (ends : ∀ v e, N.G v e ↔ v = l e ∨ v = r e)
    (loopless : ∀ e, l e ≠ r e)
    {allowed : N.E → Bool → Prop} (t : DTrail l r allowed x U y) :
    Trail N x U y := by
  induction t with
  | nil => exact .nil
  | @step U v z _ e he d ha hy hz ih =>
    subst v
    subst z
    refine .step ih e he ?_ ((ends _ _).mpr ?_) ((ends _ _).mpr ?_)
    · cases d <;> simp [src,dst,loopless,Ne.symm (loopless e)]
    · cases d <;> simp [src]
    · cases d <;> simp [dst]

theorem Trail.end_vert (t : Trail N x U y) : Vert N U x y := by
  cases t with
  | nil => exact .inl rfl
  | step _ e _ _ _ h => exact .inr ⟨e,Finset.mem_insert_self _ _,h⟩

theorem Trail.vert_mono (h : U ⊆ S) {v : N.V} (hv : Vert N U x v) : Vert N S x v := by
  rcases hv with h|⟨e,he,hv⟩
  · exact .inl h
  · exact .inr ⟨e,h he,hv⟩

theorem Trail.reach_vert (bin : Binary N) (t : Trail N x U y) {v : N.V}
    (hv : Vert N U x v) : Reach N U x v := by
  obtain ⟨A,B,_,h,ha,_⟩ := t.split bin hv
  exact ha.mono (h ▸ Finset.subset_union_left)

theorem terminal_trails (hc : Lower.UnitCuts l r N.pos (fun _ => 1)) (i j : Fin 3)
    (ends : ∀ v e, N.G v e ↔ v = l e ∨ v = r e)
    (loopless : ∀ e, l e ≠ r e) :
    ∃ U V, Disjoint U V ∧ Trail N (N.pos i) U (N.pos j) ∧ Trail N (N.pos i) V (N.pos j) := by
  have hcut (b : N.V → Bool) (hb : sep (fun v => v = N.pos j) (N.pos i) b) :
      2 ≤ (cut l r Finset.univ b).card := by
    exact Lower.two_card hc b ⟨i,j,by rw [hb.1,hb.2 _ rfl]; decide⟩
  obtain ⟨y,z,hy,hz,U,V,_,_,d,t,u⟩ := two_directed_trails _ hcut
  subst y
  subst z
  exact ⟨U,V,d,t.undirected ends loopless,u.undirected ends loopless⟩

theorem terminal_to_pair (hc : Lower.UnitCuts l r N.pos (fun _ => 1))
    (ends : ∀ v e, N.G v e ↔ v = l e ∨ v = r e)
    (loopless : ∀ e, l e ≠ r e) (P Q : Finset N.E) :
    ∃ y z, Vert N (P ∪ Q) (N.pos 0) y ∧ Vert N (P ∪ Q) (N.pos 0) z ∧
      ∃ U V, Disjoint U V ∧ Disjoint (P ∪ Q) (U ∪ V) ∧
        Trail N (N.pos 2) U y ∧ Trail N (N.pos 2) V z := by
  let T := Vert N (P ∪ Q) (N.pos 0)
  have hcut (b : N.V → Bool) (hb : sep T (N.pos 2) b) :
      2 ≤ (cut l r Finset.univ b).card := by
    exact Lower.two_card hc b ⟨2,0,by rw [hb.1,hb.2 _ (.inl rfl)]; decide⟩
  obtain ⟨y,z,hy,hz,U,V,_,_,d,t,u⟩ := two_directed_trails T hcut
  refine ⟨y,z,hy,hz,U,V,d,?_,t.undirected ends loopless,u.undirected ends loopless⟩
  apply Finset.disjoint_left.mpr
  intro e he hu
  have hT : T (l e) ∧ T (r e) :=
    ⟨.inr ⟨e,he,(ends _ _).mpr (.inl rfl)⟩,.inr ⟨e,he,(ends _ _).mpr (.inr rfl)⟩⟩
  rcases Finset.mem_union.mp hu with hu|hu
  · exact t.target_avoid e hu hT
  · exact u.target_avoid e hu hT

theorem Trail.two_contacts (bin : Binary N) (t : Trail N x S y) {v w : N.V}
    (hv : Vert N S x v) (hw : Vert N S x w) :
    ∃ A B, A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧
      ((Reach N A x v ∧ Reach N B y w) ∨ (Reach N A x w ∧ Reach N B y v)) := by
  induction t with
  | nil =>
    have hv' : v = x := by simpa [Vert] using hv
    have hw' : w = x := by simpa [Vert] using hw
    subst v
    subst w
    exact ⟨∅,∅,by simp,by simp,by simp,.inl ⟨⟨0,.nil⟩,⟨0,.nil⟩⟩⟩
  | @step a b T t e he hne p q ih =>
    by_cases hb : v = b
    · subst v
      obtain ⟨A,B,dis,eq,ha,hb⟩ := (t.step e he hne p q).split bin hw
      exact ⟨A,∅,eq ▸ Finset.subset_union_left,Finset.empty_subset _,by simp,.inr ⟨ha,⟨0,.nil⟩⟩⟩
    by_cases hb' : w = b
    · subst w
      obtain ⟨A,B,dis,eq,ha,hb⟩ := (t.step e he hne p q).split bin hv
      exact ⟨A,∅,eq ▸ Finset.subset_union_left,Finset.empty_subset _,by simp,.inl ⟨ha,⟨0,.nil⟩⟩⟩
    have prev (u : N.V) (hu : Vert N (insert e T) x u) (hub : u ≠ b) : Vert N T x u := by
      rcases hu with h|⟨j,hj,hjv⟩
      · exact .inl h
      rcases Finset.mem_insert.mp hj with rfl|hj
      · have h : u = a := (bin _ _ _ _ hjv p q).resolve_right (not_or.mpr ⟨hub,hne⟩)
        subst u
        exact Trail.end_vert t
      · exact .inr ⟨j,hj,hjv⟩
    obtain ⟨A,B,hA,hB,dis,h⟩ := ih (prev _ hv hb) (prev _ hw hb')
    refine ⟨A,insert e B,hA.trans (Finset.subset_insert _ _),
      Finset.insert_subset (Finset.mem_insert_self _ _) (hB.trans (Finset.subset_insert _ _)),?_,?_⟩
    · rw [Finset.disjoint_insert_right]
      exact ⟨fun heA => he (hA heA),dis⟩
    · have extend (u : N.V) (hu : Reach N B a u) : Reach N (insert e B) b u :=
        ((hu.rev.mono (Finset.subset_insert _ _)).step e (Finset.mem_insert_self _ _) p q).rev
      rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
      · exact .inl ⟨h1,extend _ h2⟩
      · exact .inr ⟨h1,extend _ h2⟩

theorem spans_of_two {P : Finset N.E} (hab : Reach N P (N.pos 0) (N.pos 1))
    (hac : Reach N P (N.pos 0) (N.pos 2)) : Spans N P := by
  have h : ∀ i : Fin 3, Reach N P (N.pos 0) (N.pos i) := by
    intro i
    fin_cases i
    · exact ⟨0,.nil⟩
    · exact hab
    · exact hac
  exact fun i j => (h i).rev.trans (h j)

noncomputable def PairTrails (N : Net) : Prop :=
    ∃ P Q R : Finset N.E, Disjoint P Q ∧ Disjoint (P ∪ Q) R ∧
      Reach N P (N.pos 0) (N.pos 1) ∧
      Reach N Q (N.pos 0) (N.pos 2) ∧ Reach N R (N.pos 1) (N.pos 2)

noncomputable def DoubleSpan (N : Net) : Prop :=
    ∃ P Q : Finset N.E, Disjoint P Q ∧ Spans N P ∧ Spans N Q

theorem pair_or_double (hc : Lower.UnitCuts l r N.pos (fun _ => 1))
    (ends : ∀ v e, N.G v e ↔ v = l e ∨ v = r e)
    (loopless : ∀ e, l e ≠ r e) :
    DoubleSpan N ∨ PairTrails N := by
  have bin : Binary N := by
    intro e x y z hx hy hz
    rw [ends] at hx hy hz
    rcases hx with rfl|rfl <;> rcases hy with h|h <;> rcases hz with h'|h' <;> simp_all
  obtain ⟨P,Q,dpq,p,q⟩ := terminal_trails hc 0 1 ends loopless
  obtain ⟨v,w,hv,hw,U,V,duv,dpquv,u,z⟩ := terminal_to_pair hc ends loopless P Q
  have dpu : Disjoint P U := (Finset.disjoint_union_left.mp dpquv).1 |> fun h => (Finset.disjoint_union_right.mp h).1
  have dpv : Disjoint P V := (Finset.disjoint_union_right.mp (Finset.disjoint_union_left.mp dpquv).1).2
  have dqu : Disjoint Q U := (Finset.disjoint_union_right.mp (Finset.disjoint_union_left.mp dpquv).2).1
  have dqv : Disjoint Q V := (Finset.disjoint_union_right.mp (Finset.disjoint_union_left.mp dpquv).2).2
  have splitv (j : N.V) (hj : Vert N (P ∪ Q) (N.pos 0) j) :
      Vert N P (N.pos 0) j ∨ Vert N Q (N.pos 0) j := by
    rcases hj with h|⟨e,he,h⟩
    · exact .inl (.inl h)
    rcases Finset.mem_union.mp he with he|he
    · exact .inl (.inr ⟨e,he,h⟩)
    · exact .inr (.inr ⟨e,he,h⟩)
  have dual {S T A B : Finset N.E} {v w : N.V}
      (p : Trail N (N.pos 0) S (N.pos 1)) (q : Trail N (N.pos 0) T (N.pos 1))
      (u : Trail N (N.pos 2) A v) (z : Trail N (N.pos 2) B w)
      (hv : Vert N S (N.pos 0) v) (hw : Vert N T (N.pos 0) w)
      (ds : Disjoint S T) (da : Disjoint A B) (dSB : Disjoint S B) (dTA : Disjoint T A) :
      DoubleSpan N := by
    refine ⟨S ∪ A,T ∪ B,?_,?_,?_⟩
    · simp [Finset.disjoint_union_left,Finset.disjoint_union_right,ds,da,dSB,dTA.symm]
    · apply spans_of_two (show Reach N (S ∪ A) (N.pos 0) (N.pos 1) from
        ⟨_,p.walk.mono Finset.subset_union_left⟩)
      exact ((Trail.reach_vert bin p hv).mono Finset.subset_union_left).trans
        (show Reach N (S ∪ A) v (N.pos 2) from ⟨_,u.walk.rev.mono Finset.subset_union_right⟩)
    · apply spans_of_two (show Reach N (T ∪ B) (N.pos 0) (N.pos 1) from
        ⟨_,q.walk.mono Finset.subset_union_left⟩)
      exact ((Trail.reach_vert bin q hw).mono Finset.subset_union_left).trans
        (show Reach N (T ∪ B) w (N.pos 2) from ⟨_,z.walk.rev.mono Finset.subset_union_right⟩)
  have pair {S T A B : Finset N.E} {v w : N.V}
      (p : Trail N (N.pos 0) S (N.pos 1)) (q : Trail N (N.pos 0) T (N.pos 1))
      (u : Trail N (N.pos 2) A v) (z : Trail N (N.pos 2) B w)
      (hv : Vert N S (N.pos 0) v) (hw : Vert N S (N.pos 0) w)
      (ds : Disjoint S T) (da : Disjoint A B)
      (dSA : Disjoint S A) (dSB : Disjoint S B) (dTA : Disjoint T A) (dTB : Disjoint T B) :
      PairTrails N := by
    obtain ⟨F,G,hF,hG,dfg,h⟩ := Trail.two_contacts bin p hv hw
    have build {v w : N.V} {A B : Finset N.E}
        (u : Trail N (N.pos 2) A v) (z : Trail N (N.pos 2) B w)
        (h1 : Reach N F (N.pos 0) v) (h2 : Reach N G (N.pos 1) w)
        (da : Disjoint A B) (dSA : Disjoint S A) (dSB : Disjoint S B)
        (dTA : Disjoint T A) (dTB : Disjoint T B) : PairTrails N := by
      refine ⟨T,F ∪ A,G ∪ B,?_,?_,⟨_,q.walk⟩,?_,?_⟩
      · exact Finset.disjoint_union_right.mpr ⟨ds.symm.mono_right hF,dTA⟩
      · simp only [Finset.disjoint_union_left,Finset.disjoint_union_right]
        exact ⟨⟨ds.symm.mono_right hG,dfg,(dSA.mono_left hG).symm⟩,
          dTB,dSB.mono_left hF,da⟩
      · exact (h1.mono Finset.subset_union_left).trans
          (show Reach N (F ∪ A) v (N.pos 2) from ⟨_,u.walk.rev.mono Finset.subset_union_right⟩)
      · exact (h2.mono Finset.subset_union_left).trans
          (show Reach N (G ∪ B) w (N.pos 2) from ⟨_,z.walk.rev.mono Finset.subset_union_right⟩)
    rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact build u z h1 h2 da dSA dSB dTA dTB
    · exact build z u h1 h2 da.symm dSB dSA dTB dTA
  rcases splitv _ hv with hv|hv <;> rcases splitv _ hw with hw|hw
  · exact .inr (pair p q u z hv hw dpq duv dpu dpv dqu dqv)
  · exact .inl (dual p q u z hv hw dpq duv dpv dqu)
  · exact .inl (dual q p u z hv hw dpq.symm duv dqv dpu)
  · exact .inr (pair q p u z hv hw dpq.symm duv dqu dqv dpu dpv)

end TriangleGap.Branch.Placement.EdgeFlow

#print axioms TriangleGap.Branch.Placement.EdgeFlow.pair_or_double

