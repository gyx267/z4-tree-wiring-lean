import Distance
noncomputable section
open scoped BigOperators Classical
namespace TriangleGap.Branch

variable (N : Net)

def Binary := ∀ e x y z, N.G x e → N.G y e → N.G z e → x = y ∨ x = z ∨ y = z

inductive Walk (S : Finset N.E) (x : N.V) : N.V → ℕ → Prop
  | nil : Walk S x x 0
  | step {y z : N.V} {n : ℕ} (w : Walk S x y n) (e : N.E) (he : e ∈ S)
      (a : N.G y e) (b : N.G z e) : Walk S x z (n+1)

def Reach (S : Finset N.E) (x y : N.V) := ∃ n, Walk N S x y n
def Connected := ∀ x y, Reach N Finset.univ x y
def Spans (S : Finset N.E) := ∀ a b, Reach N S (N.pos a) (N.pos b)
def Steiner (s : ℕ) := (∃ S, Spans N S ∧ S.card = s) ∧ ∀ S, Spans N S → s ≤ S.card

variable {N} {S T : Finset N.E} {x y z : N.V} {n m : ℕ}

theorem Walk.mono (w : Walk N S x y n) (h : S ⊆ T) : Walk N T x y n := by
  induction w with
  | nil => exact .nil
  | step _ e he a b ih => exact .step ih e (h he) a b

theorem Walk.trans (w : Walk N S x y n) (v : Walk N S y z m) : Walk N S x z (n+m) := by
  induction v with
  | nil => exact w
  | step _ e he a b ih => exact .step ih e he a b

theorem Walk.rev (w : Walk N S x y n) : Walk N S y x n := by
  induction w with
  | nil => exact .nil
  | step _ e he a b ih =>
    rw [Nat.add_comm]
    exact Walk.trans (.step .nil e he b a) ih

theorem Reach.mono (h : Reach N S x y) (hs : S ⊆ T) : Reach N T x y := by
  obtain ⟨k,w⟩ := h
  exact ⟨k,w.mono hs⟩

theorem Reach.rev (h : Reach N S x y) : Reach N S y x := by
  obtain ⟨k,w⟩ := h
  exact ⟨k,w.rev⟩

theorem Reach.trans (h : Reach N S x y) (h' : Reach N S y z) : Reach N S x z := by
  obtain ⟨k,w⟩ := h
  obtain ⟨l,v⟩ := h'
  exact ⟨_,w.trans v⟩

theorem Reach.step (h : Reach N S x y) (e : N.E) (he : e ∈ S)
    (a : N.G y e) (b : N.G z e) : Reach N S x z := by
  obtain ⟨k,w⟩ := h
  exact ⟨_,w.step e he a b⟩

theorem Reach.first (h : Reach N S x y) (T : Finset N.E) :
    Reach N (S \ T) x y ∨ ∃ e ∈ T, ∃ v, N.G v e ∧ Reach N (S \ T) x v := by
  obtain ⟨k,w⟩ := h
  induction w with
  | nil => exact .inl ⟨0,.nil⟩
  | step w e he a b ih =>
    rcases ih with h|h
    · by_cases ht : e ∈ T
      · exact .inr ⟨e,ht,_,a,h⟩
      · exact .inl (h.step e (Finset.mem_sdiff.mpr ⟨he,ht⟩) a b)
    · exact .inr h

inductive Trail (N : Net) (a : N.V) : Finset N.E → N.V → Prop
  | nil : Trail N a ∅ a
  | step {y z : N.V} {U : Finset N.E} (t : Trail N a U y) (e : N.E) (he : e ∉ U)
      (h : y ≠ z) (p : N.G y e) (q : N.G z e) : Trail N a (insert e U) z

theorem Trail.walk (h : Trail N x S y) : Walk N S x y S.card := by
  induction h with
  | nil => exact .nil
  | step _ e he _ a b ih =>
    rw [Finset.card_insert_of_not_mem he]
    exact .step (ih.mono (Finset.subset_insert _ _)) e (Finset.mem_insert_self ..) a b

theorem Reach.trail (h : Reach N S x y) : ∃ U ⊆ S, Trail N x U y := by
  induction S using Finset.strongInductionOn generalizing y with
  | _ S ih =>
    by_cases hxy : x = y
    · subst y
      exact ⟨_,Finset.empty_subset _,.nil⟩
    obtain ⟨n,w⟩ := h
    cases w with
    | nil => exact (hxy rfl).elim
    | @step a b k w e he p q =>
      have sub : S \ {e} ⊂ S := by
        refine ⟨Finset.sdiff_subset,fun hh => ?_⟩
        exact (Finset.mem_sdiff.mp (hh he)).2 (Finset.mem_singleton_self e)
      rcases (Reach.first (show Reach N S x y from ⟨_,w.step e he p q⟩) {e}) with g|⟨u,hu,v,hv,g⟩
      · obtain ⟨U,hU,t⟩ := ih _ sub g
        exact ⟨U,hU.trans sub.1,t⟩
      · rw [Finset.mem_singleton] at hu
        subst u
        obtain ⟨U,hU,t⟩ := ih _ sub g
        by_cases eq : v = y
        · exact ⟨U,hU.trans sub.1,eq ▸ t⟩
        have hn : e ∉ U := fun hh =>
          (Finset.mem_sdiff.mp (hU hh)).2 (Finset.mem_singleton_self e)
        exact ⟨insert e U,Finset.insert_subset he (hU.trans sub.1),t.step e hn eq hv q⟩

theorem Trail.split (h : Trail N x S y) (bin : Binary N) {v : N.V}
    (atV : v = x ∨ ∃ e ∈ S, N.G v e) :
    ∃ A B, Disjoint A B ∧ A ∪ B = S ∧ Reach N A x v ∧ Reach N B y v := by
  induction h with
  | nil =>
    have : v = x := by simpa using atV
    subst v
    exact ⟨∅,∅,by simp,by simp,⟨0,.nil⟩,⟨0,.nil⟩⟩
  | @step a b T t e he hne p q ih =>
    by_cases hb : v = b
    · subst v
      exact ⟨insert e T,∅,by simp,by simp,⟨_,(t.step e he hne p q).walk⟩,⟨0,.nil⟩⟩
    have prev : v = x ∨ ∃ j ∈ T, N.G v j := by
      rcases atV with h|⟨j,hj,hv⟩
      · exact .inl h
      rcases Finset.mem_insert.mp hj with eq|hj
      · subst j
        have va : v = a := (bin _ _ _ _ hv p q).resolve_right (not_or.mpr ⟨hb,hne⟩)
        subst v
        cases t with
        | nil => exact .inl rfl
        | step _ g _ _ _ f => exact .inr ⟨g,Finset.mem_insert_self ..,f⟩
      · exact .inr ⟨j,hj,hv⟩
    obtain ⟨A,B,dis,eq,ha,hb'⟩ := ih prev
    refine ⟨A,insert e B,?_,by rw [Finset.union_insert,eq],ha,?_⟩
    · rw [Finset.disjoint_insert_right]
      refine ⟨fun h => he ?_,dis⟩
      rw [← eq]
      exact Finset.mem_union_left _ h
    · exact ((hb'.rev.mono (Finset.subset_insert _ _)).step e
        (Finset.mem_insert_self ..) p q).rev

theorem three_arms (bin : Binary N) (h : Spans N S) :
    ∃ v A B C, Disjoint A B ∧ Disjoint (A ∪ B) C ∧ A ∪ B ∪ C = S ∧
      Reach N A (N.pos 0) v ∧ Reach N B (N.pos 1) v ∧ Reach N C (N.pos 2) v := by
  obtain ⟨T,sub,t⟩ := (h 0 1).trail
  have cross : ∃ v, (v = N.pos 0 ∨ ∃ e ∈ T, N.G v e) ∧ Reach N (S \ T) (N.pos 2) v := by
    rcases (h 2 0).first T with r|⟨e,he,v,hv,r⟩
    · exact ⟨_,.inl rfl,r⟩
    · exact ⟨_,.inr ⟨e,he,hv⟩,r⟩
  obtain ⟨v,hv,hc⟩ := cross
  obtain ⟨A,B,dab,rfl,ha,hb⟩ := t.split bin hv
  exact ⟨v,A,B,_,dab,Finset.disjoint_sdiff,Finset.union_sdiff_of_subset sub,ha,hb,hc⟩

theorem Walk.support (w : Walk N S x y n) : ∃ U : Finset N.E, Reach N U x y ∧ U.card ≤ n := by
  induction w with
  | nil => exact ⟨∅,⟨0,.nil⟩,le_rfl⟩
  | step w e _ a b ih =>
    obtain ⟨U,r,le⟩ := ih
    exact ⟨insert e U,(r.mono (Finset.subset_insert _ _)).step e
      (Finset.mem_insert_self ..) a b,(Finset.card_insert_le ..).trans (Nat.succ_le_succ le)⟩

theorem span_upper (a : Walk N Finset.univ (N.pos 0) x n)
    (b : Walk N Finset.univ (N.pos 1) x m)
    {k : ℕ} (c : Walk N Finset.univ (N.pos 2) x k) :
    ∃ S, Spans N S ∧ S.card ≤ n + m + k := by
  obtain ⟨A,ha,la⟩ := a.support
  obtain ⟨B,hb,lb⟩ := b.support
  obtain ⟨C,hc,lc⟩ := c.support
  have all : ∀ i, Reach N (A ∪ B ∪ C) (N.pos i) x := by
    intro i
    fin_cases i
    · exact ha.mono (Finset.subset_union_left.trans Finset.subset_union_left)
    · exact hb.mono (Finset.subset_union_right.trans Finset.subset_union_left)
    · exact hc.mono Finset.subset_union_right
  refine ⟨A ∪ B ∪ C,fun i j => (all i).trans (all j).rev,?_⟩
  have t := Finset.card_union_le (A ∪ B) C
  have u := Finset.card_union_le A B
  omega

theorem walk_bound (f : N.V → ℕ) (lip : ∀ e a b, N.G a e → N.G b e → f b ≤ f a + 1)
    (w : Walk N S x y n) : f y ≤ f x + n := by
  induction w with
  | nil => exact le_rfl
  | step _ e _ a b ih => exact (lip _ _ _ a b).trans (Nat.succ_le_succ ih)

theorem reach_bound (f : N.V → ℕ) (lip : ∀ e a b, N.G a e → N.G b e → f b ≤ f a + 1)
    (h : Reach N S x y) : f y ≤ f x + S.card := by
  obtain ⟨T,sub,t⟩ := h.trail
  exact (walk_bound f lip t.walk).trans (Nat.add_le_add_left (Finset.card_le_card sub) _)

theorem span_lower (bin : Binary N) (f : Key → N.V → ℕ)
    (zero : ∀ i, f i (N.pos i) = 0) (lip : ∀ i e a b, N.G a e → N.G b e → f i b ≤ f i a + 1)
    (lo : ∀ v, n ≤ f 0 v + f 1 v + f 2 v) (h : Spans N S) : n ≤ S.card := by
  obtain ⟨v,A,B,C,dab,dc,eq,ha,hb,hc⟩ := three_arms bin h
  have arm (i : Key) (U : Finset N.E) (p : Reach N U (N.pos i) v) : f i v ≤ U.card := by
    simpa only [zero,Nat.zero_add] using reach_bound _ (lip i) p
  rw [← eq,Finset.card_union_of_disjoint dc,Finset.card_union_of_disjoint dab]
  exact (lo v).trans (Nat.add_le_add (Nat.add_le_add (arm _ _ ha) (arm _ _ hb)) (arm _ _ hc))

variable (N) (hc : Connected N)
noncomputable def length (hc : Connected N) (x y : N.V) := Nat.find (hc x y)

theorem shortest (x y : N.V) : Walk N Finset.univ x y (length N hc x y) :=
  Nat.find_spec (hc x y)

theorem length_le {x y : N.V} {n : ℕ} (w : Walk N Finset.univ x y n) :
    length N hc x y ≤ n := Nat.find_min' (hc x y) w

noncomputable def metric (hc : Connected N) (bin : Binary N) : Geometry N where
  d := length N hc
  refl := fun x => Nat.eq_zero_of_le_zero (length_le N hc (Walk.nil (x := x)))
  sym := fun x y => le_antisymm (length_le N hc (shortest N hc y x).rev)
    (length_le N hc (shortest N hc x y).rev)
  tri := fun x y z => length_le N hc ((shortest N hc x y).trans (shortest N hc y z))
  link := fun e _ _ a b => length_le N hc (.step .nil e (Finset.mem_univ e) a b)
  binary := bin

noncomputable def meeting (hc : Connected N) (v : N.V) :=
  length N hc (N.pos 0) v + length N hc (N.pos 1) v + length N hc (N.pos 2) v

theorem meet_lower (bin : Binary N) {S : Finset N.E}
    (h : Spans N S) : ∃ v, meeting N hc v ≤ S.card := by
  obtain ⟨v,A,B,C,dab,dc,eq,ha,hb,hc'⟩ := three_arms bin h
  have arm (i : Key) (U : Finset N.E) (p : Reach N U (N.pos i) v) :
      length N hc (N.pos i) v ≤ U.card := by
    obtain ⟨T,sub,t⟩ := p.trail
    exact (length_le N hc (t.walk.mono (Finset.subset_univ _))).trans (Finset.card_le_card sub)
  rw [← eq,Finset.card_union_of_disjoint dc,Finset.card_union_of_disjoint dab]
  exact ⟨v,Nat.add_le_add (Nat.add_le_add (arm _ _ ha) (arm _ _ hb)) (arm _ _ hc')⟩

theorem meet_upper (v : N.V) : ∃ S, Spans N S ∧ S.card ≤ meeting N hc v :=
  span_upper (shortest N hc _ _) (shortest N hc _ _) (shortest N hc _ _)

theorem steiner_iff (bin : Binary N) (s : ℕ) : Steiner N s ↔
    (∃ v, meeting N hc v = s) ∧ ∀ v, s ≤ meeting N hc v := by
  constructor
  · rintro ⟨⟨S,hS,rfl⟩,lo⟩
    have h (v : N.V) : S.card ≤ meeting N hc v := by
      obtain ⟨T,ht,lt⟩ := meet_upper N hc v
      exact (lo T ht).trans lt
    obtain ⟨v,hv⟩ := meet_lower N hc bin hS
    exact ⟨⟨v,le_antisymm hv (h v)⟩,h⟩
  · rintro ⟨⟨v,rfl⟩,lo⟩
    have h (S : Finset N.E) (p : Spans N S) : meeting N hc v ≤ S.card := by
      obtain ⟨u,hu⟩ := meet_lower N hc bin p
      exact (lo u).trans hu
    obtain ⟨S,hs,le⟩ := meet_upper N hc v
    exact ⟨⟨S,hs,le_antisymm le (h S hs)⟩,h⟩

theorem steiner_exists (bin : Binary N) (hc : Connected N) : ∃ s, Steiner N s := by
  obtain ⟨v,_,h⟩ := Finset.exists_min_image Finset.univ (meeting N hc)
    ⟨N.pos 0,Finset.mem_univ _⟩
  exact ⟨_,(steiner_iff N hc bin _).mpr ⟨⟨v,rfl⟩,fun u => h u (Finset.mem_univ _)⟩⟩

end TriangleGap.Branch
