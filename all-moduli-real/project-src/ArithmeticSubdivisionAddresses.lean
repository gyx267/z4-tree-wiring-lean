import ArithmeticSingletonSubdivision
namespace AddressTree.Subdivision
open AddressTree (Address)

/-- Positive labels select an original child; zero labels step through
inserted subdivision vertices on that original edge. -/
def stretchAlong (extra : Address → Nat) (base : Address) : Address → Address
  | [] => []
  | i::is => (i+1) :: (List.replicate (extra (base++[i])) 0 ++
      stretchAlong extra (base++[i]) is)

def stretch (extra : Address → Nat) (a : Address) : Address := stretchAlong extra [] a

def eraseZeros : Address → Address
  | [] => []
  | 0::xs => eraseZeros xs
  | (i+1)::xs => i :: eraseZeros xs

def labelledSegment (extra : Address → Nat) (e : Address) (n : Nat) : Address :=
  stretch extra e.dropLast ++ ((e.getLast?.getD 0 + 1) :: List.replicate n 0)

theorem stretch_along_append (D : Address → Nat) (a b c : Address) :
    stretchAlong D a (b++c) = stretchAlong D a b ++ stretchAlong D (a++b) c := by
  induction b generalizing a with
  | nil => simp [stretchAlong]
  | cons b bs ih => simp only [stretchAlong,List.cons_append,ih,List.append_assoc,List.singleton_append,List.nil_append]

theorem stretch_snoc (D : Address → Nat) (a : Address) (i : Nat) :
    stretch D (a++[i]) = stretch D a ++ ((i+1)::List.replicate (D (a++[i])) 0) := by
  simp [stretch,stretch_along_append,stretchAlong]

theorem erase_append (a b : Address) : eraseZeros (a++b) = eraseZeros a ++ eraseZeros b := by
  induction a with
  | nil => rfl
  | cons i a ih => cases i <;> simp [eraseZeros,ih]

theorem erase_replicate (n : Nat) : eraseZeros (List.replicate n 0) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,eraseZeros,ih]

theorem erase_stretch_along (D : Address → Nat) (base a : Address) :
    eraseZeros (stretchAlong D base a) = a := by
  induction a generalizing base with
  | nil => rfl
  | cons i a ih => simp [stretchAlong,eraseZeros,erase_append,erase_replicate,ih]

theorem erase_stretch (D : Address → Nat) (a : Address) : eraseZeros (stretch D a) = a :=
  erase_stretch_along D [] a

theorem snoc_exists {e : Address} (ne : e ≠ []) : ∃ a i, a++[i] = e := by
  induction e with
  | nil => contradiction
  | cons i xs ih =>
    by_cases he : xs = []
    · exact ⟨[],i,by simp [he]⟩
    · obtain ⟨a,j,h⟩ := ih he
      exact ⟨i::a,j,congrArg (List.cons i) h⟩

theorem segment_snoc (D : Address → Nat) (a : Address) (i n : Nat) :
    labelledSegment D (a++[i]) n = stretch D a ++ ((i+1)::List.replicate n 0) := by
  simp [labelledSegment,ArithmeticAssembly.Recursive.dropLast_edge]

theorem segment_nonempty (D : Address → Nat) (e : Address) (n : Nat) : labelledSegment D e n ≠ [] := by
  unfold labelledSegment
  simp

theorem erase_segment (D : Address → Nat) {e : Address} (ne : e ≠ []) (n : Nat) :
    eraseZeros (labelledSegment D e n) = e := by
  obtain ⟨a,i,h⟩ := snoc_exists ne
  rw [← h,segment_snoc,erase_append,erase_stretch]
  simp [eraseZeros,erase_replicate]

theorem terminal_segment (D : Address → Nat) {e : Address} (ne : e ≠ []) :
    labelledSegment D e (D e) = stretch D e := by
  obtain ⟨a,i,h⟩ := snoc_exists ne
  rw [← h,segment_snoc,stretch_snoc]

theorem replicate_prefix_small {a : Nat} (n m : Nat) (hle : n ≤ m) :
    List.replicate n a <+: List.replicate m a := by
  refine ⟨List.replicate (m-n) a,?_⟩
  rw [List.replicate_append_replicate]
  rw [Nat.add_sub_of_le hle]

theorem segment_prefix_terminal (D : Address → Nat) {e : Address} (ne : e ≠ []) {n : Nat}
    (hn : n ≤ D e) : labelledSegment D e n <+: stretch D e := by
  obtain ⟨a,i,h⟩ := snoc_exists ne
  rw [← h] at hn ⊢
  rw [segment_snoc,stretch_snoc]
  obtain ⟨r,hr⟩ := replicate_prefix_small (a := 0) n (D (a++[i])) hn
  exact ⟨r,by simp [List.append_assoc,hr]⟩

theorem stretch_preserves_prefix (D : Address → Nat) {a b : Address} (h : a <+: b) :
    stretch D a <+: stretch D b := by
  obtain ⟨r,hr⟩ := h
  subst b
  exact ⟨stretchAlong D a r,by simpa [stretch] using (stretch_along_append D [] a r).symm⟩

theorem erase_preserves_prefix {a b : Address} (h : a <+: b) :
    eraseZeros a <+: eraseZeros b := by
  obtain ⟨r,hr⟩ := h
  subst b
  exact ⟨eraseZeros r,(erase_append a r).symm⟩

/-- Every subedge of the old edge separates the original vertices in
exactly the old way. -/
theorem segment_cut_on_original (D : Address → Nat) {e : Address} (ne : e ≠ []) (v : Address)
    {n : Nat} (hn : n ≤ D e) :
    labelledSegment D e n <+: stretch D v ↔ e <+: v := by
  constructor
  · intro h
    simpa only [erase_segment D ne,erase_stretch] using erase_preserves_prefix h
  · intro h
    exact (segment_prefix_terminal D ne hn).trans (stretch_preserves_prefix D h)

theorem segment_eq_orig (D : Address → Nat) {e f : Address} (he : e ≠ []) (hf : f ≠ [])
    {i j : Nat} (h : labelledSegment D e i = labelledSegment D f j) : e = f := by
  simpa only [erase_segment D he,erase_segment D hf] using congrArg eraseZeros h

theorem segment_eq_index (D : Address → Nat) {e : Address} {i j : Nat}
    (h : labelledSegment D e i = labelledSegment D e j) : i = j := by
  have hl := congrArg List.length h
  simp only [labelledSegment,List.length_append,List.length_cons,List.length_replicate] at hl
  omega

def edgeSegments (D : Address → Nat) (e : Address) : List Address :=
  (List.range (D e + 1)).map (labelledSegment D e)

theorem edge_segment_mem (D : Address → Nat) (e : Address) (v : Address) :
    v ∈ edgeSegments D e ↔ ∃ n ≤ D e, labelledSegment D e n = v := by
  simp [edgeSegments,Nat.lt_succ_iff]

theorem edge_segments_nodup (D : Address → Nat) (e : Address) :
    (edgeSegments D e).Nodup := by
  unfold edgeSegments
  apply List.pairwise_map.mpr
  exact List.nodup_range.imp (fun hne h => hne (segment_eq_index D h))

theorem edge_segments_disjoint (D : Address → Nat) {e f : Address}
    (he : e ≠ []) (hf : f ≠ []) (hne : e ≠ f) :
    ∀ v ∈ edgeSegments D e, v ∉ edgeSegments D f := by
  intro v h1 h2
  obtain ⟨i,_,hi⟩ := (edge_segment_mem D e v).mp h1
  obtain ⟨j,_,hj⟩ := (edge_segment_mem D f v).mp h2
  exact hne (segment_eq_orig D he hf (hi.trans hj.symm))

def newVertices (T : AddressTree.Tree) (D : Address → Nat) : List Address :=
  [] :: T.edges.flatMap (edgeSegments D)

theorem vertex_mem_subdivision (T : AddressTree.Tree) (D : Address → Nat) (v : Address) :
    v ∈ newVertices T D ↔ v = [] ∨
      ∃ e ∈ T.edges, ∃ n ≤ D e, labelledSegment D e n = v := by
  simp only [newVertices,List.mem_cons,List.mem_flatMap,edge_segment_mem]

theorem stretch_vertex_mem (T : AddressTree.Tree) (D : Address → Nat) {v : Address}
    (hv : v ∈ T.vertices) : stretch D v ∈ newVertices T D := by
  apply (vertex_mem_subdivision T D _).mpr
  by_cases h : v = []
  · exact Or.inl (by subst v; rfl)
  · exact Or.inr ⟨v,AddressTree.edge_mem.mpr ⟨hv,h⟩,D v,Nat.le_refl _,terminal_segment D h⟩

theorem subdivision_nodup (T : AddressTree.Tree) (D : Address → Nat) :
    (newVertices T D).Nodup := by
  apply List.nodup_cons.mpr
  constructor
  · intro h
    obtain ⟨e,_,hv⟩ := List.mem_flatMap.mp h
    obtain ⟨n,_,hn⟩ := (edge_segment_mem D e []).mp hv
    exact segment_nonempty D e n hn
  · have hz : ∀ e ∈ T.edges, e ≠ [] := fun e h => (AddressTree.edge_mem.mp h).2
    have hn := AddressTree.edges_nodup T
    generalize hh : T.edges = es at hz hn ⊢
    clear hh
    induction es with
    | nil => exact List.nodup_nil
    | cons e es ih =>
      obtain ⟨hout,ht⟩ := List.nodup_cons.mp hn
      change (edgeSegments D e ++ es.flatMap (edgeSegments D)).Nodup
      apply List.pairwise_append.mpr
      refine ⟨edge_segments_nodup D e,ih (fun x h => hz x (List.mem_cons_of_mem _ h)) ht,?_⟩
      intro v hv w hw h
      subst w
      obtain ⟨f,hf,hf'⟩ := List.mem_flatMap.mp hw
      exact edge_segments_disjoint D (hz e List.mem_cons_self) (hz f (List.mem_cons_of_mem _ hf))
        (fun heq => hout (heq.symm ▸ hf)) v hv hf'

theorem extending_segment_prefix (D : Address → Nat) (a : Address) (i : Nat) (q : Address)
    (h₁ : stretch D a <+: q) (hne : q ≠ stretch D a)
    (h₂ : q <+: stretch D (a++[i])) :
    ∃ n ≤ D (a++[i]), labelledSegment D (a++[i]) n = q := by
  obtain ⟨b,hb⟩ := h₁
  obtain ⟨r,hr⟩ := h₂
  cases b with
  | nil => exact False.elim (hne (by simpa using hb.symm))
  | cons j bs =>
    rw [stretch_snoc,← hb,List.append_assoc] at hr
    have hr' : (j :: bs) ++ r = (i+1) :: List.replicate (D (a++[i])) 0 :=
      List.append_cancel_left hr
    obtain ⟨hhead,htail⟩ := List.cons.inj hr'
    obtain ⟨hlen,hbs,_⟩ := List.append_eq_replicate_iff.mp htail
    refine ⟨bs.length,by omega,?_⟩
    rw [segment_snoc,← hhead,← hbs,hb]

theorem prefix_stretch_vertex_mem (T : AddressTree.Tree) (D : Address → Nat)
    (v q : Address) (hv : v ∈ T.vertices) (hq : q <+: stretch D v) :
    q ∈ newVertices T D := by
  by_cases hn : v = []
  · subst v
    have h0 : q = [] := hq.eq_of_length_le (Nat.zero_le _)
    subst q
    exact List.mem_cons_self
  · obtain ⟨a,i,he⟩ := snoc_exists hn
    subst v
    have hpar : a <+: a++[i] := List.prefix_append _ _
    have ha := T.prefix_closed hpar hv
    have hp := stretch_preserves_prefix D hpar
    rcases List.prefix_or_prefix_of_prefix hq hp with h|h
    · exact prefix_stretch_vertex_mem T D a q ha h
    · by_cases heq : q = stretch D a
      · subst q
        exact stretch_vertex_mem T D ha
      · obtain ⟨j,hj,heq⟩ := extending_segment_prefix D a i q h heq hq
        exact (vertex_mem_subdivision T D _).mpr
          (Or.inr ⟨a++[i],AddressTree.edge_mem.mpr ⟨hv,hn⟩,j,hj,heq⟩)
termination_by v.length
decreasing_by simp_wf; rw [← he]; simp

def subdividedTree (T : AddressTree.Tree) (D : Address → Nat) : AddressTree.Tree where
  vertices := newVertices T D
  nodup := subdivision_nodup T D
  root := List.mem_cons_self
  prefix_closed h hv := by
    obtain eq|⟨e,he,n,hn,eq⟩ := (vertex_mem_subdivision T D _).mp hv
    · subst eq
      have hh := h.eq_of_length_le (Nat.zero_le _)
      subst hh
      exact List.mem_cons_self
    · rw [← eq] at h
      obtain ⟨he',hne⟩ := AddressTree.edge_mem.mp he
      exact prefix_stretch_vertex_mem T D e _ he' (h.trans (segment_prefix_terminal D hne hn))

theorem subdivided_edges (T : AddressTree.Tree) (D : Address → Nat) :
    (subdividedTree T D).edges = T.edges.flatMap (edgeSegments D) := by
  unfold AddressTree.Tree.edges
  change ([] :: T.edges.flatMap (edgeSegments D)).filter (fun e => !e.isEmpty) = _
  simp only [List.filter_cons,List.isEmpty_nil,Bool.not_true,Bool.false_eq_true,if_false]
  apply List.filter_eq_self.mpr
  intro x hx
  obtain ⟨e,he,hs⟩ := List.mem_flatMap.mp hx
  obtain ⟨n,_,hn⟩ := (edge_segment_mem D e x).mp hs
  subst x
  cases hb : labelledSegment D e n with
  | nil => exact False.elim (segment_nonempty D e n hb)
  | cons _ _ => rfl

theorem rooted_subsegment_original (D : Address → Nat) {e : Address} (ne : e ≠ []) (v : Address)
    {n : Nat} (hn : n ≤ D e) :
    ArithmeticWeightedTree.rootedSide AddressTree.route (labelledSegment D e n) (stretch D v) =
      ArithmeticWeightedTree.rootedSide AddressTree.route e v := by
  rw [ArithmeticAssembly.Recursive.rooted_cut_eq_descendant _ _ (segment_nonempty D e n),
    ArithmeticAssembly.Recursive.rooted_cut_eq_descendant _ _ ne]
  apply Bool.eq_iff_iff.mpr
  rw [ArithmeticAssembly.Recursive.descendant_iff,ArithmeticAssembly.Recursive.descendant_iff]
  exact segment_cut_on_original D ne v hn

#print axioms subdividedTree
#print axioms segment_cut_on_original
#print axioms subdivision_nodup
end AddressTree.Subdivision
