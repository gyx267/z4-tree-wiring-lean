import ArithmeticFocusRowTransport
namespace ArithmeticAssembly.Recursive
open AddressTree (Address)
open ArithmeticWire (Residue4 HasSmallSpan Span Preserves vecOps columnOps residue4Ops)
local notation "wo" => residue4Ops
local notation "ao" => treeZ4Ops

theorem small_span_membership_iff {R A : Type} (o : ArithmeticWire.Ops R A)
    (xs ys : List A) (h : ∀ a, a ∈ xs ↔ a ∈ ys) (k : Nat) :
    HasSmallSpan o k xs ↔ HasSmallSpan o k ys := by
  have hs (a : A) : Span o xs a ↔ Span o ys a := ⟨
    ArithmeticWire.span_mono (fun x hx => Span.gen ((h x).mp hx)),
    ArithmeticWire.span_mono (fun x hy => Span.gen ((h x).mpr hy))⟩
  constructor
  · rintro ⟨gs,hn,hg⟩
    exact ⟨gs,hn,fun a => (hs a).symm.trans (hg a)⟩
  · rintro ⟨gs,hn,hg⟩
    exact ⟨gs,hn,fun a => (hs a).trans (hg a)⟩

theorem column_reindex_preserves {I J : Type} (g : I → J) :
    Preserves (columnOps wo : ArithmeticWire.Ops Residue4 (J→Residue4))
      (columnOps wo : ArithmeticWire.Ops Residue4 (I→Residue4)) (fun f i => f (g i)) :=
  ⟨rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl⟩

theorem reindex_span_iff {I J : Type} (g : I → J) (h : J → I) (hg : ∀ j, g (h j) = j)
    (ys : List (J → Residue4)) (k : Nat) :
    HasSmallSpan (columnOps wo) k (ys.map (fun f i => f (g i))) ↔
      HasSmallSpan (columnOps wo) k ys := by
  constructor
  · intro p
    have hh := small_span_map (column_reindex_preserves h) p
    rw [List.map_map] at hh
    have he : (fun f : J → Residue4 => fun j => f (g (h j))) = id := by funext f j; exact congrArg f (hg j)
    change HasSmallSpan (columnOps wo) k (ys.map (fun f j => f (g (h j)))) at hh
    rwa [he,List.map_id] at hh
  · exact small_span_map (column_reindex_preserves g)

theorem row_vector_span_iff {n : Nat} (xs : List (Fin n → Residue4)) (k : Nat) :
    HasSmallSpan (vecOps wo n) k (xs.map (asVec n)) ↔ HasSmallSpan (columnOps wo) k xs := by
  constructor
  · intro h
    have ha : Preserves (vecOps wo n) (columnOps wo) (asFun n) := asFun_preserves ao treeZ4Neg n
    have hh := small_span_map ha h
    rw [List.map_map] at hh
    have he : ((asFun n) ∘ (asVec n (R := Residue4))) = id := funext (fun_of_vec n)
    rwa [he,List.map_id] at hh
  · exact small_span_map (asVec_preserves ao treeZ4Neg n)

theorem focus_row_rank_equiv {d m} {s : Shape d} {sub : Shape m}
    (f : NodeFocus s sub) (ne : nodeFocusAddress f [] ≠ []) (z : Fin m)
    (fb : ∀ v, Fin (addressDimensions s v)) (T : Fin d → Residue4) (k : Nat) :
    let e := nodeFocusAddress f []
    let l := (canonicalAddressLabels s).1
    HasSmallSpan (vecOps wo m) k ((focusNodeFibers f [T]).map (asVec m)) ↔
    HasSmallSpan (vecOps wo (productDimension (restrictLabels (inside e) l).1)) k
      ((geometricRows l (canonicalTarget s T) fb e).map (asVec _)) := by
  intro e l
  rw [row_vector_span_iff,row_vector_span_iff]
  exact (small_span_membership_iff (columnOps wo) _ _ (focus_rows_membership f ne z fb T) _).trans
    (reindex_span_iff (insideIndex f ne) (nativeIndex f ne) (inside_native_index f ne) _ _)

mutual
theorem focus_positive_node : ∀ {d m} {s : Shape d} {sub : Shape m}
    (_f : NodeFocus s sub), PositiveShape s → PositiveShape sub
  | _, _, _, _, .same _, p => p
  | _, _, _, _, .down f, p => focus_positive_forest f p.2
theorem focus_positive_forest : ∀ {ds m} {ss : Shapes ds} {sub : Shape m}
    (_f : ForestFocus ss sub), PositiveShapes ss → PositiveShape sub
  | _, _, _, _, .head f, p => focus_positive_node f p.1
  | _, _, _, _, .tail f, p => focus_positive_forest f p.2
end

mutual
theorem native_min_node :
    ∀ {d w} {s : Shape d} {n : Node Residue4 d w}
      (_sh : OnShape s n) (xs : List (Fin d → Residue4)),
      PositiveNodeOptimal n xs → ∀ a e, e ∈ nodeAddresses s a →
      ∃ m, ∃ sub : Shape m, ∃ f : NodeFocus s sub, nodeFocusAddress f a = e ∧
        ∃ r, (e,max 1 r) ∈ catalogNode (buildNode ao n) a ∧
        ∀ k, HasSmallSpan (vecOps wo m) k ((focusNodeFibers f xs).map (asVec m)) ↔ r ≤ k
  | _, _, _, _, .mk sh, xs, h, a, e, he => by
    rcases List.mem_cons.mp he with rfl|he
    · obtain ⟨⟨r,hr,h⟩,_⟩ := h
      exact ⟨_,_,.same _,rfl,r,hr ▸ List.mem_cons_self,h⟩
    · obtain ⟨m,sub,f,hf,r,hr,hbound⟩ := native_min_forest sh _ h.2 a 0 e he
      exact ⟨m,sub,.down f,hf,r,List.mem_cons_of_mem _ hr,hbound⟩
theorem native_min_forest :
    ∀ {ds ws} {ss : Shapes ds} {ns : Forest Residue4 ds ws}
      (_sh : OnShapes ss ns) (xs : List (Coords ds → Residue4)),
      PositiveForestOptimal ns xs → ∀ a k e, e ∈ forestAddresses ss a k →
      ∃ m, ∃ sub : Shape m, ∃ f : ForestFocus ss sub, forestFocusAddress f a k = e ∧
        ∃ r, (e,max 1 r) ∈ catalogForest (buildForest ao ns) a k ∧
        ∀ j, HasSmallSpan (vecOps wo m) j ((focusForestFibers f xs).map (asVec m)) ↔ r ≤ j
  | _, _, _, _, .nil, _, _, _, _, _, he => False.elim (List.not_mem_nil he)
  | _, _, _, _, .cons sh srest, xs, h, a, k, e, he => by
    rcases List.mem_append.mp he with hl|hr
    · obtain ⟨m,sub,f,hf,r,hr,hbound⟩ := native_min_node sh _ h.1 (a++[k]) e hl
      exact ⟨m,sub,.head f,hf,r,List.mem_append.mpr (Or.inl hr),hbound⟩
    · obtain ⟨m,sub,f,hf,r,hr,hbound⟩ := native_min_forest srest _ h.2 a (k+1) e hr
      exact ⟨m,sub,.tail f,hf,r,List.mem_append.mpr (Or.inr hr),hbound⟩
end

#print axioms focus_row_rank_equiv
#print axioms native_min_forest
end ArithmeticAssembly.Recursive
