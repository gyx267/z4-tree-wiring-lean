import ArithmeticResidueNRegistryBridge
namespace ArithmeticAssembly.Recursive.ModRouting
open AddressTree (Address simplePath)
open ArithmeticAssembly ArithmeticAssembly.Recursive
open AddressTree.Subdivision (geometricRowsN extTargetN)
open ArithmeticWeightedTree (product total)
open ArithmeticWire (registryEntry mergePorts HasSmallSpan Span Preserves vecOps columnOps residueNOps
  exists_exact_generator_rank)
variable {mm : Nat}
local notation "NR" => Fin (mm+1)
local notation "ao" => residueNTreeOps mm
local notation "wo" => residueNOps mm
local notation "ringL" => residueNTreeLaws mm
local notation "ringU" => residueNTreeUnit mm

mutual
def focusNodeFibers : (F : @NodeFocus d m s sub) → List (Fin d → NR) → List (Fin m → NR)
  | .same _, xs => xs
  | @NodeFocus.down ds _ loc _ _ F, xs =>
    focusForestFibers F (nodeSlicesN (canonicalCodec loc ds) xs)
def focusForestFibers : (F : @ForestFocus ds m ss sub) → List (Coords ds → NR) → List (Fin m → NR)
  | .head F, xs => focusNodeFibers F (headFibersN xs)
  | .tail F, xs => focusForestFibers F (tailFibersN xs)
end

mutual
theorem node_focus_mem :
    ∀ {d m} {s : Shape d} {sub : Shape m} (F : NodeFocus s sub)
      (xs : List (Fin d → NR)) (row : Fin m → NR),
      row ∈ focusNodeFibers F xs ↔ ∃ x ∈ xs, ∃ ctx, row = fun i => x (nodePlug F ctx i)
  | _, _, _, _, .same _, xs, row => by
    constructor
    · intro h; exact ⟨row,h,(),rfl⟩
    · rintro ⟨x,h,_,rfl⟩; exact h
  | _, _, _, _, @NodeFocus.down ds _ loc _ _ F, xs, row => by
    rw [focusNodeFibers,forest_focus_mem]
    constructor
    · rintro ⟨y,hy,ctx,rfl⟩
      obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp hy
      obtain ⟨l,rfl⟩ := List.mem_ofFn.mp h
      exact ⟨x,hx,(l,ctx),rfl⟩
    · rintro ⟨x,hx,ctx,rfl⟩
      exact ⟨_,mem_sliceN _ _ hx ctx.1,ctx.2,rfl⟩
theorem forest_focus_mem :
    ∀ {ds m} {ss : Shapes ds} {sub : Shape m} (F : ForestFocus ss sub)
      (xs : List (Coords ds → NR)) (row : Fin m → NR),
      row ∈ focusForestFibers F xs ↔ ∃ x ∈ xs, ∃ ctx, row = fun i => x (forestPlug F ctx i)
  | _, _, _, _, .head F, xs, row => by
    rw [focusForestFibers,node_focus_mem]
    constructor
    · rintro ⟨y,hy,ctx,rfl⟩
      obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp hy
      obtain ⟨is,_,rfl⟩ := List.mem_map.mp h
      exact ⟨x,hx,(ctx,is),rfl⟩
    · rintro ⟨x,hx,ctx,rfl⟩
      exact ⟨_,mem_headN _ hx ctx.2,ctx.1,rfl⟩
  | _, _, _, _, .tail F, xs, row => by
    rw [focusForestFibers,forest_focus_mem]
    constructor
    · rintro ⟨y,hy,ctx,rfl⟩
      obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp hy
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
      exact ⟨x,hx,(i,ctx),rfl⟩
    · rintro ⟨x,hx,ctx,rfl⟩
      exact ⟨_,mem_tailN _ hx ctx.1,ctx.2,rfl⟩
end


def canonicalTarget {d} (s : Shape d) (T : Fin d → NR) :
    (∀ v, Fin (addressDimensions s v)) → NR := fun p => T (canonicalDecode s p)


theorem focus_rows_membership {d m} {s : Shape d} {sub : Shape m}
    (f : NodeFocus s sub) (ne : nodeFocusAddress f [] ≠ []) (z : Fin m)
    (fb : ∀ v, Fin (addressDimensions s v)) (T : Fin d → NR) (row : Fin m → NR) :
    row ∈ focusNodeFibers f [T] ↔ row ∈
      (geometricRowsN (canonicalAddressLabels s).1 (canonicalTarget s T) fb
        (nodeFocusAddress f [])).map (fun r i => r (insideIndex f ne i)) := by
  rw [node_focus_mem]
  simp only [List.mem_singleton]
  constructor
  · rintro ⟨x,rfl,ctx,rfl⟩
    obtain ⟨c,hc⟩ := focus_context_to_address f ne z fb ctx
    refine List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨c,mem_enumCoords _ _,rfl⟩,?_⟩
    funext i
    exact congrArg x (hc i)
  · intro h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    unfold geometricRowsN at hr
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hr
    obtain ⟨ctx,hctx⟩ := focus_context_from_address f ne z fb c
    refine ⟨T,rfl,ctx,?_⟩
    funext i
    exact congrArg T (hctx i)


theorem column_reindex_preserves {I J : Type} (g : I → J) :
    Preserves (columnOps wo : ArithmeticWire.Ops NR (J→NR))
      (columnOps wo : ArithmeticWire.Ops NR (I→NR)) (fun f i => f (g i)) :=
  ⟨rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl⟩

theorem reindex_span_iff {I J : Type} (g : I → J) (h : J → I) (hg : ∀ j, g (h j) = j)
    (ys : List (J → NR)) (k : Nat) :
    HasSmallSpan (columnOps wo) k (ys.map (fun f i => f (g i))) ↔
      HasSmallSpan (columnOps wo) k ys := by
  constructor
  · intro p
    have hh := small_span_map (column_reindex_preserves h) p
    rw [List.map_map] at hh
    have he : (fun f : J → NR => fun j => f (g (h j))) = id := by funext f j; exact congrArg f (hg j)
    change HasSmallSpan (columnOps wo) k (ys.map (fun f j => f (g (h j)))) at hh
    rwa [he,List.map_id] at hh
  · exact small_span_map (column_reindex_preserves g)

theorem row_vector_span_iff {n : Nat} (xs : List (Fin n → NR)) (k : Nat) :
    HasSmallSpan (vecOps wo n) k (xs.map (asVec n)) ↔ HasSmallSpan (columnOps wo) k xs := by
  constructor
  · intro h
    have ha : Preserves (vecOps wo n) (columnOps wo) (asFun n) := asFun_preserves ao residueNTreeNeg n
    have hh := small_span_map ha h
    rw [List.map_map] at hh
    have he : ((asFun n) ∘ (asVec n (R := NR))) = id := funext (fun_of_vec n)
    rwa [he,List.map_id] at hh
  · exact small_span_map (asVec_preserves ao residueNTreeNeg n)

theorem focus_row_rank_equiv {d m} {s : Shape d} {sub : Shape m}
    (f : NodeFocus s sub) (ne : nodeFocusAddress f [] ≠ []) (z : Fin m)
    (fb : ∀ v, Fin (addressDimensions s v)) (T : Fin d → NR) (k : Nat) :
    let e := nodeFocusAddress f []
    let l := (canonicalAddressLabels s).1
    HasSmallSpan (vecOps wo m) k ((focusNodeFibers f [T]).map (asVec m)) ↔
    HasSmallSpan (vecOps wo (productDimension (restrictLabels (inside e) l).1)) k
      ((geometricRowsN l (canonicalTarget s T) fb e).map (asVec _)) := by
  intro e l
  rw [row_vector_span_iff,row_vector_span_iff]
  exact (small_span_membership_iff (columnOps wo) _ _ (focus_rows_membership f ne z fb T) _).trans
    (reindex_span_iff (insideIndex f ne) (nativeIndex f ne) (inside_native_index f ne) _ _)


mutual
theorem native_min_node :
    ∀ {d w} {s : Shape d} {n : Node NR d w}
      (_sh : OnShapeN mm s n) (xs : List (Fin d → NR)),
      PositiveNodeOptimalN mm n xs → ∀ a e, e ∈ nodeAddresses s a →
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
    ∀ {ds ws} {ss : Shapes ds} {ns : Forest NR ds ws}
      (_sh : OnShapesN mm ss ns) (xs : List (Coords ds → NR)),
      PositiveForestOptimalN mm ns xs → ∀ a k e, e ∈ forestAddresses ss a k →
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


def rootEntries {loc : Nat} {ds : List Nat} (T : Fin loc → Coords ds → NR) :
    Fin (productDimension (loc::ds)) → NR :=
  fun i => T ((canonicalCodec loc ds).decode i).1 ((canonicalCodec loc ds).decode i).2

theorem root_slices {loc : Nat} {ds : List Nat} (T : Fin loc → Coords ds → NR) :
    nodeSlicesN (canonicalCodec loc ds) [rootEntries T] = List.ofFn T := by
  simp only [nodeSlicesN,List.flatMap_cons,List.flatMap_nil,List.append_nil,rootEntries,
    (canonicalCodec loc ds).inverse']


mutual
theorem own_same_node {d w} (n : Node NR d w) (xs : List (Fin d → NR))
    (best : PositiveNodeOptimalN mm n xs) : SameNode n (buildNode ao n) := by
  cases n with
  | mk c E P ns =>
    obtain ⟨⟨r,hr,_⟩,rk⟩ := best
    apply SameNode.mk
    · exact hr.symm ▸ Nat.le_max_left 1 r
    · exact own_same_forest ns _ rk
theorem own_same_forest {ds ws} (ns : Forest NR ds ws) (xs : List (Coords ds → NR))
    (best : PositiveForestOptimalN mm ns xs) : SameForest ns (buildForest ao ns) := by
  cases ns with
  | nil => exact .nil
  | cons n ns =>
    exact .cons (own_same_node n _ best.1) (own_same_forest ns _ best.2)
end


/-- A single explicit ordinary direct registry attaining the original cut widths,
given the split rank certificate. No edge lengths enter this construction. -/
theorem uniform_direct_registry {loc : Nat} {ds : List Nat}
    (split : ResidueNFreeSplit mm)
    (ss : Shapes ds) (posRoot : 0 < loc) (pos : PositiveShapes ss)
    (T : Fin loc → Coords ds → NR) :
    let shape := Shape.mk loc ss
    let tree := canonicalAddressTree shape
    let physical := canonicalTarget shape (rootEntries T)
    let ls := (canonicalAddressLabels shape).1
    ∃ rk : Address → Nat, ∃ dim : Address → Nat,
    ∃ C : ∀ v, Fin (addressDimensions shape v) → (Address → Nat) → NR,
      (∀ e ∈ tree.edges, dim e = max 1 (rk e)) ∧
      (∀ e ∈ tree.edges, 1 ≤ dim e) ∧
      (∀ e, (safeDirectEnds tree e).1 ∈ tree.vertices ∧
        (safeDirectEnds tree e).2 ∈ tree.vertices) ∧
      (∀ x, registryEntry wo 1 (safeDirectEnds tree) dim tree.vertices tree.edges
        (fun _ => 0) C x = physical x) ∧
      (∀ e k, HasSmallSpan (columnOps wo) k
        (geometricRowsN ls physical (defaultPhysical shape ⟨posRoot,pos⟩) e) ↔ rk e ≤ k) := by
  intro shape tree physical ls
  let fb := defaultPhysical shape ⟨posRoot,pos⟩
  let ex := fun e => exists_exact_generator_rank (columnOps wo) (geometricRowsN ls physical fb e)
  let rk := fun e => Classical.choose (ex e)
  have cert := fun e => Classical.choose_spec (ex e)
  obtain ⟨ws,ns,sh,hsp,him,hOpt⟩ := residueN_positive_optimal_forest mm split ss pos (List.ofFn T)
  let G := fun l => act ao (retractions ns) (T l)
  let hs := buildForest ao ns
  let cat := catalogForest hs [] 0
  let width := catalogLookup cat
  have same := own_same_forest ns _ hOpt
  have realizes : ∀ l i, act ao (evalForest ao hs) (G l) i = T l i := by
    intro l i
    change act ao (evalForest ao (buildForest ao ns)) (act ao (retractions ns) (T l)) i = T l i
    rw [act_compose ringL]
    exact act_fixes _ _ (evalForest_fixes ringL ns hsp (T l)
      (him _ (List.mem_ofFn.mpr ⟨l,rfl⟩))) i
  have rank_match : ∀ e ∈ tree.edges, width e = max 1 (rk e) := by
    intro e he
    obtain ⟨hv,ne⟩ := AddressTree.edge_mem.mp he
    rcases List.mem_cons.mp hv with h0|hr
    · exact False.elim (ne h0)
    obtain ⟨m,sub,f,hf,r,hm,hmin⟩ := native_min_forest sh _ hOpt [] 0 e hr
    let nf : NodeFocus shape sub := .down f
    have hloc : nodeFocusAddress nf [] = e := hf
    have pne : nodeFocusAddress nf [] ≠ [] := hloc.symm ▸ ne
    let z : Fin m := ⟨0,posShapeDim sub (focus_positive_forest f pos)⟩
    have nativeRows : focusNodeFibers nf [rootEntries T] = focusForestFibers f (List.ofFn T) := by
      change focusForestFibers f (nodeSlicesN (canonicalCodec loc ds) [rootEntries T]) = _
      rw [root_slices]
    have hSame (k : Nat) : r ≤ k ↔ rk e ≤ k := by
      have h := focus_row_rank_equiv nf pne z fb (rootEntries T) k
      rw [nativeRows,hloc] at h
      exact (hmin k).symm.trans (h.trans ((row_vector_span_iff _ _).trans (cert e k)))
    have eq : r = rk e := Nat.le_antisymm ((hSame _).mpr (Nat.le_refl _)) ((hSame _).mp (Nat.le_refl _))
    exact (catalog_lookup_correct _ (catalog_forest_nodup hs [] 0) _ _ hm).trans (congrArg (max 1) eq)
  refine ⟨rk,width,uniformRegistry shape hs G,rank_match,?_,
    safe_direct_endpoint_membership tree,?_,cert⟩
  · intro e he
    rw [rank_match e he]
    exact Nat.le_max_left 1 (rk e)
  · intro x
    have h := uniform_registry_correct (loc := loc) sh same ⟨posRoot,pos⟩ G x
    exact h.trans (realizes ((canonicalCodec loc ds).decode (canonicalDecode shape x)).1
      ((canonicalCodec loc ds).decode (canonicalDecode shape x)).2)

#print axioms uniform_direct_registry

end ArithmeticAssembly.Recursive.ModRouting
