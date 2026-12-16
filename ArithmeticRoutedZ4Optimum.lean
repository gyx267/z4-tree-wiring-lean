import ArithmeticFocusRank
namespace ArithmeticAssembly.Recursive
open AddressTree (Address simplePath)
open ArithmeticWeightedTree (product total)
open ArithmeticWire (Residue4 HasSmallSpan vecOps residue4Ops)
local notation "wo" => residue4Ops
local notation "ao" => treeZ4Ops

mutual
theorem positive_node_ports : ∀ {d} (s : Shape d), PositiveShape s → ∀ p ∈ nodePorts s, 0 < p
  | _, .mk _ ss, h, _, hp => by
    rcases List.mem_cons.mp hp with rfl|hp
    · exact h.1
    · exact positive_forest_ports ss h.2 _ hp
theorem positive_forest_ports :
    ∀ {ds} (ss : Shapes ds), PositiveShapes ss → ∀ p ∈ forestPorts ss, 0 < p
  | _, .nil, _, _, hp => False.elim (List.not_mem_nil hp)
  | _, .cons s ss, h, _, hp => by
    rcases List.mem_append.mp hp with hl|hr
    · exact positive_node_ports s h.1 _ hl
    · exact positive_forest_ports ss h.2 _ hr
end

theorem positive_registry_dims {V : Type} [DecidableEq V] (vs : List V) (ds : List Nat)
    (p : ∀ d ∈ ds, 0 < d) (v : V) : 0 < dimensionRegistry vs ds v := by
  induction ds generalizing vs with
  | nil => cases vs <;> exact Nat.zero_lt_one
  | cons d ds ih =>
    cases vs with
    | nil => exact Nat.zero_lt_one
    | cons a as =>
      unfold dimensionRegistry
      split
      · exact p d List.mem_cons_self
      · exact ih as (fun x hx => p x (List.mem_cons_of_mem _ hx))

def defaultPhysical {d} (s : Shape d) (p : PositiveShape s) :
    ∀ v, Fin (addressDimensions s v) :=
  fun v => ⟨0,positive_registry_dims _ _ (positive_node_ports s p) v⟩

def rootEntries {loc : Nat} {ds : List Nat} (T : Fin loc → Coords ds → Residue4) :
    Fin (productDimension (loc::ds)) → Residue4 :=
  fun i => T ((canonicalCodec loc ds).decode i).1 ((canonicalCodec loc ds).decode i).2

theorem root_slices {loc : Nat} {ds : List Nat} (T : Fin loc → Coords ds → Residue4) :
    nodeSlices (canonicalCodec loc ds) [rootEntries T] = List.ofFn T := by
  simp only [nodeSlices,List.flatMap_cons,List.flatMap_nil,List.append_nil,rootEntries,
    (canonicalCodec loc ds).inverse']

theorem catalog_is_edges {ds ws vs} {ns : Forest Residue4 ds ws} {hs : Wires Residue4 ds vs}
    {ss : Shapes ds} (same : SameForest ns hs) (sh : OnShapes ss ns) (loc : Nat) :
    forestSupport hs [] 0 = (canonicalAddressTree (.mk loc ss)).edges := by
  unfold AddressTree.Tree.edges
  change forestSupport hs [] 0 = ([] :: forestAddresses ss [] 0).filter (fun e => !e.isEmpty)
  simp only [List.filter_cons,List.isEmpty_nil, Bool.not_true,Bool.false_eq_true,if_false]
  have he : (forestAddresses ss [] 0).filter (fun e => !e.isEmpty) =
      forestAddresses ss [] 0 := by
    apply List.filter_eq_self.mpr
    intro e h
    cases e with
    | nil =>
      exact False.elim (catalog_base_free hs [] 0 ((catalog_forest_matches same sh [] 0).symm ▸ h))
    | cons _ _ => rfl
  rw [he]
  exact catalog_forest_matches same sh [] 0

theorem product_values {A : Type} (xs : List A) (f g : A → Nat)
    (h : ∀ x ∈ xs, f x = g x) : product f xs = product g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change f x * product f xs = g x * product g xs
    rw [h x List.mem_cons_self,ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- A literal recursive direct realization over Z/4, with its canonical
ordinary-address graph, meets the cost lower bound for arbitrary routes
between vertices of this same finite tree. Every exact rank appearing in
the lower is identified with the rank used by the upper. -/
theorem z4_integer_routed_optimum {loc : Nat} {ds : List Nat}
    (ss : Shapes ds) (posRoot : 0 < loc) (pos : PositiveShapes ss)
    (T : Fin loc → Coords ds → Residue4) (len : Address → Nat) :
    let shape := Shape.mk loc ss
    let tree := canonicalAddressTree shape
    let physical := canonicalTarget shape (rootEntries T)
    ∃ ws, ∃ ns : Forest Residue4 ds ws, ∃ G : Fin loc → Coords ws → Residue4,
    ∃ rk : Address → Nat,
    let hs := buildForest ao ns
    let cat := catalogForest hs [] 0
    let width := catalogLookup cat
    OnShapes ss ns ∧
    (∀ l i, act ao (evalForest ao hs) (G l) i = T l i) ∧
    (forestSupport hs [] 0 = tree.edges) ∧
    (∀ e ∈ tree.edges, width e = max 1 (rk e)) ∧
    (∀ e k, HasSmallSpan
      (vecOps wo (productDimension (restrictLabels (inside e) (canonicalAddressLabels shape).1).1))
      k ((geometricRows (canonicalAddressLabels shape).1 physical (defaultPhysical shape ⟨posRoot,pos⟩) e).map
        (asVec _)) ↔ rk e ≤ k) ∧
    (∀ l i, ∃ reg : ForestRegistration width [] 0 hs i,
      ∀ env, ArithmeticWire.sumNetwork wo width
        (fun e => treeZ4Ops.mul (ArithmeticWire.localProduct wo 1 (fun b => b.factor e) reg.blocks)
          (G l (reg.labels.coords e))) tree.edges env = T l i) ∧
    (product (fun e => width e ^ (total len (simplePath e.dropLast e))) tree.edges =
        product (fun e => (max 1 (rk e))^(len e)) tree.edges) ∧
    (∀ {W : Type} [DecidableEq W] (ends : W → Address × Address)
      (dim : W → Nat) (wires : List W) (_hn : wires.Nodup) (env : W → Nat)
      (C : ∀ v, Fin (addressDimensions shape v) → (W → Nat) → Residue4),
      (∀ w, (ends w).1 ∈ tree.vertices ∧ (ends w).2 ∈ tree.vertices) →
      (∀ w ∈ wires, 1 ≤ dim w) →
      (∀ x, ArithmeticWire.registryEntry wo 1 ends dim tree.vertices wires env C x = physical x) →
      product (fun e => width e ^ (total len (simplePath e.dropLast e))) tree.edges ≤
        product (fun w => (dim w)^(total len (simplePath (ends w).1 (ends w).2))) wires) := by
  intro shape tree physical
  let fb := defaultPhysical shape ⟨posRoot,pos⟩
  obtain ⟨rk,hGeo,hLower⟩ := geometric_integer_routed_lower shape physical fb len
  obtain ⟨ws,ns,G,sh,hOpts,same,_,realizes,_⟩ := z4_finite_rooted_tree_integer_optimum ss pos T
  let hs := buildForest ao ns
  let cat := catalogForest hs [] 0
  let width := catalogLookup cat
  have edges : forestSupport hs [] 0 = tree.edges := catalog_is_edges same sh loc
  have rank_match : ∀ e ∈ tree.edges, width e = max 1 (rk e) := by
    intro e he
    obtain ⟨hv,ne⟩ := AddressTree.edge_mem.mp he
    rcases List.mem_cons.mp hv with h0|hr
    · exact False.elim (ne h0)
    obtain ⟨m,sub,f,hf,r,hm,hmin⟩ := native_min_forest sh _ hOpts [] 0 e hr
    let nf : NodeFocus shape sub := .down f
    have hloc : nodeFocusAddress nf [] = e := hf
    have pne : nodeFocusAddress nf [] ≠ [] := hloc.symm ▸ ne
    let z : Fin m := ⟨0,posShapeDim sub (focus_positive_forest f pos)⟩
    have nativeRows : focusNodeFibers nf [rootEntries T] = focusForestFibers f (List.ofFn T) := by
      change focusForestFibers f (nodeSlices (canonicalCodec loc ds) [rootEntries T]) = _
      rw [root_slices]
    have hSame (k : Nat) : r ≤ k ↔ rk e ≤ k := by
      have trans := focus_row_rank_equiv nf pne z fb (rootEntries T) k
      rw [nativeRows,hloc] at trans
      exact (hmin k).symm.trans (trans.trans (hGeo e k))
    have eq : r = rk e := Nat.le_antisymm ((hSame _).mpr (Nat.le_refl _)) ((hSame _).mp (Nat.le_refl _))
    exact (catalog_lookup_correct _ (catalog_forest_nodup hs [] 0) _ _ hm).trans (congrArg (max 1) eq)
  have geomPrice :
      product (fun e => width e ^ total len (simplePath e.dropLast e)) tree.edges =
        product (fun e => (max 1 (rk e))^(len e)) tree.edges := by
    apply product_values
    intro e he
    rw [rank_match e he,parent_catalog_distance e len (AddressTree.edge_mem.mp he).2]
  refine ⟨ws,ns,G,rk,sh,realizes,edges,rank_match,hGeo,?_,geomPrice,?_⟩
  · intro l i
    have hpos := catalog_forest_valid same [] 0
    obtain ⟨reg,hreg⟩ := canonical_registered_flat_sum hs hpos i (G l) z4CutScalar
    refine ⟨reg,fun env => ?_⟩
    rw [← edges]
    exact (hreg env).trans (realizes l i)
  · intro W inst ends dim wires hn env C hend valid agree
    rw [geomPrice]
    exact hLower ends dim wires hn env C hend valid agree

#print axioms z4_integer_routed_optimum
end ArithmeticAssembly.Recursive
