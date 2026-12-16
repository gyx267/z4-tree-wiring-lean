import ArithmeticUniformRegistryCorrect
namespace ArithmeticAssembly.Recursive
open AddressTree (Address simplePath)
open ArithmeticWeightedTree (product total)
open ArithmeticWire (Residue4 HasSmallSpan vecOps residue4Ops registryEntry)
local notation "wo" => residue4Ops
local notation "ao" => treeZ4Ops

mutual
theorem own_node_same_positive :
    ∀ {d w} (n : Node Residue4 d w) (a : Address),
      (∀ p ∈ catalogNode (buildNode ao n) a, 0 < p.2) → SameNode n (buildNode ao n)
  | _, _, .mk c E P ns, a, h => by
    have hp := h _ List.mem_cons_self
    exact .mk hp (own_forest_same_positive ns a 0 (fun p hm => h p (List.mem_cons_of_mem _ hm)))
theorem own_forest_same_positive :
    ∀ {ds ws} (ns : Forest Residue4 ds ws) (a : Address) (k : Nat),
      (∀ p ∈ catalogForest (buildForest ao ns) a k, 0 < p.2) → SameForest ns (buildForest ao ns)
  | _, _, .nil, _, _, _ => .nil
  | _, _, .cons n ns, a, k, h =>
    .cons (own_node_same_positive n (a++[k]) (fun p hp => h p (List.mem_append.mpr (Or.inl hp))))
      (own_forest_same_positive ns a (k+1) (fun p hp => h p (List.mem_append.mpr (Or.inr hp))))
end

/-- Same-class attainment: one explicit ordinary local-factor registry on
the canonical direct wires meets the lower for every alternative ordinary
registry on the vertices of this finite integer-length tree. -/
theorem z4_uniform_integer_routed_optimum {loc : Nat} {ds : List Nat}
    (ss : Shapes ds) (posRoot : 0 < loc) (pos : PositiveShapes ss)
    (T : Fin loc → Coords ds → Residue4) (len : Address → Nat) :
    let shape := Shape.mk loc ss
    let tree := canonicalAddressTree shape
    let physical := canonicalTarget shape (rootEntries T)
    ∃ rk : Address → Nat, ∃ dim : Address → Nat,
    ∃ C : ∀ v, Fin (addressDimensions shape v) → (Address → Nat) → Residue4,
      (∀ e ∈ tree.edges, dim e = max 1 (rk e)) ∧
      (∀ e ∈ tree.edges, 1 ≤ dim e) ∧
      (∀ e, (safeDirectEnds tree e).1 ∈ tree.vertices ∧
        (safeDirectEnds tree e).2 ∈ tree.vertices) ∧
      (∀ x, registryEntry wo 1 (safeDirectEnds tree) dim tree.vertices tree.edges
        (fun _ => 0) C x = physical x) ∧
      (∀ e k, HasSmallSpan
        (vecOps wo (productDimension (restrictLabels (inside e) (canonicalAddressLabels shape).1).1))
        k ((geometricRows (canonicalAddressLabels shape).1 physical
          (defaultPhysical shape ⟨posRoot,pos⟩) e).map (asVec _)) ↔ rk e ≤ k) ∧
      let optimum := product (fun e => (max 1 (rk e))^(len e)) tree.edges
      (product (fun e => dim e ^ (total len (simplePath (safeDirectEnds tree e).1
        (safeDirectEnds tree e).2))) tree.edges = optimum) ∧
      (∀ {W : Type} [DecidableEq W] (ends : W → Address × Address)
        (otherDim : W → Nat) (wires : List W) (_hn : wires.Nodup) (env : W → Nat)
        (other : ∀ v, Fin (addressDimensions shape v) → (W → Nat) → Residue4),
        (∀ w, (ends w).1 ∈ tree.vertices ∧ (ends w).2 ∈ tree.vertices) →
        (∀ w ∈ wires, 1 ≤ otherDim w) →
        (∀ x, registryEntry wo 1 ends otherDim tree.vertices wires env other x = physical x) →
        optimum ≤
          product (fun w => (otherDim w)^(total len (simplePath (ends w).1 (ends w).2))) wires) := by
  intro shape tree physical
  obtain ⟨ws,ns,G,rk,sh,realizes,edges,hwidth,hrank,_,geom,lower⟩ :=
    z4_integer_routed_optimum ss posRoot pos T len
  let hs := buildForest ao ns
  let cat := catalogForest hs [] 0
  let dim := catalogLookup cat
  have pwidth : ∀ e ∈ tree.edges, 1 ≤ dim e := by
    intro e he
    change 1 ≤ catalogLookup (catalogForest (buildForest ao ns) [] 0) e
    rw [hwidth e he]
    exact Nat.le_max_left 1 (rk e)
  have poscat : ∀ p ∈ cat, 0 < p.2 := by
    intro p hm
    have hv : p.1 ∈ tree.edges := edges ▸ List.mem_map_of_mem hm
    have hh := catalog_lookup_correct cat (catalog_forest_nodup hs [] 0) _ _ hm
    exact hh ▸ pwidth p.1 hv
  have same := own_forest_same_positive ns [] 0 poscat
  refine ⟨rk,dim,uniformRegistry shape hs G,hwidth,pwidth,safe_direct_endpoint_membership tree,?_,hrank,?_,?_⟩
  · intro phys
    have hpos : PositiveShape (.mk loc ss) := ⟨posRoot,pos⟩
    have h := uniform_registry_correct (loc := loc) sh same hpos G phys
    exact h.trans (realizes ((canonicalCodec loc ds).decode (canonicalDecode shape phys)).1
      ((canonicalCodec loc ds).decode (canonicalDecode shape phys)).2)
  · refine (product_values _ _ _ ?_).trans geom
    intro e he
    rw [safeDirectEnds,if_pos he]
    rfl
  · intro W inst ends otherDim wires hn env other validEnds validDim eq
    rw [← geom]
    exact lower ends otherDim wires hn env other validEnds validDim eq

#print axioms z4_uniform_integer_routed_optimum
end ArithmeticAssembly.Recursive
