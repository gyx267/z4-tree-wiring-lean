import ArithmeticSubdivisionRegistry
namespace AddressTree.Subdivision
open AddressTree (Address simplePath)
open ArithmeticAssembly ArithmeticAssembly.Recursive
open ArithmeticWeightedTree (product total)
open ArithmeticWire (Residue4 residue4Ops registryEntry HasSmallSpan vecOps)
local notation "wo" => residue4Ops

theorem inserted_vertex_dimension_one (T : AddressTree.Tree) (D dims : Address → Nat)
    (v : Address) (hv : v ∈ (subdividedTree T D).vertices)
    (notOld : ∀ a ∈ T.vertices, stretch D a ≠ v) : extDims D dims v = 1 := by
  unfold extDims
  apply if_neg
  intro h
  rcases (vertex_mem_subdivision T D v).mp hv with hnil|⟨e,he,n,_,hn⟩
  · exact notOld [] T.root (by simpa [stretch,stretchAlong] using hnil.symm)
  · have heq : eraseZeros v = e := by
      rw [← hn,erase_segment D (AddressTree.edge_mem.mp he).2]
    exact notOld e (AddressTree.edge_mem.mp he).1 (by simpa only [heq] using h)

/-- Subdivision extension of the exact uniform ordinary-registry optimum.
The optimization permits arbitrary routes between any original or inserted
vertices of the actual subdivided tree. Auxiliary ports are dimension one;
the tensor is pulled back to its original vertices. -/
theorem z4_uniform_integer_subdivision_optimum
    {loc : Nat} {ds : List Nat} (ss : Shapes ds) (posRoot : 0 < loc) (pos : PositiveShapes ss)
    (T : Fin loc → Coords ds → Residue4)
    (D lengthOld lengthNew : Address → Nat)
    (hsum : ∀ e ∈ (canonicalAddressTree (.mk loc ss)).edges,
      total lengthNew (edgeSegments D e) = lengthOld e) :
    let shape := Shape.mk loc ss
    let oldTree := canonicalAddressTree shape
    let tree := subdividedTree oldTree D
    let dims := extDims D (addressDimensions shape)
    let tensor := extTarget D (canonicalTarget shape (rootEntries T))
    let attainingEnds := stretchEnds D (safeDirectEnds oldTree)
    ∃ rk : Address → Nat, ∃ wd : Address → Nat,
    ∃ C : ∀ v, Fin (dims v) → (Address → Nat) → Residue4,
      (∀ e ∈ oldTree.edges, wd e = max 1 (rk e)) ∧
      (∀ e ∈ oldTree.edges, 1 ≤ wd e) ∧
      (∀ w, (attainingEnds w).1 ∈ tree.vertices ∧ (attainingEnds w).2 ∈ tree.vertices) ∧
      (∀ x, registryEntry wo 1 attainingEnds wd tree.vertices oldTree.edges
        (fun _ => 0) C x = tensor x) ∧
      (∀ e k, HasSmallSpan
        (vecOps wo (productDimension (restrictLabels (inside e) (canonicalAddressLabels shape).1).1))
        k ((geometricRows (canonicalAddressLabels shape).1
          (canonicalTarget shape (rootEntries T)) (defaultPhysical shape ⟨posRoot,pos⟩) e).map
          (asVec _)) ↔ rk e ≤ k) ∧
      let optimum := product (fun e => (max 1 (rk e))^(lengthOld e)) oldTree.edges
      (product (fun w => wd w ^ (total lengthNew (simplePath (attainingEnds w).1
        (attainingEnds w).2))) oldTree.edges = optimum) ∧
      (product (fun e => (max 1 (rk (eraseZeros e)))^(lengthNew e)) tree.edges = optimum) ∧
      (∀ {W : Type} [DecidableEq W] (ends : W → Address × Address)
        (otherDim : W → Nat) (wires : List W) (_hn : wires.Nodup) (env : W → Nat)
        (other : ∀ v, Fin (dims v) → (W → Nat) → Residue4),
        (∀ w, (ends w).1 ∈ tree.vertices ∧ (ends w).2 ∈ tree.vertices) →
        (∀ w ∈ wires, 1 ≤ otherDim w) →
        (∀ x, registryEntry wo 1 ends otherDim tree.vertices wires env other x = tensor x) →
        optimum ≤
          product (fun w => (otherDim w)^(total lengthNew (simplePath (ends w).1 (ends w).2))) wires) := by
  intro shape oldTree tree dims tensor attainingEnds
  obtain ⟨rk,wd,C,hwd,pwd,hend,hC,hrank,hcost,_⟩ :=
    z4_uniform_integer_routed_optimum ss posRoot pos T lengthOld
  let original := canonicalTarget shape (rootEntries T)
  let fb := defaultPhysical shape ⟨posRoot,pos⟩
  obtain ⟨rk',hrank',hLower⟩ := routed_lower_after_subdivision shape original fb D lengthOld lengthNew hsum
  have eqRank : rk' = rk := by
    funext e
    have e1 := (hrank' e (rk e)).mp ((hrank e (rk e)).mpr (Nat.le_refl _))
    have e2 := (hrank e (rk' e)).mp ((hrank' e (rk' e)).mpr (Nat.le_refl _))
    exact Nat.le_antisymm e1 e2
  refine ⟨rk,wd,stretchCoefficients D C,hwd,pwd,?_,?_,hrank,?_,?_,?_⟩
  · intro w
    exact ⟨stretch_vertex_mem oldTree D (hend w).1,stretch_vertex_mem oldTree D (hend w).2⟩
  · intro x
    exact (ordinary_registry_stretched oldTree D C (safeDirectEnds oldTree) oldTree.edges wd
      (fun _ => 0) x).trans (hC (pullOrig D (addressDimensions shape) x))
  · exact (registered_distance_cost_stretched oldTree D lengthOld lengthNew hsum
      (safeDirectEnds oldTree) wd oldTree.edges hend).trans hcost
  · exact direct_width_cost_preserved oldTree D rk lengthOld lengthNew hsum
  · intro W inst ends otherDim wires hn env other endsValid posValid agrees
    rw [← eqRank]
    exact hLower ends otherDim wires hn env other endsValid posValid agrees

#print axioms z4_uniform_integer_subdivision_optimum
end AddressTree.Subdivision
