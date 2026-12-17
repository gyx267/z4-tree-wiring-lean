import ArithmeticSubdivisionMetric
namespace AddressTree.Subdivision
open AddressTree (Address simplePath route)
open ArithmeticAssembly ArithmeticAssembly.Recursive
open ArithmeticWeightedTree (total rootedPathCost pathLength rootedSide product)
open ArithmeticWire (Residue4 HasSmallSpan vecOps columnOps residue4Ops registryEntry mergePorts)
local notation "wo" => residue4Ops

def extDims (D : Address → Nat) (dims : Address → Nat) (v : Address) : Nat :=
  if stretch D (eraseZeros v) = v then dims (eraseZeros v) else 1

theorem ext_dims_stretched (D dims : Address → Nat) (v : Address) :
    extDims D dims (stretch D v) = dims v := by
  simp [extDims,erase_stretch]

def pullOrig (D dims : Address → Nat) (x : ∀ v, Fin (extDims D dims v)) :
    ∀ v, Fin (dims v) := fun v => (x (stretch D v)).cast (ext_dims_stretched D dims v)

def extendPorts (D dims : Address → Nat) (x : ∀ v, Fin (dims v)) :
    ∀ v, Fin (extDims D dims v) := fun v =>
  if h : stretch D (eraseZeros v) = v then (x (eraseZeros v)).cast (by simp [extDims,h])
  else (0 : Fin 1).cast (by simp [extDims,h])

theorem port_value_congr {A : Type} {dims : A → Nat} (f : ∀ a, Fin (dims a))
    {a b : A} (h : a = b) : (f a).val = (f b).val := by cases h; rfl

theorem pull_extend (D dims : Address → Nat) (x : ∀ v, Fin (dims v)) :
    pullOrig D dims (extendPorts D dims x) = x := by
  funext v
  apply Fin.ext
  simp [pullOrig,extendPorts,erase_stretch]
  exact port_value_congr x (erase_stretch D v)

def extTarget (D : Address → Nat) {dims : Address → Nat}
    (T : (∀ v, Fin (dims v)) → Residue4) (x : ∀ v, Fin (extDims D dims v)) : Residue4 :=
  T (pullOrig D dims x)

theorem pull_merge_original {dims : Address → Nat}
    (D : Address → Nat) {e : Address} (ne : e ≠ []) {s : Address} (hs : s ∈ edgeSegments D e)
    (a b : ∀ v, Fin (dims v)) :
    pullOrig D dims
      (mergePorts (outside s) (extendPorts D dims a) (extendPorts D dims b)) =
    mergePorts (outside e) a b := by
  obtain ⟨n,hn,rfl⟩ := (edge_segment_mem D e s).mp hs
  funext v
  apply Fin.ext
  have hc := rooted_subsegment_original D ne v hn
  change inside (labelledSegment D e n) (stretch D v) = inside e v at hc
  cases h : inside e v
  · simp [pullOrig,mergePorts,outside,hc,h,extendPorts,erase_stretch]
    exact port_value_congr a (erase_stretch D v)
  · simp [pullOrig,mergePorts,outside,hc,h,extendPorts,erase_stretch]
    exact port_value_congr b (erase_stretch D v)

theorem edge_recovers (T : AddressTree.Tree) (D : Address → Nat) {s : Address}
    (hs : s ∈ (subdividedTree T D).edges) :
    eraseZeros s ∈ T.edges ∧ s ∈ edgeSegments D (eraseZeros s) := by
  rw [subdivided_edges] at hs
  obtain ⟨e,he,hm⟩ := List.mem_flatMap.mp hs
  obtain ⟨n,_,rfl⟩ := (edge_segment_mem D e s).mp hm
  rw [erase_segment D (AddressTree.edge_mem.mp he).2]
  exact ⟨he,hm⟩

/-- Matching lower on the truly subdivided tree. Every alternative endpoint
may be at an original or inserted vertex. The physical dimension of each
inserted vertex is exactly 1. The lower is the very same old direct cost. -/
theorem routed_lower_after_subdivision {d : Nat} (shape : Shape d)
    (T : (∀ v, Fin (addressDimensions shape v)) → Residue4)
    (fb : ∀ v, Fin (addressDimensions shape v))
    (D lengthOld lengthNew : Address → Nat)
    (hsum : ∀ e ∈ (canonicalAddressTree shape).edges,
      total lengthNew (edgeSegments D e) = lengthOld e) :
    let oldTree := canonicalAddressTree shape
    let newTree := subdividedTree oldTree D
    let dimP := extDims D (addressDimensions shape)
    ∃ rk : Address → Nat,
    (∀ e k, HasSmallSpan
      (vecOps wo (productDimension (restrictLabels (inside e) (canonicalAddressLabels shape).1).1))
      k ((geometricRows (canonicalAddressLabels shape).1 T fb e).map (asVec _)) ↔ rk e ≤ k) ∧
    ∀ {W : Type} [DecidableEq W] (ends : W → Address × Address)
      (dim : W → Nat) (wires : List W) (_hn : wires.Nodup) (env : W → Nat)
      (C : ∀ v, Fin (dimP v) → (W → Nat) → Residue4),
      (∀ w, (ends w).1 ∈ newTree.vertices ∧ (ends w).2 ∈ newTree.vertices) →
      (∀ w ∈ wires, 1 ≤ dim w) →
      (∀ x, registryEntry wo 1 ends dim newTree.vertices wires env C x = extTarget D T x) →
      product (fun e => (max 1 (rk e))^(lengthOld e)) oldTree.edges ≤
        product (fun w => (dim w)^(total lengthNew (simplePath (ends w).1 (ends w).2))) wires := by
  intro oldTree newTree dimP
  obtain ⟨rk,cert,_⟩ := geometric_integer_routed_lower shape T fb lengthOld
  refine ⟨rk,cert,?_⟩
  intro W inst ends dim wires hn env C hend valid realizes
  let ls := (canonicalAddressLabels shape).1
  let I := fun s => Coords (restrictLabels (outside (eraseZeros s)) ls).1
  let J := fun s => Fin (productDimension (restrictLabels (inside (eraseZeros s)) ls).1)
  let L : ∀ s, I s → ∀ v, Fin (addressDimensions shape v) :=
    fun s i => fillPorts (restrictLabels (outside (eraseZeros s)) ls).2 i fb
  let R : ∀ s, J s → ∀ v, Fin (addressDimensions shape v) :=
    fun s j => fillPorts (restrictLabels (inside (eraseZeros s)) ls).2 (splitProduct _ j) fb
  have lo := ArithmeticWeightedTree.global_network_lower ArithmeticWire.residue4Laws z4CutScalar
    ArithmeticWire.residue4Bezout z4CutProduct outside ends dim lengthNew (rk ∘ eraseZeros)
    newTree.vertices wires newTree.edges hn env
    (fun s v i b => C v (extendPorts D (addressDimensions shape) (L s i) v) b)
    (fun s v j b => C v (extendPorts D (addressDimensions shape) (R s j) v) b)
    (fun s => enumCoords (restrictLabels (outside (eraseZeros s)) ls).1) valid
  have hmain := lo (by
    intro s hs k hspan
    obtain ⟨he,hs'⟩ := edge_recovers oldTree D hs
    have hf : (fun i j => T (mergePorts (outside (eraseZeros s)) (L s i) (R s j))) =
      (fun i j => ArithmeticWire.networkEntry wo 1 (outside s) ends dim newTree.vertices wires env
         (fun v i b => C v (extendPorts D (addressDimensions shape) (L s i) v) b)
         (fun v j b => C v (extendPorts D (addressDimensions shape) (R s j) v) b) i j) := by
      funext i j
      have h := ArithmeticWire.registry_cut_entry wo 1 (outside s) ends dim newTree.vertices wires env
        C (extendPorts D (addressDimensions shape) (L s i)) (extendPorts D (addressDimensions shape) (R s j))
      rw [realizes] at h
      unfold extTarget at h
      rw [pull_merge_original D (AddressTree.edge_mem.mp he).2 hs'] at h
      exact h
    have hh : HasSmallSpan (columnOps wo) k (geometricRows ls T fb (eraseZeros s)) := by
      rw [← hf] at hspan
      exact hspan
    exact (cert _ _).mp (small_span_map (asVec_preserves treeZ4Ops treeZ4Neg _) hh))
  have eCost (w : W) :
      pathLength (fun s => ArithmeticWire.boundary (outside s) ends) lengthNew newTree.edges w =
      total lengthNew (simplePath (ends w).1 (ends w).2) := by
    rw [← AddressTree.tree_path_cost newTree (hend w).1 (hend w).2 lengthNew,
      ArithmeticWeightedTree.rooted_path_cost_eq route ends]
    congr 1
    funext s z
    exact complement_boundary ends s z
  have rhs :
      product (fun w => dim w ^ pathLength
        (fun s => ArithmeticWire.boundary (outside s) ends) lengthNew newTree.edges w) wires =
      product (fun w => dim w ^ total lengthNew (simplePath (ends w).1 (ends w).2)) wires :=
    product_values wires _ _ (fun w _ => congrArg (HPow.hPow (dim w)) (eCost w))
  rw [rhs] at hmain
  exact (direct_width_cost_preserved oldTree D rk lengthOld lengthNew hsum) ▸ hmain

#print axioms routed_lower_after_subdivision
end AddressTree.Subdivision
