import ArithmeticRationalSubdivision
import ArithmeticResidueNBezout

namespace AddressTree.Subdivision
open AddressTree (Address simplePath route)
open ArithmeticAssembly ArithmeticAssembly.Recursive
open ArithmeticWeightedTree (total rootedPathCost pathLength rootedSide product)
open ArithmeticWire (HasSmallSpan columnOps residueNOps residueNLaws residueNCutScalar
  residueNBezout residueNCutProduct exists_exact_generator_rank registryEntry mergePorts)

def geometricRowsN {R : Type} {dims : Address → Nat} (ls : PortLabels dims ds)
    (T : (∀ v, Fin (dims v)) → R) (fallback : ∀ v, Fin (dims v)) (e : Address) :
    List (Fin (productDimension (restrictLabels (inside e) ls).1) → R) :=
  let left := restrictLabels (outside e) ls
  let right := restrictLabels (inside e) ls
  (enumCoords left.1).map (fun i j => T (mergePorts (outside e)
    (fillPorts left.2 i fallback)
    (fillPorts right.2 (splitProduct right.1 j) fallback)))

def extTargetN {R : Type} (D : Address → Nat) {dims : Address → Nat}
    (T : (∀ v, Fin (dims v)) → R) (x : ∀ v, Fin (extDims D dims v)) : R :=
  T (pullOrig D dims x)

/-- All positive moduli: exact generator ranks on the original tree give
a lower bound simultaneously for every finite subdivision and every assignment
of nonnegative integer edge lengths. This theorem does not assert attainment. -/
theorem residueN_routed_lower_after_subdivision (m : Nat) {d : Nat} (shape : Shape d)
    (T : (∀ v, Fin (addressDimensions shape v)) → Fin (m+1))
    (fb : ∀ v, Fin (addressDimensions shape v))
    :
    let oldTree := canonicalAddressTree shape
    let wo := residueNOps m
    let ls := (canonicalAddressLabels shape).1
    ∃ rk : Address → Nat,
    (∀ e k, HasSmallSpan
      (columnOps wo)
      k (geometricRowsN ls T fb e) ↔ rk e ≤ k) ∧
    ∀ (D lengthNew : Address → Nat),
    let newTree := subdividedTree oldTree D
    let dimP := extDims D (addressDimensions shape)
    let lengthOld := fun e => total lengthNew (edgeSegments D e)
    ∀ {W : Type} [DecidableEq W] (ends : W → Address × Address)
      (dim : W → Nat) (wires : List W) (_hn : wires.Nodup) (env : W → Nat)
      (C : ∀ v, Fin (dimP v) → (W → Nat) → Fin (m+1)),
      (∀ w, (ends w).1 ∈ newTree.vertices ∧ (ends w).2 ∈ newTree.vertices) →
      (∀ w ∈ wires, 1 ≤ dim w) →
      (∀ x, registryEntry wo 1 ends dim newTree.vertices wires env C x = extTargetN D T x) →
      product (fun e => (max 1 (rk e))^(lengthOld e)) oldTree.edges ≤
        product (fun w => (dim w)^(total lengthNew (simplePath (ends w).1 (ends w).2))) wires := by
  intro oldTree wo ls
  let ex := fun e => exists_exact_generator_rank (columnOps wo) (geometricRowsN ls T fb e)
  let rk := fun e => Classical.choose (ex e)
  have cert := fun e => Classical.choose_spec (ex e)
  refine ⟨rk,cert,?_⟩
  intro D lengthNew newTree dimP lengthOld W inst ends dim wires hn env C hend valid realizes
  let I := fun s => Coords (restrictLabels (outside (eraseZeros s)) ls).1
  let J := fun s => Fin (productDimension (restrictLabels (inside (eraseZeros s)) ls).1)
  let L : ∀ s, I s → ∀ v, Fin (addressDimensions shape v) :=
    fun s i => fillPorts (restrictLabels (outside (eraseZeros s)) ls).2 i fb
  let R : ∀ s, J s → ∀ v, Fin (addressDimensions shape v) :=
    fun s j => fillPorts (restrictLabels (inside (eraseZeros s)) ls).2 (splitProduct _ j) fb
  have lo := ArithmeticWeightedTree.global_network_lower (residueNLaws m) (residueNCutScalar m)
    (residueNBezout m) (residueNCutProduct m) outside ends dim lengthNew (rk ∘ eraseZeros)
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
      unfold extTargetN at h
      rw [pull_merge_original D (AddressTree.edge_mem.mp he).2 hs'] at h
      exact h
    have hh : HasSmallSpan (columnOps wo) k (geometricRowsN ls T fb (eraseZeros s)) := by
      rw [← hf] at hspan
      exact hspan
    exact (cert _ _).mp hh)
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
  exact (direct_width_cost_preserved oldTree D rk lengthOld lengthNew (fun _ _ => rfl)) ▸ hmain

#print axioms residueN_routed_lower_after_subdivision

/-- The same generator ranks work for every finite subdivision, every
nonnegative rational length assignment, every equivalent segment-fraction
representation, and every positive common clearing denominator. This is an
exact integer-powered cost lower-bound; no attainment is asserted. -/
theorem residueN_uniform_rational_subdivision_lower (m : Nat) {d : Nat} (shape : Shape d)
    (T : (∀ v, Fin (addressDimensions shape v)) → Fin (m+1))
    (fb : ∀ v, Fin (addressDimensions shape v)) :
    let oldTree := canonicalAddressTree shape
    let wo := residueNOps m
    let ls := (canonicalAddressLabels shape).1
    ∃ rk : Address → Nat,
    (∀ e k, HasSmallSpan (columnOps wo) k (geometricRowsN ls T fb e) ↔ rk e ≤ k) ∧
    ∀ (D : Address → Nat) (F G : FractionLength),
    let newTree := subdividedTree oldTree D
    let dimP := extDims D (addressDimensions shape)
    (∀ s ∈ newTree.edges, F.numerator s * G.denominator s = G.numerator s * F.denominator s) →
    ∀ (q : Nat), 0 < q → (∀ s ∈ newTree.edges, G.denominator s ∣ q) →
    let lengthNew := G.scaled q
    let lengthOld := fun e => total lengthNew (edgeSegments D e)
    let bound := product (fun e => (max 1 (rk e))^(lengthOld e)) oldTree.edges
    (∀ e ∈ oldTree.edges,
      (summedOriginal oldTree D F).numerator e * q =
        lengthOld e * (summedOriginal oldTree D F).denominator e) ∧
    (product (fun s => (max 1 (rk (eraseZeros s)))^(lengthNew s)) newTree.edges = bound) ∧
    ∀ {W : Type} [DecidableEq W] (ends : W → Address × Address)
      (dim : W → Nat) (wires : List W) (_hn : wires.Nodup) (env : W → Nat)
      (C : ∀ v, Fin (dimP v) → (W → Nat) → Fin (m+1)),
      (∀ w, (ends w).1 ∈ newTree.vertices ∧ (ends w).2 ∈ newTree.vertices) →
      (∀ w ∈ wires, 1 ≤ dim w) →
      (∀ x, registryEntry wo 1 ends dim newTree.vertices wires env C x = extTargetN D T x) →
      bound ≤ product (fun w => (dim w)^(total lengthNew (simplePath (ends w).1 (ends w).2))) wires := by
  intro oldTree wo ls
  obtain ⟨rk,cert,lower⟩ := residueN_routed_lower_after_subdivision m shape T fb
  refine ⟨rk,cert,?_⟩
  intro D F G newTree dimP same q _ cleared lengthNew lengthOld bound
  refine ⟨scaled_original_subdivision_sum oldTree D F G q same cleared,?_,?_⟩
  · exact direct_width_cost_preserved oldTree D rk lengthOld lengthNew (fun _ _ => rfl)
  · exact lower D lengthNew

#print axioms residueN_uniform_rational_subdivision_lower
end AddressTree.Subdivision
