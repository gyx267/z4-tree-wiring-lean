import ArithmeticResidueNAllModuli

namespace AddressTree.Subdivision.ModRouting
open AddressTree (Address simplePath)
open ArithmeticAssembly ArithmeticAssembly.Recursive
open ArithmeticWeightedTree (product total)
open ArithmeticWire (registryEntry HasSmallSpan columnOps residueNOps)
open AddressTree.Subdivision
variable {mm : Nat}
local notation "NR" => Fin (mm+1)
local notation "wo" => residueNOps mm

/-- For every positive modulus, the exact cut generator product is the least
routing cost in the canonical finite tree model, with arbitrary finite
subdivisions and nonnegative rational segment lengths. -/
theorem all_moduli_uniform_rational_subdivision_optimum {loc : Nat} {ds : List Nat}
    (ss : Shapes ds) (posRoot : 0 < loc) (pos : PositiveShapes ss)
    (T : Fin loc → Coords ds → NR) (D : Address → Nat) :
    let shape := Shape.mk loc ss
    let oldTree := canonicalAddressTree shape
    let tree := subdividedTree oldTree D
    let dims := extDims D (addressDimensions shape)
    let physical := Recursive.ModRouting.canonicalTarget shape (Recursive.ModRouting.rootEntries T)
    let tensor := extTargetN D physical
    let attainingEnds := stretchEnds D (safeDirectEnds oldTree)
    ∃ rk : Address → Nat, ∃ wd : Address → Nat,
    ∃ C : ∀ v, Fin (dims v) → (Address → Nat) → NR,
      (∀ e ∈ oldTree.edges, wd e = max 1 (rk e)) ∧
      (∀ e ∈ oldTree.edges, 1 ≤ wd e) ∧
      (∀ w, (attainingEnds w).1 ∈ tree.vertices ∧ (attainingEnds w).2 ∈ tree.vertices) ∧
      (∀ x, registryEntry wo 1 attainingEnds wd tree.vertices oldTree.edges
        (fun _ => 0) C x = tensor x) ∧
      (∀ e k, HasSmallSpan (columnOps wo) k
        (geometricRowsN (canonicalAddressLabels shape).1 physical
          (defaultPhysical shape ⟨posRoot,pos⟩) e) ↔ rk e ≤ k) ∧
      ∀ F G : FractionLength,
        (∀ s ∈ tree.edges, F.numerator s * G.denominator s = G.numerator s * F.denominator s) →
        ∀ q : Nat, 0 < q → (∀ s ∈ tree.edges, G.denominator s ∣ q) →
        let lenNew := G.scaled q
        let lenOld := fun e => total lenNew (edgeSegments D e)
        let optimum := product (fun e => (max 1 (rk e))^(lenOld e)) oldTree.edges
        (∀ e ∈ oldTree.edges, (summedOriginal oldTree D F).numerator e * q =
           lenOld e * (summedOriginal oldTree D F).denominator e) ∧
        (product (fun w => wd w ^ (total lenNew (simplePath (attainingEnds w).1
          (attainingEnds w).2))) oldTree.edges = optimum) ∧
        (product (fun e => (max 1 (rk (eraseZeros e)))^(lenNew e)) tree.edges = optimum) ∧
        (∀ {W : Type} [DecidableEq W] (ends : W → Address × Address)
          (otherDim : W → Nat) (wires : List W) (_hn : wires.Nodup) (env : W → Nat)
          (other : ∀ v, Fin (dims v) → (W → Nat) → NR),
          (∀ w, (ends w).1 ∈ tree.vertices ∧ (ends w).2 ∈ tree.vertices) →
          (∀ w ∈ wires, 1 ≤ otherDim w) →
          (∀ x, registryEntry wo 1 ends otherDim tree.vertices wires env other x = tensor x) →
          optimum ≤
            product (fun w => (otherDim w)^(total lenNew (simplePath (ends w).1 (ends w).2))) wires) :=
  uniform_rational_subdivision_optimum
    (ArithmeticWire.residueN_freeSplit_all mm) ss posRoot pos T D

#print axioms all_moduli_uniform_rational_subdivision_optimum
end AddressTree.Subdivision.ModRouting
