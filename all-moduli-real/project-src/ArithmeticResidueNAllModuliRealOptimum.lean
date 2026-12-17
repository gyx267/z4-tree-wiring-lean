import ArithmeticResidueNRealOptimum
import ArithmeticResidueNAllModuli

/-! The full nonnegative real-weighted routed tree optimum for every positive
modulus. The scalar free-split hypothesis of the conditional bridge is
discharged by the prime-power/CRT theorem. -/
namespace AddressTree.Subdivision.ModRouting
open AddressTree (Address Tree simplePath)
open ArithmeticAssembly ArithmeticAssembly.Recursive
open ArithmeticWeightedTree (product total)
open ArithmeticWire (registryEntry HasSmallSpan columnOps residueNOps)
open AddressTree.Subdivision
variable {mm : Nat}
local notation "NR" => Fin (mm+1)
local notation "wo" => residueNOps mm

theorem all_moduli_uniform_real_subdivision_optimum {loc : Nat} {ds : List Nat}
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
      ∀ len : Address → ℝ, (∀ s ∈ tree.edges, 0 ≤ len s) →
        let opt := realSum (fun s => len s * Real.log ((max 1 (rk (eraseZeros s)) : Nat) : ℝ)) tree.edges
        opt = realSum (fun e => realSum len (edgeSegments D e) * Real.log ((max 1 (rk e) : Nat) : ℝ)) oldTree.edges ∧
        realWireCost attainingEnds wd oldTree.edges len = opt ∧
        (∀ {W : Type} [DecidableEq W] (ends : W → Address × Address)
          (otherDim : W → Nat) (wires : List W) (_hn : wires.Nodup) (env : W → Nat)
          (other : ∀ v, Fin (dims v) → (W → Nat) → NR),
          (∀ w, (ends w).1 ∈ tree.vertices ∧ (ends w).2 ∈ tree.vertices) →
          (∀ w ∈ wires, 1 ≤ otherDim w) →
          (∀ x, registryEntry wo 1 ends otherDim tree.vertices wires env other x = tensor x) →
          opt ≤ realWireCost ends otherDim wires len) :=
  uniform_real_subdivision_optimum (ArithmeticWire.residueN_freeSplit_all mm) ss posRoot pos T D

#print axioms all_moduli_uniform_real_subdivision_optimum
end AddressTree.Subdivision.ModRouting
