import ArithmeticSubdivisionOptimum
import ArithmeticRationalScaling

namespace AddressTree.Subdivision
open ArithmeticAssembly ArithmeticAssembly.Recursive
open ArithmeticWeightedTree (product total)
open ArithmeticWire (Residue4 residue4Ops registryEntry HasSmallSpan vecOps)
local notation "wo" => residue4Ops

/-- The original edge length is the exact sum of the refined rational lengths,
represented over the product of all refined-edge denominators. -/
def summedOriginal (tree : Tree) (D : Address → Nat) (F : FractionLength) : FractionLength :=
  let Q := F.common (subdividedTree tree D)
  ⟨fun e => total (F.scaled Q) (edgeSegments D e), fun _ => Q, fun _ => F.common_pos _⟩

theorem segment_mem_subdivided {tree : Tree} {D : Address → Nat} {e s : Address}
    (he : e ∈ tree.edges) (hs : s ∈ edgeSegments D e) : s ∈ (subdividedTree tree D).edges := by
  rw [subdivided_edges]
  exact List.mem_flatMap.mpr ⟨e,he,hs⟩

theorem FractionLength.cross_repr_scale {F G : FractionLength} (Q q : Nat) {e : Address}
    (hf : F.denominator e ∣ Q) (hg : G.denominator e ∣ q)
    (h : F.numerator e * G.denominator e = G.numerator e * F.denominator e) :
    F.scaled Q e * q = G.scaled q e * Q := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (F.positive e) (G.positive e))
  calc
    F.scaled Q e * q * (F.denominator e * G.denominator e) =
        (F.scaled Q e * F.denominator e) * (q * G.denominator e) := by ac_rfl
    _ = (F.numerator e * Q) * (q * G.denominator e) := by rw [F.clears Q hf]
    _ = (F.numerator e * G.denominator e) * (q * Q) := by ac_rfl
    _ = (G.numerator e * F.denominator e) * (q * Q) := by rw [h]
    _ = (G.numerator e * q) * (Q * F.denominator e) := by ac_rfl
    _ = (G.scaled q e * G.denominator e) * (Q * F.denominator e) := by rw [G.clears q hg]
    _ = G.scaled q e * Q * (F.denominator e * G.denominator e) := by ac_rfl

/-- Exact cross-multiplied compatibility of the derived original lengths
with any equivalent segment encoding and its common scale. -/
theorem scaled_original_subdivision_sum (oldTree : Tree) (D : Address → Nat)
    (F G : FractionLength) (q : Nat)
    (equiv : ∀ s ∈ (subdividedTree oldTree D).edges,
      F.numerator s * G.denominator s = G.numerator s * F.denominator s)
    (dvd : ∀ s ∈ (subdividedTree oldTree D).edges, G.denominator s ∣ q)
    (e : Address) (he : e ∈ oldTree.edges) :
    (summedOriginal oldTree D F).numerator e * q =
      total (G.scaled q) (edgeSegments D e) * (summedOriginal oldTree D F).denominator e := by
  apply cross_total
  intro s hs
  have hm := segment_mem_subdivided he hs
  exact FractionLength.cross_repr_scale (F.common _) q (F.common_dvd _ hm) (dvd s hm) (equiv s hm)

/-- Independently provided original fractions with the correct summed value
also satisfy the integer segment-sum relation at any joint clearing scale. -/
theorem joint_scaled_subdivision_sum (oldTree : Tree) (D : Address → Nat)
    (F G P : FractionLength) (q : Nat)
    (equiv : ∀ s ∈ (subdividedTree oldTree D).edges,
      F.numerator s * G.denominator s = G.numerator s * F.denominator s)
    (dvd : ∀ s ∈ (subdividedTree oldTree D).edges, G.denominator s ∣ q)
    (e : Address) (he : e ∈ oldTree.edges)
    (dvdOld : P.denominator e ∣ q)
    (oldEq : P.numerator e * (summedOriginal oldTree D F).denominator e =
      (summedOriginal oldTree D F).numerator e * P.denominator e) :
    P.scaled q e = total (G.scaled q) (edgeSegments D e) := by
  let A := summedOriginal oldTree D F
  have h := scaled_original_subdivision_sum oldTree D F G q equiv dvd e he
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (P.positive e) (A.positive e))
  calc
    P.scaled q e * (P.denominator e * A.denominator e) =
        (P.scaled q e * P.denominator e) * A.denominator e := by ac_rfl
    _ = (P.numerator e * q) * A.denominator e := by rw [P.clears q dvdOld]
    _ = (P.numerator e * A.denominator e) * q := by ac_rfl
    _ = (A.numerator e * P.denominator e) * q := by rw [oldEq]
    _ = (A.numerator e * q) * P.denominator e := by ac_rfl
    _ = (total (G.scaled q) (edgeSegments D e) * A.denominator e) * P.denominator e := by rw [h]
    _ = total (G.scaled q) (edgeSegments D e) * (P.denominator e * A.denominator e) := by ac_rfl

/-- For arbitrary nonnegative rational segment lengths, one attaining
ordinary registry on the refined tree works for every equivalent refined
fraction representation and every positive common denominator. -/
theorem z4_uniform_rational_subdivision_optimum
    {loc : Nat} {ds : List Nat} (ss : Shapes ds) (posRoot : 0 < loc) (pos : PositiveShapes ss)
    (T : Fin loc → Coords ds → Residue4)
    (D : Address → Nat) (F : FractionLength) :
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
      ∀ G : FractionLength,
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
          (other : ∀ v, Fin (dims v) → (W → Nat) → Residue4),
          (∀ w, (ends w).1 ∈ tree.vertices ∧ (ends w).2 ∈ tree.vertices) →
          (∀ w ∈ wires, 1 ≤ otherDim w) →
          (∀ x, registryEntry wo 1 ends otherDim tree.vertices wires env other x = tensor x) →
          optimum ≤
            product (fun w => (otherDim w)^(total lenNew (simplePath (ends w).1 (ends w).2))) wires) := by
  intro shape oldTree tree dims tensor attainingEnds
  let L0 := F.scaled (F.common tree)
  let K0 := fun e => total L0 (edgeSegments D e)
  obtain ⟨rk,wd,C,hwd,hpos,hend,hC,hrank,_,hgeo0,hlower⟩ :=
    z4_uniform_integer_subdivision_optimum ss posRoot pos T D K0 L0 (fun _ _ => rfl)
  refine ⟨rk,wd,C,hwd,hpos,hend,hC,hrank,?_⟩
  intro G hEq q hq hdvd lenNew lenOld optimum
  have geom := direct_width_cost_preserved oldTree D rk lenOld lenNew (fun _ _ => rfl)
  refine ⟨scaled_original_subdivision_sum oldTree D F G q hEq hdvd,?_,geom,?_⟩
  · have hEnds0 := safe_direct_endpoint_membership oldTree
    refine (registered_distance_cost_stretched oldTree D lenOld lenNew (fun _ _ => rfl)
      (safeDirectEnds oldTree) wd oldTree.edges hEnds0).trans ?_
    apply product_values
    intro e he
    rw [safeDirectEnds,if_pos he,directEnds,parent_catalog_distance e lenOld (AddressTree.edge_mem.mp he).2,hwd e he]
  · intro W inst ends otherDim wires hn env other endsValid posValid agrees
    have hF : rationalComparison F (F.common tree) tree ends otherDim (rk ∘ eraseZeros) wires := by
      unfold rationalComparison
      change product (fun e => max 1 (rk (eraseZeros e)) ^ L0 e) tree.edges ≤ _
      rw [hgeo0]
      exact hlower ends otherDim wires hn env other endsValid posValid agrees
    have hG := (rationalComparison_same_fractions F G tree ends otherDim (rk ∘ eraseZeros) wires
      endsValid hEq).mp hF
    have hGD := (rationalComparison_invariant G (G.common tree) q tree ends otherDim
      (rk ∘ eraseZeros) wires endsValid (G.common_pos tree) hq (fun _ hs => G.common_dvd tree hs) hdvd).mp hG
    unfold rationalComparison at hGD
    change product (fun e => max 1 (rk (eraseZeros e)) ^ lenNew e) tree.edges ≤ _ at hGD
    rw [geom] at hGD
    exact hGD

#print axioms scaled_original_subdivision_sum
#print axioms joint_scaled_subdivision_sum
#print axioms z4_uniform_rational_subdivision_optimum
end AddressTree.Subdivision
