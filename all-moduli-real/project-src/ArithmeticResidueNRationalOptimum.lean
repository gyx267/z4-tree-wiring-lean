import ArithmeticResidueNDirectRegistry
namespace AddressTree.Subdivision.ModRouting
open AddressTree (Address simplePath)
open ArithmeticAssembly ArithmeticAssembly.Recursive
open ArithmeticWeightedTree (product total)
open ArithmeticWire (registryEntry localProduct incidentEnv HasSmallSpan columnOps residueNOps residueNLaws
  residueNCutScalar residueNCutProduct)
open AddressTree.Subdivision
variable {mm : Nat}
local notation "NR" => Fin (mm+1)
local notation "ao" => residueNTreeOps mm
local notation "wo" => residueNOps mm
local notation "ringL" => residueNTreeLaws mm
local notation "ringU" => residueNTreeUnit mm
def stretchCoefficients {W : Type} (D : Address → Nat) {dims : Address → Nat}
    (C : ∀ v, Fin (dims v) → (W → Nat) → NR) :
    ∀ v, Fin (extDims D dims v) → (W → Nat) → NR :=
  fun v p env =>
    if h : stretch D (eraseZeros v) = v then
      C (eraseZeros v) (p.cast (by simp [extDims,h])) env
    else 1

theorem coefficient_value_eq {W : Type} {dims : Address → Nat}
    (C : ∀ v, Fin (dims v) → (W → Nat) → NR) {a b : Address}
    (eq : a = b) (i : Fin (dims a)) (j : Fin (dims b)) (h : i.val = j.val) (env : W→Nat) :
    C a i env = C b j env := by
  subst b
  exact congrArg (fun k => C a k env) (Fin.ext h)

theorem original_coefficient {W : Type} (D : Address → Nat) {dims : Address → Nat}
    (C : ∀ v, Fin (dims v) → (W → Nat) → NR) (x : ∀ v, Fin (extDims D dims v))
    (v : Address) (env : W → Nat) :
    stretchCoefficients D C (stretch D v) (x (stretch D v)) env =
      C v (pullOrig D dims x v) env := by
  unfold stretchCoefficients
  have he := erase_stretch D v
  rw [dif_pos (congrArg (stretch D) he)]
  exact coefficient_value_eq C he _ _ rfl env

theorem auxiliary_coefficient {W : Type} (D : Address → Nat) {dims : Address → Nat}
    (C : ∀ v, Fin (dims v) → (W → Nat) → NR) {e : Address} (ne : e ≠ [])
    (n : Nat) (hn : n < D e) (x : ∀ v, Fin (extDims D dims v)) (env : W → Nat) :
    stretchCoefficients D C (labelledSegment D e n) (x (labelledSegment D e n)) env = 1 := by
  unfold stretchCoefficients
  apply dif_neg
  intro h
  rw [erase_segment D ne,← terminal_segment D ne] at h
  exact (Nat.ne_of_lt hn) (segment_eq_index D h.symm)

theorem localProduct_units {A : Type} (xs : List A) :
    localProduct wo (1 : NR) (fun _ : A => 1) xs = 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => change 1 * localProduct wo 1 (fun _ : A => 1) xs = 1; rw [ih]; exact Fin.one_mul (1 : NR)

theorem localProduct_flatMap {A B : Type} (f : B → NR) (g : A → List B) (xs : List A) :
    localProduct wo 1 f (xs.flatMap g) = localProduct wo 1 (fun a => localProduct wo 1 f (g a)) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.flatMap_cons,ArithmeticWire.localProduct_append (residueNCutProduct mm),ih]
    rfl

theorem segment_factor_product {W : Type} [DecidableEq W] (D : Address → Nat)
    {dims : Address → Nat} (C : ∀ v, Fin (dims v) → (W → Nat) → NR) (ends : W → Address × Address)
    (x : ∀ v, Fin (extDims D dims v)) {e : Address} (ne : e ≠ []) (env : W → Nat) :
    localProduct wo 1
      (fun v => stretchCoefficients D C v (x v) (incidentEnv (stretchEnds D ends) v env))
      (edgeSegments D e) =
    C e (pullOrig D dims x e) (incidentEnv ends e env) := by
  unfold edgeSegments
  rw [Recursive.ModRouting.localProduct_map_exact,List.range_succ,ArithmeticWire.localProduct_append (residueNCutProduct mm)]
  have hleft :
    localProduct wo 1
      (fun n => stretchCoefficients D C (labelledSegment D e n) (x (labelledSegment D e n))
        (incidentEnv (stretchEnds D ends) (labelledSegment D e n) env)) (List.range (D e)) = 1 := by
    calc
      _ = localProduct wo 1 (fun _ : Nat => 1) (List.range (D e)) := by
        apply ArithmeticWire.localProduct_congr
        intro n hn
        exact auxiliary_coefficient D C ne n (List.mem_range.mp hn) x _
      _ = _ := localProduct_units _
  rw [hleft,(residueNCutProduct mm).oneMul]
  change (residueNOps mm).smul (stretchCoefficients D C (labelledSegment D e (D e)) (x (labelledSegment D e (D e)))
      (incidentEnv (stretchEnds D ends) (labelledSegment D e (D e)) env)) 1 = _
  rw [terminal_segment D ne,original_coefficient,incident_stretch,(residueNCutProduct mm).mulComm,(residueNCutProduct mm).oneMul]

theorem old_vertices_perm (T : AddressTree.Tree) : T.vertices.Perm ([]::T.edges) := by
  apply AddressTree.nodup_perm_of_mem T.nodup
  · refine List.nodup_cons.mpr ⟨fun h => (AddressTree.edge_mem.mp h).2 rfl,AddressTree.edges_nodup T⟩
  · intro e
    rw [List.mem_cons,AddressTree.edge_mem]
    constructor
    · intro h
      by_cases he : e = []
      · exact Or.inl he
      · exact Or.inr ⟨h,he⟩
    · rintro (rfl|h)
      · exact T.root
      · exact h.1

/-- Embed a single old ordinary registry into one ordinary registry of the
subdivided tree; auxiliary vertices carry unit factors and all physical
configurations are covered uniformly. -/
theorem ordinary_registry_stretched {W : Type} [DecidableEq W] (T : AddressTree.Tree)
    (D : Address → Nat) {dims : Address → Nat}
    (C : ∀ v, Fin (dims v) → (W → Nat) → NR) (ends : W → Address × Address)
    (wires : List W) (wdim : W → Nat) (env : W → Nat) (x : ∀ v, Fin (extDims D dims v)) :
    registryEntry wo 1 (stretchEnds D ends) wdim (subdividedTree T D).vertices wires env
      (stretchCoefficients D C) x =
    registryEntry wo 1 ends wdim T.vertices wires env C (pullOrig D dims x) := by
  unfold registryEntry
  apply ArithmeticWire.sumNetwork_congr
  intro b
  let f := fun v => stretchCoefficients D C v (x v) (incidentEnv (stretchEnds D ends) v b)
  let g := fun v => C v (pullOrig D dims x v) (incidentEnv ends v b)
  change localProduct wo 1 f ([] :: T.edges.flatMap (edgeSegments D)) = localProduct wo 1 g T.vertices
  rw [ArithmeticWire.localProduct_perm (residueNCutProduct mm) g (old_vertices_perm T)]
  have hroot : f [] = g [] := by
    change f (stretch D []) = g []
    exact (original_coefficient D C x [] _).trans
      (congrArg (fun d => C [] (pullOrig D dims x []) d) (incident_stretch D ends [] b))
  simp only [localProduct,hroot,localProduct_flatMap]
  congr 1
  apply ArithmeticWire.localProduct_congr
  intro e he
  exact segment_factor_product D C ends x (AddressTree.edge_mem.mp he).2 b


/-- Uniform rational optimum conditional on the scalar free-split property.
The chosen ordinary registry has no dependence on edge lengths, denominators
or their encodings. Its stretched version realizes the tensor on the refined
tree with dimension-one inserted physical ports. -/
theorem uniform_rational_subdivision_optimum {loc : Nat} {ds : List Nat}
    (split : ResidueNFreeSplit mm)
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
            product (fun w => (otherDim w)^(total lenNew (simplePath (ends w).1 (ends w).2))) wires) := by
  intro shape oldTree tree dims physical tensor attainingEnds
  obtain ⟨rk,wd,C,hwd,hpos,hend,hC,hrank⟩ :=
    Recursive.ModRouting.uniform_direct_registry split ss posRoot pos T
  let fb := defaultPhysical shape ⟨posRoot,pos⟩
  obtain ⟨rk',hrank',hLower⟩ := residueN_routed_lower_after_subdivision mm shape physical fb
  have eqRank : rk' = rk := by
    funext e
    have e1 := (hrank' e (rk e)).mp ((hrank e (rk e)).mpr (Nat.le_refl _))
    have e2 := (hrank e (rk' e)).mp ((hrank' e (rk' e)).mpr (Nat.le_refl _))
    exact Nat.le_antisymm e1 e2
  refine ⟨rk,wd,stretchCoefficients D C,hwd,hpos,?_,?_,hrank,?_⟩
  · intro w
    exact ⟨stretch_vertex_mem oldTree D (hend w).1,stretch_vertex_mem oldTree D (hend w).2⟩
  · intro x
    exact (ordinary_registry_stretched oldTree D C (safeDirectEnds oldTree) oldTree.edges wd
      (fun _ => 0) x).trans (hC (pullOrig D (addressDimensions shape) x))
  · intro F G hEq q _ hdvd lenNew lenOld optimum
    have geom := direct_width_cost_preserved oldTree D rk lenOld lenNew (fun _ _ => rfl)
    refine ⟨scaled_original_subdivision_sum oldTree D F G q hEq hdvd,?_,geom,?_⟩
    · have hEnds0 := safe_direct_endpoint_membership oldTree
      refine (registered_distance_cost_stretched oldTree D lenOld lenNew (fun _ _ => rfl)
        (safeDirectEnds oldTree) wd oldTree.edges hEnds0).trans ?_
      apply product_values
      intro e he
      rw [safeDirectEnds,if_pos he,directEnds,parent_catalog_distance e lenOld (AddressTree.edge_mem.mp he).2,hwd e he]
    · intro W inst ends otherDim wires hn env other endsValid posValid agrees
      change product (fun e => max 1 (rk e)^lenOld e) oldTree.edges ≤ _
      rw [← eqRank]
      exact hLower D lenNew ends otherDim wires hn env other endsValid posValid agrees

#print axioms uniform_rational_subdivision_optimum

theorem primePower_uniform_rational_subdivision_optimum {loc : Nat} {ds : List Nat}
    (p r : Nat) (prime : ArithmeticWire.PrimeByDivisors (p+1)) (power : mm+1 = (p+1)^r)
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
    (ArithmeticWire.residueN_primePower_optimal_free_split mm p r prime power) ss posRoot pos T D

#print axioms primePower_uniform_rational_subdivision_optimum

end AddressTree.Subdivision.ModRouting
