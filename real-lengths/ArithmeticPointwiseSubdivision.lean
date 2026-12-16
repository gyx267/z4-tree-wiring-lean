import ArithmeticRationalSubdivision

namespace AddressTree.Subdivision
open AddressTree (Address Tree simplePath)
open ArithmeticAssembly ArithmeticAssembly.Recursive
open ArithmeticWeightedTree (product total)
open ArithmeticWire (Residue4 residue4Ops registryEntry HasSmallSpan vecOps)
local notation "wo" => residue4Ops

private theorem zero_total {A : Type} (es : List A) : total (fun _ => 0) es = 0 := by
  induction es <;> simp_all [total]

theorem z4_uniform_all_integer_subdivision_optimum
    {loc : Nat} {ds : List Nat} (ss : Shapes ds) (posRoot : 0 < loc) (pos : PositiveShapes ss)
    (T : Fin loc → Coords ds → Residue4)
    (D : Address → Nat) :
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
      ∀ lenNew : Address → Nat,
        let lenOld := fun e => total lenNew (edgeSegments D e)
        let optimum := product (fun e => (max 1 (rk e))^(lenOld e)) oldTree.edges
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
  obtain ⟨rk,wd,C,hwd,hpos,hend,hC,hrank,_,_,_⟩ :=
    z4_uniform_integer_subdivision_optimum ss posRoot pos T D (fun _ => 0)
      (fun _ => 0) (fun _ _ => zero_total _)
  refine ⟨rk,wd,C,hwd,hpos,hend,hC,hrank,?_⟩
  intro lenNew lenOld optimum
  have geom := direct_width_cost_preserved oldTree D rk lenOld lenNew (fun _ _ => rfl)
  refine ⟨?_,geom,?_⟩
  · have hEnds0 := safe_direct_endpoint_membership oldTree
    refine (registered_distance_cost_stretched oldTree D lenOld lenNew (fun _ _ => rfl)
      (safeDirectEnds oldTree) wd oldTree.edges hEnds0).trans ?_
    apply product_values
    intro e he
    rw [safeDirectEnds,if_pos he,directEnds,parent_catalog_distance e lenOld (AddressTree.edge_mem.mp he).2,hwd e he]
  · intro W inst ends otherDim wires hn env other endsValid posValid agrees
    obtain ⟨rk',hrank',hLower⟩ := routed_lower_after_subdivision shape
      (canonicalTarget shape (rootEntries T)) (defaultPhysical shape ⟨posRoot,pos⟩) D lenOld lenNew (fun _ _ => rfl)
    have eqRank : rk' = rk := by
      funext e
      exact Nat.le_antisymm
        ((hrank' e (rk e)).mp ((hrank e (rk e)).mpr (Nat.le_refl _)))
        ((hrank e (rk' e)).mp ((hrank' e (rk' e)).mpr (Nat.le_refl _)))
    subst rk'
    exact hLower ends otherDim wires hn env other endsValid posValid agrees


/-- The segment factor multiplies the dimensions of all wires whose unique tree paths cross the segment. -/
def segmentFactor {W : Type} (ends : W → Address × Address) (dim : W → Nat)
    (wires : List W) (s : Address) : Nat :=
  product (fun w => if s ∈ simplePath (ends w).1 (ends w).2 then dim w else 1) wires

private theorem spike_total {A : Type} [DecidableEq A] (a : A) (es : List A)
    (hn : es.Nodup) : total (fun x => if x = a then 1 else 0) es = if a ∈ es then 1 else 0 := by
  induction es with
  | nil => simp [total]
  | cons e es ih =>
    obtain ⟨hne, htail⟩ := List.nodup_cons.mp hn
    by_cases he : e = a
    · subst e
      simp [total, ih htail, hne]
    · simp [total, ih htail, he, Ne.symm he]

private theorem segment_factor_spike {W : Type} (ends : W → Address × Address)
    (dim : W → Nat) (wires : List W) (s : Address) :
    product (fun w => (dim w) ^ total (fun x => if x = s then 1 else 0)
        (simplePath (ends w).1 (ends w).2)) wires = segmentFactor ends dim wires s := by
  apply product_values
  intro w _
  rw [spike_total _ _ (AddressTree.simplePath_nodup _ _)]
  split <;> simp

private theorem rank_factor_spike (tree : Tree) (rk : Address → Nat)
    (s : Address) (hs : s ∈ tree.edges) :
    product (fun e => (max 1 (rk (eraseZeros e)))^(if e = s then (1 : Nat) else 0)) tree.edges =
      max 1 (rk (eraseZeros s)) := by
  have aux (xs : List Address) (h : xs.Nodup) :
      product (fun e => (max 1 (rk (eraseZeros e)))^(if e = s then (1 : Nat) else 0)) xs =
        if s ∈ xs then max 1 (rk (eraseZeros s)) else 1 := by
    induction xs with
    | nil => simp [product]
    | cons e es ih =>
      obtain ⟨hne, htail⟩ := List.nodup_cons.mp h
      by_cases he : e = s
      · subst e; simp [product, ih htail, hne]
      · simp [product, ih htail, he, Ne.symm he]
  simpa [hs] using aux tree.edges (AddressTree.edges_nodup tree)

/-- All refined-edge cut factors attain their individual optima simultaneously.
No notion of distance or real numbers is assumed. -/
theorem z4_uniform_subdivision_cut_factor_optimum
    {loc : Nat} {ds : List Nat} (ss : Shapes ds) (posRoot : 0 < loc) (pos : PositiveShapes ss)
    (T : Fin loc → Coords ds → Residue4)
    (D : Address → Nat) :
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
      (∀ s ∈ tree.edges, segmentFactor attainingEnds wd oldTree.edges s =
        max 1 (rk (eraseZeros s))) ∧
      (∀ {W : Type} [DecidableEq W] (ends : W → Address × Address)
        (otherDim : W → Nat) (wires : List W) (_hn : wires.Nodup) (env : W → Nat)
        (other : ∀ v, Fin (dims v) → (W → Nat) → Residue4),
        (∀ w, (ends w).1 ∈ tree.vertices ∧ (ends w).2 ∈ tree.vertices) →
        (∀ w ∈ wires, 1 ≤ otherDim w) →
        (∀ x, registryEntry wo 1 ends otherDim tree.vertices wires env other x = tensor x) →
        ∀ s ∈ tree.edges, max 1 (rk (eraseZeros s)) ≤ segmentFactor ends otherDim wires s) := by
  intro shape oldTree tree dims tensor attainingEnds
  obtain ⟨rk,wd,C,hwd,hpos,hend,hC,hrank,hu⟩ :=
    z4_uniform_all_integer_subdivision_optimum ss posRoot pos T D
  refine ⟨rk,wd,C,hwd,hpos,hend,hC,hrank,?_,?_⟩
  · intro s hs
    obtain ⟨htop,hgeo,_⟩ := hu (fun e => if e = s then 1 else 0)
    exact (segment_factor_spike _ _ _ _).symm.trans
      (htop.trans (hgeo.symm.trans (rank_factor_spike tree rk s hs)))
  · intro W inst ends otherDim wires hn env other endsValid posValid agrees s hs
    obtain ⟨_,hgeo,hlower⟩ := hu (fun e => if e = s then 1 else 0)
    rw [← rank_factor_spike tree rk s hs, hgeo, ← segment_factor_spike]
    exact hlower ends otherDim wires hn env other endsValid posValid agrees

#print axioms z4_uniform_all_integer_subdivision_optimum
#print axioms z4_uniform_subdivision_cut_factor_optimum
end AddressTree.Subdivision
