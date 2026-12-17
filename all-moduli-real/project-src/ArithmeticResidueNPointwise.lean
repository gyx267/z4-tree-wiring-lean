import ArithmeticResidueNRationalOptimum

namespace AddressTree.Subdivision.ModRouting
open AddressTree (Address Tree simplePath)
open ArithmeticAssembly ArithmeticAssembly.Recursive
open ArithmeticWeightedTree (product total)
open ArithmeticWire (registryEntry HasSmallSpan columnOps residueNOps)
open AddressTree.Subdivision
variable {mm : Nat}
local notation "NR" => Fin (mm+1)
local notation "wo" => residueNOps mm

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

private def spikeFraction (s : Address) : FractionLength :=
  ⟨fun x => if x = s then 1 else 0, fun _ => 1, fun _ => Nat.zero_lt_one⟩

@[simp] private theorem spike_fraction_scaled (s : Address) :
    (spikeFraction s).scaled 1 = fun x => if x = s then 1 else 0 := by
  funext x
  simp [spikeFraction, FractionLength.scaled]

/-- A single registry simultaneously attains each segment's minimum
crossing-dimension product, conditional on the scalar free-split property. -/
theorem uniform_subdivision_cut_factor_optimum {loc : Nat} {ds : List Nat}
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
      (∀ s ∈ tree.edges, segmentFactor attainingEnds wd oldTree.edges s =
        max 1 (rk (eraseZeros s))) ∧
      (∀ {W : Type} [DecidableEq W] (ends : W → Address × Address)
        (otherDim : W → Nat) (wires : List W) (_hn : wires.Nodup) (env : W → Nat)
        (other : ∀ v, Fin (dims v) → (W → Nat) → NR),
        (∀ w, (ends w).1 ∈ tree.vertices ∧ (ends w).2 ∈ tree.vertices) →
        (∀ w ∈ wires, 1 ≤ otherDim w) →
        (∀ x, registryEntry wo 1 ends otherDim tree.vertices wires env other x = tensor x) →
        ∀ s ∈ tree.edges, max 1 (rk (eraseZeros s)) ≤ segmentFactor ends otherDim wires s) := by
  intro shape oldTree tree dims physical tensor attainingEnds
  obtain ⟨rk,wd,C,hwd,hpos,hend,hC,hrank,hu⟩ :=
    uniform_rational_subdivision_optimum split ss posRoot pos T D
  refine ⟨rk,wd,C,hwd,hpos,hend,hC,hrank,?_,?_⟩
  · intro s hs
    let G := spikeFraction s
    obtain ⟨_,htop,hgeo,_⟩ := hu G G (fun _ _ => rfl) 1 Nat.zero_lt_one (fun _ _ => Nat.dvd_refl 1)
    simp only [G, spike_fraction_scaled] at htop hgeo
    exact (segment_factor_spike _ _ _ _).symm.trans
      (htop.trans (hgeo.symm.trans (rank_factor_spike tree rk s hs)))
  · intro W inst ends otherDim wires hn env other endsValid posValid agrees s hs
    let G := spikeFraction s
    obtain ⟨_,_,hgeo,hlower⟩ := hu G G (fun _ _ => rfl) 1 Nat.zero_lt_one (fun _ _ => Nat.dvd_refl 1)
    simp only [G, spike_fraction_scaled] at hgeo hlower
    rw [← rank_factor_spike tree rk s hs, hgeo, ← segment_factor_spike]
    exact hlower ends otherDim wires hn env other endsValid posValid agrees

#print axioms uniform_subdivision_cut_factor_optimum
end AddressTree.Subdivision.ModRouting
