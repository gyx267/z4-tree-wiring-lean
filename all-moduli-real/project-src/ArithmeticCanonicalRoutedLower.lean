import ArithmeticCatalogCost
namespace ArithmeticAssembly.Recursive
open AddressTree (Address simplePath)
open ArithmeticWire (Residue4 HasSmallSpan Span Preserves vecOps columnOps residue4Ops)
open ArithmeticWeightedTree (rootedSide pathLength rootedPathCost product total)
local notation "wo" => residue4Ops
local notation "ao" => treeZ4Ops

def restrictLabels {V : Type} {dims : V → Nat} (p : V → Bool) :
    PortLabels dims ds → Σ ds', PortLabels dims ds'
  | .nil => ⟨[],.nil⟩
  | .cons v ls =>
    let tail := restrictLabels p ls
    if p v then ⟨dims v::tail.1,.cons v tail.2⟩ else tail

theorem restrict_labels_keys {V : Type} {dims : V → Nat} (p : V → Bool)
    (ls : PortLabels dims ds) : (restrictLabels p ls).2.keys = ls.keys.filter p := by
  induction ls with
  | nil => rfl
  | cons v ls ih =>
    change (if p v = true then
      (⟨dims v :: (restrictLabels p ls).1, .cons v (restrictLabels p ls).2⟩ :
        Σ ds', PortLabels dims ds')
      else restrictLabels p ls).2.keys = _
    cases h : p v <;> simp [PortLabels.keys,h,ih]

def fillPorts {V : Type} [DecidableEq V] {dims : V → Nat}
    (ls : PortLabels dims ds) (i : Coords ds) (otherwise : ∀ v, Fin (dims v)) :
    ∀ v, Fin (dims v) := fun v =>
  if h : v ∈ ls.keys then writePorts ls i ⟨v,h⟩ else otherwise v

def inside (e : Address) : Address → Bool := rootedSide AddressTree.route e
def outside (e : Address) : Address → Bool := fun v => !(inside e v)

def geometricRows {dims : Address → Nat} (ls : PortLabels dims ds)
    (T : (∀ v, Fin (dims v)) → Residue4) (fallback : ∀ v, Fin (dims v)) (e : Address) :
    List (Fin (productDimension (restrictLabels (inside e) ls).1) → Residue4) :=
  let left := restrictLabels (outside e) ls
  let right := restrictLabels (inside e) ls
  (enumCoords left.1).map (fun i j => T (ArithmeticWire.mergePorts (outside e)
    (fillPorts left.2 i fallback)
    (fillPorts right.2 (splitProduct right.1 j) fallback)))

theorem small_span_map {R A B : Type} {opsA : ArithmeticWire.Ops R A}
    {opsB : ArithmeticWire.Ops R B} {f : A → B} (p : Preserves opsA opsB f)
    {n : Nat} {xs : List A} (h : HasSmallSpan opsA n xs) :
    HasSmallSpan opsB n (xs.map f) := by
  obtain ⟨ys,hn,hs⟩ := h
  refine ⟨ys.map f,by simpa using hn,fun x => ⟨?_,?_⟩⟩
  · apply ArithmeticWire.span_mono
    intro y hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    exact ArithmeticWire.span_map p ((hs z).mp (.gen hz))
  · apply ArithmeticWire.span_mono
    intro y hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    exact ArithmeticWire.span_map p ((hs z).mpr (.gen hz))

theorem z4CutScalar : ArithmeticWire.CutScalar wo :=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
theorem z4CutProduct : ArithmeticWire.CutProductLaws wo (1 : Residue4) :=
  ⟨by decide,by decide,by decide⟩

theorem complement_boundary {W : Type} (ends : W → Address × Address) (e : Address) (w : W) :
    ArithmeticWire.boundary (outside e) ends w = ArithmeticWire.boundary (inside e) ends w := by
  cases h₁ : inside e (ends w).1 <;> cases h₂ : inside e (ends w).2 <;>
    simp [outside,ArithmeticWire.boundary,h₁,h₂]

/-- Exact cut ranks for the actual canonical tree, then the routed lower bound
against one arbitrary local registry that realizes the same tensor. Rows are
outside assignments; their columns are full inside assignments. -/
theorem geometric_integer_routed_lower {d : Nat} (shape : Shape d)
    (T : (∀ v, Fin (addressDimensions shape v)) → Residue4)
    (fallback : ∀ v, Fin (addressDimensions shape v)) (len : Address → Nat) :
    let tree := canonicalAddressTree shape
    let ls := (canonicalAddressLabels shape).1
    ∃ rk : Address → Nat,
      (∀ e k, HasSmallSpan
        (vecOps wo (productDimension (restrictLabels (inside e) ls).1)) k
        ((geometricRows ls T fallback e).map (asVec _)) ↔ rk e ≤ k) ∧
      ∀ {W : Type} [DecidableEq W] (ends : W → Address × Address)
        (dim : W → Nat) (wires : List W) (_hn : wires.Nodup) (env : W → Nat)
        (C : ∀ v, Fin (addressDimensions shape v) → (W → Nat) → Residue4),
        (∀ w, (ends w).1 ∈ tree.vertices ∧ (ends w).2 ∈ tree.vertices) →
        (∀ w ∈ wires, 1 ≤ dim w) →
        (∀ x, ArithmeticWire.registryEntry wo 1 ends dim tree.vertices wires env C x = T x) →
        product (fun e => (max 1 (rk e))^(len e)) tree.edges ≤
          product (fun w => (dim w)^(total len (simplePath (ends w).1 (ends w).2))) wires := by
  intro tree ls
  have hcert (e : Address) := ArithmeticWire.residue4_optimal_free_split _
    ((geometricRows ls T fallback e).map (asVec _))
  have hex : ∀ e, ∃ r, ∀ k, HasSmallSpan
      (vecOps wo (productDimension (restrictLabels (inside e) ls).1)) k
      ((geometricRows ls T fallback e).map (asVec _)) ↔ r ≤ k := by
    intro e
    obtain ⟨r,_,_,_,_,_,_,_,hh⟩ := hcert e
    exact ⟨r,hh⟩
  let rk := fun e => Classical.choose (hex e)
  have cert := fun e => Classical.choose_spec (hex e)
  refine ⟨rk,cert,?_⟩
  intro W inst ends dim wires hn env C hend valid realize
  let I := fun e => Coords (restrictLabels (outside e) ls).1
  let J := fun e => Fin (productDimension (restrictLabels (inside e) ls).1)
  let L : ∀ e, I e → ∀ v, Fin (addressDimensions shape v) :=
    fun e i => fillPorts (restrictLabels (outside e) ls).2 i fallback
  let R : ∀ e, J e → ∀ v, Fin (addressDimensions shape v) :=
    fun e j => fillPorts (restrictLabels (inside e) ls).2 (splitProduct _ j) fallback
  have lo := ArithmeticWeightedTree.global_network_lower ArithmeticWire.residue4Laws z4CutScalar
    ArithmeticWire.residue4Bezout z4CutProduct outside ends dim len rk tree.vertices wires tree.edges
    hn env (fun e v i b => C v (L e i v) b) (fun e v j b => C v (R e j v) b)
    (fun e => enumCoords (restrictLabels (outside e) ls).1) valid
  have certLow := lo (by
    intro e _ n hspan
    have hp : HasSmallSpan (columnOps wo) n (geometricRows ls T fallback e) := by
      rw [← show (fun i j => T (ArithmeticWire.mergePorts (outside e) (L e i) (R e j))) =
        (fun i j => ArithmeticWire.networkEntry wo 1 (outside e) ends dim tree.vertices wires env
          (fun v i b => C v (L e i v) b) (fun v j b => C v (R e j v) b) i j) from by
            funext i j
            exact (realize _).symm.trans
              (ArithmeticWire.registry_cut_entry wo 1 (outside e) ends dim tree.vertices wires env C
                (L e i) (R e j))] at hspan
      exact hspan
    exact (cert e n).mp (small_span_map (asVec_preserves ao treeZ4Neg _) hp))
  have ec (w : W) :
      pathLength (fun e => ArithmeticWire.boundary (outside e) ends) len tree.edges w =
      total len (simplePath (ends w).1 (ends w).2) := by
    rw [← AddressTree.tree_path_cost tree (hend w).1 (hend w).2 len,
      ArithmeticWeightedTree.rooted_path_cost_eq AddressTree.route ends]
    congr 1
    funext e y
    exact complement_boundary ends e y
  have eqProd :
      product (fun w => dim w ^ pathLength
        (fun e => ArithmeticWire.boundary (outside e) ends) len tree.edges w) wires =
      product (fun w => dim w ^ total len (simplePath (ends w).1 (ends w).2)) wires := by
    congr 1
    funext w
    rw [ec w]
  exact eqProd ▸ certLow

#print axioms geometric_integer_routed_lower
end ArithmeticAssembly.Recursive
