import Mathlib.Analysis.SpecialFunctions.Log.Basic
import ArithmeticResidueNPointwise

namespace AddressTree.Subdivision.ModRouting
open AddressTree (Address Tree simplePath)
open ArithmeticAssembly ArithmeticAssembly.Recursive
open ArithmeticWeightedTree (product total)
open ArithmeticWire (registryEntry HasSmallSpan columnOps residueNOps)
open AddressTree.Subdivision
variable {mm : Nat}
local notation "NR" => Fin (mm+1)
local notation "wo" => residueNOps mm

/-- Finite real sums over the same edge and wire enumerations used by the registry. -/
def realSum (f : α → ℝ) : List α → ℝ
  | [] => 0
  | x :: xs => f x + realSum f xs

private theorem realSum_congr (xs : List α) (f g : α → ℝ) (h : ∀ x ∈ xs, f x = g x) :
    realSum f xs = realSum g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [realSum]
    rw [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem realSum_zero (xs : List α) : realSum (fun _ => 0) xs = 0 := by
  induction xs <;> simp_all [realSum]

private theorem realSum_mono (xs : List α) (f g : α → ℝ) (h : ∀ x ∈ xs, f x ≤ g x) :
    realSum f xs ≤ realSum g xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    exact add_le_add (h x List.mem_cons_self)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

private theorem realSum_add (f g : α → ℝ) (xs : List α) :
    realSum (fun x => f x + g x) xs = realSum f xs + realSum g xs := by
  induction xs with
  | nil => simp [realSum]
  | cons x xs ih =>
    simp only [realSum, ih]
    ac_rfl

private theorem realSum_mul (f : α → ℝ) (xs : List α) (v : ℝ) :
    realSum (fun x => v * f x) xs = v * realSum f xs := by
  induction xs with
  | nil => simp [realSum]
  | cons x xs ih => simp [realSum, ih, mul_add]

private theorem realSum_swap (f : α → β → ℝ) (xs : List α) (ys : List β) :
    realSum (fun x => realSum (f x) ys) xs =
      realSum (fun y => realSum (fun x => f x y) xs) ys := by
  induction xs with
  | nil => exact (realSum_zero ys).symm
  | cons x xs ih => simp only [realSum]; rw [ih, realSum_add]

private theorem realSum_permutation (f : Address → ℝ) {xs ys : List Address} (h : xs.Perm ys) :
    realSum f xs = realSum f ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [realSum, ih]
  | swap a b tail => simp [realSum, add_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem realSum_filter (f : Address → ℝ) (p : Address → Bool) (es : List Address) :
    realSum f (es.filter p) = realSum (fun e => if p e then f e else 0) es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases h : p e <;> simp [List.filter_cons,realSum,h,ih]

private theorem path_sum_eq (T : Tree) (x y : Address) (hx : x ∈ T.vertices)
    (hy : y ∈ T.vertices) (f : Address → ℝ) :
    realSum f (simplePath x y) = realSum (fun s => if s ∈ simplePath x y then f s else 0) T.edges := by
  let p : Address → Bool := fun s => (simplePath x y).contains s
  have hP : (simplePath x y).Perm (T.edges.filter p) := by
    apply AddressTree.nodup_perm_of_mem (AddressTree.simplePath_nodup x y) ((AddressTree.edges_nodup T).filter _)
    intro e
    simp only [List.mem_filter,p,List.contains_iff_mem]
    exact ⟨fun he => ⟨AddressTree.simplePath_subset_edges hx hy he,he⟩,And.right⟩
  rw [realSum_permutation f hP,realSum_filter]
  apply realSum_congr
  intro s _
  simp [p,List.contains_iff_mem]

private theorem product_pos (f : α → Nat) (xs : List α) (h : ∀ x ∈ xs, 0 < f x) :
    0 < product f xs := by
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons x xs ih =>
    exact Nat.mul_pos (h x List.mem_cons_self)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

private theorem realLogProduct (f : α → Nat) (xs : List α) (h : ∀ x ∈ xs, 0 < f x) :
    Real.log (product f xs : ℝ) = realSum (fun x => Real.log (f x : ℝ)) xs := by
  induction xs with
  | nil => simp [product,realSum]
  | cons x xs ih =>
    simp only [product,realSum,Nat.cast_mul]
    have hxR : (0 : ℝ) < (f x : ℝ) := Nat.cast_pos.mpr (h x List.mem_cons_self)
    have ht := fun y hy => h y (List.mem_cons_of_mem x hy)
    have hxsR : (0 : ℝ) < (product f xs : ℝ) := Nat.cast_pos.mpr (product_pos f xs ht)
    rw [Real.log_mul hxR.ne' hxsR.ne',ih ht]

private theorem segment_factor_pos {W : Type} (ends : W → Address × Address)
    (dim : W → Nat) (wires : List W) (valid : ∀ w ∈ wires, 1 ≤ dim w) (s : Address) :
    0 < segmentFactor ends dim wires s := by
  unfold segmentFactor
  apply product_pos
  intro w hw
  split
  · exact valid w hw
  · exact Nat.zero_lt_one

/-- Cost of a network as weighted length times log of each wire width. -/
noncomputable def realWireCost {W : Type} (ends : W → Address × Address)
    (dim : W → Nat) (wires : List W) (len : Address → ℝ) : ℝ :=
  realSum (fun w => Real.log (dim w : ℝ) * realSum len (simplePath (ends w).1 (ends w).2)) wires

private theorem realWireCost_as_sum_of_cuts {W : Type} (tree : Tree) (ends : W → Address × Address)
    (dim : W → Nat) (wires : List W) (len : Address → ℝ)
    (endsValid : ∀ w, (ends w).1 ∈ tree.vertices ∧ (ends w).2 ∈ tree.vertices)
    (valid : ∀ w ∈ wires, 1 ≤ dim w) :
    realWireCost ends dim wires len =
      realSum (fun s => len s * Real.log (segmentFactor ends dim wires s : ℝ)) tree.edges := by
  unfold realWireCost
  calc
    _ = realSum (fun w => realSum (fun s =>
        (if s ∈ simplePath (ends w).1 (ends w).2 then len s * Real.log (dim w : ℝ) else 0))
        tree.edges) wires := by
      apply realSum_congr
      intro w _
      rw [path_sum_eq tree _ _ (endsValid w).1 (endsValid w).2, ← realSum_mul]
      apply realSum_congr
      intro s _
      split <;> simp_all [mul_comm]
    _ = _ := by
      rw [realSum_swap]
      apply realSum_congr
      intro s _
      unfold segmentFactor
      rw [realLogProduct, ← realSum_mul]
      · apply realSum_congr
        intro w _
        by_cases h : s ∈ simplePath (ends w).1 (ends w).2 <;> simp [h]
      · intro w hw
        split
        · exact valid w hw
        · exact Nat.zero_lt_one

private theorem realSum_append (f : α → ℝ) (xs ys : List α) :
    realSum f (xs ++ ys) = realSum f xs + realSum f ys := by
  induction xs <;> simp_all [realSum, add_assoc]

private theorem realSum_flatMap (f : β → ℝ) (g : α → List β) (xs : List α) :
    realSum f (xs.flatMap g) = realSum (fun x => realSum f (g x)) xs := by
  induction xs <;> simp_all [realSum, realSum_append]

/-- Grouping segment terms recovers the cost in original edge lengths. -/
theorem real_subdivision_cost_preserved (T : Tree) (D rk : Address → Nat)
    (len : Address → ℝ) :
    realSum (fun s => len s * Real.log ((max 1 (rk (eraseZeros s)) : Nat) : ℝ)) (subdividedTree T D).edges =
      realSum (fun e => realSum len (edgeSegments D e) * Real.log ((max 1 (rk e) : Nat) : ℝ)) T.edges := by
  rw [subdivided_edges, realSum_flatMap]
  apply realSum_congr
  intro e he
  rw [mul_comm (realSum len _), ← realSum_mul]
  apply realSum_congr
  intro s hs
  obtain ⟨n,_,rfl⟩ := (edge_segment_mem D e s).mp hs
  rw [erase_segment D (AddressTree.edge_mem.mp he).2, mul_comm]

/-- One registry attains exactly the real weighted log-cost optimum,
uniformly over every nonnegative real metric on the specified finite subdivision. -/
theorem uniform_real_subdivision_optimum {loc : Nat} {ds : List Nat}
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
          opt ≤ realWireCost ends otherDim wires len) := by
  intro shape oldTree tree dims physical tensor attainingEnds
  obtain ⟨rk,wd,C,hwd,hpos,hend,hC,hrank,hAttain,hLower⟩ :=
    uniform_subdivision_cut_factor_optimum split ss posRoot pos T D
  refine ⟨rk,wd,C,hwd,hpos,hend,hC,hrank,?_⟩
  intro len hlen opt
  refine ⟨real_subdivision_cost_preserved oldTree D rk len, ?_, ?_⟩
  · rw [realWireCost_as_sum_of_cuts tree _ _ _ _ hend hpos]
    apply realSum_congr
    intro s hs
    rw [hAttain s hs]
  · intro W inst ends otherDim wires hn env other endsValid posValid agrees
    rw [realWireCost_as_sum_of_cuts tree _ _ _ _ endsValid posValid]
    apply realSum_mono
    intro s hs
    apply mul_le_mul_of_nonneg_left _ (hlen s hs)
    apply Real.strictMonoOn_log.monotoneOn
    · change (0 : ℝ) < _
      exact Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _))
    · change (0 : ℝ) < _
      exact Nat.cast_pos.mpr (segment_factor_pos ends otherDim wires posValid s)
    · exact Nat.cast_le.mpr (hLower ends otherDim wires hn env other endsValid posValid agrees s hs)

#print axioms uniform_real_subdivision_optimum
end AddressTree.Subdivision.ModRouting
