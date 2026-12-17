import ArithmeticSubdivisionOptimum
namespace AddressTree.Subdivision
open AddressTree (Address)
open ArithmeticAssembly.Recursive
open ArithmeticWire (Residue4 residue4Ops HasSmallSpan columnOps mergePorts)
local notation "wo" => residue4Ops

theorem extend_pull (D dims : Address → Nat) (x : ∀ v, Fin (extDims D dims v)) :
    extendPorts D dims (pullOrig D dims x) = x := by
  funext v
  by_cases h : stretch D (eraseZeros v) = v
  · unfold extendPorts
    rw [dif_pos h]
    apply Fin.ext
    change (x (stretch D (eraseZeros v))).val = (x v).val
    exact port_value_congr x h
  · have hm : extDims D dims v = 1 := by simp [extDims,h]
    apply Fin.ext
    have h1 := (extendPorts D dims (pullOrig D dims x) v).isLt
    have h2 := (x v).isLt
    exact (Nat.lt_one_iff.mp (Nat.lt_of_lt_of_le h1 (Nat.le_of_eq hm))).trans
      (Nat.lt_one_iff.mp (Nat.lt_of_lt_of_le h2 (Nat.le_of_eq hm))).symm

theorem pull_merge_any {dims : Address → Nat}
    (D : Address → Nat) {e : Address} (ne : e ≠ []) {s : Address} (hs : s ∈ edgeSegments D e)
    (a b : ∀ v, Fin (extDims D dims v)) :
    pullOrig D dims (mergePorts (outside s) a b) =
      mergePorts (outside e) (pullOrig D dims a) (pullOrig D dims b) := by
  have h := pull_merge_original D ne hs (pullOrig D dims a) (pullOrig D dims b)
  rwa [extend_pull D dims a,extend_pull D dims b] at h

/-- Exact rank invariance for any finite enumeration of original-side row
assignments, in the actual subdivided cut, using full configurations as
column representatives. Column restriction to the cut is implicit in merge.
The padded physical assignment space is actually bijective to the original
space: all additional coordinates are singleton coordinates. -/
theorem cut_generator_bound_invariant {dims : Address → Nat}
    (D : Address → Nat) {e : Address} (ne : e ≠ []) {s : Address} (hs : s ∈ edgeSegments D e)
    (T : (∀ v, Fin (dims v)) → Residue4) (rows : List (∀ v, Fin (dims v))) (k : Nat) :
    HasSmallSpan (columnOps wo) k
      ((rows.map (extendPorts D dims)).map
        (fun a b => extTarget D T (mergePorts (outside s) a b))) ↔
    HasSmallSpan (columnOps wo) k (rows.map (fun a b => T (mergePorts (outside e) a b))) := by
  have hrows :
      (rows.map (extendPorts D dims)).map
          (fun a b => extTarget D T (mergePorts (outside s) a b)) =
        (rows.map (fun a b => T (mergePorts (outside e) a b))).map
          (fun r b => r (pullOrig D dims b)) := by
    simp only [List.map_map,Function.comp_def,extTarget]
    congr 1
    funext a b
    rw [pull_merge_any D ne hs, pull_extend D dims a]
  rw [hrows]
  exact reindex_span_iff (pullOrig D dims) (extendPorts D dims) (pull_extend D dims)
    _ _

/-- If original and new exhaustive row lists differ only by repeated
representatives of the same padded left assignments, the exact rank still
agrees. -/
theorem cut_generator_bound_invariant_duplicates {dims : Address → Nat}
    (D : Address → Nat) {e : Address} (ne : e ≠ []) {s : Address} (hs : s ∈ edgeSegments D e)
    (T : (∀ v, Fin (dims v)) → Residue4) (rows : List (∀ v, Fin (dims v)))
    (newRows : List (∀ v, Fin (extDims D dims v)))
    (same : ∀ x, x ∈ newRows ↔ pullOrig D dims x ∈ rows) (k : Nat) :
    HasSmallSpan (columnOps wo) k (newRows.map
        (fun a b => extTarget D T (mergePorts (outside s) a b))) ↔
    HasSmallSpan (columnOps wo) k (rows.map (fun a b => T (mergePorts (outside e) a b))) := by
  have he : ∀ x, x ∈ newRows ↔ x ∈ rows.map (extendPorts D dims) := by
    intro x
    rw [same]
    constructor
    · intro h
      exact List.mem_map.mpr ⟨_,h,extend_pull D dims x⟩
    · intro h
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
      rwa [pull_extend D dims y]
  have hm : ∀ f, f ∈ newRows.map (fun a b => extTarget D T (mergePorts (outside s) a b)) ↔
      f ∈ (rows.map (extendPorts D dims)).map
        (fun a b => extTarget D T (mergePorts (outside s) a b)) := by
    intro f
    simp only [List.mem_map,he]
  exact (small_span_membership_iff (columnOps wo) _ _ hm k).trans
    (cut_generator_bound_invariant D ne hs T rows k)

#print axioms extend_pull
#print axioms cut_generator_bound_invariant_duplicates
end AddressTree.Subdivision
