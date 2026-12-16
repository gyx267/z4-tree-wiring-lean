import ArithmeticSubdivisionAddresses
namespace AddressTree.Subdivision
open AddressTree (Address simplePath route)
open ArithmeticWeightedTree (total rootedPathCost pathLength rootedSide product)
open ArithmeticWire (boundary)

theorem total_append_subdivision {A : Type} (f : A → Nat) (a b : List A) :
    total f (a++b) = total f a + total f b := by
  induction a with
  | nil => simp [total]
  | cons a as ih => simp [total,ih,Nat.add_assoc]

theorem total_flatMap_subdivision {A B : Type} (f : B → Nat) (g : A → List B) (as : List A) :
    total f (as.flatMap g) = total (fun a => total f (g a)) as := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [List.flatMap_cons,total,total_append_subdivision,ih]

theorem total_values_subdivision {A : Type} (as : List A) (f g : A → Nat)
    (h : ∀ a ∈ as, f a = g a) : total f as = total g as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [total,h a List.mem_cons_self,ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem total_zero_subdivision {A : Type} (as : List A) : total (fun _ : A => 0) as = 0 := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [total,ih]

theorem cross_preserved_original (D : Address → Nat) {e : Address} (ne : e ≠ [])
    {s : Address} (hs : s ∈ edgeSegments D e) (a b : Address) :
    (rootedSide route s (stretch D a) != rootedSide route s (stretch D b)) =
      (rootedSide route e a != rootedSide route e b) := by
  obtain ⟨n,hn,rfl⟩ := (edge_segment_mem D e s).mp hs
  rw [rooted_subsegment_original D ne a hn,rooted_subsegment_original D ne b hn]

/-- If the lengths of the pieces sum to each original edge length, the new
canonical tree has exactly the old metric on the embedded original vertices. -/
theorem original_distance_preserved (T : AddressTree.Tree) (D : Address → Nat)
    (lengthOld lengthNew : Address → Nat)
    (hsum : ∀ e ∈ T.edges, total lengthNew (edgeSegments D e) = lengthOld e)
    {a b : Address} (ha : a ∈ T.vertices) (hb : b ∈ T.vertices) :
    total lengthNew (simplePath (stretch D a) (stretch D b)) =
      total lengthOld (simplePath a b) := by
  rw [← AddressTree.tree_path_cost (subdividedTree T D) (stretch_vertex_mem T D ha)
    (stretch_vertex_mem T D hb) lengthNew,
    ← AddressTree.tree_path_cost T ha hb lengthOld]
  let ends0 := fun (_ : Unit) => (a,b)
  let ends1 := fun (_ : Unit) => (stretch D a,stretch D b)
  change rootedPathCost route lengthNew (subdividedTree T D).edges (ends1 ()).1 (ends1 ()).2 =
    rootedPathCost route lengthOld T.edges (ends0 ()).1 (ends0 ()).2
  rw [ArithmeticWeightedTree.rooted_path_cost_eq,ArithmeticWeightedTree.rooted_path_cost_eq,subdivided_edges]
  unfold pathLength
  rw [total_flatMap_subdivision]
  apply total_values_subdivision
  intro e he
  let b0 := rootedSide route e a != rootedSide route e b
  have hcross : ∀ s ∈ edgeSegments D e, boundary (rootedSide route s) ends1 () = b0 :=
    fun s hs => cross_preserved_original D (AddressTree.edge_mem.mp he).2 hs a b
  have h' : total (fun s => if boundary (rootedSide route s) ends1 () then lengthNew s else 0)
      (edgeSegments D e) = total (fun s => if b0 then lengthNew s else 0) (edgeSegments D e) :=
    total_values_subdivision _ _ _ (fun s hs => by rw [hcross s hs])
  change _ = if b0 then lengthOld e else 0
  rw [h']
  cases b0
  · simpa only [Bool.false_eq_true,if_false] using total_zero_subdivision (edgeSegments D e)
  · simpa only [if_true] using hsum e he

/-- Exact cost telescopes using the actual subdivision edge list and its
canonical recovery map. -/
theorem direct_width_cost_preserved (T : AddressTree.Tree) (D : Address → Nat)
    (rank lengthOld lengthNew : Address → Nat)
    (hsum : ∀ e ∈ T.edges, total lengthNew (edgeSegments D e) = lengthOld e) :
    product (fun s => (max 1 (rank (eraseZeros s))) ^ lengthNew s) (subdividedTree T D).edges =
      product (fun e => (max 1 (rank e)) ^ lengthOld e) T.edges := by
  rw [subdivided_edges]
  apply ArithmeticAssembly.Recursive.subdivision_cost_telescopes _ _ _ _ _ _ ?_ hsum
  intro e he s hs
  obtain ⟨n,_,rfl⟩ := (edge_segment_mem D e s).mp hs
  exact erase_segment D (AddressTree.edge_mem.mp he).2 n

#print axioms original_distance_preserved
#print axioms direct_width_cost_preserved
end AddressTree.Subdivision
