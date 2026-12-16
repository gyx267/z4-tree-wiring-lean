import ArithmeticCanonicalRegistration
import ArithmeticAddressOrdered
namespace ArithmeticAssembly.Recursive
open AddressTree (Address simplePath Walk Step)
open ArithmeticWire (Residue4)
open ArithmeticWeightedTree (product total)

theorem parent_edge_path (a : Address) (j : Nat) :
    simplePath a (a++[j]) = [a++[j]] := by
  exact (AddressTree.simplePath_unique
    (.cons (.down a j) (.nil _)) (by simp)).symm

theorem dropLast_edge (a : Address) (j : Nat) :
    (a++[j]).dropLast = a := by
  induction a with
  | nil => rfl
  | cons a as ih =>
    cases as with
    | nil => rfl
    | cons b bs => simp [List.dropLast,ih]

theorem parent_catalog_distance (a : Address) (len : Address → Nat) (hn : a ≠ []) :
    total len (simplePath a.dropLast a) = len a := by
  obtain ⟨b,j,h⟩ : ∃ b j, b ++ [j] = a := by
    induction a with
    | nil => contradiction
    | cons j as ih =>
      by_cases h : as = []
      · subst as; exact ⟨[],j,rfl⟩
      · obtain ⟨b,k,hb⟩ := ih h
        exact ⟨j::b,k,congrArg (List.cons j) hb⟩
  rw [← h,dropLast_edge,parent_edge_path]
  simp [total]

theorem product_mapped_catalog (xs : List (Address × Nat)) (len : Address → Nat)
    (hn : (xs.map Prod.fst).Nodup) :
    product (fun e => (catalogLookup xs e) ^ len e) (xs.map Prod.fst) =
      intTreeCost (xs.map Prod.snd) ((xs.map Prod.fst).map len) := by
  have h : ∀ a ∈ xs, catalogLookup xs a.1 = a.2 := by
    intro a h
    cases a with
    | mk v d => exact catalog_lookup_correct xs hn v d h
  generalize hf : catalogLookup xs = f at *
  clear hf hn
  induction xs with
  | nil => rfl
  | cons a as ih =>
    have ha := h a List.mem_cons_self
    change f a.1 ^ len a.1 * product (fun e => f e ^ len e) (as.map Prod.fst) =
      a.2 ^ len a.1 * intTreeCost (as.map Prod.snd) ((as.map Prod.fst).map len)
    rw [ha,ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- The direct realization has exactly the same cost under canonical geometric
parent-to-child distances as under the typed model's preorder assignment. -/
theorem catalog_direct_cost {ds ws} (hs : Wires Residue4 ds ws) (len : Address → Nat) :
    product (fun e => (catalogLookup (catalogForest hs [] 0) e) ^
      (total len (simplePath e.dropLast e))) (forestSupport hs [] 0) =
    intTreeCost (wiresWidths hs) ((forestSupport hs [] 0).map len) := by
  have he : ∀ a ∈ forestSupport hs [] 0, a ≠ [] := by
    intro a ha h
    subst a
    exact catalog_base_free hs [] 0 ha
  have hp : ∀ (es : List Address), (∀ e ∈ es, e ≠ []) →
      product (fun e => (catalogLookup (catalogForest hs [] 0) e) ^
        (total len (simplePath e.dropLast e))) es =
      product (fun e => (catalogLookup (catalogForest hs [] 0) e) ^ len e) es := by
    intro es
    induction es with
    | nil => intro _; rfl
    | cons e es ih =>
      intro h
      simp only [product, parent_catalog_distance e len (h e List.mem_cons_self),
        ih (fun w hw => h w (List.mem_cons_of_mem _ hw))]
  rw [hp _ he]
  exact (product_mapped_catalog (catalogForest hs [] 0) len (catalog_forest_nodup hs [] 0)).trans
    (congrArg (fun ws => intTreeCost ws ((forestSupport hs [] 0).map len))
      (catalog_forest_widths hs [] 0))

#print axioms catalog_direct_cost
end ArithmeticAssembly.Recursive
