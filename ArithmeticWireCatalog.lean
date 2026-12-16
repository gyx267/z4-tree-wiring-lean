import ArithmeticTypedRegistry
import ArithmeticResidue4TypedExact
namespace ArithmeticAssembly.Recursive
open AddressTree (Address)
open ArithmeticWire (Residue4)

mutual
def catalogNode : {d w : Nat} → Wire Residue4 d w → Address → List (Address × Nat)
  | _, w, .mk _ _ hs, base => (base,w) :: catalogForest hs base 0
def catalogForest : Wires Residue4 ds ws → Address → Nat → List (Address × Nat)
  | .nil, _, _ => []
  | .cons n ns, base, k => catalogNode n (base++[k]) ++ catalogForest ns base (k+1)
end

mutual
theorem catalog_node_prefix :
    ∀ {d w} (h : Wire Residue4 d w) (a : Address) (x : Address × Nat),
      x ∈ catalogNode h a → a <+: x.1
  | _, _, .mk _ _ hs, a, x, h => by
    rcases List.mem_cons.mp h with rfl | hm
    · exact List.prefix_refl _
    · obtain ⟨j,_,he⟩ := catalog_forest_prefix hs a 0 x hm
      exact (List.prefix_append _ _).trans he
theorem catalog_forest_prefix :
    ∀ {ds ws} (hs : Wires Residue4 ds ws) (a : Address) (k : Nat) (x : Address × Nat),
      x ∈ catalogForest hs a k → ∃ j, k ≤ j ∧ (a ++ [j]) <+: x.1
  | _, _, .nil, _, _, _, hx => False.elim (List.not_mem_nil hx)
  | _, _, .cons h hs, a, k, x, hx => by
    rcases List.mem_append.mp hx with hl|hr
    · exact ⟨k,Nat.le_refl _,catalog_node_prefix h _ _ hl⟩
    · obtain ⟨j,hj,he⟩ := catalog_forest_prefix hs _ _ _ hr
      exact ⟨j,Nat.le_trans (Nat.le_succ k) hj,he⟩
end

theorem catalog_siblings_disjoint {d w ds ws}
    (h : Wire Residue4 d w) (hs : Wires Residue4 ds ws) (a : Address) (k : Nat) :
    ∀ x ∈ (catalogNode h (a++[k])).map Prod.fst, x ∉ (catalogForest hs a (k+1)).map Prod.fst := by
  intro x hx hy
  obtain ⟨p,hp,ep⟩ := List.mem_map.mp hx
  obtain ⟨q,hq,eq⟩ := List.mem_map.mp hy
  obtain ⟨j,hj,hj'⟩ := catalog_forest_prefix hs a (k+1) q hq
  have he := catalog_node_prefix h (a++[k]) p hp
  rw [ep] at he
  rw [eq] at hj'
  have eq := sibling_conflict a x he hj'
  omega

theorem catalog_base_free {ds ws} (hs : Wires Residue4 ds ws) (a : Address) (k : Nat) :
    a ∉ (catalogForest hs a k).map Prod.fst := by
  intro h
  obtain ⟨x,hx,eq⟩ := List.mem_map.mp h
  obtain ⟨j,_,h⟩ := catalog_forest_prefix hs a k x hx
  rw [eq] at h
  have hl := h.length_le
  simp at hl
  omega

mutual
theorem catalog_node_nodup :
    ∀ {d w} (h : Wire Residue4 d w) (a : Address), ((catalogNode h a).map Prod.fst).Nodup
  | _, _, .mk _ _ hs, a => List.nodup_cons.mpr ⟨catalog_base_free hs a 0,catalog_forest_nodup hs a 0⟩
theorem catalog_forest_nodup :
    ∀ {ds ws} (hs : Wires Residue4 ds ws) (a : Address) (k : Nat),
      ((catalogForest hs a k).map Prod.fst).Nodup
  | _, _, .nil, _, _ => List.nodup_nil
  | _, _, .cons h hs, a, k => by
    rw [catalogForest,List.map_append]
    apply List.pairwise_append.mpr
    refine ⟨catalog_node_nodup h _,catalog_forest_nodup hs _ _,?_⟩
    intro x hx y hy eq
    subst y
    exact catalog_siblings_disjoint h hs a k x hx hy
end

def catalogLookup : List (Address × Nat) → Address → Nat
  | [], _ => 1
  | (a,w)::xs, k => if a = k then w else catalogLookup xs k

theorem catalog_lookup_correct (xs : List (Address × Nat)) (hn : (xs.map Prod.fst).Nodup)
    (a : Address) (w : Nat) (h : (a,w) ∈ xs) : catalogLookup xs a = w := by
  induction xs with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons x xs ih =>
    rcases x with ⟨k,v⟩
    rcases List.mem_cons.mp h with hp|hp
    · cases hp; simp [catalogLookup]
    · have hnn : k ∉ xs.map Prod.fst ∧ (xs.map Prod.fst).Nodup := List.nodup_cons.mp hn
      have ne : k ≠ a := by
        intro he
        subst k
        exact hnn.1 (List.mem_map.mpr ⟨(a,w),hp,rfl⟩)
      simp only [catalogLookup,ne,if_false]
      exact ih hnn.2 hp

mutual
theorem catalog_node_widths : ∀ {d w} (h : Wire Residue4 d w) (a : Address),
    (catalogNode h a).map Prod.snd = wireWidths h
  | _, _, .mk _ _ hs, a => by simp only [catalogNode,wireWidths,List.map_cons,catalog_forest_widths]
theorem catalog_forest_widths : ∀ {ds ws} (hs : Wires Residue4 ds ws) (a : Address) (k : Nat),
    (catalogForest hs a k).map Prod.snd = wiresWidths hs
  | _, _, .nil, _, _ => rfl
  | _, _, .cons h hs, a, k => by
    simp only [catalogForest,wiresWidths,List.map_append,catalog_node_widths,catalog_forest_widths]
end

mutual
theorem catalog_node_valid :
    ∀ {d w v} {n : Node Residue4 d w} {h : Wire Residue4 d v},
      SameNode n h → ∀ a : Address, ∀ p ∈ catalogNode h a, 0 < p.2
  | _, _, _, _, _, .mk hv h, a, p, hp => by
    rcases List.mem_cons.mp hp with rfl|hm
    · exact hv
    · exact catalog_forest_valid h _ _ _ hm
theorem catalog_forest_valid :
    ∀ {ds ws vs} {ns : Forest Residue4 ds ws} {hs : Wires Residue4 ds vs},
      SameForest ns hs → ∀ (a : Address) (k : Nat), ∀ p ∈ catalogForest hs a k, 0 < p.2
  | _, _, _, _, _, .nil, _, _, _, p => False.elim (List.not_mem_nil p)
  | _, _, _, _, _, .cons h hs, a, k, p, hp => by
    rcases List.mem_append.mp hp with hl|hr
    · exact catalog_node_valid h _ _ hl
    · exact catalog_forest_valid hs _ _ _ hr
end

mutual
theorem catalog_node_matches :
    ∀ {d w v} {n : Node Residue4 d w} {h : Wire Residue4 d v} {s : Shape d},
      SameNode n h → OnShape s n → ∀ a : Address,
      (catalogNode h a).map Prod.fst = nodeAddresses s a
  | _, _, _, _, _, _, .mk _ same, .mk shape, a => by
    simp only [catalogNode,nodeAddresses,List.map_cons,catalog_forest_matches same shape]
theorem catalog_forest_matches :
    ∀ {ds ws vs} {ns : Forest Residue4 ds ws} {hs : Wires Residue4 ds vs} {s : Shapes ds},
      SameForest ns hs → OnShapes s ns → ∀ (a : Address) (k : Nat),
      (catalogForest hs a k).map Prod.fst = forestAddresses s a k
  | _, _, _, _, _, _, .nil, .nil, _, _ => rfl
  | _, _, _, _, _, _, .cons n ns, .cons s ss, a, k => by
    simp only [catalogForest,forestAddresses,List.map_append,catalog_node_matches n s,catalog_forest_matches ns ss]
end

#print axioms catalog_forest_matches
#print axioms catalog_lookup_correct
end ArithmeticAssembly.Recursive
