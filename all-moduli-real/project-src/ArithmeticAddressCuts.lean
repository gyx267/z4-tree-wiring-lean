import ArithmeticShapeAddresses
namespace ArithmeticAssembly.Recursive
open AddressTree (Address)

def descendant (e v : Address) : Bool := e.isPrefixOf v

theorem descendant_iff (e v : Address) : descendant e v = true ↔ e <+: v :=
  List.isPrefixOf_iff_prefix

theorem restrict_branch_empty {d} (n : Shape d) (a e : Address) {k j : Nat}
    (he : (a ++ [j]) <+: e) (hne : j ≠ k) :
    (nodeAddresses n (a++[k])).filter (descendant e) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro x hx hh
  apply hne
  exact sibling_conflict a x (he.trans ((descendant_iff _ _).mp hh)) (node_addr_prefix n _ _ hx)

theorem restrict_later_empty {ds} (s : Shapes ds) (a e : Address) {k : Nat}
    (he : (a ++ [k]) <+: e) :
    (forestAddresses s a (k+1)).filter (descendant e) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro x hx hh
  obtain ⟨j,hj,hp⟩ := forest_addr_prefix s a (k+1) x hx
  have eq := sibling_conflict a x (he.trans ((descendant_iff _ _).mp hh)) hp
  omega

mutual
theorem actual_node_descendants : ∀ {d} (n : Shape d) (a e : Address),
    e ∈ nodeAddresses n a →
    ∃ m, ∃ s : Shape m, (nodeAddresses n a).filter (descendant e) = nodeAddresses s e
  | _, .mk loc ns, a, e, hx => by
    rcases List.mem_cons.mp hx with he|hr
    · subst e
      refine ⟨_,.mk loc ns,List.filter_eq_self.mpr ?_⟩
      intro v hv
      exact (descendant_iff _ _).mpr (node_addr_prefix (.mk loc ns) a v hv)
    · obtain ⟨j,_,h⟩ := forest_addr_prefix ns a 0 e hr
      have neq : descendant e a = false := by
        apply Bool.eq_false_iff.mpr
        intro he
        have hh := (h.trans ((descendant_iff _ _).mp he)).length_le
        simp at hh
        omega
      obtain ⟨m,s,hs⟩ := actual_forest_descendants ns a 0 e hr
      exact ⟨m,s,by simpa only [nodeAddresses,List.filter_cons,neq,if_false] using hs⟩
theorem actual_forest_descendants : ∀ {ds} (ns : Shapes ds) (a : Address) (k : Nat) (e : Address),
    e ∈ forestAddresses ns a k →
    ∃ m, ∃ s : Shape m, (forestAddresses ns a k).filter (descendant e) = nodeAddresses s e
  | _, .nil, _, _, _, h => False.elim (List.not_mem_nil h)
  | _, .cons n ns, a, k, e, hx => by
    rcases List.mem_append.mp hx with he|hr
    · obtain ⟨m,s,hs⟩ := actual_node_descendants n (a++[k]) e he
      refine ⟨m,s,?_⟩
      simp only [forestAddresses,List.filter_append, hs,
        restrict_later_empty ns a e (node_addr_prefix n _ _ he),List.append_nil]
    · obtain ⟨j,hj,h⟩ := forest_addr_prefix ns a (k+1) e hr
      obtain ⟨m,s,hs⟩ := actual_forest_descendants ns a (k+1) e hr
      refine ⟨m,s,?_⟩
      simp only [forestAddresses,List.filter_append, hs,
        restrict_branch_empty n a e h (by omega : j ≠ k),List.nil_append]
end

local instance : BEq (List Nat) := instBEqOfDecidableEq
theorem rooted_cut_eq_descendant (e x : Address) (he : e ≠ []) :
    ArithmeticWeightedTree.rootedSide AddressTree.route e x = descendant e x := by
  apply Bool.eq_iff_iff.mpr
  rw [descendant_iff]
  unfold ArithmeticWeightedTree.rootedSide
  rw [List.contains_iff_mem,AddressTree.route_mem]
  exact ⟨And.right,fun h => ⟨he,h⟩⟩

/-- Every actual routed cut side is exactly the ordered vertex list of its
corresponding typed child subtree, not an abstract cut with unspecified side. -/
theorem canonical_cut_subtree {d} (n : Shape d) (e : Address)
    (he : e ∈ (canonicalAddressTree n).edges) :
    ∃ m, ∃ s : Shape m,
      (canonicalAddressTree n).vertices.filter
        (ArithmeticWeightedTree.rootedSide AddressTree.route e) = nodeAddresses s e := by
  obtain ⟨hv,hn⟩ := AddressTree.edge_mem.mp he
  have hfun : ArithmeticWeightedTree.rootedSide AddressTree.route e = descendant e :=
    funext (fun x => rooted_cut_eq_descendant e x hn)
  rw [hfun]
  exact actual_node_descendants n [] e hv

#print axioms canonical_cut_subtree
end ArithmeticAssembly.Recursive
