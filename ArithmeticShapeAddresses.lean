import ArithmeticAddressTree
import ArithmeticTreePhysicalPorts
namespace ArithmeticAssembly.Recursive
open AddressTree (Address)

mutual
def nodeAddresses : Shape d → Address → List Address
  | .mk _ cs, base => base :: forestAddresses cs base 0
def forestAddresses : Shapes ds → Address → Nat → List Address
  | .nil, _, _ => []
  | .cons n ns, base, k =>
    nodeAddresses n (base ++ [k]) ++ forestAddresses ns base (k+1)
end

theorem node_addr_here {d} (n : Shape d) (a : Address) : a ∈ nodeAddresses n a := by
  cases n; exact List.mem_cons_self

mutual
theorem node_addr_prefix : ∀ {d} (n : Shape d) (a x : Address), x ∈ nodeAddresses n a → a <+: x
  | _, .mk _ ns, a, x, h => by
    rcases List.mem_cons.mp h with rfl|hm
    · exact List.prefix_refl _
    · obtain ⟨k,_,h⟩ := forest_addr_prefix ns a 0 x hm
      exact (List.prefix_append _ _).trans h
theorem forest_addr_prefix :
    ∀ {ds} (ns : Shapes ds) (a : Address) (k : Nat) (x : Address), x ∈ forestAddresses ns a k →
    ∃ j, k ≤ j ∧ (a ++ [j]) <+: x
  | _, .nil, _, _, _, h => False.elim (List.not_mem_nil h)
  | _, .cons n ns, a, k, x, h => by
    rcases List.mem_append.mp h with h|h
    · exact ⟨k,Nat.le_refl _,node_addr_prefix n _ _ h⟩
    · obtain ⟨j,hj,hx⟩ := forest_addr_prefix ns _ _ _ h
      exact ⟨j,Nat.le_trans (Nat.le_succ k) hj,hx⟩
end

theorem sibling_conflict (a x : Address) {j k : Nat}
    (hj : a ++ [j] <+: x) (hk : a ++ [k] <+: x) : j = k := by
  obtain ⟨t, ht⟩ := hj
  obtain ⟨u, hu⟩ := hk
  have hh : a ++ j :: t = a ++ k :: u := by
    simp only [List.append_assoc] at ht hu
    exact ht.trans hu.symm
  exact (List.cons.inj (List.append_cancel_left hh)).1

mutual
theorem node_addr_nodup : ∀ {d} (n : Shape d) (a : Address), (nodeAddresses n a).Nodup
  | _, .mk _ ns, a => by
    apply List.nodup_cons.mpr
    refine ⟨fun hm => ?_, forest_addr_nodup ns a 0⟩
    obtain ⟨j,_,h⟩ := forest_addr_prefix ns a 0 a hm
    have hn := h.length_le
    simp at hn
    omega
theorem forest_addr_nodup : ∀ {ds} (ns : Shapes ds) (a : Address) (k : Nat),
    (forestAddresses ns a k).Nodup
  | _, .nil, _, _ => List.nodup_nil
  | _, .cons n ns, a, k => by
    apply List.pairwise_append.mpr
    refine ⟨node_addr_nodup n _,forest_addr_nodup ns _ _,?_⟩
    intro x hl y hr eqxy
    subst y
    obtain ⟨j,hj,hp⟩ := forest_addr_prefix ns a (k+1) x hr
    have eq := sibling_conflict a x (node_addr_prefix n _ _ hl) hp
    omega
end

theorem extends_child (a x q : Address) (k : Nat)
    (ha : a <+: q) (hne : q ≠ a) (hq : q <+: x) (hx : a ++ [k] <+: x) :
    a ++ [k] <+: q := by
  obtain ⟨p,hp⟩ := ha
  obtain ⟨t,ht⟩ := hq
  obtain ⟨u,hu⟩ := hx
  cases p with
  | nil => exact False.elim (hne (by simpa using hp.symm))
  | cons j js =>
    have hc : a ++ j :: (js++t) = a ++ k :: u := by
      calc
        _ = q ++ t := by simp [← hp,List.append_assoc]
        _ = x := ht
        _ = _ := by simpa [List.append_assoc] using hu.symm
    have eq := (List.cons.inj (List.append_cancel_left hc)).1
    subst j
    exact ⟨js,by simpa [List.append_assoc] using hp⟩

mutual
theorem node_addr_ancestor :
    ∀ {d} (n : Shape d) (a x q : Address),
      x ∈ nodeAddresses n a → a <+: q → q <+: x → q ∈ nodeAddresses n a
  | _, .mk _ ns, a, x, q, hx, ha, hq => by
    by_cases eq : q = a
    · subst q; exact List.mem_cons_self
    · apply List.mem_cons_of_mem
      rcases List.mem_cons.mp hx with hx|hx
      · subst x
        exact False.elim (eq (hq.eq_of_length_le ha.length_le))
      · exact forest_addr_ancestor ns a 0 x q hx ha eq hq
theorem forest_addr_ancestor :
    ∀ {ds} (s : Shapes ds) (a : Address) (k : Nat) (x q : Address),
      x ∈ forestAddresses s a k → a <+: q → q ≠ a → q <+: x →
      q ∈ forestAddresses s a k
  | _, .nil, _, _, _, _, hx, _, _, _ => False.elim (List.not_mem_nil hx)
  | _, .cons n ns, a, k, x, q, hx, ha, ne, hq => by
    apply List.mem_append.mpr
    rcases List.mem_append.mp hx with h|h
    · exact Or.inl (node_addr_ancestor n _ x q h
        (extends_child a x q k ha ne hq (node_addr_prefix n _ x h)) hq)
    · exact Or.inr (forest_addr_ancestor ns a (k+1) x q h ha ne hq)
end

def canonicalAddressTree (n : Shape d) : AddressTree.Tree where
  vertices := nodeAddresses n []
  nodup := node_addr_nodup n []
  root := node_addr_here n []
  prefix_closed h hx := node_addr_ancestor n [] _ _ hx List.nil_prefix h

mutual
theorem node_address_count :
    ∀ {d} (n : Shape d) (a : Address), (nodeAddresses n a).length = (nodePorts n).length
  | _, .mk l ns, a => by simp only [nodeAddresses,nodePorts,List.length_cons,forest_address_count ns]
theorem forest_address_count :
    ∀ {ds} (s : Shapes ds) (a : Address) (k : Nat),
      (forestAddresses s a k).length = (forestPorts s).length
  | _, .nil, _, _ => rfl
  | _, .cons n ns, a, k => by
    simp only [forestAddresses,forestPorts,List.length_append,node_address_count n,forest_address_count ns]
end

def dimensionRegistry {V : Type} [DecidableEq V] : List V → List Nat → V → Nat
  | a::as, d::ds, v => if v = a then d else dimensionRegistry as ds v
  | _, _, _ => 1

theorem label_at_head {V : Type} [DecidableEq V] (a : V) (as : List V) (d : Nat) (ds : List Nat) :
    dimensionRegistry (a::as) (d::ds) a = d := by simp [dimensionRegistry]

def labelByRegistry {V : Type} [DecidableEq V] (dims : V → Nat) :
    (vs : List V) → (ds : List Nat) → (h : vs.length = ds.length) →
    (∀ i : Fin vs.length, dims (vs.get i) = ds.get (i.cast h)) →
    { ls : PortLabels dims ds // ls.keys = vs }
  | [], [], _, _ => ⟨.nil,rfl⟩
  | a::as, d::ds, h, hd => by
    have head : dims a = d := hd ⟨0, Nat.zero_lt_succ _⟩
    have ht : as.length = ds.length := Nat.succ.inj h
    obtain ⟨ls,hl⟩ := labelByRegistry dims as ds ht (fun i => hd i.succ)
    exact ⟨head ▸ PortLabels.cons a ls,by cases head; simp [PortLabels.keys,hl]⟩
  | [], _::_, h, _ => by cases h
  | _::_, [], h, _ => by cases h

theorem registry_list_values {V : Type} [DecidableEq V] (vs : List V) (ds : List Nat)
    (len : vs.length = ds.length) (hn : vs.Nodup) :
    ∀ i : Fin vs.length,
      dimensionRegistry vs ds (vs.get i) = ds.get (i.cast len) := by
  induction vs generalizing ds with
  | nil => intro i; exact Fin.elim0 i
  | cons a as ih =>
    cases ds with
    | nil => cases len
    | cons d ds =>
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact label_at_head a as d ds
      · have h : as.get j ≠ a := by
          intro eq
          exact (List.nodup_cons.mp hn).1 (eq ▸ List.get_mem as j)
        have ht : as.length = ds.length := Nat.succ.inj len
        change (if as.get j = a then d else dimensionRegistry as ds (as.get j)) =
          ds.get (j.cast ht)
        exact (if_neg h).trans (ih ds ht (List.nodup_cons.mp hn).2 j)

def addressDimensions (n : Shape d) : Address → Nat :=
  dimensionRegistry (canonicalAddressTree n).vertices (nodePorts n)

def canonicalAddressLabels (n : Shape d) :
    { ls : PortLabels (addressDimensions n) (nodePorts n) //
      ls.keys = (canonicalAddressTree n).vertices } :=
  labelByRegistry _ _ _ (node_address_count n [])
    (registry_list_values _ _ (node_address_count n []) (canonicalAddressTree n).nodup)

#print axioms canonicalAddressLabels
#print axioms canonicalAddressTree
end ArithmeticAssembly.Recursive
