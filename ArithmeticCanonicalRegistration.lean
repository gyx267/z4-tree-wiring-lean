import ArithmeticWireCatalog
namespace ArithmeticAssembly.Recursive
set_option maxHeartbeats 1500000
open AddressTree (Address)
open ArithmeticWire (Residue4 LocalBlock Separated GoodBlock)

def catalogConsistent (dim : Address → Nat) (p : List (Address × Nat)) : Prop :=
  ∀ a w, (a,w) ∈ p → dim a = w

def nodeSupport {d w} (h : Wire Residue4 d w) (a : Address) : List Address :=
  (catalogNode h a).map Prod.fst

def forestSupport {ds ws} (hs : Wires Residue4 ds ws) (a : Address) (j : Nat) : List Address :=
  (catalogForest hs a j).map Prod.fst

structure NodeRegistration (dim : Address → Nat) (a : Address) {d : Nat}
    (h : Wire Residue4 d (dim a)) (i : Fin d) where
  pos : 0 < dim a
  block : LocalBlock Address Residue4
  registered : RegisteredNode dim a pos h i block
  noParent : a ∉ block.internal
  cover : ∀ w, w ∈ block.ports ↔ w ∈ nodeSupport h a

structure ForestRegistration (dim : Address → Nat) (a : Address) (k : Nat)
    {ds ws : List Nat} (hs : Wires Residue4 ds ws) (i : Coords ds) where
  labels : WireLabels dim ws
  blocks : List (LocalBlock Address Residue4)
  registered : RegisteredForest dim hs i labels blocks
  labelNodup : labels.keys.Nodup
  separated : blocks.Pairwise Separated
  labelFree : ∀ w ∈ blocks.flatMap LocalBlock.internal, w ∉ labels.keys
  cover : ∀ w, w ∈ labels.keys ++ blocks.flatMap LocalBlock.internal ↔
    w ∈ forestSupport hs a k

theorem forest_catalog_split {d w ds ws} (h : Wire Residue4 d w)
    (hs : Wires Residue4 ds ws) (a : Address) (k : Nat) :
    forestSupport (.cons h hs) a k = nodeSupport h (a++[k]) ++ forestSupport hs a (k+1) := by
  simp only [forestSupport,nodeSupport,catalogForest,List.map_append]

theorem catalog_consistent_append (dim : Address → Nat) (a b : List (Address × Nat))
    (h : catalogConsistent dim (a++b)) : catalogConsistent dim a ∧ catalogConsistent dim b :=
  ⟨fun x d hm => h x d (List.mem_append.mpr (Or.inl hm)),
    fun x d hm => h x d (List.mem_append.mpr (Or.inr hm))⟩

mutual
theorem registerCanonicalNode {dim : Address → Nat} :
    ∀ {d w : Nat} (a : Address) (h : Wire Residue4 d w) (i : Fin d), 0 < w →
    (∀ p ∈ catalogNode h a, 0 < p.2) →
    catalogConsistent dim (catalogNode h a) → (link : dim a = w) →
    Nonempty (NodeRegistration dim a (link.symm ▸ h) i)
  | _, _, a, .mk c G hs, i, positive, allPos, agree, link => by
    subst link
    have lower : ∀ p ∈ catalogForest hs a 0, 0 < p.2 :=
      fun p h => allPos p (List.mem_cons_of_mem _ h)
    have matchDims : catalogConsistent dim (catalogForest hs a 0) :=
      fun a' w' h => agree a' w' (List.mem_cons_of_mem _ h)
    obtain ⟨sub⟩ := registerCanonicalForest a 0 hs (c.decode i).2 lower matchDims
    have hn : a ∉ sub.labels.keys ++ sub.blocks.flatMap LocalBlock.internal :=
      fun h => catalog_base_free hs a 0 ((sub.cover a).mp h)
    refine ⟨⟨positive,packRegistryNode a positive sub.labels sub.blocks (G (c.decode i).1),?_,hn,?_⟩⟩
    · exact .mk sub.registered sub.labelNodup sub.separated sub.labelFree hn
    · intro w
      change (w ∈ a :: (sub.labels.keys ++ sub.blocks.flatMap LocalBlock.internal)) ↔
        w ∈ a :: forestSupport hs a 0
      simp only [List.mem_cons,sub.cover]
theorem registerCanonicalForest {dim : Address → Nat} :
    ∀ {ds ws : List Nat} (a : Address) (k : Nat) (hs : Wires Residue4 ds ws) (i : Coords ds),
    (∀ p ∈ catalogForest hs a k, 0 < p.2) →
    catalogConsistent dim (catalogForest hs a k) →
    Nonempty (ForestRegistration dim a k hs i)
  | _, _, _, _, .nil, i, _, _ => ⟨⟨.nil,[],by cases i; exact .nil,List.nodup_nil,.nil,
      by simp [WireLabels.keys],by simp [forestSupport,catalogForest,WireLabels.keys]⟩⟩
  | _, _, a, k, @Wires.cons _ _ w _ _ hs1 hs2, i, allPos, agree => by
    let addr := a++[k]
    have agree' : catalogConsistent dim (catalogNode hs1 addr ++ catalogForest hs2 a (k+1)) := agree
    obtain ⟨ld,rd⟩ := catalog_consistent_append _ _ _ agree'
    have rootMem : (addr,w) ∈ catalogNode hs1 addr := by cases hs1; exact List.mem_cons_self
    have hw : dim addr = w := ld _ _ rootMem
    have lpos : ∀ p ∈ catalogNode hs1 addr, 0 < p.2 :=
      fun p hm => allPos p (List.mem_append.mpr (Or.inl hm))
    have rpos : ∀ p ∈ catalogForest hs2 a (k+1), 0 < p.2 :=
      fun p hm => allPos p (List.mem_append.mpr (Or.inr hm))
    obtain ⟨left⟩ := registerCanonicalNode addr hs1 i.1 (lpos _ rootMem) lpos ld hw
    obtain ⟨right⟩ := registerCanonicalForest a (k+1) hs2 i.2 rpos rd
    have bl : ∀ w ∈ left.block.ports, w ∉ forestSupport hs2 a (k+1) := by
      intro x hx
      apply catalog_siblings_disjoint hs1 hs2 a k x
      have ht := (left.cover x).mp hx
      cases hw
      exact ht
    have bl' : ∀ w ∈ left.block.internal, w ∉ forestSupport hs2 a (k+1) :=
      fun x hx => bl x ((reg_node_good left.registered).2 x hx)
    have hroot : addr ∉ forestSupport hs2 a (k+1) :=
      catalog_siblings_disjoint hs1 hs2 a k addr (List.mem_map.mpr ⟨(addr,w),rootMem,rfl⟩)
    have hhead : addr ∉ right.labels.keys := fun h => hroot ((right.cover addr).mp (List.mem_append.mpr (Or.inl h)))
    have hp : left.block.ports = addr :: left.block.internal := reg_node_ports left.registered
    have sepLeft : ∀ b ∈ right.blocks, Separated left.block b := by
      intro b hb
      have inside := reg_forest_port_bounds right.registered b hb
      refine ⟨fun x hx hp => bl' x hx ((right.cover x).mp (inside x hp)),?_⟩
      intro x hx hp
      exact bl x hp ((right.cover x).mp (inside x ((reg_forest_good right.registered b hb).2 x hx)))
    have hf : ∀ x ∈ (left.block :: right.blocks).flatMap LocalBlock.internal, x ∉ addr :: right.labels.keys := by
      intro x hx hq
      rcases List.mem_append.mp hx with hl|hr
      · rcases List.mem_cons.mp hq with eq|hm
        · exact left.noParent (eq ▸ hl)
        · exact bl' x hl ((right.cover x).mp (List.mem_append.mpr (Or.inl hm)))
      · rcases List.mem_cons.mp hq with eq|hm
        · exact hroot ((right.cover addr).mp (List.mem_append.mpr (Or.inr (eq ▸ hr))))
        · exact right.labelFree x hr hm
    have cov : ∀ x, x ∈ (addr :: right.labels.keys) ++
        (left.block :: right.blocks).flatMap LocalBlock.internal ↔
        x ∈ forestSupport (.cons hs1 hs2) a k := by
      intro x
      rw [forest_catalog_split]
      have hl : x ∈ left.block.ports ↔ x ∈ nodeSupport hs1 addr := by
        have hh := left.cover x
        cases hw
        exact hh
      rw [List.mem_append,List.mem_append]
      change _ ↔ x ∈ nodeSupport hs1 addr ∨ x ∈ _
      rw [← hl,hp]
      simp only [List.cons_append,List.flatMap_cons,List.mem_cons,List.mem_append,← right.cover]
      simp [or_assoc,or_comm,or_left_comm]
    cases hw
    refine ⟨⟨.cons addr left.pos right.labels,left.block::right.blocks,
      .cons left.registered right.registered, List.nodup_cons.mpr ⟨hhead,right.labelNodup⟩,
      List.pairwise_cons.mpr ⟨sepLeft,right.separated⟩,hf,cov⟩⟩

end

theorem canonicalRootRegistration {ds ws : List Nat} (hs : Wires Residue4 ds ws)
    (p : ∀ x ∈ catalogForest hs [] 0, 0 < x.2) (i : Coords ds) :
    Nonempty (ForestRegistration (catalogLookup (catalogForest hs [] 0)) [] 0 hs i) :=
  registerCanonicalForest [] 0 hs i p
    (fun x w h => catalog_lookup_correct _ (catalog_forest_nodup hs [] 0) x w h)

theorem nodup_internal_blocks (bs : List (LocalBlock Address Residue4))
    (goods : ∀ b ∈ bs, GoodBlock b) (sep : bs.Pairwise Separated)
    (nodes : ∀ b ∈ bs, b.internal.Nodup) : (bs.flatMap LocalBlock.internal).Nodup := by
  induction bs with
  | nil => exact List.nodup_nil
  | cons b bs ih =>
    obtain ⟨hsep,tsep⟩ := List.pairwise_cons.mp sep
    change (b.internal ++ bs.flatMap LocalBlock.internal).Nodup
    apply List.pairwise_append.mpr
    refine ⟨nodes b List.mem_cons_self, ih (fun b hb => goods b (List.mem_cons_of_mem _ hb))
      tsep (fun b hb => nodes b (List.mem_cons_of_mem _ hb)),?_⟩
    intro x hx y hy h
    subst y
    obtain ⟨v,hv,hx'⟩ := List.mem_flatMap.mp hy
    exact (hsep v hv).1 x hx ((goods v (List.mem_cons_of_mem _ hv)).2 x hx')

mutual
theorem registered_node_internal_nodup {dim : Address → Nat} {d : Nat} {k : Address} {hk}
    {h : Wire Residue4 d (dim k)} {i : Fin d} {b : LocalBlock Address Residue4}
    (r : RegisteredNode dim k hk h i b) : b.internal.Nodup := by
  cases r with
  | @mk _ loc ds ws k hk c G i hs ls bs r hn sep safe kfree =>
    change (ls.keys ++ bs.flatMap LocalBlock.internal).Nodup
    exact List.pairwise_append.mpr ⟨hn,
      nodup_internal_blocks bs (reg_forest_good r) sep (registered_forest_internal_nodup r),
      fun x hx _ hy e => safe x (e.symm ▸ hy) hx⟩
theorem registered_forest_internal_nodup {dim : Address → Nat} {ds ws : List Nat}
    {hs : Wires Residue4 ds ws} {is : Coords ds} {ls : WireLabels dim ws}
    {bs : List (LocalBlock Address Residue4)} (r : RegisteredForest dim hs is ls bs) :
    ∀ b ∈ bs, b.internal.Nodup := by
  cases r with
  | nil => simp
  | cons rh rr =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hm
    · exact registered_node_internal_nodup rh
    · exact registered_forest_internal_nodup rr b hm
end

theorem canonical_registered_flat_sum {ds ws} (hs : Wires Residue4 ds ws)
    (positive : ∀ x ∈ catalogForest hs [] 0, 0 < x.2) (i : Coords ds)
    (G : Coords ws → Residue4) (s : ArithmeticWire.CutScalar ArithmeticWire.residue4Ops) :
    ∃ r : ForestRegistration (catalogLookup (catalogForest hs [] 0)) [] 0 hs i,
    ∀ env, ArithmeticWire.sumNetwork ArithmeticWire.residue4Ops
      (catalogLookup (catalogForest hs [] 0))
      (fun e => treeZ4Ops.mul
        (ArithmeticWire.localProduct ArithmeticWire.residue4Ops 1 (fun b => b.factor e) r.blocks)
        (G (r.labels.coords e))) (forestSupport hs [] 0) env =
      act treeZ4Ops (evalForest treeZ4Ops hs) G i := by
  obtain ⟨r⟩ := canonicalRootRegistration hs positive i
  refine ⟨r,?_⟩
  intro env
  have hn : (r.labels.keys ++ r.blocks.flatMap LocalBlock.internal).Nodup :=
    List.pairwise_append.mpr ⟨r.labelNodup,
      nodup_internal_blocks r.blocks (reg_forest_good r.registered)
        r.separated (registered_forest_internal_nodup r.registered),
      fun x hx _ hy e => r.labelFree x (e.symm ▸ hy) hx⟩
  have hp := AddressTree.nodup_perm_of_mem hn (catalog_forest_nodup hs [] 0) r.cover
  have hsum := ArithmeticWire.sumNetwork_perm s (catalogLookup (catalogForest hs [] 0))
    (fun e => treeZ4Ops.mul
      (ArithmeticWire.localProduct ArithmeticWire.residue4Ops 1 (fun b => b.factor e) r.blocks)
      (G (r.labels.coords e))) hp hn env
  exact hsum.symm.trans (registered_root_agrees s r.registered r.labelNodup r.separated r.labelFree G env)

#print axioms canonical_registered_flat_sum
#print axioms canonicalRootRegistration
end ArithmeticAssembly.Recursive
