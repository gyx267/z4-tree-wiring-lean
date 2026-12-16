import ArithmeticStaticCoefficients
namespace ArithmeticAssembly.Recursive
open AddressTree (Address)
open ArithmeticWire (Residue4 LocalBlock Separated GoodBlock residue4Ops)
local notation "wo" => residue4Ops

structure UniformNodeRegistration (dim : Address → Nat) (a : Address) {d : Nat}
    (h : Wire Residue4 d (dim a)) (i : Fin d) where
  pos : 0 < dim a
  block : LocalBlock Address Residue4
  registered : RegisteredNode dim a pos h i block
  noParent : a ∉ block.internal
  cover : ∀ w, w ∈ block.ports ↔ w ∈ nodeSupport h a
  eval_agrees : ∀ phys env, WirePhysMatches phys (wirePhysicalNode h a i) →
    block.factor env = evalStatic (staticNode h a) phys env

structure UniformForestRegistration (dim : Address → Nat) (a : Address) (k : Nat)
    {ds ws : List Nat} (hs : Wires Residue4 ds ws) (i : Coords ds) where
  labels : WireLabels dim ws
  blocks : List (LocalBlock Address Residue4)
  registered : RegisteredForest dim hs i labels blocks
  labelNodup : labels.keys.Nodup
  separated : blocks.Pairwise Separated
  labelFree : ∀ w ∈ blocks.flatMap LocalBlock.internal, w ∉ labels.keys
  cover : ∀ w, w ∈ labels.keys ++ blocks.flatMap LocalBlock.internal ↔
    w ∈ forestSupport hs a k
  roots : labels.keys = immediateWires hs a k
  eval_agrees : ∀ phys env, WirePhysMatches phys (wirePhysicalForest hs a k i) →
    ArithmeticWire.localProduct wo 1 (fun b => b.factor env) blocks =
      evalStatic (staticForest hs a k) phys env

mutual
theorem uniformRegisterNode {dim : Address → Nat} :
    ∀ {d w : Nat} (a : Address) (h : Wire Residue4 d w) (i : Fin d), 0 < w →
    (∀ p ∈ catalogNode h a, 0 < p.2) →
    catalogConsistent dim (catalogNode h a) → (link : dim a = w) →
    Nonempty (UniformNodeRegistration dim a (link.symm ▸ h) i)
  | _, _, a, .mk c G hs, i, positive, allPos, agree, link => by
    subst link
    have lower : ∀ p ∈ catalogForest hs a 0, 0 < p.2 :=
      fun p h => allPos p (List.mem_cons_of_mem _ h)
    have matchDims : catalogConsistent dim (catalogForest hs a 0) :=
      fun a' w' h => agree a' w' (List.mem_cons_of_mem _ h)
    obtain ⟨sub⟩ := uniformRegisterForest a 0 hs (c.decode i).2 lower matchDims
    have hn : a ∉ sub.labels.keys ++ sub.blocks.flatMap LocalBlock.internal :=
      fun h => catalog_base_free hs a 0 ((sub.cover a).mp h)
    refine ⟨⟨positive,packRegistryNode a positive sub.labels sub.blocks (G (c.decode i).1),?_,hn,?_,?_⟩⟩
    · exact .mk sub.registered sub.labelNodup sub.separated sub.labelFree hn
    · intro w
      change (w ∈ a :: (sub.labels.keys ++ sub.blocks.flatMap LocalBlock.internal)) ↔
        w ∈ a :: forestSupport hs a 0
      simp only [List.mem_cons,sub.cover]
    · intro phys env ph
      have htail : WirePhysMatches phys (wirePhysicalForest hs a 0 (c.decode i).2) :=
        fun v j hm => ph v j (List.mem_cons_of_mem _ hm)
      have he := sub.eval_agrees phys env htail
      have hi0 := ph a (c.decode i).1.val List.mem_cons_self
      have hz : 0 < _ := Nat.zero_lt_of_lt (c.decode i).1.isLt
      have hcoord := env_immediate_coords hs a 0 sub.labels sub.roots env
      have hco : nodeCoefficient hs a G (phys a) env =
          G (c.decode i).1 (labelOf dim a positive env) (sub.labels.coords env) := by
        unfold nodeCoefficient
        simp only [hz,positive,dif_pos,hcoord,hi0]
        have eq : (⟨(c.decode i).1.val % _,Nat.mod_lt _ hz⟩ : Fin _) = (c.decode i).1 :=
          Fin.ext (Nat.mod_eq_of_lt (c.decode i).1.isLt)
        rw [eq]
        rfl
      change treeZ4Ops.mul (ArithmeticWire.localProduct wo 1 (fun b => b.factor env) sub.blocks)
        (G (c.decode i).1 (labelOf dim a positive env) (sub.labels.coords env)) =
        treeZ4Ops.mul (nodeCoefficient hs a G (phys a) env) (evalStatic (staticForest hs a 0) phys env)
      rw [he,hco,treeZ4Laws.mul_comm]
theorem uniformRegisterForest {dim : Address → Nat} :
    ∀ {ds ws : List Nat} (a : Address) (k : Nat) (hs : Wires Residue4 ds ws) (i : Coords ds),
    (∀ p ∈ catalogForest hs a k, 0 < p.2) →
    catalogConsistent dim (catalogForest hs a k) →
    Nonempty (UniformForestRegistration dim a k hs i)
  | _, _, _, _, .nil, i, _, _ => ⟨⟨.nil,[],by cases i; exact .nil,List.nodup_nil,.nil,
      by simp [WireLabels.keys],by simp [forestSupport,catalogForest,WireLabels.keys],
      rfl,fun _ _ _ => rfl⟩⟩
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
    obtain ⟨left⟩ := uniformRegisterNode addr hs1 i.1 (lpos _ rootMem) lpos ld hw
    obtain ⟨right⟩ := uniformRegisterForest a (k+1) hs2 i.2 rpos rd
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
      List.pairwise_cons.mpr ⟨sepLeft,right.separated⟩,hf,cov,?_,?_⟩⟩
    · exact congrArg (List.cons addr) right.roots
    · intro phys env ph
      obtain ⟨ph1,ph2⟩ := phys_matches_append ph
      change treeZ4Ops.mul (left.block.factor env)
        (ArithmeticWire.localProduct wo 1 (fun b => b.factor env) right.blocks) =
        evalStatic (staticNode hs1 addr ++ staticForest hs2 a (k+1)) phys env
      rw [left.eval_agrees phys env ph1,right.eval_agrees phys env ph2,eval_static_append]

end

theorem uniformRootRegistration {ds ws : List Nat} (hs : Wires Residue4 ds ws)
    (p : ∀ x ∈ catalogForest hs [] 0, 0 < x.2) (i : Coords ds) :
    Nonempty (UniformForestRegistration (catalogLookup (catalogForest hs [] 0)) [] 0 hs i) :=
  uniformRegisterForest [] 0 hs i p
    (fun x w h => catalog_lookup_correct _ (catalog_forest_nodup hs [] 0) x w h)

#print axioms uniformRootRegistration
end ArithmeticAssembly.Recursive
