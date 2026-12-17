import ArithmeticStaticRegistry
namespace ArithmeticAssembly.Recursive
open AddressTree (Address)
open ArithmeticWire (Residue4 residue4Ops LocalBlock localProduct registryEntry sumNetwork)
local notation "wo" => residue4Ops
local notation "ao" => treeZ4Ops

theorem uniform_static_contract {loc ds ws} (hs : Wires Residue4 ds ws)
    (positive : ∀ x ∈ catalogForest hs [] 0, 0 < x.2) (G : Fin loc → Coords ws → Residue4)
    (l : Fin loc) (i : Coords ds) (phys env : Address → Nat)
    (hphys : WirePhysMatches phys (([],l.val) :: wirePhysicalForest hs [] 0 i)) :
    sumNetwork wo (catalogLookup (catalogForest hs [] 0))
      (evalStatic (staticRoot hs G) phys) (forestSupport hs [] 0) env =
      act ao (evalForest ao hs) (G l) i := by
  obtain ⟨r⟩ := uniformRootRegistration hs positive i
  have hn : (r.labels.keys ++ r.blocks.flatMap LocalBlock.internal).Nodup :=
    List.pairwise_append.mpr ⟨r.labelNodup,
      nodup_internal_blocks r.blocks (reg_forest_good r.registered)
        r.separated (registered_forest_internal_nodup r.registered),
      fun x hx _ hy e => r.labelFree x (e.symm ▸ hy) hx⟩
  have hp := AddressTree.nodup_perm_of_mem hn (catalog_forest_nodup hs [] 0) r.cover
  calc
    _ = sumNetwork wo (catalogLookup (catalogForest hs [] 0))
        (evalStatic (staticRoot hs G) phys) (r.labels.keys ++ r.blocks.flatMap LocalBlock.internal) env :=
      (ArithmeticWire.sumNetwork_perm z4CutScalar _ _ hp hn env).symm
    _ = sumNetwork wo (catalogLookup (catalogForest hs [] 0))
        (fun e => treeZ4Ops.mul (localProduct wo 1 (fun b => b.factor e) r.blocks)
          (G l (r.labels.coords e))) (r.labels.keys ++ r.blocks.flatMap LocalBlock.internal) env := by
      apply ArithmeticWire.sumNetwork_congr
      intro e
      have hr : WirePhysMatches phys (wirePhysicalForest hs [] 0 i) :=
        fun a j h => hphys a j (List.mem_cons_of_mem _ h)
      have hG : parentCoefficient hs [] G (phys []) e = G l (r.labels.coords e) := by
        have hl := hphys [] l.val List.mem_cons_self
        have hz : 0 < loc := Nat.zero_lt_of_lt l.isLt
        unfold parentCoefficient
        simp only [hz,dif_pos,env_immediate_coords hs [] 0 r.labels r.roots e,hl]
        have eq : (⟨l.val % loc,Nat.mod_lt _ hz⟩ : Fin loc) = l := Fin.ext (Nat.mod_eq_of_lt l.isLt)
        rw [eq]
      change treeZ4Ops.mul (parentCoefficient hs [] G (phys []) e)
        (evalStatic (staticForest hs [] 0) phys e) = _
      rw [hG,r.eval_agrees phys e hr,treeZ4Laws.mul_comm]
    _ = _ := registered_root_agrees z4CutScalar r.registered r.labelNodup r.separated r.labelFree (G l) env

theorem physical_root_matches {loc ds ws vs}
    {ss : Shapes ds} {ns : Forest Residue4 ds ws} {hs : Wires Residue4 ds vs}
    (sh : OnShapes ss ns) (same : SameForest ns hs)
    (phys : ∀ v, Fin (addressDimensions (.mk loc ss) v))
    (fb : ∀ v, Fin (addressDimensions (.mk loc ss) v))
    (u : Fin (productDimension (loc::ds)))
    (decode : canonicalDecode (.mk loc ss) phys = u) :
    WirePhysMatches (fun v => (phys v).val)
      (([],((canonicalCodec loc ds).decode u).1.val) ::
        wirePhysicalForest hs [] 0 ((canonicalCodec loc ds).decode u).2) := by
  let s := Shape.mk loc ss
  let tagged := ([],((canonicalCodec loc ds).decode u).1.val) ::
    wirePhysicalForest hs [] 0 ((canonicalCodec loc ds).decode u).2
  have hk : tagged.map Prod.fst = nodeAddresses s [] := by
    simp only [tagged,s,List.map_cons,nodeAddresses,physical_forest_keys,catalog_forest_matches same sh]
  have hvals : tagged.map Prod.snd = portValues (nodePorts s) (nodeToPorts s u) := by
    simp only [tagged,s,List.map_cons,nodePorts,nodeToPorts,portValues,physical_forest_values same sh]
  have hv : (nodeAddresses s []).map (fun v => (phys v).val) = tagged.map Prod.snd := by
    rw [hvals,← canonical_physical_values s fb u]
    apply List.map_congr_left
    intro v hv
    rw [← decode]
    exact congrArg Fin.val (encode_decode_physical s fb phys v hv).symm
  have hp := List.zip_of_prod hk hv.symm
  have hm : tagged = (nodeAddresses s []).map (fun v => (v,(phys v).val)) := by
    rw [hp]
    have h := List.zip_map' (f := id) (g := fun v => (phys v).val) (l := nodeAddresses s [])
    simpa only [List.map_id,id_eq] using h
  intro v j hj
  change (v,j) ∈ tagged at hj
  rw [hm] at hj
  obtain ⟨x,_,hx⟩ := List.mem_map.mp hj
  obtain ⟨rfl,he⟩ := Prod.mk.inj hx
  exact he

def safeDirectEnds (tree : AddressTree.Tree) (e : Address) : Address × Address :=
  if e ∈ tree.edges then directEnds e else ([],[])

theorem safe_direct_endpoint_membership (tree : AddressTree.Tree) (e : Address) :
    (safeDirectEnds tree e).1 ∈ tree.vertices ∧ (safeDirectEnds tree e).2 ∈ tree.vertices := by
  by_cases he : e ∈ tree.edges
  · rw [safeDirectEnds,if_pos he]
    have hv := (AddressTree.edge_mem.mp he).1
    exact ⟨tree.prefix_closed (List.dropLast_prefix e) hv,hv⟩
  · simp [safeDirectEnds,he,tree.root]

theorem registry_safe_direct_eq {d} (s : Shape d) (dim : Address → Nat)
    (C : ∀ v, Fin (addressDimensions s v) → (Address → Nat) → Residue4)
    (phys : ∀ v, Fin (addressDimensions s v)) :
    let tree := canonicalAddressTree s
    registryEntry wo 1 (safeDirectEnds tree) dim tree.vertices tree.edges (fun _ => 0) C phys =
      registryEntry wo 1 directEnds dim tree.vertices tree.edges (fun _ => 0) C phys := by
  intro tree
  unfold registryEntry
  apply sumNetwork_congr_off
  intro e he
  apply ArithmeticWire.localProduct_congr
  intro v _
  congr 1
  funext w
  by_cases hm : w ∈ tree.edges
  · simp [ArithmeticWire.incidentEnv,ArithmeticWire.incident,safeDirectEnds,hm]
  · simp [ArithmeticWire.incidentEnv,he w hm]

def uniformRegistry {d loc ds ws} (s : Shape d) (hs : Wires Residue4 ds ws)
    (G : Fin loc → Coords ws → Residue4) :
    ∀ v, Fin (addressDimensions s v) → (Address → Nat) → Residue4 :=
  fun v p e => staticLookup (staticRoot hs G) v p.val e

/-- One static ordinary registry, correct simultaneously for all physical inputs. -/
theorem uniform_registry_correct {loc ds ws vs}
    {ss : Shapes ds} {ns : Forest Residue4 ds ws} {hs : Wires Residue4 ds vs}
    (sh : OnShapes ss ns) (same : SameForest ns hs)
    (pos : PositiveShape (.mk loc ss))
    (G : Fin loc → Coords vs → Residue4) :
    let s := Shape.mk loc ss
    let tree := canonicalAddressTree s
    let dim := catalogLookup (catalogForest hs [] 0)
    ∀ phys, registryEntry wo 1 (safeDirectEnds tree) dim tree.vertices tree.edges (fun _ => 0)
      (uniformRegistry s hs G) phys =
      let u := canonicalDecode s phys
      let z := (canonicalCodec loc ds).decode u
      act ao (evalForest ao hs) (G z.1) z.2 := by
  intro s tree dim phys
  let u := canonicalDecode s phys
  let z := (canonicalCodec loc ds).decode u
  have hkeys : (staticRoot hs G).map Prod.fst = tree.vertices := by
    rw [static_root_keys,forestSupport,catalog_forest_matches same sh [] 0]
    rfl
  have hedges : forestSupport hs [] 0 = tree.edges := catalog_is_edges same sh loc
  rw [registry_safe_direct_eq s]
  unfold registryEntry
  rw [← hedges]
  have hp : WirePhysMatches (fun v => (phys v).val)
      (([],z.1.val) :: wirePhysicalForest hs [] 0 z.2) :=
    physical_root_matches sh same phys (defaultPhysical s pos) u rfl
  have hReal := uniform_static_contract hs (catalog_forest_valid same [] 0) G z.1 z.2
    (fun v => (phys v).val) (fun _ => 0) hp
  have hEq : (fun e => localProduct wo 1
      (fun v => uniformRegistry s hs G v (phys v) (ArithmeticWire.incidentEnv directEnds v e))
      tree.vertices) = evalStatic (staticRoot hs G) (fun v => (phys v).val) := by
    funext e
    exact eval_static_registry s hs G phys e hkeys
  rw [hEq]
  exact hReal

#print axioms uniform_registry_correct
end ArithmeticAssembly.Recursive
