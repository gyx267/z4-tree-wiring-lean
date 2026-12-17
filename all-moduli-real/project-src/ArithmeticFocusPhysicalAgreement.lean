import ArithmeticFocusPositions
namespace ArithmeticAssembly.Recursive
open AddressTree (Address)

mutual
theorem focused_filter_node :
    ∀ {d m} {s : Shape d} {sub : Shape m} (f : NodeFocus s sub) (base : Address),
      (nodeAddresses s base).filter (descendant (nodeFocusAddress f base)) =
        nodeAddresses sub (nodeFocusAddress f base)
  | _, _, _, _, .same s, base =>
    List.filter_eq_self.mpr (fun v h => (descendant_iff _ _).mpr (node_addr_prefix s _ _ h))
  | _, _, _, _, @NodeFocus.down ds m loc ss sub f, base => by
    let e := forestFocusAddress f base 0
    have he : e ∈ forestAddresses ss base 0 := by
      rw [forest_focus_addresses f base 0]
      exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (node_addr_here sub e))))
    obtain ⟨k,_,h⟩ := forest_addr_prefix ss base 0 e he
    have hnot : descendant e base = false := by
      apply Bool.eq_false_iff.mpr
      intro he
      have hh := (h.trans ((descendant_iff _ _).mp he)).length_le
      simp at hh
      omega
    change (base :: forestAddresses ss base 0).filter (descendant e) = _
    have hf := focused_filter_forest f base 0
    change (base :: forestAddresses ss base 0).filter (descendant e) = nodeAddresses sub e
    simpa [List.filter_cons,hnot] using hf
theorem focused_filter_forest :
    ∀ {ds m} {ss : Shapes ds} {sub : Shape m} (f : ForestFocus ss sub)
      (base : Address) (k : Nat),
      (forestAddresses ss base k).filter (descendant (forestFocusAddress f base k)) =
        nodeAddresses sub (forestFocusAddress f base k)
  | _, _, _, _, @ForestFocus.head d ds m n ss sub f, base, k => by
    let e := nodeFocusAddress f (base++[k])
    have he : e ∈ nodeAddresses n (base++[k]) := by
      rw [node_focus_addresses f (base++[k])]
      exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (node_addr_here sub e))))
    change (nodeAddresses n (base++[k]) ++ forestAddresses ss base (k+1)).filter (descendant e) =
      nodeAddresses sub e
    rw [List.filter_append, restrict_later_empty ss base e (node_addr_prefix n _ _ he),List.append_nil]
    exact focused_filter_node f (base++[k])
  | _, _, _, _, @ForestFocus.tail d ds m n ss sub f, base, k => by
    let e := forestFocusAddress f base (k+1)
    have he : e ∈ forestAddresses ss base (k+1) := by
      rw [forest_focus_addresses f base (k+1)]
      exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (node_addr_here sub e))))
    obtain ⟨j,hj,hp⟩ := forest_addr_prefix ss base (k+1) e he
    change (nodeAddresses n (base++[k]) ++ forestAddresses ss base (k+1)).filter (descendant e) =
      nodeAddresses sub e
    rw [List.filter_append,restrict_branch_empty n base e hp (by omega : j ≠ k),List.nil_append]
    exact focused_filter_forest f base (k+1)
end

theorem map_fill_ports_values {V : Type} [DecidableEq V] {dims : V → Nat}
    (ls : PortLabels dims ds) (hn : ls.keys.Nodup)
    (i : Coords ds) (fallback : ∀ v, Fin (dims v)) :
    ls.keys.map (fun v => (fillPorts ls i fallback v).val) = portValues ds i := by
  induction ls with
  | nil => rfl
  | @cons ds a ls ih =>
    have hn' : a ∉ ls.keys ∧ ls.keys.Nodup := List.nodup_cons.mp hn
    change (fillPorts (.cons a ls) i fallback a).val ::
        ls.keys.map (fun v => (fillPorts (.cons a ls) i fallback v).val) =
      i.1.val :: portValues ds i.2
    have hhead : fillPorts (.cons a ls) i fallback a = i.1 := by
      simp [fillPorts,writePorts,PortLabels.keys]
    rw [hhead]
    congr 1
    rw [← ih hn'.2 i.2]
    apply List.map_congr_left
    intro v hv
    have hn : v ≠ a := fun eq => hn'.1 (eq ▸ hv)
    simp [fillPorts,writePorts,PortLabels.keys,hv,hn]

def canonicalPhysical {d} (s : Shape d) (fallback : ∀ v, Fin (addressDimensions s v))
    (i : Fin d) : ∀ v, Fin (addressDimensions s v) :=
  fillPorts (canonicalAddressLabels s).1 (nodeToPorts s i) fallback

theorem canonical_physical_values {d} (s : Shape d) (fallback : ∀ v, Fin (addressDimensions s v))
    (i : Fin d) :
    (nodeAddresses s []).map (fun v => (canonicalPhysical s fallback i v).val) =
      portValues (nodePorts s) (nodeToPorts s i) := by
  let l := canonicalAddressLabels s
  have h : l.1.keys = nodeAddresses s [] := l.2
  rw [← h]
  exact map_fill_ports_values l.1 (h.symm ▸ node_addr_nodup s []) _ fallback

theorem canonical_physical_trace {d m} {s : Shape d} {sub : Shape m}
    (f : NodeFocus s sub) (fallback : ∀ v, Fin (addressDimensions s v))
    (ctx : NodeCtx f) (i : Fin m) :
    (nodeAddresses s []).map
        (fun v => (v,(canonicalPhysical s fallback (nodePlug f ctx i) v).val)) =
      ((nodeCtxKeys f []).1.zip (nodeCtxVals f ctx).1) ++
      ((nodeAddresses sub (nodeFocusAddress f [])).zip
        (portValues (nodePorts sub) (nodeToPorts sub i))) ++
      ((nodeCtxKeys f []).2.zip (nodeCtxVals f ctx).2) := by
  have hz := List.zip_map' (f := id) (g := fun v => (canonicalPhysical s fallback (nodePlug f ctx i) v).val)
    (l := nodeAddresses s [])
  rw [List.map_id] at hz
  change _ = (nodeAddresses s []).map
    (fun v => (v,(canonicalPhysical s fallback (nodePlug f ctx i) v).val)) at hz
  rw [← hz,
    canonical_physical_values s fallback (nodePlug f ctx i),
    node_focus_values f ctx i,
    node_focus_addresses f []]
  have hc := node_focus_contextLengths f [] ctx
  have hm : (nodeAddresses sub (nodeFocusAddress f [])).length =
      (portValues (nodePorts sub) (nodeToPorts sub i)).length := by
    rw [node_address_count sub,length_portValues]
  rw [List.zip_append (by simp [hc.1,hm]),List.zip_append hc.1.symm]

theorem trace_same_component {K : Type} {as ms bs : List K}
    {xs ys ys' zs : List Nat} (v : K) (outside : v ∉ ms) (f g : K → Nat)
    (hf : (as++ms++bs).map (fun k => (k,f k)) = as.zip xs ++ ms.zip ys ++ bs.zip zs)
    (hg : (as++ms++bs).map (fun k => (k,g k)) = as.zip xs ++ ms.zip ys' ++ bs.zip zs)
    (hv : v ∈ as++ms++bs) :
    f v = g v := by
  have place : (v,f v) ∈ as.zip xs ++ ms.zip ys ++ bs.zip zs := by
    rw [← hf]; exact List.mem_map.mpr ⟨v,hv,rfl⟩
  have hmneg : (v,f v) ∉ ms.zip ys := fun h => outside
    (List.of_mem_zip h).1
  have place' : (v,f v) ∈ as.zip xs ++ ms.zip ys' ++ bs.zip zs := by
    rcases List.mem_append.mp place with place|place
    · rcases List.mem_append.mp place with place|place
      · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl place)))
      · exact False.elim (hmneg place)
    · exact List.mem_append.mpr (Or.inr place)
  rw [← hg] at place'
  obtain ⟨q,_,hq⟩ := List.mem_map.mp place'
  have hp := Prod.mk.inj hq
  exact hp.1 ▸ hp.2.symm

/-- Varying the typed subtree coordinate cannot change any outside address. -/
theorem focus_outside_independent {d m} {s : Shape d} {sub : Shape m}
    (f : NodeFocus s sub) (fallback : ∀ v, Fin (addressDimensions s v))
    (ctx : NodeCtx f) (i j : Fin m) (v : Address)
    (hn : v ∉ nodeAddresses sub (nodeFocusAddress f [])) :
    canonicalPhysical s fallback (nodePlug f ctx i) v =
      canonicalPhysical s fallback (nodePlug f ctx j) v := by
  by_cases hv : v ∈ nodeAddresses s []
  · apply Fin.ext
    rw [node_focus_addresses f []] at hv
    apply trace_same_component (as := (nodeCtxKeys f []).1) (bs := (nodeCtxKeys f []).2)
      (xs := (nodeCtxVals f ctx).1) (zs := (nodeCtxVals f ctx).2) (ys := portValues (nodePorts sub) (nodeToPorts sub i))
      (ys' := portValues (nodePorts sub) (nodeToPorts sub j)) v hn
    · rw [← node_focus_addresses f []]; exact canonical_physical_trace f fallback ctx i
    · rw [← node_focus_addresses f []]; exact canonical_physical_trace f fallback ctx j
    · exact hv
  · have hh := (canonicalAddressLabels s).2
    change (canonicalAddressLabels s).1.keys = nodeAddresses s [] at hh
    simp [canonicalPhysical,fillPorts,hh,hv]

theorem focus_middle_trace {d m} {s : Shape d} {sub : Shape m}
    (f : NodeFocus s sub) (fallback : ∀ v, Fin (addressDimensions s v))
    (ctx : NodeCtx f) (i : Fin m) :
    (nodeAddresses sub (nodeFocusAddress f [])).map
        (fun v => (v,(canonicalPhysical s fallback (nodePlug f ctx i) v).val)) =
      (nodeAddresses sub (nodeFocusAddress f [])).zip (portValues (nodePorts sub) (nodeToPorts sub i)) := by
  have h := canonical_physical_trace f fallback ctx i
  rw [node_focus_addresses f [],List.map_append,List.map_append,List.append_assoc,List.append_assoc] at h
  have hc := node_focus_contextLengths f [] ctx
  have h1 := List.append_inj_right h (by simp [List.length_zip,hc.1])
  exact List.append_inj_left' h1 (by simp [List.length_zip,hc.2])

theorem focus_inside_independent {d m} {s : Shape d} {sub : Shape m}
    (f : NodeFocus s sub) (fallback : ∀ v, Fin (addressDimensions s v))
    (ctx ctx' : NodeCtx f) (i : Fin m) (v : Address)
    (h : v ∈ nodeAddresses sub (nodeFocusAddress f [])) :
    canonicalPhysical s fallback (nodePlug f ctx i) v =
      canonicalPhysical s fallback (nodePlug f ctx' i) v := by
  apply Fin.ext
  let f1 := fun v => (v,(canonicalPhysical s fallback (nodePlug f ctx i) v).val)
  let f2 := fun v => (v,(canonicalPhysical s fallback (nodePlug f ctx' i) v).val)
  have he : (nodeAddresses sub (nodeFocusAddress f [])).map f1 =
      (nodeAddresses sub (nodeFocusAddress f [])).map f2 :=
    (focus_middle_trace f fallback ctx i).trans (focus_middle_trace f fallback ctx' i).symm
  have hm : f1 v ∈ (nodeAddresses sub (nodeFocusAddress f [])).map f2 := by
    rw [← he]; exact List.mem_map.mpr ⟨v,h,rfl⟩
  obtain ⟨q,_,hq⟩ := List.mem_map.mp hm
  have eq : q = v := congrArg Prod.fst hq
  subst q
  exact (congrArg Prod.snd hq).symm

#print axioms focus_inside_independent
#print axioms focus_outside_independent
end ArithmeticAssembly.Recursive
