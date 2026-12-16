import ArithmeticFocusPhysicalAgreement
namespace ArithmeticAssembly.Recursive
open AddressTree (Address)

mutual
def nodeCtxDims : NodeFocus s sub → List Nat × List Nat
  | .same _ => ([],[])
  | @NodeFocus.down _ _ loc _ _ f => let t := forestCtxDims f; (loc::t.1,t.2)
def forestCtxDims : ForestFocus ss sub → List Nat × List Nat
  | @ForestFocus.head _ _ _ _ ss _ f => let t := nodeCtxDims f; (t.1,t.2++forestPorts ss)
  | @ForestFocus.tail _ _ _ s _ _ f => let t := forestCtxDims f; (nodePorts s++t.1,t.2)
end

mutual
theorem focus_node_portList :
    ∀ {d m} {s : Shape d} {sub : Shape m} (f : NodeFocus s sub),
    nodePorts s = (nodeCtxDims f).1 ++ nodePorts sub ++ (nodeCtxDims f).2
  | _, _, _, _, .same _ => by simp [nodeCtxDims]
  | _, _, _, _, .down f => by
    simp only [nodePorts,nodeCtxDims,List.cons_append,focus_forest_portList f]
theorem focus_forest_portList :
    ∀ {ds m} {ss : Shapes ds} {sub : Shape m} (f : ForestFocus ss sub),
    forestPorts ss = (forestCtxDims f).1 ++ nodePorts sub ++ (forestCtxDims f).2
  | _, _, _, _, .head f => by
    simp only [forestPorts,forestCtxDims,focus_node_portList f,List.append_assoc]
  | _, _, _, _, .tail f => by
    simp only [forestPorts,forestCtxDims,focus_forest_portList f,List.append_assoc]
end

mutual
theorem focus_node_dimLengths :
    ∀ {d m} {s : Shape d} {sub : Shape m} (f : NodeFocus s sub) (a : Address),
    (nodeCtxKeys f a).1.length = (nodeCtxDims f).1.length ∧
    (nodeCtxKeys f a).2.length = (nodeCtxDims f).2.length
  | _, _, _, _, .same _, _ => ⟨rfl,rfl⟩
  | _, _, _, _, .down f, a => by
    obtain ⟨hl,hr⟩ := focus_forest_dimLengths f a 0
    exact ⟨by simp only [nodeCtxKeys,nodeCtxDims,List.length_cons,hl],hr⟩
theorem focus_forest_dimLengths :
    ∀ {ds m} {ss : Shapes ds} {sub : Shape m} (f : ForestFocus ss sub) (a : Address) (k : Nat),
    (forestCtxKeys f a k).1.length = (forestCtxDims f).1.length ∧
    (forestCtxKeys f a k).2.length = (forestCtxDims f).2.length
  | _, _, _, _, @ForestFocus.head _ _ _ _ ss _ f, a, k => by
    obtain ⟨hl,hr⟩ := focus_node_dimLengths f (a++[k])
    exact ⟨hl,by simp only [forestCtxKeys,forestCtxDims,List.length_append,hr,forest_address_count ss]⟩
  | _, _, _, _, @ForestFocus.tail _ _ _ n _ _ f, a, k => by
    obtain ⟨hl,hr⟩ := focus_forest_dimLengths f a (k+1)
    exact ⟨by simp only [forestCtxKeys,forestCtxDims,List.length_append,hl,node_address_count n],hr⟩
end

theorem dims_from_labels {V : Type} {dim : V → Nat} (l : PortLabels dim ds) :
    l.keys.map dim = ds := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [PortLabels.keys,List.map_cons,ih]

theorem focused_middle_dims {d m} {s : Shape d} {sub : Shape m} (f : NodeFocus s sub) :
    (nodeAddresses sub (nodeFocusAddress f [])).map (addressDimensions s) = nodePorts sub := by
  have h := dims_from_labels (canonicalAddressLabels s).1
  rw [(canonicalAddressLabels s).2] at h
  change (nodeAddresses s []).map (addressDimensions s) = nodePorts s at h
  rw [node_focus_addresses f [],focus_node_portList f,List.map_append,List.map_append,
    List.append_assoc,List.append_assoc] at h
  have hl := focus_node_dimLengths f []
  have hm := List.append_inj_right h (by simpa only [List.length_map] using hl.1)
  exact List.append_inj_left' hm (by simpa only [List.length_map] using hl.2)

theorem focus_filtered_inside_keys {d m} {s : Shape d} {sub : Shape m} (f : NodeFocus s sub)
    (ne : nodeFocusAddress f [] ≠ []) :
    (restrictLabels (inside (nodeFocusAddress f [])) (canonicalAddressLabels s).1).2.keys =
      nodeAddresses sub (nodeFocusAddress f []) := by
  unfold inside
  rw [restrict_labels_keys,(canonicalAddressLabels s).2]
  rw [show ArithmeticWeightedTree.rootedSide AddressTree.route (nodeFocusAddress f []) =
      descendant (nodeFocusAddress f []) from funext (fun x => rooted_cut_eq_descendant _ x ne)]
  exact focused_filter_node f []

theorem focus_address_dims {d m} {s : Shape d} {sub : Shape m} (f : NodeFocus s sub)
    (ne : nodeFocusAddress f [] ≠ []) :
    (restrictLabels (inside (nodeFocusAddress f [])) (canonicalAddressLabels s).1).1 =
      nodePorts sub := by
  have h := dims_from_labels (restrictLabels (inside (nodeFocusAddress f [])) (canonicalAddressLabels s).1).2
  rw [focus_filtered_inside_keys f ne,focused_middle_dims f] at h
  exact h.symm

theorem dim_append (as bs : List Nat) :
    productDimension (as++bs) = productDimension as * productDimension bs := by
  induction as with
  | nil => simp [productDimension]
  | cons _ _ ih => simp only [List.cons_append,productDimension,ih,Nat.mul_assoc]
mutual
theorem node_port_dim_product : ∀ {d} (s : Shape d), productDimension (nodePorts s) = d
  | _, .mk _ ss => by simp only [nodePorts,productDimension,forest_port_dim_product ss]
theorem forest_port_dim_product : ∀ {ds} (ss : Shapes ds),
    productDimension (forestPorts ss) = productDimension ds
  | _, .nil => rfl
  | _, .cons s ss => by
    simp only [forestPorts,dim_append,node_port_dim_product s,forest_port_dim_product ss,productDimension]
end

#print axioms focus_address_dims
end ArithmeticAssembly.Recursive
