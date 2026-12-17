import ArithmeticFocusDimensions
namespace ArithmeticAssembly.Recursive
open AddressTree (Address)
open ArithmeticWire (Residue4 HasSmallSpan Span Preserves vecOps columnOps residue4Ops mergePorts)
local notation "wo" => residue4Ops

def canonicalDecode {d} (s : Shape d) (phys : ∀ v, Fin (addressDimensions s v)) : Fin d :=
  portsToNode s (readPorts (canonicalAddressLabels s).1 (fun v => phys v.1))

def canonicalTarget {d} (s : Shape d) (T : Fin d → Residue4) :
    (∀ v, Fin (addressDimensions s v)) → Residue4 := fun p => T (canonicalDecode s p)

theorem filled_value {V : Type} [DecidableEq V] {dims : V → Nat}
    (l : PortLabels dims ds) (phys fallback : ∀ v, Fin (dims v)) (v : V) (hv : v ∈ l.keys) :
    fillPorts l (readPorts l (fun w => phys w.1)) fallback v = phys v := by
  unfold fillPorts
  rw [dif_pos hv,write_read_ports]

theorem canonicalDecode_congr {d} (s : Shape d) {p q : ∀ v, Fin (addressDimensions s v)}
    (h : ∀ v ∈ nodeAddresses s [], p v = q v) : canonicalDecode s p = canonicalDecode s q := by
  unfold canonicalDecode
  congr 2
  funext v
  obtain ⟨v,hv⟩ := v
  apply h v

  rw [(canonicalAddressLabels s).2] at hv
  exact hv

theorem decode_encode_physical {d} (s : Shape d) (fb : ∀ v, Fin (addressDimensions s v))
    (i : Fin d) : canonicalDecode s (canonicalPhysical s fb i) = i := by
  let l := (canonicalAddressLabels s).1
  have hf : (fun v : {v // v ∈ l.keys} => canonicalPhysical s fb i v.1) = writePorts l (nodeToPorts s i) := by
    funext v
    change fillPorts l (nodeToPorts s i) fb v.1 = _
    simp [fillPorts,v.2]
  have hn : l.keys.Nodup := (canonicalAddressLabels s).2.symm ▸ node_addr_nodup s []
  change portsToNode s (readPorts l (fun v => canonicalPhysical s fb i v.1)) = i
  rw [hf,read_write_ports l hn,to_from_node]
theorem encode_decode_physical {d} (s : Shape d) (fb phys : ∀ v, Fin (addressDimensions s v))
    (v : Address) (hv : v ∈ nodeAddresses s []) :
    canonicalPhysical s fb (canonicalDecode s phys) v = phys v := by
  unfold canonicalPhysical canonicalDecode
  rw [from_to_node]
  exact filled_value _ _ _ _ ((canonicalAddressLabels s).2.symm ▸ hv)

def insideIndex {d m} {s : Shape d} {sub : Shape m} (f : NodeFocus s sub)
    (ne : nodeFocusAddress f [] ≠ []) (i : Fin m) :
    Fin (productDimension (restrictLabels (inside (nodeFocusAddress f [])) (canonicalAddressLabels s).1).1) :=
  joinProduct _ ((focus_address_dims f ne).symm ▸ nodeToPorts sub i)

def nativeIndex {d m} {s : Shape d} {sub : Shape m} (f : NodeFocus s sub)
    (ne : nodeFocusAddress f [] ≠ [])
    (j : Fin (productDimension (restrictLabels (inside (nodeFocusAddress f [])) (canonicalAddressLabels s).1).1)) :
    Fin m :=
  portsToNode sub (focus_address_dims f ne ▸ splitProduct _ j)

theorem general_port_left_inverse {d ds} (s : Shape d) (h : ds = nodePorts s) (i : Fin d) :
    portsToNode s (h ▸ splitProduct ds (joinProduct ds (h.symm ▸ nodeToPorts s i))) = i := by
  cases h.symm
  simp only [split_join_product,to_from_node]
theorem general_port_right_inverse {d ds} (s : Shape d) (h : ds = nodePorts s)
    (j : Fin (productDimension ds)) :
    joinProduct ds (h.symm ▸ nodeToPorts s (portsToNode s (h ▸ splitProduct ds j))) = j := by
  cases h.symm
  simp only [from_to_node,join_split_product]

theorem native_inside_index {d m} {s : Shape d} {sub : Shape m} (f : NodeFocus s sub)
    (ne : nodeFocusAddress f [] ≠ []) (i : Fin m) : nativeIndex f ne (insideIndex f ne i) = i :=
  general_port_left_inverse sub (focus_address_dims f ne) i
theorem inside_native_index {d m} {s : Shape d} {sub : Shape m} (f : NodeFocus s sub)
    (ne : nodeFocusAddress f [] ≠ []) (j) : insideIndex f ne (nativeIndex f ne j) = j :=
  general_port_right_inverse sub (focus_address_dims f ne) j

theorem cast_port_values {a b} (h : a = b) (x : Coords a) :
    portValues b (h ▸ x) = portValues a x := by cases h; rfl

theorem map_eq_values_on {V Z : Type} {u v : V → Z} {l : List V}
    (eq : l.map u = l.map v) {x : V} (hx : x ∈ l) : u x = v x := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil hx)
  | cons y l ih =>
    have h := List.cons.inj eq
    rcases List.mem_cons.mp hx with rfl|hx
    · exact h.1
    · exact ih h.2 hx

theorem focus_inside_filled {d m} {s : Shape d} {sub : Shape m}
    (f : NodeFocus s sub) (ne : nodeFocusAddress f [] ≠ [])
    (fb : ∀ v, Fin (addressDimensions s v)) (ctx : NodeCtx f) (i : Fin m)
    (v : Address) (hv : v ∈ nodeAddresses sub (nodeFocusAddress f [])) :
    fillPorts (restrictLabels (inside (nodeFocusAddress f [])) (canonicalAddressLabels s).1).2
      (splitProduct _ (insideIndex f ne i)) fb v =
    canonicalPhysical s fb (nodePlug f ctx i) v := by
  let l := restrictLabels (inside (nodeFocusAddress f [])) (canonicalAddressLabels s).1
  have hk : l.2.keys = nodeAddresses sub (nodeFocusAddress f []) :=
    focus_filtered_inside_keys f ne
  have hn : l.2.keys.Nodup := hk.symm ▸ node_addr_nodup sub (nodeFocusAddress f [])
  apply Fin.ext
  have left := map_fill_ports_values l.2 hn (splitProduct _ (insideIndex f ne i)) fb
  have hj : portValues l.1 (splitProduct l.1 (insideIndex f ne i)) =
      portValues (nodePorts sub) (nodeToPorts sub i) := by
    change portValues l.1 (splitProduct l.1
      (joinProduct l.1 ((focus_address_dims f ne).symm ▸ nodeToPorts sub i))) = _
    rw [split_join_product,cast_port_values]
  have right := congrArg (List.map Prod.snd) (focus_middle_trace f fb ctx i)
  have hm : (portValues (nodePorts sub) (nodeToPorts sub i)).length ≤
      (nodeAddresses sub (nodeFocusAddress f [])).length := by simp only [length_portValues,node_address_count,Nat.le_refl]
  simp only [List.map_map,Function.comp_def,List.map_snd_zip hm] at right
  rw [hk,hj] at left
  exact map_eq_values_on (left.trans right.symm) hv

theorem focus_inside_mem_iff {d m} {s : Shape d} {sub : Shape m}
    (f : NodeFocus s sub) (ne : nodeFocusAddress f [] ≠ [])
    (v : Address) (hv : v ∈ nodeAddresses s []) :
    inside (nodeFocusAddress f []) v = true ↔ v ∈ nodeAddresses sub (nodeFocusAddress f []) := by
  rw [← focus_filtered_inside_keys f ne,restrict_labels_keys,(canonicalAddressLabels s).2,List.mem_filter]
  exact ⟨fun h => ⟨hv,h⟩,And.right⟩

def filledCutInput {d} (s : Shape d) (fb : ∀ v, Fin (addressDimensions s v)) (e : Address)
    (ctx : Coords (restrictLabels (outside e) (canonicalAddressLabels s).1).1)
    (j : Fin (productDimension (restrictLabels (inside e) (canonicalAddressLabels s).1).1)) :
    ∀ v, Fin (addressDimensions s v) :=
  mergePorts (outside e) (fillPorts (restrictLabels (outside e) (canonicalAddressLabels s).1).2 ctx fb)
    (fillPorts (restrictLabels (inside e) (canonicalAddressLabels s).1).2 (splitProduct _ j) fb)

/-- Every native outside context is an actual addressed outside assignment,
uniformly for all reindexed inside values. -/
theorem focus_context_to_address {d m} {s : Shape d} {sub : Shape m}
    (f : NodeFocus s sub) (ne : nodeFocusAddress f [] ≠ []) (z : Fin m)
    (fb : ∀ v, Fin (addressDimensions s v)) (ctx : NodeCtx f) :
    ∃ c, ∀ i, canonicalDecode s
      (filledCutInput s fb (nodeFocusAddress f []) c (insideIndex f ne i)) = nodePlug f ctx i := by
  let e := nodeFocusAddress f []
  let l := restrictLabels (outside e) (canonicalAddressLabels s).1
  let c := readPorts l.2 (fun v => canonicalPhysical s fb (nodePlug f ctx z) v.1)
  refine ⟨c,?_⟩
  intro i
  rw [← decode_encode_physical s fb (nodePlug f ctx i)]
  apply canonicalDecode_congr
  intro v hv
  cases h : inside e v with
  | false =>
    have hv' : v ∈ l.2.keys := by
      rw [restrict_labels_keys,(canonicalAddressLabels s).2,List.mem_filter]
      exact ⟨hv,by simp [outside,h]⟩
    have hout : v ∉ nodeAddresses sub e :=
      fun he => Bool.noConfusion (h.symm.trans ((focus_inside_mem_iff f ne v hv).mpr he))
    change mergePorts (outside e) _ _ v = _
    simp only [mergePorts,outside,h,Bool.not_false,if_true]
    exact (filled_value l.2 _ _ v hv').trans (focus_outside_independent f fb ctx z i v hout)
  | true =>
    have hin : v ∈ nodeAddresses sub e := (focus_inside_mem_iff f ne v hv).mp h
    change mergePorts (outside e) _ _ v = _
    simp only [mergePorts,outside,h,Bool.not_true,Bool.false_eq_true,if_false]
    exact focus_inside_filled f ne fb ctx i v hin

/-- Conversely every addressed outside assignment yields one native context;
the context recovered at one inside label works uniformly at every label. -/
theorem focus_context_from_address {d m} {s : Shape d} {sub : Shape m}
    (f : NodeFocus s sub) (ne : nodeFocusAddress f [] ≠ []) (z : Fin m)
    (fb : ∀ v, Fin (addressDimensions s v))
    (c : Coords (restrictLabels (outside (nodeFocusAddress f [])) (canonicalAddressLabels s).1).1) :
    ∃ ctx, ∀ i, canonicalDecode s
      (filledCutInput s fb (nodeFocusAddress f []) c (insideIndex f ne i)) = nodePlug f ctx i := by
  let e := nodeFocusAddress f []
  let bx := filledCutInput s fb e c (insideIndex f ne z)
  let x := canonicalDecode s bx
  let ctx := (splitNodeFocus f x).1
  let m0 := (splitNodeFocus f x).2
  have plug0 : nodePlug f ctx m0 = x := node_plug_split f x
  refine ⟨ctx,?_⟩
  intro i
  rw [← decode_encode_physical s fb (nodePlug f ctx i)]
  apply canonicalDecode_congr
  intro v hv
  cases h : inside e v with
  | false =>
    have hout : v ∉ nodeAddresses sub e :=
      fun he => Bool.noConfusion (h.symm.trans ((focus_inside_mem_iff f ne v hv).mpr he))
    have hb : filledCutInput s fb e c (insideIndex f ne i) v = bx v := by
      unfold bx filledCutInput
      simp [mergePorts,outside,h]
    exact hb.trans ((encode_decode_physical s fb bx v hv).symm.trans
      ((congrArg (fun x' => canonicalPhysical s fb x' v) plug0.symm).trans
        (focus_outside_independent f fb ctx m0 i v hout)))
  | true =>
    have hin : v ∈ nodeAddresses sub e := (focus_inside_mem_iff f ne v hv).mp h
    change mergePorts (outside e) _ _ v = _
    simp only [mergePorts,outside,h,Bool.not_true,Bool.false_eq_true,if_false]
    exact focus_inside_filled f ne fb ctx i v hin

theorem focus_rows_membership {d m} {s : Shape d} {sub : Shape m}
    (f : NodeFocus s sub) (ne : nodeFocusAddress f [] ≠ []) (z : Fin m)
    (fb : ∀ v, Fin (addressDimensions s v)) (T : Fin d → Residue4) (row : Fin m → Residue4) :
    row ∈ focusNodeFibers f [T] ↔ row ∈
      (geometricRows (canonicalAddressLabels s).1 (canonicalTarget s T) fb
        (nodeFocusAddress f [])).map (fun r i => r (insideIndex f ne i)) := by
  rw [node_focus_mem]
  simp only [List.mem_singleton]
  constructor
  · rintro ⟨x,rfl,ctx,rfl⟩
    obtain ⟨c,hc⟩ := focus_context_to_address f ne z fb ctx
    refine List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨c,mem_enumCoords _ _,rfl⟩,?_⟩
    funext i
    exact congrArg x (hc i)
  · intro h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    unfold geometricRows at hr
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hr
    obtain ⟨ctx,hctx⟩ := focus_context_from_address f ne z fb c
    refine ⟨T,rfl,ctx,?_⟩
    funext i
    exact congrArg T (hctx i)

#print axioms focus_rows_membership
end ArithmeticAssembly.Recursive
