import ArithmeticTreeFocus
namespace ArithmeticAssembly.Recursive
open AddressTree (Address)

def portValues : (ds : List Nat) → Coords ds → List Nat
  | [], _ => []
  | _::ds, c => c.1.val :: portValues ds c.2

theorem length_portValues : ∀ ds (i : Coords ds), (portValues ds i).length = ds.length
  | [], _ => rfl
  | _::ds, i => by simp only [portValues,List.length_cons,length_portValues ds i.2]

theorem port_values_inj : ∀ (ds : List Nat) {x y : Coords ds}, portValues ds x = portValues ds y → x = y
  | [], x, y, _ => by cases x; cases y; rfl
  | _::ds, _, _, h =>
    ArithmeticWire.pair_congr (Fin.ext (List.cons.inj h).1) (port_values_inj ds (List.cons.inj h).2)

theorem values_concat : ∀ (as bs : List Nat) (a : Coords as) (b : Coords bs),
    portValues (as++bs) (concatCoords as bs a b) = portValues as a ++ portValues bs b
  | [], _, _, _ => rfl
  | _::as, bs, a,b => by simp only [concatCoords,portValues,values_concat,List.cons_append]

mutual
def nodeCtxVals : (f : NodeFocus n sub) → NodeCtx f → List Nat × List Nat
  | .same _, _ => ([],[])
  | .down f, ctx => let p := forestCtxVals f ctx.2; (ctx.1.val :: p.1,p.2)
def forestCtxVals : (f : ForestFocus ns sub) → ForestCtx f → List Nat × List Nat
  | @ForestFocus.head _ ds _ _ ss _ f, ctx =>
    let p := nodeCtxVals f ctx.1
    (p.1,p.2 ++ portValues (forestPorts ss) (forestToPorts ss ctx.2))
  | @ForestFocus.tail _ _ _ n _ _ f, ctx =>
    let p := forestCtxVals f ctx.2
    (portValues (nodePorts n) (nodeToPorts n ctx.1) ++ p.1,p.2)
end

mutual
theorem node_focus_values :
  ∀ {d m} {n : Shape d} {sub : Shape m} (f : NodeFocus n sub)
    (ctx : NodeCtx f) (i : Fin m),
    portValues (nodePorts n) (nodeToPorts n (nodePlug f ctx i)) =
      (nodeCtxVals f ctx).1 ++ portValues (nodePorts sub) (nodeToPorts sub i) ++
      (nodeCtxVals f ctx).2
  | _, _, _, _, .same _, _, _ => by simp [nodePlug,nodeCtxVals]
  | _, _, _, _, @NodeFocus.down ds m loc ss sub f, ctx, i => by
    simp only [nodePlug,nodeToPorts,(canonicalCodec loc ds).inverse',nodePorts,
      portValues,nodeCtxVals,List.cons_append,forest_focus_values f ctx.2 i]
theorem forest_focus_values :
  ∀ {ds m} {ns : Shapes ds} {sub : Shape m} (f : ForestFocus ns sub)
    (ctx : ForestCtx f) (i : Fin m),
    portValues (forestPorts ns) (forestToPorts ns (forestPlug f ctx i)) =
      (forestCtxVals f ctx).1 ++ portValues (nodePorts sub) (nodeToPorts sub i) ++
      (forestCtxVals f ctx).2
  | _, _, _, _, .head f, ctx, i => by
    simp only [forestPlug,forestToPorts,forestPorts,values_concat,forestCtxVals,
      node_focus_values f ctx.1 i,List.append_assoc]
  | _, _, _, _, .tail f, ctx, i => by
    simp only [forestPlug,forestToPorts,forestPorts,values_concat,forestCtxVals,
      forest_focus_values f ctx.2 i,List.append_assoc]
end

mutual
def nodeCtxKeys : (f : NodeFocus n sub) → Address → List Address × List Address
  | .same _, _ => ([],[])
  | .down f, a => let p := forestCtxKeys f a 0; (a::p.1,p.2)
def forestCtxKeys : (f : ForestFocus ns sub) → Address → Nat → List Address × List Address
  | @ForestFocus.head _ _ _ _ ss _ f, a, k =>
    let p := nodeCtxKeys f (a++[k])
    (p.1,p.2 ++ forestAddresses ss a (k+1))
  | @ForestFocus.tail _ _ _ n _ _ f, a, k =>
    let p := forestCtxKeys f a (k+1)
    (nodeAddresses n (a++[k]) ++ p.1,p.2)
end

mutual
theorem node_focus_addresses :
  ∀ {d m} {n : Shape d} {sub : Shape m} (f : NodeFocus n sub) (a : Address),
    nodeAddresses n a = (nodeCtxKeys f a).1 ++ nodeAddresses sub (nodeFocusAddress f a) ++
      (nodeCtxKeys f a).2
  | _, _, _, _, .same _, _ => by simp [nodeFocusAddress,nodeCtxKeys]
  | _, _, _, _, .down f, a => by
    simp only [nodeAddresses,nodeCtxKeys,nodeFocusAddress,List.cons_append,forest_focus_addresses f a 0]
theorem forest_focus_addresses :
  ∀ {ds m} {ns : Shapes ds} {sub : Shape m} (f : ForestFocus ns sub) (a : Address) (k : Nat),
    forestAddresses ns a k = (forestCtxKeys f a k).1 ++ nodeAddresses sub (forestFocusAddress f a k) ++
      (forestCtxKeys f a k).2
  | _, _, _, _, .head f, a, k => by
    simp only [forestAddresses,forestCtxKeys,forestFocusAddress,List.append_assoc,node_focus_addresses f (a++[k])]
  | _, _, _, _, .tail f, a, k => by
    simp only [forestAddresses,forestCtxKeys,forestFocusAddress,List.append_assoc,forest_focus_addresses f a (k+1)]
end

mutual
theorem node_focus_contextLengths :
    ∀ {d m} {n : Shape d} {sub : Shape m} (f : NodeFocus n sub) (a : Address) (ctx : NodeCtx f),
      (nodeCtxVals f ctx).1.length = (nodeCtxKeys f a).1.length ∧
      (nodeCtxVals f ctx).2.length = (nodeCtxKeys f a).2.length
  | _, _, _, _, .same _, _, _ => ⟨rfl,rfl⟩
  | _, _, _, _, .down f, a, ctx => by
    obtain ⟨hl,hr⟩ := forest_focus_contextLengths f a 0 ctx.2
    exact ⟨by simp only [nodeCtxVals,nodeCtxKeys,List.length_cons,hl],hr⟩
theorem forest_focus_contextLengths :
    ∀ {ds m} {ns : Shapes ds} {sub : Shape m} (f : ForestFocus ns sub)
      (a : Address) (k : Nat) (ctx : ForestCtx f),
      (forestCtxVals f ctx).1.length = (forestCtxKeys f a k).1.length ∧
      (forestCtxVals f ctx).2.length = (forestCtxKeys f a k).2.length
  | _, _, _, _, @ForestFocus.head _ _ _ _ ss _ f, a, k, ctx => by
    obtain ⟨hl,hr⟩ := node_focus_contextLengths f (a++[k]) ctx.1
    refine ⟨hl,?_⟩
    simp only [forestCtxVals,forestCtxKeys,List.length_append,hr,length_portValues,
      forest_address_count ss]
  | _, _, _, _, @ForestFocus.tail _ _ _ n _ _ f, a, k, ctx => by
    obtain ⟨hl,hr⟩ := forest_focus_contextLengths f a (k+1) ctx.2
    refine ⟨?_,hr⟩
    simp only [forestCtxVals,forestCtxKeys,List.length_append,hl,length_portValues,
      node_address_count n]
end

#print axioms node_focus_values
#print axioms node_focus_addresses
end ArithmeticAssembly.Recursive
