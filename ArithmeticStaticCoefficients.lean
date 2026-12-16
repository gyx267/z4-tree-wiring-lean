import ArithmeticRoutedZ4Optimum
namespace ArithmeticAssembly.Recursive
open AddressTree (Address)
open ArithmeticWire (Residue4 residue4Ops)
local notation "ao" => treeZ4Ops
local notation "wo" => residue4Ops

def immediateWires : Wires Residue4 ds ws → Address → Nat → List Address
  | .nil, _, _ => []
  | .cons _ hs, a, k => (a++[k]) :: immediateWires hs a (k+1)

def envPortCoords : (hs : Wires Residue4 ds ws) → Address → Nat →
    (Address → Nat) → Option (Coords ws)
  | .nil, _, _, _ => some ()
  | @Wires.cons _ d w ds ws _ hs, a, k, env =>
    if h : 0 < w then
      (envPortCoords hs a (k+1) env).map (fun p => (⟨env (a++[k]) % w,Nat.mod_lt _ h⟩,p))
    else none

abbrev StaticCoeff := Nat → (Address → Nat) → Residue4

def parentCoefficient {loc : Nat} {ds ws : List Nat}
    (hs : Wires Residue4 ds ws) (a : Address) (G : Fin loc → Coords ws → Residue4) : StaticCoeff :=
  fun phys env => if h : 0 < loc then
    match envPortCoords hs a 0 env with
    | some js => G ⟨phys % loc,Nat.mod_lt _ h⟩ js
    | none => 0
  else 0

def nodeCoefficient {loc w : Nat} {ds ws : List Nat}
    (hs : Wires Residue4 ds ws) (a : Address)
    (G : Fin loc → Fin w → Coords ws → Residue4) : StaticCoeff :=
  fun phys env => if hl : 0 < loc then
    if hw : 0 < w then
      match envPortCoords hs a 0 env with
      | some js => G ⟨phys % loc,Nat.mod_lt _ hl⟩ ⟨env a % w,Nat.mod_lt _ hw⟩ js
      | none => 0
    else 0
  else 0

mutual
def staticNode : Wire Residue4 d w → Address → List (Address × StaticCoeff)
  | .mk _ G hs, a => (a,nodeCoefficient hs a G)::staticForest hs a 0
def staticForest : Wires Residue4 ds ws → Address → Nat → List (Address × StaticCoeff)
  | .nil, _, _ => []
  | .cons h hs, a, k => staticNode h (a++[k]) ++ staticForest hs a (k+1)
end

mutual
def wirePhysicalNode : Wire Residue4 d w → Address → Fin d → List (Address × Nat)
  | .mk c _ hs, a, i => (a,(c.decode i).1.val) :: wirePhysicalForest hs a 0 (c.decode i).2
def wirePhysicalForest : Wires Residue4 ds ws → Address → Nat → Coords ds → List (Address × Nat)
  | .nil, _, _, _ => []
  | .cons h hs, a, k, i =>
    wirePhysicalNode h (a++[k]) i.1 ++ wirePhysicalForest hs a (k+1) i.2
end

mutual
theorem static_node_keys : ∀ {d w} (h : Wire Residue4 d w) (a),
    (staticNode h a).map Prod.fst = (catalogNode h a).map Prod.fst
  | _, _, .mk _ _ hs, a => by simp only [staticNode,catalogNode,List.map_cons,static_forest_keys hs]
theorem static_forest_keys : ∀ {ds ws} (hs : Wires Residue4 ds ws) (a k),
    (staticForest hs a k).map Prod.fst = (catalogForest hs a k).map Prod.fst
  | _, _, .nil, _, _ => rfl
  | _, _, .cons h hs, a, k => by
    simp only [staticForest,catalogForest,List.map_append,static_node_keys h,static_forest_keys hs]
end

mutual
theorem physical_node_keys : ∀ {d w} (h : Wire Residue4 d w) (a) (i),
    (wirePhysicalNode h a i).map Prod.fst = (catalogNode h a).map Prod.fst
  | _, _, .mk _ _ hs, a, i => by
    simp only [wirePhysicalNode,catalogNode,List.map_cons,physical_forest_keys hs]
theorem physical_forest_keys : ∀ {ds ws} (hs : Wires Residue4 ds ws) (a k) (i),
    (wirePhysicalForest hs a k i).map Prod.fst = (catalogForest hs a k).map Prod.fst
  | _, _, .nil, _, _, _ => rfl
  | _, _, .cons h hs, a, k, i => by
    simp only [wirePhysicalForest,catalogForest,List.map_append,physical_node_keys h,physical_forest_keys hs]
end

mutual
theorem physical_node_values :
    ∀ {d w v} {n : Node Residue4 d w} {h : Wire Residue4 d v} {s : Shape d},
      SameNode n h → OnShape s n → ∀ a i,
      (wirePhysicalNode h a i).map Prod.snd = portValues (nodePorts s) (nodeToPorts s i)
  | _, _, _, _, _, _, .mk _ same, .mk shape, a, i => by
    simp only [wirePhysicalNode,nodeToPorts,nodePorts,portValues,List.map_cons,
      physical_forest_values same shape]
theorem physical_forest_values :
    ∀ {ds ws vs} {ns : Forest Residue4 ds ws} {hs : Wires Residue4 ds vs} {s : Shapes ds},
      SameForest ns hs → OnShapes s ns → ∀ a k i,
      (wirePhysicalForest hs a k i).map Prod.snd = portValues (forestPorts s) (forestToPorts s i)
  | _, _, _, _, _, _, .nil, .nil, _, _, _ => rfl
  | _, _, _, _, _, _, .cons n ns, .cons s ss, a, k, i => by
    simp only [wirePhysicalForest,forestToPorts,forestPorts,List.map_append,values_concat,
      physical_node_values n s,physical_forest_values ns ss]
end

theorem env_immediate_coords {dim : Address → Nat} :
    ∀ {ds ws} (hs : Wires Residue4 ds ws) (a k) (ls : WireLabels dim ws),
      ls.keys = immediateWires hs a k → ∀ env,
      envPortCoords hs a k env = some (ls.coords env)
  | _, _, .nil, _, _, ls, _, _ => by cases ls; rfl
  | _, _, .cons h hs, a, k, ls, he, env => by
    cases ls with
    | cons q hq ls =>
      obtain ⟨hqk,hl⟩ := List.cons.inj he
      subst q
      simp only [envPortCoords,hq,dif_pos,env_immediate_coords hs a (k+1) ls hl env,
        Option.map_some,WireLabels.coords]
      rfl

def evalStatic (terms : List (Address × StaticCoeff)) (phys env : Address → Nat) : Residue4 :=
  ArithmeticWire.localProduct wo 1 (fun p => p.2 (phys p.1) env) terms

theorem eval_static_append (a b : List (Address × StaticCoeff)) (phys env : Address → Nat) :
    evalStatic (a++b) phys env = treeZ4Ops.mul (evalStatic a phys env) (evalStatic b phys env) :=
  ArithmeticWire.localProduct_append z4CutProduct _ _ _

def WirePhysMatches (phys : Address → Nat) (keys : List (Address × Nat)) : Prop :=
  ∀ v j, (v,j) ∈ keys → phys v = j

theorem phys_matches_append {a b : List (Address × Nat)} {phys : Address → Nat}
    (h : WirePhysMatches phys (a++b)) : WirePhysMatches phys a ∧ WirePhysMatches phys b :=
  ⟨fun v i h' => h v i (List.mem_append.mpr (Or.inl h')),
   fun v i h' => h v i (List.mem_append.mpr (Or.inr h'))⟩

#print axioms env_immediate_coords
end ArithmeticAssembly.Recursive
