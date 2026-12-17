import ArithmeticUniformRegistration
namespace ArithmeticAssembly.Recursive
open AddressTree (Address)
open ArithmeticWire (Residue4 residue4Ops localProduct incidentEnv registryEntry)
local notation "wo" => residue4Ops

def directEnds (e : Address) : Address × Address := (e.dropLast,e)

theorem env_port_local : ∀ {ds ws} (hs : Wires Residue4 ds ws) (a k) (p q : Address → Nat),
    (∀ v ∈ immediateWires hs a k, p v = q v) → envPortCoords hs a k p = envPortCoords hs a k q
  | _, _, .nil, _, _, _, _, _ => rfl
  | _, _, .cons _ hs, a, k, p, q, h => by
    have ht := env_port_local hs a (k+1) p q (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hh := h (a++[k]) List.mem_cons_self
    simp [envPortCoords,ht,hh]

theorem incident_own (a : Address) (env : Address → Nat) :
    incidentEnv directEnds a env a = env a := by
  simp [incidentEnv,ArithmeticWire.incident,directEnds]

theorem incident_child (a : Address) (j : Nat) (env : Address → Nat) :
    incidentEnv directEnds a env (a++[j]) = env (a++[j]) := by
  simp [incidentEnv,ArithmeticWire.incident,directEnds,dropLast_edge]

theorem immediate_has_index : ∀ {ds ws} (hs : Wires Residue4 ds ws) (a : Address) (k : Nat) (v : Address),
    v ∈ immediateWires hs a k → ∃ j, v = a++[j]
  | _, _, .nil, _, _, _, h => False.elim (List.not_mem_nil h)
  | _, _, .cons _ hs, a, k, v, h => by
    rcases List.mem_cons.mp h with h|h
    · exact ⟨k,h⟩
    · exact immediate_has_index hs a (k+1) v h

theorem incident_child_ports :
    ∀ {ds ws} (hs : Wires Residue4 ds ws) (a k) (env : Address → Nat),
      envPortCoords hs a k (incidentEnv directEnds a env) = envPortCoords hs a k env := by
  intro ds ws hs a k env
  apply env_port_local
  intro v hv
  obtain ⟨j,rfl⟩ := immediate_has_index hs a k v hv
  exact incident_child a j env

theorem parent_coefficient_incident {loc ds ws} (hs : Wires Residue4 ds ws) (a : Address)
    (G : Fin loc → Coords ws → Residue4) (p : Nat) (env : Address → Nat) :
    parentCoefficient hs a G p (incidentEnv directEnds a env) = parentCoefficient hs a G p env := by
  simp only [parentCoefficient,incident_child_ports]

theorem node_coefficient_incident {loc w ds ws} (hs : Wires Residue4 ds ws) (a : Address)
    (G : Fin loc → Fin w → Coords ws → Residue4) (p : Nat) (env : Address → Nat) :
    nodeCoefficient hs a G p (incidentEnv directEnds a env) = nodeCoefficient hs a G p env := by
  simp only [nodeCoefficient,incident_child_ports,incident_own]

mutual
theorem static_node_incident :
    ∀ {d w} (h : Wire Residue4 d w) a (x : Address × StaticCoeff),
      x ∈ staticNode h a → ∀ p env, x.2 p (incidentEnv directEnds x.1 env) = x.2 p env
  | _, _, .mk _ G hs, a, x, hx, p, env => by
    rcases List.mem_cons.mp hx with rfl|hm
    · exact node_coefficient_incident hs a G p env
    · exact static_forest_incident hs a 0 x hm p env
theorem static_forest_incident :
    ∀ {ds ws} (hs : Wires Residue4 ds ws) a k (x : Address × StaticCoeff),
      x ∈ staticForest hs a k → ∀ p env, x.2 p (incidentEnv directEnds x.1 env) = x.2 p env
  | _, _, .nil, _, _, _, hx, _, _ => False.elim (List.not_mem_nil hx)
  | _, _, .cons h hs, a, k, x, hx, p, env => by
    rcases List.mem_append.mp hx with hl|hr
    · exact static_node_incident h (a++[k]) x hl p env
    · exact static_forest_incident hs a (k+1) x hr p env
end

def staticLookup : List (Address × StaticCoeff) → Address → StaticCoeff
  | [], _ => fun _ _ => 0
  | (v,c)::xs, a => if v = a then c else staticLookup xs a

theorem static_lookup_exact (xs : List (Address × StaticCoeff)) (hn : (xs.map Prod.fst).Nodup)
    (x : Address × StaticCoeff) (h : x ∈ xs) : staticLookup xs x.1 = x.2 := by
  induction xs with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons y ys ih =>
    obtain ⟨a,c⟩ := y
    rcases List.mem_cons.mp h with rfl|h
    · simp [staticLookup]
    · have nn : a ∉ ys.map Prod.fst ∧ (ys.map Prod.fst).Nodup := List.nodup_cons.mp hn
      have ne : a ≠ x.1 := fun he => nn.1 (he.symm ▸ List.mem_map_of_mem h)
      simp only [staticLookup,ne,if_false,ih nn.2 h]

def staticRoot {loc ds ws} (hs : Wires Residue4 ds ws) (G : Fin loc → Coords ws → Residue4) :
    List (Address × StaticCoeff) :=
  ([],parentCoefficient hs [] G) :: staticForest hs [] 0

theorem static_root_keys {loc ds ws} (hs : Wires Residue4 ds ws) (G : Fin loc → Coords ws → Residue4) :
    (staticRoot hs G).map Prod.fst = [] :: forestSupport hs [] 0 := by
  simp only [staticRoot,List.map_cons,forestSupport,static_forest_keys]

theorem localProduct_map_exact {A B : Type} (p : A → B) (f : B → Residue4) (xs : List A) :
    localProduct wo 1 f (xs.map p) = localProduct wo 1 (fun a => f (p a)) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons,localProduct,ih]

theorem eval_static_registry {loc ds ws}
    (shape : Shape d) (hs : Wires Residue4 ds ws) (G : Fin loc → Coords ws → Residue4)
    (phys : ∀ v, Fin (addressDimensions shape v)) (env : Address → Nat)
    (keys : (staticRoot hs G).map Prod.fst = (canonicalAddressTree shape).vertices) :
    ArithmeticWire.localProduct wo 1
      (fun v => staticLookup (staticRoot hs G) v (phys v).val (incidentEnv directEnds v env))
      (canonicalAddressTree shape).vertices =
    evalStatic (staticRoot hs G) (fun v => (phys v).val) env := by
  have hn := keys.symm ▸ (canonicalAddressTree shape).nodup
  rw [← keys]
  rw [localProduct_map_exact]
  unfold evalStatic
  apply ArithmeticWire.localProduct_congr
  intro x hx
  rw [static_lookup_exact _ hn x hx]
  rcases List.mem_cons.mp hx with rfl|hm
  · exact parent_coefficient_incident hs [] G _ env
  · exact static_forest_incident hs [] 0 x hm _ env

#print axioms eval_static_registry
end ArithmeticAssembly.Recursive
