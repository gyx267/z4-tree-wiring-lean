import ArithmeticResidue4TreeUpper
namespace ArithmeticAssembly.Recursive

def concatCoords : (as bs : List Nat) → Coords as → Coords bs → Coords (as ++ bs)
  | [], _, _, b => b
  | _::as, bs, a, b => (a.1, concatCoords as bs a.2 b)

def unconcatCoords : (as bs : List Nat) → Coords (as ++ bs) → Coords as × Coords bs
  | [], _, i => ((),i)
  | _::as, bs, i => let j := unconcatCoords as bs i.2; ((i.1,j.1),j.2)

theorem unconcat_concat (as bs : List Nat) (a : Coords as) (b : Coords bs) :
    unconcatCoords as bs (concatCoords as bs a b) = (a,b) := by
  induction as with
  | nil => cases a; rfl
  | cons _ _ ih =>
    cases a
    simp only [unconcatCoords,concatCoords,ih]

theorem concat_unconcat (as bs : List Nat) (i : Coords (as++bs)) :
    concatCoords as bs (unconcatCoords as bs i).1 (unconcatCoords as bs i).2 = i := by
  induction as with
  | nil => rfl
  | cons _ _ ih =>
    cases i
    simp only [unconcatCoords,concatCoords,ih]

mutual
def nodePorts : Shape d → List Nat
  | .mk l cs => l :: forestPorts cs
def forestPorts : Shapes ds → List Nat
  | .nil => []
  | .cons n ns => nodePorts n ++ forestPorts ns
end

mutual
def nodeToPorts : (s : Shape d) → Fin d → Coords (nodePorts s)
  | @Shape.mk ds l ns, i =>
    let c := canonicalCodec l ds
    let j := c.decode i
    (j.1, forestToPorts ns j.2)
def forestToPorts : (ss : Shapes ds) → Coords ds → Coords (forestPorts ss)
  | .nil, _ => ()
  | .cons n ns, i =>
    concatCoords (nodePorts n) (forestPorts ns) (nodeToPorts n i.1) (forestToPorts ns i.2)
end

mutual
def portsToNode : (s : Shape d) → Coords (nodePorts s) → Fin d
  | @Shape.mk ds l ns, i => (canonicalCodec l ds).encode (i.1,portsToForest ns i.2)
def portsToForest : (ss : Shapes ds) → Coords (forestPorts ss) → Coords ds
  | .nil, _ => ()
  | .cons n ns, i =>
    let j := unconcatCoords (nodePorts n) (forestPorts ns) i
    (portsToNode n j.1,portsToForest ns j.2)
end

mutual
theorem to_from_node : ∀ {d} (s : Shape d) (i : Fin d), portsToNode s (nodeToPorts s i) = i
  | _, @Shape.mk ds l ns, i => by
    simp only [portsToNode,nodeToPorts,to_from_forest]
    exact (canonicalCodec l ds).inverse i
theorem to_from_forest : ∀ {ds} (s : Shapes ds) (i : Coords ds), portsToForest s (forestToPorts s i) = i
  | _, .nil, i => by cases i; rfl
  | _, .cons n ns, i => by
    simp only [portsToForest,forestToPorts,unconcat_concat,to_from_node,to_from_forest]
    exact Prod.eta _
end

mutual
theorem from_to_node : ∀ {d} (s : Shape d) (i : Coords (nodePorts s)), nodeToPorts s (portsToNode s i) = i
  | _, @Shape.mk ds l ns, i => by
    simp only [portsToNode,nodeToPorts,(canonicalCodec l ds).inverse',from_to_forest]
    exact Prod.eta _
theorem from_to_forest : ∀ {ds} (s : Shapes ds) (i : Coords (forestPorts s)), forestToPorts s (portsToForest s i) = i
  | _, .nil, i => by cases i; rfl
  | _, .cons n ns, i => by
    simp only [portsToForest,forestToPorts,from_to_node,from_to_forest]
    exact concat_unconcat _ _ i
end

/-- Ordered labels for distinct physical vertices with their own dimensions.
Unlike bond coordinates, dimension zero causes no arbitrary fallback. -/
inductive PortLabels {V : Type} (dims : V → Nat) : List Nat → Type where
  | nil : PortLabels dims []
  | cons : (v : V) → PortLabels dims ds → PortLabels dims (dims v :: ds)

def PortLabels.keys {V : Type} {dims : V → Nat} : PortLabels dims ds → List V
  | .nil => []
  | .cons v l => v :: l.keys

def readPorts {V : Type} {dims : V → Nat} :
    (l : PortLabels dims ds) → (∀ v : {v // v ∈ l.keys}, Fin (dims v.1)) → Coords ds
  | .nil, _ => ()
  | .cons a l, f => (f ⟨a,List.mem_cons_self⟩,
       readPorts l (fun v => f ⟨v.1,List.mem_cons_of_mem _ v.2⟩))

def writePorts {V : Type} {dims : V → Nat} [DecidableEq V] :
    (l : PortLabels dims ds) → Coords ds → (∀ v : {v // v ∈ l.keys}, Fin (dims v.1))
  | .nil, _, ⟨_,p⟩ => False.elim (List.not_mem_nil p)
  | .cons a l, i, ⟨v,p⟩ =>
    if eq : v = a then eq.symm ▸ i.1 else
      writePorts l i.2 ⟨v,(List.mem_cons.mp p).resolve_left eq⟩

theorem write_read_ports {V : Type} {dims : V → Nat} [DecidableEq V]
    (l : PortLabels dims ds) (f : ∀ v : {v // v ∈ l.keys}, Fin (dims v.1)) :
    writePorts l (readPorts l f) = f := by
  induction l with
  | nil => funext v; exact False.elim (List.not_mem_nil v.2)
  | cons a l ih =>
    funext v
    obtain ⟨v,p⟩ := v
    by_cases h : v = a
    · subst v; simp [readPorts,writePorts]
    · simp only [readPorts,writePorts,h,dif_neg]
      exact congrFun (ih _) ⟨v,(List.mem_cons.mp p).resolve_left h⟩

theorem read_write_ports {V : Type} {dims : V → Nat} [DecidableEq V]
    (l : PortLabels dims ds) (hn : l.keys.Nodup) (i : Coords ds) :
    readPorts l (writePorts l i) = i := by
  induction l with
  | nil => cases i; rfl
  | cons a l ih =>
    have hn' : a ∉ l.keys ∧ l.keys.Nodup := List.nodup_cons.mp hn
    change (writePorts (.cons a l) i ⟨a,List.mem_cons_self⟩,
      readPorts l (fun v => writePorts (.cons a l) i ⟨v.1,List.mem_cons_of_mem _ v.2⟩)) = i
    have h : (fun v : {v // v ∈ l.keys} =>
        writePorts (.cons a l) i ⟨v.1,List.mem_cons_of_mem _ v.2⟩) =
        writePorts l i.2 := by
      funext v
      have ne : v.1 ≠ a := fun hv => hn'.1 (hv ▸ v.2)
      simp [writePorts,ne]
    rw [h,ih hn'.2]
    simp only [writePorts,dif_pos rfl]
    exact Prod.eta _

/-- A flat dependent vertex configuration is a bijective presentation of the
subtree's original hierarchical physical index. -/
theorem physical_ports_roundtrip {V : Type} {dims : V → Nat} [DecidableEq V]
    (s : Shape d) (l : PortLabels dims (nodePorts s)) (hn : l.keys.Nodup) :
    (∀ i, portsToNode s (readPorts l (writePorts l (nodeToPorts s i))) = i) ∧
    (∀ f, writePorts l (nodeToPorts s (portsToNode s (readPorts l f))) = f) := by
  constructor
  · intro i; rw [read_write_ports l hn,to_from_node]
  · intro f; rw [from_to_node,write_read_ports]

#print axioms physical_ports_roundtrip
end ArithmeticAssembly.Recursive
