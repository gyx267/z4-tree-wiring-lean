import ArithmeticStar
namespace ArithmeticAssembly
namespace Recursive

/-- A bijective finite encoding, not a hypothesis about a contraction. -/
structure Codec (d loc : Nat) (ds : List Nat) where
  decode : Fin d → Fin loc × Coords ds
  encode : Fin loc × Coords ds → Fin d
  inverse : ∀ i, encode (decode i) = i
  inverse' : ∀ i, decode (encode i) = i

mutual
inductive Node (R : Type) : Nat → Nat → Type where
  | mk : Codec d loc ds → Mat R d w → Mat R w d → Forest R ds ws → Node R d w
inductive Forest (R : Type) : List Nat → List Nat → Type where
  | nil : Forest R [] []
  | cons : Node R d w → Forest R ds ws → Forest R (d::ds) (w::ws)
end

/- A network contains only local tensors and recursive child networks. -/
mutual
inductive Wire (R : Type) : Nat → Nat → Type where
  | mk : Codec d loc ds → (Fin loc → Fin w → Coords ws → R) →
      Wires R ds ws → Wire R d w
inductive Wires (R : Type) : List Nat → List Nat → Type where
  | nil : Wires R [] []
  | cons : Wire R d w → Wires R ds ws → Wires R (d::ds) (w::ws)
end

mutual
def buildNode {R : Type} (o : Ops R) : Node R d w → Wire R d w
  | .mk c E _ kids => .mk c
      (fun l w => act o (retractions kids) (fun is => E (c.encode (l,is)) w))
      (buildForest o kids)
def buildForest {R : Type} (o : Ops R) : Forest R ds ws → Wires R ds ws
  | .nil => .nil
  | .cons n ns => .cons (buildNode o n) (buildForest o ns)
def retractions {R : Type} : Forest R ds ws → Family R ws ds
  | .nil => .nil
  | .cons (.mk _ _ P _) ns => .cons P (retractions ns)
end

mutual
def evalNode {R : Type} (o : Ops R) : Wire R d w → Mat R d w
  | .mk c G ns => fun i j =>
      act o (evalForest o ns) (G (c.decode i).1 j) (c.decode i).2
def evalForest {R : Type} (o : Ops R) : Wires R ds ws → Family R ds ws
  | .nil => .nil
  | .cons n ns => .cons (evalNode o n) (evalForest o ns)
end

/- Each inclusion is a split injection; entirely local certificate data. -/
mutual
def NodeSplit {R : Type} (o : Ops R) : Node R d w → Prop
  | .mk _ E P kids =>
      (∀ x, matvec o P (matvec o E x) = x) ∧ ForestSplit o kids
def ForestSplit {R : Type} (o : Ops R) : Forest R ds ws → Prop
  | .nil => True
  | .cons n ns => NodeSplit o n ∧ ForestSplit o ns
end

/- At each node and descendant these are fibers of the original input.
The recursion merely fixes outside physical indices; it never tests chosen
inclusion columns for compatibility or assumes a network. -/
mutual
def NodeImages {R : Type} (o : Ops R) : Node R d w → (Fin d → R) → Prop
  | .mk c E _ kids, x =>
      (∃ a, x = matvec o E a) ∧
        (∀ l, ForestImages o kids (fun is => x (c.encode (l,is))))
def ForestImages {R : Type} (o : Ops R) : Forest R ds ws → (Coords ds → R) → Prop
  | .nil, _ => True
  | .cons n ns, x =>
      (∀ is, NodeImages o n (fun i => x (i,is))) ∧
        (∀ i, ForestImages o ns (fun is => x (i,is)))
end

def retraction {R : Type} : Node R d w → Mat R w d
  | .mk _ _ P _ => P

mutual
theorem evalNode_reconstruct {R : Type} {o : Ops R} (h : CommLaws o) :
    ∀ {d w}, (n : Node R d w) →
      NodeSplit o n → ∀ x, NodeImages o n x →
      matvec o (evalNode o (buildNode o n)) (matvec o (retraction n) x) = x
  | _, _, .mk c E Q kids, hs, x, hi => by
    obtain ⟨a,ha⟩ := hi.1
    have back : matvec o Q x = a := by rw [ha]; exact hs.1 a
    funext i
    simp only [matvec, evalNode, buildNode]
    change sum o _ (fun j =>
      o.mul (act o (evalForest o (buildForest o kids))
        (act o (retractions kids) (fun is => E (c.encode ((c.decode i).1,is)) j))
        (c.decode i).2) ((matvec o Q x) j)) = x i
    rw [back]
    have push (l : Fin _) (is : Coords _) :
        (sum o _ fun j => o.mul
          (act o (evalForest o (buildForest o kids))
            (act o (retractions kids) (fun ks => E (c.encode (l,ks)) j)) is) (a j)) =
        act o (compose o (evalForest o (buildForest o kids)) (retractions kids))
          (fun ks => x (c.encode (l,ks))) is := by
      rw [← act_compose h]
      simp only [ha, matvec, h.mul_comm _ (a _)]
      have pull : (fun ps => act o (retractions kids)
          (fun ks => sum o _ (fun j => o.mul (a j) (E (c.encode (l,ks)) j))) ps) =
          (fun ps => sum o _ (fun j => act o (retractions kids)
            (fun ks => o.mul (a j) (E (c.encode (l,ks)) j)) ps)) := by
        funext ps
        exact act_sum h.toLaws _ _ _ ps
      change _ = act o (evalForest o (buildForest o kids)) (fun ps => _ ) is
      rw [pull, act_sum h.toLaws]
      congr 1
      funext j
      have scale : act o (retractions kids)
          (fun ks => o.mul (a j) (E (c.encode (l,ks)) j)) =
          (fun ps => o.mul (a j)
            (act o (retractions kids) (fun ks => E (c.encode (l,ks)) j) ps)) :=
        funext (act_scale h _ _ _)
      rw [scale, act_scale h]
    rw [push]
    rw [act_fixes _ _ (evalForest_fixes h kids hs.2 _ (hi.2 _))]
    exact congrArg x (c.inverse i)
theorem evalForest_fixes {R : Type} {o : Ops R} (h : CommLaws o) :
    ∀ {ds ws}, (ns : Forest R ds ws) → ForestSplit o ns →
      ∀ x, ForestImages o ns x →
      Fixes o (compose o (evalForest o (buildForest o ns)) (retractions ns)) x
  | _, _, .nil, _, _, _ => trivial
  | _, _, .cons (.mk c E P kids) ns, hs, x, hi => by
    refine ⟨?_,?_⟩
    · intro i is
      change matvec o (matmul o (evalNode o (buildNode o (.mk c E P kids))) P)
        (fun j => x (j,is)) i = x (i,is)
      rw [matvec_mul h.toLaws]
      exact congrFun (evalNode_reconstruct h (.mk c E P kids) hs.1 _ (hi.1 is)) i
    · intro i
      exact evalForest_fixes h ns hs.2 _ (hi.2 i)
end

/-- The root has no parent bond. One local tensor at each vertex reconstructs
the input tensor across any finite-depth, finite-branching typed rooted tree. -/
theorem finite_rooted_tree_upper {R : Type} {o : Ops R} (h : CommLaws o)
    (ns : Forest R ds ws) (hs : ForestSplit o ns)
    (T : Fin loc → Coords ds → R) (hi : ∀ l, ForestImages o ns (T l)) :
    ∃ (G : Fin loc → Coords ws → R) (H : Wires R ds ws), ∀ l i,
      act o (evalForest o H) (G l) i = T l i := by
  refine ⟨fun l => act o (retractions ns) (T l), buildForest o ns, ?_⟩
  intro l i
  rw [act_compose h]
  exact act_fixes _ _ (evalForest_fixes h ns hs (T l) (hi l)) i

/-- The local input from the child subtrees is exactly the finite wire sum. -/
theorem evalNode_wire_sum {R : Type} {o : Ops R} (h : Laws o) (u : UnitOps R o)
    (c : Codec d loc ds) (G : Fin loc → Fin w → Coords ws → R)
    (children : Wires R ds ws) (i : Fin d) (k : Fin w) :
    evalNode o (.mk c G children) i k =
      sumCoords o ws (fun js => o.mul
        (leafProduct u (evalForest o children) (c.decode i).2 js)
        (G (c.decode i).1 k js)) :=
  act_eq_wire_sum h u (evalForest o children) (G (c.decode i).1 k) (c.decode i).2

/-- Explicit witness on the very same rooted-tree shape as the cut data. -/
theorem finite_rooted_tree_wire_upper {R : Type} {o : Ops R}
    (h : CommLaws o) (u : UnitOps R o)
    (ns : Forest R ds ws) (hs : ForestSplit o ns)
    (T : Fin loc → Coords ds → R) (hi : ∀ l, ForestImages o ns (T l)) :
    ∀ l i, sumCoords o ws (fun ks => o.mul
      (leafProduct u (evalForest o (buildForest o ns)) i ks)
      (act o (retractions ns) (T l) ks)) = T l i := by
  intro l i
  rw [← act_eq_wire_sum h.toLaws u, act_compose h]
  exact act_fixes _ _ (evalForest_fixes h ns hs (T l) (hi l)) i

#print axioms evalNode_wire_sum
#print axioms finite_rooted_tree_upper
#print axioms finite_rooted_tree_wire_upper
end Recursive
end ArithmeticAssembly
