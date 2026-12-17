import ArithmeticTreeCoordinates
import ArithmeticLinearMatrix
import ArithmeticResidue4Smith

namespace ArithmeticAssembly.Recursive
open ArithmeticWire (Residue4 Vec Preserves Span HasSmallSpan vecOps residue4Ops)

def treeZ4Ops : Ops Residue4 := ⟨0, (·+·), (·*·)⟩
def treeZ4Neg (x : Residue4) : Residue4 := 0-x
theorem treeZ4Laws : CommLaws treeZ4Ops where
  zero_add := by decide
  add_zero := by decide
  add_assoc := by decide
  add_comm := by decide
  mul_zero := by decide
  zero_mul := by decide
  left_distrib := by decide
  right_distrib := by decide
  mul_assoc := by decide
  mul_comm := by decide

def treeZ4Unit : UnitOps Residue4 treeZ4Ops := ⟨1, by decide⟩
theorem treeZ4Ops_eq : scalarWire treeZ4Ops treeZ4Neg = residue4Ops := rfl

def enumCoords : (ds : List Nat) → List (Coords ds)
  | [] => [()]
  | d::ds => (List.ofFn (fun i : Fin d => i)).flatMap (fun i => (enumCoords ds).map fun is => (i,is))

theorem mem_enumCoords (ds : List Nat) : ∀ i, i ∈ enumCoords ds := by
  induction ds with
  | nil => intro i; cases i; simp [enumCoords]
  | cons d ds ih =>
    intro i
    refine List.mem_flatMap.mpr ⟨i.1, ?_, ?_⟩
    · exact List.mem_ofFn.mpr ⟨i.1,rfl⟩
    · exact List.mem_map.mpr ⟨i.2,ih _,Prod.eta _⟩

mutual
inductive Shape : Nat → Type where
  | mk : (loc : Nat) → Shapes ds → Shape (productDimension (loc::ds))
inductive Shapes : List Nat → Type where
  | nil : Shapes []
  | cons : Shape d → Shapes ds → Shapes (d::ds)
end

def headFibers {d ds} (xs : List (Coords (d::ds) → Residue4)) :
    List (Fin d → Residue4) :=
  xs.flatMap (fun x => (enumCoords ds).map (fun is i => x (i,is)))
def tailFibers {d ds} (xs : List (Coords (d::ds) → Residue4)) :
    List (Coords ds → Residue4) :=
  xs.flatMap (fun x => List.ofFn (fun i : Fin d => fun is => x (i,is)))

def nodeSlices {d loc ds} (c : Codec d loc ds) (xs : List (Fin d → Residue4)) :
    List (Coords ds → Residue4) :=
  xs.flatMap (fun x => List.ofFn (fun l : Fin loc => fun is => x (c.encode (l,is))))

theorem mem_head {d ds} (xs : List (Coords (d::ds) → Residue4)) {x : Coords (d::ds) → Residue4}
    (hx : x ∈ xs) (is : Coords ds) : (fun i => x (i,is)) ∈ headFibers xs :=
  List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨is,mem_enumCoords _ _,rfl⟩⟩
theorem mem_tail {d ds} (xs : List (Coords (d::ds) → Residue4)) {x : Coords (d::ds) → Residue4}
    (hx : x ∈ xs) (i : Fin d) : (fun is => x (i,is)) ∈ tailFibers xs :=
  List.mem_flatMap.mpr ⟨x,hx,List.mem_ofFn.mpr ⟨i,rfl⟩⟩
theorem mem_slice {d loc ds} (c : Codec d loc ds) (xs : List (Fin d → Residue4))
    {x : Fin d → Residue4} (hx : x ∈ xs) (l : Fin loc) :
    (fun is => x (c.encode (l,is))) ∈ nodeSlices c xs :=
  List.mem_flatMap.mpr ⟨x,hx,List.mem_ofFn.mpr ⟨l,rfl⟩⟩

mutual
def NodeOptimal : {d w : Nat} → Node Residue4 d w → List (Fin d → Residue4) → Prop
  | d, w, .mk c _ _ children, xs =>
      (∀ k, HasSmallSpan (vecOps residue4Ops d) k (xs.map (asVec d)) ↔ w ≤ k) ∧
      ForestOptimal children (nodeSlices c xs)
def ForestOptimal : {ds ws : List Nat} → Forest Residue4 ds ws → List (Coords ds → Residue4) → Prop
  | _, _, .nil, _ => True
  | _, _, .cons n ns, xs => NodeOptimal n (headFibers xs) ∧ ForestOptimal ns (tailFibers xs)
end

mutual
theorem z4_optimal_node :
    ∀ {d}, (s : Shape d) → (xs : List (Fin d → Residue4)) →
    ∃ w, ∃ n : Node Residue4 d w, NodeSplit treeZ4Ops n ∧
      (∀ x ∈ xs, NodeImages treeZ4Ops n x) ∧ NodeOptimal n xs
  | _, @Shape.mk ds l ss, xs => by
    let c := canonicalCodec l ds
    obtain ⟨r,_,e,p,he,hp,round,spanrec,minimal⟩ :=
      ArithmeticWire.residue4_optimal_free_split _ (xs.map (asVec _))
    rw [← treeZ4Ops_eq] at he hp
    obtain ⟨E,P,split,img⟩ := matrices_of_splits treeZ4Laws treeZ4Unit e p he hp round
    obtain ⟨ws,kids,hsp,him,hopt⟩ := z4_optimal_forest ss (nodeSlices c xs)
    refine ⟨r,.mk c E P kids,⟨split,hsp⟩,?_,⟨minimal,hopt⟩⟩
    intro x hx
    exact ⟨img x (spanrec _ (.gen (List.mem_map.mpr ⟨x,hx,rfl⟩))),
      fun l => him _ (mem_slice c xs hx l)⟩
theorem z4_optimal_forest :
    ∀ {ds}, (ss : Shapes ds) → (xs : List (Coords ds → Residue4)) →
    ∃ ws, ∃ ns : Forest Residue4 ds ws, ForestSplit treeZ4Ops ns ∧
      (∀ x ∈ xs, ForestImages treeZ4Ops ns x) ∧ ForestOptimal ns xs
  | _, .nil, _ => ⟨[],.nil,trivial,fun _ _ => trivial,trivial⟩
  | _, .cons s ss, xs => by
    obtain ⟨r,n,h1,hi1,hm1⟩ := z4_optimal_node s (headFibers xs)
    obtain ⟨rs,ns,h2,hi2,hm2⟩ := z4_optimal_forest ss (tailFibers xs)
    refine ⟨r::rs,.cons n ns,⟨h1,h2⟩,?_,⟨hm1,hm2⟩⟩
    intro x hx
    exact ⟨fun is => hi1 _ (mem_head xs hx is),fun i => hi2 _ (mem_tail xs hx i)⟩
end

/-- Every finite rooted tree over Z/4 admits its literal upper assembly at the
minimum generator count on each actual cut. Here width zero is allowed;
positive-width conventions need explicit padding. -/
theorem z4_finite_rooted_tree_optimal_width_upper {loc : Nat} {ds : List Nat}
    (ss : Shapes ds) (T : Fin loc → Coords ds → Residue4) :
    ∃ ws, ∃ ns : Forest Residue4 ds ws,
      ForestOptimal ns (List.ofFn T) ∧
      ∀ l i, sumCoords treeZ4Ops ws (fun ks => treeZ4Ops.mul
        (leafProduct treeZ4Unit (evalForest treeZ4Ops (buildForest treeZ4Ops ns)) i ks)
        (act treeZ4Ops (retractions ns) (T l) ks)) = T l i := by
  obtain ⟨ws, ns, hs, hi, hm⟩ := z4_optimal_forest ss (List.ofFn T)
  exact ⟨ws,ns,hm,finite_rooted_tree_wire_upper treeZ4Laws treeZ4Unit ns hs T
    (fun l => hi _ (List.mem_ofFn.mpr ⟨l,rfl⟩))⟩

#print axioms z4_optimal_node
#print axioms z4_finite_rooted_tree_optimal_width_upper
end ArithmeticAssembly.Recursive
