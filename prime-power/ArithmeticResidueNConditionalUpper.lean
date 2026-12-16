import ArithmeticResidue4PositiveTree
import ArithmeticResidueNBezout
namespace ArithmeticAssembly.Recursive
open ArithmeticWire (Vec Preserves Span HasSmallSpan vecOps residueNOps residueNCutScalar residueNCutProduct)

def residueNTreeOps (n : Nat) : Ops (Fin (n+1)) := ⟨0, (·+·), (·*·)⟩
def residueNTreeNeg {n : Nat} (x : Fin (n+1)) : Fin (n+1) := 0-x

theorem residueNTreeLaws (n : Nat) : CommLaws (residueNTreeOps n) where
  zero_add := Fin.zero_add
  add_zero := Fin.add_zero
  add_assoc := (residueNCutScalar n).addAssoc
  add_comm := (residueNCutScalar n).addComm
  mul_zero := Fin.mul_zero
  zero_mul := Fin.zero_mul
  left_distrib := (residueNCutScalar n).distribR
  right_distrib := (residueNCutScalar n).distribL
  mul_assoc := Fin.mul_assoc
  mul_comm := Fin.mul_comm

def residueNTreeUnit (n : Nat) : UnitOps (Fin (n+1)) (residueNTreeOps n) :=
  ⟨1,Fin.one_mul⟩

theorem residueNTreeOps_eq (n : Nat) :
    scalarWire (residueNTreeOps n) residueNTreeNeg = residueNOps n := rfl

/-- Cutwise algebraic property needed by the constructive upper bound. -/
def ResidueNFreeSplit (n : Nat) : Prop := ∀ (d : Nat) (xs : List (Vec (Fin (n+1)) d)),
    ∃ r ≤ d, ∃ (e : Vec (Fin (n+1)) r → Vec (Fin (n+1)) d)
      (p : Vec (Fin (n+1)) d → Vec (Fin (n+1)) r),
      Preserves (vecOps (residueNOps n) r) (vecOps (residueNOps n) d) e ∧
      Preserves (vecOps (residueNOps n) d) (vecOps (residueNOps n) r) p ∧
      (∀ x, p (e x) = x) ∧
      (∀ x, Span (vecOps (residueNOps n) d) xs x → e (p x) = x) ∧
      (∀ k, HasSmallSpan (vecOps (residueNOps n) d) k xs ↔ r ≤ k)

theorem residueN_width_one_zero_split (n : Nat) {d : Nat} (hd : 0 < d) :
    ∃ (E : Mat (Fin (n+1)) d 1) (P : Mat (Fin (n+1)) 1 d),
      (∀ a, matvec (residueNTreeOps n) P (matvec (residueNTreeOps n) E a) = a) ∧
      (∃ a, (fun _ => (residueNTreeOps n).zero) = matvec (residueNTreeOps n) E a) := by
  let i0 : Fin d := ⟨0,hd⟩
  let E : Mat (Fin (n+1)) d 1 := fun i _ => basis (residueNTreeUnit n) i0 i
  let P : Mat (Fin (n+1)) 1 d := fun _ i => basis (residueNTreeUnit n) i i0
  refine ⟨E,P,?_,⟨fun _ => (residueNTreeOps n).zero,(matvec_zero_coordinates (residueNTreeLaws n).toLaws E).symm⟩⟩
  intro a
  have p (x : Fin d → (Fin (n+1))) : ∀ i, matvec (residueNTreeOps n) P x i = x i0 := by
    intro i
    change sum (residueNTreeOps n) d (fun j => (residueNTreeOps n).mul (basis (residueNTreeUnit n) j i0) (x j)) = x i0
    have he : (fun j => (residueNTreeOps n).mul (basis (residueNTreeUnit n) j i0) (x j)) =
        (fun j => if i0 = j then x j else (residueNTreeOps n).zero) := by
      funext j
      by_cases h : i0 = j
      · simp only [basis,h,if_true,(residueNTreeUnit n).one_mul]
      · simp only [basis,h,if_false,(residueNTreeLaws n).zero_mul]
    rw [he,sum_select (residueNTreeLaws n).toLaws]
  funext i
  rw [p]
  have hi : i = Fin.last 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
  subst i
  simp only [matvec,sum,E,basis,if_true,(residueNTreeLaws n).zero_add,(residueNTreeUnit n).one_mul]

theorem residueN_positive_cut_certificate (n : Nat) (hSplit : ResidueNFreeSplit n) {d : Nat} (hd : 0 < d)
    (xs : List (Fin d → (Fin (n+1)))) :
    ∃ r, ∃ (E : Mat (Fin (n+1)) d (max 1 r)) (P : Mat (Fin (n+1)) (max 1 r) d),
      (∀ a, matvec (residueNTreeOps n) P (matvec (residueNTreeOps n) E a) = a) ∧
      (∀ x ∈ xs, ∃ a, x = matvec (residueNTreeOps n) E a) ∧
      (∀ k, HasSmallSpan (vecOps (residueNOps n) d) k (xs.map (asVec d)) ↔ r ≤ k) := by
  obtain ⟨r,_,e,p,he,hp,split,spanrec,minimal⟩ :=
    hSplit d (xs.map (asVec d))
  rw [← residueNTreeOps_eq n] at he hp
  refine ⟨r,?_⟩
  by_cases hz : r = 0
  · subst r
    obtain ⟨E,P,hr,hE⟩ := residueN_width_one_zero_split n hd
    refine ⟨E,P,hr,?_,minimal⟩
    intro x hx
    have zz : e (p (asVec d x)) = e (vecOps (scalarWire (residueNTreeOps n) residueNTreeNeg) 0).zero := rfl
    rw [he.zero] at zz
    have hfix := spanrec _ (.gen (List.mem_map.mpr ⟨x,hx,rfl⟩))
    have hxx := congrArg (asFun d) (hfix.symm.trans zz)
    rw [fun_of_vec, (asFun_preserves (residueNTreeOps n) residueNTreeNeg d).zero] at hxx
    change x = (fun _ => (residueNTreeOps n).zero) at hxx
    rwa [hxx]
  · have hr : max 1 r = r := Nat.max_eq_right (Nat.pos_of_ne_zero hz)
    rw [hr]
    obtain ⟨E,P,hP,hE⟩ := matrices_of_splits (residueNTreeLaws n) (residueNTreeUnit n) e p he hp split
    exact ⟨E,P,hP,fun x hx => hE x (spanrec _ (.gen (List.mem_map.mpr ⟨x,hx,rfl⟩))), minimal⟩

def headFibersN {R : Type} {d ds} (xs : List (Coords (d::ds) → R)) :
    List (Fin d → R) :=
  xs.flatMap (fun x => (enumCoords ds).map (fun is i => x (i,is)))
def tailFibersN {R : Type} {d ds} (xs : List (Coords (d::ds) → R)) :
    List (Coords ds → R) :=
  xs.flatMap (fun x => List.ofFn (fun i : Fin d => fun is => x (i,is)))

def nodeSlicesN {R : Type} {d loc ds} (c : Codec d loc ds) (xs : List (Fin d → R)) :
    List (Coords ds → R) :=
  xs.flatMap (fun x => List.ofFn (fun l : Fin loc => fun is => x (c.encode (l,is))))

theorem mem_headN {R : Type} {d ds} (xs : List (Coords (d::ds) → R)) {x : Coords (d::ds) → R}
    (hx : x ∈ xs) (is : Coords ds) : (fun i => x (i,is)) ∈ headFibersN xs :=
  List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨is,mem_enumCoords _ _,rfl⟩⟩
theorem mem_tailN {R : Type} {d ds} (xs : List (Coords (d::ds) → R)) {x : Coords (d::ds) → R}
    (hx : x ∈ xs) (i : Fin d) : (fun is => x (i,is)) ∈ tailFibersN xs :=
  List.mem_flatMap.mpr ⟨x,hx,List.mem_ofFn.mpr ⟨i,rfl⟩⟩
theorem mem_sliceN {R : Type} {d loc ds} (c : Codec d loc ds) (xs : List (Fin d → R))
    {x : Fin d → R} (hx : x ∈ xs) (l : Fin loc) :
    (fun is => x (c.encode (l,is))) ∈ nodeSlicesN c xs :=
  List.mem_flatMap.mpr ⟨x,hx,List.mem_ofFn.mpr ⟨l,rfl⟩⟩

mutual
def PositiveNodeOptimalN (n : Nat) : {d w : Nat} → Node (Fin (n+1)) d w → List (Fin d → (Fin (n+1))) → Prop
  | d, w, .mk c _ _ children, xs =>
      (∃ r, w = max 1 r ∧
        ∀ k, HasSmallSpan (vecOps (residueNOps n) d) k (xs.map (asVec d)) ↔ r ≤ k) ∧
      PositiveForestOptimalN n children (nodeSlicesN c xs)
def PositiveForestOptimalN (n : Nat) : {ds ws : List Nat} → Forest (Fin (n+1)) ds ws → List (Coords ds → (Fin (n+1))) → Prop
  | _, _, .nil, _ => True
  | _, _, .cons t ns, xs => PositiveNodeOptimalN n t (headFibersN xs) ∧ PositiveForestOptimalN n ns (tailFibersN xs)
end

mutual
inductive OnShapeN (n : Nat) : {d w : Nat} → Shape d → Node (Fin (n+1)) d w → Prop where
  | mk {loc ds ws w} {s : Shapes ds} {kids : Forest (Fin (n+1)) ds ws}
      {E : Mat (Fin (n+1)) (productDimension (loc::ds)) w}
      {P : Mat (Fin (n+1)) w (productDimension (loc::ds))} :
      OnShapesN n s kids → OnShapeN n (.mk loc s) (.mk (canonicalCodec loc ds) E P kids)
inductive OnShapesN (n : Nat) : {ds ws : List Nat} → Shapes ds → Forest (Fin (n+1)) ds ws → Prop where
  | nil : OnShapesN n .nil .nil
  | cons : OnShapeN n s t → OnShapesN n ss ns → OnShapesN n (.cons s ss) (.cons t ns)
end

mutual
theorem residueN_positive_optimal_node (n : Nat) (hSplit : ResidueNFreeSplit n) :
    ∀ {d}, (s : Shape d) → PositiveShape s → (xs : List (Fin d → (Fin (n+1)))) →
    ∃ w, ∃ t : Node (Fin (n+1)) d w, OnShapeN n s t ∧ NodeSplit (residueNTreeOps n) t ∧
      (∀ x ∈ xs, NodeImages (residueNTreeOps n) t x) ∧ PositiveNodeOptimalN n t xs
  | _, @Shape.mk ds l ss, pos, xs => by
    let c := canonicalCodec l ds
    obtain ⟨r,E,P,split,img,minimal⟩ :=
      residueN_positive_cut_certificate n hSplit (posShapeDim (.mk l ss) pos) xs
    obtain ⟨ws,kids,kshape,hsp,him,hopt⟩ :=
      residueN_positive_optimal_forest n hSplit ss pos.2 (nodeSlicesN c xs)
    refine ⟨max 1 r,.mk c E P kids,.mk kshape,⟨split,hsp⟩,?_,⟨⟨r,rfl,minimal⟩,hopt⟩⟩
    intro x hx
    exact ⟨img x hx, fun l => him _ (mem_sliceN c xs hx l)⟩
theorem residueN_positive_optimal_forest (n : Nat) (hSplit : ResidueNFreeSplit n) :
    ∀ {ds}, (ss : Shapes ds) → PositiveShapes ss → (xs : List (Coords ds → (Fin (n+1)))) →
    ∃ ws, ∃ ns : Forest (Fin (n+1)) ds ws, OnShapesN n ss ns ∧ ForestSplit (residueNTreeOps n) ns ∧
      (∀ x ∈ xs, ForestImages (residueNTreeOps n) ns x) ∧ PositiveForestOptimalN n ns xs
  | _, .nil, _, _ => ⟨[],.nil,.nil,trivial,fun _ _ => trivial,trivial⟩
  | _, .cons s ss, pos, xs => by
    obtain ⟨r,t,k1,h1,hi1,hm1⟩ := residueN_positive_optimal_node n hSplit s pos.1 (headFibersN xs)
    obtain ⟨rs,ns,k2,h2,hi2,hm2⟩ := residueN_positive_optimal_forest n hSplit ss pos.2 (tailFibersN xs)
    refine ⟨r::rs,.cons t ns,.cons k1 k2,⟨h1,h2⟩,?_,⟨hm1,hm2⟩⟩
    intro x hx
    exact ⟨fun is => hi1 _ (mem_headN xs hx is),fun i => hi2 _ (mem_tailN xs hx i)⟩
end

theorem residueN_finite_rooted_tree_positive_upper (n : Nat) (hSplit : ResidueNFreeSplit n) {loc : Nat} {ds : List Nat}
    (ss : Shapes ds) (pos : PositiveShapes ss) (T : Fin loc → Coords ds → (Fin (n+1))) :
    ∃ ws, ∃ ns : Forest (Fin (n+1)) ds ws,
      OnShapesN n ss ns ∧ PositiveForestOptimalN n ns (List.ofFn T) ∧
      ∀ l i, sumCoords (residueNTreeOps n) ws (fun ks => (residueNTreeOps n).mul
        (leafProduct (residueNTreeUnit n) (evalForest (residueNTreeOps n) (buildForest (residueNTreeOps n) ns)) i ks)
        (act (residueNTreeOps n) (retractions ns) (T l) ks)) = T l i := by
  obtain ⟨ws,ns,shape,hs,hi,hm⟩ := residueN_positive_optimal_forest n hSplit ss pos (List.ofFn T)
  exact ⟨ws,ns,shape,hm,finite_rooted_tree_wire_upper (residueNTreeLaws n) (residueNTreeUnit n) ns hs T
    (fun l => hi _ (List.mem_ofFn.mpr ⟨l,rfl⟩))⟩

#print axioms residueN_finite_rooted_tree_positive_upper
end ArithmeticAssembly.Recursive
