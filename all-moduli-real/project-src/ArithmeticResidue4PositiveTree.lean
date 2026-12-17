import ArithmeticResidue4TreeUpper
namespace ArithmeticAssembly.Recursive
open ArithmeticWire (Residue4 Vec Preserves Span HasSmallSpan vecOps residue4Ops)

theorem matvec_zero_coordinates {R : Type} {o : Ops R} (h : Laws o)
    {d w : Nat} (M : Mat R d w) : matvec o M (fun _ => o.zero) = fun _ => o.zero := by
  funext i
  simp only [matvec, h.mul_zero, sum_zero h]

/-- Restore conventional positive width for a zero cut by using one harmless
coordinate of its nonempty physical space. -/
theorem width_one_zero_split {d : Nat} (hd : 0 < d) :
    ∃ (E : Mat Residue4 d 1) (P : Mat Residue4 1 d),
      (∀ a, matvec treeZ4Ops P (matvec treeZ4Ops E a) = a) ∧
      (∃ a, (fun _ => treeZ4Ops.zero) = matvec treeZ4Ops E a) := by
  let i0 : Fin d := ⟨0,hd⟩
  let E : Mat Residue4 d 1 := fun i _ => basis treeZ4Unit i0 i
  let P : Mat Residue4 1 d := fun _ i => basis treeZ4Unit i i0
  refine ⟨E,P,?_,⟨fun _ => treeZ4Ops.zero,(matvec_zero_coordinates treeZ4Laws.toLaws E).symm⟩⟩
  intro a
  have p (x : Fin d → Residue4) : ∀ i, matvec treeZ4Ops P x i = x i0 := by
    intro i
    change sum treeZ4Ops d (fun j => treeZ4Ops.mul (basis treeZ4Unit j i0) (x j)) = x i0
    have he : (fun j => treeZ4Ops.mul (basis treeZ4Unit j i0) (x j)) =
        (fun j => if i0 = j then x j else treeZ4Ops.zero) := by
      funext j
      by_cases h : i0 = j
      · simp only [basis,h,if_true,treeZ4Unit.one_mul]
      · simp only [basis,h,if_false,treeZ4Laws.zero_mul]
    rw [he,sum_select treeZ4Laws.toLaws]
  funext i
  rw [p]
  have hi : i = Fin.last 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
  subst i
  simp only [matvec,sum,E,basis,if_true,treeZ4Laws.zero_add,treeZ4Unit.one_mul]

theorem z4_positive_cut_certificate {d : Nat} (hd : 0 < d)
    (xs : List (Fin d → Residue4)) :
    ∃ r, ∃ (E : Mat Residue4 d (max 1 r)) (P : Mat Residue4 (max 1 r) d),
      (∀ a, matvec treeZ4Ops P (matvec treeZ4Ops E a) = a) ∧
      (∀ x ∈ xs, ∃ a, x = matvec treeZ4Ops E a) ∧
      (∀ k, HasSmallSpan (vecOps residue4Ops d) k (xs.map (asVec d)) ↔ r ≤ k) := by
  obtain ⟨r,_,e,p,he,hp,split,spanrec,minimal⟩ :=
    ArithmeticWire.residue4_optimal_free_split d (xs.map (asVec d))
  rw [← treeZ4Ops_eq] at he hp
  refine ⟨r,?_⟩
  by_cases hz : r = 0
  · subst r
    obtain ⟨E,P,hr,hE⟩ := width_one_zero_split hd
    refine ⟨E,P,hr,?_,minimal⟩
    intro x hx
    have zz : e (p (asVec d x)) = e (vecOps (scalarWire treeZ4Ops treeZ4Neg) 0).zero := rfl
    rw [he.zero] at zz
    have hfix := spanrec _ (.gen (List.mem_map.mpr ⟨x,hx,rfl⟩))
    have hxx := congrArg (asFun d) (hfix.symm.trans zz)
    rw [fun_of_vec, (asFun_preserves treeZ4Ops treeZ4Neg d).zero] at hxx
    change x = (fun _ => treeZ4Ops.zero) at hxx
    rwa [hxx]
  · have hr : max 1 r = r := Nat.max_eq_right (Nat.pos_of_ne_zero hz)
    rw [hr]
    obtain ⟨E,P,hP,hE⟩ := matrices_of_splits treeZ4Laws treeZ4Unit e p he hp split
    exact ⟨E,P,hP,fun x hx => hE x (spanrec _ (.gen (List.mem_map.mpr ⟨x,hx,rfl⟩))), minimal⟩

mutual
def PositiveShape : Shape d → Prop
  | .mk l s => 0 < l ∧ PositiveShapes s
def PositiveShapes : Shapes ds → Prop
  | .nil => True
  | .cons s ss => PositiveShape s ∧ PositiveShapes ss
end

mutual
theorem posShapeDim : ∀ {d}, (s : Shape d) → PositiveShape s → 0 < d
  | _, .mk _ s, hs => Nat.mul_pos hs.1 (posShapesDim s hs.2)
theorem posShapesDim : ∀ {ds}, (s : Shapes ds) → PositiveShapes s → 0 < productDimension ds
  | _, .nil, _ => Nat.zero_lt_one
  | _, .cons s ss, hs => Nat.mul_pos (posShapeDim s hs.1) (posShapesDim ss hs.2)
end

mutual
def PositiveNodeOptimal : {d w : Nat} → Node Residue4 d w → List (Fin d → Residue4) → Prop
  | d, w, .mk c _ _ children, xs =>
      (∃ r, w = max 1 r ∧
        ∀ k, HasSmallSpan (vecOps residue4Ops d) k (xs.map (asVec d)) ↔ r ≤ k) ∧
      PositiveForestOptimal children (nodeSlices c xs)
def PositiveForestOptimal : {ds ws : List Nat} → Forest Residue4 ds ws → List (Coords ds → Residue4) → Prop
  | _, _, .nil, _ => True
  | _, _, .cons n ns, xs => PositiveNodeOptimal n (headFibers xs) ∧ PositiveForestOptimal ns (tailFibers xs)
end

mutual
inductive OnShape : {d w : Nat} → Shape d → Node Residue4 d w → Prop where
  | mk {loc ds ws w} {s : Shapes ds} {kids : Forest Residue4 ds ws}
      {E : Mat Residue4 (productDimension (loc::ds)) w}
      {P : Mat Residue4 w (productDimension (loc::ds))} :
      OnShapes s kids → OnShape (.mk loc s) (.mk (canonicalCodec loc ds) E P kids)
inductive OnShapes : {ds ws : List Nat} → Shapes ds → Forest Residue4 ds ws → Prop where
  | nil : OnShapes .nil .nil
  | cons : OnShape s n → OnShapes ss ns → OnShapes (.cons s ss) (.cons n ns)
end

mutual
theorem z4_positive_optimal_node :
    ∀ {d}, (s : Shape d) → PositiveShape s → (xs : List (Fin d → Residue4)) →
    ∃ w, ∃ n : Node Residue4 d w, OnShape s n ∧ NodeSplit treeZ4Ops n ∧
      (∀ x ∈ xs, NodeImages treeZ4Ops n x) ∧ PositiveNodeOptimal n xs
  | _, @Shape.mk ds l ss, pos, xs => by
    let c := canonicalCodec l ds
    obtain ⟨r,E,P,split,img,minimal⟩ :=
      z4_positive_cut_certificate (posShapeDim (.mk l ss) pos) xs
    obtain ⟨ws,kids,kshape,hsp,him,hopt⟩ :=
      z4_positive_optimal_forest ss pos.2 (nodeSlices c xs)
    refine ⟨max 1 r,.mk c E P kids,.mk kshape,⟨split,hsp⟩,?_,⟨⟨r,rfl,minimal⟩,hopt⟩⟩
    intro x hx
    exact ⟨img x hx, fun l => him _ (mem_slice c xs hx l)⟩
theorem z4_positive_optimal_forest :
    ∀ {ds}, (ss : Shapes ds) → PositiveShapes ss → (xs : List (Coords ds → Residue4)) →
    ∃ ws, ∃ ns : Forest Residue4 ds ws, OnShapes ss ns ∧ ForestSplit treeZ4Ops ns ∧
      (∀ x ∈ xs, ForestImages treeZ4Ops ns x) ∧ PositiveForestOptimal ns xs
  | _, .nil, _, _ => ⟨[],.nil,.nil,trivial,fun _ _ => trivial,trivial⟩
  | _, .cons s ss, pos, xs => by
    obtain ⟨r,n,k1,h1,hi1,hm1⟩ := z4_positive_optimal_node s pos.1 (headFibers xs)
    obtain ⟨rs,ns,k2,h2,hi2,hm2⟩ := z4_positive_optimal_forest ss pos.2 (tailFibers xs)
    refine ⟨r::rs,.cons n ns,.cons k1 k2,⟨h1,h2⟩,?_,⟨hm1,hm2⟩⟩
    intro x hx
    exact ⟨fun is => hi1 _ (mem_head xs hx is),fun i => hi2 _ (mem_tail xs hx i)⟩
end

theorem z4_finite_rooted_tree_positive_upper {loc : Nat} {ds : List Nat}
    (ss : Shapes ds) (pos : PositiveShapes ss) (T : Fin loc → Coords ds → Residue4) :
    ∃ ws, ∃ ns : Forest Residue4 ds ws,
      OnShapes ss ns ∧ PositiveForestOptimal ns (List.ofFn T) ∧
      ∀ l i, sumCoords treeZ4Ops ws (fun ks => treeZ4Ops.mul
        (leafProduct treeZ4Unit (evalForest treeZ4Ops (buildForest treeZ4Ops ns)) i ks)
        (act treeZ4Ops (retractions ns) (T l) ks)) = T l i := by
  obtain ⟨ws,ns,shape,hs,hi,hm⟩ := z4_positive_optimal_forest ss pos (List.ofFn T)
  exact ⟨ws,ns,shape,hm,finite_rooted_tree_wire_upper treeZ4Laws treeZ4Unit ns hs T
    (fun l => hi _ (List.mem_ofFn.mpr ⟨l,rfl⟩))⟩

#print axioms z4_finite_rooted_tree_positive_upper
end ArithmeticAssembly.Recursive
