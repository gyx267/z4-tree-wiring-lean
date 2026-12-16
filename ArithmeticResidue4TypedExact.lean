import ArithmeticResidue4PositiveTree
namespace ArithmeticAssembly.Recursive
open ArithmeticWire (Residue4 Vec Preserves Span HasSmallSpan vecOps residue4Ops)

local notation "oo" => treeZ4Ops

/- Comparison aligns the exact same codec and vertices, allowing arbitrary
contender local coefficients and bond widths. -/
mutual
inductive SameNode : {d w v : Nat} → Node Residue4 d w → Wire Residue4 d v → Prop where
  | mk {d w v loc : Nat} {ds ws vs : List Nat} {c : Codec d loc ds}
      {E : Mat Residue4 d w} {P : Mat Residue4 w d}
      {ns : Forest Residue4 ds ws} {hs : Wires Residue4 ds vs}
      {G : Fin loc → Fin v → Coords vs → Residue4} :
      0 < v → SameForest ns hs → SameNode (.mk c E P ns) (.mk c G hs)
inductive SameForest : {ds ws vs : List Nat} → Forest Residue4 ds ws → Wires Residue4 ds vs → Prop where
  | nil : SameForest .nil .nil
  | cons : SameNode n h → SameForest ns hs → SameForest (.cons n ns) (.cons h hs)
end

mutual
def WidthLE : {d e w v : Nat} → Node Residue4 d w → Wire Residue4 e v → Prop
  | _, _, w, v, .mk _ _ _ ns, .mk _ _ hs => w ≤ v ∧ WidthsLE ns hs
def WidthsLE : {ds es ws vs : List Nat} → Forest Residue4 ds ws → Wires Residue4 es vs → Prop
  | _, _, _, _, .nil, .nil => True
  | _, _, _, _, .cons n ns, .cons h hs => WidthLE n h ∧ WidthsLE ns hs
  | _, _, _, _, _, _ => False
end

theorem matrix_row_bound {d w : Nat} (M : Mat Residue4 d w) (gs : List (Fin w → Residue4)) :
    HasSmallSpan (vecOps residue4Ops d) w
      ((gs.map (matvec oo M)).map (asVec d)) := by
  have neg : NegLaws oo treeZ4Neg := ⟨by decide, by decide, by decide⟩
  let F := fun v => asVec d (matvec oo M (asFun w v))
  have hf : Preserves (vecOps residue4Ops w) (vecOps residue4Ops d) F :=
    preserves_comp (preserves_comp (asFun_preserves oo treeZ4Neg w)
      (matvec_preserves oo treeZ4Neg treeZ4Laws neg M)) (asVec_preserves oo treeZ4Neg d)
  have hm : (gs.map (asVec w)).map F = (gs.map (matvec oo M)).map (asVec d) := by
    simp only [List.map_map, Function.comp_def, F, fun_of_vec]
  rw [← hm]
  exact ArithmeticWire.factored_row_span_small residue4Ops ArithmeticWire.residue4Laws
    ArithmeticWire.residue4Bezout w _ _ F hf

def nodalInputs {loc d w ds vs} (_c : Codec d loc ds) (G : Fin loc → Fin w → Coords vs → Residue4)
    (xs : List (Fin w → Residue4)) : List (Coords vs → Residue4) :=
  xs.flatMap (fun a => List.ofFn (fun l : Fin loc => fun js =>
    sum oo w (fun j => treeZ4Ops.mul (a j) (G l j js))))

theorem map_ofFn {A B : Type} {n : Nat} (f : Fin n → A) (g : A → B) :
    (List.ofFn f).map g = List.ofFn (fun i => g (f i)) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

theorem nodal_eval_slices {loc d w ds vs}
    (c : Codec d loc ds) (G : Fin loc → Fin w → Coords vs → Residue4)
    (hs : Wires Residue4 ds vs) (xs : List (Fin w → Residue4)) :
    nodeSlices c (xs.map (matvec oo (evalNode oo (.mk c G hs)))) =
      (nodalInputs c G xs).map (act oo (evalForest oo hs)) := by
  simp only [nodeSlices,nodalInputs,List.flatMap_map,List.map_flatMap,Function.comp_def,map_ofFn]
  congr 1
  funext a
  congr 1
  funext l is
  change sum oo w (fun j => treeZ4Ops.mul
    (act oo (evalForest oo hs) (G (c.decode (c.encode (l,is))).1 j)
      (c.decode (c.encode (l,is))).2) (a j)) =
    act oo (evalForest oo hs) (fun js => sum oo w (fun j => treeZ4Ops.mul (a j) (G l j js))) is
  rw [c.inverse',act_sum treeZ4Laws.toLaws]
  simp only [act_scale treeZ4Laws]
  congr 1
  funext j
  exact treeZ4Laws.mul_comm _ _

def parentInputs {ws vs} (hs : Wires Residue4 ws vs) (w : Nat)
    (xs : List (Coords (w::vs) → Residue4)) : List (Fin w → Residue4) :=
  xs.flatMap (fun a => (enumCoords ws).map (fun is j => act oo (evalForest oo hs) (fun js => a (j,js)) is))

theorem head_eval_inputs {d ws w vs} (M : Mat Residue4 d w)
    (hs : Wires Residue4 ws vs) (xs : List (Coords (w::vs) → Residue4)) :
    headFibers (xs.map (act oo (.cons M (evalForest oo hs)))) =
      (parentInputs hs w xs).map (matvec oo M) := by
  simp only [headFibers,parentInputs,List.flatMap_map,List.map_flatMap,List.map_map,Function.comp_def,act,matvec]
    <;> rfl

def tailInputs {d w vs} (M : Mat Residue4 d w) (xs : List (Coords (w::vs) → Residue4)) :
    List (Coords vs → Residue4) :=
  xs.flatMap (fun a => List.ofFn (fun i : Fin d => fun js =>
    sum oo w (fun j => treeZ4Ops.mul (M i j) (a (j,js)))))

theorem tail_eval_inputs {d ws w vs} (M : Mat Residue4 d w)
    (hs : Wires Residue4 ws vs) (xs : List (Coords (w::vs) → Residue4)) :
    tailFibers (xs.map (act oo (.cons M (evalForest oo hs)))) =
      (tailInputs M xs).map (act oo (evalForest oo hs)) := by
  simp only [tailFibers,tailInputs,List.flatMap_map,List.map_flatMap,map_ofFn,Function.comp_def]
  congr 1
  funext a
  congr 1
  funext i is
  simp only [act,act_sum treeZ4Laws.toLaws,act_scale treeZ4Laws]

mutual
theorem z4_node_min {d w v} {n : Node Residue4 d w} {h : Wire Residue4 d v}
    (same : SameNode n h) (xs : List (Fin v → Residue4))
    (best : PositiveNodeOptimal n (xs.map (matvec oo (evalNode oo h)))) :
    WidthLE n h := by
  cases same with
  | @mk _ _ _ _ _ _ _ c E P ns hs G hv hh =>
    obtain ⟨⟨r,hr,minimal⟩,rk⟩ := best
    refine ⟨hr ▸ ?_,?_⟩
    · exact Nat.max_le.mpr ⟨hv, (minimal _).mp (matrix_row_bound _ _)⟩
    · rw [nodal_eval_slices] at rk
      exact z4_forest_min hh _ rk
theorem z4_forest_min {ds ws vs} {ns : Forest Residue4 ds ws} {hs : Wires Residue4 ds vs}
    (same : SameForest ns hs) (xs : List (Coords vs → Residue4))
    (best : PositiveForestOptimal ns (xs.map (act oo (evalForest oo hs)))) :
    WidthsLE ns hs := by
  cases same with
  | nil => trivial
  | @cons _ _ n _ h _ _ ns _ hs nh nhs =>
    obtain ⟨rk,rks⟩ := best
    change PositiveNodeOptimal n (headFibers (xs.map (act oo (.cons (evalNode oo h) (evalForest oo hs))))) at rk
    change PositiveForestOptimal ns (tailFibers (xs.map (act oo (.cons (evalNode oo h) (evalForest oo hs))))) at rks
    rw [head_eval_inputs] at rk
    rw [tail_eval_inputs] at rks
    exact ⟨z4_node_min nh _ rk,z4_forest_min nhs _ rks⟩
end

mutual
theorem own_same_node {d w} (n : Node Residue4 d w) (xs : List (Fin d → Residue4))
    (best : PositiveNodeOptimal n xs) : SameNode n (buildNode oo n) := by
  cases n with
  | mk c E P ns =>
    obtain ⟨⟨r,hr,_⟩,rk⟩ := best
    apply SameNode.mk
    · exact hr.symm ▸ Nat.le_max_left 1 r
    · exact own_same_forest ns _ rk
theorem own_same_forest {ds ws} (ns : Forest Residue4 ds ws) (xs : List (Coords ds → Residue4))
    (best : PositiveForestOptimal ns xs) : SameForest ns (buildForest oo ns) := by
  cases ns with
  | nil => exact .nil
  | cons n ns =>
    exact .cons (own_same_node n _ best.1) (own_same_forest ns _ best.2)
end

mutual
def nodeWidths : {d w : Nat} → Node Residue4 d w → List Nat
  | _, w, .mk _ _ _ ns => w :: forestWidths ns
def forestWidths : Forest Residue4 ds ws → List Nat
  | .nil => []
  | .cons n ns => nodeWidths n ++ forestWidths ns
end

mutual
def wireWidths : {d w : Nat} → Wire Residue4 d w → List Nat
  | _, w, .mk _ _ ns => w :: wiresWidths ns
def wiresWidths : Wires Residue4 ds ws → List Nat
  | .nil => []
  | .cons n ns => wireWidths n ++ wiresWidths ns
end

mutual
theorem own_node_widths {d w} (n : Node Residue4 d w) : wireWidths (buildNode oo n) = nodeWidths n := by
  cases n with
  | mk c E P ns => simp only [buildNode,wireWidths,nodeWidths,own_forest_widths ns]
theorem own_forest_widths {ds ws} (ns : Forest Residue4 ds ws) :
    wiresWidths (buildForest oo ns) = forestWidths ns := by
  cases ns with
  | nil => rfl
  | cons n ns => simp only [buildForest,wiresWidths,forestWidths,own_node_widths n,own_forest_widths ns]
end

inductive PointLE : List Nat → List Nat → Prop where
  | nil : PointLE [] []
  | cons : w ≤ v → PointLE ws vs → PointLE (w::ws) (v::vs)

theorem PointLE.append {a b c d} (h : PointLE a b) (k : PointLE c d) : PointLE (a++c) (b++d) := by
  induction h with
  | nil => exact k
  | cons h _ ih => exact .cons h ih

mutual
theorem node_widths_le {d e w v} (n : Node Residue4 d w) (h : Wire Residue4 e v)
    (le : WidthLE n h) : PointLE (nodeWidths n) (wireWidths h) := by
  cases n with
  | mk c E P ns =>
    cases h with
    | mk c' G hs => exact .cons le.1 (forest_widths_le ns hs le.2)
theorem forest_widths_le {ds es ws vs} (ns : Forest Residue4 ds ws) (hs : Wires Residue4 es vs)
    (le : WidthsLE ns hs) : PointLE (forestWidths ns) (wiresWidths hs) := by
  cases ns with
  | nil =>
    cases hs with
    | nil => exact .nil
    | cons => exact False.elim le
  | cons n ns =>
    cases hs with
    | nil => exact False.elim le
    | cons h hs => exact (node_widths_le n h le.1).append (forest_widths_le ns hs le.2)
end

/-- Integer edge lengths in preorder, one per nonroot vertex. -/
def intTreeCost : List Nat → List Nat → Nat
  | w::ws, l::ls => w^l * intTreeCost ws ls
  | _, _ => 1

theorem intTreeCost_le {ws vs : List Nat} (h : PointLE ws vs) (ls : List Nat) :
    intTreeCost ws ls ≤ intTreeCost vs ls := by
  induction h generalizing ls with
  | nil => cases ls <;> exact Nat.le_refl _
  | cons hw _ ih =>
    cases ls with
    | nil => exact Nat.le_refl _
    | cons l ls => exact Nat.mul_le_mul (Nat.pow_le_pow_left hw l) (ih ls)

/-- An explicit tree realization and a bound against every literal contender
using the same rooted topology and positive widths. No per-contender cut
factorization or algebraic rank certificate is assumed. -/
theorem z4_finite_rooted_tree_integer_optimum
    {loc : Nat} {ds : List Nat}
    (ss : Shapes ds) (pos : PositiveShapes ss) (T : Fin loc → Coords ds → Residue4) :
    ∃ ws, ∃ ns : Forest Residue4 ds ws, ∃ G : Fin loc → Coords ws → Residue4,
      OnShapes ss ns ∧ PositiveForestOptimal ns (List.ofFn T) ∧ SameForest ns (buildForest oo ns) ∧
      wiresWidths (buildForest oo ns) = forestWidths ns ∧
      (∀ l i, act oo (evalForest oo (buildForest oo ns)) (G l) i = T l i) ∧
      (∀ {vs} (hs : Wires Residue4 ds vs) (F : Fin loc → Coords vs → Residue4),
        SameForest ns hs →
        (∀ l i, act oo (evalForest oo hs) (F l) i = T l i) →
        ∀ ls, intTreeCost (forestWidths ns) ls ≤ intTreeCost (wiresWidths hs) ls) := by
  obtain ⟨ws,ns,shape,hs,hi,hopt⟩ := z4_positive_optimal_forest ss pos (List.ofFn T)
  refine ⟨ws,ns,fun l => act oo (retractions ns) (T l),shape,hopt,own_same_forest ns _ hopt,
    own_forest_widths ns,?_,?_⟩
  · intro l i
    rw [act_compose treeZ4Laws]
    exact act_fixes _ _ (evalForest_fixes treeZ4Laws ns hs (T l)
      (hi _ (List.mem_ofFn.mpr ⟨l,rfl⟩))) i
  · intro vs contender F same eq ls
    have hre : List.ofFn T = (List.ofFn F).map (act oo (evalForest oo contender)) := by
      rw [map_ofFn]
      congr 1
      funext l i
      exact (eq l i).symm
    rw [hre] at hopt
    exact intTreeCost_le (forest_widths_le ns contender (z4_forest_min same _ hopt)) ls

#print axioms z4_finite_rooted_tree_integer_optimum
#print axioms z4_forest_min
end ArithmeticAssembly.Recursive
