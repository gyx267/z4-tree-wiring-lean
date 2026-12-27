import Certificates

/-!
Collapse an arbitrary three-region incidence graph to a grouped triangle.
Every internal label is summed in exactly one region. All labels shared by a
pair of regions form one port, including the unique label of an empty bundle.
-/

noncomputable section
open scoped BigOperators
open WireGraph

namespace TriangleGap.Branch
namespace Regions

structure Scheme (N : Net) where
  col : N.V → Key
  l : N.E → N.V
  r : N.E → N.V
  terminal : ∀ i, col (N.pos i) = i
  incident : ∀ v e, N.G v e ↔ v = l e ∨ v = r e

/-- Left tags 0,1,2 denote AB, AC, BC. Right tags denote internal edges. -/
noncomputable def tag (i j : Key) : Key ⊕ Key :=
  if i = j then .inr i else if i = 0 ∨ j = 0 then
    if i = 1 ∨ j = 1 then .inl 0 else .inl 1
  else .inl 2

noncomputable def opposite : Key → Key := ![2,1,0]

theorem tag_internal : ∀ i j k : Key, tag i j = .inr k → i = k ∧ j = k := by decide

theorem tag_external : ∀ i j k : Key, tag i j = .inl k →
    i ≠ j ∧ k ≠ opposite i ∧ k ≠ opposite j := by decide

variable {N : Net} (p : Scheme N) (D : N.E → ℕ)

noncomputable def kind (e : N.E) := tag (p.col (p.l e)) (p.col (p.r e))

abbrev Chunk (j : Key ⊕ Key) := (e : {e // kind p e = j}) → Fin (D e.val)
abbrev Outer (j : Key) := Chunk p D (.inl j)
abbrev Inner (j : Key) := Chunk p D (.inr j)
abbrev Front := (j : Key) → Outer p D j
abbrev Back := (j : Key) → Inner p D j

noncomputable def byTag : Labels D ≃ ((j : Key ⊕ Key) → Chunk p D j) where
  toFun f _ e := f e.val
  invFun u e := u (kind p e) ⟨e,rfl⟩
  left_inv := by intro f; rfl
  right_inv := by
    intro u
    funext j e
    obtain ⟨e,rfl⟩ := e
    rfl

noncomputable def split : Labels D ≃ Front p D × Back p D :=
  (byTag p D).trans (Equiv.sumPiEquivProdPi (Chunk p D))

noncomputable def glue (o : Front p D) (i : Back p D) : Labels D :=
  (split p D).symm (o,i)

theorem outer_eq (o : Front p D) (i : Back p D) (j : Key)
    (e : N.E) (he : kind p e = .inl j) :
    glue p D o i e = o j ⟨e,he⟩ := by
  have h : (split p D (glue p D o i)).1 = o := congrArg Prod.fst ((split p D).apply_symm_apply (o,i))
  exact congrFun (congrFun h j) ⟨e,he⟩

theorem inner_eq (o : Front p D) (i : Back p D) (j : Key)
    (e : N.E) (he : kind p e = .inr j) :
    glue p D o i e = i j ⟨e,he⟩ := by
  have h : (split p D (glue p D o i)).2 = i := congrArg Prod.snd ((split p D).apply_symm_apply (o,i))
  exact congrFun (congrFun h j) ⟨e,he⟩

theorem width_eq :
    (∏ e ∈ Finset.univ.filter (fun e => p.col (p.l e) ≠ p.col (p.r e)), D e) =
    Fintype.card (Outer p D 0) * Fintype.card (Outer p D 1) * Fintype.card (Outer p D 2) := by
  let f (e : N.E) := if p.col (p.l e) ≠ p.col (p.r e) then D e else 1
  rw [Finset.prod_filter]
  change (∏ e, f e) = _
  rw [← Fintype.prod_fiberwise (kind p),Fintype.prod_sum_type]
  have ext (j : Key) : (∏ e : {e // kind p e = .inl j}, f e.val) =
      Fintype.card (Outer p D j) := by
    simp only [Outer,Chunk,Fintype.card_pi,Fintype.card_fin]
    apply Finset.prod_congr rfl
    intro e _
    exact if_pos (tag_external _ _ _ e.property).1
  have int (j : Key) : (∏ e : {e // kind p e = .inr j}, f e.val) = 1 := by
    apply Finset.prod_eq_one
    intro e _
    have h := tag_internal _ _ _ e.property
    exact if_neg (not_not.mpr (h.1.trans h.2.symm))
  simp only [ext,int,Finset.prod_const_one,mul_one]
  exact Fin.prod_univ_three _

theorem edge_local (v : N.V) (e : N.E) (h : N.G v e) (o o' : Front p D) (i i' : Back p D)
    (ho : ∀ j, j ≠ opposite (p.col v) → o j = o' j) (hi : i (p.col v) = i' (p.col v)) :
    glue p D o i e = glue p D o' i' e := by
  cases he : kind p e with
  | inl j =>
    have hne : j ≠ opposite (p.col v) := by
      have t := (tag_external _ _ _ he).2
      rcases (p.incident v e).mp h with rfl|rfl
      · exact t.1
      · exact t.2
    rw [outer_eq p D o i j e he,outer_eq p D o' i' j e he,ho j hne]
  | inr j =>
    have hv : p.col v = j := by
      have t := tag_internal _ _ _ he
      rcases (p.incident v e).mp h with rfl|rfl
      · exact t.1
      · exact t.2
    subst j
    rw [inner_eq p D o i _ e he,inner_eq p D o' i' _ e he,hi]

variable {K : Type*} [CommSemiring K] (U : Tables N D K) (seed : Back p D)

/-- Internal assignment on one region. The other two internal groups are
filled arbitrarily, as those labels cannot occur in a port of the region. -/
noncomputable def region (k : Key) (x : Letter) (o : Front p D) (u : Inner p D k) :=
  ∏ v : {v // p.col v = k}, U v.val (fun _ => x)
    (ports N D v.val (glue p D o (Function.update seed k u)))

noncomputable def collapse (k : Key) (x : Letter) (o : Front p D) :=
  ∑ u, region p D U seed k x o u

theorem region_local (w : Word) (k : Key) (o o' : Front p D) (i : Back p D)
    (ho : ∀ j, j ≠ opposite k → o j = o' j) :
    (∏ v : {v // p.col v = k},
      U v.val (view N w v.val) (ports N D v.val (glue p D o i))) =
    region p D U seed k (w k) o' (i k) := by
  apply Finset.prod_congr rfl
  intro v _
  apply congrArg₂ (U v.val)
  · funext j
    have h : j.val = k := (p.terminal j.val).symm.trans
      ((congrArg p.col j.property).trans v.property)
    exact congrArg w h
  · funext e
    apply edge_local p D v.val e.val e.property
    · rw [v.property]
      exact ho
    · rw [v.property,Function.update_self]

theorem collapse_local (k : Key) (x : Letter) (o o' : Front p D)
    (ho : ∀ j, j ≠ opposite k → o j = o' j) :
    collapse p D U seed k x o = collapse p D U seed k x o' := by
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.prod_congr rfl
  intro v _
  apply congrArg (U v.val _)
  funext e
  apply edge_local p D v.val e.val e.property
  · rw [v.property]
    exact ho
  · rfl

theorem sum_regions (w : Word) :
    grouped N.G D U (view N w) =
    ∑ o : Front p D, ∏ k, collapse p D U seed k (w k) o := by
  rw [grouped,← Equiv.sum_comp (split p D).symm,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro o _
  unfold collapse
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Fintype.prod_fiberwise p.col]
  apply Finset.prod_congr rfl
  intro k _
  exact region_local p D U seed w k o o i (fun _ _ => rfl)

noncomputable def tensor3 (a : Outer p D 0) (b : Outer p D 1) (c : Outer p D 2) :
    Front p D :=
  Fin.cons a (Fin.cons b (Fin.cons c (fun i : Fin 0 => Fin.elim0 i)))

noncomputable def frontEquiv : (Outer p D 0 × Outer p D 1 × Outer p D 2) ≃ Front p D where
  toFun t := tensor3 p D t.1 t.2.1 t.2.2
  invFun t := (t 0,t 1,t 2)
  left_inv := by intro t; rfl
  right_inv := by
    intro t
    funext k
    fin_cases k <;> rfl

theorem as_triangle (w : Word) (base : Front p D) :
    grouped N.G D U (view N w) =
    ∑ a, ∑ b, ∑ c,
      collapse p D U seed 0 (w 0) (tensor3 p D a b (base 2)) *
      collapse p D U seed 1 (w 1) (tensor3 p D a (base 1) c) *
      collapse p D U seed 2 (w 2) (tensor3 p D (base 0) b c) := by
  rw [sum_regions p D U seed w,← Equiv.sum_comp (frontEquiv p D)]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  rw [Fin.prod_univ_three]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·)
    (collapse_local p D U seed 0 _ _ _ ?_)
    (collapse_local p D U seed 1 _ _ _ ?_))
    (collapse_local p D U seed 2 _ _ _ ?_)
  all_goals
    intro j h
    fin_cases j <;> first | rfl | exact (h rfl).elim

end Regions

open Regions in
/-- For arbitrary positive widths and local arrays realizing the four-letter
diagonal, the product of all widths joining distinct regions is at least 16.
Only two-ended incidence and the terminal colors are required. -/
theorem partition_bound (N : Net) (color : N.V → Key) (l r : N.E → N.V)
    (hpos : ∀ i, color (N.pos i) = i) (ends : ∀ v e, N.G v e ↔ v = l e ∨ v = r e)
    (D : N.E → ℕ) {K : Type*} [CommRing K] [Nontrivial K]
    (hd : ∀ e, 0 < D e) (U : Tables N D K)
    (hu : ∀ w, grouped N.G D U (view N w) = eval (diagonal K) w) :
    16 ≤ ∏ e ∈ Finset.univ.filter (fun e => color (l e) ≠ color (r e)), D e := by
  let p : Scheme N := ⟨color,l,r,hpos,ends⟩
  let seed : Back p D := fun _ e => ⟨0,hd _⟩
  let base : Front p D := fun _ e => ⟨0,hd _⟩
  let α := (Fintype.equivFin (Outer p D 0)).symm
  let β := (Fintype.equivFin (Outer p D 1)).symm
  let γ := (Fintype.equivFin (Outer p D 2)).symm
  let A := fun x i j => collapse p D U seed 0 x (tensor3 p D (α i) (β j) (base 2))
  let B := fun y i k => collapse p D U seed 1 y (tensor3 p D (α i) (base 1) (γ k))
  let C := fun z j k => collapse p D U seed 2 z (tensor3 p D (base 0) (β j) (γ k))
  refine le_trans ((diagonal_commRing_exact_product_min K).1 A B C ?_) (width_eq p D).symm.le
  intro x y z
  change contract A B C x y z = eval (diagonal K) (triple x y z)
  rw [← hu,as_triangle p D U seed _ base]
  unfold contract
  apply Fintype.sum_equiv α
  intro i
  apply Fintype.sum_equiv β
  intro j
  apply Fintype.sum_equiv γ
  intro k
  rfl

end TriangleGap.Branch
