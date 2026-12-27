import PlacementUpper
import WeightedSteiner

/-!
AI-developed pricing of structural D4 certificates in the ordinary Net.
Edge intersection counts, rather than vertex-disjointness, account for
the use of resources. A path can have length zero and a lane support
can be any edge set meeting the reachability requirements.
-/
noncomputable section
open scoped BigOperators Classical
namespace TriangleGap.Branch.Placement
open RealDistance

/-- Count a single use of an edge, regardless of internal routing. -/
noncomputable def hit {E : Type} [DecidableEq E] (S : Finset E) (e : E) : ℕ :=
  if e ∈ S then 1 else 0

/-- Either two supports spanning all terminals, or three pair supports
meeting one common root. The count against k is pointwise. -/
noncomputable def Witness (N : Net) (k : N.E → ℕ) : Prop :=
  (∃ P Q, Spans N P ∧ Spans N Q ∧ ∀ e, hit P e + hit Q e ≤ k e) ∨
  (∃ W S, Serves N W S ∧
    ∀ e, hit (S 0) e + hit (S 1) e + hit (S 2) e ≤ k e)

variable (N : Net) (bin : Binary N)

/-- Changing the three marks leaves the underlying incidence structure intact. -/
noncomputable def relocate (p : Key → N.V) : Net := { N with pos := p }

theorem relocate_reach (p : Key → N.V) (U : Finset N.E) (x y : N.V) :
    Reach (relocate N p) U x y ↔ Reach N U x y := by
  constructor
  · rintro ⟨n,z⟩
    refine ⟨n,?_⟩
    induction z using @Walk.rec (relocate N p) U x with
    | nil => exact .nil
    | step _ e h a b ih => exact .step ih e h a b
  · rintro ⟨n,z⟩
    refine ⟨n,?_⟩
    induction z with
    | nil => exact .nil
    | step _ e h a b ih => exact .step ih e h a b

include bin in
theorem tripod_split {A B C : N.V} {J : Finset N.E}
    (a : Reach N J C A) (b : Reach N J C B) :
    ∃ (W : N.V) (P Q T : Finset N.E),
      Disjoint P Q ∧ Disjoint (P ∪ Q) T ∧ P ∪ Q ∪ T = J ∧
      Reach N P A W ∧ Reach N Q B W ∧ Reach N T C W := by
  let p : Key → N.V := ![A,B,C]
  have all (i : Key) : Reach (relocate N p) J C ((relocate N p).pos i) := by
    apply (relocate_reach N p _ _ _).mpr
    fin_cases i
    · exact a
    · exact b
    · exact ⟨0,.nil⟩
  have h : Spans (relocate N p) J := fun i j => (all i).rev.trans (all j)
  obtain ⟨W,P,Q,T,d₁,d₂,r,pa,qb,tc⟩ := three_arms (N := relocate N p) bin h
  exact ⟨W,P,Q,T,d₁,d₂,r,(relocate_reach N p _ _ _).mp pa,
    (relocate_reach N p _ _ _).mp qb,(relocate_reach N p _ _ _).mp tc⟩

theorem hit_union_le {E : Type} [DecidableEq E] (P Q : Finset E) (e : E) :
    hit (P ∪ Q) e ≤ hit P e + hit Q e := by
  simp only [hit,Finset.mem_union]
  split_ifs <;> simp_all

theorem hit_add {E : Type} [DecidableEq E] {P Q : Finset E}
    (d : Disjoint P Q) (e : E) : hit (P ∪ Q) e = hit P e + hit Q e := by
  by_cases h : e ∈ P
  · simp [hit,h,Finset.disjoint_left.mp d h]
  · simp [hit,h]

include bin in
/-- Three supports contain the indicated pairs of terminals. A fourth
support joins a contact on each of them. Shared vertices and repeated
contacts are unrestricted. Splitting only the fourth support produces
a common root with no increase in the number of lanes used per edge. -/
theorem touching_witness {k : N.E → ℕ} {a b c : N.V} {P Q T J : Finset N.E}
    (pa : Reach N P a (N.pos 0)) (pb : Reach N P a (N.pos 1))
    (qa : Reach N Q b (N.pos 0)) (qc : Reach N Q b (N.pos 2))
    (tb : Reach N T c (N.pos 1)) (tc : Reach N T c (N.pos 2))
    (ab : Reach N J a b) (ac : Reach N J a c)
    (cap : ∀ e, hit P e + hit Q e + hit T e + hit J e ≤ k e) :
    Witness N k := by
  obtain ⟨W,Y,Z,X,dy,dx,eq,bw,cw,aw⟩ := tripod_split N bin ab ac
  let S : Key → Finset N.E := ![P ∪ X,Q ∪ Y,T ∪ Z]
  have p : Reach N (P ∪ X) W a := aw.rev.mono Finset.subset_union_right
  have q : Reach N (Q ∪ Y) W b := bw.rev.mono Finset.subset_union_right
  have t : Reach N (T ∪ Z) W c := cw.rev.mono Finset.subset_union_right
  refine Or.inr ⟨W,S,?_,?_⟩
  · intro j i h
    fin_cases j <;> fin_cases i
    · exact p.trans (pa.mono Finset.subset_union_left)
    · exact q.trans (qa.mono Finset.subset_union_left)
    · exact (h rfl).elim
    · exact p.trans (pb.mono Finset.subset_union_left)
    · exact (h rfl).elim
    · exact t.trans (tb.mono Finset.subset_union_left)
    · exact (h rfl).elim
    · exact q.trans (qc.mono Finset.subset_union_left)
    · exact t.trans (tc.mono Finset.subset_union_left)
  · intro e
    change hit (P ∪ X) e + hit (Q ∪ Y) e + hit (T ∪ Z) e ≤ k e
    have old := cap e
    rw [← eq,hit_add dx,hit_add dy] at old
    have i := hit_union_le P X e
    have j := hit_union_le Q Y e
    have l := hit_union_le T Z e
    omega

variable (w : N.E → ℝ) (d : N.V → N.V → ℝ)
variable (dom : ∀ (S : Finset N.E) (x y : N.V), Reach N S x y → d x y ≤ weight N w S)

include bin dom in
theorem median_le_support {A B W : N.V} {P : Finset N.E}
    (a : Reach N P W A) (b : Reach N P W B) : median d A B W ≤ weight N w P := by
  obtain ⟨U,X,Y,Z,d₁,d₂,eq,x,y,z⟩ := tripod_split N bin a b
  apply (median_le d A B W U).trans
  rw [← eq,weight,Finset.sum_union d₂,Finset.sum_union d₁]
  exact add_le_add (add_le_add (dom X A U x) (dom Y B U y)) (dom Z W U z)

include bin dom in
theorem twice_spanning {P : Finset N.E} (h : Spans N P) :
    formula d (N.pos 0) (N.pos 1) (N.pos 2) ≤ 2 * weight N w P := by
  obtain ⟨v,X,Y,Z,d₁,d₂,eq,x,y,z⟩ := three_arms bin h
  apply (formula_le d (N.pos 0) (N.pos 1) (N.pos 2) v v v v).trans
  rw [← eq,weight,Finset.sum_union d₂,Finset.sum_union d₁]
  have hv : d v v ≤ 0 := by
    simpa [weight] using dom ∅ v v ⟨0,.nil⟩
  unfold nine threeCost
  have t := add_le_add (add_le_add (dom _ _ _ x) (dom _ _ _ y)) (dom _ _ _ z)
  unfold weight at t
  linarith

theorem hit_weight (P : Finset N.E) : (∑ e, w e * (hit P e : ℝ)) = weight N w P := by
  simp only [hit,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,mul_ite,mul_one,mul_zero,
    ← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,weight]

variable (hw : ∀ e, 0 ≤ w e)
include bin dom hw in
/-- Structural lower bound for any pseudometric dominated by support
costs. No connectedness is imposed on the lane graph in this statement. -/
theorem Witness.bound {k : N.E → ℕ} (h : Witness N k) :
    formula d (N.pos 0) (N.pos 1) (N.pos 2) ≤ ∑ e, w e * (k e : ℝ) := by
  rcases h with ⟨P,Q,p,q,cap⟩|⟨W,S,s,cap⟩
  · have a := twice_spanning N bin w d dom p
    have b := twice_spanning N bin w d dom q
    apply (show formula d (N.pos 0) (N.pos 1) (N.pos 2) ≤
      weight N w P + weight N w Q by linarith).trans
    rw [← hit_weight N w P,← hit_weight N w Q,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro e _
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast cap e) (hw e)
  · have a := median_le_support N bin w d dom (s 0 0 (by unfold wants; decide))
      (s 1 0 (by unfold wants; decide))
    have b := median_le_support N bin w d dom (s 0 1 (by unfold wants; decide))
      (s 2 1 (by unfold wants; decide))
    have c := median_le_support N bin w d dom (s 1 2 (by unfold wants; decide))
      (s 2 2 (by unfold wants; decide))
    apply ((formula_le_at d (N.pos 0) (N.pos 1) (N.pos 2) W).trans
      (add_le_add (add_le_add a b) c)).trans
    rw [← hit_weight N w (S 0),← hit_weight N w (S 1),← hit_weight N w (S 2),
      ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro e _
    rw [← mul_add,← mul_add]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast cap e) (hw e)

include bin hw in
theorem Witness.lower (hc : Connected N) {k : N.E → ℕ} (h : Witness N k) :
    formula (RealDistance.dist N w hc) (N.pos 0) (N.pos 1) (N.pos 2) ≤
      ∑ e, w e * (k e : ℝ) :=
  Witness.bound N bin w (RealDistance.dist N w hc)
    (fun _ _ _ p => dist_le N w hc p) hw h

end TriangleGap.Branch.Placement
