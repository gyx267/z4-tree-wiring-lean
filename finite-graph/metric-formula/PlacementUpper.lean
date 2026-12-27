import PlacementMetric
import PlacementCode

/-!
AI-developed constructive upper bound for D4 in the ordinary Net model.
The three supports carry high bit, low bit and parity respectively.
Because the three bits have even parity, simultaneous overlap on one
physical edge requires only two bits. There is no rounding hypothesis.
-/
noncomputable section
open scoped BigOperators Classical
namespace TriangleGap.Branch.Placement
open RealDistance

variable (N : Net) (w : N.E → ℝ) (hw : ∀ e, 0 ≤ w e) (hc : Connected N)
variable (R : Type*) [CommSemiring R]

include hw in
theorem join_three (A B W U : N.V) :
    ∃ S, Reach N S W A ∧ Reach N S W B ∧
      weight N w S ≤ threeCost (RealDistance.dist N w hc) A B W U := by
  let SA := support N w hc A U
  let SB := support N w hc B U
  let SW := support N w hc W U
  let T := SA ∪ SB ∪ SW
  have a : Reach N T A U := (support_reach N w hc A U).mono
    (Finset.subset_union_left.trans Finset.subset_union_left)
  have b : Reach N T B U := (support_reach N w hc B U).mono
    (Finset.subset_union_right.trans Finset.subset_union_left)
  have c : Reach N T W U := (support_reach N w hc W U).mono Finset.subset_union_right
  exact ⟨T,c.trans a.rev,c.trans b.rev,(weight_union N w hw (SA ∪ SB) SW).trans
    (add_le_add_right (weight_union N w hw SA SB) _)⟩

include hw in
theorem nine_upper (U V' W X : N.V) :
    ∃ D, (∀ e, D e = 1 ∨ D e = 2 ∨ D e = 4) ∧ Fits N (diagonal R) D ∧
      Charge N w D ≤ nine (RealDistance.dist N w hc)
        (N.pos 0) (N.pos 1) (N.pos 2) U V' W X := by
  obtain ⟨P,pa,pb,pc⟩ := join_three N w hw hc (N.pos 0) (N.pos 1) W U
  obtain ⟨Q,qa,qc,qw⟩ := join_three N w hw hc (N.pos 0) (N.pos 2) W V'
  obtain ⟨T,tb,tc,tw⟩ := join_three N w hw hc (N.pos 1) (N.pos 2) W X
  let S : Key → Finset N.E := ![P,Q,T]
  have plan : Serves N W S := by
    intro k i hi
    fin_cases k <;> fin_cases i
    · exact pa
    · exact qa
    · exact (hi rfl).elim
    · exact pb
    · exact (hi rfl).elim
    · exact tb
    · exact (hi rfl).elim
    · exact qc
    · exact tc
  exact ⟨_,dims_cases N W S,fits N W S plan R,(charge N W S w hw).trans
    (add_le_add (add_le_add pc qw) tw)⟩

include hw in
theorem formula_upper :
    ∃ D, (∀ e, D e = 1 ∨ D e = 2 ∨ D e = 4) ∧ Fits N (diagonal R) D ∧
      Charge N w D ≤ formula (RealDistance.dist N w hc) (N.pos 0) (N.pos 1) (N.pos 2) := by
  obtain ⟨U,V',W,X,eq⟩ := formula_attained
    (RealDistance.dist N w hc) (N.pos 0) (N.pos 1) (N.pos 2)
  rw [eq]
  exact nine_upper N w hw hc R U V' W X

include hw in
theorem priced_upper :
    ∃ p, Priced N (diagonal R) w p ∧
      p ≤ formula (RealDistance.dist N w hc) (N.pos 0) (N.pos 1) (N.pos 2) := by
  obtain ⟨D,_,fit,h⟩ := formula_upper N w hw hc R
  exact ⟨_,(priced_iff N).mpr ⟨D,fit,rfl⟩,h⟩

include hw in
/-- A matching lower bound on ordinary realizations suffices for both
attainment and the existence of an optimal assignment of widths 1,2,4. -/
theorem exact_of_lower
    (lo : ∀ p, Priced N (diagonal R) w p →
      formula (RealDistance.dist N w hc) (N.pos 0) (N.pos 1) (N.pos 2) ≤ p) :
    OptCost N (diagonal R) w
      (formula (RealDistance.dist N w hc) (N.pos 0) (N.pos 1) (N.pos 2)) ∧
    ∃ D, (∀ e, D e = 1 ∨ D e = 2 ∨ D e = 4) ∧ Fits N (diagonal R) D ∧
      Charge N w D = formula (RealDistance.dist N w hc) (N.pos 0) (N.pos 1) (N.pos 2) := by
  obtain ⟨D,hd,fit,h⟩ := formula_upper N w hw hc R
  have hp : Priced N (diagonal R) w (Charge N w D) :=
    (priced_iff N).mpr ⟨D,fit,rfl⟩
  have eq := le_antisymm h (lo _ hp)
  exact ⟨⟨(priced_iff N).mpr ⟨D,fit,eq⟩,lo⟩,D,hd,fit,eq⟩

end TriangleGap.Branch.Placement
