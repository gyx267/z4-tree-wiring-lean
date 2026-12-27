import StructuralWitness
import CutRelaxationExact

/-!
AI-developed unconditional weighted D4 formula on finite ordinary graphs.
The structural witness is proved directly in EdgeFlow.unit_witness by
integral flow augmentation and a three-colour-cut contradiction.
-/
noncomputable section
open scoped BigOperators Classical
namespace TriangleGap.Branch.Placement
open RealDistance
variable {N : Net} {l r : N.E → N.V}

theorem connected_unit_witness : ConnectedUnitWitness := by
  intro M a b ends loopless _ hc
  exact EdgeFlow.unit_witness ends loopless hc

/-- All finite ordinary graphs, including parallel edges, loops and
terminal-free disconnected components, satisfy the unit witness theorem. -/
theorem unit_witness
    (ends : ∀ v e, N.G v e ↔ v = l e ∨ v = r e)
    (h : Lower.UnitCuts l r N.pos (fun _ => 1)) : Witness N (fun _ => 1) :=
  unit_witness_of_connected connected_unit_witness ends h

/-- The optimal unrestricted integer-dimension log cost is the metric
formula. A minimising actual representation uses only dimensions 1,2,4. -/
theorem weighted_D4_exact
    (ends : ∀ v e, N.G v e ↔ v = l e ∨ v = r e)
    (w : N.E → ℝ) (hw : ∀ e, 0 ≤ w e) (hc : Connected N)
    (R : Type*) [CommRing R] [Nontrivial R] :
    OptCost N (diagonal R) w
      (formula (RealDistance.dist N w hc) (N.pos 0) (N.pos 1) (N.pos 2)) ∧
    ∃ D, (∀ e, D e = 1 ∨ D e = 2 ∨ D e = 4) ∧ Fits N (diagonal R) D ∧
      Charge N w D = formula (RealDistance.dist N w hc) (N.pos 0) (N.pos 1) (N.pos 2) :=
  exact_of_connected_witness connected_unit_witness ends w hw hc R

/-- Every arbitrary integer product-cut feasible dimension vector costs at
least the formula, regardless of its fixed-vector realizability. -/
theorem lower_productCuts
    (ends : ∀ v e, N.G v e ↔ v = l e ∨ v = r e)
    (w : N.E → ℝ) (hw : ∀ e, 0 ≤ w e) (hc : Connected N)
    {D : N.E → ℕ} (hD : Lower.ProductCuts l r N.pos D) :
    formula (RealDistance.dist N w hc) (N.pos 0) (N.pos 1) (N.pos 2) ≤ Charge N w D :=
  lower_productCuts_of_connected_witness connected_unit_witness ends w hw hc hD

/-- The binary cut program and integer product-cut program attain the
same optimum as actual ordinary D4 representations. -/
theorem weighted_D4_cut_relaxations_exact
    (ends : ∀ v e, N.G v e ↔ v = l e ∨ v = r e)
    (w : N.E → ℝ) (hw : ∀ e, 0 ≤ w e) (hc : Connected N)
    (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ k : N.E → ℕ, Lower.UnitCuts l r N.pos k ∧
      Fits N (diagonal R) (fun e => 2 ^ k e) ∧
      (∑ e, w e * (k e : ℝ)) = formula (RealDistance.dist N w hc) (N.pos 0) (N.pos 1) (N.pos 2) ∧
      ∀ D : N.E → ℕ, Lower.ProductCuts l r N.pos D →
        (∑ e, w e * (k e : ℝ)) ≤ Charge N w D :=
  cut_relaxations_exact_of_connected_witness connected_unit_witness ends w hw hc R

#print axioms connected_unit_witness
#print axioms unit_witness
#print axioms weighted_D4_exact
#print axioms lower_productCuts
#print axioms weighted_D4_cut_relaxations_exact
end TriangleGap.Branch.Placement

