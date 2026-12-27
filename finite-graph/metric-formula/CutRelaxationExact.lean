import LaneBridge

/-! AI-developed equality of the exact wire objective and both cut programs, conditional on the isolated structural graph witness. -/
noncomputable section
open scoped BigOperators Classical
namespace TriangleGap.Branch.Placement
open RealDistance
variable {N : Net} {l r : N.E → N.V}

/-- The same conditional lower bound holds for every integer product-cut
feasible vector, whether or not that particular vector is realizable. -/
theorem lower_productCuts_of_connected_witness (theoremGraph : ConnectedUnitWitness)
    (ends : ∀ v e, N.G v e ↔ v = l e ∨ v = r e)
    (w : N.E → ℝ) (hw : ∀ e, 0 ≤ w e) (hc : Connected N)
    {D : N.E → ℕ} (hD : Lower.ProductCuts l r N.pos D) :
    formula (RealDistance.dist N w hc) (N.pos 0) (N.pos 1) (N.pos 2) ≤ Charge N w D := by
  have bin : Binary N := by
    intro e a b c ha hb hc'
    rcases (ends a e).mp ha with rfl|rfl <;>
      rcases (ends b e).mp hb with rfl|rfl <;>
      rcases (ends c e).mp hc' with rfl|rfl <;> simp
  obtain ⟨k,hk,le⟩ := Lower.round_cost hw hD
  exact (Witness.lower N bin w hw hc
    (project_witness N k (lane_witness_of_connected theoremGraph ends k hk))).trans le

/-- Exact minimum of the product-cut relaxation at an actual realizable
wiring, with its integer lane vector simultaneously minimizing the
binary cut program. This is cost equality, not pointwise sufficiency of
the arbitrary-integer product-cut constraints. -/
theorem cut_relaxations_exact_of_connected_witness
    (theoremGraph : ConnectedUnitWitness)
    (ends : ∀ v e, N.G v e ↔ v = l e ∨ v = r e)
    (w : N.E → ℝ) (hw : ∀ e, 0 ≤ w e) (hc : Connected N)
    (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ k : N.E → ℕ, Lower.UnitCuts l r N.pos k ∧
      Fits N (diagonal R) (fun e => 2 ^ k e) ∧
      (∑ e, w e * (k e : ℝ)) = formula (RealDistance.dist N w hc) (N.pos 0) (N.pos 1) (N.pos 2) ∧
      ∀ D : N.E → ℕ, Lower.ProductCuts l r N.pos D →
        (∑ e, w e * (k e : ℝ)) ≤ Charge N w D := by
  obtain ⟨_,D,hD,fit,eq⟩ := exact_of_connected_witness theoremGraph ends w hw hc R
  let k := fun e => Lower.base (D e)
  have eqD : (fun e => 2 ^ k e) = D := by
    funext e
    rcases hD e with h|h|h <;> simp [k,h,Lower.base]
  have bd : ∀ e, k e ≤ 2 := by
    intro e
    rcases hD e with h|h|h <;> simp [k,h,Lower.base]
  have pc := Lower.from_fit ends fit
  have uc : Lower.UnitCuts l r N.pos k := by
    apply (Lower.powers_iff bd).mpr
    rw [eqD]
    exact pc
  have fullEq : (∑ e, w e * (k e : ℝ)) =
      formula (RealDistance.dist N w hc) (N.pos 0) (N.pos 1) (N.pos 2) := by
    rw [← Lower.charged_units,eqD,eq]
  refine ⟨k,uc,?_,fullEq,?_⟩
  · rw [eqD]
    exact fit
  · intro D' hD'
    rw [fullEq]
    exact lower_productCuts_of_connected_witness theoremGraph ends w hw hc hD'


#print axioms lower_productCuts_of_connected_witness
#print axioms cut_relaxations_exact_of_connected_witness
end TriangleGap.Branch.Placement

