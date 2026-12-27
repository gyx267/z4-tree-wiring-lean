import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Lattice.Fold

/-!
AI-developed finite minimization for the undirected three-terminal D4 problem.
The equality of these two objectives needs no triangle inequality. The metric
used by the ordinary wire theorem is the actual shortest-path pseudometric.
-/
noncomputable section
namespace TriangleGap.Branch.Placement

variable {V : Type} (d : V → V → ℝ) (A B C : V)

noncomputable def threeCost (A B W U : V) : ℝ :=
  d A U + d B U + d W U

noncomputable def nine (U V' W X : V) : ℝ :=
  threeCost d A B W U + threeCost d A C W V' + threeCost d B C W X

variable [Fintype V]

noncomputable def median (A B W : V) : ℝ :=
  Finset.univ.inf' ⟨A,Finset.mem_univ _⟩ (threeCost d A B W)

noncomputable def formula : ℝ :=
  Finset.univ.inf' ⟨A,Finset.mem_univ _⟩
    (fun W => median d A B W + median d A C W + median d B C W)

theorem median_le (W U : V) : median d A B W ≤ threeCost d A B W U :=
  Finset.inf'_le _ (Finset.mem_univ _)

theorem median_attained (W : V) : ∃ U, median d A B W = threeCost d A B W U := by
  obtain ⟨U,_,h⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ)
    ⟨A,Finset.mem_univ _⟩ (threeCost d A B W)
  exact ⟨U,h⟩

theorem formula_le_at (W : V) :
    formula d A B C ≤ median d A B W + median d A C W + median d B C W :=
  Finset.inf'_le (fun v => median d A B v + median d A C v + median d B C v)
    (Finset.mem_univ W)

theorem formula_le (U V' W X : V) : formula d A B C ≤ nine d A B C U V' W X :=
  (formula_le_at d A B C W).trans
    (add_le_add (add_le_add (median_le d A B W U) (median_le d A C W V'))
      (median_le d B C W X))

theorem formula_attained : ∃ U V' W X, formula d A B C = nine d A B C U V' W X := by
  obtain ⟨W,_,hw⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ)
    ⟨A,Finset.mem_univ _⟩
    (fun v => median d A B v + median d A C v + median d B C v)
  obtain ⟨U,hu⟩ := median_attained d A B W
  obtain ⟨V',hv⟩ := median_attained d A C W
  obtain ⟨X,hx⟩ := median_attained d B C W
  refine ⟨U,V',W,X,?_⟩
  rw [formula, hw,hu,hv,hx]
  rfl

theorem le_formula (c : ℝ) :
    c ≤ formula d A B C ↔ ∀ U V' W X, c ≤ nine d A B C U V' W X := by
  constructor
  · intro h U V' W X
    exact h.trans (formula_le d A B C U V' W X)
  · intro h
    obtain ⟨U,V',W,X,he⟩ := formula_attained d A B C
    exact (h U V' W X).trans_eq he.symm

end TriangleGap.Branch.Placement
