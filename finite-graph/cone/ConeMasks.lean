import Mathlib.Data.Fintype.BigOperators

noncomputable section
namespace TriangleGap.Cone9

noncomputable def twoCuts : List ℕ :=
  [3,20,40,70,137,268,81,292,161,162,280,82,204,390,329,401,353,228,354,402,216]
noncomputable def threeCuts : List ℕ :=
  [60,300,169,43,163,284,86,83,23,121,182,361,422,236,110,230,358,355,295,345,406,409,283,403,220,217,157]
noncomputable def trees : List ℕ :=
  [15,53,58,205,206,246,249,347,357,366,369,410,413,423,434,473,486]

noncomputable def edges (m : ℕ) : Finset (Fin 9) :=
  Finset.univ.filter (fun e => m.testBit e.val)

end TriangleGap.Cone9
