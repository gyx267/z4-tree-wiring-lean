import ExactD4
noncomputable section
open scoped BigOperators Classical
open WireGraph
namespace TriangleGap.Branch.Placement
variable {N : Net} {l r : N.E → N.V} {d D : N.E → ℕ}
variable {K : Type*} [CommSemiring K]

/-- Padding ordinary incident wires by unused labels preserves the contraction. -/
theorem fit_enlarge (incident : ∀ e, ∃ v, N.G v e)
    (h : Fits N (diagonal K) d) (le : ∀ e, d e ≤ D e) :
    Fits N (diagonal K) D := by
  obtain ⟨pd,U,hU⟩ := h
  let pad : Labels d → Labels D := fun g e => Fin.castLE (le e) (g e)
  have inj : Function.Injective pad := by
    intro a b h
    funext e
    exact Fin.castLE_injective (le e) (congrFun h e)
  let V : Tables N D K := fun v x f =>
    if h : ∀ e, (f e).val < d e.val then
      U v x (fun e => Fin.castLT (f e) (h e)) else 0
  refine ⟨fun e => (pd e).trans_le (le e),V,?_⟩
  intro w
  rw [← hU w]
  unfold grouped
  symm
  apply Fintype.sum_of_injective pad inj
  · intro f hf
    have bad : ∃ e, d e ≤ (f e).val := by
      by_contra hn
      push_neg at hn
      apply hf
      refine ⟨fun e => Fin.castLT (f e) (hn e),?_⟩
      funext e
      apply Fin.ext
      rfl
    obtain ⟨e,he⟩ := bad
    obtain ⟨v,hv⟩ := incident e
    apply Finset.prod_eq_zero (Finset.mem_univ v)
    have hn : ¬ ∀ j : {e // N.G v e}, (f j.val).val < d j.val :=
      fun h => (not_lt_of_ge he) (h ⟨e,hv⟩)
    simp only [V,dif_neg hn]
  · intro f
    apply Finset.prod_congr rfl
    intro v _
    have hm : ∀ e : {e // N.G v e}, (pad f e.val).val < d e.val := fun e => (f e.val).isLt
    simp only [V,dif_pos hm]
    congr 1

theorem dims_le_cap {W : N.V} {S : Key → Finset N.E} {k : N.E → ℕ}
    (h : ∀ e, hit (S 0) e + hit (S 1) e + hit (S 2) e ≤ k e) :
    ∀ e, dims N W S e ≤ 2 ^ k e := by
  intro e
  unfold dims
  apply Nat.pow_le_pow_right (by decide)
  have bound (i : Key) : (if live N W S e i then (1 : ℕ) else 0) ≤ hit (S i) e := by
    by_cases hi : live N W S e i = true
    · simp [hi,hit,((live_iff N W S e i).mp hi).1]
    · simp [hi]
  exact (min_le_right 2 (active (live N W S e))).trans
    ((Nat.add_le_add (Nat.add_le_add (bound 0) (bound 1)) (bound 2)).trans (h e))

theorem fits_witness (incident : ∀ e, ∃ v, N.G v e)
    {k : N.E → ℕ} (h : Witness N k) : Fits N (diagonal K) (fun e => 2 ^ k e) := by
  rcases h with ⟨P,Q,hP,hQ,cap⟩|⟨W,S,serves,cap⟩
  · let S : Key → Finset N.E := ![P,Q,∅]
    have sep : Separates N (N.pos 0) S := by
      intro i a b hd
      apply recover 0 a b
      intro j hj
      fin_cases j
      · exact hd 0 (hP 0 i)
      · exact hd 1 (hQ 0 i)
      · exact (hj (by decide)).elim
    apply fit_enlarge incident (fits_of_separates N (N.pos 0) S sep K)
    apply dims_le_cap
    intro e
    change hit P e + hit Q e + hit ∅ e ≤ k e
    simpa [hit] using cap e
  · exact fit_enlarge incident (fits N W S serves K) (dims_le_cap cap)

theorem fits_unitCuts
    (ends : ∀ v e, N.G v e ↔ v = l e ∨ v = r e)
    {k : N.E → ℕ} (h : Lower.UnitCuts l r N.pos k) :
    Fits N (diagonal K) (fun e => 2 ^ k e) := by
  have inc (e : N.E) : ∃ v, N.G v e := ⟨l e,(ends _ _).mpr (.inl rfl)⟩
  exact fits_witness inc (project_witness N k (lane_witness_of_connected connected_unit_witness ends k h))

theorem fits_no3
    (ends : ∀ v e, N.G v e ↔ v = l e ∨ v = r e)
    (hn3 : ∀ e, D e ≠ 3)
    (h : Lower.ProductCuts l r N.pos D) :
    Fits N (diagonal K) D := by
  obtain ⟨hc,le⟩ := Lower.no_trit h hn3
  have inc (e : N.E) : ∃ v, N.G v e := ⟨l e,(ends _ _).mpr (.inl rfl)⟩
  exact fit_enlarge inc (fits_unitCuts ends hc) le

theorem fits_no3_iff {R : Type*} [CommRing R] [Nontrivial R]
    (ends : ∀ v e, N.G v e ↔ v = l e ∨ v = r e)
    (hn3 : ∀ e, D e ≠ 3) :
    Fits N (diagonal R) D ↔ Lower.ProductCuts l r N.pos D :=
  ⟨Lower.from_fit ends, fits_no3 ends hn3⟩

theorem fits_binary_iff {R : Type*} [CommRing R] [Nontrivial R]
    (ends : ∀ v e, N.G v e ↔ v = l e ∨ v = r e)
    {k : N.E → ℕ} (bd : ∀ e, k e ≤ 2) :
    Fits N (diagonal R) (fun e => 2 ^ k e) ↔ Lower.UnitCuts l r N.pos k := by
  constructor
  · intro fit
    exact (Lower.powers_iff bd).mpr (Lower.from_fit ends fit)
  · exact fits_unitCuts ends

end TriangleGap.Branch.Placement

#print axioms TriangleGap.Branch.Placement.fit_enlarge
#print axioms TriangleGap.Branch.Placement.fits_witness
#print axioms TriangleGap.Branch.Placement.fits_no3_iff
#print axioms TriangleGap.Branch.Placement.fits_binary_iff

