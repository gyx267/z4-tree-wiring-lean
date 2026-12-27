import TritContraction
import RankCases
import CutCertificate

/-!
# Fixed-width obstruction in the ordinary undirected model

Each of the two trit bonds provides a nonzero kernel. The four physical
slices force dual bases of the binary label space. Projecting the dual
resolution along both kernels contradicts their diagonal pairing.
No restriction is placed on the entries of the five local tensors.
-/

open scoped BigOperators
open TriangleGap TriangleGap.Branch WireGraph
noncomputable section
namespace Mixed.Five
open Factor

theorem field_impossible (K : Type*) [Field K] :
    ¬ Fits net (diagonal K) dims := by
  rintro ⟨_,U,h⟩
  let P := half (auxX U) (west U)
  let Q := half (auxY U) (east U)
  have rows (a b c : Site) :
      (∑ t, terminal U a t * Factor.prod P Q b c t) = diagonal K a b c := by
    rw [← unfold_contraction U a b c]
    exact h (triple a b c)
  obtain ⟨d⟩ := extract_dual (terminal U) P Q rows
  obtain ⟨R,r,hr⟩ := trit_kernel (auxX U)
  obtain ⟨S,s,hs⟩ := trit_kernel (auxY U)
  exact rank_false R S d.α d.β d.p d.q (fun t b => terminal U b t) r s
    (d.outer rows) d.pq d.qp
    (fun a => half_kernel _ _ a _ _ (d.p_factor a) R hr)
    (fun a => half_kernel _ _ a _ _ (d.q_factor a) S hs)

theorem map_fits (N : Net) (D : N.E → ℕ) {K L : Type*}
    [CommSemiring K] [CommSemiring L] (f : K →+* L) (h : Fits N (diagonal K) D) :
    Fits N (diagonal L) D := by
  obtain ⟨hd,U,hu⟩ := h
  refine ⟨hd,fun v x g => f (U v x g),fun w => ?_⟩
  simpa only [grouped,map_sum,map_prod,eval,diagonal,apply_ite f,map_one,map_zero]
    using congrArg f (hu w)

theorem impossible (K : Type*) [CommRing K] [Nontrivial K] :
    ¬ Fits net (diagonal K) dims := by
  intro h
  obtain ⟨I,hI⟩ := Ideal.exists_maximal K
  letI : I.IsMaximal := hI
  letI : Field (K ⧸ I) := Ideal.Quotient.field I
  exact field_impossible (K ⧸ I) (map_fits net dims (Ideal.Quotient.mk I) h)

theorem ordinary_impossible {I : Type} [Fintype I] [DecidableEq I]
    (L : Layout net.V net.E I) (hw : width L = dims)
    {K : Type*} [CommRing K] [Nontrivial K] (U : RawLocal L net.G (Box net) K) :
    raw L net.G U ≠ (fun x => eval (diagonal K) (readWord net x)) := by
  intro h
  apply impossible K
  rw [←hw]
  refine ⟨width_pos L,pack L net.G U,fun w => ?_⟩
  rw [← WireGraph.normalize,h]
  rfl

open TritCutObstruction

noncomputable def cross {C : Type} [DecidableEq C] (col : Fin 5 → C) :=
  ∏ e ∈ Finset.univ.filter (fun e => col (left e) ≠ col (right e)), dims e

theorem cut_identity {C : Type} [DecidableEq C] (col : Fin 5 → C) :
    cross col = crossingProduct (col 0) (col 1) (col 2) (col 3) (col 4) := by
  rw [cross,Finset.prod_filter,Fin.prod_univ_six]
  simp only [left,right,dims,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,
    ite_not,crossingProduct,crossingFactor]
  simp [eq_comm]

theorem regroup {C D : Type} [DecidableEq C] [DecidableEq D]
    (col : Fin 5 → C) (g : C → D) : cross (g ∘ col) ≤ cross col := by
  unfold cross
  rw [Finset.prod_filter,Finset.prod_filter]
  apply Finset.prod_le_prod'
  intro e _
  by_cases h : col (left e) = col (right e)
  · simp [h]
  · rw [if_pos h]
    split
    · exact le_rfl
    · exact positive e

theorem two {C : Type} [DecidableEq C] (col : Fin 5 → C)
    (sep : col 1 ≠ col 0 ∨ col 2 ≠ col 0) :
    4 ≤ cross col := by
  let g : C → Fin 2 := fun x => if x = col 0 then 0 else 1
  apply le_trans _ (regroup col g)
  rw [cut_identity]
  have ha : (g ∘ col) 0 = 0 := by simp [g]
  rw [ha]
  apply two_cut_lower
  simpa [g] using sep

theorem three {C : Type} [DecidableEq C] (col : Fin 5 → C)
    (ab : col 0 ≠ col 1) (ac : col 0 ≠ col 2) (bc : col 1 ≠ col 2) :
    16 ≤ cross col := by
  let g : C → Fin 3 := fun x => if x = col 0 then 0 else if x = col 1 then 1 else 2
  apply le_trans _ (regroup col g)
  rw [cut_identity]
  have ha : (g ∘ col) 0 = 0 := by simp [g]
  have hb : (g ∘ col) 1 = 1 := by simp [g,Ne.symm ab]
  have hc : (g ∘ col) 2 = 2 := by simp [g,Ne.symm ac,Ne.symm bc]
  rw [ha,hb,hc]
  exact three_cut_lower _ _

theorem connected : Connected net := by
  have a : Reach net Finset.univ 0 0 := ⟨0,.nil⟩
  have x : Reach net Finset.univ 0 3 := a.step 0 (Finset.mem_univ _) (.inl rfl) (.inr rfl)
  have y : Reach net Finset.univ 0 4 := a.step 1 (Finset.mem_univ _) (.inl rfl) (.inr rfl)
  have all : ∀ z, Reach net Finset.univ 0 z := by
    intro z
    fin_cases z
    · exact a
    · exact x.step 4 (Finset.mem_univ _) (.inr rfl) (.inl rfl)
    · exact y.step 5 (Finset.mem_univ _) (.inr rfl) (.inl rfl)
    · exact x
    · exact y
  exact fun u v => (all u).rev.trans (all v)

theorem binary : Binary net := by
  intro e x y z hx hy hz
  change x = left e ∨ x = right e at hx
  change y = left e ∨ y = right e at hy
  change z = left e ∨ z = right e at hz
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    rcases hz with rfl | rfl <;> simp

/-- Both exact minima and failure of pointwise feasibility use one fixed
    incidence map and one fixed positive width function. -/
theorem obstruction (K : Type*) [CommRing K] [Nontrivial K] :
    Connected net ∧ Binary net ∧ Function.Injective net.pos ∧ (∀ e, 0 < dims e) ∧
    (∀ col : net.V → Fin 2, (col (net.pos 1) ≠ col (net.pos 0) ∨
      col (net.pos 2) ≠ col (net.pos 0)) → 4 ≤ cross col) ∧
    (∃ col : net.V → Fin 2, col (net.pos 1) ≠ col (net.pos 0) ∧ cross col = 4) ∧
    (∀ col : net.V → Fin 3, Function.Injective (col ∘ net.pos) → 16 ≤ cross col) ∧
    (∃ col : net.V → Fin 3, Function.Injective (col ∘ net.pos) ∧ cross col = 16) ∧
    ¬ Fits net (diagonal K) dims := by
  refine ⟨connected,binary,?_,positive,two,?_,?_,?_,impossible K⟩
  · exact fun {i j} => (by decide : ∀ x y, net.pos x = net.pos y → x = y) i j
  · refine ⟨![0,1,1,1,1],by decide,?_⟩
    rw [cut_identity]
    exact two_cut_attained
  · intro col h
    exact three col (h.ne (by decide : (0:Key) ≠ 1)) (h.ne (by decide : (0:Key) ≠ 2))
      (h.ne (by decide : (1:Key) ≠ 2))
  · refine ⟨![0,1,2,1,2],?_,?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> decide
    · rw [cut_identity]
      exact three_cut_attained

end Mixed.Five
