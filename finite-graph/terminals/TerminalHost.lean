import TriangleOrdinary

/-! Three active terminals, any finite number of scalar auxiliary sites.
The ordinary list is tagged by endpoints after identifying auxiliaries with A.
Two extra fields disambiguate the actual endpoints on the A side. -/
noncomputable section
open scoped BigOperators
namespace TriangleGap.Terminals
open Ordinary Ordinary.Tag

variable {H : Type}
abbrev Node (H : Type) := Option H ⊕ Bool
abbrev Graph (H : Type) := Node H → Node H → Prop
abbrev a : Node H := .inl none
abbrev b : Node H := .inr false
abbrev c : Node H := .inr true

noncomputable def legal (G : Graph H) (x y : Node H) := x = y ∨ G x y ∨ G y x
noncomputable def Hosts (G : Graph H) := legal G a b ∧ legal G a c ∧ legal G b c

structure Net (H : Type) where
  base : Layout
  p : Fin base.n → Option H
  q : Fin base.n → Option H

variable (N : Net H)
noncomputable def ends (i : Fin N.base.n) : Node H × Node H :=
  match N.base.kind i with
  | ab => (.inl (N.p i), b)
  | ac => (.inl (N.p i), c)
  | bc => (b,c)
  | aa => (.inl (N.p i), .inl (N.q i))
  | bb => (b,b)
  | cc => (c,c)

noncomputable def Allowed (G : Graph H) :=
  ∀ i, legal G (ends N i).1 (ends N i).2

variable [DecidableEq H]
noncomputable def price :=
  ∏ i, if (ends N i).1 = (ends N i).2 then 1 else N.base.dim i

theorem collapse_price : cost N.base ≤ price N := by
  apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
  intro i _
  unfold factor ends
  have hi := N.base.pos i
  cases N.base.kind i <;> simp [charged]
  split
  · exact le_rfl
  · exact hi

omit [DecidableEq H] in
/-- All original terminal-triangle wires are legal in the host. -/
theorem direct_allowed (G : Graph H) (hg : Hosts G) (L : Layout) :
    Allowed (⟨L,fun _ => none,fun _ => none⟩ : Net H) G := by
  intro i
  simp only [ends]
  cases L.kind i
  · exact hg.1
  · exact hg.2.1
  · exact hg.2.2
  all_goals exact Or.inl rfl

theorem direct_price (L : Layout) :
    price (⟨L,fun _ => none,fun _ => none⟩ : Net H) = cost L := by
  unfold price cost
  apply Finset.prod_congr rfl
  intro i _
  simp only [ends,factor]
  cases L.kind i <;> simp [charged]

/-- For the A cluster, each factor can read precisely its incident coordinates.
The other two terminals keep their original ports. -/
abbrev Block (L : Layout) (K : Type*) := Port L ab → Port L ac → Port L aa → K

noncomputable def Respects {K : Type*} (v : Option H) (f : Block N.base K) : Prop :=
  ∀ i j u i' j' u',
    (∀ t, N.p t.val = v → i t = i' t) →
    (∀ t, N.p t.val = v → j t = j' t) →
    (∀ t, N.p t.val = v ∨ N.q t.val = v → u t = u' t) →
    f i j u = f i' j' u'

structure Factors (K : Type*) where
  active : Local N.base K
  hidden : H → Block N.base K
  atA : ∀ x, Respects N none (active.A x)
  atH : ∀ h, Respects N (some h) (hidden h)

variable {N} {K : Type*} [CommSemiring K] [Fintype H]

noncomputable def evalNet (F : Factors N K) (x y z : Fin 4) :=
  ∑ f : All N.base,
    let g := restrictAll N.base f
    (F.active.A x (g ab) (g ac) (g aa) * F.active.B y (g ab) (g bc) (g bb) *
      F.active.C z (g ac) (g bc) (g cc)) * ∏ h, F.hidden h (g ab) (g ac) (g aa)

noncomputable def collapse (F : Factors N K) : Local N.base K :=
  ⟨fun x i j u => F.active.A x i j u * ∏ h, F.hidden h i j u,F.active.B,F.active.C⟩

omit [DecidableEq H] in
theorem collapse_tensor (F : Factors N K) : evalNet F = raw (collapse F) := by
  funext x y z
  unfold evalNet raw
  apply Finset.sum_congr rfl
  intro f _
  simp only [collapse]
  ac_rfl

noncomputable def direct {L : Layout} (V : Local L K) :
    Factors (⟨L,fun _ => none,fun _ => none⟩ : Net H) K where
  active := V
  hidden := fun _ _ _ _ => 1
  atA := by
    intro x i j u i' j' u' hi hj hu
    have ei : i = i' := funext fun t => hi t rfl
    have ej : j = j' := funext fun t => hj t rfl
    have eu : u = u' := funext fun t => hu t (Or.inl rfl)
    rw [ei,ej,eu]
  atH := by intro h i j u i' j' u' _ _ _; rfl

omit [DecidableEq H] in
theorem direct_tensor {L : Layout} (V : Local L K) : evalNet (direct (H := H) V) = raw V := by
  funext x y z
  simp [evalNet,direct,raw]


variable (G : Graph H) {T : Fin 4 → Fin 4 → Fin 4 → K} {d : ℕ}

noncomputable def Within (G : Graph H) (S : Fin 4 → Fin 4 → Fin 4 → K) (budget : ℕ) :=
  ∃ (M : Net H) (F : Factors M K), Allowed M G ∧ evalNet F = S ∧ price M ≤ budget

/-- No triangle hypothesis is needed for this direction. -/
theorem lower (h : Within G T d) :
    ∃ (L : Layout) (V : Local L K), raw V = T ∧ cost L ≤ d := by
  obtain ⟨M,F,_,hF,hM⟩ := h
  exact ⟨M.base,collapse F,(collapse_tensor F).symm.trans hF,(collapse_price M).trans hM⟩

theorem within_iff (hg : Hosts G) :
    Within G T d ↔ ∃ (L : Layout) (V : Local L K), raw V = T ∧ cost L ≤ d := by
  refine ⟨lower G,?_⟩
  rintro ⟨L,V,hV,hL⟩
  exact ⟨_,direct V,direct_allowed G hg L,(direct_tensor V).trans hV,
    (direct_price L).trans_le hL⟩

noncomputable def Exact (G : Graph H) (S : Fin 4 → Fin 4 → Fin 4 → K) (p : ℕ) :=
  (∃ (M : Net H) (F : Factors M K), Allowed M G ∧ evalNet F = S ∧ price M = p) ∧
  ∀ (M : Net H) (F : Factors M K), Allowed M G → evalNet F = S → p ≤ price M

theorem optimum_iff (hg : Hosts G) : Exact G T d ↔ Opt T d := by
  constructor
  · intro h
    have lo : ∀ (L : Layout) (V : Local L K), raw V = T → d ≤ cost L := by
      intro L V hv
      exact (h.2 _ (direct V) (direct_allowed G hg L) ((direct_tensor V).trans hv)).trans_eq
        (direct_price L)
    obtain ⟨M,F,_,ht,hd⟩ := h.1
    have he := (collapse_tensor F).symm.trans ht
    exact ⟨⟨_,collapse F,le_antisymm ((collapse_price M).trans_eq hd) (lo _ _ he),he⟩,lo⟩
  · intro h
    obtain ⟨L,V,hd,ht⟩ := h.1
    refine ⟨⟨_,direct V,direct_allowed G hg L,(direct_tensor V).trans ht,
      (direct_price L).trans hd⟩,?_⟩
    intro M F _ hF
    exact (h.2 _ (collapse F) ((collapse_tensor F).symm.trans hF)).trans (collapse_price M)

noncomputable def logPrice (M : Net H) : ℝ :=
  ∑ i, if (ends M i).1 = (ends M i).2 then 0 else Real.log (M.base.dim i)

omit [Fintype H] in
theorem log_price_eq (M : Net H) : logPrice M = Real.log (price M) := by
  unfold price logPrice
  rw [Nat.cast_prod,Real.log_prod]
  · apply Finset.sum_congr rfl
    intro i _
    split <;> simp
  · intro i _
    split
    · simp
    · exact_mod_cast (M.base.pos i).ne'

noncomputable def LogExact (G : Graph H) (S : Fin 4 → Fin 4 → Fin 4 → K) (r : ℝ) :=
  (∃ (M : Net H) (F : Factors M K), Allowed M G ∧ evalNet F = S ∧ logPrice M = r) ∧
  ∀ (M : Net H) (F : Factors M K), Allowed M G → evalNet F = S → r ≤ logPrice M

theorem log_exact (h : Exact G T d) : LogExact G T (Real.log d) := by
  obtain ⟨M,F,hm,hf,rfl⟩ := h.1
  refine ⟨⟨M,F,hm,hf,log_price_eq M⟩,?_⟩
  intro N U hn hu
  rw [log_price_eq]
  have hp := (cost_pos M.base).trans_le (collapse_price M)
  exact Real.log_le_log (by exact_mod_cast hp) (Nat.cast_le.mpr (h.2 N U hn hu))

variable (R : Type*) [CommRing R] [Nontrivial R]

theorem separation (hg : Hosts G) :
    cutsFour (epr R) ∧ cutsFour (diagonal R) ∧
    Exact G (epr R) 8 ∧ Exact G (diagonal R) 16 ∧
    LogExact G (epr R) (Real.log 8) ∧ LogExact G (diagonal R) (Real.log 16) := by
  obtain ⟨u,v,e,g,_⟩ := Ordinary.separation R
  have e' := (optimum_iff G hg).mpr e
  have g' := (optimum_iff G hg).mpr g
  exact ⟨u,v,e',g',by simpa using log_exact G e',by simpa using log_exact G g'⟩

theorem no_rank_formula (hg : Hosts G) :
    ¬ ∃ f : ℕ → ℕ → ℕ → ℕ, ∀ S : Fin 4 → Fin 4 → Fin 4 → R,
      Exact G S (f (flatA S).rank (flatB S).rank (flatC S).rank) := by
  rintro ⟨f,h⟩
  exact Ordinary.no_rank_formula R ⟨f,fun S => (optimum_iff G hg).mp (h S)⟩

end TriangleGap.Terminals
