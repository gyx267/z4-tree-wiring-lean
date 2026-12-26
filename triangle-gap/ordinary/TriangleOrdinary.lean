import TriangleSeparation
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Exact normalization of ordinary wire lists on three sites.
Positions are distinct wire IDs, even when endpoint tags and widths repeat. -/
noncomputable section
open scoped BigOperators
namespace TriangleGap.Ordinary

inductive Tag where
  | ab | ac | bc | aa | bb | cc
  deriving DecidableEq
open Tag

structure Layout where
  n : ℕ
  kind : Fin n → Tag
  dim : Fin n → ℕ
  pos : ∀ i, 0 < dim i

variable (L : Layout)

abbrev All := (i : Fin L.n) → Fin (L.dim i)
abbrev Port (t : Tag) := (i : {i // L.kind i = t}) → Fin (L.dim i.val)

noncomputable def width (t : Tag) : ℕ := ∏ i, if L.kind i = t then L.dim i else 1

theorem port_card (t : Tag) : Fintype.card (Port L t) = width L t := by
  unfold Port width
  rw [Fintype.card_pi, ← Finset.prod_filter]
  simp only [Fintype.card_fin]
  exact (Finset.prod_subtype _ (p := fun i => L.kind i = t) (by simp) L.dim).symm

noncomputable def code (t : Tag) : Port L t ≃ Fin (width L t) :=
  Fintype.equivFinOfCardEq (port_card L t)

theorem width_pos (t : Tag) : 0 < width L t := by
  apply Finset.prod_pos
  intro i _
  split
  · exact L.pos i
  · decide

noncomputable def charged : Tag → Bool
  | ab | ac | bc => true
  | _ => false

noncomputable def factor (i : Fin L.n) := if charged (L.kind i) then L.dim i else 1
noncomputable def cost := ∏ i, factor L i
noncomputable def logCost := ∑ i, if charged (L.kind i) then Real.log (L.dim i) else 0

theorem cost_eq : cost L = width L ab * width L ac * width L bc := by
  unfold cost width
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  unfold factor
  cases L.kind i <;> simp [charged]

theorem logCost_eq : logCost L = Real.log (cost L) := by
  unfold cost logCost
  rw [Nat.cast_prod, Real.log_prod]
  · apply Finset.sum_congr rfl
    intro i _
    unfold factor
    split <;> simp
  · intro i _
    have hi := L.pos i
    unfold factor
    split
    · exact_mod_cast hi.ne'
    · simp

noncomputable def restrictAll : All L ≃ ((t : Tag) → Port L t) where
  toFun f _ i := f i.val
  invFun g i := g (L.kind i) ⟨i,rfl⟩
  left_inv _ := rfl
  right_inv g := by
    funext t i
    obtain ⟨i,rfl⟩ := i
    rfl

abbrev Six := Port L ab × Port L ac × Port L bc × Port L aa × Port L bb × Port L cc

noncomputable def six : ((t : Tag) → Port L t) ≃ Six L where
  toFun g := (g ab,g ac,g bc,g aa,g bb,g cc)
  invFun p t := match t with
    | ab => p.1
    | ac => p.2.1
    | bc => p.2.2.1
    | aa => p.2.2.2.1
    | bb => p.2.2.2.2.1
    | cc => p.2.2.2.2.2
  left_inv g := by funext t; cases t <;> rfl
  right_inv _ := rfl

variable {K : Type*}

structure Local (K : Type*) where
  A : Fin 4 → Port L ab → Port L ac → Port L aa → K
  B : Fin 4 → Port L ab → Port L bc → Port L bb → K
  C : Fin 4 → Port L ac → Port L bc → Port L cc → K

variable {L} [CommSemiring K] (U : Local L K)

noncomputable def raw (x y z : Fin 4) : K :=
  ∑ f : All L,
    U.A x (restrictAll L f ab) (restrictAll L f ac) (restrictAll L f aa) *
    U.B y (restrictAll L f ab) (restrictAll L f bc) (restrictAll L f bb) *
    U.C z (restrictAll L f ac) (restrictAll L f bc) (restrictAll L f cc)

noncomputable def packA (x : Fin 4) (i : Fin (width L ab)) (j : Fin (width L ac)) :=
  ∑ u, U.A x ((code L ab).symm i) ((code L ac).symm j) u
noncomputable def packB (y : Fin 4) (i : Fin (width L ab)) (k : Fin (width L bc)) :=
  ∑ v, U.B y ((code L ab).symm i) ((code L bc).symm k) v
noncomputable def packC (z : Fin 4) (j : Fin (width L ac)) (k : Fin (width L bc)) :=
  ∑ w, U.C z ((code L ac).symm j) ((code L bc).symm k) w

theorem normalize : raw U = contract (packA U) (packB U) (packC U) := by
  funext x y z
  let H : Six L → K := fun ⟨i,j,k,u,v,w⟩ => U.A x i j u * U.B y i k v * U.C z j k w
  have h : raw U x y z = ∑ p, H p :=
    Fintype.sum_equiv ((restrictAll L).trans (six L)) _ H (by intro f; rfl)
  rw [h]
  simp only [Six, Fintype.sum_prod_type, H, contract]
  apply Fintype.sum_equiv (code L ab)
  intro i
  apply Fintype.sum_equiv (code L ac)
  intro j
  apply Fintype.sum_equiv (code L bc)
  intro k
  simp only [packA, packB, packC, Equiv.symm_apply_apply]
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum _ _ (U.A x i j u), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.mul_sum]


theorem cut_ranks {R : Type*} [CommRing R] (V : Local L R) :
    (flatA (raw V)).rank = (flatA (contract (packA V) (packB V) (packC V))).rank ∧
    (flatB (raw V)).rank = (flatB (contract (packA V) (packB V) (packC V))).rank ∧
    (flatC (raw V)).rank = (flatC (contract (packA V) (packB V) (packC V))).rank := by
  rw [normalize V]
  exact ⟨rfl,rfl,rfl⟩

noncomputable def zeroPort (L : Layout) (t : Tag) : Port L t := fun i => ⟨0,L.pos i.val⟩

/-- Select one assignment for each private loop bundle. No division by loop sizes. -/
theorem lift_arrays
    (A : Fin 4 → Fin (width L ab) → Fin (width L ac) → K)
    (B : Fin 4 → Fin (width L ab) → Fin (width L bc) → K)
    (C : Fin 4 → Fin (width L ac) → Fin (width L bc) → K) :
    ∃ V : Local L K, raw V = contract A B C := by
  classical
  let V : Local L K :=
    ⟨fun x i j u => if u = zeroPort L aa then A x (code L ab i) (code L ac j) else 0,
     fun y i k v => if v = zeroPort L bb then B y (code L ab i) (code L bc k) else 0,
     fun z j k w => if w = zeroPort L cc then C z (code L ac j) (code L bc k) else 0⟩
  refine ⟨V, ?_⟩
  have ha : packA V = A := by funext x i j; simp [packA,V]
  have hb : packB V = B := by funext y i k; simp [packB,V]
  have hc : packC V = C := by funext z j k; simp [packC,V]
  rw [normalize,ha,hb,hc]

noncomputable def Feasible (T : Fin 4 → Fin 4 → Fin 4 → K) (a b c : ℕ) : Prop :=
  ∃ (A : Fin 4 → Fin a → Fin b → K) (B : Fin 4 → Fin a → Fin c → K)
    (C : Fin 4 → Fin b → Fin c → K), contract A B C = T

theorem fixed_layout (L : Layout) (T : Fin 4 → Fin 4 → Fin 4 → K) :
    (∃ V : Local L K, raw V = T) ↔ Feasible T (width L ab) (width L ac) (width L bc) := by
  constructor
  · rintro ⟨V,rfl⟩
    exact ⟨_,_,_,(normalize V).symm⟩
  · rintro ⟨A,B,C,rfl⟩
    exact lift_arrays A B C

noncomputable def three {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : Layout :=
  ⟨3, ![ab,ac,bc], ![a,b,c], by intro i; fin_cases i <;> assumption⟩

theorem attainable (T : Fin 4 → Fin 4 → Fin 4 → K) (d : ℕ) :
    (∃ (L : Layout) (V : Local L K), cost L = d ∧ raw V = T) ↔
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a*b*c = d ∧ Feasible T a b c := by
  constructor
  · rintro ⟨L,V,h,e⟩
    exact ⟨_,_,_,width_pos L ab,width_pos L ac,width_pos L bc,(cost_eq L).symm.trans h,
      (fixed_layout L T).mp ⟨V,e⟩⟩
  · rintro ⟨a,b,c,ha,hb,hc,rfl,h⟩
    let M := three ha hb hc
    have ea : width M ab = a := by simp [M,three,width,Fin.prod_univ_succ]
    have eb : width M ac = b := by simp [M,three,width,Fin.prod_univ_succ]
    have ec : width M bc = c := by simp [M,three,width,Fin.prod_univ_succ]
    have hM : Feasible T (width M ab) (width M ac) (width M bc) := by rw [ea,eb,ec]; exact h
    obtain ⟨V,hV⟩ := (fixed_layout M T).mpr hM
    exact ⟨M,V,by rw [cost_eq,ea,eb,ec],hV⟩


noncomputable def Opt (T : Fin 4 → Fin 4 → Fin 4 → K) (d : ℕ) : Prop :=
  (∃ (L : Layout) (V : Local L K), cost L = d ∧ raw V = T) ∧
  ∀ (L : Layout) (V : Local L K), raw V = T → d ≤ cost L

noncomputable def LogOpt (T : Fin 4 → Fin 4 → Fin 4 → K) (r : ℝ) : Prop :=
  (∃ (L : Layout) (V : Local L K), logCost L = r ∧ raw V = T) ∧
  ∀ (L : Layout) (V : Local L K), raw V = T → r ≤ logCost L

variable {T : Fin 4 → Fin 4 → Fin 4 → K} {d : ℕ}

theorem transfer (h : ProductOptimum T d) : Opt T d := by
  constructor
  · obtain ⟨a,b,c,A,B,C,ha,hb,hc,hd,H⟩ := h.1
    exact (attainable T d).mpr ⟨a,b,c,ha,hb,hc,hd,A,B,C,funext fun x =>
      funext fun y => funext fun z => H x y z⟩
  · intro M V hv
    rw [cost_eq]
    exact h.2 (packA V) (packB V) (packC V) (by intro x y z; rw [← normalize V,hv])

/-- The group's lower-bound clause admits zero widths. They cannot realize a nonzero tensor. -/
theorem opt_iff (hT : T ≠ 0) : Opt T d ↔ ProductOptimum T d := by
  refine ⟨fun h => ?_,transfer⟩
  constructor
  · obtain ⟨a,b,c,ha,hb,hc,hd,A,B,C,e⟩ := (attainable T d).mp h.1
    exact ⟨a,b,c,A,B,C,ha,hb,hc,hd,by intro x y z; rw [e]⟩
  · intro a b c A B C H
    have e : contract A B C = T := funext fun x => funext fun y => funext fun z => H x y z
    have ha : a ≠ 0 := by
      rintro rfl
      apply hT
      rw [← e]; funext x y z; simp [contract]
    have hb : b ≠ 0 := by
      rintro rfl
      apply hT
      rw [← e]; funext x y z; simp [contract]
    have hc : c ≠ 0 := by
      rintro rfl
      apply hT
      rw [← e]; funext x y z; simp [contract]
    obtain ⟨M,V,hm,hv⟩ := (attainable T (a*b*c)).mpr
      ⟨a,b,c,Nat.pos_of_ne_zero ha,Nat.pos_of_ne_zero hb,Nat.pos_of_ne_zero hc,rfl,A,B,C,e⟩
    exact (h.2 M V hv).trans_eq hm

theorem cost_pos (M : Layout) : 0 < cost M := by
  rw [cost_eq]
  exact Nat.mul_pos (Nat.mul_pos (width_pos _ _) (width_pos _ _)) (width_pos _ _)

theorem log_transfer (h : Opt T d) : LogOpt T (Real.log d) := by
  obtain ⟨M,V,rfl,hV⟩ := h.1
  refine ⟨⟨M,V,logCost_eq M,hV⟩,?_⟩
  intro N W hW
  rw [logCost_eq]
  exact Real.log_le_log (by exact_mod_cast cost_pos M) (Nat.cast_le.mpr (h.2 N W hW))

/-- An actual boundary counterexample to dropping the nonzero-target condition above. -/
theorem zero_exception (K : Type*) [CommSemiring K] :
    Opt (0 : Fin 4 → Fin 4 → Fin 4 → K) 1 ∧
    ¬ ProductOptimum (0 : Fin 4 → Fin 4 → Fin 4 → K) 1 := by
  constructor
  · refine ⟨(attainable _ _).mpr ⟨1,1,1,by decide,by decide,by decide,rfl,0,0,0,?_⟩,
      fun M _ _ => cost_pos M⟩
    funext x y z
    simp [contract]
  · intro h
    have bad := h.2 (0 : Fin 4 → Fin 0 → Fin 1 → K) (0 : Fin 4 → Fin 0 → Fin 1 → K) 0 (by intro x y z; simp [contract])
    exact (by decide : ¬ (1 ≤ 0 * 1 * 1)) bad

variable (R : Type*) [CommRing R] [Nontrivial R]

theorem separation :
    cutsFour (epr R) ∧ cutsFour (diagonal R) ∧
    Opt (epr R) 8 ∧ Opt (diagonal R) 16 ∧
    LogOpt (epr R) (Real.log 8) ∧ LogOpt (diagonal R) (Real.log 16) := by
  obtain ⟨u,v,e,g⟩ := triangle_separation R
  exact ⟨u,v,transfer e,transfer g,by simpa using log_transfer (transfer e),
    by simpa using log_transfer (transfer g)⟩

theorem no_rank_formula :
    ¬ ∃ f : ℕ → ℕ → ℕ → ℕ, ∀ S : Fin 4 → Fin 4 → Fin 4 → R,
      Opt S (f (flatA S).rank (flatB S).rank (flatC S).rank) := by
  rintro ⟨f,h⟩
  obtain ⟨⟨ea,eb,ec⟩,⟨da,db,dc⟩,e,g,_⟩ := separation R
  have he := h (epr R)
  have hg := h (diagonal R)
  rw [ea,eb,ec] at he
  rw [da,db,dc] at hg
  obtain ⟨M,V,hm,hv⟩ := e.1
  obtain ⟨N,W,hn,hw⟩ := hg.1
  exact (by decide : ¬ (16 ≤ 8)) (((g.2 N W hw).trans_eq hn).trans ((he.2 M V hv).trans_eq hm))

end TriangleGap.Ordinary
