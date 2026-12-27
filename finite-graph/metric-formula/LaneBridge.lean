import PlacementLower
import LowerPrice

/-! AI-developed bridge from a unit-lane graph certificate to the ordinary Net. -/
noncomputable section
open scoped BigOperators Classical
namespace TriangleGap.Branch.Placement

variable (N : Net) (k : N.E → ℕ)

/-- Expand positive capacities into separately indexed parallel lanes. -/
noncomputable def lanes : Net where
  V := N.V
  E := Σ e : N.E, Fin (k e)
  G := fun v e => N.G v e.1
  pos := N.pos

/-- Forget lane indices, retaining exactly the support on original edges. -/
noncomputable def project (S : Finset (lanes N k).E) : Finset N.E :=
  S.image (fun a : Σ e : N.E, Fin (k e) => a.1)

theorem project_reach {S : Finset (lanes N k).E} {x y : N.V}
    (h : Reach (lanes N k) S x y) : Reach N (project N k S) x y := by
  obtain ⟨n,z⟩ := h
  refine ⟨n,?_⟩
  induction z using @Walk.rec (lanes N k) S x with
  | nil => exact .nil
  | step z a ha hb hc ih =>
    exact .step ih a.1 (Finset.mem_image.mpr ⟨a,ha,rfl⟩) hb hc

theorem project_spans {S : Finset (lanes N k).E}
    (h : Spans (lanes N k) S) : Spans N (project N k S) :=
  fun i j => project_reach N k (h i j)

theorem project_serves {W : N.V} {S : Key → Finset (lanes N k).E}
    (h : Serves (lanes N k) W S) : Serves N W (fun i => project N k (S i)) :=
  fun j i hj => project_reach N k (h j i hj)

theorem project_hit_le (S : Finset (lanes N k).E) (e : N.E) :
    hit (project N k S) e ≤ ∑ i : Fin (k e), hit S ⟨e,i⟩ := by
  unfold hit
  by_cases he : e ∈ project N k S
  · obtain ⟨⟨a,i⟩,hi,eq⟩ := Finset.mem_image.mp he
    change a = e at eq
    subst a
    rw [if_pos he]
    exact (show 1 = (if (⟨e,i⟩ : (lanes N k).E) ∈ S then 1 else 0) by simp [hi]).le.trans
      (Finset.single_le_sum (f := fun j : Fin (k e) => if (⟨e,j⟩ : (lanes N k).E) ∈ S then 1 else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  · simp [he]

/-- Projecting simultaneous supports uses no more original-edge slots
than the number of lanes, even when multiple lanes of a support lie on
one edge. -/
theorem project_cap {I : Type} [Fintype I] (S : I → Finset (lanes N k).E)
    (h : ∀ a, (∑ i, hit (S i) a) ≤ 1) (e : N.E) :
    (∑ i, hit (project N k (S i)) e) ≤ k e := by
  calc
    _ ≤ ∑ i, ∑ j : Fin (k e), hit (S i) ⟨e,j⟩ :=
      Finset.sum_le_sum (fun i _ => project_hit_le N k (S i) e)
    _ = ∑ j : Fin (k e), ∑ i, hit (S i) ⟨e,j⟩ := Finset.sum_comm
    _ ≤ ∑ _ : Fin (k e), 1 := Finset.sum_le_sum (fun j _ => h ⟨e,j⟩)
    _ = k e := by simp

theorem project_witness (h : Witness (lanes N k) (fun _ => 1)) : Witness N k := by
  rcases h with ⟨P,Q,p,q,cap⟩|⟨W,S,s,cap⟩
  · refine Or.inl ⟨project N k P,project N k Q,project_spans N k p,project_spans N k q,?_⟩
    intro e
    let T : Fin 2 → Finset (lanes N k).E := ![P,Q]
    have hT : ∀ a, (∑ i, hit (T i) a) ≤ 1 := by
      intro a
      simpa [Fin.sum_univ_two,T] using cap a
    simpa [Fin.sum_univ_two,T] using project_cap N k T hT e
  · refine Or.inr ⟨W,(fun i => project N k (S i)),project_serves N k s,?_⟩
    intro e
    have hS : ∀ a, (∑ i, hit (S i) a) ≤ 1 := by
      intro a
      simpa [Key,Fin.sum_univ_three] using cap a
    simpa [Key,Fin.sum_univ_three] using project_cap N k S hS e

namespace LaneCut
open Lower

variable (l r : N.E → N.V)

noncomputable def left (a : (lanes N k).E) : N.V := l a.1
noncomputable def right (a : (lanes N k).E) : N.V := r a.1

theorem ends (h : ∀ v e, N.G v e ↔ v = l e ∨ v = r e) :
    ∀ v a, (lanes N k).G v a ↔ v = left N k l a ∨ v = right N k r a :=
  fun v a => h v a.1

theorem lane_cap {C : Type} [DecidableEq C] (c : N.V → C) :
    cap (left N k l) (right N k r) (fun _ => 1) c = cap l r k c := by
  unfold cap
  change (∑ a : Σ e : N.E, Fin (k e), mark (c (l a.1)) (c (r a.1)) * 1) = _
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro e _
  simp [left,right,nsmul_eq_mul,Nat.mul_comm]

theorem cuts (h : UnitCuts l r N.pos k) :
    UnitCuts (left N k l) (right N k r) (lanes N k).pos (fun _ => 1) := by
  refine ⟨fun _ => (by decide : 1 ≤ 2),?_,?_⟩
  · intro c hc
    rw [lane_cap]
    exact h.2.1 c hc
  · intro c hc
    rw [lane_cap]
    exact h.2.2 c hc

end LaneCut

open RealDistance

variable {N k}
variable {l r : N.E → N.V}

/-- The sole remaining combinatorial premise: every unit graph obtained
by expanding an admissible bounded capacity admits a structural witness.
No ordinary tensor-realization or cost statement is assumed. -/
noncomputable def HasLaneWitness (l r : N.E → N.V) : Prop :=
  ∀ k : N.E → ℕ, Lower.UnitCuts l r N.pos k →
    Witness (lanes N k) (fun _ => 1)

/-- A graph certificate defined entirely on original vertices/edges
and unit parallel lanes implies the exact formula for actual Net tables. -/
theorem exact_of_lane_witness (h : HasLaneWitness (N := N) l r)
    (ends : ∀ v e, N.G v e ↔ v = l e ∨ v = r e)
    (w : N.E → ℝ) (hw : ∀ e, 0 ≤ w e) (hc : Connected N)
    (R : Type*) [CommRing R] [Nontrivial R] :
    OptCost N (diagonal R) w
      (formula (RealDistance.dist N w hc) (N.pos 0) (N.pos 1) (N.pos 2)) ∧
    ∃ D, (∀ e, D e = 1 ∨ D e = 2 ∨ D e = 4) ∧ Fits N (diagonal R) D ∧
      Charge N w D = formula (RealDistance.dist N w hc) (N.pos 0) (N.pos 1) (N.pos 2) := by
  have bin : Binary N := by
    intro e a b c ha hb hc'
    rcases (ends a e).mp ha with rfl|rfl <;>
      rcases (ends b e).mp hb with rfl|rfl <;>
      rcases (ends c e).mp hc' with rfl|rfl <;> simp
  apply exact_of_lower N w hw hc R
  intro p hp
  obtain ⟨k,hk,le⟩ := Lower.round_priced ends hw hp
  exact (Witness.lower N bin w hw hc (project_witness N k (h k hk))).trans le

namespace ConnectedReduction
open Lower

variable (N : Net) (l r : N.E → N.V)
variable (ends : ∀ v e, N.G v e ↔ v = l e ∨ v = r e)

noncomputable def inComp (v : N.V) : Prop := Reach N Finset.univ (N.pos 0) v

theorem root_in : inComp N (N.pos 0) := ⟨0,.nil⟩

include ends in
theorem edge_same_comp (e : N.E) : inComp N (l e) ↔ inComp N (r e) := by
  constructor
  · intro h
    exact h.step e (Finset.mem_univ e) ((ends _ e).mpr (Or.inl rfl))
      ((ends _ e).mpr (Or.inr rfl))
  · intro h
    exact h.step e (Finset.mem_univ e) ((ends _ e).mpr (Or.inr rfl))
      ((ends _ e).mpr (Or.inl rfl))

include ends in
theorem terminals_in (h : UnitCuts l r N.pos (fun _ => 1)) (j : Key) :
    inComp N (N.pos j) := by
  by_contra hj
  let c : N.V → Bool := fun v => decide (inComp N v)
  have sep : c (N.pos 0) ≠ c (N.pos j) := by
    simp [c,root_in N,hj]
  have lb := h.2.1 c (split_from_separation c ⟨0,j,sep⟩)
  have eq (e : N.E) : c (l e) = c (r e) := by
    simp [c,edge_same_comp N l r ends e]
  have z : cap l r (fun _ => 1) c = 0 := by
    simp [cap,mark,eq]
  rw [z] at lb
  omega

noncomputable def KeepEdge (e : N.E) : Prop :=
  inComp N (l e) ∧ inComp N (r e) ∧ l e ≠ r e

variable (t : ∀ j, inComp N (N.pos j))

/-- Terminal-bearing component with loops removed. -/
noncomputable def trim : Net where
  V := Subtype (inComp N)
  E := Subtype (KeepEdge N l r)
  G := fun v e => N.G v.1 e.1
  pos := fun j => ⟨N.pos j,t j⟩

noncomputable def tl (e : (trim N l r t).E) : (trim N l r t).V := ⟨l e.1,e.2.1⟩
noncomputable def tr (e : (trim N l r t).E) : (trim N l r t).V := ⟨r e.1,e.2.2.1⟩

include ends in
theorem trim_ends : ∀ v e, (trim N l r t).G v e ↔
    v = tl N l r t e ∨ v = tr N l r t e := by
  intro v e
  change N.G v.1 e.1 ↔ _
  rw [ends]
  constructor
  · rintro (h|h)
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  · rintro (h|h)
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (congrArg Subtype.val h)

theorem trim_loopless (e : (trim N l r t).E) :
    tl N l r t e ≠ tr N l r t e := by
  intro he
  exact e.2.2.2 (congrArg Subtype.val he)

include ends in
theorem lift_reach {x y : N.V} (hx : inComp N x)
    (p : Reach N Finset.univ x y) :
    ∃ hy : inComp N y,
      Reach (trim N l r t) Finset.univ ⟨x,hx⟩ ⟨y,hy⟩ := by
  obtain ⟨n,z⟩ := p
  induction z with
  | nil => exact ⟨hx,0,.nil⟩
  | @step u v m z e he ha hb ih =>
    obtain ⟨hz,q⟩ := ih
    have hy := hz.step e (Finset.mem_univ e) ha hb
    by_cases neq : l e ≠ r e
    · have hl : inComp N (l e) := hz.step e (Finset.mem_univ e) ha ((ends _ e).mpr (Or.inl rfl))
      have hr : inComp N (r e) := hz.step e (Finset.mem_univ e) ha ((ends _ e).mpr (Or.inr rfl))
      exact ⟨hy,q.step ⟨e,hl,hr,neq⟩ (Finset.mem_univ _) ha hb⟩
    · have same : u = v := by
        replace neq : l e = r e := not_ne_iff.mp neq
        rcases (ends _ e).mp ha with h|h <;> rcases (ends _ e).mp hb with h'|h' <;> simp_all
      -- same is equality of endpoints, and subtypes inherit it.
      have eq : (⟨u,hz⟩ : (trim N l r t).V) = ⟨v,hy⟩ := Subtype.ext same
      exact ⟨hy,eq ▸ q⟩

include ends in
theorem trim_connected : Connected (trim N l r t) := by
  intro x y
  rcases x with ⟨x,hx⟩
  rcases y with ⟨y,hy⟩
  exact (lift_reach N l r ends t hx (hx.rev.trans hy)).choose_spec

noncomputable def extendColor {C : Type} (c : (trim N l r t).V → C) (v : N.V) : C :=
  if hv : inComp N v then c ⟨v,hv⟩ else c ((trim N l r t).pos 0)

theorem extendColor_pos {C : Type} (c : (trim N l r t).V → C) (j : Key) :
    extendColor N l r t c (N.pos j) = c ((trim N l r t).pos j) := by
  simp [extendColor,t j]
  rfl

include ends in
theorem discarded_zero {C : Type} [DecidableEq C] (c : (trim N l r t).V → C)
    (e : N.E) (he : ¬ KeepEdge N l r e) :
    mark (extendColor N l r t c (l e)) (extendColor N l r t c (r e)) = 0 := by
  by_cases hl : inComp N (l e)
  · have hr := (edge_same_comp N l r ends e).mp hl
    have eq : l e = r e := by
      by_contra hn
      exact he ⟨hl,hr,hn⟩
    simp [eq,mark]
  · have hr : ¬ inComp N (r e) := fun h => hl ((edge_same_comp N l r ends e).mpr h)
    simp [extendColor,hl,hr,mark]

include ends in
theorem trim_cap {C : Type} [DecidableEq C] (c : (trim N l r t).V → C) :
    cap (tl N l r t) (tr N l r t) (fun _ => 1) c =
      cap l r (fun _ => 1) (extendColor N l r t c) := by
  let f := fun e => mark (extendColor N l r t c (l e)) (extendColor N l r t c (r e))
  have hsum := Fintype.sum_subtype_add_sum_subtype (KeepEdge N l r) f
  have z : (∑ e : {e // ¬ KeepEdge N l r e}, f e.val) = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    exact discarded_zero N l r ends t c e.val e.2
  rw [z,add_zero] at hsum
  unfold cap
  simp only [mul_one]
  change (∑ e : Subtype (KeepEdge N l r), _) = ∑ e, f e
  rw [← hsum]
  apply Finset.sum_congr rfl
  intro e _
  simp [f,extendColor,tl,tr,e.2.1,e.2.2.1]

include ends in
theorem trim_cuts (h : UnitCuts l r N.pos (fun _ => 1)) :
    UnitCuts (tl N l r t) (tr N l r t) (trim N l r t).pos (fun _ => 1) := by
  refine ⟨fun _ => (by decide : 1 ≤ 2),?_,?_⟩
  · intro c hc
    rw [trim_cap N l r ends t]
    apply h.2.1
    obtain ⟨i,hi⟩ := hc
    exact ⟨i,fun j => by simpa only [extendColor_pos] using hi j⟩
  · intro c hc
    rw [trim_cap N l r ends t]
    apply h.2.2
    intro j
    simpa only [extendColor_pos] using hc j

noncomputable def restore (S : Finset (trim N l r t).E) : Finset N.E :=
  S.image (fun e : Subtype (KeepEdge N l r) => e.1)

theorem restore_reach {S : Finset (trim N l r t).E} {x y : (trim N l r t).V}
    (h : Reach (trim N l r t) S x y) : Reach N (restore N l r t S) x.1 y.1 := by
  obtain ⟨n,z⟩ := h
  refine ⟨n,?_⟩
  induction z using @Walk.rec (trim N l r t) S x with
  | nil => exact .nil
  | step z a ha hb hc ih =>
    exact .step ih a.1 (Finset.mem_image.mpr ⟨a,ha,rfl⟩) hb hc

theorem restore_spans {S : Finset (trim N l r t).E}
    (h : Spans (trim N l r t) S) : Spans N (restore N l r t S) :=
  fun i j => restore_reach N l r t (h i j)

theorem restore_serves {W : (trim N l r t).V} {S : Key → Finset (trim N l r t).E}
    (h : Serves (trim N l r t) W S) : Serves N W.1 (fun i => restore N l r t (S i)) :=
  fun j i hj => restore_reach N l r t (h j i hj)

theorem restore_hit (S : Finset (trim N l r t).E) (e : N.E)
    (he : KeepEdge N l r e) :
    hit (restore N l r t S) e = hit S ⟨e,he⟩ := by
  have eq : e ∈ restore N l r t S ↔ (⟨e,he⟩ : (trim N l r t).E) ∈ S := by
    constructor
    · intro h
      obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp h
      change a.1 = e at eq
      exact (Subtype.ext eq : a = ⟨e,he⟩) ▸ ha
    · intro h
      exact Finset.mem_image.mpr ⟨⟨e,he⟩,h,rfl⟩
  simp [hit,eq]

theorem restore_hit_zero (S : Finset (trim N l r t).E) (e : N.E)
    (he : ¬ KeepEdge N l r e) :
    hit (restore N l r t S) e = 0 := by
  have no : e ∉ restore N l r t S := by
    intro h
    obtain ⟨a,_,eq⟩ := Finset.mem_image.mp h
    change a.1 = e at eq
    exact he (eq ▸ a.2)
  simp [hit,no]

theorem restore_witness (h : Witness (trim N l r t) (fun _ => 1)) :
    Witness N (fun _ => 1) := by
  rcases h with ⟨P,Q,p,q,cap⟩|⟨W,S,s,cap⟩
  · refine Or.inl ⟨restore N l r t P,restore N l r t Q,restore_spans N l r t p,
      restore_spans N l r t q,?_⟩
    intro e
    by_cases he : KeepEdge N l r e
    · rw [restore_hit N l r t P e he,restore_hit N l r t Q e he]
      exact cap ⟨e,he⟩
    · simp [restore_hit_zero N l r t _ e he]
  · refine Or.inr ⟨W.1,(fun i => restore N l r t (S i)),restore_serves N l r t s,?_⟩
    intro e
    by_cases he : KeepEdge N l r e
    · simp only [restore_hit N l r t _ e he]
      exact cap ⟨e,he⟩
    · simp [restore_hit_zero N l r t _ e he]

end ConnectedReduction

/-- Ordinary graphs need only a connected loopless graph witness theorem.
Terminal positions are allowed to coincide. -/
noncomputable def ConnectedUnitWitness : Prop :=
  ∀ (M : Net) (a b : M.E → M.V),
    (∀ v e, M.G v e ↔ v = a e ∨ v = b e) →
    (∀ e, a e ≠ b e) → Connected M →
    Lower.UnitCuts a b M.pos (fun _ => 1) →
    Witness M (fun _ => 1)

theorem unit_witness_of_connected (theoremGraph : ConnectedUnitWitness)
    {M : Net} {a b : M.E → M.V}
    (ends : ∀ v e, M.G v e ↔ v = a e ∨ v = b e)
    (h : Lower.UnitCuts a b M.pos (fun _ => 1)) :
    Witness M (fun _ => 1) := by
  let t := ConnectedReduction.terminals_in M a b ends h
  exact ConnectedReduction.restore_witness M a b t (theoremGraph
    (ConnectedReduction.trim M a b t) (ConnectedReduction.tl M a b t)
    (ConnectedReduction.tr M a b t) (ConnectedReduction.trim_ends M a b ends t)
    (ConnectedReduction.trim_loopless M a b t) (ConnectedReduction.trim_connected M a b ends t)
    (ConnectedReduction.trim_cuts M a b ends t h))

theorem lane_witness_of_connected (theoremGraph : ConnectedUnitWitness)
    (ends : ∀ v e, N.G v e ↔ v = l e ∨ v = r e) :
    HasLaneWitness (N := N) l r := by
  intro k h
  exact unit_witness_of_connected theoremGraph (LaneCut.ends N k l r ends)
    (LaneCut.cuts N k l r h)

theorem exact_of_connected_witness (theoremGraph : ConnectedUnitWitness)
    (ends : ∀ v e, N.G v e ↔ v = l e ∨ v = r e)
    (w : N.E → ℝ) (hw : ∀ e, 0 ≤ w e) (hc : Connected N)
    (R : Type*) [CommRing R] [Nontrivial R] :
    OptCost N (diagonal R) w
      (formula (RealDistance.dist N w hc) (N.pos 0) (N.pos 1) (N.pos 2)) ∧
    ∃ D, (∀ e, D e = 1 ∨ D e = 2 ∨ D e = 4) ∧ Fits N (diagonal R) D ∧
      Charge N w D = formula (RealDistance.dist N w hc) (N.pos 0) (N.pos 1) (N.pos 2) :=
  exact_of_lane_witness (lane_witness_of_connected theoremGraph ends) ends w hw hc R

#print axioms project_witness
#print axioms LaneCut.cuts
#print axioms ConnectedReduction.trim_connected
#print axioms ConnectedReduction.trim_cuts
#print axioms ConnectedReduction.restore_witness
#print axioms exact_of_lane_witness
#print axioms exact_of_connected_witness

end TriangleGap.Branch.Placement

