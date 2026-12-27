import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
An incidence-only proof of simultaneous rounding by intersections
of tight terminal cuts. No graph structural theorem is needed.
-/
noncomputable section
open scoped BigOperators
namespace TriangleGap.Branch.Lower

abbrev Ink := Fin 3

noncomputable def mark {C : Type} [DecidableEq C] (a b : C) : Nat := if a = b then 0 else 1

noncomputable def slot (i a b : Ink) : Bool := decide (a ≠ b ∧ a ≠ i ∧ b ≠ i)

noncomputable def select (i a b : Ink) : Ink := if a ≠ i ∧ b ≠ i then a else b

noncomputable def cell (i a b : Ink) : Bool := decide (a = i ∧ b = i)

noncomputable def load (a b c d : Ink) : Nat :=
  mark (cell 0 a c) (cell 0 b d) + mark (cell 1 a c) (cell 1 b d) +
  mark (cell 2 a c) (cell 2 b d)

theorem cell_bound : ∀ a b c d : Ink, load a b c d ≤ mark a b + mark c d := by decide

theorem cell_unique : ∀ a b c d i j : Ink, load a b c d = mark a b + mark c d →
    slot i a b → slot j c d → i = j := by decide

theorem cell_swap : ∀ a b c d i j : Ink, load a b c d = mark a b + mark c d →
    slot j (select i a c) (select i b d) →
    (j = i → slot j a b) ∧ (j ≠ i → slot j c d) := by decide

theorem slot_sum : ∀ a b : Ink,
    (slot 0 a b).toNat + (slot 1 a b).toNat + (slot 2 a b).toNat = mark a b := by decide

noncomputable def singleton (i a : Ink) : Bool := decide (a = i)

theorem slot_singleton : ∀ i a b : Ink,
    (slot i a b).toNat + mark (singleton i a) (singleton i b) = mark a b := by decide

variable {V E : Type} [Fintype E] (l r : E → V) (p : Ink → V)
  {C : Type} [DecidableEq C]

noncomputable def width (D : E → ℕ) (c : V → C) : ℕ :=
  ∏ e ∈ Finset.univ.filter (fun e => c (l e) ≠ c (r e)), D e

noncomputable def cap (k : E → ℕ) (c : V → C) : ℕ :=
  ∑ e, mark (c (l e)) (c (r e)) * k e

noncomputable def slotCap (k : E → ℕ) (c : V → Ink) (i : Ink) : ℕ :=
  ∑ e, (slot i (c (l e)) (c (r e))).toNat * k e

noncomputable def Split (b : V → Bool) : Prop := ∃ i, ∀ j, b (p j) = b (p i) ↔ j = i

noncomputable def Triple (c : V → Ink) : Prop := ∀ i, c (p i) = i

noncomputable def ProductCuts (D : E → ℕ) : Prop :=
  (∀ e, 0 < D e) ∧ (∀ b, Split p b → 4 ≤ width l r D b) ∧
  ∀ c, Triple p c → 16 ≤ width l r D c

noncomputable def DoubleCuts (k : E → ℕ) : Prop := ∀ b, Split p b → 2 ≤ cap l r k b

noncomputable def UnitCuts (k : E → ℕ) : Prop :=
  (∀ e, k e ≤ 2) ∧ DoubleCuts l r p k ∧ ∀ c, Triple p c → 4 ≤ cap l r k c

noncomputable def Bad (k : E → ℕ) (c : V → Ink) : Prop := Triple p c ∧ cap l r k c ≤ 3

noncomputable def base (d : ℕ) : ℕ := if d ≤ 1 then 0 else if d ≤ 3 then 1 else 2

theorem base_small (d : ℕ) (h : base d ≤ 1) : d ≤ 3 := by
  unfold base at h
  split_ifs at h <;> omega

theorem cap_filter (k : E → ℕ) (c : V → C) :
    cap l r k c = ∑ e ∈ Finset.univ.filter (fun e => c (l e) ≠ c (r e)), k e := by
  rw [cap,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : c (l e) = c (r e) <;> simp [mark,h]

theorem double_round {D : E → ℕ} (h : ProductCuts l r p D) :
    DoubleCuts l r p (base ∘ D) := by
  intro b hb
  have h4 := h.2.1 b hb
  rw [cap_filter]
  let A := Finset.univ.filter (fun e => b (l e) ≠ b (r e))
  by_contra! h2
  have bd (e : E) (he : e ∈ A) : D e ≤ 3 := by
    apply base_small
    have le : (base ∘ D) e ≤ ∑ a ∈ A, (base ∘ D) a :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) he
    exact le.trans (Nat.le_of_lt_succ h2)
  have up : ∏ e ∈ A, D e ≤ ∏ e ∈ A, (3:ℕ) ^ ((base ∘ D) e) := by
    apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
    intro e he
    have he' := bd e he
    simp only [Function.comp_apply,base]
    split_ifs <;> norm_num <;> omega
  rw [Finset.prod_pow_eq_pow_sum] at up
  have ll := up.trans (Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.le_of_lt_succ h2))
  exact absurd (h4.trans ll) (by decide)

variable {l r p} {k : E → ℕ} {c q : V → Ink}

theorem slot_bound (h : DoubleCuts l r p k) (b : Bad l r p k c) (i : Ink) :
    slotCap l r k c i + 2 ≤ cap l r k c := by
  have split : Split p (fun v => singleton i (c v)) := by
    refine ⟨i,?_⟩
    intro j
    simp [singleton,b.1 j,b.1 i]
  have eq : slotCap l r k c i + cap l r k (fun v => singleton i (c v)) = cap l r k c := by
    rw [slotCap,cap,cap,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    rw [← Nat.add_mul,slot_singleton]
  exact (Nat.add_le_add_left (h _ split) _).trans_eq eq

theorem tight_cap (h : DoubleCuts l r p k) (b : Bad l r p k c) :
    cap l r k c = 3 := by
  have total : slotCap l r k c 0 + slotCap l r k c 1 + slotCap l r k c 2 = cap l r k c := by
    unfold slotCap cap
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    rw [← Nat.add_mul,← Nat.add_mul,slot_sum]
  have b₀ := slot_bound h b 0
  have b₁ := slot_bound h b 1
  have b₂ := slot_bound h b 2
  have bad := b.2
  omega

theorem slot_one (h : DoubleCuts l r p k) (b : Bad l r p k c) (i : Ink) :
    slotCap l r k c i = 1 := by
  have total : slotCap l r k c 0 + slotCap l r k c 1 + slotCap l r k c 2 = cap l r k c := by
    unfold slotCap cap
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    rw [← Nat.add_mul,← Nat.add_mul,slot_sum]
  have b₀ := slot_bound h b 0
  have b₁ := slot_bound h b 1
  have b₂ := slot_bound h b 2
  have bad := tight_cap h b
  have cases : i = 0 ∨ i = 1 ∨ i = 2 := (by decide : ∀ i : Ink, i = 0 ∨ i = 1 ∨ i = 2) i
  rcases cases with rfl|rfl|rfl <;> omega

/-- The three diagonal cells of any two tight partitions are themselves
separating cuts. Their total lower bound equals the edgewise upper bound,
so a positive-capacity edge must realize equality individually. -/
theorem overlap (h : DoubleCuts l r p k) (b : Bad l r p k c) (d : Bad l r p k q)
    (e : E) (he : 0 < k e) :
    load (c (l e)) (c (r e)) (q (l e)) (q (r e)) =
      mark (c (l e)) (c (r e)) + mark (q (l e)) (q (r e)) := by
  let J := fun i v => cell i (c v) (q v)
  have lb (i : Ink) : 2 ≤ cap l r k (J i) :=
    h _ ⟨i,fun j => by simp [J,cell,b.1 j,d.1 j,b.1 i,d.1 i]⟩
  let u := fun a => load (c (l a)) (c (r a)) (q (l a)) (q (r a)) * k a
  let v := fun a => (mark (c (l a)) (c (r a)) + mark (q (l a)) (q (r a))) * k a
  have le : ∀ a ∈ Finset.univ, u a ≤ v a :=
    fun a _ => Nat.mul_le_mul_right (k a) (cell_bound _ _ _ _)
  have eq : ∑ a, u a = ∑ a, v a := by
    apply le_antisymm (Finset.sum_le_sum le)
    have ub : ∑ a, v a = cap l r k c + cap l r k q := by
      simp only [v,cap,Nat.add_mul,Finset.sum_add_distrib]
    have ll : ∑ a, u a = cap l r k (J 0) + cap l r k (J 1) + cap l r k (J 2) := by
      simp only [u,load,J,cap,Nat.add_mul,Finset.sum_add_distrib]
    rw [ub,ll]
    exact (Nat.add_le_add b.2 d.2).trans
      (show 6 ≤ _ from Nat.add_le_add (Nat.add_le_add (lb 0) (lb 1)) (lb 2))
  exact Nat.mul_right_cancel he ((Finset.sum_eq_sum_iff_of_le le).mp eq e (Finset.mem_univ _))

theorem cell_total : ∀ a b c d i : Ink, load a b c d = mark a b + mark c d →
    mark (select i a c) (select i b d) + (slot i c d).toNat =
      (slot i a b).toNat + mark c d := by decide

/-- Choose one pair of terminal colors from c and both others from q.
Their crossing sets can be exchanged globally on positive lanes. -/
theorem swap_bad (h : DoubleCuts l r p k) (b : Bad l r p k c) (d : Bad l r p k q)
    (i : Ink) : Bad l r p k (fun v => select i (c v) (q v)) := by
  let u := fun v => select i (c v) (q v)
  refine ⟨fun j => by simp [select,b.1 j,d.1 j],?_⟩
  have eq : cap l r k u + slotCap l r k q i = slotCap l r k c i + cap l r k q := by
    unfold cap slotCap
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    rw [← Nat.add_mul,← Nat.add_mul]
    by_cases he : k e = 0
    · simp [he]
    exact congrArg (· * k e) (cell_total _ _ _ _ i (overlap h b d e (Nat.pos_of_ne_zero he)))
  rw [slot_one h d i,slot_one h b i,tight_cap h d] at eq
  change cap l r k u ≤ 3
  omega

variable {D : E → ℕ}

noncomputable def TritAt (l r : E → V) (D : E → ℕ) (c : V → Ink) (i : Ink) : Prop :=
  ∃ e, D e = 3 ∧ slot i (c (l e)) (c (r e))

noncomputable def Solid (l r : E → V) (p : Ink → V) (D : E → ℕ) (i : Ink) : Prop :=
  ∀ c, Bad l r p (base ∘ D) c → TritAt l r D c i

theorem slot_small (h : DoubleCuts l r p (base ∘ D)) (b : Bad l r p (base ∘ D) c)
    (i : Ink) (e : E) (he : slot i (c (l e)) (c (r e))) :
    D e ≤ 3 := by
  have le : (slot i (c (l e)) (c (r e))).toNat * (base ∘ D) e ≤ slotCap l r (base ∘ D) c i :=
    Finset.single_le_sum (f := fun a => (slot i (c (l a)) (c (r a))).toNat * (base ∘ D) a)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
  rw [slot_one h b i,he] at le
  exact base_small (D e) (by simpa using le)

open scoped Classical

noncomputable def score (l r : E → V) (D : E → ℕ) (c : V → Ink) (i : Ink) : ℕ :=
  if TritAt l r D c i then 3 else 2

theorem positions : ∀ a b : Ink, a ≠ b →
    (slot 0 a b = true ∧ slot 1 a b = false ∧ slot 2 a b = false) ∨
    (slot 0 a b = false ∧ slot 1 a b = true ∧ slot 2 a b = false) ∨
    (slot 0 a b = false ∧ slot 1 a b = false ∧ slot 2 a b = true) := by decide

theorem width_score (h : DoubleCuts l r p (base ∘ D)) (b : Bad l r p (base ∘ D) c) :
    width l r D c ≤ score l r D c 0 * score l r D c 1 * score l r D c 2 := by
  let w := score l r D c
  let into := fun i e => w i ^ ((slot i (c (l e)) (c (r e))).toNat * (base ∘ D) e)
  have prod (i : Ink) : ∏ e, into i e = w i := by
    unfold into
    rw [Finset.prod_pow_eq_pow_sum]
    change w i ^ slotCap l r (base ∘ D) c i = w i
    rw [slot_one h b i,pow_one]
  have small (e : E) (i : Ink) (he : slot i (c (l e)) (c (r e))) :
      D e ≤ w i ^ (base (D e)) := by
    have bd := slot_small h b i e he
    by_cases ht : D e = 3
    · have occ : TritAt l r D c i := ⟨e,ht,he⟩
      rw [ht,show w i = 3 from if_pos occ]
      decide
    have sc : 2 ≤ w i := by unfold w score; split <;> decide
    unfold base
    split_ifs <;> simp <;> omega
  change width l r D c ≤ w 0 * w 1 * w 2
  rw [← prod 0,← prod 1,← prod 2,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib,
    width,Finset.prod_filter]
  apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
  intro e _
  by_cases ne : c (l e) ≠ c (r e)
  · rw [if_pos ne]
    rcases positions _ _ ne with ⟨a,d,f⟩|⟨a,d,f⟩|⟨a,d,f⟩
    · simpa [into,a,d,f] using small e 0 a
    · simpa [into,a,d,f] using small e 1 d
    · simpa [into,a,d,f] using small e 2 f
  · simp [into,slot,not_ne_iff.mp ne]

theorem two_slots (h : ProductCuts l r p D) (b : Bad l r p (base ∘ D) c)
    (i j : Ink) (hne : i ≠ j) : TritAt l r D c i ∨ TritAt l r D c j := by
  have bd := (h.2.2 c b.1).trans (width_score (double_round _ _ _ h) b)
  have atLeast : (TritAt l r D c 0 ∧ TritAt l r D c 1) ∨
      (TritAt l r D c 0 ∧ TritAt l r D c 2) ∨
      (TritAt l r D c 1 ∧ TritAt l r D c 2) := by
    unfold score at bd
    split_ifs at bd <;> first | omega | tauto
  have ci : i = 0 ∨ i = 1 ∨ i = 2 := (by decide : ∀ a : Ink, a = 0 ∨ a = 1 ∨ a = 2) i
  have cj : j = 0 ∨ j = 1 ∨ j = 2 := (by decide : ∀ a : Ink, a = 0 ∨ a = 1 ∨ a = 2) j
  rcases ci with rfl|rfl|rfl <;> rcases cj with rfl|rfl|rfl <;> tauto

theorem solid_pair (h : ProductCuts l r p D) (i j : Ink) (hne : i ≠ j) :
    Solid l r p D i ∨ Solid l r p D j := by
  by_contra! bad
  unfold Solid at bad
  push_neg at bad
  obtain ⟨c,b,hi⟩ := bad.1
  obtain ⟨q,d,hj⟩ := bad.2
  have h₂ := double_round _ _ _ h
  have eq (e : E) (h3 : D e = 3) := overlap h₂ b d e (by simp [h3,base])
  rcases two_slots h (swap_bad h₂ b d i) i j hne with ⟨e,t,s⟩|⟨e,t,s⟩
  · exact hi ⟨e,t,(cell_swap _ _ _ _ i i (eq e t) s).1 rfl⟩
  · exact hj ⟨e,t,(cell_swap _ _ _ _ i j (eq e t) s).2 hne.symm⟩

theorem solids (h : ProductCuts l r p D) :
    ∃ i j, i ≠ j ∧ Solid l r p D i ∧ Solid l r p D j := by
  rcases solid_pair h 0 1 (by decide) with a|a
  · rcases solid_pair h 1 2 (by decide) with b|b
    · exact ⟨0,1,by decide,a,b⟩
    · exact ⟨0,2,by decide,a,b⟩
  · rcases solid_pair h 0 2 (by decide) with b|b
    · exact ⟨1,0,by decide,a,b⟩
    · exact ⟨1,2,by decide,a,b⟩

noncomputable def Upgrade (l r : E → V) (p : Ink → V) (D : E → ℕ) (i : Ink) (e : E) : Prop :=
  D e = 3 ∧ ∃ c, Bad l r p (base ∘ D) c ∧ slot i (c (l e)) (c (r e))

noncomputable def plan (l r : E → V) (p : Ink → V) (D : E → ℕ) (i : Ink) (e : E) : ℕ :=
  if Upgrade l r p D i e then 2 else base (D e)

theorem exclusive (h : ProductCuts l r p D) {i j : Ink} (hne : i ≠ j) (e : E) :
    ¬(Upgrade l r p D i e ∧ Upgrade l r p D j e) := by
  rintro ⟨⟨t,c,b,s⟩,_,q,d,v⟩
  exact hne (cell_unique _ _ _ _ i j (overlap (double_round _ _ _ h) b d e
    (by simp [t,base])) s v)

theorem plan_feasible (h : ProductCuts l r p D) {i : Ink} (t : Solid l r p D i) :
    UnitCuts l r p (plan l r p D i) := by
  have h₂ := double_round _ _ _ h
  have le (e : E) : (base ∘ D) e ≤ plan l r p D i e := by
    simp only [Function.comp_apply,plan,base]
    split_ifs <;> omega
  refine ⟨fun e => by unfold plan base; split_ifs <;> omega,?_,?_⟩
  · intro b hb
    exact (h₂ b hb).trans (Finset.sum_le_sum (fun e _ => Nat.mul_le_mul_left _ (le e)))
  · intro c hc
    by_cases hd : cap l r (base ∘ D) c ≤ 3
    · have b : Bad l r p (base ∘ D) c := ⟨hc,hd⟩
      obtain ⟨e,h3,s⟩ := t c b
      have up : Upgrade l r p D i e := ⟨h3,c,b,s⟩
      have ne := (of_decide_eq_true s : c (l e) ≠ c (r e) ∧ _).1
      have lt : cap l r (base ∘ D) c < cap l r (plan l r p D i) c := by
        apply Finset.sum_lt_sum (fun a _ => Nat.mul_le_mul_left _ (le a))
        refine ⟨e,Finset.mem_univ _,?_⟩
        simp [plan,up,h3,mark,ne,base]
      rw [tight_cap h₂ b] at lt
      exact lt
    · exact (show 4 ≤ cap l r (base ∘ D) c by omega).trans
        (Finset.sum_le_sum (fun e _ => Nat.mul_le_mul_left _ (le e)))

/-- Positive widths satisfying the product inequalities yield two integer
capacity plans, each with all unit cuts feasible. This assertion is
about cut constraints, and does not assume a construction theorem. -/
theorem round_both (h : ProductCuts l r p D) :
    ∃ k j, UnitCuts l r p k ∧ UnitCuts l r p j ∧
      ∀ e : E, (2:ℕ) ^ k e * 2 ^ j e ≤ D e * D e := by
  obtain ⟨i,j,hne,hi,hj⟩ := solids h
  refine ⟨_,_,plan_feasible h hi,plan_feasible h hj,?_⟩
  intro e
  have hpos := h.1 e
  by_cases t : D e = 3
  · have ex := exclusive h hne e
    unfold plan
    split_ifs <;> first | contradiction | tauto | simp [base,t]
  · have off (a : Ink) : ¬Upgrade l r p D a e := fun u => t u.1
    simp only [plan,if_neg (off _)]
    have one : (2:ℕ) ^ base (D e) ≤ D e := by
      unfold base
      split_ifs <;> norm_num <;> omega
    exact Nat.mul_le_mul one one

theorem no_trit (h : ProductCuts l r p D) (ht : ∀ e, D e ≠ 3) :
    UnitCuts l r p (base ∘ D) ∧ ∀ e, 2 ^ base (D e) ≤ D e := by
  obtain ⟨i,_,_,hi,_⟩ := solids h
  have eq : plan l r p D i = base ∘ D := by
    funext e
    exact if_neg (fun u => ht e u.1)
  refine ⟨eq ▸ plan_feasible h hi,?_⟩
  intro e
  have hpos := h.1 e
  have hn := ht e
  unfold base
  split_ifs <;> norm_num <;> omega

end TriangleGap.Branch.Lower
