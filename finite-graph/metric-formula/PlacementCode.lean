import PlacementBits
import WeightedEPR

/-!
AI-developed ordinary wire realization on three arbitrary rooted supports.
Supports may overlap at edges and vertices, contain unused components or
have zero cost. The construction discards parts unreachable from the root.
The witness in the local predicate is never a summed label.
-/
noncomputable section
open scoped BigOperators Classical
open WireGraph
namespace TriangleGap.Branch.Placement
open RealDistance

variable (N : Net) (W : N.V) (S : Key → Finset N.E)

/-- Each of the three lanes reaches its own two marked positions. -/
noncomputable def Serves : Prop :=
  ∀ k i, wants k i → Reach N (S i) W (N.pos k)

/-- Trim each support to the component of W. This also removes empty wires. -/
noncomputable def live (e : N.E) (i : Key) : Bool :=
  decide (e ∈ S i ∧ ∃ v, N.G v e ∧ Reach N (S i) W v)

theorem live_iff (e : N.E) (i : Key) :
    live N W S e i = true ↔ e ∈ S i ∧ ∃ v, N.G v e ∧ Reach N (S i) W v :=
  decide_eq_true_iff

noncomputable def dims (e : N.E) := 2 ^ min 2 (active (live N W S e))

theorem dims_cases (e : N.E) :
    dims N W S e = 1 ∨ dims N W S e = 2 ∨ dims N W S e = 4 := by
  unfold dims
  have t : ∀ n : ℕ, n ≤ 2 → 2 ^ n = 1 ∨ 2 ^ n = 2 ∨ 2 ^ n = 4 := by
    intro n hn
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl|rfl|rfl <;> decide
  exact t _ (min_le_left _ _)

noncomputable def send (a : Letter) : Labels (dims N W S) := fun e => tag (live N W S e) a

noncomputable def accepts (v : N.V) (x : Box N v) (g : Attach.Ports N.G (dims N W S) v) : Prop :=
  ∃ a : Letter, (∀ k, x k = a) ∧ ∀ e, g e = send N W S a e.val

theorem propagate (a : N.V → Letter)
    (same : ∀ e v u, N.G v e → N.G u e → send N W S (a v) e = send N W S (a u) e)
    (i : Key) (v : N.V) (h : Reach N (S i) W v) :
    digit (a v) i = digit (a W) i := by
  obtain ⟨n,p⟩ := h
  induction p with
  | nil => rfl
  | step p e he hv hu ih =>
    have onLane := (live_iff N W S e i).mpr ⟨he,_,hv,_,p⟩
    exact ((tag_eq _ _ _).mp (same e _ _ hu hv) i onLane).trans ih

noncomputable def Separates : Prop :=
  ∀ (k : Key) (a b : Letter),
    (∀ i, Reach N (S i) W (N.pos k) → digit a i = digit b i) → a = b

theorem Serves.separates (plan : Serves N W S) : Separates N W S := by
  intro k a b h
  exact recover k a b (fun i hi => h i (plan k i hi))

theorem forced (plan : Separates N W S) (w : Word) (f : Labels (dims N W S))
    (h : ∀ v, accepts N W S v (view N w v) (fun e => f e.val)) :
    ∃ b : Letter, f = send N W S b ∧ ∀ k, w k = b := by
  unfold accepts at h
  choose a ha hf using h
  have readTag (e : N.E) (v : N.V) (hv : N.G v e) :
      f e = send N W S (a v) e := hf v ⟨e,hv⟩
  have step := propagate N W S a
    (fun e v u hv hu => (readTag e v hv).symm.trans (readTag e u hu))
  refine ⟨a W,?_,?_⟩
  · funext e
    by_cases inc : ∃ v, N.G v e
    · obtain ⟨v,hv⟩ := inc
      rw [readTag e v hv]
      apply (tag_eq _ _ _).mpr
      intro i hi
      obtain ⟨he,u,hu,reach⟩ := (live_iff N W S e i).mp hi
      exact step i v (reach.step e he hu hv)
    · have dead : live N W S e = fun _ => false := by
        funext i
        apply Bool.eq_false_iff.mpr
        intro hi
        obtain ⟨_,u,hu,_⟩ := (live_iff N W S e i).mp hi
        exact inc ⟨u,hu⟩
      have one : dims N W S e = 1 := by rw [dims,dead]; rfl
      exact (show ∀ x y : Fin (dims N W S e), x = y by
        rw [one]; exact fun x y => Subsingleton.elim x y) _ _
  · intro k
    refine (show w k = a (N.pos k) from ha (N.pos k) ⟨k,rfl⟩).trans ?_
    exact plan k _ _ (fun i hi => step i _ hi)

theorem accepts_iff (plan : Separates N W S) (w : Word) (f : Labels (dims N W S)) :
    (∀ v, accepts N W S v (view N w v) (fun e => f e.val)) ↔
    f = send N W S (w 0) ∧ (w 0 = w 1 ∧ w 1 = w 2) := by
  constructor
  · intro h
    obtain ⟨a,eq,kw⟩ := forced N W S plan w f h
    simp only [eq,kw,and_self]
  · rintro ⟨rfl,h₀,h₁⟩ v
    refine ⟨w 0,?_,fun _ => rfl⟩
    intro k
    change w k.val = w 0
    generalize k.val = i
    fin_cases i
    · rfl
    · exact h₀.symm
    · exact h₁.symm.trans h₀.symm

noncomputable def tables (R : Type*) [CommSemiring R] : Tables N (dims N W S) R :=
  fun v x g => if accepts N W S v x g then 1 else 0

theorem coefficients (plan : Separates N W S) (R : Type*) [CommSemiring R] (w : Word) :
    grouped N.G (dims N W S) (tables N W S R) (view N w) = eval (diagonal R) w := by
  unfold grouped eval diagonal
  simp only [tables,Finset.prod_boole,Finset.mem_univ,forall_true_left]
  rw [Fintype.sum_eq_single (send N W S (w 0))]
  · simp only [accepts_iff N W S plan,eq_self_iff_true,true_and]
  · intro f hf
    exact if_neg (fun t => hf (((accepts_iff N W S plan w f).mp t).1))

theorem fits_of_separates (plan : Separates N W S) (R : Type*) [CommSemiring R] :
    Fits N (diagonal R) (dims N W S) := by
  refine ⟨?_,tables N W S R,coefficients N W S plan R⟩
  intro e
  unfold dims
  exact pow_pos (by decide) _

theorem fits (plan : Serves N W S) (R : Type*) [CommSemiring R] :
    Fits N (diagonal R) (dims N W S) :=
  fits_of_separates N W S (Serves.separates N W S plan) R

variable (w : N.E → ℝ) (hw : ∀ e, 0 ≤ w e)

theorem active_bound (e : N.E) : bitsOf (dims N W S e) ≤
    (if e ∈ S 0 then (1 : ℝ) else 0) + (if e ∈ S 1 then 1 else 0)
      + (if e ∈ S 2 then 1 else 0) := by
  have bound (i : Key) : (if live N W S e i then (1 : ℕ) else 0) ≤
      (if e ∈ S i then 1 else 0) := by
    by_cases hi : live N W S e i = true
    · rw [if_pos hi,if_pos ((live_iff N W S e i).mp hi).1]
    · rw [if_neg hi]; exact Nat.zero_le _
  rw [dims,power_bits]
  have natB := (min_le_right 2 (active (live N W S e))).trans
    (Nat.add_le_add (Nat.add_le_add (bound 0) (bound 1)) (bound 2))
  exact_mod_cast natB

include hw in
theorem charge : Charge N w (dims N W S) ≤
    weight N w (S 0) + weight N w (S 1) + weight N w (S 2) := by
  unfold Charge
  apply (Finset.sum_le_sum (s := Finset.univ) (fun e _ =>
    mul_le_mul_of_nonneg_left (active_bound N W S e) (hw e))).trans_eq
  simp only [mul_add,mul_ite,mul_one,mul_zero,Finset.sum_add_distrib,
    ← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,weight]

end TriangleGap.Branch.Placement
