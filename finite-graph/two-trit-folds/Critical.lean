import Std

/-!
AI-developed reduction for normalized multigraphs. A dimension-four edge is
two binary lanes. Drop width-one edges. The two trits are kept separate.
Lists allow parallel lanes and loops. The vertex type need not be finite.
-/
namespace TwoTrits
abbrev R := Fin 3
abbrev Edge (V : Type) := V × V

variable {V T : Type}

def bit [DecidableEq T] (f : V → T) (e : Edge V) : Nat :=
  if f e.1 = f e.2 then 0 else 1

def count [DecidableEq T] (f : V → T) : List (Edge V) → Nat
  | [] => 0
  | e :: es => bit f e + count f es

def weight (b : Nat) : Nat := if b = 0 then 1 else 3

def orient (e : Edge V) (b : Bool) : Edge V := if b then (e.2,e.1) else e

def image (f : V → T) (e : Edge V) : Edge T := (f e.1,f e.2)

theorem image_orient (f : V → T) (e : Edge V) (b : Bool) :
    image f (orient e b) = orient (image f e) b := by cases b <;> rfl

theorem bit_orient [DecidableEq T] (f : V → T) (e : Edge V) (b : Bool) :
    bit f (orient e b) = bit f e := by
  cases b
  · rfl
  · simp [orient, bit, eq_comm]

theorem bit_image {S : Type} [DecidableEq S] (f : V → T) (g : T → S) (e : Edge V) :
    bit (g ∘ f) e = bit g (image f e) := rfl

theorem count_perm [DecidableEq T] (f : V → T) {l r : List (Edge V)}
    (h : List.Perm l r) : count f l = count f r := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [count,ih]
  | swap => simp only [count]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

def inside (c : V → R) (l : List (Edge V)) := ∀ e ∈ l, c e.1 = c e.2

theorem no_cross (c : V → R) {l : List (Edge V)}
    (h : count c l = 0) : inside c l := by
  induction l with
  | nil => simp [inside]
  | cons e l ih =>
    simp only [count] at h
    have hb : bit c e = 0 := by omega
    have ht : count c l = 0 := by omega
    intro x hx
    rcases List.mem_cons.mp hx with rfl|m
    · simpa [bit] using hb
    · exact ih ht x m

theorem single (c : V → R) {l : List (Edge V)}
    (h : count c l = 1) :
    ∃ e rest, l.Perm (e :: rest) ∧ c e.1 ≠ c e.2 ∧ inside c rest := by
  induction l with
  | nil => simp [count] at h
  | cons e l ih =>
    by_cases same : c e.1 = c e.2
    · simp [count,bit,same] at h
      obtain ⟨x,xs,perm,ne,internal⟩ := ih h
      refine ⟨x,e :: xs,(List.Perm.cons e perm).trans (List.Perm.swap x e xs),ne,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|m
      · exact same
      · exact internal y m
    · have h0 : count c l = 0 := by simp [count,bit,same] at h; omega
      exact ⟨e,l,List.Perm.refl _,same,no_cross c h0⟩

structure Net (V : Type) where
  bits : List (Edge V)
  fst : Edge V
  snd : Edge V
  mark : R → V

def split (g : Net V) (f : V → T) := ∀ i : T, ∃ j, f (g.mark j) = i

def lanes [DecidableEq T] (g : Net V) (f : V → T) :=
  count f g.bits + bit f g.fst + bit f g.snd

def price [DecidableEq T] (g : Net V) (f : V → T) :=
  2 ^ count f g.bits * weight (bit f g.fst) * weight (bit f g.snd)

structure Cuts (g : Net V) : Prop where
  two : ∀ f : V → Bool, split g f → 4 ≤ price g f
  three : ∀ f : V → R, split g f → 16 ≤ price g f

def BinaryCuts (g : Net V) :=
  (∀ f : V → Bool, split g f → 2 ≤ lanes g f) ∧
  (∀ f : V → R, split g f → 4 ≤ lanes g f)

theorem bit_cases [DecidableEq T] (f : V → T) (e : Edge V) :
    bit f e = 0 ∨ bit f e = 1 := by unfold bit; split <;> simp

theorem two_lanes {g : Net V} (h : Cuts g) {f : V → Bool} (s : split g f) :
    2 ≤ lanes g f := by
  have hp := h.two f s
  unfold price at hp
  unfold lanes
  generalize count f g.bits = n at *
  by_cases big : 2 ≤ n
  · omega
  have small : n = 0 ∨ n = 1 := by omega
  rcases small with rfl|rfl <;>
    rcases bit_cases f g.fst with e|e <;> rcases bit_cases f g.snd with j|j <;>
    simp [e,j,weight] at hp ⊢

theorem critical_counts {g : Net V} (h : Cuts g) {c : V → R}
    (s : split g c) (bad : lanes g c < 4) :
    count c g.bits = 1 ∧ c g.fst.1 ≠ c g.fst.2 ∧ c g.snd.1 ≠ c g.snd.2 := by
  have hp := h.three c s
  unfold price at hp
  unfold lanes at bad
  generalize count c g.bits = n at *
  have small : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases small with rfl|rfl|rfl|rfl <;>
    by_cases ef : c g.fst.1 = c g.fst.2 <;> by_cases es : c g.snd.1 = c g.snd.2 <;>
    simp [bit,weight,ef,es] at hp bad ⊢

def flag (i : R) (j : R) : Bool := decide (j = i)

theorem flag_split {g : Net V} {c : V → R} (s : split g c) (i : R) :
    split g (flag i ∘ c) := by
  have onto : ∀ x : R, ∀ b : Bool, ∃ y : R, flag x y = b := by
    intro x b
    cases b
    · by_cases z : x = 0
      · exact ⟨1, by rw [z]; decide⟩
      · exact ⟨0, by simp [flag,Ne.symm z]⟩
    · exact ⟨x, by simp [flag]⟩
  intro b
  obtain ⟨y,h⟩ := onto i b
  obtain ⟨j,hj⟩ := s y
  exact ⟨j,by simp only [Function.comp_apply,hj,h]⟩

def triangle (x y z : Edge R) : Prop :=
  x.1 = y.1 ∧ x.2 = z.1 ∧ y.2 = z.2 ∧
  x.1 ≠ x.2 ∧ x.1 ≠ y.2 ∧ x.2 ≠ y.2

instance (x y z : Edge R) : Decidable (triangle x y z) := by
  unfold triangle
  infer_instance

set_option maxHeartbeats 4000000 in
theorem orient_triangle :
    ∀ x₀ x₁ y₀ y₁ z₀ z₁ : R,
    x₀ ≠ x₁ → y₀ ≠ y₁ → z₀ ≠ z₁ →
    (∀ i : R, 2 ≤ bit (flag i) (z₀,z₁) + bit (flag i) (x₀,x₁) +
        bit (flag i) (y₀,y₁)) →
    ∃ i j k : Bool, triangle (orient (x₀,x₁) i) (orient (y₀,y₁) j)
      (orient (z₀,z₁) k) := by
  decide +kernel

end TwoTrits
