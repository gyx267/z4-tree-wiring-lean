import Std

/-! Independent arithmetic lemmas for the unrestricted weighted optimum
rounding theorem. The graph/partition argument is still a written proof. -/
namespace BinaryD4Optimization

def RoundWidth (d : Nat) (upgrade : Bool) : Nat :=
  if d = 1 then 1 else if d = 2 then 2 else
  if d = 3 then (if upgrade then 4 else 2) else 4

/-- Exact integer form of the coordinatewise geometric-mean bound.
In particular log2(w0)+log2(w1) ≤ 2 log2(d). -/
theorem average_width (d : Nat) (p q : Bool) (hd : 0 < d)
    (disjoint : ¬ (p = true ∧ q = true)) :
    RoundWidth d p * RoundWidth d q ≤ d*d := by
  unfold RoundWidth
  by_cases h1 : d=1
  · simp [h1]
  by_cases h2 : d=2
  · simp [h1,h2]
  by_cases h3 : d=3
  · subst d
    cases p <;> cases q <;> simp_all
  · simp [h1,h2,h3]
    have hh : 4 ≤ d := by omega
    have h := Nat.mul_le_mul hh hh
    exact h

/-- Every rounded dimension is a member of the finite allowed alphabet. -/
theorem roundWidth_cases (d : Nat) (p : Bool) :
    RoundWidth d p = 1 ∨ RoundWidth d p = 2 ∨ RoundWidth d p = 4 := by
  unfold RoundWidth
  by_cases h1 : d=1
  · simp [h1]
  by_cases h2 : d=2
  · simp [h1,h2]
  by_cases h3 : d=3
  · cases p <;> simp [h1,h2,h3]
  · simp [h1,h2,h3]

/-- If the smallest permissible crossing dimension of each arc is 2 or 3,
then product≥16 requires at least two minima equal to 3. -/
theorem two_trit_minima (a b c : Nat)
    (ha : a=2 ∨ a=3) (hb : b=2 ∨ b=3) (hc : c=2 ∨ c=3)
    (h : 16 ≤ a*b*c) :
    (a=3 ∧ b=3) ∨ (a=3 ∧ c=3) ∨ (b=3 ∧ c=3) := by
  rcases ha with h1|h1 <;> rcases hb with h2|h2 <;> rcases hc with h3|h3 <;>
    subst a <;> subst b <;> subst c <;> simp_all

def TwoOrThree (xs : List Nat) := ∀ d ∈ xs, d=2 ∨ d=3
def AllThree (xs : List Nat) := ∀ d ∈ xs, d=3

theorem has_two_of_not_all_three (xs : List Nat) (h : TwoOrThree xs)
    (hn : ¬ AllThree xs) : 2 ∈ xs := by
  by_cases hs : 2 ∈ xs
  · exact hs
  exfalso
  apply hn
  intro d hd
  rcases h d hd with h2 | h3
  · subst d
    exact (hs hd).elim
  · exact h3

theorem two_bad_impossible (as bs cs : List Nat)
    (ha : TwoOrThree as) (hb : TwoOrThree bs) (hc : TwoOrThree cs)
    (hne : cs ≠ [])
    (hprod : ∀ a ∈ as, ∀ b ∈ bs, ∀ c ∈ cs, 16 ≤ a*b*c)
    (ha' : ¬ AllThree as) (hb' : ¬ AllThree bs) : False := by
  have aa := has_two_of_not_all_three as ha ha'
  have bb := has_two_of_not_all_three bs hb hb'
  cases cs with
  | nil => exact (hne rfl).elim
  | cons c cs =>
    have cm : c ∈ c :: cs := by simp
    have h := hprod 2 aa 2 bb c cm
    rcases hc c cm with h2|h3 <;> omega

/-- Direct finite-set formulation of the two trit-only arc sets.
Assuming independent choices and all products≥16, at least two allowed
edge sets consist exclusively of width-three edges. -/
theorem two_trit_sets (as bs cs : List Nat)
    (ha : TwoOrThree as) (hb : TwoOrThree bs) (hc : TwoOrThree cs)
    (hna : as ≠ []) (hnb : bs ≠ []) (hnc : cs ≠ [])
    (hprod : ∀ a ∈ as, ∀ b ∈ bs, ∀ c ∈ cs, 16 ≤ a*b*c) :
    (AllThree as ∧ AllThree bs) ∨ (AllThree as ∧ AllThree cs) ∨
      (AllThree bs ∧ AllThree cs) := by
  have pab (h1 : ¬ AllThree as) (h2 : ¬ AllThree bs) : False :=
    two_bad_impossible as bs cs ha hb hc hnc hprod h1 h2
  have pac (h1 : ¬ AllThree as) (h2 : ¬ AllThree cs) : False := by
    apply two_bad_impossible as cs bs ha hc hb hnb _ h1 h2
    intro a hA c hC b hB
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hprod a hA b hB c hC
  have pbc (h1 : ¬ AllThree bs) (h2 : ¬ AllThree cs) : False := by
    apply two_bad_impossible bs cs as hb hc ha hna _ h1 h2
    intro b hB c hC a hA
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hprod a hA b hB c hC
  by_cases hA : AllThree as
  · by_cases hB : AllThree bs
    · exact Or.inl ⟨hA,hB⟩
    · by_cases hC : AllThree cs
      · exact Or.inr (Or.inl ⟨hA,hC⟩)
      · exact (pbc hB hC).elim
  · by_cases hB : AllThree bs
    · by_cases hC : AllThree cs
      · exact Or.inr (Or.inr ⟨hB,hC⟩)
      · exact (pac hA hC).elim
    · exact (pab hA hB).elim

end BinaryD4Optimization

#print axioms BinaryD4Optimization.average_width
#print axioms BinaryD4Optimization.roundWidth_cases
#print axioms BinaryD4Optimization.two_trit_minima
#print axioms BinaryD4Optimization.two_trit_sets
