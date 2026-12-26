import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.Basic

/- AI-developed finite certificates for the three-terminal splitting-off obstruction.
   The connection to Steiner trees and the splitting-off ancestry argument is written
   in README.md, not formalized as a general graph theorem in this file. -/
namespace SplitObstruction

def cross {α : Type*} [DecidableEq α] (x y : α) : ℕ :=
  if x = y then 0 else 1

/-- Explicit edges AU, AV, BU, BX, CV, CX, WU, WV, WX. -/
def cutCount {α : Type*} [DecidableEq α] (A B C U V X W : α) : ℕ :=
  cross A U + cross A V + cross B U + cross B X + cross C V + cross C X +
  cross W U + cross W V + cross W X

/-- All terminal-separating binary cuts have at least two edges. -/
theorem two_cut :
    ∀ A B C U V X W : Bool,
      ¬(A = B ∧ A = C) → 2 ≤ cutCount A B C U V X W := by
  decide

/-- Each singleton-terminal cut has exactly two edges. -/
theorem terminal_degrees :
    cutCount true false false false false false false = 2 ∧
    cutCount false true false false false false false = 2 ∧
    cutCount false false true false false false false = 2 := by
  decide

/-- A terminal-separated three-partition may name its terminal colors 0, 1, 2.
    These 81 choices for the four other vertices exhaust such partitions. -/
theorem three_cut : ∀ U V X W : Fin 3,
    4 ≤ cutCount (0 : Fin 3) 1 2 U V X W := by
  decide

theorem three_cut_attained :
    cutCount (0 : Fin 3) 1 2 0 0 1 0 = 4 := by
  decide

/-- Edge colors 0 and 1 mean the two proposed disjoint trees; 2 means unused. -/
def assigned (x : Fin 3) : Prop := x = 0 ∨ x = 1
def terminalOK (x y : Fin 3) : Prop :=
  (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)

def count (color x y z : Fin 3) : ℕ :=
  (if x = color then 1 else 0) + (if y = color then 1 else 0) +
  (if z = color then 1 else 0)

/-- After pruning all nonterminal leaves, neither tree has degree one at an auxiliary vertex. -/
def auxiliaryOK (x y z : Fin 3) : Prop :=
  count 0 x y z ≠ 1 ∧ count 1 x y z ≠ 1

theorem terminal_valid : ∀ x y : Fin 3, terminalOK x y →
    assigned x ∧ assigned y ∧ x ≠ y := by
  unfold terminalOK assigned
  decide

/-- At an auxiliary vertex incident to three edges, both used endpoint edges
    must belong to the same tree (otherwise each needs another distinct edge). -/
theorem auxiliary_same : ∀ x y z : Fin 3, assigned x → assigned y →
    auxiliaryOK x y z → x = y := by
  unfold assigned auxiliaryOK count
  decide

theorem two_colors_no_triangle : ∀ x y z : Fin 3, assigned x → assigned y →
    assigned z → ¬(x ≠ y ∧ x ≠ z ∧ y ≠ z) := by
  unfold assigned
  decide

/-- Necessary local conditions for disjoint trees spanning the three terminals:
    every terminal uses one edge in each tree, and U,V,X have no nonterminal leaf.
    The condition at W is not needed. -/
def PackCert (c : Fin 9 → Fin 3) : Prop :=
  terminalOK (c 0) (c 1) ∧ terminalOK (c 2) (c 3) ∧
  terminalOK (c 4) (c 5) ∧ auxiliaryOK (c 0) (c 2) (c 6) ∧
  auxiliaryOK (c 1) (c 4) (c 7) ∧ auxiliaryOK (c 3) (c 5) (c 8)

theorem no_pack_cert (c : Fin 9 → Fin 3) : ¬ PackCert c := by
  rintro ⟨ha,hb,hc,hu,hv,hx⟩
  obtain ⟨a0,a1,d01⟩ := terminal_valid _ _ ha
  obtain ⟨a2,a3,d23⟩ := terminal_valid _ _ hb
  obtain ⟨a4,a5,d45⟩ := terminal_valid _ _ hc
  have e02 := auxiliary_same _ _ _ a0 a2 hu
  have e14 := auxiliary_same _ _ _ a1 a4 hv
  have e35 := auxiliary_same _ _ _ a3 a5 hx
  rw [← e02] at d23
  rw [← e14, ← e35] at d45
  exact two_colors_no_triangle _ _ _ a0 a1 a3 ⟨d01,d23,d45⟩

/-- A terminal-only hypergraph with degrees two and no singleton edges has
    either two triple hyperedges or exactly one ordinary edge per pair. -/
theorem degree2_cases (a b c p : ℕ)
    (A : p+a+b=2) (B : p+a+c=2) (C : p+b+c=2) :
    (p=2 ∧ a=0 ∧ b=0 ∧ c=0) ∨ (p=0 ∧ a=1 ∧ b=1 ∧ c=1) := by
  omega

theorem forced_triangle (a b c p : ℕ)
    (A : p+a+b=2) (B : p+a+c=2) (C : p+b+c=2)
    (no_double_triple : p ≠ 2) :
    p=0 ∧ a=1 ∧ b=1 ∧ c=1 := by
  omega

/-- Weak three-partition value counts a triple edge twice, a pair edge once. -/
theorem forced_weak_three (a b c p : ℕ)
    (A : p+a+b=2) (B : p+a+c=2) (C : p+b+c=2)
    (no_double_triple : p ≠ 2) :
    a+b+c+2*p=3 := by
  omega

end SplitObstruction

#print axioms SplitObstruction.two_cut
#print axioms SplitObstruction.three_cut
#print axioms SplitObstruction.no_pack_cert
#print axioms SplitObstruction.forced_weak_three
