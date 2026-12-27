import Std

/-! Independent arithmetic core for the no-dimension-3 binary rounding
    corollary of the written graph theorem. No graph theorem is asserted here. -/
namespace BinaryD4Rounding

def UnitLines (d : Nat) : Nat :=
  if d = 1 then 0 else if d = 2 then 1 else 2

def WidthProd : List Nat → Nat
  | [] => 1
  | x :: xs => x * WidthProd xs

def Lines : List Nat → Nat
  | [] => 0
  | x :: xs => UnitLines x + Lines xs

def Good (xs : List Nat) : Prop := ∀ d ∈ xs, 0 < d ∧ d ≠ 3

theorem lines_append (xs ys : List Nat) :
    Lines (xs ++ ys) = Lines xs + Lines ys := by
  induction xs with
  | nil => simp [Lines]
  | cons x xs ih =>
    simp [Lines, ih, Nat.add_assoc]

theorem prod_append (xs ys : List Nat) :
    WidthProd (xs ++ ys) = WidthProd xs * WidthProd ys := by
  induction xs with
  | nil => simp [WidthProd]
  | cons x xs ih =>
    simp [WidthProd, ih, Nat.mul_assoc]

theorem good_append {xs ys : List Nat} (hx : Good xs) (hy : Good ys) :
    Good (xs ++ ys) := by
  intro d h
  rcases List.mem_append.mp h with h | h
  · exact hx d h
  · exact hy d h

theorem unit_zero_iff (d : Nat) : UnitLines d = 0 ↔ d = 1 := by
  unfold UnitLines
  by_cases h : d = 1 <;> simp [h]
  by_cases h' : d = 2 <;> simp [h']

theorem unit_one_iff (d : Nat) : UnitLines d = 1 ↔ d = 2 := by
  unfold UnitLines
  by_cases h : d = 1
  · simp [h]
  · by_cases h' : d = 2 <;> simp [h,h']

theorem lines_zero_prod_one (xs : List Nat) (h : Lines xs = 0) :
    WidthProd xs = 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [Lines] at h
    have hx : UnitLines x = 0 := by omega
    have hs : Lines xs = 0 := by omega
    rw [(unit_zero_iff x).mp hx]
    simp [WidthProd, ih hs]

theorem lines_one_prod_two (xs : List Nat) (h : Lines xs = 1) :
    WidthProd xs = 2 := by
  induction xs with
  | nil => simp [Lines] at h
  | cons x xs ih =>
    simp only [Lines] at h
    by_cases hx : UnitLines x = 0
    · have hs : Lines xs = 1 := by omega
      rw [(unit_zero_iff x).mp hx]
      simp [WidthProd, ih hs]
    · have hx' : UnitLines x = 1 := by omega
      have hs : Lines xs = 0 := by omega
      rw [(unit_one_iff x).mp hx']
      simp [WidthProd, lines_zero_prod_one xs hs]

/-- Two-cut product lower bound survives rounding. This part does
    not require the exclusion of dimension three. -/
theorem two_cut_round (xs : List Nat) (h : 4 ≤ WidthProd xs) :
    2 ≤ Lines xs := by
  by_cases z : 2 ≤ Lines xs
  · exact z
  by_cases hz : Lines xs = 0
  · rw [lines_zero_prod_one xs hz] at h
    omega
  · have ho : Lines xs = 1 := by omega
    rw [lines_one_prod_two xs ho] at h
    omega

/-- Three-cut rounding when the three pair-bundle two-cut bounds hold.
    All dimensions outside 1 or 2 give two lines. If there were at most
    three crossing lines, the three bundles would each have one line,
    hence dimension-two product, contradicting the product bound 16.
    The condition Good is retained to make physical representability of
    two lines explicit (see unit_pow_le below). -/
theorem three_cut_round (ab ac bc : List Nat)
    (_hab : Good ab) (_hac : Good ac) (_hbc : Good bc)
    (hA : 4 ≤ WidthProd ab * WidthProd ac)
    (hB : 4 ≤ WidthProd ab * WidthProd bc)
    (hC : 4 ≤ WidthProd ac * WidthProd bc)
    (h3 : 16 ≤ WidthProd ab * WidthProd ac * WidthProd bc) :
    4 ≤ Lines ab + Lines ac + Lines bc := by
  have qA : 2 ≤ Lines ab + Lines ac := by
    rw [← lines_append]
    apply two_cut_round
    simpa only [prod_append] using hA
  have qB : 2 ≤ Lines ab + Lines bc := by
    rw [← lines_append]
    apply two_cut_round
    simpa only [prod_append] using hB
  have qC : 2 ≤ Lines ac + Lines bc := by
    rw [← lines_append]
    apply two_cut_round
    simpa only [prod_append] using hC
  by_cases z : 4 ≤ Lines ab + Lines ac + Lines bc
  · exact z
  have qa : Lines ab = 1 := by omega
  have qb : Lines ac = 1 := by omega
  have qc : Lines bc = 1 := by omega
  rw [lines_one_prod_two ab qa, lines_one_prod_two ac qb, lines_one_prod_two bc qc] at h3
  omega

/-- Packing a rounded word into original labels never needs more labels,
    precisely because dimension 3 is excluded. -/
theorem unit_pow_le (d : Nat) (hpos : 0 < d) (hnot : d ≠ 3) :
    2 ^ UnitLines d ≤ d := by
  unfold UnitLines
  by_cases h : d = 1
  · simp [h]
  · by_cases h' : d = 2
    · simp [h,h']
    · simp [h,h']
      omega

/-- A binary graph three-partition with all three region boundaries
    at least two and at most three total crossing lines is exactly a
    triangle, one crossing line per pair. -/
theorem triangle_forced (ab ac bc : Nat)
    (a : 2 ≤ ab+ac) (b : 2 ≤ ab+bc) (c : 2 ≤ ac+bc)
    (h : ab+ac+bc ≤ 3) : ab=1 ∧ ac=1 ∧ bc=1 := by omega


theorem good_prod_pos (xs : List Nat) (g : Good xs) : 0 < WidthProd xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have hx := (g x (by simp)).1
    have gt : Good xs := fun d hd => g d (by simp [hd])
    exact Nat.mul_pos hx (ih gt)

theorem good_prod_not_three (xs : List Nat) (g : Good xs) :
    WidthProd xs ≠ 3 := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have hx := g x (by simp)
    have gt : Good xs := fun d hd => g d (by simp [hd])
    have hp := good_prod_pos xs gt
    simp only [WidthProd]
    by_cases h1 : x = 1
    · simp [h1, ih gt]
    by_cases h2 : x = 2
    · subst x
      omega
    have h4 : 4 ≤ x := by omega
    have hh := Nat.le_mul_of_pos_right x hp
    omega

/-- The only forbidden no-trit collapsed triangle of product < 16 that
    passes every two-cut product bound has all three bundles of width 2. -/
theorem no_trit_small_triangle (ab ac bc : Nat)
    (ha : 0 < ab) (hb : 0 < ac) (hc : 0 < bc)
    (ha3 : ab ≠ 3) (hb3 : ac ≠ 3) (hc3 : bc ≠ 3)
    (hA : 4 ≤ ab * ac) (hB : 4 ≤ ab * bc) (hC : 4 ≤ ac * bc)
    (h3 : ab * ac * bc < 16) :
    ab = 2 ∧ ac = 2 ∧ bc = 2 := by
  have na : ab ≠ 1 := by
    intro h
    subst ab
    simp only [Nat.one_mul] at hA hB h3
    have hm : 4*4 ≤ ac*bc := Nat.mul_le_mul hA hB
    omega
  have nb : ac ≠ 1 := by
    intro h
    subst ac
    simp only [Nat.mul_one, Nat.one_mul] at hA hC h3
    have hm : 4*4 ≤ ab*bc := Nat.mul_le_mul hA hC
    omega
  have nc : bc ≠ 1 := by
    intro h
    subst bc
    simp only [Nat.mul_one, Nat.one_mul] at hB hC h3
    have hm : 4*4 ≤ ab*ac := Nat.mul_le_mul hB hC
    omega
  have la : 2 ≤ ab := by omega
  have lb : 2 ≤ ac := by omega
  have lc : 2 ≤ bc := by omega
  have na4 : ¬ 4 ≤ ab := by
    intro h
    have hm : 4*2*2 ≤ ab*ac*bc := Nat.mul_le_mul (Nat.mul_le_mul h lb) lc
    omega
  have nb4 : ¬ 4 ≤ ac := by
    intro h
    have hm : 2*4*2 ≤ ab*ac*bc := Nat.mul_le_mul (Nat.mul_le_mul la h) lc
    omega
  have nc4 : ¬ 4 ≤ bc := by
    intro h
    have hm : 2*2*4 ≤ ab*ac*bc := Nat.mul_le_mul (Nat.mul_le_mul la lb) h
    omega
  omega

theorem no_trit_bundle_triangle (ab ac bc : List Nat)
    (ga : Good ab) (gb : Good ac) (gc : Good bc)
    (hA : 4 ≤ WidthProd ab * WidthProd ac)
    (hB : 4 ≤ WidthProd ab * WidthProd bc)
    (hC : 4 ≤ WidthProd ac * WidthProd bc)
    (h3 : WidthProd ab * WidthProd ac * WidthProd bc < 16) :
    WidthProd ab = 2 ∧ WidthProd ac = 2 ∧ WidthProd bc = 2 :=
  no_trit_small_triangle _ _ _
    (good_prod_pos ab ga) (good_prod_pos ac gb) (good_prod_pos bc gc)
    (good_prod_not_three ab ga) (good_prod_not_three ac gb)
    (good_prod_not_three bc gc) hA hB hC h3

end BinaryD4Rounding

#print axioms BinaryD4Rounding.two_cut_round
#print axioms BinaryD4Rounding.three_cut_round
#print axioms BinaryD4Rounding.unit_pow_le
#print axioms BinaryD4Rounding.triangle_forced

#print axioms BinaryD4Rounding.no_trit_bundle_triangle
