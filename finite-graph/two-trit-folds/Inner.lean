import Ports
/-! A failing internal cut of the central block has one lane per pair. -/
namespace TwoTrits

variable {V : Type}
noncomputable def boundary (c : V → R) (i : R) := flag i ∘ c

theorem flip_count (s : V → Bool) (es : List (Edge V)) :
    count (fun v => !(s v)) es = count s es := by
  induction es with
  | nil => rfl
  | cons e l ih => simp [count,bit,ih]

theorem mass_once : ∀ x y : R,
    bit (flag 0) (x,y) + bit (flag 1) (x,y) + bit (flag 2) (x,y)
      = 2 * bit id (x,y) := by decide

theorem mass (c : V → R) (es : List (Edge V)) :
    count (boundary c 0) es + count (boundary c 1) es + count (boundary c 2) es
      = 2 * count c es := by
  induction es with
  | nil => rfl
  | cons e l ih =>
    have step : bit (boundary c 0) e + bit (boundary c 1) e + bit (boundary c 2) e
        = 2 * bit c e := mass_once (c e.1) (c e.2)
    simp only [count]
    omega

def Middle (d : Patch V) :=
    ∀ c : V → R, c (d.key 0) = 0 → c d.p = 1 → c d.q = 2 →
      4 ≤ count c (internal d 0)

noncomputable def omitLane (c : V → R) (i : R) (e : Edge V) :=
  bit c e - bit (boundary c i) e

noncomputable def tally (cost : Edge V → Nat) : List (Edge V) → Nat
  | [] => 0
  | e :: es => cost e + tally cost es

theorem omit_id (c : V → R) (i : R) (es : List (Edge V)) :
    tally (omitLane c i) es + count (boundary c i) es = count c es := by
  induction es with
  | nil => rfl
  | cons e l ih =>
    have le : bit (boundary c i) e ≤ bit c e := by
      by_cases h : c e.1 = c e.2
      · simp [bit,boundary,h]
      · simp only [bit,h,if_false]
        split <;> omega
    simp only [tally,count,omitLane] at *
    omega

theorem internal_triangle {d : Patch V} (h : Demands d 0 d.p d.q 2)
    {c : V → R} (a : c (d.key 0) = 0) (p : c d.p = 1) (q : c d.q = 2)
    (bad : count c (internal d 0) < 4) :
    ∀ i : R, tally (omitLane c i) (internal d 0) = 1 := by
  have zero := (h (fun v => !(boundary c 0 v))
    (by simp [boundary,flag,a])).1 (by simp +decide [boundary,flag,p])
  rw [flip_count] at zero
  have one := (h (boundary c 1) (by simp +decide [boundary,flag,a])).1
    (by simp [boundary,flag,p])
  have two := (h (boundary c 2) (by simp +decide [boundary,flag,a])).2
    (by simp [boundary,flag,q])
  have sum := mass c (internal d 0)
  intro i
  have idn := omit_id c i (internal d 0)
  have cases3 : ∀ i : R, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases cases3 i with rfl|rfl|rfl <;> omega

abbrev Five := Fin 5

/-- How many copies of the unordered pair k one edge contributes after
folding. Loops are omitted. Querying both orders gives the same answer. -/
def fee (k : Edge Five) (e : Edge Five) : Nat :=
  if e.1 ≠ e.2 ∧ (e = k ∨ (e.2,e.1) = k) then 1 else 0

def embed (r : R) : Five := if r = 0 then 0 else if r = 1 then 3 else 4

set_option maxHeartbeats 2000000 in
theorem fee_decomposition :
    ∀ a b : Five, ∀ x y : R,
    fee (a,b) (embed x,embed y) =
      omitLane id 0 (x,y) * fee (a,b) (3,4) +
      omitLane id 1 (x,y) * fee (a,b) (0,4) +
      omitLane id 2 (x,y) * fee (a,b) (0,3) := by
  decide +kernel

noncomputable def pairFee (k : Edge Five) (f : V → Five) (e : Edge V) :=
  fee k (image f e)

theorem central_fees (k : Edge Five) (c : V → R) (es : List (Edge V)) :
    tally (pairFee k (embed ∘ c)) es =
      tally (omitLane c 0) es * fee k (3,4) +
      tally (omitLane c 1) es * fee k (0,4) +
      tally (omitLane c 2) es * fee k (0,3) := by
  induction es with
  | nil => simp [tally]
  | cons e l ih =>
    have h : pairFee k (embed ∘ c) e =
        omitLane c 0 e * fee k (3,4) + omitLane c 1 e * fee k (0,4) +
          omitLane c 2 e * fee k (0,3) := fee_decomposition k.1 k.2 (c e.1) (c e.2)
    simp only [tally,h,ih,Nat.add_mul]
    omega

end TwoTrits
#print axioms TwoTrits.internal_triangle
