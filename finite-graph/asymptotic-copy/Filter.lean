import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/- AI-developed: integer filtering and exact 0/1 local coefficient contraction.
   This does not formalize graph routing, hypergraph splitting-off, or asymptotic rates. -/
namespace AsymptoticCopy
open scoped BigOperators
open Finset Classical

abbrev Lane (M t : ℕ) := Fin t → Fin M
abbrev Labels (M t : ℕ) := Lane M t × Lane M t × Lane M t

def fA (i j : ℤ) : ℤ := i^2 + 2*i*j
def fB (g j k : ℤ) : ℤ := j^2 + 2*j*(k-g)
def fC (g k i : ℤ) : ℤ := (k-g)^2 + 2*(k-g)*i

theorem square_identity (g i j k : ℤ) :
    fA i j + fB g j k + fC g k i = (i+j+k-g)^2 := by
  unfold fA fB fC
  ring

variable {M t : ℕ}

def SA (x : Labels M t) : ℤ := ∑ b : Fin t, fA (x.1 b) (x.2.1 b)
def SB (g : ℤ) (x : Labels M t) : ℤ := ∑ b : Fin t, fB g (x.2.1 b) (x.2.2 b)
def SC (g : ℤ) (x : Labels M t) : ℤ := ∑ b : Fin t, fC g (x.2.2 b) (x.1 b)

def Good (g : ℤ) (x : Labels M t) : Prop :=
  ∀ b : Fin t, (x.1 b : ℤ) + (x.2.1 b : ℤ) + (x.2.2 b : ℤ) = g

theorem sum_squares (g : ℤ) (x : Labels M t) :
    SA x + SB g x + SC g x =
      ∑ b : Fin t, ((x.1 b : ℤ) + (x.2.1 b : ℤ) + (x.2.2 b : ℤ) - g)^2 := by
  unfold SA SB SC
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  exact square_identity _ _ _ _

theorem good_iff_zero (g : ℤ) (x : Labels M t) :
    Good g x ↔ SA x + SB g x + SC g x = 0 := by
  rw [sum_squares]
  constructor
  · intro h
    apply Finset.sum_eq_zero
    intro b _
    rw [h b, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  · intro h
    have hh := (Finset.sum_eq_zero_iff_of_nonneg
      (fun b (_ : b ∈ (Finset.univ : Finset (Fin t))) => sq_nonneg
        ((x.1 b : ℤ) + (x.2.1 b : ℤ) + (x.2.2 b : ℤ) - g))).mp h
    intro b
    have hz := hh b (Finset.mem_univ b)
    have h0 : (x.1 b : ℤ) + (x.2.1 b : ℤ) + (x.2.2 b : ℤ) - g = 0 :=
      by nlinarith
    omega

abbrev Word (M t : ℕ) (g : ℤ) := {x : Labels M t // Good g x}

theorem pairA_unique {g : ℤ} {x y : Labels M t} (hx : Good g x) (hy : Good g y)
    (hi : x.1 = y.1) (hj : x.2.1 = y.2.1) : x = y := by
  apply Prod.ext hi
  apply Prod.ext hj
  funext b
  apply Fin.ext
  have a := hx b
  have c := hy b
  rw [hi, hj] at a
  omega

theorem pairB_unique {g : ℤ} {x y : Labels M t} (hx : Good g x) (hy : Good g y)
    (hj : x.2.1 = y.2.1) (hk : x.2.2 = y.2.2) : x = y := by
  apply Prod.ext
  · funext b
    apply Fin.ext
    have a := hx b
    have c := hy b
    rw [hj, hk] at a
    omega
  · exact Prod.ext hj hk

theorem pairC_unique {g : ℤ} {x y : Labels M t} (hx : Good g x) (hy : Good g y)
    (hk : x.2.2 = y.2.2) (hi : x.1 = y.1) : x = y := by
  apply Prod.ext hi
  apply Prod.ext
  · funext b
    apply Fin.ext
    have a := hx b
    have c := hy b
    rw [hk, hi] at a
    omega
  · exact hk


abbrev Helper (B : ℕ) := Fin (2*B+1) × Fin (2*B+1)

def signed (B : ℕ) (z : Fin (2*B+1)) : ℤ := (z : ℤ) - (B : ℤ)

theorem signed_injective (B : ℕ) : Function.Injective (signed B) := by
  intro a b h
  apply Fin.ext
  unfold signed at h
  omega

theorem signed_surjective (B : ℕ) (n : ℤ)
    (hn : -(B : ℤ) ≤ n ∧ n ≤ B) :
    ∃ z : Fin (2*B+1), signed B z = n := by
  have h0 : 0 ≤ n + (B : ℤ) := by omega
  have h1 : (n + (B : ℤ)).toNat < 2*B+1 :=
    (Int.toNat_lt h0).mpr (by omega)
  refine ⟨⟨(n + (B : ℤ)).toNat, h1⟩, ?_⟩
  unfold signed
  change ((n + (B : ℤ)).toNat : ℤ) - (B : ℤ) = n
  rw [Int.toNat_of_nonneg h0]
  omega

variable {B : ℕ} {g : ℤ}

def predA (x : Labels M t) (h : Helper B) (w : Word M t g) : Prop :=
  x.1 = w.val.1 ∧ x.2.1 = w.val.2.1 ∧ signed B h.1 = SA x
def predB (x : Labels M t) (h : Helper B) (w : Word M t g) : Prop :=
  x.2.1 = w.val.2.1 ∧ x.2.2 = w.val.2.2 ∧ signed B h.2 = SB g x
def predC (x : Labels M t) (h : Helper B) (w : Word M t g) : Prop :=
  x.2.2 = w.val.2.2 ∧ x.1 = w.val.1 ∧ -(signed B h.1) - signed B h.2 = SC g x

def Support (x : Labels M t) (h : Helper B) (a b c : Word M t g) : Prop :=
  predA x h a ∧ predB x h b ∧ predC x h c

theorem support_good {x : Labels M t} {h : Helper B} {a b c : Word M t g}
    (hs : Support x h a b c) : Good g x := by
  apply (good_iff_zero g x).mpr
  rcases hs with ⟨⟨_,_,ha⟩,⟨_,_,hb⟩,⟨_,_,hc⟩⟩
  omega

theorem support_words {x : Labels M t} {h : Helper B} {a b c : Word M t g}
    (hs : Support x h a b c) :
    x = a.val ∧ a = b ∧ a = c := by
  have hx := support_good hs
  rcases hs with ⟨⟨ia, ja, _⟩, ⟨jb, kb, _⟩, ⟨kc, ic, _⟩⟩
  have eA := pairA_unique hx a.property ia ja
  have eB := pairB_unique hx b.property jb kb
  have eC := pairC_unique hx c.property kc ic
  refine ⟨eA, Subtype.ext (eA.symm.trans eB), Subtype.ext (eA.symm.trans eC)⟩

theorem support_unique {x y : Labels M t} {h k : Helper B} {a b c : Word M t g}
    (hs : Support x h a b c) (ht : Support y k a b c) :
    (x,h) = (y,k) := by
  have e := (support_words hs).1.trans (support_words ht).1.symm
  apply Prod.ext e
  apply Prod.ext
  · apply signed_injective B
    exact hs.1.2.2.trans (by rw [e]; exact ht.1.2.2.symm)
  · apply signed_injective B
    exact hs.2.1.2.2.trans (by rw [e]; exact ht.2.1.2.2.symm)

theorem support_exists (a : Word M t g)
    (ha : -(B : ℤ) ≤ SA a.val ∧ SA a.val ≤ B)
    (hb : -(B : ℤ) ≤ SB g a.val ∧ SB g a.val ≤ B) :
    ∃ h : Helper B, Support a.val h a a a := by
  obtain ⟨u,hu⟩ := signed_surjective B (SA a.val) ha
  obtain ⟨v,hv⟩ := signed_surjective B (SB g a.val) hb
  have hz := (good_iff_zero g a.val).mp a.property
  refine ⟨(u,v), ⟨rfl,rfl,hu⟩, ⟨rfl,rfl,hv⟩, ⟨rfl,rfl,?_⟩⟩
  change -signed B u - signed B v = SC g a.val
  omega


noncomputable def entryA {R : Type*} [CommSemiring R]
    (x : Labels M t) (h : Helper B) (a : Word M t g) : R := by
  classical
  exact if predA x h a then 1 else 0
noncomputable def entryB {R : Type*} [CommSemiring R]
    (x : Labels M t) (h : Helper B) (b : Word M t g) : R := by
  classical
  exact if predB x h b then 1 else 0
noncomputable def entryC {R : Type*} [CommSemiring R]
    (x : Labels M t) (h : Helper B) (c : Word M t g) : R := by
  classical
  exact if predC x h c then 1 else 0

theorem entry_product {R : Type*} [CommSemiring R]
    (x : Labels M t) (h : Helper B) (a b c : Word M t g) :
    (entryA x h a : R) * entryB x h b * entryC x h c =
      (if Support x h a b c then 1 else 0) := by
  classical
  by_cases ha : predA x h a <;> by_cases hb : predB x h b <;>
    by_cases hc : predC x h c <;>
      simp [entryA, entryB, entryC, Support, ha, hb, hc]

noncomputable def filtered {R : Type*} [CommSemiring R]
    (B : ℕ) (a b c : Word M t g) : R :=
  ∑ p : Labels M t × Helper B,
    entryA p.1 p.2 a * entryB p.1 p.2 b * entryC p.1 p.2 c

theorem filter_eval {R : Type*} [CommSemiring R]
    (B : ℕ) (a b c : Word M t g)
    (ha : -(B : ℤ) ≤ SA a.val ∧ SA a.val ≤ B)
    (hb : -(B : ℤ) ≤ SB g a.val ∧ SB g a.val ≤ B) :
    (filtered B a b c : R) = (if a = b ∧ a = c then 1 else 0) := by
  classical
  unfold filtered
  simp_rw [entry_product]
  by_cases he : a = b ∧ a = c
  · rw [if_pos he]
    obtain ⟨h,hs⟩ := support_exists a ha hb
    have hs' : Support a.val h a b c := by
      rw [← he.1, ← he.2]
      exact hs
    rw [Fintype.sum_eq_single (a.val,h)]
    · simp [hs']
    · intro p hp
      have hn : ¬ Support p.1 p.2 a b c := by
        intro hq
        exact hp (support_unique hq hs')
      simp [hn]
  · rw [if_neg he]
    apply Finset.sum_eq_zero
    intro p _
    have hn : ¬ Support p.1 p.2 a b c := by
      intro hq
      exact he ⟨(support_words hq).2.1, (support_words hq).2.2⟩
    simp [hn]


theorem bounded_mul (m x y : ℤ) (hm : 0 ≤ m)
    (hx : 0 ≤ x ∧ x ≤ m) (hy : -3*m ≤ y ∧ y ≤ 3*m) :
    -3*m^2 ≤ x*y ∧ x*y ≤ 3*m^2 := by
  have h1 := mul_nonneg hx.1 (show 0 ≤ y + 3*m by omega)
  have h2 := mul_nonneg hx.1 (show 0 ≤ 3*m - y by omega)
  have h3 := mul_nonneg (show 0 ≤ 3*m by omega) (show 0 ≤ m-x by omega)
  constructor <;> nlinarith

theorem bounded_square (m x : ℤ) (hx : -m ≤ x ∧ x ≤ m) :
    0 ≤ x^2 ∧ x^2 ≤ m^2 := by
  have hh := mul_nonneg (show 0 ≤ m-x by omega) (show 0 ≤ m+x by omega)
  exact ⟨sq_nonneg _, by nlinarith⟩

theorem fA_bound (m i j : ℤ) (hm : 0 ≤ m)
    (hi : 0 ≤ i ∧ i ≤ m) (hj : 0 ≤ j ∧ j ≤ m) :
    -15*m^2 ≤ fA i j ∧ fA i j ≤ 15*m^2 := by
  have hs := bounded_square m i ⟨by omega, hi.2⟩
  have hp := bounded_mul m i j hm hi ⟨by omega, by omega⟩
  unfold fA
  constructor <;> nlinarith [sq_nonneg m]

theorem fB_bound (m g j k : ℤ) (hm : 0 ≤ m)
    (hg : 0 ≤ g ∧ g ≤ 3*m) (hj : 0 ≤ j ∧ j ≤ m) (hk : 0 ≤ k ∧ k ≤ m) :
    -15*m^2 ≤ fB g j k ∧ fB g j k ≤ 15*m^2 := by
  have hs := bounded_square m j ⟨by omega, hj.2⟩
  have hp := bounded_mul m j (k-g) hm hj ⟨by omega, by omega⟩
  unfold fB
  constructor <;> nlinarith [sq_nonneg m]

theorem fC_bound (m g k i : ℤ) (hm : 0 ≤ m)
    (hg : 0 ≤ g ∧ g ≤ 3*m) (hk : 0 ≤ k ∧ k ≤ m) (hi : 0 ≤ i ∧ i ≤ m) :
    -15*m^2 ≤ fC g k i ∧ fC g k i ≤ 15*m^2 := by
  have hs := bounded_square (3*m) (k-g) ⟨by omega, by omega⟩
  have hp := bounded_mul m i (k-g) hm hi ⟨by omega, by omega⟩
  unfold fC
  constructor <;> nlinarith [sq_nonneg m]

def budget (M t : ℕ) : ℕ := 15 * M^2 * t

theorem sum_int_bound {t : ℕ} (b : ℕ) (f : Fin t → ℤ)
    (h : ∀ i, -(b : ℤ) ≤ f i ∧ f i ≤ b) :
    -((b*t : ℕ) : ℤ) ≤ ∑ i : Fin t, f i ∧
      (∑ i : Fin t, f i) ≤ ((b*t : ℕ) : ℤ) := by
  have h1 := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).1)
  have h2 := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).2)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1 h2
  push_cast
  constructor <;> nlinarith

theorem fin_as_int_bounds (i : Fin M) : 0 ≤ (i : ℤ) ∧ (i : ℤ) ≤ (M : ℤ) :=
  ⟨by omega, by omega⟩

theorem SA_bound (x : Labels M t) :
    -(budget M t : ℤ) ≤ SA x ∧ SA x ≤ (budget M t : ℤ) := by
  unfold budget SA
  apply sum_int_bound (15*M^2)
  intro i
  have h := fA_bound M (x.1 i) (x.2.1 i) (by omega)
    (fin_as_int_bounds _) (fin_as_int_bounds _)
  exact_mod_cast h

theorem SB_bound (g : ℤ) (x : Labels M t) (hg : 0 ≤ g ∧ g ≤ 3*(M : ℤ)) :
    -(budget M t : ℤ) ≤ SB g x ∧ SB g x ≤ (budget M t : ℤ) := by
  unfold budget SB
  apply sum_int_bound (15*M^2)
  intro i
  have h := fB_bound M g (x.2.1 i) (x.2.2 i) (by omega)
    hg (fin_as_int_bounds _) (fin_as_int_bounds _)
  exact_mod_cast h

theorem SC_bound (g : ℤ) (x : Labels M t) (hg : 0 ≤ g ∧ g ≤ 3*(M : ℤ)) :
    -(budget M t : ℤ) ≤ SC g x ∧ SC g x ≤ (budget M t : ℤ) := by
  unfold budget SC
  apply sum_int_bound (15*M^2)
  intro i
  have h := fC_bound M g (x.2.2 i) (x.1 i) (by omega)
    hg (fin_as_int_bounds _) (fin_as_int_bounds _)
  exact_mod_cast h

theorem filter_eval_bounded {R : Type*} [CommSemiring R]
    (a b c : Word M t g) (hg : 0 ≤ g ∧ g ≤ 3*(M : ℤ)) :
    (filtered (budget M t) a b c : R) = (if a = b ∧ a = c then 1 else 0) :=
  filter_eval (budget M t) a b c (SA_bound a.val) (SB_bound g a.val hg)


abbrev Triple (M : ℕ) := Fin M × Fin M × Fin M
def TripleGood (M : ℕ) (g : ℤ) :=
  {u : Triple M // (u.1 : ℤ) + (u.2.1 : ℤ) + (u.2.2 : ℤ) = g}

noncomputable def wordEquiv (M t : ℕ) (g : ℤ) :
    Word M t g ≃ (Fin t → TripleGood M g) where
  toFun w b := ⟨(w.val.1 b,w.val.2.1 b,w.val.2.2 b), w.property b⟩
  invFun f := ⟨((fun b => (f b).val.1), (fun b => (f b).val.2.1), (fun b => (f b).val.2.2)),
    fun b => (f b).property⟩
  left_inv w := by ext b <;> rfl
  right_inv f := by funext b; apply Subtype.ext; rfl

noncomputable instance (M : ℕ) (g : ℤ) : Fintype (TripleGood M g) := by
  classical
  unfold TripleGood
  infer_instance

noncomputable instance (M t : ℕ) (g : ℤ) : Fintype (Word M t g) :=
  Fintype.ofEquiv (Fin t → TripleGood M g) (wordEquiv M t g).symm

theorem word_cardinality (M t : ℕ) (g : ℤ) :
    Fintype.card (Word M t g) = Fintype.card (TripleGood M g)^t := by
  rw [Fintype.card_congr (wordEquiv M t g), Fintype.card_fun, Fintype.card_fin]


def sumCode (M : ℕ) (u : Triple M) : Fin (3*M) :=
  ⟨u.1.val + u.2.1.val + u.2.2.val, by
    have h1 := u.1.isLt
    have h2 := u.2.1.isLt
    have h3 := u.2.2.isLt
    omega⟩

theorem fiber_card (M : ℕ) (z : Fin (3*M)) :
    Fintype.card (TripleGood M (z : ℤ)) =
      (Finset.univ.filter fun u : Triple M => sumCode M u = z).card := by
  classical
  unfold TripleGood
  apply Fintype.card_of_subtype
  intro u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    have hh := congrArg Fin.val h
    change u.1.val + u.2.1.val + u.2.2.val = z.val at hh
    omega
  · intro h
    apply Fin.ext
    change u.1.val + u.2.1.val + u.2.2.val = z.val
    omega

theorem card_fibers_sum (M : ℕ) :
    ∑ z : Fin (3*M), Fintype.card (TripleGood M (z : ℤ)) = M^3 := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (f := sumCode M)
    (s := (Finset.univ : Finset (Triple M)))
    (t := (Finset.univ : Finset (Fin (3*M))))
    (fun _ _ => Finset.mem_univ _)
  simp_rw [← fiber_card] at h
  rw [← h, Finset.card_univ]
  simp only [Triple, Fintype.card_prod, Fintype.card_fin]
  ring

theorem exists_large_fiber (M : ℕ) (hM : 0 < M) :
    ∃ z : Fin (3*M), M^2 ≤ 3 * Fintype.card (TripleGood M (z : ℤ)) := by
  classical
  by_contra! h
  have hlt : ∑ z : Fin (3*M), 3 * Fintype.card (TripleGood M (z : ℤ)) <
      ∑ _z : Fin (3*M), M^2 :=
    Finset.sum_lt_sum_of_nonempty
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun z _ => h z)
  rw [← Finset.mul_sum, card_fibers_sum] at hlt
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
  nlinarith


theorem helper_cardinality (B : ℕ) :
    Fintype.card (Helper B) = (2*B+1)^2 := by
  simp only [Helper, Fintype.card_prod, Fintype.card_fin, pow_two]

theorem restrict_outputs {R : Type*} [CommSemiring R] {Q : ℕ}
    (f : Fin Q ↪ Word M t g) (a b c : Fin Q) (hg : 0 ≤ g ∧ g ≤ 3*(M : ℤ)) :
    (filtered (budget M t) (f a) (f b) (f c) : R) = (if a = b ∧ a = c then 1 else 0) := by
  classical
  rw [filter_eval_bounded _ _ _ hg]
  simp only [f.injective.eq_iff]

theorem exists_large_binary_fiber (q : ℕ) (hq : 2 ≤ q) :
    ∃ z : Fin (3 * 2^q), 2^(2*q-2) ≤ Fintype.card (TripleGood (2^q) (z : ℤ)) := by
  obtain ⟨z,hz⟩ := exists_large_fiber (2^q) (by positivity)
  refine ⟨z, ?_⟩
  have hpow : (2^q : ℕ)^2 = 4 * (2 : ℕ)^(2*q-2) := by
    rw [← pow_mul]
    rw [show q*2 = 2 + (2*q-2) by omega, pow_add]
    rfl
  rw [hpow] at hz
  omega

theorem exists_binary_output_embedding (q t r : ℕ) (hq : 2 ≤ q)
    (hr : r ≤ (2*q-2)*t) :
    ∃ z : Fin (3 * 2^q), Nonempty (Fin (2^r) ↪ Word (2^q) t (z : ℤ)) := by
  obtain ⟨z,hz⟩ := exists_large_binary_fiber q hq
  refine ⟨z, ⟨?_⟩⟩
  let W := Word (2^q) t (z : ℤ)
  have hcard : 2^r ≤ Fintype.card W := by
    change 2^r ≤ Fintype.card (Word (2^q) t (z : ℤ))
    rw [word_cardinality]
    calc
      2^r ≤ 2^((2*q-2)*t) := Nat.pow_le_pow_right (by decide) hr
      _ = (2^(2*q-2))^t := pow_mul _ _ _
      _ ≤ (Fintype.card (TripleGood (2^q) (z : ℤ)))^t := Nat.pow_le_pow_left hz _
  let e := Fintype.equivFin W
  exact (Fin.castLEEmb hcard).trans e.symm.toEmbedding

theorem exists_exact_binary_filter (R : Type*) [CommSemiring R] (q t r : ℕ)
    (hq : 2 ≤ q) (hr : r ≤ (2*q-2)*t) :
    ∃ z : Fin (3 * 2^q), ∃ f : Fin (2^r) ↪ Word (2^q) t (z : ℤ),
      ∀ a b c : Fin (2^r),
        (filtered (budget (2^q) t) (f a) (f b) (f c) : R) =
          (if a = b ∧ a = c then 1 else 0) := by
  obtain ⟨z,⟨f⟩⟩ := exists_binary_output_embedding q t r hq hr
  refine ⟨z,f,?_⟩
  intro a b c
  apply restrict_outputs f a b c
  omega

end AsymptoticCopy

#print axioms AsymptoticCopy.square_identity
#print axioms AsymptoticCopy.good_iff_zero
#print axioms AsymptoticCopy.support_unique
#print axioms AsymptoticCopy.filter_eval_bounded
#print axioms AsymptoticCopy.word_cardinality
#print axioms AsymptoticCopy.exists_large_fiber
#print axioms AsymptoticCopy.exists_binary_output_embedding
#print axioms AsymptoticCopy.restrict_outputs

#print axioms AsymptoticCopy.exists_exact_binary_filter
