import TriangleExact
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Maximal

/-!
Exact one-shot copy-4 on the three-site grouped triangle.
The lower bound descends to a residue field with no change to the widths.
The upper witness is defined by 0 and 1, so it works before descent.
-/
namespace TriangleGap

/-- Applying a unital homomorphism to every local coefficient preserves exactness.
The indices, hence all three bond dimensions, are literally unchanged. -/
theorem map_diagonal {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    {a b c : ℕ} (A : Fin 4 → Fin a → Fin b → R) (B : Fin 4 → Fin a → Fin c → R)
    (C : Fin 4 → Fin b → Fin c → R)
    (h : ∀ x y z, contract A B C x y z = diagonal R x y z) :
    ∀ x y z, contract (fun x i j => f (A x i j)) (fun y i k => f (B y i k))
        (fun z j k => f (C z j k)) x y z = diagonal S x y z := by
  intro x y z
  simpa only [contract, map_sum, map_mul, diagonal, apply_ite f, map_one, map_zero]
    using congrArg f (h x y z)

/-- More generally, reduce to *any* divisor. In particular one may choose
any prime divisor of m, not necessarily two. -/
theorem zmod_reduce_diagonal {m d : ℕ} (hd : d ∣ m)
    {a b c : ℕ} (A : Fin 4 → Fin a → Fin b → ZMod m) (B : Fin 4 → Fin a → Fin c → ZMod m)
    (C : Fin 4 → Fin b → Fin c → ZMod m)
    (h : ∀ x y z, contract A B C x y z = diagonal (ZMod m) x y z) :
    ∀ x y z, contract (fun x i j => ZMod.castHom hd (ZMod d) (A x i j))
        (fun y i k => ZMod.castHom hd (ZMod d) (B y i k))
        (fun z j k => ZMod.castHom hd (ZMod d) (C z j k)) x y z =
      diagonal (ZMod d) x y z :=
  map_diagonal (ZMod.castHom hd (ZMod d)) A B C h

/-- Direct prime-factor proof, valid for arbitrary odd or even composite modulus. -/
theorem diagonal_zmod_exact_product_min (m : ℕ) (hm : 2 ≤ m) :
    (∀ {a b c : ℕ}
      (A : Fin 4 → Fin a → Fin b → ZMod m) (B : Fin 4 → Fin a → Fin c → ZMod m)
      (C : Fin 4 → Fin b → Fin c → ZMod m)
      (_ : ∀ x y z, contract A B C x y z = diagonal (ZMod m) x y z),
        16 ≤ a*b*c) ∧
    (∃ (A : Fin 4 → Fin 4 → Fin 4 → ZMod m)
      (B : Fin 4 → Fin 4 → Fin 1 → ZMod m) (C : Fin 4 → Fin 4 → Fin 1 → ZMod m),
      (∀ x y z, contract A B C x y z = diagonal (ZMod m) x y z) ∧ 4*4*1 = (16 : ℕ)) := by
  constructor
  · intro a b c A B C h
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (n := m) (by omega)
    letI : Fact p.Prime := ⟨hp⟩
    exact (diagonal_exact_product_min (ZMod p)).1 _ _ _ (zmod_reduce_diagonal hd A B C h)
  · obtain ⟨A, B, C, h⟩ := diagonal_upper_witness (K := ZMod m)
    exact ⟨A, B, C, h, rfl⟩

/-- The same optimum holds over every nonzero commutative ring with identity,
including rings with zero divisors. Use a maximal ideal solely for the obstruction;
no field witness is lifted across the quotient. -/
theorem diagonal_commRing_exact_product_min (K : Type*) [CommRing K] [Nontrivial K] :
    (∀ {a b c : ℕ}
      (A : Fin 4 → Fin a → Fin b → K) (B : Fin 4 → Fin a → Fin c → K)
      (C : Fin 4 → Fin b → Fin c → K)
      (_ : ∀ x y z, contract A B C x y z = diagonal K x y z),
        16 ≤ a*b*c) ∧
    (∃ (A : Fin 4 → Fin 4 → Fin 4 → K)
      (B : Fin 4 → Fin 4 → Fin 1 → K) (C : Fin 4 → Fin 4 → Fin 1 → K),
      (∀ x y z, contract A B C x y z = diagonal K x y z) ∧ 4*4*1 = (16 : ℕ)) := by
  constructor
  · intro a b c A B C h
    obtain ⟨I, hI⟩ := Ideal.exists_maximal K
    letI : I.IsMaximal := hI
    letI : Field (K ⧸ I) := Ideal.Quotient.field I
    exact (diagonal_exact_product_min (K ⧸ I)).1 _ _ _
      (map_diagonal (Ideal.Quotient.mk I) A B C h)
  · obtain ⟨A, B, C, h⟩ := diagonal_upper_witness (K := K)
    exact ⟨A, B, C, h, rfl⟩

#print axioms map_diagonal
#print axioms zmod_reduce_diagonal
#print axioms diagonal_zmod_exact_product_min
#print axioms diagonal_commRing_exact_product_min

end TriangleGap

