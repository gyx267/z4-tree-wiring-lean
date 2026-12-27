import Std
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace TritCore
universe u
class ScalarLaws (K : Type u) [Zero K] [OfNat K 1] [Add K] [Mul K] : Prop where
  zero_add : ∀ x : K, 0+x=x
  add_zero : ∀ x : K, x+0=x
  zero_mul : ∀ x : K, 0*x=0
  one_mul : ∀ x : K, 1*x=x
  mul_zero : ∀ x : K, x*0=0
  mul_one : ∀ x : K, x*1=x
  mul_add : ∀ x y z : K, x*(y+z)=x*y+x*z
  add_mul : ∀ x y z : K, (x+y)*z=x*z+y*z
variable {K : Type u} [Zero K] [OfNat K 1] [Add K] [Mul K] [ScalarLaws K]
  [Std.Associative (α:=K) (·+·)] [Std.Commutative (α:=K) (·+·)]
  [Std.Associative (α:=K) (·*·)] [Std.Commutative (α:=K) (·*·)]
def sum4 (f : Fin 4 → K) : K := f 0 + f 1 + f 2 + f 3
def delta {n : Nat} (a b : Fin n) : K := if a=b then 1 else 0

theorem sum4_delta (a : Fin 4) (f : Fin 4 → K) :
    sum4 (fun b => (delta a b : K) * f b) = f a := by
  have ha : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by omega
  rcases ha with rfl | rfl | rfl | rfl <;>
    simp [sum4, delta, ScalarLaws.zero_add, ScalarLaws.add_zero,
      ScalarLaws.one_mul, ScalarLaws.zero_mul]

theorem sum4_mul (f : Fin 4→K) (x : K) :
    sum4 f * x = sum4 (fun i => f i * x) := by
  simp only [sum4, ScalarLaws.add_mul]
theorem mul_sum4 (x : K) (f : Fin 4→K) :
    x * sum4 f = sum4 (fun i => x * f i) := by
  simp only [sum4, ScalarLaws.mul_add]

theorem sum4_swap (f : Fin 4 → Fin 4 → K) :
    sum4 (fun i=>sum4 (f i)) = sum4 (fun j=>sum4 (fun i=>f i j)) := by
  simp only [sum4]
  ac_rfl

theorem coeff_comparison
    (M L : Fin 4 → Fin 4 → K) (N : Fin 4 → Fin 2 → Fin 2 → K)
    (I : Fin 4 → K)
    (hL : ∀ a b, sum4 (fun r => L a r * M b r) = delta a b)
    (h : ∀ r i j, sum4 (fun b => M b r * N b i j) = I r * delta i j) :
    ∀ a i j, N a i j = sum4 (fun r => L a r * I r) * delta i j := by
  intro a i j
  calc
    N a i j = sum4 (fun b => delta a b * N b i j) :=
      (sum4_delta a (fun b => N b i j)).symm
    _ = sum4 (fun b => sum4 (fun r => L a r * M b r) * N b i j) := by
      simp only [hL]
    _ = sum4 (fun b => sum4 (fun r => (L a r * M b r) * N b i j)) := by
      simp only [sum4_mul]
    _ = sum4 (fun r => sum4 (fun b => L a r * (M b r * N b i j))) := by
      simp only [Std.Associative.assoc]
      exact sum4_swap (fun b r => L a r * (M b r * N b i j))
    _ = sum4 (fun r => L a r * sum4 (fun b => M b r * N b i j)) := by
      simp only [mul_sum4]
    _ = sum4 (fun r => L a r * (I r * delta i j)) := by simp only [h]
    _ = sum4 (fun r => L a r * I r) * delta i j := by
      simp only [sum4_mul, Std.Associative.assoc]

theorem outer_scalar_false
    (u v : Fin 2 → K) (c : K)
    (nz : ∃ i j, u i * v j ≠ 0)
    (h : ∀ i j, u i * v j = c * delta i j)
    (square_zero : ∀ x : K, x*x=0 → x=0) : False := by
  have h00 := h 0 0
  have h11 := h 1 1
  have h01 := h 0 1
  have h10 := h 1 0
  simp [delta, ScalarLaws.mul_one, ScalarLaws.mul_zero] at h00 h11 h01 h10
  have he : (u 0 * v 0) * (u 1 * v 1) = (u 0 * v 1) * (u 1 * v 0) := by ac_rfl
  rw [h00,h11,h01,h10,ScalarLaws.zero_mul] at he
  have hc := square_zero c he
  obtain ⟨i,j,hij⟩ := nz
  apply hij
  rw [h i j,hc,ScalarLaws.zero_mul]

theorem product_basis_false
    (M L : Fin 4 → Fin 4 → K) (u v : Fin 4 → Fin 2 → K)
    (I : Fin 4 → K)
    (hL : ∀ a b, sum4 (fun r => L a r * M b r) = delta a b)
    (h : ∀ r i j, sum4 (fun b => M b r * (u b i * v b j)) = I r * delta i j)
    (nz : ∃ a i j, u a i * v a j ≠ 0)
    (square_zero : ∀ x : K, x*x=0 → x=0) : False := by
  obtain ⟨a,i,j,hij⟩ := nz
  have hc := coeff_comparison M L (fun b i j => u b i * v b j) I hL h
  exact outer_scalar_false (u a) (v a) _ ⟨i,j,hij⟩ (hc a) square_zero

theorem delta_symm {n : Nat} (a b : Fin n) : (delta a b : K) = delta b a := by
  by_cases h : a=b
  · subst b
    rfl
  · simp [delta,h,Ne.symm h]

theorem sum4_delta_off (a : Fin 4) (f : Fin 4 → K)
    (off : ∀ b, b ≠ a → f b = 0) : sum4 f = f a := by
  have e : ∀ b, f b = (delta a b : K) * f b := by
    intro b
    by_cases hb : a=b
    · simp [delta,hb,ScalarLaws.one_mul]
    · rw [off b (Ne.symm hb)]
      simp [delta,hb,ScalarLaws.zero_mul]
  calc
    sum4 f = sum4 (fun b => delta a b * f b) := congrArg sum4 (funext e)
    _ = f a := sum4_delta a f

def dot4 (p q : Fin 4 → K) : K := sum4 (fun k => p k * q k)

theorem dual_expand_row
    (pBase qBase : Fin 4 → Fin 4 → K)
    (hInv : ∀ m k, sum4 (fun b => qBase b m * pBase b k) = delta m k)
    (p : Fin 4 → K) (a : Fin 4)
    (off : ∀ b, b ≠ a → dot4 p (qBase b) = 0) :
    ∀ k, p k = dot4 p (qBase a) * pBase a k := by
  intro k
  calc
    p k = sum4 (fun m => p m * delta m k) := by
      rw [show (fun m => p m * (delta m k : K)) = (fun m => delta k m * p m) by
        funext m
        rw [delta_symm (K:=K) m k]
        exact Std.Commutative.comm (p m) (delta k m)]
      exact (sum4_delta k p).symm
    _ = sum4 (fun m => p m * sum4 (fun b => qBase b m * pBase b k)) := by
      simp only [hInv]
    _ = sum4 (fun m => sum4 (fun b => (p m * qBase b m) * pBase b k)) := by
      simp only [mul_sum4,Std.Associative.assoc]
    _ = sum4 (fun b => sum4 (fun m => (p m * qBase b m) * pBase b k)) :=
      sum4_swap _
    _ = sum4 (fun b => dot4 p (qBase b) * pBase b k) := by
      simp only [dot4,sum4_mul]
    _ = dot4 p (qBase a) * pBase a k := by
      apply sum4_delta_off
      intro b hb
      rw [off b hb,ScalarLaws.zero_mul]

theorem dual_expand_col
    (pBase qBase : Fin 4 → Fin 4 → K)
    (hInv : ∀ k m, sum4 (fun b => qBase b k * pBase b m) = delta k m)
    (q : Fin 4 → K) (a : Fin 4)
    (off : ∀ b, b ≠ a → dot4 (pBase b) q = 0) :
    ∀ k, q k = qBase a k * dot4 (pBase a) q := by
  intro k
  calc
    q k = sum4 (fun m => delta k m * q m) := (sum4_delta k q).symm
    _ = sum4 (fun m => sum4 (fun b => qBase b k * pBase b m) * q m) := by
      simp only [hInv]
    _ = sum4 (fun m => sum4 (fun b => qBase b k * (pBase b m * q m))) := by
      simp only [sum4_mul,Std.Associative.assoc]
    _ = sum4 (fun b => sum4 (fun m => qBase b k * (pBase b m * q m))) :=
      sum4_swap _
    _ = sum4 (fun b => qBase b k * dot4 (pBase b) q) := by
      simp only [dot4,mul_sum4]
    _ = qBase a k * dot4 (pBase a) q := by
      apply sum4_delta_off
      intro b hb
      rw [off b hb,ScalarLaws.mul_zero]

theorem dot4_scale_outer (p q : Fin 4→K) (α β : K) :
    dot4 (fun k => α * p k) (fun k => q k * β) = α*β*dot4 p q := by
  unfold dot4
  rw [mul_sum4]
  congr 1
  funext i
  change (α * p i) * (q i * β) = (α * β) * (p i * q i)
  ac_rfl

theorem rank2_cannot_span_three
    (A : Fin 3 → Fin 2 → K) (B : Fin 2 → Fin 3 → K)
    (h : ∀ i j, A i 0 * B 0 j + A i 1 * B 1 j = delta i j)
    (one_ne_zero : (1:K) ≠ 0) : False := by
  let P := fun i j => A i 0 * B 0 j + A i 1 * B 1 j
  have det : P 0 0 * P 1 1 * P 2 2 +
      P 0 1 * P 1 2 * P 2 0 +
      P 0 2 * P 1 0 * P 2 1 =
    P 0 2 * P 1 1 * P 2 0 +
      P 0 0 * P 1 2 * P 2 1 +
      P 0 1 * P 1 0 * P 2 2 := by
    simp only [P,ScalarLaws.add_mul,ScalarLaws.mul_add]
    ac_rfl
  change _ = _ at det
  have hP : ∀ i j, P i j = delta i j := h
  simp [hP,delta,ScalarLaws.zero_mul,ScalarLaws.mul_zero,
    ScalarLaws.one_mul,ScalarLaws.mul_one,ScalarLaws.zero_add,
    ScalarLaws.add_zero] at det
  exact one_ne_zero det

theorem sum4_add (f g : Fin 4 → K) :
    sum4 (fun k => f k + g k) = sum4 f + sum4 g := by
  simp only [sum4]
  ac_rfl

theorem three_dual_vectors_in_two_span_false
    (p q : Fin 3 → Fin 4 → K) (u : Fin 2 → Fin 4 → K)
    (A : Fin 3 → Fin 2 → K)
    (hp : ∀ i k, p i k = A i 0 * u 0 k + A i 1 * u 1 k)
    (hpair : ∀ i j, dot4 (p i) (q j) = delta i j)
    (one_ne_zero : (1:K) ≠ 0) : False := by
  let B := fun t j => dot4 (u t) (q j)
  apply rank2_cannot_span_three A B _ one_ne_zero
  intro i j
  calc
    A i 0 * B 0 j + A i 1 * B 1 j =
        sum4 (fun k => A i 0 * (u 0 k * q j k)) +
        sum4 (fun k => A i 1 * (u 1 k * q j k)) := by
      simp only [B,dot4,mul_sum4]
    _ = sum4 (fun k => (A i 0 * u 0 k + A i 1 * u 1 k) * q j k) := by
      simp only [ScalarLaws.add_mul,Std.Associative.assoc,sum4_add]
    _ = dot4 (p i) (q j) := by simp only [dot4,hp]
    _ = delta i j := hpair i j

theorem no_three_dual_subset_in_two_span
    (p q : Fin 4 → Fin 4 → K) (u : Fin 2 → Fin 4 → K)
    (r : Fin 3 → Fin 4) (hr : ∀ i j, r i = r j → i=j)
    (A : Fin 3 → Fin 2 → K)
    (hp : ∀ i k, p (r i) k = A i 0 * u 0 k + A i 1 * u 1 k)
    (hpair : ∀ a b, dot4 (p a) (q b) = delta a b)
    (one_ne_zero : (1:K) ≠ 0) : False := by
  apply three_dual_vectors_in_two_span_false
    (fun i => p (r i)) (fun j => q (r j)) u A hp _ one_ne_zero
  intro i j
  rw [hpair]
  by_cases hij : i=j
  · subst j
    simp [delta]
  · have hr' : r i ≠ r j := fun he => hij (hr i j he)
    simp [delta,hij,hr']

theorem dual_complete_annihilator_zero
    (pBase qBase : Fin 4 → Fin 4 → K)
    (hInv : ∀ m k, sum4 (fun b => qBase b m * pBase b k) = delta m k)
    (p : Fin 4 → K)
    (ann : ∀ b, dot4 p (qBase b) = 0) : ∀ k, p k = 0 := by
  intro k
  rw [dual_expand_row pBase qBase hInv p 0 (fun b _ => ann b) k,
    ann 0, ScalarLaws.zero_mul]

end TritCore
#print axioms TritCore.coeff_comparison
#print axioms TritCore.product_basis_false
#print axioms TritCore.dual_expand_row
#print axioms TritCore.dual_expand_col
#print axioms TritCore.dot4_scale_outer
#print axioms TritCore.rank2_cannot_span_three
#print axioms TritCore.three_dual_vectors_in_two_span_false
#print axioms TritCore.no_three_dual_subset_in_two_span
#print axioms TritCore.dual_complete_annihilator_zero
