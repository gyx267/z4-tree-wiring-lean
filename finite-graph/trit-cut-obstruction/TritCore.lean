import Std
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace TritCore
noncomputable section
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
noncomputable def sum4 (f : Fin 4 → K) : K := f 0 + f 1 + f 2 + f 3
noncomputable def delta {n : Nat} (a b : Fin n) : K := if a=b then 1 else 0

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

noncomputable def dot4 (p q : Fin 4 → K) : K := sum4 (fun k => p k * q k)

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

class SignedInverseLaws (K : Type u)
    [Zero K] [OfNat K 1] [Add K] [Mul K] [Neg K] : Prop where
  add_neg : ∀ x : K, x + (-x) = 0
  neg_mul : ∀ x y : K, (-x)*y = -(x*y)
  neg_mul_neg : ∀ x y : K, (-x)*(-y) = x*y
  exists_inverse : ∀ x : K, x ≠ 0 → ∃ y : K, x*y=1

section Factoring
variable [Neg K] [SignedInverseLaws K]
theorem add_eq_zero_eq_neg (x y : K) (h : x+y=0) : x = -y := by
  calc
    x = x+0 := (ScalarLaws.add_zero x).symm
    _ = x+(y+(-y)) := by rw [SignedInverseLaws.add_neg]
    _ = (x+y)+(-y) := (Std.Associative.assoc x y (-y)).symm
    _ = -y := by rw [h,ScalarLaws.zero_add]

noncomputable def perp (v : Fin 2 → K) (k : Fin 2) : K := if k=0 then -(v 1) else v 0

theorem perp_factor
    (v : Fin 2 → K) (p : Fin 2 → Fin 2 → K)
    (hv : v 0 ≠ 0 ∨ v 1 ≠ 0)
    (ann : ∀ l, v 0*p 0 l + v 1*p 1 l = 0) :
    ∃ t : Fin 2 → K, ∀ k l, p k l = perp v k * t l := by
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := Or.resolve_left hv (by exact fun h => h h0)
    obtain ⟨w,hw⟩ := SignedInverseLaws.exists_inverse (v 1) h1
    refine ⟨fun l => -(w*p 0 l),?_⟩
    intro k l
    have hk : k=0 ∨ k=1 := by omega
    rcases hk with rfl | rfl
    · change p 0 l = (-v 1) * (-(w*p 0 l))
      rw [SignedInverseLaws.neg_mul_neg,← Std.Associative.assoc (op:=(·*·)),hw,ScalarLaws.one_mul]
    · have hh := ann l
      rw [h0,ScalarLaws.zero_mul,ScalarLaws.zero_add] at hh
      have h' : w*(v 1*p 1 l)=w*0 := congrArg (fun x => w*x) hh
      rw [← Std.Associative.assoc (op:=(·*·)),Std.Commutative.comm (op:=(·*·)) w (v 1),hw,
        ScalarLaws.one_mul,ScalarLaws.mul_zero] at h'
      simpa [perp,h0,ScalarLaws.zero_mul] using h'
  · obtain ⟨w,hw⟩ := SignedInverseLaws.exists_inverse (v 0) h0
    refine ⟨fun l => w*p 1 l,?_⟩
    intro k l
    have hk : k=0 ∨ k=1 := by omega
    rcases hk with rfl | rfl
    · have hn := ann l
      have h' : w*(v 0*p 0 l + v 1*p 1 l)=w*0 := congrArg (fun x => w*x) hn
      rw [ScalarLaws.mul_add,← Std.Associative.assoc (op:=(·*·)) w (v 0) (p 0 l),
        Std.Commutative.comm (op:=(·*·)) w (v 0),hw,ScalarLaws.one_mul,ScalarLaws.mul_zero] at h'
      have hp := add_eq_zero_eq_neg _ _ h'
      change p 0 l = (-v 1)*(w*p 1 l)
      rw [SignedInverseLaws.neg_mul,hp]
      congr 1
      ac_rfl
    · change p 1 l = v 0*(w*p 1 l)
      rw [← Std.Associative.assoc (op:=(·*·)),hw,ScalarLaws.one_mul]

end Factoring

noncomputable def fst4 (k : Fin 4) : Fin 2 := ⟨k.val/2, by omega⟩
noncomputable def snd4 (k : Fin 4) : Fin 2 := ⟨k.val%2, by omega⟩
noncomputable def tensorFlat (u v : Fin 2 → K) (k : Fin 4) : K := u (fst4 k) * v (snd4 k)
noncomputable def dot2 (u v : Fin 2 → K) : K := u 0*v 0 + u 1*v 1

theorem tensorFlat_dot (u v s t : Fin 2 → K) :
    dot4 (tensorFlat u v) (tensorFlat s t) = dot2 u s * dot2 v t := by
  unfold dot4 sum4 tensorFlat dot2
  have h00 : fst4 0=0 := rfl
  have h01 : snd4 0=0 := rfl
  have h10 : fst4 1=0 := rfl
  have h11 : snd4 1=1 := rfl
  have h20 : fst4 2=1 := rfl
  have h21 : snd4 2=0 := rfl
  have h30 : fst4 3=1 := rfl
  have h31 : snd4 3=1 := rfl
  simp only [h00,h01,h10,h11,h20,h21,h30,h31,ScalarLaws.add_mul,ScalarLaws.mul_add]
  ac_rfl

theorem tensorFlat_nonzero (u v : Fin 2→K) (nz : ∃ i j, u i*v j ≠ 0) :
    ∃ k, tensorFlat u v k ≠ 0 := by
  obtain ⟨i,j,h⟩ := nz
  have hi : i=0 ∨ i=1 := by omega
  have hj : j=0 ∨ j=1 := by omega
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩
  · exact ⟨3,h⟩

theorem shared_first_factor_no_three
    (p q : Fin 4 → Fin 4 → K) (r : Fin 3 → Fin 4)
    (hr : ∀ i j, r i=r j → i=j)
    (u : Fin 2 → K) (v : Fin 3 → Fin 2 → K)
    (hp : ∀ i, p (r i) = tensorFlat u (v i))
    (hpair : ∀ a b, dot4 (p a) (q b) = delta a b)
    (one_ne_zero : (1:K) ≠ 0) : False := by
  apply no_three_dual_subset_in_two_span p q
    (fun z => tensorFlat u (fun k => delta z k)) r hr v _ hpair one_ne_zero
  intro i k
  rw [hp i]
  have hk : snd4 k=0 ∨ snd4 k=1 := by omega
  rcases hk with hk|hk <;>
    simp [tensorFlat,hk,delta,ScalarLaws.mul_zero,ScalarLaws.mul_one,
      ScalarLaws.zero_mul,ScalarLaws.one_mul,ScalarLaws.zero_add,
      ScalarLaws.add_zero,Std.Commutative.comm (op:=(·*·))]

theorem shared_second_factor_no_three
    (p q : Fin 4 → Fin 4 → K) (r : Fin 3 → Fin 4)
    (hr : ∀ i j, r i=r j → i=j)
    (u : Fin 3 → Fin 2 → K) (v : Fin 2 → K)
    (hp : ∀ i, p (r i) = tensorFlat (u i) v)
    (hpair : ∀ a b, dot4 (p a) (q b) = delta a b)
    (one_ne_zero : (1:K) ≠ 0) : False := by
  apply no_three_dual_subset_in_two_span p q
    (fun z => tensorFlat (fun k => delta z k) v) r hr u _ hpair one_ne_zero
  intro i k
  rw [hp i]
  have hk : fst4 k=0 ∨ fst4 k=1 := by omega
  rcases hk with hk|hk <;>
    simp [tensorFlat,hk,delta,ScalarLaws.mul_zero,ScalarLaws.mul_one,
      ScalarLaws.zero_mul,ScalarLaws.one_mul,ScalarLaws.zero_add,ScalarLaws.add_zero]

theorem union_shared_kernels_false
    (pBase : Fin 4 → Fin 4 → K)
    (α β : Fin 4→Fin 2→K)
    (hInv : ∀ m k, sum4 (fun b => tensorFlat (α b) (β b) m * pBase b k) = delta m k)
    (u v : Fin 2 → K)
    (nz : ∃ i j, u i*v j ≠ 0)
    (ann : ∀ a, dot2 u (α a)=0 ∨ dot2 v (β a)=0) : False := by
  have hAnn : ∀ a, dot4 (tensorFlat u v) (tensorFlat (α a) (β a))=0 := by
    intro a
    rw [tensorFlat_dot]
    rcases ann a with ha|ha
    · rw [ha,ScalarLaws.zero_mul]
    · rw [ha,ScalarLaws.mul_zero]
  have hzero := dual_complete_annihilator_zero pBase
    (fun a => tensorFlat (α a) (β a)) hInv (tensorFlat u v) hAnn
  obtain ⟨k,hk⟩ := tensorFlat_nonzero u v nz
  exact hk (hzero k)

end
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
#print axioms TritCore.perp_factor
#print axioms TritCore.tensorFlat_dot
#print axioms TritCore.shared_first_factor_no_three
#print axioms TritCore.shared_second_factor_no_three
#print axioms TritCore.union_shared_kernels_false
