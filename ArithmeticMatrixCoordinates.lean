import ArithmeticStar
import ExactWireLower
namespace ArithmeticAssembly
open ArithmeticWire (Vec vecOps Preserves)

def scalarWire {R : Type} (o : Ops R) (neg : R → R) : ArithmeticWire.Ops R R :=
  ⟨o.zero,o.add,neg,o.mul⟩

def funWire {R : Type} (o : Ops R) (neg : R → R) (n : Nat) :
    ArithmeticWire.Ops R (Fin n → R) :=
  ⟨fun _ => o.zero, fun x y i => o.add (x i) (y i),
   fun x i => neg (x i), fun a x i => o.mul a (x i)⟩

def asVec {R : Type} : (n : Nat) → (Fin n → R) → Vec R n
  | 0, _ => ()
  | n+1, f => (f 0,asVec n (fun i => f i.succ))
def asFun {R : Type} : (n : Nat) → Vec R n → Fin n → R
  | 0, _, i => Fin.elim0 i
  | n+1, v, i => Fin.cases v.1 (asFun n v.2) i

theorem fun_of_vec {R : Type} (n : Nat) (x : Fin n → R) : asFun n (asVec n x) = x := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact congrFun (ih (fun j => x j.succ)) j

theorem asVec_preserves {R : Type} (o : Ops R) (neg : R → R) (n : Nat) :
    Preserves (funWire o neg n) (vecOps (scalarWire o neg) n) (asVec n) := by
  induction n with
  | zero => exact ⟨rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl⟩
  | succ n ih =>
    refine ⟨?_,?_,?_,?_⟩
    · exact ArithmeticWire.pair_congr rfl ih.zero
    · intro x y
      exact ArithmeticWire.pair_congr rfl (ih.add (fun i => x i.succ) (fun i => y i.succ))
    · intro x
      exact ArithmeticWire.pair_congr rfl (ih.neg (fun i => x i.succ))
    · intro a x
      exact ArithmeticWire.pair_congr rfl (ih.smul a (fun i => x i.succ))

theorem asFun_preserves {R : Type} (o : Ops R) (neg : R → R) (n : Nat) :
    Preserves (vecOps (scalarWire o neg) n) (funWire o neg n) (asFun n) := by
  induction n with
  | zero =>
    refine ⟨funext (fun i => Fin.elim0 i),fun _ _ => funext (fun i => Fin.elim0 i),
      fun _ => funext (fun i => Fin.elim0 i),fun _ _ => funext (fun i => Fin.elim0 i)⟩
  | succ n ih =>
    constructor
    · funext i
      refine Fin.cases rfl (fun j => ?_) i
      exact congrFun ih.zero j
    · intro a b
      funext i
      refine Fin.cases rfl (fun j => ?_) i
      exact congrFun (ih.add a.2 b.2) j
    · intro a
      funext i
      refine Fin.cases rfl (fun j => ?_) i
      exact congrFun (ih.neg a.2) j
    · intro c a
      funext i
      refine Fin.cases rfl (fun j => ?_) i
      exact congrFun (ih.smul c a.2) j

structure NegLaws {R : Type} (o : Ops R) (neg : R → R) : Prop where
  neg_zero : neg o.zero = o.zero
  neg_add : ∀ x y, neg (o.add x y) = o.add (neg x) (neg y)
  mul_neg : ∀ x y, o.mul x (neg y) = neg (o.mul x y)

theorem neg_sum {R : Type} {o : Ops R} {neg : R → R} (h : NegLaws o neg)
    (n : Nat) (f : Fin n → R) :
    neg (sum o n f) = sum o n (fun i => neg (f i)) := by
  induction n with
  | zero => exact h.neg_zero
  | succ n ih => simp only [sum,h.neg_add,ih]

theorem matvec_preserves {R : Type} (o : Ops R) (neg : R → R)
    (h : CommLaws o) (hn : NegLaws o neg)
    {n m : Nat} (M : Mat R n m) :
    Preserves (funWire o neg m) (funWire o neg n) (matvec o M) := by
  constructor
  · funext i
    simp only [funWire,matvec,h.mul_zero,sum_zero h.toLaws]
  · intro x y
    funext i
    simp only [funWire,matvec,h.left_distrib,sum_add h.toLaws]
  · intro x
    funext i
    simp only [funWire,matvec,hn.mul_neg,neg_sum hn]
  · intro a x
    funext i
    simp only [funWire,matvec,mul_sum h.toLaws]
    apply congrArg (sum o m)
    funext j
    rw [←h.mul_assoc, h.mul_comm (M i j), h.mul_assoc]

theorem preserves_comp {R A B C : Type}
    {a : ArithmeticWire.Ops R A} {b : ArithmeticWire.Ops R B}
    {c : ArithmeticWire.Ops R C} {f : A → B} {g : B → C}
    (hf : Preserves a b f) (hg : Preserves b c g) :
    Preserves a c (fun x => g (f x)) :=
  ⟨(congrArg g hf.zero).trans hg.zero,
   fun x y => (congrArg g (hf.add x y)).trans (hg.add (f x) (f y)),
   fun x => (congrArg g (hf.neg x)).trans (hg.neg (f x)),
   fun r x => (congrArg g (hf.smul r x)).trans (hg.smul r (f x))⟩

end ArithmeticAssembly
