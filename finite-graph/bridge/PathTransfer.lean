import CycleThreshold
import FiniteWire
noncomputable section
open scoped BigOperators
open WireGraph
namespace TriangleGap.Bridge
open Cycle
variable {K : Type*} [CommSemiring K] {n : ℕ}
abbrev Dim (n : ℕ) := Fin (n+1) → ℕ
abbrev Inner (K : Type*) (D : Dim n) :=
  (i : Fin n) → Mat K (D i.castSucc) (D i.succ)
abbrev Lab (D : Dim n) := (i : Fin (n+1)) → Fin (D i)
noncomputable def weight (D : Dim n) (X : Inner K D) (f : Lab D) :=
  ∏ i, X i (f i.castSucc) (f i.succ)
noncomputable def transfer (D : Dim n) (X : Inner K D) :
    Mat K (D 0) (D (Fin.last n)) :=
  Matrix.of fun i j =>
    ∑ f : Lab D, if f 0 = i ∧ f (Fin.last n) = j then weight D X f else 0

theorem sum_cons {m : ℕ} (D : Fin (m+1) → ℕ)
    (F : ((i : Fin (m+1)) → Fin (D i)) → K) :
    ∑ f, F f = ∑ x, ∑ g, F (Fin.cons x g) := by
  rw [← Fintype.sum_prod_type' (fun x g => F (Fin.cons x g))]
  symm
  exact Fintype.sum_equiv (Fin.consEquiv (fun i => Fin (D i))) _ _ (fun _ => rfl)

theorem single_transfer (D : Dim 0) (X : Inner K D) : transfer D X = (1 : Mat K (D 0) (D 0)) := by
  apply Matrix.ext
  intro i j
  unfold transfer
  rw [Matrix.of_apply,sum_cons D]
  change (∑ x : Fin (D 0), ∑ g : (i : Fin 0) → Fin (D i.succ),
    if (Fin.cons (α := fun t => Fin (D t)) x g) 0 = i ∧
       (Fin.cons (α := fun t => Fin (D t)) x g) 0 = j then weight D X (Fin.cons x g) else 0) =
    (1 : Mat K (D 0) (D 0)) i j
  simp only [Fin.cons_zero,ite_and, Fintype.sum_unique,weight,Finset.univ_eq_empty,
    Finset.prod_empty,Finset.sum_ite_eq',Finset.mem_univ,if_true,Matrix.one_apply]

theorem step_transfer (D : Dim (n+1)) (X : Inner K D) :
    transfer D X = X 0 * transfer (n := n) (fun i => D i.succ) (fun i => X i.succ) := by
  ext i j
  let D' : Dim n := fun i => D i.succ
  let Y : Inner K D' := fun i => X i.succ
  change transfer D X i j = (X 0 * transfer D' Y) i j
  have hw (x : Fin (D 0)) (f : Lab D') :
      weight D X (Fin.cons x f) = X 0 x (f 0) * weight D' Y f := by
    unfold weight
    rw [Fin.prod_univ_succ]
    simp only [Fin.castSucc_zero,Fin.cons_zero,Fin.cons_succ,← Fin.succ_castSucc]
    rfl
  change (∑ f : Lab D, if f 0 = i ∧ f (Fin.last n).succ = j then weight D X f else 0) = _
  rw [sum_cons D,Matrix.mul_apply]
  simp only [Fin.cons_zero,Fin.cons_succ,hw,ite_and,transfer,Matrix.of_apply]
  simp_rw [← Finset.ite_sum_zero]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simp only [Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin (D' 0)))]
  simp
  rfl


theorem compress_route (D : Dim n) (X : Inner K D) (hd : ∀ i, 0 < D i) :
    Route (n+1) (D 0) (D (Fin.last n)) (∏ i, D i) (transfer D X) := by
  induction n with
  | zero =>
    rw [single_transfer,Fin.prod_univ_succ]
    simp only [Finset.univ_eq_empty,Finset.prod_empty,mul_one]
    exact Route.edge (hd 0)
  | succ n ih =>
    rw [step_transfer,Fin.prod_univ_succ]
    exact Route.step (hd 0) (X 0) (ih (fun i => D i.succ) (fun i => X i.succ) (fun i => hd i.succ))

noncomputable def consD (a : ℕ) (D : Dim n) : Dim (n+1) :=
  Fin.cases (motive := fun _ => ℕ) a D

noncomputable def consX {a : ℕ} (D : Dim n) (X : Mat K a (D 0)) (Y : Inner K D) :
    Inner K (consD a D) :=
  Fin.cases (motive := fun j => Mat K (consD a D j.castSucc) (consD a D j.succ))
    X (fun i => Y i)

theorem expand_route {m a b p : ℕ} {M : Mat K a b} (h : Route m a b p M)
    (P : ∀ _n a b _p : ℕ, Mat K a b → Prop)
    (hp : ∀ (l : ℕ) (D : Dim l) (X : Inner K D), (∀ i, 0 < D i) →
      P (l+1) (D 0) (D (Fin.last l)) (∏ i, D i) (transfer D X)) : P m a b p M := by
  induction h generalizing P with
  | @edge a ha =>
    have hh := hp 0 (fun _ => a) (fun i => Fin.elim0 i) (fun _ => ha)
    rw [single_transfer,Fin.prod_univ_succ] at hh
    simp only [Finset.univ_eq_empty,Finset.prod_empty,mul_one] at hh
    exact hh
  | @step n a b c p ha X Y _ ih =>
    apply ih (fun n b c p Y => ∀ U : Mat K a b, P (n+1) a c (a*p) (U*Y)) _ X
    intro l D Z hd U
    have hpos : ∀ i, 0 < consD a D i := by
      intro i
      cases i using Fin.cases with
      | zero => exact ha
      | succ i => exact hd i
    have hh := hp (l+1) (consD a D) (consX D U Z) hpos
    rw [step_transfer,Fin.prod_univ_succ] at hh
    exact hh

end TriangleGap.Bridge

