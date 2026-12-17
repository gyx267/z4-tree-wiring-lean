import ArithmeticMatrixCoordinates
namespace ArithmeticAssembly
open ArithmeticWire (Vec vecOps Preserves)

def basis {R : Type} {o : Ops R} (u : UnitOps R o) {n : Nat} (j i : Fin n) : R :=
  if i = j then u.one else o.zero

theorem sum_select {R : Type} {o : Ops R} (h : Laws o) (n : Nat) (f : Fin n → R)
    (i : Fin n) : sum o n (fun j => if i = j then f j else o.zero) = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    induction i using Fin.lastCases with
    | last =>
      have ne (j : Fin n) : Fin.last n ≠ j.castSucc := by
        intro he
        have hv := congrArg Fin.val he
        change n = j.val at hv
        exact (Nat.ne_of_lt j.isLt) hv.symm
      simp only [sum, ne, if_false, if_true, sum_zero h, h.zero_add]
    | cast i =>
      have ne : i.castSucc ≠ Fin.last n := by
        intro he
        have hv := congrArg Fin.val he
        change i.val = n at hv
        exact (Nat.ne_of_lt i.isLt) hv
      simp only [sum, ne, Fin.castSucc_inj, if_false, h.add_zero]
      exact ih _ i

theorem basis_expand {R : Type} {o : Ops R} (h : CommLaws o) (u : UnitOps R o)
    {n : Nat} (x : Fin n → R) :
    (fun i => sum o n (fun j => o.mul (x j) (basis u j i))) = x := by
  funext i
  simp only [basis, h.mul_comm _ (ite _ _ _)]
  have hx : (fun j => o.mul (if i = j then u.one else o.zero) (x j)) =
      (fun j => if i = j then x j else o.zero) := by
    funext j; split <;> simp_all only [if_true, if_false, u.one_mul, h.zero_mul]
  rw [hx, sum_select h.toLaws]

theorem preserve_sum {R : Type} {o : Ops R} {neg : R → R}
    {d w : Nat} {f : (Fin w → R) → (Fin d → R)}
    (hf : Preserves (funWire o neg w) (funWire o neg d) f)
    (n : Nat) (xs : Fin n → Fin w → R) :
    f (fun i => sum o n (fun j => xs j i)) = fun i => sum o n (fun j => f (xs j) i) := by
  induction n with
  | zero => exact hf.zero
  | succ n ih =>
    change f ((funWire o neg w).add (fun i => sum o n (fun j => xs j.castSucc i)) (xs (Fin.last n))) = _
    rw [hf.add, ih]
    rfl

theorem matrix_of_linear {R : Type} {o : Ops R} {neg : R → R}
    (h : CommLaws o) (u : UnitOps R o)
    {d w : Nat} (f : (Fin w → R) → (Fin d → R))
    (hf : Preserves (funWire o neg w) (funWire o neg d) f) :
    ∃ M : Mat R d w, (∀ x, matvec o M x = f x) := by
  refine ⟨fun i j => f (basis u j) i, ?_⟩
  intro x
  have hex : f x = fun i => sum o w (fun j => f ((funWire o neg w).smul (x j) (basis u j)) i) :=
    (congrArg f (basis_expand h u x).symm).trans (preserve_sum hf _ _)
  funext i
  rw [congrFun hex i]
  change sum o w (fun j => o.mul (f (basis u j) i) (x j)) = _
  congr 1
  funext j
  rw [hf.smul]
  exact h.mul_comm _ _

theorem vec_of_fun {R : Type} (n : Nat) (x : Vec R n) : asVec n (asFun n x) = x := by
  induction n with
  | zero => cases x; rfl
  | succ n ih =>
    exact ArithmeticWire.pair_congr rfl (ih x.2)

theorem matrices_of_splits {R : Type} {o : Ops R} {neg : R → R}
    (h : CommLaws o) (u : UnitOps R o)
    {d w : Nat} (e : Vec R w → Vec R d) (p : Vec R d → Vec R w)
    (he : Preserves (vecOps (scalarWire o neg) w) (vecOps (scalarWire o neg) d) e)
    (hp : Preserves (vecOps (scalarWire o neg) d) (vecOps (scalarWire o neg) w) p)
    (round : ∀ a, p (e a) = a) :
    ∃ (E : Mat R d w) (P : Mat R w d),
      (∀ a, matvec o P (matvec o E a) = a) ∧
      (∀ x : Fin d → R, e (p (asVec d x)) = asVec d x → ∃ a, x = matvec o E a) := by
  obtain ⟨E,hE⟩ := matrix_of_linear h u _ (preserves_comp
    (preserves_comp (asVec_preserves o neg w) he) (asFun_preserves o neg d))
  obtain ⟨P,hP⟩ := matrix_of_linear h u _ (preserves_comp
    (preserves_comp (asVec_preserves o neg d) hp) (asFun_preserves o neg w))
  refine ⟨E,P,?_,?_⟩
  · intro a
    simp only [hP,hE,vec_of_fun,round,fun_of_vec]
  · intro x hx
    refine ⟨asFun w (p (asVec d x)),?_⟩
    simp only [hE,vec_of_fun,hx,fun_of_vec]

#print axioms matrix_of_linear
#print axioms matrices_of_splits
end ArithmeticAssembly
