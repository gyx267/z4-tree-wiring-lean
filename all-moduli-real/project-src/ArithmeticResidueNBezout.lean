import ExactWireLower

namespace ArithmeticWire

def residueNOps (n : Nat) : Ops (Fin (n+1)) (Fin (n+1)) :=
  ⟨0, (·+·), fun x => 0-x, (·*·)⟩

theorem residueNLaws (n : Nat) : Laws (residueNOps n) where
  zadd := rfl
  zneg := Fin.sub_self
  zsmul := Fin.mul_zero
  addNeg := by
    intro x
    apply Fin.ext
    change (x + (0-x)).val = 0
    simp only [Fin.val_add, Fin.coe_sub, Fin.val_zero, Nat.add_zero, Nat.add_mod_mod]
    rw [Nat.add_comm, Nat.sub_add_cancel (Nat.le_of_lt x.isLt), Nat.mod_self]
  addSub := by
    intro x y
    apply Fin.ext
    change (x + (y + (0-x))).val = y.val
    simp only [Fin.val_add, Fin.coe_sub, Fin.val_zero, Nat.add_zero, Nat.add_mod_mod]
    rw [← Nat.add_assoc, Nat.add_comm x.val y.val, Nat.add_assoc,
      Nat.add_comm x.val (n + 1 - x.val), Nat.sub_add_cancel (Nat.le_of_lt x.isLt)]
    simp [Nat.mod_eq_of_lt y.isLt]

private theorem leastNatOfWitness (P : Nat → Prop) (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → x ≤ y := by
  classical
  obtain ⟨x,hx⟩ := h
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases s : ∃ y < x, P y
    · obtain ⟨y, hy, hp⟩ := s
      exact ih y hy hp
    · exact ⟨x,hx, fun y hp => by
        exact Nat.le_of_not_gt (fun hn => s ⟨y,hn,hp⟩)⟩

theorem residueNBezout (n : Nat) : Bezout (residueNOps n) := by
  classical
  intro g
  by_cases h : ∃ a : Fin (n+1), 0 < a.val ∧ Span (residueNOps n) g a
  · obtain ⟨aVal, ⟨ha, haVal, haPos, haSpan⟩, hmin⟩ :=
      leastNatOfWitness
        (fun v => ∃ a : Fin (n+1), a.val = v ∧ 0 < a.val ∧ Span (residueNOps n) g a)
        (by obtain ⟨a,hp,hs⟩ := h; exact ⟨a.val,a,rfl,hp,hs⟩)
    refine ⟨ha,haSpan,?_⟩
    intro b hb
    let q : Fin (n+1) := ⟨b.val / ha.val, Nat.lt_of_le_of_lt (Nat.div_le_self _ _) b.isLt⟩
    have hprod : q.val * ha.val ≤ b.val := Nat.div_mul_le_self _ _
    have hv : (q * ha).val = q.val * ha.val := by
      rw [Fin.val_mul, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hprod b.isLt)]
    have hle : q * ha ≤ b := show (q * ha).val ≤ b.val from hv.symm ▸ hprod
    let r := b - q * ha
    have hr : r.val = b.val % ha.val := by
      change (b - q * ha).val = b.val % ha.val
      rw [Fin.coe_sub_iff_le.mpr hle,hv]
      change b.val - (b.val / ha.val) * ha.val = b.val % ha.val
      have hdiv := Nat.mod_add_div b.val ha.val
      rw [Nat.mul_comm ha.val (b.val / ha.val)] at hdiv
      omega
    have hspan : Span (residueNOps n) g r := by
      have heq : (residueNOps n).add b ((residueNOps n).neg ((residueNOps n).smul q ha)) = r := by
        apply Fin.ext
        change (b + (0-q*ha)).val = (b-q*ha).val
        simp only [Fin.val_add, Fin.coe_sub, Fin.val_zero, Nat.add_zero, Nat.add_mod_mod]
        rw [Nat.add_comm b.val]
      rw [← heq]
      exact .add (.gen hb) (.neg (.smul q haSpan))
    have hrZero : r.val = 0 := by
      by_cases hz : r.val = 0
      · exact hz
      have hlt := Nat.mod_lt b.val haPos
      have hge := hmin r.val ⟨r,rfl,by omega,hspan⟩
      omega
    refine ⟨q,Fin.ext ?_⟩
    change b.val = (q * ha).val
    rw [hv]
    have hdiv := Nat.mod_add_div b.val ha.val
    rw [Nat.mul_comm ha.val (b.val / ha.val)] at hdiv
    change b.val = (b.val / ha.val) * ha.val
    omega
  · refine ⟨0,.zero,?_⟩
    intro b hb
    refine ⟨0,Fin.ext ?_⟩
    change b.val = 0
    by_cases hz : b.val = 0
    · exact hz
    exact False.elim (h ⟨b,by omega,.gen hb⟩)

private theorem finPlusAssoc {m : Nat} (a b c : Fin (m+1)) : a + b + c = a + (b + c) := by
  apply Fin.ext
  simp only [Fin.val_add,Nat.mod_add_mod,Nat.add_mod_mod,Nat.add_assoc]

private theorem finPlusComm {m : Nat} (a b : Fin (m+1)) : a + b = b + a := by
  exact Fin.ext (by simp only [Fin.val_add, Nat.add_comm])

private theorem finTimesLeft {m : Nat} (a b c : Fin (m+1)) :
    (a + b) * c = a * c + b * c := by
  apply Fin.ext
  simp only [Fin.val_mul,Fin.val_add]
  have he := Nat.mul_mod (a.val + b.val) c.val (m+1)
  rw [Nat.mod_eq_of_lt c.isLt] at he
  calc
    ((a.val + b.val) % (m+1) * c.val) % (m+1) =
      ((a.val+b.val) * c.val) % (m+1) := he.symm
    _ = (a.val * c.val + b.val * c.val) % (m+1) := by rw [Nat.add_mul]
    _ = (a.val * c.val % (m+1) + b.val * c.val % (m+1)) % (m+1) := Nat.add_mod _ _ _

private theorem finTimesRight {m : Nat} (a b c : Fin (m+1)) :
    a * (b + c) = a * b + a * c := by
  rw [Fin.mul_comm a (b+c),finTimesLeft,Fin.mul_comm b a,Fin.mul_comm c a]

private theorem finInverseUnique {m : Nat} (a b : Fin (m+1)) (h : a + b = 0) :
    b = 0 - a := by
  have hn : a + (0-a) = 0 := (residueNLaws m).addNeg a
  calc
    b = 0 + b := (Fin.zero_add b).symm
    _ = ((0-a) + a) + b := by rw [finPlusComm (0-a) a,hn]
    _ = (0-a) + (a + b) := finPlusAssoc _ _ _
    _ = 0-a := by rw [h,Fin.add_zero]

theorem residueNCutScalar (n : Nat) : CutScalar (residueNOps n) where
  zeroAdd := Fin.zero_add
  addComm := finPlusComm
  addAssoc := finPlusAssoc
  leftZero := Fin.zero_mul
  distribL := finTimesLeft
  distribR := finTimesRight
  negMul := by
    intro a b
    apply finInverseUnique
    change a*b + (0-a)*b = 0
    have ha : a + (0-a) = 0 := (residueNLaws n).addNeg a
    rw [← finTimesLeft,ha,Fin.zero_mul]
  negAdd := by
    intro a b
    symm
    apply finInverseUnique
    change (a+b)+((0-a)+(0-b))=0
    have ha : a + (0-a) = 0 := (residueNLaws n).addNeg a
    rw [← finPlusAssoc (a+b) (0-a) (0-b),finPlusAssoc a b (0-a),finPlusComm b (0-a),
      ← finPlusAssoc a (0-a) b,ha,Fin.zero_add]
    exact (residueNLaws n).addNeg b
  mulAssoc := Fin.mul_assoc

theorem residueNCutProduct (n : Nat) : CutProductLaws (residueNOps n) (1 : Fin (n+1)) :=
  ⟨Fin.one_mul,Fin.mul_comm,Fin.mul_assoc⟩

#print axioms residueNBezout
#print axioms residueNCutScalar
#print axioms residueNCutProduct

end ArithmeticWire

namespace ArithmeticWire

theorem exists_exact_generator_rank {R V : Type} (o : Ops R V) (rows : List V) :
    ∃ r, ∀ k, HasSmallSpan o k rows ↔ r ≤ k := by
  obtain ⟨r, hr, least⟩ := leastNatOfWitness (fun k => HasSmallSpan o k rows)
    ⟨rows.length, rows, Nat.le_refl _, fun _ => Iff.rfl⟩
  refine ⟨r, fun k => ⟨least k,?_⟩⟩
  rintro h
  obtain ⟨s,hn,hs⟩ := hr
  exact ⟨s,Nat.le_trans hn h,hs⟩

#print axioms exists_exact_generator_rank
end ArithmeticWire

namespace ArithmeticWeightedTree
open ArithmeticWire

/-- For any positive modulus and abstract finite rooted-edge routing, the product
of the exact cut-row generator counts, raised to the integer edge lengths
and padded to at least one, lower-bounds every realizing network.
No assertion of simultaneous attainment is made here. -/
theorem residueN_exact_cut_routed_lower {W V E : Type}
    [DecidableEq W] [DecidableEq V] [DecidableEq E]
    {I J : E → Type} (m : Nat) (route : V → List E) (len : E → Nat)
    (vertices : List V) (edges : List E)
    (T : ∀ e, I e → J e → Fin (m+1))
    (indices : ∀ e, List (I e)) :
    let o := residueNOps m
    let one : Fin (m+1) := 1
    ∃ rk : E → Nat,
      (∀ e k, HasSmallSpan (columnOps o) k ((indices e).map (T e)) ↔ rk e ≤ k) ∧
      ∀ (ends : W → V × V) (d : W → Nat) (wires : List W) (_hn : wires.Nodup)
        (env : W → Nat) (L : ∀ e, V → I e → (W → Nat) → Fin (m+1))
        (B : ∀ e, V → J e → (W → Nat) → Fin (m+1)),
        (∀ w ∈ wires, 1 ≤ d w) →
        (∀ e ∈ edges, ∀ i j,
          networkEntry o one (rootedSide route e) ends d vertices wires env (L e) (B e) i j =
            T e i j) →
        product (fun e => (max 1 (rk e))^(len e)) edges ≤
          product (fun w => (d w)^(rootedPathCost route len edges (ends w).1 (ends w).2)) wires := by
  intro o one
  let ex := fun e => exists_exact_generator_rank (columnOps o) ((indices e).map (T e))
  let rk := fun e => Classical.choose (ex e)
  have cert := fun e => Classical.choose_spec (ex e)
  refine ⟨rk,cert,?_⟩
  intro ends d wires hn env L B valid realization
  apply rooted_integer_network_lower (residueNLaws m) (residueNCutScalar m)
      (residueNBezout m) (residueNCutProduct m) route ends d len rk vertices wires
      edges hn env L B indices valid
  intro e he k h
  apply (cert e k).mp
  have eq : T e = fun i j => networkEntry o one (rootedSide route e) ends d
    vertices wires env (L e) (B e) i j := by
    funext i j
    exact (realization e he i j).symm
  rw [eq]
  exact h

#print axioms residueN_exact_cut_routed_lower
end ArithmeticWeightedTree
