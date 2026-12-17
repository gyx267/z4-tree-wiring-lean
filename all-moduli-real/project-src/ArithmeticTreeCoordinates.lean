import ArithmeticRecursiveTree
namespace ArithmeticAssembly.Recursive

def splitFin (a b : Nat) (i : Fin (a*b)) : Fin a × Fin b :=
  have hb : 0 < b := by
    cases b
    · exact False.elim (by simpa using i.isLt)
    · exact Nat.zero_lt_succ _
  (⟨i.val / b, (Nat.div_lt_iff_lt_mul hb).2 i.isLt⟩, ⟨i.val % b, Nat.mod_lt _ hb⟩)

def joinFin (a b : Nat) (xy : Fin a × Fin b) : Fin (a*b) :=
  ⟨b * xy.1.val + xy.2.val, by
    have h₁ : b * xy.1.val + xy.2.val < b * xy.1.val + b :=
      Nat.add_lt_add_left xy.2.isLt _
    have h₂ : b * (xy.1.val + 1) ≤ b * a :=
      Nat.mul_le_mul_left b (Nat.succ_le_of_lt xy.1.isLt)
    rw [Nat.mul_succ] at h₂
    rw [Nat.mul_comm a b]
    exact Nat.lt_of_lt_of_le h₁ h₂⟩

theorem join_split (a b : Nat) (i : Fin (a*b)) : joinFin a b (splitFin a b i) = i := by
  apply Fin.ext
  change b * (i.val / b) + i.val % b = i.val
  rw [Nat.add_comm, Nat.mod_add_div]

theorem split_join (a b : Nat) (i : Fin a × Fin b) : splitFin a b (joinFin a b i) = i := by
  apply Prod.ext <;> apply Fin.ext
  · change (b * i.1.val + i.2.val) / b = i.1.val
    rw [Nat.mul_add_div (Nat.zero_lt_of_lt i.2.isLt), Nat.div_eq_of_lt i.2.isLt, Nat.add_zero]
  · change (b * i.1.val + i.2.val) % b = i.2.val
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.2.isLt]

def productDimension : List Nat → Nat
  | [] => 1
  | n::ns => n * productDimension ns

def splitProduct : (ns : List Nat) → Fin (productDimension ns) → Coords ns
  | [], _ => ()
  | n::ns, i =>
    let a := splitFin n (productDimension ns) i
    (a.1, splitProduct ns a.2)

def joinProduct : (ns : List Nat) → Coords ns → Fin (productDimension ns)
  | [], _ => ⟨0, by decide⟩
  | n::ns, i => joinFin n (productDimension ns) (i.1, joinProduct ns i.2)

theorem join_split_product (ns : List Nat) :
    ∀ i, joinProduct ns (splitProduct ns i) = i := by
  induction ns with
  | nil => intro i; apply Fin.ext; exact (Nat.lt_one_iff.mp i.isLt).symm
  | cons n ns ih =>
    intro i
    simp only [joinProduct, splitProduct, ih]
    exact join_split n (productDimension ns) i

theorem split_join_product (ns : List Nat) :
    ∀ i, splitProduct ns (joinProduct ns i) = i := by
  induction ns with
  | nil => intro i; cases i; rfl
  | cons n ns ih =>
    intro i
    simp only [joinProduct, splitProduct, split_join, ih]
    cases i; rfl

/-- Canonical mixed-radix finite coordinate encoding, including zero dimensions. -/
def canonicalCodec (loc : Nat) (ds : List Nat) :
    Codec (productDimension (loc::ds)) loc ds where
  decode := splitProduct (loc::ds)
  encode := joinProduct (loc::ds)
  inverse := join_split_product (loc::ds)
  inverse' := split_join_product (loc::ds)

#print axioms canonicalCodec
end ArithmeticAssembly.Recursive
