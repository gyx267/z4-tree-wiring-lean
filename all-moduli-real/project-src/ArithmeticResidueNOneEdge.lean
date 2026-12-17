import ArithmeticResidueNBezout
import ArithmeticResidue4Smith
namespace ArithmeticWire

theorem residueNModules (m : Nat) : ModuleIdentities (residueNOps m) (residueNOps m) where
  leftZero := Fin.zero_add
  rightZero := Fin.add_zero
  addRightZero := Fin.add_zero
  assoc := (residueNCutScalar m).addAssoc
  comm := (residueNCutScalar m).addComm
  negZero := Fin.sub_self
  negAdd := (residueNCutScalar m).negAdd
  zeroScale := Fin.zero_mul
  scaleZero := Fin.mul_zero
  addScale := (residueNCutScalar m).distribL
  negScale := (residueNCutScalar m).negMul
  scaleAdd := (residueNCutScalar m).distribR
  mulScale := Fin.mul_assoc
  localUnit := fun x => ⟨1,Fin.one_mul x⟩

theorem residueNScaleUnit (m n : Nat) (x : Vec (Fin (m+1)) n) :
    (vecOps (residueNOps m) n).smul 1 x = x := by
  induction n with
  | zero => cases x; rfl
  | succ n ih =>
    rcases x with ⟨a,w⟩
    exact pair_congr (Fin.one_mul a) (ih w)

theorem residueNVectorModule (m n : Nat) :
    ModuleIdentities (residueNOps m) (vecOps (residueNOps m) n) := by
  induction n with
  | zero =>
    exact ⟨fun _ => rfl, fun _ => rfl, (residueNModules m).addRightZero,
      fun _ _ _ => rfl, fun _ _ => rfl, rfl, fun _ _ => rfl,
      fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl,
      fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun x => ⟨1,rfl⟩⟩
  | succ n ih =>
    let a := (residueNModules m)
    exact ⟨
      fun x => pair_congr (a.leftZero x.1) (ih.leftZero x.2),
      fun x => pair_congr (a.rightZero x.1) (ih.rightZero x.2),
      a.addRightZero,
      fun x y z => pair_congr (a.assoc x.1 y.1 z.1) (ih.assoc x.2 y.2 z.2),
      fun x y => pair_congr (a.comm x.1 y.1) (ih.comm x.2 y.2),
      pair_congr a.negZero ih.negZero,
      fun x y => pair_congr (a.negAdd x.1 y.1) (ih.negAdd x.2 y.2),
      fun x => pair_congr (a.zeroScale x.1) (ih.zeroScale x.2),
      fun c => pair_congr (a.scaleZero c) (ih.scaleZero c),
      fun c d x => pair_congr (a.addScale c d x.1) (ih.addScale c d x.2),
      fun c x => pair_congr (a.negScale c x.1) (ih.negScale c x.2),
      fun c x y => pair_congr (a.scaleAdd c x.1 y.1) (ih.scaleAdd c x.2 y.2),
      fun c d x => pair_congr (a.mulScale c d x.1) (ih.mulScale c d x.2),
      fun x => ⟨1,residueNScaleUnit m (n+1) x⟩⟩

theorem residueN_positive_direct_wire_iff (m arity k : Nat) (hk : 0 < k)
    (rows : List (Vec (Fin (m+1)) arity)) :
    PositiveDirectWireAtMost (residueNOps m) (vecOps (residueNOps m) arity) k rows ↔
    HasSmallSpan (vecOps (residueNOps m) arity) k rows :=
  positive_direct_wire_iff_generator_bound (residueNOps m) (residueNLaws m) (residueNBezout m)
    (vecOps (residueNOps m) arity) (residueNVectorModule m arity) k hk rows

/-- For any positive modulus and finite matrix of arbitrary rectangular dimensions
the least positive width of an explicit one-edge factorization is precisely
the cut row module's generator rank floored at one. The width is attainable. -/
theorem residueN_exact_positive_direct_wire (m arity : Nat)
    (rows : List (Vec (Fin (m+1)) arity)) :
    let o := residueNOps m
    let v := vecOps o arity
    ∃ r,
      (∀ k, HasSmallSpan v k rows ↔ r ≤ k) ∧
      (∀ k, PositiveDirectWireAtMost o v k rows ↔ max 1 r ≤ k) ∧
      ∃ (gs : List (Vec (Fin (m+1)) arity)) (cs : List (Vec (Fin (m+1)) gs.length)),
        gs.length = max 1 r ∧ cs.map (evaluateCoefficients v gs) = rows := by
  intro o v
  obtain ⟨r,hr⟩ := exists_exact_generator_rank v rows
  have key (k : Nat) : PositiveDirectWireAtMost o v k rows ↔ max 1 r ≤ k := by
    by_cases hk : 0 < k
    · rw [residueN_positive_direct_wire_iff m arity k hk, hr k]
      omega
    · constructor
      · rintro ⟨gs,cs,hpos,hle,hmap⟩
        omega
      · intro hb
        omega
  refine ⟨r,hr,key,?_⟩
  obtain ⟨gs,cs,hpos,hle,hmap⟩ := (key _).mpr (Nat.le_refl _)
  have hge := (key gs.length).mp ⟨gs,cs,hpos,Nat.le_refl _,hmap⟩
  exact ⟨gs,cs,Nat.le_antisymm hle hge,hmap⟩

#print axioms residueNVectorModule
#print axioms residueN_exact_positive_direct_wire
end ArithmeticWire
