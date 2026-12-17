import ExactWireLower

namespace ArithmeticWire

-- Explicit module identities. They are hypotheses about the coefficient
-- operations, not new axioms in the Lean environment.
structure ModuleIdentities {R W : Type} (o : Ops R R) (v : Ops R W) : Prop where
  leftZero : ∀ x, v.add v.zero x = x
  rightZero : ∀ x, v.add x v.zero = x
  addRightZero : ∀ c, o.add c o.zero = c
  assoc : ∀ x y z, v.add (v.add x y) z = v.add x (v.add y z)
  comm : ∀ x y, v.add x y = v.add y x
  negZero : v.neg v.zero = v.zero
  negAdd : ∀ x y, v.neg (v.add x y) = v.add (v.neg x) (v.neg y)
  zeroScale : ∀ x, v.smul o.zero x = v.zero
  scaleZero : ∀ c, v.smul c v.zero = v.zero
  addScale : ∀ a b x, v.smul (o.add a b) x = v.add (v.smul a x) (v.smul b x)
  negScale : ∀ a x, v.smul (o.neg a) x = v.neg (v.smul a x)
  scaleAdd : ∀ c x y, v.smul c (v.add x y) = v.add (v.smul c x) (v.smul c y)
  mulScale : ∀ a b x, v.smul (o.smul a b) x = v.smul a (v.smul b x)
  localUnit : ∀ x, ∃ a, v.smul a x = x

def evaluateCoefficients {R W : Type} (v : Ops R W) :
    (gs : List W) → Vec R gs.length → W
  | [], _ => v.zero
  | g::gs, c => v.add (v.smul c.1 g) (evaluateCoefficients v gs c.2)

theorem shuffle_add {R W : Type} {o : Ops R R} {v : Ops R W}
    (l : ModuleIdentities o v) (a b c d : W) :
    v.add (v.add a b) (v.add c d) = v.add (v.add a c) (v.add b d) := by
  calc
    _ = v.add a (v.add b (v.add c d)) := l.assoc _ _ _
    _ = v.add a (v.add (v.add b c) d) := congrArg (v.add a) (l.assoc _ _ _).symm
    _ = v.add a (v.add (v.add c b) d) := by rw [l.comm b c]
    _ = v.add a (v.add c (v.add b d)) := congrArg (v.add a) (l.assoc _ _ _)
    _ = _ := (l.assoc _ _ _).symm

theorem evaluate_preserves {R W : Type} {o : Ops R R} {v : Ops R W}
    (l : ModuleIdentities o v) (gs : List W) :
    Preserves (vecOps o gs.length) v (evaluateCoefficients v gs) := by
  induction gs with
  | nil =>
    exact ⟨rfl,fun _ _ => (l.leftZero _).symm,fun _ => l.negZero.symm,
      fun c _ => (l.scaleZero c).symm⟩
  | cons a gs ih =>
    constructor
    · change v.add (v.smul o.zero a) (evaluateCoefficients v gs (vecOps o gs.length).zero) = v.zero
      rw [l.zeroScale, ih.zero, l.leftZero]
    · intro x y
      change v.add (v.smul (o.add x.1 y.1) a)
          (evaluateCoefficients v gs ((vecOps o gs.length).add x.2 y.2)) =
        v.add (v.add (v.smul x.1 a) (evaluateCoefficients v gs x.2))
          (v.add (v.smul y.1 a) (evaluateCoefficients v gs y.2))
      rw [l.addScale,ih.add]
      exact shuffle_add l _ _ _ _
    · intro x
      change v.add (v.smul (o.neg x.1) a)
          (evaluateCoefficients v gs ((vecOps o gs.length).neg x.2)) =
        v.neg (v.add (v.smul x.1 a) (evaluateCoefficients v gs x.2))
      rw [l.negScale,ih.neg,l.negAdd]
    · intro c x
      change v.add (v.smul (o.smul c x.1) a)
          (evaluateCoefficients v gs ((vecOps o gs.length).smul c x.2)) =
        v.smul c (v.add (v.smul x.1 a) (evaluateCoefficients v gs x.2))
      rw [l.mulScale,ih.smul,l.scaleAdd]

theorem listed_generator_has_coefficients {R W : Type} {o : Ops R R} {v : Ops R W}
    (l : ModuleIdentities o v) (gs : List W) (x : W) (hx : x ∈ gs) :
    ∃ c : Vec R gs.length, evaluateCoefficients v gs c = x := by
  induction gs with
  | nil => simp at hx
  | cons a gs ih =>
    rcases List.mem_cons.mp hx with he | hm
    · subst x
      obtain ⟨c,hc⟩ := l.localUnit a
      refine ⟨(c,(vecOps o gs.length).zero),?_⟩
      change v.add (v.smul c a) (evaluateCoefficients v gs (vecOps o gs.length).zero) = a
      rw [hc,(evaluate_preserves l gs).zero,l.rightZero]
    · obtain ⟨c,hc⟩ := ih hm
      refine ⟨(o.zero,c),?_⟩
      change v.add (v.smul o.zero a) (evaluateCoefficients v gs c) = x
      rw [l.zeroScale,l.leftZero,hc]

theorem span_element_has_coefficients {R W : Type} {o : Ops R R} {v : Ops R W}
    (l : ModuleIdentities o v) {gs : List W} {x : W} (hx : Span v gs x) :
    ∃ c : Vec R gs.length, evaluateCoefficients v gs c = x := by
  let vops := vecOps o gs.length
  have ev := evaluate_preserves l gs
  induction hx with
  | zero => exact ⟨vops.zero,ev.zero⟩
  | gen h => exact listed_generator_has_coefficients l gs _ h
  | add _ _ ihx ihy =>
    obtain ⟨c,hc⟩ := ihx
    obtain ⟨d,hd⟩ := ihy
    exact ⟨vops.add c d, by rw [ev.add,hc,hd]⟩
  | neg _ ih =>
    obtain ⟨c,hc⟩ := ih
    exact ⟨vops.neg c, by rw [ev.neg,hc]⟩
  | smul a _ ih =>
    obtain ⟨c,hc⟩ := ih
    exact ⟨vops.smul a c, by rw [ev.smul,hc]⟩

-- One wire of dimension d is observed on the left by the list of coefficient
-- rows and on the right by an operation-preserving map from d coordinates.
-- d=0 is allowed in this algebraic model; see the positive-width corollary.
def SingleBondAtMost {R W : Type} (o : Ops R R) (v : Ops R W)
    (n : Nat) (rows : List W) : Prop :=
  ∃ (d : Nat) (leftRows : List (Vec R d)) (right : Vec R d → W),
    d ≤ n ∧ Preserves (vecOps o d) v right ∧ leftRows.map right = rows

theorem single_bond_iff_generator_bound {R W : Type} (o : Ops R R) (l : Laws o)
    (b : Bezout o) (v : Ops R W) (m : ModuleIdentities o v) (n : Nat) (rows : List W) :
    SingleBondAtMost o v n rows ↔ HasSmallSpan v n rows := by
  classical
  constructor
  · intro hb
    obtain ⟨d,g,f,hd,pf,rfl⟩ := hb
    obtain ⟨h,hh,hs⟩ := factored_row_span_small o l b d g v f pf
    exact ⟨h,Nat.le_trans hh hd,hs⟩
  · intro hr
    obtain ⟨gs,hg,hsame⟩ := hr
    let coeffs : (x : W) → x ∈ rows → Vec R gs.length := fun x hx =>
      Classical.choose (span_element_has_coefficients m ((hsame x).mp (.gen hx)))
    let leftRows := rows.attach.map fun z => coeffs z.1 z.2
    refine ⟨gs.length,leftRows,evaluateCoefficients v gs,hg,evaluate_preserves m gs,?_⟩
    rw [List.map_map]
    have hfun : evaluateCoefficients v gs ∘ (fun (z : {x // x ∈ rows}) => coeffs z.1 z.2) = Subtype.val := by
      funext z
      exact Classical.choose_spec (span_element_has_coefficients m ((hsame z.1).mp (.gen z.2)))
    rw [hfun]
    change rows.attach.map (fun i => id i.val) = rows
    rw [List.attach_map_val]
    exact List.map_id rows

#print axioms single_bond_iff_generator_bound

-- A concrete direct wire: the right side is a list of row vectors indexed
-- by the bond label; each source row holds the coefficients for those indices.
-- The map is the usual contraction sum, not a given abstract factorization.
def PositiveDirectWireAtMost {R W : Type} (_o : Ops R R) (v : Ops R W)
    (n : Nat) (rows : List W) : Prop :=
  ∃ (gs : List W) (cs : List (Vec R gs.length)),
    0 < gs.length ∧ gs.length ≤ n ∧ cs.map (evaluateCoefficients v gs) = rows

theorem empty_span_is_zero {R W : Type} {o : Ops R R} {v : Ops R W}
    (m : ModuleIdentities o v) {x : W} (h : Span v [] x) : x = v.zero := by
  induction h with
  | zero => rfl
  | gen hm => simp at hm
  | add _ _ ihx ihy => rw [ihx,ihy,m.leftZero]
  | neg _ ih => rw [ih,m.negZero]
  | smul _ _ ih => rw [ih,m.scaleZero]

theorem rows_have_coefficient_list {R W : Type} {o : Ops R R} {v : Ops R W}
    (m : ModuleIdentities o v) (gs rows : List W)
    (h : ∀ x ∈ rows, Span v gs x) :
    ∃ cs : List (Vec R gs.length), cs.map (evaluateCoefficients v gs) = rows := by
  induction rows with
  | nil => exact ⟨[],rfl⟩
  | cons a rows ih =>
    obtain ⟨c,hc⟩ := span_element_has_coefficients m (h a (by simp))
    obtain ⟨cs,hcs⟩ := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    exact ⟨c::cs, by simp [hc,hcs]⟩

-- Exact positive one-edge bond-width characterization, including zero rows.
-- No ring-specific matrix normal form or assumption of achievable width.
theorem positive_direct_wire_iff_generator_bound {R W : Type}
    (o : Ops R R) (l : Laws o) (b : Bezout o) (v : Ops R W)
    (m : ModuleIdentities o v) (n : Nat) (hn : 0 < n) (rows : List W) :
    PositiveDirectWireAtMost o v n rows ↔ HasSmallSpan v n rows := by
  constructor
  · rintro ⟨gs,cs,_,hh,hmap⟩
    exact (single_bond_iff_generator_bound o l b v m n rows).mp
      ⟨gs.length,cs,evaluateCoefficients v gs,hh,evaluate_preserves m gs,hmap⟩
  · intro hs
    obtain ⟨gs,hg,h⟩ := hs
    cases gs with
    | nil =>
      have h' : ∀ x ∈ rows, Span v [v.zero] x := by
        intro x hx
        have hz : x = v.zero := empty_span_is_zero m ((h x).mp (.gen hx))
        rw [hz]
        exact .zero
      obtain ⟨cs,hcs⟩ := rows_have_coefficient_list m [v.zero] rows h'
      exact ⟨[v.zero],cs,by simp,by simpa using hn,hcs⟩
    | cons g gs =>
      obtain ⟨cs,hcs⟩ := rows_have_coefficient_list m (g::gs) rows
        (fun x hx => (h x).mp (.gen hx))
      exact ⟨g::gs,cs,by simp,hg,hcs⟩

#print axioms positive_direct_wire_iff_generator_bound

abbrev Residue4 := Fin 4

def residue4Ops : Ops Residue4 Residue4 :=
  ⟨0, fun x y => x+y, fun x => 0-x, fun x y => x*y⟩

theorem residue4Laws : Laws residue4Ops where
  zadd := by decide
  zneg := by decide
  zsmul := by decide
  addNeg := by decide
  addSub := by decide

theorem residue4Modules : ModuleIdentities residue4Ops residue4Ops where
  leftZero := by decide
  rightZero := by decide
  addRightZero := by decide
  assoc := by decide
  comm := by decide
  negZero := by decide
  negAdd := by decide
  zeroScale := by decide
  scaleZero := by decide
  addScale := by decide
  negScale := by decide
  scaleAdd := by decide
  mulScale := by decide
  localUnit := fun x => ⟨1,(show ∀ a : Residue4, residue4Ops.smul 1 a = a by decide) x⟩

theorem residue4Bezout : Bezout residue4Ops := by
  intro xs
  by_cases h1 : (1 : Residue4) ∈ xs
  · refine ⟨1,.gen h1,?_⟩
    exact fun x _ => ⟨x,(show ∀ a : Residue4, a = residue4Ops.smul a 1 by decide) x⟩
  by_cases h3 : (3 : Residue4) ∈ xs
  · refine ⟨3,.gen h3,?_⟩
    exact fun x _ => ⟨x*3,(show ∀ a : Residue4, a = residue4Ops.smul (a*3) 3 by decide) x⟩
  by_cases h2 : (2 : Residue4) ∈ xs
  · refine ⟨2,.gen h2,?_⟩
    intro x hx
    refine ⟨if x = 2 then 1 else 0, ?_⟩
    exact (show ∀ x : Residue4, x ≠ 1 → x ≠ 3 →
      x = residue4Ops.smul (if x = 2 then 1 else 0) 2 by decide) x
        (fun h => h1 (h ▸ hx)) (fun h => h3 (h ▸ hx))
  · refine ⟨0,.zero,?_⟩
    intro x hx
    refine ⟨0,?_⟩
    exact (show ∀ x : Residue4, x ≠ 1 → x ≠ 2 → x ≠ 3 →
      x = residue4Ops.smul 0 0 by decide) x
        (fun h => h1 (h ▸ hx)) (fun h => h2 (h ▸ hx)) (fun h => h3 (h ▸ hx))

theorem residue4ScaleUnit (n : Nat) (x : Vec Residue4 n) :
    (vecOps residue4Ops n).smul 1 x = x := by
  induction n with
  | zero => cases x; rfl
  | succ n ih =>
    rcases x with ⟨a,w⟩
    exact pair_congr ((show ∀ a : Residue4, residue4Ops.smul 1 a = a by decide) a) (ih w)

theorem residue4VectorModule (n : Nat) :
    ModuleIdentities residue4Ops (vecOps residue4Ops n) := by
  induction n with
  | zero =>
    exact ⟨fun _ => rfl, fun _ => rfl, residue4Modules.addRightZero,
      fun _ _ _ => rfl, fun _ _ => rfl, rfl, fun _ _ => rfl,
      fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl,
      fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun x => ⟨1,rfl⟩⟩
  | succ n ih =>
    let a := residue4Modules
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
      fun x => ⟨1,residue4ScaleUnit (n+1) x⟩⟩

-- A concrete composite-modulus specialization for matrices of arbitrary
-- finite row and column counts (the rows are a list of length-arity vectors).
theorem residue4_positive_direct_wire_iff (arity n : Nat) (hn : 0 < n)
    (rows : List (Vec Residue4 arity)) :
    PositiveDirectWireAtMost residue4Ops (vecOps residue4Ops arity) n rows ↔
    HasSmallSpan (vecOps residue4Ops arity) n rows :=
  positive_direct_wire_iff_generator_bound residue4Ops residue4Laws residue4Bezout
    (vecOps residue4Ops arity) (residue4VectorModule arity) n hn rows

#print axioms residue4_positive_direct_wire_iff

def plusShear {R W : Type} (v : Ops R W) (a : W) (x : R × W) : R × W :=
  (x.1, v.add (v.smul x.1 a) x.2)

def minusShear {R W : Type} (v : Ops R W) (a : W) (x : R × W) : R × W :=
  (x.1, v.add x.2 (v.neg (v.smul x.1 a)))

theorem shear_inverse_plus_minus {R W : Type} {v : Ops R W}
    (l : Laws v) (a : W) (x : R × W) :
    plusShear v a (minusShear v a x) = x := by
  rcases x with ⟨c,w⟩
  exact pair_congr rfl (l.addSub (v.smul c a) w)

theorem shear_inverse_minus_plus {R W : Type} {o : Ops R R} {v : Ops R W}
    (l : Laws v) (m : ModuleIdentities o v) (a : W) (x : R × W) :
    minusShear v a (plusShear v a x) = x := by
  rcases x with ⟨c,w⟩
  apply pair_congr rfl
  change v.add (v.add (v.smul c a) w) (v.neg (v.smul c a)) = w
  rw [m.assoc]
  exact l.addSub _ _

theorem residue4_shear_eliminates_primitive_row (n : Nat)
    (c : Residue4) (tail : Vec Residue4 n) (hc : c = 1 ∨ c = 3) :
    ∃ a : Vec Residue4 n,
      minusShear (vecOps residue4Ops n) a (c,tail) =
        (c,(vecOps residue4Ops n).zero) ∧
      (∀ x, plusShear (vecOps residue4Ops n) a (minusShear (vecOps residue4Ops n) a x) = x) ∧
      (∀ x, minusShear (vecOps residue4Ops n) a (plusShear (vecOps residue4Ops n) a x) = x) := by
  let v := vecOps residue4Ops n
  let a := v.smul c tail
  have l := vecLaws residue4Laws n
  have m := residue4VectorModule n
  have square : residue4Ops.smul c c = 1 :=
    (show ∀ x : Residue4, x = 1 ∨ x = 3 → residue4Ops.smul x x = 1 by decide) c hc
  have atail : v.smul c a = tail := by
    change v.smul c (v.smul c tail) = tail
    rw [← m.mulScale, square]
    exact residue4ScaleUnit n tail
  refine ⟨a, ?_, ?_, ?_⟩
  · apply pair_congr rfl
    change v.add tail (v.neg (v.smul c a)) = v.zero
    rw [atail,l.addNeg]
  · exact shear_inverse_plus_minus l a
  · exact shear_inverse_minus_plus l m a

#print axioms residue4_shear_eliminates_primitive_row

-- Two scalar actions on an injected subgroup can be different; all scalar
-- multiples on either side must be represented by the other action.
structure SpanImage {R S U V : Type} (u : Ops R U) (v : Ops S V) (f : U → V) : Prop where
  zero : f u.zero = v.zero
  add : ∀ x y, f (u.add x y) = v.add (f x) (f y)
  neg : ∀ x, f (u.neg x) = v.neg (f x)
  smulForward : ∀ a, ∃ b, ∀ x, f (u.smul a x) = v.smul b (f x)
  smulBackward : ∀ b, ∃ a, ∀ x, f (u.smul a x) = v.smul b (f x)

theorem span_image_forward {R S U V : Type} {u : Ops R U} {v : Ops S V} {f : U → V}
    (p : SpanImage u v f) {xs : List U} {x : U} (h : Span u xs x) :
    Span v (xs.map f) (f x) := by
  induction h with
  | zero => rw [p.zero]; exact .zero
  | gen hm => exact .gen (List.mem_map.mpr ⟨_,hm,rfl⟩)
  | add _ _ a b => rw [p.add]; exact .add a b
  | neg _ a => rw [p.neg]; exact .neg a
  | smul c _ ih =>
    obtain ⟨d,hd⟩ := p.smulForward c
    rw [hd]
    exact .smul d ih

theorem span_image_backward {R S U V : Type} {u : Ops R U} {v : Ops S V} {f : U → V}
    (p : SpanImage u v f) {xs : List U} {y : V} (h : Span v (xs.map f) y) :
    ∃ x, Span u xs x ∧ f x = y := by
  induction h with
  | zero => exact ⟨u.zero,.zero,p.zero⟩
  | gen hm =>
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
    exact ⟨x,.gen hx,rfl⟩
  | add _ _ a b =>
    obtain ⟨x,hx,rfl⟩ := a
    obtain ⟨y,hy,rfl⟩ := b
    exact ⟨u.add x y,.add hx hy,p.add _ _⟩
  | neg _ a =>
    obtain ⟨x,hx,rfl⟩ := a
    exact ⟨u.neg x,.neg hx,p.neg _⟩
  | smul c _ a =>
    obtain ⟨x,hx,rfl⟩ := a
    obtain ⟨b,hb⟩ := p.smulBackward c
    exact ⟨u.smul b x,.smul b hx,hb _⟩

theorem injective_span_image_preserves_generator_bounds {R S U V : Type}
    {u : Ops R U} {v : Ops S V} {f : U → V}
    (p : SpanImage u v f) (injective : ∀ {x y}, f x = f y → x = y)
    (n : Nat) (xs : List U) :
    HasSmallSpan v n (xs.map f) ↔ HasSmallSpan u n xs := by
  classical
  constructor
  · rintro ⟨g,hg,he⟩
    have hh : ∀ x ∈ g, ∃ z, Span u xs z ∧ f z = x := fun x hx =>
      span_image_backward p ((he x).mpr (.gen hx))
    let pre : (x : V) → x ∈ g → U := fun x hx => Classical.choose (hh x hx)
    let gs : List U := g.attach.map fun z => pre z.1 z.2
    have hm : gs.map f = g := by
      change (g.attach.map (fun z => pre z.1 z.2)).map f = _
      rw [List.map_map]
      have hfun : f ∘ (fun (z : {x // x ∈ g}) => pre z.1 z.2) = Subtype.val := by
        funext z
        exact (Classical.choose_spec (hh z.1 z.2)).2
      rw [hfun]
      change g.attach.map (fun z => id z.val) = g
      rw [List.attach_map_val]
      exact List.map_id g
    refine ⟨gs, by simpa [gs] using hg, fun x => ?_⟩
    constructor
    · intro hx
      have y := span_image_forward p hx
      have hh := (he (f x)).mp y
      rw [← hm] at hh
      obtain ⟨z,hz,hxz⟩ := span_image_backward p hh
      exact (injective hxz) ▸ hz
    · intro hx
      have y := span_image_forward p hx
      rw [hm] at y
      obtain ⟨z,hz,hxz⟩ := span_image_backward p ((he (f x)).mpr y)
      exact (injective hxz) ▸ hz
  · rintro ⟨g,hg,he⟩
    refine ⟨g.map f, by simpa using hg, fun x => ?_⟩
    constructor
    · intro hx
      obtain ⟨z,hz,hzx⟩ := span_image_backward p hx
      exact hzx ▸ span_image_forward p ((he z).mp hz)
    · intro hx
      obtain ⟨z,hz,hzx⟩ := span_image_backward p hx
      exact hzx ▸ span_image_forward p ((he z).mpr hz)

abbrev Residue2 := Fin 2
def residue2Ops : Ops Residue2 Residue2 :=
  ⟨0, fun x y => x+y, fun x => 0-x, fun x y => x*y⟩

def evenCast (x : Residue2) : Residue4 := if x = 0 then 0 else 2
def reduceParity (a : Residue4) : Residue2 := if a = 0 ∨ a = 2 then 0 else 1
def liftParity (a : Residue2) : Residue4 := if a = 0 then 0 else 1

def liftEvenVec : (n : Nat) → Vec Residue2 n → Vec Residue4 n
  | 0, _ => ()
  | n+1, x => (evenCast x.1, liftEvenVec n x.2)

theorem liftEvenVec_inj (n : Nat) :
    ∀ {x y}, liftEvenVec n x = liftEvenVec n y → x = y := by
  induction n with
  | zero => intro x y _; cases x; cases y; rfl
  | succ n ih =>
    intro x y he
    rcases x with ⟨a,x⟩
    rcases y with ⟨b,y⟩
    have ha := congrArg Prod.fst he
    have hv := congrArg Prod.snd he
    have hh : ∀ a b, evenCast a = evenCast b → a = b := by decide
    exact pair_congr (hh _ _ ha) (ih hv)

theorem liftEvenVec_span_image (n : Nat) :
    SpanImage (vecOps residue2Ops n) (vecOps residue4Ops n) (liftEvenVec n) := by
  have hz : evenCast residue2Ops.zero = residue4Ops.zero := by decide
  have ha : ∀ a b, evenCast (residue2Ops.add a b) =
      residue4Ops.add (evenCast a) (evenCast b) := by decide
  have hg : ∀ a, evenCast (residue2Ops.neg a) = residue4Ops.neg (evenCast a) := by decide
  have hf : ∀ a x, evenCast (residue2Ops.smul a x) =
      residue4Ops.smul (liftParity a) (evenCast x) := by decide
  have hb : ∀ a x, evenCast (residue2Ops.smul (reduceParity a) x) =
      residue4Ops.smul a (evenCast x) := by decide
  have hvf : ∀ (i : Nat) (a : Residue2) (x : Vec Residue2 i),
      liftEvenVec i ((vecOps residue2Ops i).smul a x) =
        (vecOps residue4Ops i).smul (liftParity a) (liftEvenVec i x) := by
    intro i
    induction i with
    | zero => intro a x; rfl
    | succ i ih => intro a x; exact pair_congr (hf a x.1) (ih a x.2)
  have hvb : ∀ (i : Nat) (a : Residue4) (x : Vec Residue2 i),
      liftEvenVec i ((vecOps residue2Ops i).smul (reduceParity a) x) =
        (vecOps residue4Ops i).smul a (liftEvenVec i x) := by
    intro i
    induction i with
    | zero => intro a x; rfl
    | succ i ih => intro a x; exact pair_congr (hb a x.1) (ih a x.2)
  induction n with
  | zero => exact ⟨rfl,fun _ _ => rfl,fun _ => rfl,fun a => ⟨liftParity a,fun _ => rfl⟩,
      fun a => ⟨reduceParity a,fun _ => rfl⟩⟩
  | succ n ih =>
    exact ⟨pair_congr hz ih.zero,
      fun x y => pair_congr (ha x.1 y.1) (ih.add x.2 y.2),
      fun x => pair_congr (hg x.1) (ih.neg x.2),
      fun c => ⟨liftParity c,hvf (n+1) c⟩,
      fun c => ⟨reduceParity c,hvb (n+1) c⟩⟩

theorem even_rows_reduce_to_binary (arity n : Nat) (xs : List (Vec Residue2 arity)) :
    HasSmallSpan (vecOps residue4Ops arity) n (xs.map (liftEvenVec arity)) ↔
    HasSmallSpan (vecOps residue2Ops arity) n xs :=
  injective_span_image_preserves_generator_bounds (liftEvenVec_span_image arity)
    (liftEvenVec_inj arity) n xs

#print axioms even_rows_reduce_to_binary

theorem inverse_preserves {R U V : Type} {u : Ops R U} {v : Ops R V}
    {f : U → V} {g : V → U} (p : Preserves u v f)
    (left : ∀ x, g (f x) = x) (right : ∀ x, f (g x) = x) :
    Preserves v u g := by
  have inj : ∀ {x y}, f x = f y → x = y := by
    intro x y e
    have h := congrArg g e
    rwa [left,left] at h
  constructor
  · apply inj; rw [right,p.zero]
  · intro x y; apply inj; rw [right,p.add,right,right]
  · intro x; apply inj; rw [right,p.neg,right]
  · intro c x; apply inj; rw [right,p.smul,right]

theorem residue4_plus_shear_linear (n : Nat) (a : Vec Residue4 n) :
    Preserves (vecOps residue4Ops (n+1)) (vecOps residue4Ops (n+1))
      (plusShear (vecOps residue4Ops n) a) := by
  let v := vecOps residue4Ops n
  have m := residue4VectorModule n
  constructor
  · apply pair_congr rfl
    change v.add (v.smul residue4Ops.zero a) v.zero = v.zero
    rw [m.zeroScale,m.leftZero]
  · intro x y
    apply pair_congr rfl
    change v.add (v.smul (residue4Ops.add x.1 y.1) a) (v.add x.2 y.2) =
      v.add (v.add (v.smul x.1 a) x.2) (v.add (v.smul y.1 a) y.2)
    rw [m.addScale]
    exact shuffle_add m _ _ _ _
  · intro x
    apply pair_congr rfl
    change v.add (v.smul (residue4Ops.neg x.1) a) (v.neg x.2) =
      v.neg (v.add (v.smul x.1 a) x.2)
    rw [m.negScale,m.negAdd]
  · intro c x
    apply pair_congr rfl
    change v.add (v.smul (residue4Ops.smul c x.1) a) (v.smul c x.2) =
      v.smul c (v.add (v.smul x.1 a) x.2)
    rw [m.mulScale,m.scaleAdd]

theorem residue4_minus_shear_linear (n : Nat) (a : Vec Residue4 n) :
    Preserves (vecOps residue4Ops (n+1)) (vecOps residue4Ops (n+1))
      (minusShear (vecOps residue4Ops n) a) :=
  inverse_preserves (residue4_plus_shear_linear n a)
    (shear_inverse_minus_plus (vecLaws residue4Laws n) (residue4VectorModule n) a)
    (shear_inverse_plus_minus (vecLaws residue4Laws n) a)

theorem residue4_smith_first_pivot (n : Nat) (c : Residue4)
    (pTail : Vec Residue4 n) (xs : List (Vec Residue4 (n+1)))
    (pp : ∃ a, (vecOps residue4Ops n).smul c a = pTail)
    (firstDiv : ∀ x ∈ xs, ∃ b, residue4Ops.smul b c = x.1) :
    ∃ (F G : Vec Residue4 (n+1) → Vec Residue4 (n+1)) (ys : List (Vec Residue4 n)),
      Preserves (vecOps residue4Ops (n+1)) (vecOps residue4Ops (n+1)) F ∧
      Preserves (vecOps residue4Ops (n+1)) (vecOps residue4Ops (n+1)) G ∧
      (∀ x, G (F x) = x) ∧ (∀ x, F (G x) = x) ∧ ys.length = xs.length ∧
      F (c,pTail) = (c,(vecOps residue4Ops n).zero) ∧
      (∀ z,
        Span (vecOps residue4Ops (n+1)) (((c,pTail)::xs).map F) z ↔
          Span (vecOps residue4Ops (n+1))
            ((c,(vecOps residue4Ops n).zero) :: ys.map (fun x => (residue4Ops.zero,x))) z) := by
  obtain ⟨a,hpa⟩ := pp
  let v := vecOps residue4Ops n
  let u := vecOps residue4Ops (n+1)
  let row : Vec Residue4 (n+1) := (c,v.zero)
  let F := minusShear v a
  let G := plusShear v a
  let ys := xs.map fun x => (F x).2
  let orig := ((c,pTail)::xs).map F
  let target := row :: ys.map (fun x => (residue4Ops.zero,x))
  have lv := vecLaws residue4Laws n
  have mv := residue4VectorModule n
  have lu := vecLaws residue4Laws (n+1)
  have hp : F (c,pTail) = row := by
    apply pair_congr rfl
    change v.add pTail (v.neg (v.smul c a)) = v.zero
    rw [hpa,lv.addNeg]
  have headOrig : Span u orig row := by
    rw [← hp]
    apply Span.gen
    exact List.mem_map.mpr ⟨_,by simp,rfl⟩
  have headTarget : Span u target row := .gen (by simp [target])
  have subStep : ∀ (x : Vec Residue4 (n+1)) (b : Residue4),
      residue4Ops.smul b c = x.1 →
      u.add (F x) (u.neg (u.smul b row)) = (residue4Ops.zero,(F x).2) := by
    intro x b hb
    apply pair_congr
    · change residue4Ops.add x.1 (residue4Ops.neg (residue4Ops.smul b c)) = residue4Ops.zero
      rw [hb,residue4Laws.addNeg]
    · change v.add (F x).2 (v.neg (v.smul b v.zero)) = (F x).2
      rw [mv.scaleZero,mv.negZero,mv.rightZero]
  refine ⟨F,G,ys,residue4_minus_shear_linear n a,residue4_plus_shear_linear n a,
    shear_inverse_plus_minus lv a,shear_inverse_minus_plus lv mv a,
    by simp [ys],hp,?_⟩
  change ∀ z, Span u orig z ↔ Span u target z
  intro z
  constructor
  · apply span_mono
    intro x hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
    rcases List.mem_cons.mp hq with he | ht
    · subst q; rw [hp]; exact headTarget
    · obtain ⟨b,hb⟩ := firstDiv q ht
      have res : Span u target (residue4Ops.zero,(F q).2) := by
        apply Span.gen
        apply List.mem_cons_of_mem
        exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨q,ht,rfl⟩,rfl⟩
      rw [← subStep q b hb] at res
      have combined := Span.add (Span.smul b headTarget) res
      rw [lu.addSub] at combined
      exact combined
  · apply span_mono
    intro x hx
    rcases List.mem_cons.mp hx with he | ht
    · subst x; exact headOrig
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ht
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hw
      obtain ⟨b,hb⟩ := firstDiv q hq
      rw [← subStep q b hb]
      exact .add (.gen (List.mem_map.mpr ⟨q,List.mem_cons_of_mem _ hq,rfl⟩))
        (.neg (.smul b headOrig))

#print axioms residue4_smith_first_pivot

def residue4Entries : (n : Nat) → Vec Residue4 n → List Residue4
  | 0, _ => []
  | n+1, x => x.1 :: residue4Entries n x.2

def residue4SwapTwo (n : Nat) (x : Vec Residue4 (n+2)) : Vec Residue4 (n+2) :=
  (x.2.1,(x.1,x.2.2))

theorem residue4_swap_linear (n : Nat) :
    Preserves (vecOps residue4Ops (n+2)) (vecOps residue4Ops (n+2))
      (residue4SwapTwo n) :=
  ⟨rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl⟩

theorem residue4_swap_involutive (n : Nat) (x : Vec Residue4 (n+2)) :
    residue4SwapTwo n (residue4SwapTwo n x) = x := by
  rcases x with ⟨a,b,w⟩
  rfl

def residue4OnTail (n : Nat) (f : Vec Residue4 n → Vec Residue4 n)
    (x : Vec Residue4 (n+1)) : Vec Residue4 (n+1) := (x.1,f x.2)

theorem residue4_on_tail_linear {n : Nat} {f : Vec Residue4 n → Vec Residue4 n}
    (p : Preserves (vecOps residue4Ops n) (vecOps residue4Ops n) f) :
    Preserves (vecOps residue4Ops (n+1)) (vecOps residue4Ops (n+1))
      (residue4OnTail n f) :=
  ⟨pair_congr rfl p.zero,fun _ _ => pair_congr rfl (p.add _ _),
    fun _ => pair_congr rfl (p.neg _),fun _ _ => pair_congr rfl (p.smul _ _)⟩

theorem residue4_bring_entry_front (n : Nat) (p : Vec Residue4 (n+1)) (c : Residue4)
    (hc : c ∈ residue4Entries (n+1) p) :
    ∃ F G : Vec Residue4 (n+1) → Vec Residue4 (n+1),
      Preserves (vecOps residue4Ops (n+1)) (vecOps residue4Ops (n+1)) F ∧
      Preserves (vecOps residue4Ops (n+1)) (vecOps residue4Ops (n+1)) G ∧
      (∀ x, G (F x) = x) ∧ (∀ x, F (G x) = x) ∧ (F p).1 = c ∧
      (∀ x a, a ∈ residue4Entries (n+1) (F x) ↔ a ∈ residue4Entries (n+1) x) := by
  induction n with
  | zero =>
    change c ∈ p.1 :: [] at hc
    have hit : p.1 = c := (List.mem_singleton.mp hc).symm
    exact ⟨id,id,⟨rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl⟩,
      ⟨rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl⟩,fun _ => rfl,fun _ => rfl,hit,
      fun _ _ => Iff.rfl⟩
  | succ n ih =>
    rcases List.mem_cons.mp hc with he | ht
    · exact ⟨id,id,⟨rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl⟩,
        ⟨rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl⟩,fun _ => rfl,fun _ => rfl,he.symm,
        fun _ _ => Iff.rfl⟩
    · obtain ⟨f,g,pf,pg,left,right,hit,entries⟩ := ih p.2 ht
      let F := residue4SwapTwo n ∘ residue4OnTail (n+1) f
      let G := residue4OnTail (n+1) g ∘ residue4SwapTwo n
      refine ⟨F,G,preserves_comp (residue4_on_tail_linear pf) (residue4_swap_linear n),
        preserves_comp (residue4_swap_linear n) (residue4_on_tail_linear pg),?_,?_,hit,?_⟩
      · intro x
        change residue4OnTail (n+1) g
          (residue4SwapTwo n (residue4SwapTwo n (residue4OnTail (n+1) f x))) = x
        rw [residue4_swap_involutive]
        rcases x with ⟨a,w⟩
        exact pair_congr rfl (left w)
      · intro x
        change residue4SwapTwo n (residue4OnTail (n+1) f
          (residue4OnTail (n+1) g (residue4SwapTwo n x))) = x
        have hh : ∀ y, residue4OnTail (n+1) f (residue4OnTail (n+1) g y) = y := by
          rintro ⟨a,w⟩
          exact pair_congr rfl (right w)
        rw [hh,residue4_swap_involutive]
      · intro x a
        change (a ∈ (f x.2).1 :: x.1 :: residue4Entries n (f x.2).2) ↔
          (a ∈ x.1 :: residue4Entries (n+1) x.2)
        simp only [List.mem_cons]
        have ee : (a = (f x.2).1 ∨ a ∈ residue4Entries n (f x.2).2) ↔
            a ∈ residue4Entries (n+1) x.2 :=
          (List.mem_cons).symm.trans (entries x.2 a)
        exact ⟨fun h => h.elim (fun h => Or.inr (ee.mp (Or.inl h)))
          (fun h => h.elim Or.inl (fun h => Or.inr (ee.mp (Or.inr h)))),
          fun h => h.elim (fun h => Or.inr (Or.inl h))
            (fun h => (ee.mpr h).elim Or.inl (fun h => Or.inr (Or.inr h)))⟩

#print axioms residue4_bring_entry_front

theorem residue4_scalar_comm (x y : Residue4) :
    residue4Ops.smul x y = residue4Ops.smul y x :=
  (show ∀ x y : Residue4, residue4Ops.smul x y = residue4Ops.smul y x by decide) x y

theorem residue4_vec_divisible (n : Nat) (c : Residue4) (x : Vec Residue4 n)
    (h : ∀ b ∈ residue4Entries n x, ∃ a, residue4Ops.smul a c = b) :
    ∃ y, (vecOps residue4Ops n).smul c y = x := by
  induction n with
  | zero => cases x; exact ⟨(),rfl⟩
  | succ n ih =>
    rcases x with ⟨a,x⟩
    obtain ⟨b,hb⟩ := h a (by change a ∈ a :: residue4Entries n x; simp)
    obtain ⟨y,hy⟩ := ih x (fun d hd => h d (List.mem_cons_of_mem a hd))
    exact ⟨(b,y),pair_congr ((residue4_scalar_comm c b).trans hb) hy⟩

theorem residue4_min_valuation_entry (n : Nat) (xs : List (Vec Residue4 n))
    (nz : ∃ p ∈ xs, ∃ c ∈ residue4Entries n p, c ≠ 0) :
    ∃ p ∈ xs, ∃ c ∈ residue4Entries n p, c ≠ 0 ∧
      ∀ x ∈ xs, ∀ d ∈ residue4Entries n x, ∃ b, residue4Ops.smul b c = d := by
  classical
  by_cases hu : ∃ p ∈ xs, ∃ c ∈ residue4Entries n p, c = 1 ∨ c = 3
  · obtain ⟨p,hp,c,hc,hunit⟩ := hu
    have sq : residue4Ops.smul c c = 1 :=
      (show ∀ c : Residue4, c = 1 ∨ c = 3 → residue4Ops.smul c c = 1 by decide) c hunit
    have hzero : c ≠ 0 :=
      (show ∀ c : Residue4, c = 1 ∨ c = 3 → c ≠ 0 by decide) c hunit
    refine ⟨p,hp,c,hc,hzero,?_⟩
    intro x hx d hd
    refine ⟨residue4Ops.smul d c, ?_⟩
    exact (show ∀ d c : Residue4, residue4Ops.smul c c = 1 →
      residue4Ops.smul (residue4Ops.smul d c) c = d by decide) d c sq
  · obtain ⟨p,hp,c,hc,hzero⟩ := nz
    have h1 : c ≠ 1 := fun e => hu ⟨p,hp,c,hc,Or.inl e⟩
    have h3 : c ≠ 3 := fun e => hu ⟨p,hp,c,hc,Or.inr e⟩
    have h2 : c = 2 :=
      (show ∀ c : Residue4, c ≠ 0 → c ≠ 1 → c ≠ 3 → c = 2 by decide) c hzero h1 h3
    refine ⟨p,hp,c,hc,hzero,?_⟩
    intro x hx d hd
    have d1 : d ≠ 1 := fun e => hu ⟨x,hx,d,hd,Or.inl e⟩
    have d3 : d ≠ 3 := fun e => hu ⟨x,hx,d,hd,Or.inr e⟩
    refine ⟨if d = 0 then 0 else 1,?_⟩
    rw [h2]
    exact (show ∀ a : Residue4, a ≠ 1 → a ≠ 3 →
      residue4Ops.smul (if a = 0 then 0 else 1) 2 = a by decide) d d1 d3

theorem residue4_smith_reduce_any_nonzero_family (n : Nat) (xs : List (Vec Residue4 (n+1)))
    (nz : ∃ p ∈ xs, ∃ c ∈ residue4Entries (n+1) p, c ≠ 0) :
    ∃ (c : Residue4) (F G : Vec Residue4 (n+1) → Vec Residue4 (n+1))
      (ys : List (Vec Residue4 n)),
      c ≠ 0 ∧ Preserves (vecOps residue4Ops (n+1)) (vecOps residue4Ops (n+1)) F ∧
      Preserves (vecOps residue4Ops (n+1)) (vecOps residue4Ops (n+1)) G ∧
      (∀ x, G (F x) = x) ∧ (∀ x, F (G x) = x) ∧
      (∀ z,
        Span (vecOps residue4Ops (n+1)) (xs.map F) z ↔
          Span (vecOps residue4Ops (n+1))
            ((c,(vecOps residue4Ops n).zero) :: ys.map (fun x => (residue4Ops.zero,x))) z) := by
  obtain ⟨p,hp,c,hc,c0,divis⟩ := residue4_min_valuation_entry (n+1) xs nz
  obtain ⟨P,Q,pP,pQ,left,right,hP,hentries⟩ := residue4_bring_entry_front n p c hc
  have hd : ∀ x ∈ xs, ∀ b ∈ residue4Entries (n+1) (P x), ∃ a, residue4Ops.smul a c = b :=
    fun x hx b hb => divis x hx b ((hentries x b).mp hb)
  have pdiv : ∃ a, (vecOps residue4Ops n).smul c a = (P p).2 := by
    apply residue4_vec_divisible
    intro b hb
    exact hd p hp b (List.mem_cons_of_mem _ hb)
  have firstDiv : ∀ x ∈ xs.map P, ∃ b, residue4Ops.smul b c = x.1 := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    exact hd z hz _ (by change (P z).1 ∈ (P z).1 :: _; simp)
  obtain ⟨A,B,ys,pA,pB,hleft,hright,_,_,hspan⟩ :=
    residue4_smith_first_pivot n c (P p).2 (xs.map P) pdiv firstDiv
  refine ⟨c,A∘P,Q∘B,ys,c0,preserves_comp pP pA,preserves_comp pB pQ,?_,?_,?_⟩
  · intro x; simp [Function.comp,hleft,left]
  · intro x; simp [Function.comp,right,hright]
  · have hpPair : (c,(P p).2) = P p := by
      rw [← hP]
      rcases P p with ⟨a,b⟩
      rfl
    have hm : A (c,(P p).2) ∈ xs.map (A∘P) := by
      rw [hpPair]
      exact List.mem_map.mpr ⟨p,hp,rfl⟩
    intro z
    have compare : Span (vecOps residue4Ops (n+1)) (xs.map (A∘P)) z ↔
        Span (vecOps residue4Ops (n+1)) (((c,(P p).2)::xs.map P).map A) z := by
      have listE : (((c,(P p).2)::xs.map P).map A) = A (c,(P p).2) :: xs.map (A∘P) := by simp
      rw [listE]
      constructor
      · apply span_mono
        intro q hq
        exact .gen (List.mem_cons_of_mem _ hq)
      · apply span_mono
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact .gen hm
        · exact .gen hq
    exact compare.trans (hspan z)

#print axioms residue4_smith_reduce_any_nonzero_family

def residue4DiagonalRows : (n : Nat) → List Residue4 → List (Vec Residue4 n)
  | 0, _ => []
  | _+1, [] => []
  | n+1, c::cs => (c,(vecOps residue4Ops n).zero) ::
      (residue4DiagonalRows n cs).map fun w => (residue4Ops.zero,w)

theorem span_equiv_map {R U V : Type} {u : Ops R U} {v : Ops R V}
    {f : U → V} (p : Preserves u v f) {xs ys : List U}
    (he : ∀ x, Span u xs x ↔ Span u ys x)
    (z : V) : Span v (xs.map f) z ↔ Span v (ys.map f) z := by
  constructor
  · apply span_mono
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact span_map p ((he y).mp (.gen hy))
  · apply span_mono
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact span_map p ((he y).mpr (.gen hy))

theorem span_equiv_cons {R U : Type} {u : Ops R U} {xs ys : List U}
    (he : ∀ x, Span u xs x ↔ Span u ys x)
    (c z : U) : Span u (c::xs) z ↔ Span u (c::ys) z := by
  have extend : ∀ {ls : List U} {x : U}, Span u ls x → Span u (c::ls) x :=
    fun hx => span_mono (fun a ha => .gen (List.mem_cons_of_mem _ ha)) hx
  constructor
  · apply span_mono
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .gen (by simp)
    · exact extend ((he x).mp (.gen hx))
  · apply span_mono
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .gen (by simp)
    · exact extend ((he x).mpr (.gen hx))

theorem residue4_zero_inclusion_linear (n : Nat) :
    Preserves (vecOps residue4Ops n) (vecOps residue4Ops (n+1))
      (fun x : Vec Residue4 n => (residue4Ops.zero,x)) :=
  ⟨rfl,fun _ _ => pair_congr residue4Laws.zadd.symm rfl,
    fun _ => pair_congr residue4Laws.zneg.symm rfl,
    fun c _ => pair_congr (residue4Laws.zsmul c).symm rfl⟩

theorem residue4_entries_zero (n : Nat) (x : Vec Residue4 n)
    (h : ∀ c ∈ residue4Entries n x, c = 0) : x = (vecOps residue4Ops n).zero := by
  induction n with
  | zero => cases x; rfl
  | succ n ih =>
    rcases x with ⟨a,w⟩
    exact pair_congr (h a (by change a ∈ a :: residue4Entries n w; simp))
      (ih w (fun d hd => h d (List.mem_cons_of_mem a hd)))

theorem residue4_range_identity {n : Nat} :
    Preserves (vecOps residue4Ops n) (vecOps residue4Ops n) id :=
  ⟨rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl⟩

-- Finite Smith row-span normalization terminates by strict decrease of the
-- number of ambient coordinates, not a guessed factorization width.
theorem residue4_diagonalize_finite_rows :
    ∀ (n : Nat) (xs : List (Vec Residue4 n)),
      ∃ (cs : List Residue4) (F G : Vec Residue4 n → Vec Residue4 n),
        cs.length ≤ n ∧ (∀ c ∈ cs, c ≠ 0) ∧
        Preserves (vecOps residue4Ops n) (vecOps residue4Ops n) F ∧
        Preserves (vecOps residue4Ops n) (vecOps residue4Ops n) G ∧
        (∀ x, G (F x) = x) ∧ (∀ x, F (G x) = x) ∧
        ∀ z, Span (vecOps residue4Ops n) (xs.map F) z ↔
          Span (vecOps residue4Ops n) (residue4DiagonalRows n cs) z := by
  classical
  intro n
  induction n with
  | zero =>
    intro xs
    refine ⟨[],id,id,by simp,by simp,residue4_range_identity,residue4_range_identity,
      fun _ => rfl,fun _ => rfl,?_⟩
    intro z
    cases z
    exact ⟨fun _ => .zero,fun _ => .zero⟩
  | succ n ih =>
    intro xs
    by_cases nz : ∃ p ∈ xs, ∃ c ∈ residue4Entries (n+1) p, c ≠ 0
    · obtain ⟨c,F,G,ys,c0,pF,pG,lg,rg,e⟩ := residue4_smith_reduce_any_nonzero_family n xs nz
      obtain ⟨cs,A,B,ln,nn,pA,pB,lb,rb,h⟩ := ih ys
      let Q := residue4OnTail n A
      let P := residue4OnTail n B
      let OO := vecOps residue4Ops (n+1)
      let D := (c,(vecOps residue4Ops n).zero)
      let zz : Vec Residue4 n → Vec Residue4 (n+1) := fun x => (residue4Ops.zero,x)
      refine ⟨c::cs,Q∘F,G∘P,by simpa using Nat.succ_le_succ ln,?_,
        preserves_comp pF (residue4_on_tail_linear pA),
        preserves_comp (residue4_on_tail_linear pB) pG,?_,?_,?_⟩
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact c0
        · exact nn d hd
      · intro x
        have hq : ∀ y, P (Q y) = y := by rintro ⟨a,w⟩; exact pair_congr rfl (lb w)
        simp [Function.comp,hq,lg]
      · intro x
        have hq : ∀ y, Q (P y) = y := by rintro ⟨a,w⟩; exact pair_congr rfl (rb w)
        simp [Function.comp,hq,rg]
      · intro z
        have h1 := span_equiv_map (residue4_on_tail_linear pA) e z
        have h2 := span_equiv_cons (span_equiv_map (residue4_zero_inclusion_linear n) h) D z
        have leftmap : xs.map (Q∘F) = (xs.map F).map Q := by simp
        have midmap : (D :: ys.map zz).map Q = D :: (ys.map A).map zz := by
          simp only [List.map_cons,List.map_map]
          have hd : Q D = D := pair_congr rfl pA.zero
          rw [hd]
          rfl
        rw [leftmap]
        rw [midmap] at h1
        exact h1.trans h2
    · refine ⟨[],id,id,by simp,by simp,residue4_range_identity,residue4_range_identity,
        fun _ => rfl,fun _ => rfl,?_⟩
      rw [List.map_id]
      change ∀ z, Span _ xs z ↔ Span _ [] z
      intro z
      constructor
      · apply span_mono
        intro x hx
        have hz : x = (vecOps residue4Ops (n+1)).zero := by
          apply residue4_entries_zero
          intro c hc
          exact Classical.byContradiction (fun ht => nz ⟨x,hx,c,hc,ht⟩)
        rw [hz]
        exact .zero
      · apply span_mono
        intro x hx
        simp at hx

#print axioms residue4_diagonalize_finite_rows

theorem residue2Modules : ModuleIdentities residue2Ops residue2Ops where
  leftZero := by decide
  rightZero := by decide
  addRightZero := by decide
  assoc := by decide
  comm := by decide
  negZero := by decide
  negAdd := by decide
  zeroScale := by decide
  scaleZero := by decide
  addScale := by decide
  negScale := by decide
  scaleAdd := by decide
  mulScale := by decide
  localUnit := fun x => ⟨1,(show ∀ a : Residue2, residue2Ops.smul 1 a = a by decide) x⟩

theorem residue2ScaleUnit (n : Nat) (x : Vec Residue2 n) :
    (vecOps residue2Ops n).smul 1 x = x := by
  induction n with
  | zero => cases x; rfl
  | succ n ih =>
    rcases x with ⟨a,w⟩
    exact pair_congr ((show ∀ a : Residue2, residue2Ops.smul 1 a = a by decide) a) (ih w)

theorem residue2VectorModule (n : Nat) :
    ModuleIdentities residue2Ops (vecOps residue2Ops n) := by
  induction n with
  | zero =>
    exact ⟨fun _ => rfl, fun _ => rfl, residue2Modules.addRightZero,
      fun _ _ _ => rfl, fun _ _ => rfl, rfl, fun _ _ => rfl,
      fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl,
      fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun x => ⟨1,rfl⟩⟩
  | succ n ih =>
    let a := residue2Modules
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
      fun x => ⟨1,residue2ScaleUnit (n+1) x⟩⟩

theorem arith_nodup_subset_length {A : Type} (xs ys : List A) (hu : xs.Nodup)
    (hb : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have p := List.nodup_cons.mp hu
    have ha := hb a (by simp)
    have sub : ∀ x ∈ xs, x ∈ ys.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => p.1 (h ▸ hx)
      exact List.mem_erase_of_ne hne |>.mpr (hb x (List.mem_cons_of_mem a hx))
    have hl := ih (ys.erase a) p.2 sub
    have hh := List.length_erase_of_mem ha
    have hp : ys.length > 0 := List.length_pos_iff.mpr (fun hz => by simp [hz] at ha)
    simp only [List.length_cons]
    omega

def allBitVectors : (n : Nat) → List (Vec Residue2 n)
  | 0 => [()]
  | n+1 => ((allBitVectors n).map fun x => ((0 : Residue2),x)) ++
      ((allBitVectors n).map fun x => ((1 : Residue2),x))

theorem allBitVectors_length (n : Nat) : (allBitVectors n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [allBitVectors,ih,Nat.pow_succ,Nat.mul_two]

theorem allBitVectors_complete (n : Nat) (x : Vec Residue2 n) : x ∈ allBitVectors n := by
  induction n with
  | zero => cases x; simp [allBitVectors]
  | succ n ih =>
    rcases x with ⟨a,w⟩
    have ha : ∀ a : Residue2, a = 0 ∨ a = 1 := by decide
    rcases ha a with rfl | rfl
    · apply List.mem_append_left
      exact List.mem_map.mpr ⟨w,ih w,rfl⟩
    · apply List.mem_append_right
      exact List.mem_map.mpr ⟨w,ih w,rfl⟩

theorem allBitVectors_nodup (n : Nat) : (allBitVectors n).Nodup := by
  induction n with
  | zero => simp [allBitVectors]
  | succ n ih =>
    unfold allBitVectors
    apply List.pairwise_append.mpr
    refine ⟨?_,?_,?_⟩
    · apply List.pairwise_map.mpr
      apply List.Pairwise.imp (R := fun x y => x ≠ y) _ ih
      intro x y hne he
      exact hne (congrArg Prod.snd he)
    · apply List.pairwise_map.mpr
      apply List.Pairwise.imp (R := fun x y => x ≠ y) _ ih
      intro x y hne he
      exact hne (congrArg Prod.snd he)
    · intro x hx y hy he
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
      exact (show (0 : Residue2) ≠ 1 by decide) (congrArg Prod.fst he)

theorem binary_full_span_generator_lower (r : Nat) (gs : List (Vec Residue2 r))
    (full : ∀ x, Span (vecOps residue2Ops r) gs x) : r ≤ gs.length := by
  let candidates := (allBitVectors gs.length).map (evaluateCoefficients (vecOps residue2Ops r) gs)
  have len := arith_nodup_subset_length (allBitVectors r) candidates (allBitVectors_nodup r) (by
    intro x _
    obtain ⟨c,hc⟩ := span_element_has_coefficients (residue2VectorModule r) (full x)
    exact List.mem_map.mpr ⟨c,allBitVectors_complete _ c,hc⟩)
  change (allBitVectors r).length ≤ ((allBitVectors gs.length).map _).length at len
  rw [List.length_map,allBitVectors_length,allBitVectors_length] at len
  apply Nat.le_of_not_gt
  intro lt
  exact (Nat.not_lt_of_ge len) (Nat.pow_lt_pow_of_lt (by decide : 1 < 2) lt)

#print axioms binary_full_span_generator_lower

abbrev diagonalScalarGood (c x : Residue4) : Prop := c = 2 → x = 0 ∨ x = 2
def diagonalScalarBit (c x : Residue4) : Residue2 :=
  if c = 2 then (if x = 2 then 1 else 0) else reduceParity x

def diagonalGood : (n : Nat) → List Residue4 → Vec Residue4 n → Prop
  | 0, _, _ => True
  | _+1, [], _ => True
  | n+1, c::cs, x => diagonalScalarGood c x.1 ∧ diagonalGood n cs x.2

def diagonalBits : (n : Nat) → (cs : List Residue4) → Vec Residue4 n → Vec Residue2 cs.length
  | 0, cs, _ => (vecOps residue2Ops cs.length).zero
  | _+1, [], _ => ()
  | n+1, c::cs, x => (diagonalScalarBit c x.1, diagonalBits n cs x.2)

theorem diagonal_transport_laws (n : Nat) (cs : List Residue4) :
    let u := vecOps residue4Ops n
    let v := vecOps residue2Ops cs.length
    let G := diagonalGood n cs
    let B := diagonalBits n cs
    (G u.zero ∧ B u.zero = v.zero) ∧
    (∀ x y, G x → G y → G (u.add x y) ∧ B (u.add x y) = v.add (B x) (B y)) ∧
    (∀ x, G x → G (u.neg x) ∧ B (u.neg x) = v.neg (B x)) ∧
    (∀ a x, G x → G (u.smul a x) ∧ B (u.smul a x) = v.smul (reduceParity a) (B x)) := by
  induction n generalizing cs with
  | zero =>
    have l := vecLaws (o := residue2Ops)
      (⟨by decide,by decide,by decide,by decide,by decide⟩ : Laws residue2Ops) cs.length
    exact ⟨⟨trivial,rfl⟩,fun _ _ _ _ => ⟨trivial,l.zadd.symm⟩,
      fun _ _ => ⟨trivial,l.zneg.symm⟩,fun a _ _ => ⟨trivial,(l.zsmul _).symm⟩⟩
  | succ n ih =>
    cases cs with
    | nil => exact ⟨⟨trivial,rfl⟩,fun _ _ _ _ => ⟨trivial,rfl⟩,
        fun _ _ => ⟨trivial,rfl⟩,fun _ _ _ => ⟨trivial,rfl⟩⟩
    | cons c cs =>
      obtain ⟨⟨gz,bz⟩,aa,gg,ss⟩ := ih cs
      have h0 : ∀ c, diagonalScalarGood c residue4Ops.zero ∧
          diagonalScalarBit c residue4Ops.zero = residue2Ops.zero := by decide
      have ha : ∀ c x y, diagonalScalarGood c x → diagonalScalarGood c y →
          diagonalScalarGood c (residue4Ops.add x y) ∧
          diagonalScalarBit c (residue4Ops.add x y) =
            residue2Ops.add (diagonalScalarBit c x) (diagonalScalarBit c y) := by decide
      have hg : ∀ c x, diagonalScalarGood c x → diagonalScalarGood c (residue4Ops.neg x) ∧
          diagonalScalarBit c (residue4Ops.neg x) = residue2Ops.neg (diagonalScalarBit c x) := by decide
      have hs : ∀ c a x, diagonalScalarGood c x →
          diagonalScalarGood c (residue4Ops.smul a x) ∧
          diagonalScalarBit c (residue4Ops.smul a x) =
            residue2Ops.smul (reduceParity a) (diagonalScalarBit c x) := by decide
      refine ⟨⟨⟨(h0 c).1,gz⟩,pair_congr (h0 c).2 bz⟩,?_,?_,?_⟩
      · intro x y hx hy
        have h1 := ha c x.1 y.1 hx.1 hy.1
        have h2 := aa x.2 y.2 hx.2 hy.2
        exact ⟨⟨h1.1,h2.1⟩,pair_congr h1.2 h2.2⟩
      · intro x hx
        have h1 := hg c x.1 hx.1
        have h2 := gg x.2 hx.2
        exact ⟨⟨h1.1,h2.1⟩,pair_congr h1.2 h2.2⟩
      · intro a x hx
        have h1 := hs c a x.1 hx.1
        have h2 := ss a x.2 hx.2
        exact ⟨⟨h1.1,h2.1⟩,pair_congr h1.2 h2.2⟩

theorem diagonal_projection_preserves_span (n : Nat) (cs : List Residue4)
    (gs : List (Vec Residue4 n)) (hg : ∀ x ∈ gs, diagonalGood n cs x)
    {z : Vec Residue4 n} (hz : Span (vecOps residue4Ops n) gs z) :
    diagonalGood n cs z ∧ Span (vecOps residue2Ops cs.length)
      (gs.map (diagonalBits n cs)) (diagonalBits n cs z) := by
  obtain ⟨⟨gz,bz⟩,ha,hn,hs⟩ := diagonal_transport_laws n cs
  induction hz with
  | zero => exact ⟨gz,by rw [bz]; exact .zero⟩
  | gen hx => exact ⟨hg _ hx,.gen (List.mem_map.mpr ⟨_,hx,rfl⟩)⟩
  | add _ _ x y =>
    obtain ⟨g,e⟩ := ha _ _ x.1 y.1
    exact ⟨g,by rw [e]; exact .add x.2 y.2⟩
  | neg _ x =>
    obtain ⟨g,e⟩ := hn _ x.1
    exact ⟨g,by rw [e]; exact .neg x.2⟩
  | smul a _ x =>
    obtain ⟨g,e⟩ := hs a _ x.1
    exact ⟨g,by rw [e]; exact .smul (reduceParity a) x.2⟩

theorem diagonal_generators_good (n : Nat) (cs : List Residue4) :
    ∀ x ∈ residue4DiagonalRows n cs, diagonalGood n cs x := by
  induction n generalizing cs with
  | zero => intro x hx; exact True.intro
  | succ n ih =>
    cases cs with
    | nil => intro x hx; exact True.intro
    | cons c cs =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | ht
      · have h : ∀ c, diagonalScalarGood c c := by decide
        exact ⟨h c,(diagonal_transport_laws n cs).1.1⟩
      · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ht
        have h : ∀ c, diagonalScalarGood c residue4Ops.zero := by decide
        exact ⟨h c,ih cs y hy⟩

theorem diagonal_projection_surjective (n : Nat) (cs : List Residue4)
    (ln : cs.length ≤ n) (nn : ∀ c ∈ cs, c ≠ 0) :
    ∀ b : Vec Residue2 cs.length, ∃ z, Span (vecOps residue4Ops n)
      (residue4DiagonalRows n cs) z ∧ diagonalBits n cs z = b := by
  induction n generalizing cs with
  | zero =>
    have H : cs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero ln)
    subst cs
    intro b
    cases b
    exact ⟨(),.zero,rfl⟩
  | succ n ih =>
    cases cs with
    | nil =>
      intro b; cases b
      exact ⟨(vecOps residue4Ops (n+1)).zero,.zero,rfl⟩
    | cons c cs =>
      intro b
      rcases b with ⟨a,w⟩
      have ln' : cs.length ≤ n := Nat.le_of_succ_le_succ ln
      have nn' : ∀ d ∈ cs, d ≠ 0 := fun d hd => nn d (List.mem_cons_of_mem _ hd)
      obtain ⟨y,hy,he⟩ := ih cs ln' nn' w
      let v := vecOps residue4Ops n
      let u := vecOps residue4Ops (n+1)
      let gs := residue4DiagonalRows (n+1) (c::cs)
      have lifted : Span u gs (residue4Ops.zero,y) := by
        apply lift_zero residue4Laws
        · intro x hx
          exact .gen (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,hx,rfl⟩))
        · exact hy
      have levels : ∀ a : Residue2, a = 0 ∨ a = 1 := by decide
      rcases levels a with rfl | rfl
      · refine ⟨(residue4Ops.zero,y),lifted,?_⟩
        have bit0 : ∀ c, diagonalScalarBit c residue4Ops.zero = 0 := by decide
        exact pair_congr (bit0 c) he
      · have pivot : Span u gs (c,v.zero) := .gen (by change (c,v.zero) ∈ (c,v.zero) :: _; simp)
        have joined := Span.add pivot lifted
        change Span u gs (residue4Ops.add c residue4Ops.zero,v.add v.zero y) at joined
        rw [residue4Modules.rightZero,(residue4VectorModule n).leftZero] at joined
        refine ⟨(c,y),joined,?_⟩
        have bit1 : ∀ c, c ≠ 0 → diagonalScalarBit c c = 1 := by decide
        exact pair_congr (bit1 c (nn _ (by simp))) he

theorem residue4_diagonal_minimum_generators (n : Nat) (cs : List Residue4)
    (ln : cs.length ≤ n) (nn : ∀ c ∈ cs, c ≠ 0) (r : Nat) :
    HasSmallSpan (vecOps residue4Ops n) r (residue4DiagonalRows n cs) ↔ cs.length ≤ r := by
  constructor
  · rintro ⟨gs,hg,he⟩
    have gg : ∀ x ∈ gs, diagonalGood n cs x := by
      intro x hx
      exact (diagonal_projection_preserves_span n cs _ (diagonal_generators_good n cs)
        ((he x).mpr (.gen hx))).1
    have full : ∀ b, Span (vecOps residue2Ops cs.length)
        (gs.map (diagonalBits n cs)) b := by
      intro b
      obtain ⟨z,hz,rfl⟩ := diagonal_projection_surjective n cs ln nn b
      exact (diagonal_projection_preserves_span n cs gs gg ((he z).mp hz)).2
    have h := binary_full_span_generator_lower cs.length (gs.map (diagonalBits n cs)) full
    rw [List.length_map] at h
    exact Nat.le_trans h hg
  · intro hr
    have hl : ∀ (n : Nat) (cs : List Residue4), cs.length ≤ n →
      (residue4DiagonalRows n cs).length = cs.length := by
      intro n
      induction n with
      | zero =>
        intro cs h
        have he : cs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
        subst cs; rfl
      | succ n ih =>
        intro cs h
        cases cs with
        | nil => rfl
        | cons c cs =>
          have hh : cs.length ≤ n := Nat.le_of_succ_le_succ h
          simp [residue4DiagonalRows,ih cs hh]
    exact ⟨_,(hl n cs ln).symm ▸ hr, fun _ => Iff.rfl⟩

#print axioms residue4_diagonal_minimum_generators

def pivotExpand : (n : Nat) → (cs : List Residue4) → Vec Residue4 cs.length → Vec Residue4 n
  | 0, _, _ => ()
  | n+1, [], _ => (vecOps residue4Ops (n+1)).zero
  | n+1, _::cs, x => (x.1,pivotExpand n cs x.2)

def pivotRestrict : (n : Nat) → (cs : List Residue4) → Vec Residue4 n → Vec Residue4 cs.length
  | 0, cs, _ => (vecOps residue4Ops cs.length).zero
  | _+1, [], _ => ()
  | n+1, _::cs, x => (x.1,pivotRestrict n cs x.2)

theorem pivot_expand_linear (n : Nat) (cs : List Residue4) :
    Preserves (vecOps residue4Ops cs.length) (vecOps residue4Ops n) (pivotExpand n cs) := by
  induction n generalizing cs with
  | zero => exact ⟨rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl⟩
  | succ n ih =>
    cases cs with
    | nil =>
      have l := vecLaws residue4Laws (n+1)
      exact ⟨rfl,fun _ _ => l.zadd.symm,fun _ => l.zneg.symm,fun c _ => (l.zsmul c).symm⟩
    | cons c cs =>
      have p := ih cs
      exact ⟨pair_congr rfl p.zero,fun x y => pair_congr rfl (p.add x.2 y.2),
        fun x => pair_congr rfl (p.neg x.2),fun a x => pair_congr rfl (p.smul a x.2)⟩

theorem pivot_restrict_linear (n : Nat) (cs : List Residue4) :
    Preserves (vecOps residue4Ops n) (vecOps residue4Ops cs.length) (pivotRestrict n cs) := by
  induction n generalizing cs with
  | zero =>
    have l := vecLaws residue4Laws cs.length
    exact ⟨rfl,fun _ _ => l.zadd.symm,fun _ => l.zneg.symm,fun c _ => (l.zsmul c).symm⟩
  | succ n ih =>
    cases cs with
    | nil => exact ⟨rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl⟩
    | cons c cs =>
      have p := ih cs
      exact ⟨pair_congr rfl p.zero,fun x y => pair_congr rfl (p.add x.2 y.2),
        fun x => pair_congr rfl (p.neg x.2),fun a x => pair_congr rfl (p.smul a x.2)⟩

theorem pivot_expand_split (n : Nat) (cs : List Residue4) (h : cs.length ≤ n) :
    ∀ x, pivotRestrict n cs (pivotExpand n cs x) = x := by
  induction n generalizing cs with
  | zero =>
    have he : cs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    subst cs
    intro x
    cases x
    rfl
  | succ n ih =>
    cases cs with
    | nil => intro x; cases x; rfl
    | cons c cs =>
      rintro ⟨a,w⟩
      exact pair_congr rfl (ih cs (Nat.le_of_succ_le_succ h) w)

theorem pivot_expand_recovers_diagonal_rows (n : Nat) (cs : List Residue4) :
    ∀ x ∈ residue4DiagonalRows n cs, pivotExpand n cs (pivotRestrict n cs x) = x := by
  induction n generalizing cs with
  | zero => intro x hx; simp [residue4DiagonalRows] at hx
  | succ n ih =>
    cases cs with
    | nil => intro x hx; simp [residue4DiagonalRows] at hx
    | cons c cs =>
      intro x hx
      rcases List.mem_cons.mp hx with he | he
      · subst x
        apply pair_congr rfl
        change pivotExpand n cs (pivotRestrict n cs (vecOps residue4Ops n).zero) =
          (vecOps residue4Ops n).zero
        rw [(pivot_restrict_linear n cs).zero,(pivot_expand_linear n cs).zero]
      · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp he
        exact pair_congr rfl (ih cs w hw)

-- Unconditional finite cut certificate at the exact minimum generator count.
-- Both compression maps are constructed, including all-even / mixed matrices.
theorem residue4_optimal_free_split (n : Nat) (xs : List (Vec Residue4 n)) :
    ∃ r ≤ n, ∃ (enc : Vec Residue4 r → Vec Residue4 n)
      (dec : Vec Residue4 n → Vec Residue4 r),
      Preserves (vecOps residue4Ops r) (vecOps residue4Ops n) enc ∧
      Preserves (vecOps residue4Ops n) (vecOps residue4Ops r) dec ∧
      (∀ x, dec (enc x) = x) ∧
      (∀ x, Span (vecOps residue4Ops n) xs x → enc (dec x) = x) ∧
      (∀ k, HasSmallSpan (vecOps residue4Ops n) k xs ↔ r ≤ k) := by
  obtain ⟨cs,F,G,ln,nn,pf,pg,left,right,h⟩ := residue4_diagonalize_finite_rows n xs
  let E := pivotExpand n cs
  let D := pivotRestrict n cs
  have pE := pivot_expand_linear n cs
  have pD := pivot_restrict_linear n cs
  refine ⟨cs.length,ln,G∘E,D∘F,preserves_comp pE pg,preserves_comp pf pD,?_,?_,?_⟩
  · intro x
    change D (F (G (E x))) = x
    rw [right]
    exact pivot_expand_split n cs ln x
  · intro x hx
    have diag : Span (vecOps residue4Ops n) (residue4DiagonalRows n cs) (F x) :=
      (h (F x)).mp (span_map pf hx)
    have recov := reconstruct_from_generators pE pD
      (pivot_expand_recovers_diagonal_rows n cs) (F x) diag
    change G (E (D (F x))) = x
    exact (congrArg G recov).trans (left x)
  · intro k
    have first := (split_map_preserves_generator_bounds pf pg left k xs).symm
    have middle := mutual_row_generation_preserves_generator_bounds k (xs.map F)
      (residue4DiagonalRows n cs)
      (fun x hx => (h x).mp (.gen hx)) (fun x hx => (h x).mpr (.gen hx))
    exact first.trans (middle.trans (residue4_diagonal_minimum_generators n cs ln nn k))

#print axioms residue4_optimal_free_split

end ArithmeticWire
