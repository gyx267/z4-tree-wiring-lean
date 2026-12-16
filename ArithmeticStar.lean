import ArithmeticAssembly
namespace ArithmeticAssembly
/-- Coefficient indices for finitely many ordered tensor legs. -/
def Coords : List Nat → Type
  | [] => Unit
  | d::ds => Fin d × Coords ds

/-- A matrix per ordered leg, with independently varying dimensions. -/
inductive Family (R : Type) : List Nat → List Nat → Type
  | nil : Family R [] []
  | cons : Mat R a b → Family R as bs → Family R (a::as) (b::bs)

def act {R : Type} (o : Ops R) :
    {as bs : List Nat} → Family R as bs → (Coords bs → R) → (Coords as → R)
  | [], [], .nil, T => T
  | _::_, b::_, .cons M tail, T =>
      fun i => sum o b (fun j => o.mul (M i.1 j) (act o tail (fun js => T (j,js)) i.2))

structure CommLaws {R : Type} (o : Ops R) : Prop extends Laws o where
  mul_comm : ∀ x y, o.mul x y = o.mul y x

theorem act_scale {R : Type} {o : Ops R} (h : CommLaws o)
    {as bs : List Nat} (F : Family R as bs) (a : R) (T : Coords bs → R) :
    ∀ i, act o F (fun j => o.mul a (T j)) i = o.mul a (act o F T i) := by
  induction F with
  | nil => intro i; rfl
  | @cons p q ps qs M tail ih =>
    intro i
    simp only [act, ih, mul_sum h.toLaws]
    congr
    funext j
    rw [← h.mul_assoc, h.mul_comm (M i.1 j) a, h.mul_assoc]

theorem act_sum {R : Type} {o : Ops R} (h : Laws o)
    {as bs : List Nat} (F : Family R as bs) (n : Nat) (T : Fin n → Coords bs → R) :
    ∀ i, act o F (fun j => sum o n (fun k => T k j)) i =
      sum o n (fun k => act o F (T k) i) := by
  induction F with
  | nil => intro i; rfl
  | @cons p q ps qs M tail ih =>
    intro i
    simp only [act, ih, mul_sum h]
    exact sum_swap h _ _ _

def matmul {R : Type} (o : Ops R) {a b c : Nat}
    (M : Mat R a b) (N : Mat R b c) : Mat R a c :=
  fun i k => sum o b (fun j => o.mul (M i j) (N j k))

def compose {R : Type} (o : Ops R) :
    {as bs cs : List Nat} → Family R as bs → Family R bs cs → Family R as cs
  | [], [], [], .nil, .nil => .nil
  | _::_, _::_, _::_, .cons M tail, .cons N rest => .cons (matmul o M N) (compose o tail rest)

theorem act_compose {R : Type} {o : Ops R} (h : CommLaws o)
    {as bs cs : List Nat} (F : Family R as bs) (G : Family R bs cs) (T : Coords cs → R) :
    ∀ i, act o F (act o G T) i = act o (compose o F G) T i := by
  induction F generalizing cs with
  | nil => cases G; intro i; rfl
  | @cons a b as bs M tail ih =>
    cases G with
    | @cons _ c _ cs N rest =>
      intro i
      simp only [act, compose, matmul, act_sum h.toLaws, act_scale h, ih,
        mul_sum h.toLaws, sum_mul h.toLaws, h.mul_assoc]
      exact sum_swap h.toLaws _ _ _

/-- Each listed square matrix already fixes the corresponding fibers of the
original tensor, independently of the other square matrices. -/
def Fixes {R : Type} (o : Ops R) :
    {ds : List Nat} → Family R ds ds → (Coords ds → R) → Prop
  | [], .nil, _ => True
  | d::_, .cons M tail, T =>
      (∀ i : Fin d, ∀ is, sum o d (fun j => o.mul (M i j) (T (j,is))) = T (i,is)) ∧
      (∀ j : Fin d, Fixes o tail (fun js => T (j,js)))

theorem act_fixes {R : Type} {o : Ops R} {ds : List Nat}
    (F : Family R ds ds) (T : Coords ds → R) (h : Fixes o F T) :
    ∀ i, act o F T i = T i := by
  induction ds with
  | nil => cases F; intro i; rfl
  | cons d ds ih =>
    cases F with
    | cons M tail =>
      intro i
      change (∀ j : Fin d, ∀ js, sum o d (fun k => o.mul (M j k) (T (k,js))) = T (j,js)) ∧
        (∀ j : Fin d, Fixes o tail (fun js => T (j,js))) at h
      simp only [act, ih _ _ (h.2 _)]
      exact h.1 i.1 i.2

/-- Uniform-in-number-of-sites upper assembly for a finite star. Each site
    has its own dimension and each bond its own dimension. The center may
    have additional physical coordinates, treated here as parameter J. -/
theorem finite_star_upper {R J : Type} {o : Ops R} (h : CommLaws o)
    {sites bonds : List Nat} (E : Family R sites bonds) (P : Family R bonds sites)
    (T : J → Coords sites → R) (fix : ∀ j, Fixes o (compose o E P) (T j)) :
    ∃ G : J → Coords bonds → R, ∀ j i, act o E (G j) i = T j i := by
  refine ⟨fun j => act o P (T j), ?_⟩
  intro j i
  rw [act_compose h]
  exact act_fixes _ _ (fix j) i

#print axioms finite_star_upper
theorem matvec_mul {R : Type} {o : Ops R} (h : Laws o)
    {a b c : Nat} (M : Mat R a b) (N : Mat R b c) (x : Fin c → R) :
    matvec o (matmul o M N) x = matvec o M (matvec o N x) := by
  funext i
  simp only [matvec, matmul, sum_mul h, mul_sum h,h.mul_assoc]
  exact sum_swap h c b _

/-- Edge-by-edge split coordinate changes, not a presumed network. -/
def Splits {R : Type} (o : Ops R) :
    {sites bonds : List Nat} → Family R sites bonds → Family R bonds sites → Prop
  | [], [], .nil, .nil => True
  | _::_, _::_, .cons M tail, .cons N rest =>
      (∀ x, matvec o N (matvec o M x) = x) ∧ Splits o tail rest

/-- Every cut fiber is in the image of that leaf's coordinate inclusion. -/
def FiberImages {R : Type} (o : Ops R) :
    {sites bonds : List Nat} → Family R sites bonds → (Coords sites → R) → Prop
  | [], [], .nil, _ => True
  | d::_, _::_, .cons M tail, T =>
      (∀ js, ∃ x, (fun i : Fin d => T (i,js)) = matvec o M x) ∧
      (∀ i : Fin d, FiberImages o tail (fun js => T (i,js)))

theorem fixes_from_split_images {R : Type} {o : Ops R} (h : Laws o)
    {sites bonds : List Nat} (E : Family R sites bonds) (P : Family R bonds sites)
    (T : Coords sites → R) (hs : Splits o E P) (hi : FiberImages o E T) :
    Fixes o (compose o E P) T := by
  induction E with
  | nil => cases P; exact True.intro
  | @cons a b as bs M tail ih =>
    cases P with
    | @cons _ _ _ _ N rest =>
      refine ⟨?_,?_⟩
      · intro i js
        obtain ⟨x,hx⟩ := hi.1 js
        change matvec o (matmul o M N) (fun i => T (i,js)) i = T (i,js)
        rw [matvec_mul h, hx, hs.1 x]
        exact (congrFun hx i).symm
      · intro i
        exact ih rest (fun js => T (i,js)) hs.2 (hi.2 i)

theorem finite_star_from_split_images {R J : Type} {o : Ops R} (h : CommLaws o)
    {sites bonds : List Nat} (E : Family R sites bonds) (P : Family R bonds sites)
    (T : J → Coords sites → R) (split : Splits o E P)
    (images : ∀ j, FiberImages o E (T j)) :
    ∃ G : J → Coords bonds → R, ∀ j i, act o E (G j) i = T j i :=
  finite_star_upper h E P T (fun j => fixes_from_split_images h.toLaws E P (T j) split (images j))

#print axioms finite_star_from_split_images
structure UnitOps (R : Type) (o : Ops R) where
  one : R
  one_mul : ∀ x, o.mul one x = x

def sumCoords {R : Type} (o : Ops R) :
    (ds : List Nat) → (Coords ds → R) → R
  | [], f => f ()
  | d::ds, f => sum o d (fun i => sumCoords o ds (fun is => f (i,is)))

theorem sumCoords_scale {R : Type} {o : Ops R} (h : Laws o)
    (ds : List Nat) (a : R) (f : Coords ds → R) :
    o.mul a (sumCoords o ds f) = sumCoords o ds (fun i => o.mul a (f i)) := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [sumCoords,mul_sum h,ih]

def leafProduct {R : Type} {o : Ops R} (u : UnitOps R o) :
    {sites bonds : List Nat} → Family R sites bonds → Coords sites → Coords bonds → R
  | [], [], .nil, _, _ => u.one
  | _::_, _::_, .cons M tail, i, j => o.mul (M i.1 j.1) (leafProduct u tail i.2 j.2)

/-- The iterated contractions are literally a sum over all complete wire
label assignments of the center coefficient times all leaf coefficients. -/
theorem act_eq_wire_sum {R : Type} {o : Ops R} (h : Laws o) (u : UnitOps R o)
    {sites bonds : List Nat} (F : Family R sites bonds) (G : Coords bonds → R) :
    ∀ i, act o F G i = sumCoords o bonds (fun j => o.mul (leafProduct u F i j) (G j)) := by
  induction F with
  | nil =>
    intro i
    cases i
    simp only [act, leafProduct, sumCoords, u.one_mul]
  | cons M tail ih =>
    intro i
    simp only [act, leafProduct, sumCoords, ih,sumCoords_scale h, h.mul_assoc]

theorem finite_star_wire_upper {R J : Type} {o : Ops R} (h : CommLaws o) (u : UnitOps R o)
    {sites bonds : List Nat} (E : Family R sites bonds) (P : Family R bonds sites)
    (T : J → Coords sites → R) (split : Splits o E P)
    (images : ∀ j, FiberImages o E (T j)) :
    ∃ G : J → Coords bonds → R, ∀ j i,
      sumCoords o bonds (fun ks => o.mul (leafProduct u E i ks) (G j ks)) = T j i := by
  obtain ⟨G,hG⟩ := finite_star_from_split_images h E P T split images
  exact ⟨G,fun j i => (act_eq_wire_sum h.toLaws u E (G j) i).symm.trans (hG j i)⟩

#print axioms finite_star_wire_upper
end ArithmeticAssembly

