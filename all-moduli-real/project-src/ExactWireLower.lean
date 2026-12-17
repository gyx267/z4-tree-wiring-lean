import Lean

namespace ArithmeticWire

structure Ops (R V : Type) where
  zero : V
  add : V → V → V
  neg : V → V
  smul : R → V → V

inductive Span {R V : Type} (o : Ops R V) (g : List V) : V → Prop
  | zero : Span o g o.zero
  | gen {x} : x ∈ g → Span o g x
  | add {x y} : Span o g x → Span o g y → Span o g (o.add x y)
  | neg {x} : Span o g x → Span o g (o.neg x)
  | smul (c : R) {x} : Span o g x → Span o g (o.smul c x)

theorem span_mono {R V : Type} {o : Ops R V} {g h : List V}
    (hh : ∀ x ∈ g, Span o h x) {x : V} (hx : Span o g x) : Span o h x := by
  induction hx with
  | zero => exact .zero
  | gen hm => exact hh _ hm
  | add _ _ a b => exact .add a b
  | neg _ a => exact .neg a
  | smul c _ a => exact .smul c a

structure Laws {R V : Type} (o : Ops R V) : Prop where
  zadd : o.add o.zero o.zero = o.zero
  zneg : o.neg o.zero = o.zero
  zsmul : ∀ c, o.smul c o.zero = o.zero
  addNeg : ∀ x, o.add x (o.neg x) = o.zero
  addSub : ∀ x y, o.add x (o.add y (o.neg x)) = y

def Vec (R : Type) : Nat → Type
  | 0 => Unit
  | n+1 => R × Vec R n

def vecOps {R : Type} (o : Ops R R) : (n : Nat) → Ops R (Vec R n)
  | 0 => ⟨(), fun _ _ => (), fun _ => (), fun _ _ => ()⟩
  | n+1 =>
    let v := vecOps o n
    ⟨(o.zero,v.zero), fun a b => (o.add a.1 b.1,v.add a.2 b.2),
     fun a => (o.neg a.1,v.neg a.2),
     fun r a => (o.smul r a.1,v.smul r a.2)⟩

theorem pair_congr {A B : Type} {a a' : A} {b b' : B}
    (h : a = a') (k : b = b') : (a,b) = (a',b') := by
  cases h
  cases k
  rfl

theorem vecLaws {R : Type} {o : Ops R R} (l : Laws o) (n : Nat) :
    Laws (vecOps o n) := by
  induction n with
  | zero => exact ⟨rfl,rfl,fun _ => rfl,fun _ => rfl,fun _ _ => rfl⟩
  | succ n ih =>
    constructor
    · exact pair_congr l.zadd ih.zadd
    · exact pair_congr l.zneg ih.zneg
    · intro c; exact pair_congr (l.zsmul c) (ih.zsmul c)
    · intro x; exact pair_congr (l.addNeg x.1) (ih.addNeg x.2)
    · intro x y; exact pair_congr (l.addSub x.1 y.1) (ih.addSub x.2 y.2)

def Bezout {R : Type} (o : Ops R R) : Prop :=
  ∀ g : List R, ∃ a, Span o g a ∧ ∀ b ∈ g, ∃ c, b = o.smul c a

theorem lift_head {R : Type} {o : Ops R R} {n : Nat}
    (g : List (Vec R (n+1))) {a : R}
    (ha : Span o (g.map fun x => x.1) a) :
    ∃ t : Vec R n, Span (vecOps o (n+1)) g (a,t) := by
  induction ha with
  | zero => exact ⟨(vecOps o n).zero, .zero⟩
  | gen h =>
    obtain ⟨x, hx, he⟩ := List.mem_map.mp h
    subst_vars
    exact ⟨x.2, .gen hx⟩
  | add _ _ iha ihb =>
    obtain ⟨x,hx⟩ := iha
    obtain ⟨y,hy⟩ := ihb
    exact ⟨(vecOps o n).add x y, .add hx hy⟩
  | neg _ ih =>
    obtain ⟨x,hx⟩ := ih
    exact ⟨(vecOps o n).neg x, .neg hx⟩
  | smul c _ ih =>
    obtain ⟨x,hx⟩ := ih
    exact ⟨(vecOps o n).smul c x, .smul c hx⟩

theorem lift_zero {R : Type} {o : Ops R R} (l : Laws o) {n : Nat}
    {a : List (Vec R n)} {g : List (Vec R (n+1))}
    (h : ∀ x ∈ a, Span (vecOps o (n+1)) g (o.zero,x))
    {x : Vec R n} (hx : Span (vecOps o n) a x) :
    Span (vecOps o (n+1)) g (o.zero,x) := by
  induction hx with
  | zero => exact .zero
  | gen hg => exact h _ hg
  | add _ _ iha ihb =>
    have t := Span.add iha ihb
    change Span _ _ (o.add o.zero o.zero, _) at t
    rw [l.zadd] at t
    exact t
  | neg _ ih =>
    have t := Span.neg ih
    change Span _ _ (o.neg o.zero, _) at t
    rw [l.zneg] at t
    exact t
  | smul c _ ih =>
    have t := Span.smul c ih
    change Span _ _ (o.smul c o.zero, _) at t
    rw [l.zsmul] at t
    exact t

theorem finite_span_small {R : Type} (o : Ops R R) (l : Laws o) (b : Bezout o) :
    ∀ (n : Nat) (g : List (Vec R n)), ∃ h : List (Vec R n),
      h.length ≤ n ∧ ∀ x, Span (vecOps o n) g x ↔ Span (vecOps o n) h x := by
  classical
  intro n
  induction n with
  | zero =>
    intro g
    refine ⟨[], by simp, ?_⟩
    intro x
    cases x
    exact ⟨fun _ => .zero, fun _ => .zero⟩
  | succ n ih =>
    intro g
    obtain ⟨a, ha, hb⟩ := b (g.map fun x => x.1)
    obtain ⟨t, ht⟩ := lift_head g ha
    let u := vecOps o n
    let c := fun (x : Vec R (n+1)) =>
      if hx : x ∈ g then Classical.choose (hb x.1 (List.mem_map.mpr ⟨x,hx,rfl⟩))
      else o.zero
    have hc : ∀ x ∈ g, x.1 = o.smul (c x) a := by
      intro x hx
      dsimp [c]
      rw [dif_pos hx]
      exact Classical.choose_spec (hb x.1 (List.mem_map.mpr ⟨x,hx,rfl⟩))
    let rem := fun (x : Vec R (n+1)) => u.add x.2 (u.neg (u.smul (c x) t))
    have hrem : ∀ x ∈ g, Span (vecOps o (n+1)) g (o.zero, rem x) := by
      intro x hx
      have q := Span.add (Span.gen hx) (Span.neg (Span.smul (c x) ht))
      change Span _ _ (o.add x.1 (o.neg (o.smul (c x) a)), rem x) at q
      rw [← hc x hx, l.addNeg] at q
      exact q
    obtain ⟨h, hn, hsame⟩ := ih (g.map rem)
    let joints := h.map fun x => (o.zero,x)
    let out : List (Vec R (n+1)) := (a,t) :: joints
    refine ⟨out, ?_, ?_⟩
    · simpa [out,joints] using Nat.succ_le_succ hn
    · have w : Span (vecOps o (n+1)) out (a,t) := .gen (by simp [out])
      have hj : ∀ y ∈ g.map rem, Span (vecOps o (n+1)) out (o.zero,y) := by
        intro y hy
        apply lift_zero l (a := h)
        · intro z hz; exact .gen (by simp [out,joints,List.mem_map.mpr ⟨z,hz,rfl⟩])
        · exact (hsame y).mp (.gen hy)
      intro x
      constructor
      · apply span_mono
        intro y hy
        have m := Span.add (Span.smul (c y) w)
          (hj (rem y) (List.mem_map.mpr ⟨y,hy,rfl⟩))
        change Span _ _ (o.add (o.smul (c y) a) o.zero, u.add (u.smul (c y) t) (rem y)) at m
        have zz : o.add (o.smul (c y) a) o.zero = o.smul (c y) a := by
          rw [← l.addNeg (o.smul (c y) a), l.addSub]
        rw [zz, ← hc y hy] at m
        have mm : u.add (u.smul (c y) t) (rem y) = y.2 :=
          (vecLaws l n).addSub _ _
        rw [mm] at m
        exact m
      · apply span_mono
        intro y hy
        change y ∈ (a,t) :: joints at hy
        rcases List.mem_cons.mp hy with hy | hy
        · exact hy.symm ▸ ht
        · obtain ⟨z, hz, he⟩ := List.mem_map.mp hy
          rw [← he]
          apply lift_zero l (a := g.map rem)
          · intro w hw
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hw
            exact hrem q hq
          · exact (hsame z).mpr (.gen hz)

structure Preserves {R V W : Type} (u : Ops R V) (v : Ops R W) (f : V → W) : Prop where
  zero : f u.zero = v.zero
  add : ∀ x y, f (u.add x y) = v.add (f x) (f y)
  neg : ∀ x, f (u.neg x) = v.neg (f x)
  smul : ∀ c x, f (u.smul c x) = v.smul c (f x)

theorem span_map {R V W : Type} {u : Ops R V} {v : Ops R W}
    {f : V → W} (p : Preserves u v f) {g : List V} {x : V}
    (hx : Span u g x) : Span v (g.map f) (f x) := by
  induction hx with
  | zero => rw [p.zero]; exact .zero
  | gen h => exact .gen (List.mem_map.mpr ⟨_, h, rfl⟩)
  | add _ _ ihx ihy => rw [p.add]; exact .add ihx ihy
  | neg _ ih => rw [p.neg]; exact .neg ih
  | smul c _ ih => rw [p.smul]; exact .smul c ih

-- Bond lower bound: assuming the displayed row factorization through n
-- intermediate coordinates, the resulting row span uses at most n generators.
theorem factored_row_span_small {R W : Type} (o : Ops R R) (l : Laws o) (b : Bezout o)
    (n : Nat) (g : List (Vec R n)) (v : Ops R W) (f : Vec R n → W)
    (p : Preserves (vecOps o n) v f) :
    ∃ h : List W, h.length ≤ n ∧ ∀ x, Span v (g.map f) x ↔ Span v h x := by
  obtain ⟨h, hn, hs⟩ := finite_span_small o l b n g
  refine ⟨h.map f, by simpa using hn, fun x => ?_⟩
  constructor
  · apply span_mono
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    exact span_map p ((hs z).mp (.gen hz))
  · apply span_mono
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    exact span_map p ((hs z).mpr (.gen hz))

structure CyclicLaws {R : Type} (o : Ops R R) : Prop where
  unit : ∀ a, ∃ c, a = o.smul c a
  zero : ∀ a, ∃ c, o.zero = o.smul c a
  add : ∀ a c d, ∃ e, o.add (o.smul c a) (o.smul d a) = o.smul e a
  neg : ∀ a c, ∃ e, o.neg (o.smul c a) = o.smul e a
  mul : ∀ a c d, ∃ e, o.smul c (o.smul d a) = o.smul e a

theorem singleton_multiple {R : Type} {o : Ops R R} (cl : CyclicLaws o)
    {a x : R} (hx : Span o [a] x) : ∃ c, x = o.smul c a := by
  induction hx with
  | zero => exact cl.zero _
  | gen hm =>
    have ha := List.mem_singleton.mp hm
    rw [ha]
    exact cl.unit _
  | add _ _ ihx ihy =>
    obtain ⟨c,rfl⟩ := ihx
    obtain ⟨d,rfl⟩ := ihy
    exact cl.add _ c d
  | neg _ ih =>
    obtain ⟨c,rfl⟩ := ih
    exact cl.neg _ c
  | smul c _ ih =>
    obtain ⟨d,rfl⟩ := ih
    exact cl.mul _ c d

theorem empty_span_zero {R : Type} {o : Ops R R} (l : Laws o)
    {x : R} (hx : Span o [] x) : x = o.zero := by
  induction hx with
  | zero => rfl
  | gen hm => exact False.elim (by simp at hm)
  | add _ _ ihx ihy => rw [ihx,ihy,l.zadd]
  | neg _ ih => rw [ih,l.zneg]
  | smul _ _ ih => rw [ih,l.zsmul]

def AllFiniteSpansSmall {R : Type} (o : Ops R R) : Prop :=
  ∀ (n : Nat) (g : List (Vec R n)), ∃ h : List (Vec R n),
    h.length ≤ n ∧ ∀ x, Span (vecOps o n) g x ↔ Span (vecOps o n) h x

theorem bezout_iff_all_finite_spans_small {R : Type} (o : Ops R R)
    (l : Laws o) (cl : CyclicLaws o) : Bezout o ↔ AllFiniteSpansSmall o := by
  constructor
  · exact finite_span_small o l
  · intro hs g
    let enc : R → Vec R 1 := fun x => (x,())
    let fst : Vec R 1 → R := fun x => x.1
    have ep : Preserves o (vecOps o 1) enc := ⟨rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl⟩
    have fp : Preserves (vecOps o 1) o fst := ⟨rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl⟩
    have rows : (g.map enc).map fst = g := by
      rw [List.map_map]
      change g.map id = g
      exact List.map_id g
    obtain ⟨h, hn, he⟩ := hs 1 (g.map enc)
    cases h with
    | nil =>
      refine ⟨o.zero, .zero, ?_⟩
      intro x hx
      have r := span_map fp ((he (enc x)).mp (span_map ep (.gen hx)))
      have zz := empty_span_zero l r
      change x = o.zero at zz
      rw [zz]
      exact cl.zero _
    | cons a hs =>
      have tail0 : hs = [] := by
        cases hs with
        | nil => rfl
        | cons c cs => simp at hn
      subst hs
      have ha := span_map fp ((he a).mpr (.gen (by simp)))
      rw [rows] at ha
      refine ⟨fst a, ha, ?_⟩
      intro x hx
      have r := span_map fp ((he (enc x)).mp (span_map ep (.gen hx)))
      exact singleton_multiple cl r

-- A bound on the number of generators of the row span of a finite list.
def HasSmallSpan {R V : Type} (o : Ops R V) (n : Nat) (xs : List V) : Prop :=
  ∃ ys : List V, ys.length ≤ n ∧ ∀ x, Span o xs x ↔ Span o ys x

theorem small_span_map {R V W : Type} {u : Ops R V} {v : Ops R W}
    {f : V → W} (p : Preserves u v f) {n : Nat} {xs : List V}
    (h : HasSmallSpan u n xs) : HasSmallSpan v n (xs.map f) := by
  obtain ⟨ys, hn, hs⟩ := h
  refine ⟨ys.map f, by simpa using hn, ?_⟩
  intro x
  constructor
  · apply span_mono
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    exact span_map p ((hs z).mp (.gen hz))
  · apply span_mono
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    exact span_map p ((hs z).mpr (.gen hz))

-- Split free coordinate changes preserve every possible generator bound,
-- without any freeness assumption on the actual row module.
theorem split_map_preserves_generator_bounds
    {R V W : Type} {u : Ops R V} {v : Ops R W} {f : V → W} {g : W → V}
    (pf : Preserves u v f) (pg : Preserves v u g)
    (split : ∀ x, g (f x) = x) (n : Nat) (xs : List V) :
    HasSmallSpan v n (xs.map f) ↔ HasSmallSpan u n xs := by
  constructor
  · intro h
    have back := small_span_map pg h
    have hk : (xs.map f).map g = xs := by
      rw [List.map_map]
      have eq : g ∘ f = id := funext split
      rw [eq, List.map_id]
    rw [hk] at back
    exact back
  · exact small_span_map pf

-- Changing the list of rows by arbitrary mutual linear generation also
-- preserves bounds, as needed on the opposite side of an unfolding.
theorem mutual_row_generation_preserves_generator_bounds
    {R V : Type} {u : Ops R V} (n : Nat) (xs ys : List V)
    (forward : ∀ x ∈ xs, Span u ys x) (backward : ∀ y ∈ ys, Span u xs y) :
    HasSmallSpan u n xs ↔ HasSmallSpan u n ys := by
  constructor
  · rintro ⟨zs, hn, hz⟩
    exact ⟨zs, hn, fun x => ⟨fun h => (hz x).mp (span_mono backward h),
                             fun h => span_mono forward ((hz x).mpr h)⟩⟩
  · rintro ⟨zs, hn, hz⟩
    exact ⟨zs, hn, fun x => ⟨fun h => (hz x).mp (span_mono forward h),
                             fun h => span_mono backward ((hz x).mpr h)⟩⟩

#print axioms split_map_preserves_generator_bounds
#print axioms mutual_row_generation_preserves_generator_bounds

#print axioms bezout_iff_all_finite_spans_small
#print axioms finite_span_small
#print axioms factored_row_span_small

-- Initial r coordinates in a list of length k+r, padded by zero in the tail.
def padVec {R : Type} (o : Ops R R) (k : Nat) :
    (r : Nat) → Vec R r → Vec R (k+r)
  | 0, _ => (vecOps o k).zero
  | r+1, x => (x.1, padVec o k r x.2)

def clipVec {R : Type} (k : Nat) :
    (r : Nat) → Vec R (k+r) → Vec R r
  | 0, _ => ()
  | r+1, x => (x.1, clipVec k r x.2)

theorem clip_pad {R : Type} (o : Ops R R) (k r : Nat) (x : Vec R r) :
    clipVec k r (padVec o k r x) = x := by
  induction r with
  | zero => cases x; rfl
  | succ r ih =>
    change (x.1,clipVec k r (padVec o k r x.2)) = x
    rw [ih x.2]
    cases x
    rfl

theorem clip_preserves {R : Type} (o : Ops R R) (k r : Nat) :
    Preserves (vecOps o (k+r)) (vecOps o r) (clipVec k r) := by
  induction r with
  | zero => exact ⟨rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl⟩
  | succ r ih =>
    constructor
    · exact pair_congr rfl ih.zero
    · intro x y
      exact pair_congr rfl (ih.add x.2 y.2)
    · intro x
      exact pair_congr rfl (ih.neg x.2)
    · intro a x
      exact pair_congr rfl (ih.smul a x.2)

theorem pad_preserves {R : Type} (o : Ops R R) (l : Laws o) (k r : Nat) :
    Preserves (vecOps o r) (vecOps o (k+r)) (padVec o k r) := by
  have tail := vecLaws l k
  induction r with
  | zero =>
    exact ⟨rfl,fun _ _ => tail.zadd.symm,fun _ => tail.zneg.symm,fun a _ => (tail.zsmul a).symm⟩
  | succ r ih =>
    constructor
    · exact pair_congr rfl ih.zero
    · intro x y
      exact pair_congr rfl (ih.add x.2 y.2)
    · intro x
      exact pair_congr rfl (ih.neg x.2)
    · intro a x
      exact pair_congr rfl (ih.smul a x.2)

theorem preserves_comp {R U V W : Type} {u : Ops R U} {v : Ops R V} {w : Ops R W}
    {f : U → V} {g : V → W} (pf : Preserves u v f) (pg : Preserves v w g) :
    Preserves u w (g ∘ f) := by
  constructor
  · simp [Function.comp, pf.zero, pg.zero]
  · intro x y; simp [Function.comp, pf.add, pg.add]
  · intro x; simp [Function.comp, pf.neg, pg.neg]
  · intro c x; simp [Function.comp, pf.smul, pg.smul]

-- Restricting a split compression to a finite spanning family suffices to
-- reconstruct the whole row module, not only the individual listed rows.
theorem reconstruct_from_generators
    {R V W : Type} {u : Ops R V} {v : Ops R W} {enc : V → W} {dec : W → V}
    (pe : Preserves u v enc) (pd : Preserves v u dec)
    {xs : List W} (h : ∀ x ∈ xs, enc (dec x) = x) :
    ∀ x, Span v xs x → enc (dec x) = x := by
  intro x hx
  have p := preserves_comp pd pe
  induction hx with
  | zero => exact p.zero
  | gen hm => exact h _ hm
  | add _ _ ihx ihy =>
    change (enc ∘ dec) (v.add _ _) = _
    rw [p.add]
    exact congrArg (fun z => v.add z _) ihx |>.trans (congrArg (v.add _) ihy)
  | neg _ ih =>
    change (enc ∘ dec) (v.neg _) = _
    rw [p.neg]
    exact congrArg v.neg ih
  | smul c _ ih =>
    change (enc ∘ dec) (v.smul c _) = _
    rw [p.smul]
    exact congrArg (v.smul c) ih

-- The concrete coordinate compression used after a Smith basis change.
-- The only coordinate-form hypothesis is a zero tail of each changed row.
theorem normalized_rows_split_compression {R : Type} (o : Ops R R) (l : Laws o)
    (k r : Nat) (xs : List (Vec R (k+r)))
    (toNorm fromNorm : Vec R (k+r) → Vec R (k+r))
    (pt : Preserves (vecOps o (k+r)) (vecOps o (k+r)) toNorm)
    (pf : Preserves (vecOps o (k+r)) (vecOps o (k+r)) fromNorm)
    (right : ∀ x, toNorm (fromNorm x) = x)
    (left : ∀ x, fromNorm (toNorm x) = x)
    (tailZero : ∀ x ∈ xs, ∃ y : Vec R r, toNorm x = padVec o k r y) :
    ∃ (enc : Vec R r → Vec R (k+r)) (dec : Vec R (k+r) → Vec R r),
      Preserves (vecOps o r) (vecOps o (k+r)) enc ∧
      Preserves (vecOps o (k+r)) (vecOps o r) dec ∧
      (∀ y, dec (enc y) = y) ∧
      (∀ x, Span (vecOps o (k+r)) xs x → enc (dec x) = x) := by
  let enc := fromNorm ∘ padVec o k r
  let dec := clipVec k r ∘ toNorm
  have pe := preserves_comp (pad_preserves o l k r) pf
  have pd := preserves_comp pt (clip_preserves o k r)
  refine ⟨enc,dec,pe,pd,?_,?_⟩
  · intro y
    simp [enc,dec,Function.comp,right,clip_pad]
  · apply reconstruct_from_generators pe pd
    intro x hx
    obtain ⟨y,hy⟩ := tailZero x hx
    calc
      enc (dec x) = fromNorm (padVec o k r (clipVec k r (toNorm x))) := rfl
      _ = fromNorm (padVec o k r y) := by rw [hy,clip_pad]
      _ = x := by rw [← hy,left]

#print axioms normalized_rows_split_compression

end ArithmeticWire
namespace ArithmeticWeightedTree

def total (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + total f xs
def product (f : α → Nat) : List α → Nat
  | [] => 1
  | x :: xs => f x * product f xs

theorem product_mono (f g : α → Nat) (xs : List α)
    (h : ∀ x ∈ xs, f x ≤ g x) : product f xs ≤ product g xs := by
  induction xs with
  | nil => simp [product]
  | cons x xs ih =>
    exact Nat.mul_le_mul (h x List.mem_cons_self)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem product_mul (f g : α → Nat) (xs : List α) :
    product (fun x => f x * g x) xs = product f xs * product g xs := by
  induction xs with
  | nil => simp [product]
  | cons x xs ih =>
    simp only [product, ih]
    ac_rfl

theorem product_swap (f : α → β → Nat) (xs : List α) (ys : List β) :
    product (fun x => product (f x) ys) xs =
      product (fun y => product (fun x => f x y) xs) ys := by
  induction xs with
  | nil =>
    symm
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      change product (fun _ : β => 1) ys = 1 at ih
      simp [product, ih]
  | cons x xs ih =>
    simp only [product]
    rw [ih, product_mul]

theorem product_pow (f : α → Nat) (xs : List α) (k : Nat) :
    (product f xs)^k = product (fun x => (f x)^k) xs := by
  induction xs with
  | nil => simp [product]
  | cons x xs ih => simp [product, Nat.mul_pow, ih]

theorem product_single_base (q : Nat) (f : α → Nat) (xs : List α) :
    product (fun x => q^(f x)) xs = q^(total f xs) := by
  induction xs with
  | nil => simp [product,total]
  | cons x xs ih => simp [product,total,Nat.pow_add,ih]

def cutProduct (cross : ε → ω → Bool) (dim : ω → Nat) (wires : List ω) (e : ε) : Nat :=
  product (fun w => if cross e w then dim w else 1) wires

def pathLength (cross : ε → ω → Bool) (len : ε → Nat) (edges : List ε) (w : ω) : Nat :=
  total (fun e => if cross e w then len e else 0) edges

theorem accounting (cross : ε → ω → Bool) (dim : ω → Nat) (len : ε → Nat)
    (edges : List ε) (wires : List ω) :
    product (fun e => (cutProduct cross dim wires e)^(len e)) edges =
      product (fun w => (dim w)^(pathLength cross len edges w)) wires := by
  have hpoint (e : ε) : (cutProduct cross dim wires e)^(len e) =
      product (fun w => (dim w)^(if cross e w then len e else 0)) wires := by
    rw [cutProduct,product_pow]
    congr 1
    funext w
    cases h : cross e w <;> simp [h]
  simp only [hpoint]
  rw [product_swap (fun e w => (dim w)^(if cross e w then len e else 0)) edges wires]
  apply congrArg (fun f => product f wires)
  funext w
  exact product_single_base _ _ _

theorem cutting_lower (cross : ε → ω → Bool) (dim : ω → Nat) (len rk : ε → Nat)
    (edges : List ε) (wires : List ω)
    (hdim : ∀ w ∈ wires, 1 ≤ dim w)
    (hcut : ∀ e ∈ edges, rk e ≤ cutProduct cross dim wires e) :
    product (fun e => (max 1 (rk e))^(len e)) edges ≤
      product (fun w => (dim w)^(pathLength cross len edges w)) wires := by
  rw [← accounting]
  apply product_mono
  intro e he
  apply Nat.pow_le_pow_left
  apply Nat.max_le.mpr
  refine ⟨?_,hcut e he⟩
  have ones (xs : List ω) : product (fun _ => 1) xs = 1 := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [product, ih]
  rw [← ones wires]
  exact product_mono (fun _ => 1) _ wires (fun w hw => by
    change 1 ≤ if cross e w then dim w else 1
    cases h : cross e w <;> simp [h,hdim w hw])
#print axioms accounting
#print axioms cutting_lower
end ArithmeticWeightedTree
namespace ArithmeticWeightedTree
open ArithmeticWire
def cutDims (cross : ε → ω → Bool) (dim : ω → Nat) (wires : List ω) (e : ε) : List Nat :=
  wires.filterMap (fun w => if cross e w then some (dim w) else none)
def assignments : List Nat → List (List Nat)
  | [] => [[]]
  | q :: qs => (List.range q).flatMap (fun i => (assignments qs).map (List.cons i))
theorem flat_const_length (f : α → List β) (l : List α) (k : Nat)
    (h : ∀ x ∈ l, (f x).length = k) :
    (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy)), Nat.succ_mul, Nat.add_comm]
theorem assignments_count (qs : List Nat) : (assignments qs).length = product id qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [assignments, product, id_eq]
    rw [flat_const_length (fun i => (assignments qs).map (List.cons i))
      (List.range q) (assignments qs).length (fun i _ => by simp), List.length_range, ih]
theorem cut_dims_product (cross : ε → ω → Bool) (dim : ω → Nat) (wires : List ω) (e : ε) :
    product id (cutDims cross dim wires e) = cutProduct cross dim wires e := by
  induction wires with
  | nil => rfl
  | cons w ws ih =>
    cases h : cross e w <;> simp [cutDims,cutProduct,product,h] at ih ⊢ <;> rw [ih]
theorem cut_assignment_count (cross : ε → ω → Bool) (dim : ω → Nat) (wires : List ω) (e : ε) :
    (assignments (cutDims cross dim wires e)).length = cutProduct cross dim wires e := by
  rw [assignments_count,cut_dims_product]

theorem factored_cutting_lower {R V : Type} (o : Ops R R) (l : Laws o) (b : Bezout o)
    (v : Ops R V) (cross : ε → ω → Bool) (dim : ω → Nat) (len rk : ε → Nat)
    (edges : List ε) (wires : List ω) (rows : ε → List V)
    (valid : ∀ w ∈ wires, 1 ≤ dim w)
    (minimal : ∀ e ∈ edges, ∀ n, HasSmallSpan v n (rows e) → rk e ≤ n)
    (factors : ∀ e ∈ edges,
      ∃ g : List (Vec R (assignments (cutDims cross dim wires e)).length),
        ∃ f : Vec R (assignments (cutDims cross dim wires e)).length → V,
          Preserves (vecOps o _) v f ∧ rows e = g.map f) :
    product (fun e => (max 1 (rk e))^(len e)) edges ≤
      product (fun w => (dim w)^(pathLength cross len edges w)) wires := by
  apply cutting_lower cross dim len rk edges wires valid
  intro e he
  obtain ⟨g,f,p,hr⟩ := factors e he
  rw [← cut_assignment_count]
  apply minimal e he
  rw [hr]
  exact factored_row_span_small o l b _ g v f p

#print axioms cut_assignment_count
#print axioms factored_cutting_lower
end ArithmeticWeightedTree
namespace ArithmeticWire
structure CutScalar {R : Type} (o : Ops R R) : Prop where
  zeroAdd : ∀ a, o.add o.zero a = a
  addComm : ∀ a b, o.add a b = o.add b a
  addAssoc : ∀ a b c, o.add (o.add a b) c = o.add a (o.add b c)
  leftZero : ∀ a, o.smul o.zero a = o.zero
  distribL : ∀ a b c, o.smul (o.add a b) c = o.add (o.smul a c) (o.smul b c)
  distribR : ∀ a b c, o.smul a (o.add b c) = o.add (o.smul a b) (o.smul a c)
  negMul : ∀ a b, o.smul (o.neg a) b = o.neg (o.smul a b)
  negAdd : ∀ a b, o.neg (o.add a b) = o.add (o.neg a) (o.neg b)
  mulAssoc : ∀ a b c, o.smul (o.smul a b) c = o.smul a (o.smul b c)

def cutSum {R α : Type} (o : Ops R R) (f : α → R) : List α → R
  | [] => o.zero
  | x::xs => o.add (f x) (cutSum o f xs)

theorem cut_sum_mul_left {R α : Type} {o : Ops R R} (l : Laws o) (a : CutScalar o)
    (c : R) (f : α → R) (xs : List α) :
    cutSum o (fun x => o.smul c (f x)) xs = o.smul c (cutSum o f xs) := by
  induction xs with
  | nil => exact (l.zsmul c).symm
  | cons x xs ih => simp only [cutSum,ih,a.distribR]

theorem cut_sum_mul_right {R α : Type} {o : Ops R R} (a : CutScalar o)
    (c : R) (f : α → R) (xs : List α) :
    cutSum o (fun x => o.smul (f x) c) xs = o.smul (cutSum o f xs) c := by
  induction xs with
  | nil => exact (a.leftZero c).symm
  | cons x xs ih => simp only [cutSum,ih,a.distribL]

def fromCut {R α : Type} (f : α → R) : (xs : List α) → Vec R xs.length
  | [] => ()
  | x::xs => (f x, fromCut f xs)
def contractDot {R : Type} (o : Ops R R) : (n : Nat) → Vec R n → Vec R n → R
  | 0, _, _ => o.zero
  | n+1, x, y => o.add (o.smul x.1 y.1) (contractDot o n x.2 y.2)

theorem cut_dot {R α : Type} (o : Ops R R) (f g : α → R) (xs : List α) :
    contractDot o xs.length (fromCut f xs) (fromCut g xs) =
      cutSum o (fun x => o.smul (f x) (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [fromCut, List.length_cons, contractDot, cutSum, ih]

/-- The cut contraction normal form: contributions for each fixed boundary
assignment factor into a left and a right contribution. Internal index
assignments on each side may be arbitrary separate finite lists. -/
theorem contraction_normal_form {R α β γ : Type} {o : Ops R R} (l : Laws o) (a : CutScalar o)
    (cross : List α) (left : List β) (right : List γ)
    (L : α → β → R) (B : α → γ → R) :
    cutSum o (fun c => cutSum o (fun j => cutSum o
      (fun k => o.smul (L c j) (B c k)) right) left) cross =
    contractDot o cross.length (fromCut (fun c => cutSum o (L c) left) cross)
        (fromCut (fun c => cutSum o (B c) right) cross) := by
  rw [cut_dot]
  have h (c : α) :
      cutSum o (fun j => cutSum o (fun k => o.smul (L c j) (B c k)) right) left =
        o.smul (cutSum o (L c) left) (cutSum o (B c) right) := by
    simp only [cut_sum_mul_left l a, cut_sum_mul_right a]
  simp only [h]

def columnOps {R I : Type} (o : Ops R R) : Ops R (I → R) :=
  ⟨fun _ => o.zero, fun x y i => o.add (x i) (y i),
   fun x i => o.neg (x i), fun r x i => o.smul r (x i)⟩

theorem cut_medial {R : Type} {o : Ops R R} (a : CutScalar o) (u v w z : R) :
    o.add (o.add u v) (o.add w z) = o.add (o.add u w) (o.add v z) := by
  simp only [a.addAssoc]
  congr 1
  rw [← a.addAssoc v w z, a.addComm v w, a.addAssoc w v z]

theorem dot_preserves {R : Type} {o : Ops R R} (l : Laws o) (a : CutScalar o)
    (n : Nat) (y : Vec R n) :
    Preserves (vecOps o n) o (fun x => contractDot o n x y) := by
  induction n with
  | zero =>
    exact ⟨rfl, fun _ _ => l.zadd.symm, fun _ => l.zneg.symm, fun c _ => (l.zsmul c).symm⟩
  | succ n ih =>
    rcases y with ⟨b, ys⟩
    have h := ih ys
    constructor
    · simp only [vecOps,contractDot,a.leftZero,h.zero,l.zadd]
    · intro x y
      simp only [vecOps,contractDot,a.distribL,h.add]
      apply cut_medial a
    · intro x
      simp only [vecOps,contractDot,a.negMul,h.neg,a.negAdd]
    · intro c x
      simp only [vecOps,contractDot,a.mulAssoc,h.smul,a.distribR]

theorem column_dot_preserves {R I : Type} {o : Ops R R} (l : Laws o) (a : CutScalar o)
    (n : Nat) (cols : I → Vec R n) :
    Preserves (vecOps o n) (columnOps o) (fun x i => contractDot o n x (cols i)) := by
  constructor
  · funext i; exact (dot_preserves l a n (cols i)).zero
  · intro x y; funext i; exact (dot_preserves l a n (cols i)).add x y
  · intro x; funext i; exact (dot_preserves l a n (cols i)).neg x
  · intro c x; funext i; exact (dot_preserves l a n (cols i)).smul c x

theorem contraction_rows_factor {R α β γ I J : Type} {o : Ops R R} (l : Laws o) (a : CutScalar o)
    (cross : List α) (left : List β) (right : List γ) (indices : List I)
    (L : I → α → β → R) (B : J → α → γ → R) :
    ∃ g : List (Vec R cross.length), ∃ f : Vec R cross.length → (J → R),
      Preserves (vecOps o cross.length) (columnOps o) f ∧
      (indices.map fun i j => cutSum o (fun c => cutSum o (fun u => cutSum o
        (fun w => o.smul (L i c u) (B j c w)) right) left) cross) = g.map f := by
  refine ⟨indices.map (fun i => fromCut (fun c => cutSum o (L i c) left) cross),
    fun x j => contractDot o cross.length x (fromCut (fun c => cutSum o (B j c) right) cross),
    column_dot_preserves l a _ _,?_⟩
  rw [List.map_map]
  congr 1
  funext i j
  exact contraction_normal_form l a cross left right (L i) (B j)

#print axioms contraction_normal_form
#print axioms contraction_rows_factor
end ArithmeticWire
namespace ArithmeticWeightedTree
open ArithmeticWire
theorem exact_cut_normal_lower {R : Type}
    {I J β γ : ε → Type} (o : Ops R R) (l : Laws o) (a : CutScalar o) (b : Bezout o)
    (cross : ε → ω → Bool) (dim : ω → Nat) (len rk : ε → Nat)
    (edges : List ε) (wires : List ω)
    (indices : ∀ e, List (I e)) (left : ∀ e, List (β e)) (right : ∀ e, List (γ e))
    (L : ∀ e, I e → List Nat → β e → R) (B : ∀ e, J e → List Nat → γ e → R)
    (valid : ∀ w ∈ wires, 1 ≤ dim w)
    (minimal : ∀ e ∈ edges, ∀ n, HasSmallSpan (columnOps o) n
      ((indices e).map fun i j => cutSum o (fun c => cutSum o (fun u => cutSum o
        (fun w => o.smul (L e i c u) (B e j c w)) (right e)) (left e))
        (assignments (cutDims cross dim wires e))) → rk e ≤ n) :
    product (fun e => (max 1 (rk e))^(len e)) edges ≤
      product (fun w => (dim w)^(pathLength cross len edges w)) wires := by
  apply cutting_lower cross dim len rk edges wires valid
  intro e he
  rw [← cut_assignment_count]
  apply minimal e he
  obtain ⟨g,f,p,hr⟩ := contraction_rows_factor l a (assignments (cutDims cross dim wires e))
    (left e) (right e) (indices e) (L e) (B e)
  rw [hr]
  exact factored_row_span_small o l b _ g _ f p

#print axioms exact_cut_normal_lower
end ArithmeticWeightedTree
namespace ArithmeticWeightedTree
theorem assignments_append (a b : List Nat) :
    assignments (a++b) =
      (assignments a).flatMap (fun x => (assignments b).map (fun y => x++y)) := by
  induction a with
  | nil => simp [assignments]
  | cons q qs ih =>
    simp [assignments, ih, List.flatMap_assoc, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def]

theorem assignments_work_length (ds : List Nat) :
    ∀ a ∈ assignments ds, a.length = ds.length := by
  induction ds with
  | nil => simp [assignments]
  | cons q qs ih =>
    intro x hx
    rw [assignments,List.mem_flatMap] at hx
    obtain ⟨i,hi,h⟩ := hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    simp [ih t ht]

#print axioms assignments_append
#print axioms assignments_work_length
end ArithmeticWeightedTree
namespace ArithmeticWire
theorem cutSum_append {R α : Type} {o : Ops R R} (l : CutScalar o) (f : α → R)
    (a b : List α) : cutSum o f (a++b) = o.add (cutSum o f a) (cutSum o f b) := by
  induction a with
  | nil => exact (l.zeroAdd _).symm
  | cons x xs ih => simp only [List.cons_append,cutSum,ih,l.addAssoc]
theorem cutSum_flatMap {R α β : Type} {o : Ops R R} (_l : Laws o) (s : CutScalar o)
    (f : β → R) (g : α → List β) (ls : List α) :
    cutSum o f (ls.flatMap g) = cutSum o (fun x => cutSum o f (g x)) ls := by
  induction ls with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons,cutSum_append s,cutSum,ih]
theorem cutSum_map {R α β : Type} (o : Ops R R)
    (f : β → R) (g : α → β) (ls : List α) :
    cutSum o f (ls.map g) = cutSum o (fun x => f (g x)) ls := by
  induction ls with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,cutSum,ih]

/-- Reordering wire coordinates into the three blocks and re-indexing the
local factors yields exactly these three nested sums, without extra terms. -/
theorem contraction_three_blocks {R : Type} {o : Ops R R} (l : Laws o) (s : CutScalar o)
    (c a b : List Nat) (term : List Nat → R) :
    cutSum o term (ArithmeticWeightedTree.assignments (c++a++b)) =
    cutSum o (fun x => cutSum o (fun y => cutSum o (fun z => term (x++y++z))
      (ArithmeticWeightedTree.assignments b)) (ArithmeticWeightedTree.assignments a))
      (ArithmeticWeightedTree.assignments c) := by
  rw [List.append_assoc]
  rw [ArithmeticWeightedTree.assignments_append c (a++b),
    cutSum_flatMap l s, ArithmeticWeightedTree.assignments_append a b]
  simp only [cutSum_map,cutSum_flatMap l s,List.append_assoc]
#print axioms contraction_three_blocks
end ArithmeticWire
namespace ArithmeticWire
open ArithmeticWeightedTree
theorem cutSum_congr {R α : Type} (o : Ops R R) (f g : α → R) (xs : List α)
    (h : ∀ x ∈ xs, f x = g x) : cutSum o f xs = cutSum o g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [cutSum, h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- Coefficient evaluation in a global grouped wire network, with the
dependence of each side on the boundary and on its own internal wires explicit. -/
theorem grouped_network_contract {R : Type} {o : Ops R R} (l : Laws o) (s : CutScalar o)
    (c a b : List Nat) (L B : List Nat → List Nat → R) :
    cutSum o (fun w => o.smul (L (w.take c.length) ((w.drop c.length).take a.length))
      (B (w.take c.length) (w.drop (c.length+a.length)))) (assignments (c++a++b)) =
    contractDot o (assignments c).length
      (fromCut (fun x => cutSum o (L x) (assignments a)) (assignments c))
      (fromCut (fun x => cutSum o (B x) (assignments b)) (assignments c)) := by
  rw [contraction_three_blocks l s, ← contraction_normal_form l s]
  apply cutSum_congr
  intro x hx
  apply cutSum_congr
  intro y hy
  apply cutSum_congr
  intro z hz
  have hxc := assignments_work_length c x hx
  have hya := assignments_work_length a y hy
  have hfirst : (x++y++z).take c.length = x := by
    rw [← hxc,List.append_assoc,List.take_left]
  have hsecond : ((x++y++z).drop c.length).take a.length = y := by
    rw [← hxc,← hya,List.append_assoc,List.drop_left,List.take_left]
  have hthird : (x++y++z).drop (c.length+a.length) = z := by
    rw [← hxc,← hya,← List.length_append,List.drop_left]
  rw [hfirst,hsecond,hthird]
#print axioms grouped_network_contract
end ArithmeticWire
namespace ArithmeticWire
variable {R : Type} {o : Ops R R}
variable {W V : Type}

theorem cutSum_add (s : CutScalar o) {A : Type} (xs : List A) (f g : A → R) :
    cutSum o (fun a => o.add (f a) (g a)) xs =
    o.add (cutSum o f xs) (cutSum o g xs) := by
  induction xs with
  | nil => simp [cutSum,s.zeroAdd]
  | cons x xs ih => simpa only [cutSum,ih] using cut_medial s (f x) (g x) (cutSum o f xs) (cutSum o g xs)

theorem cutSum_commute (s : CutScalar o) {A B : Type}
    (as : List A) (bs : List B) (f : A → B → R) :
    cutSum o (fun a => cutSum o (f a) bs) as =
      cutSum o (fun b => cutSum o (fun a => f a b) as) bs := by
  induction as with
  | nil =>
    symm
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      change cutSum o (fun _ : B => o.zero) bs = o.zero at ih
      simp [cutSum,s.zeroAdd,ih]
  | cons a as ih =>
    simp only [cutSum]
    rw [ih,cutSum_add s]

def put [DecidableEq W] (env : W → Nat) (w : W) (q : Nat) : W → Nat :=
  fun v => if v = w then q else env v

theorem put_commute [DecidableEq W] (env : W → Nat) {a b : W} (h : a ≠ b) (i j : Nat) :
    put (put env a i) b j = put (put env b j) a i := by
  funext v
  by_cases ha : v = a
  · subst v; simp [put,h]
  · by_cases hb : v = b
    · subst v; simp [put,ha]
    · simp [put,ha,hb]

def sumNetwork [DecidableEq W] (o : Ops R R) (dim : W → Nat) (term : (W → Nat) → R) :
    List W → (W → Nat) → R
  | [], env => term env
  | a::as, env => cutSum o (fun i => sumNetwork o dim term as (put env a i)) (List.range (dim a))

theorem sumNetwork_perm [DecidableEq W] (s : CutScalar o) (dim : W → Nat)
    (term : (W → Nat) → R) {as bs : List W} (p : as.Perm bs) (hn : as.Nodup)
    (env : W → Nat) : sumNetwork o dim term as env = sumNetwork o dim term bs env := by
  induction p generalizing env with
  | nil => rfl
  | cons a p ih =>
    simp only [sumNetwork]
    apply cutSum_congr
    intro i _
    exact ih (List.nodup_cons.mp hn).2 _
  | swap a b ls =>
    have hab : a ≠ b := by
      intro h
      subst b
      exact (List.nodup_cons.mp hn).1 List.mem_cons_self
    simp only [sumNetwork]
    rw [cutSum_commute s]
    apply cutSum_congr
    intro j _
    apply cutSum_congr
    intro i _
    rw [put_commute _ (fun h => hab h.symm)]
  | trans p q ihp ihq =>
    exact (ihp hn env).trans (ihq (p.nodup_iff.mp hn) env)

#print axioms sumNetwork_perm
end ArithmeticWire

namespace ArithmeticWire
variable {R : Type} {o : Ops R R}
variable {W V : Type}

structure CutProductLaws {R : Type} (o : Ops R R) (one : R) : Prop where
  oneMul : ∀ x, o.smul one x = x
  mulComm : ∀ x y, o.smul x y = o.smul y x
  mulAssoc : ∀ x y z, o.smul (o.smul x y) z = o.smul x (o.smul y z)

def localProduct (o : Ops R R) (one : R) {A : Type} (factor : A → R) : List A → R
  | [] => one
  | x::xs => o.smul (factor x) (localProduct o one factor xs)

theorem localProduct_append {u : R} (m : CutProductLaws o u)
    {A : Type} (f : A → R) (l r : List A) :
    localProduct o u f (l++r) = o.smul (localProduct o u f l) (localProduct o u f r) := by
  induction l with
  | nil => exact (m.oneMul _).symm
  | cons x xs ih => simp only [List.cons_append,localProduct,ih,m.mulAssoc]

theorem localProduct_perm {u : R} (m : CutProductLaws o u)
    {A : Type} (f : A → R) {l r : List A} (p : l.Perm r) :
    localProduct o u f l = localProduct o u f r := by
  induction p with
  | nil => rfl
  | cons x p ih => simp [localProduct,ih]
  | swap x y zs => simp only [localProduct,← m.mulAssoc,m.mulComm (f y) (f x)]
  | trans p q hp hq => exact hp.trans hq

def boundary (inL : V → Bool) (ends : W → V × V) (w : W) : Bool :=
  inL (ends w).1 != inL (ends w).2

def byCut (inL : V → Bool) (ends : W → V × V) (ws : List W) : List W :=
  let internal := ws.filter (fun w => !(boundary inL ends w))
  ws.filter (boundary inL ends) ++ internal.filter (fun w => inL (ends w).1) ++
    internal.filter (fun w => !(inL (ends w).1))

theorem byCut_perm (inL : V → Bool) (ends : W → V × V) (ws : List W) :
    (byCut inL ends ws).Perm ws := by
  unfold byCut
  rw [List.append_assoc]
  exact (List.Perm.append_left _ (List.filter_append_perm (fun w => inL (ends w).1) _)).trans
    (List.filter_append_perm (boundary inL ends) _)

def incident [DecidableEq V] (ends : W → V × V) (v : V) (w : W) : Bool :=
  decide ((ends w).1 = v ∨ (ends w).2 = v)

theorem same_side_of_internal [DecidableEq V] (inL : V → Bool) (ends : W → V × V)
    (v : V) (w : W) (hp : boundary inL ends w = false) (hv : incident ends v w = true) :
    inL v = inL (ends w).1 := by
  have ht : inL (ends w).1 = inL (ends w).2 := by
    cases h₁ : inL (ends w).1 <;> cases h₂ : inL (ends w).2 <;> simp_all [boundary]
  have hEnds : (ends w).1 = v ∨ (ends w).2 = v := by simpa [incident] using hv
  rcases hEnds with h|h
  · rw [h]
  · rw [← h,ht]

def incidentEnv [DecidableEq V] (ends : W → V × V) (v : V) (env : W → Nat) : W → Nat :=
  fun w => if incident ends v w then env w else 0

theorem unrelated_update [DecidableEq V] [DecidableEq W] (inL : V → Bool)
    (ends : W → V × V) (v : V) (w : W) (hp : boundary inL ends w = false)
    (hside : inL v ≠ inL (ends w).1) (env : W → Nat) (q : Nat) :
    incidentEnv ends v (put env w q) = incidentEnv ends v env := by
  funext k
  by_cases h : k = w
  · subst k
    have hn : incident ends v w = false := by
      cases hb : incident ends v w
      · rfl
      · exact False.elim (hside (same_side_of_internal inL ends v w hp hb))
    simp [incidentEnv,hn]
  · simp [incidentEnv,put,h]

#print axioms byCut_perm
#print axioms unrelated_update
end ArithmeticWire

namespace ArithmeticWire
variable {R : Type} {o : Ops R R} {W : Type} [DecidableEq W]

theorem sumNetwork_append (d : W → Nat) (t : (W → Nat) → R) (a b : List W) (env : W → Nat) :
    sumNetwork o d t (a++b) env = sumNetwork o d (sumNetwork o d t b) a env := by
  induction a generalizing env with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,sumNetwork,ih]

theorem sumNetwork_congr (d : W → Nat) (f g : (W → Nat) → R)
    (h : ∀ env, f env = g env) (xs : List W) (env : W → Nat) :
    sumNetwork o d f xs env = sumNetwork o d g xs env := by
  have h' : f = g := funext h
  rw [h']

theorem sumNetwork_mul_left (l : Laws o) (s : CutScalar o) (d : W → Nat)
    (f g : (W → Nat) → R) (xs : List W)
    (fixed : ∀ w ∈ xs, ∀ env i, f (put env w i) = f env) (env : W → Nat) :
    sumNetwork o d (fun e => o.smul (f e) (g e)) xs env =
      o.smul (f env) (sumNetwork o d g xs env) := by
  induction xs generalizing env with
  | nil => rfl
  | cons w ws ih =>
    simp only [sumNetwork]
    rw [← cut_sum_mul_left l s]
    apply cutSum_congr
    intro i _
    rw [ih (fun x hx => fixed x (List.mem_cons_of_mem _ hx)), fixed w List.mem_cons_self]

theorem sumNetwork_mul_right (s : CutScalar o) (d : W → Nat)
    (f g : (W → Nat) → R) (xs : List W)
    (fixed : ∀ w ∈ xs, ∀ env i, g (put env w i) = g env) (env : W → Nat) :
    sumNetwork o d (fun e => o.smul (f e) (g e)) xs env =
      o.smul (sumNetwork o d f xs env) (g env) := by
  induction xs generalizing env with
  | nil => rfl
  | cons w ws ih =>
    simp only [sumNetwork]
    rw [← cut_sum_mul_right s]
    apply cutSum_congr
    intro i _
    rw [ih (fun x hx => fixed x (List.mem_cons_of_mem _ hx)), fixed w List.mem_cons_self]

theorem sumNetwork_put_fixed (d : W → Nat) (f : (W → Nat) → R) (xs : List W) (w : W)
    (notMem : w ∉ xs) (fixed : ∀ env i, f (put env w i) = f env)
    (env : W → Nat) (i : Nat) :
    sumNetwork o d f xs (put env w i) = sumNetwork o d f xs env := by
  induction xs generalizing env with
  | nil => exact fixed _ _
  | cons k ks ih =>
    simp only [sumNetwork]
    apply cutSum_congr
    intro j _
    have h : w ≠ k := fun h => notMem (h ▸ List.mem_cons_self)
    rw [put_commute _ h]
    exact ih (fun hw => notMem (List.mem_cons_of_mem _ hw)) _

#print axioms sumNetwork_mul_left
#print axioms sumNetwork_put_fixed
end ArithmeticWire

namespace ArithmeticWire
variable {R : Type} {o : Ops R R} {W V : Type} [DecidableEq V] [DecidableEq W]

def sideProduct (o : Ops R R) (one : R) (p : V → Bool) (ends : W → V × V)
    (vs : List V) (F : V → (W → Nat) → R) (env : W → Nat) : R :=
  localProduct o one (fun v => F v (incidentEnv ends v env)) (vs.filter p)

theorem localProduct_congr {A : Type} (o : Ops R R) (u : R) (f g : A → R)
    (xs : List A) (h : ∀ x ∈ xs, f x = g x) :
    localProduct o u f xs = localProduct o u g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [localProduct,h x List.mem_cons_self,ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem sideProduct_fixed (o : Ops R R) (u : R) (p : V → Bool) (ends : W → V × V)
    (vs : List V) (F : V → (W → Nat) → R) (side : Bool) (w : W)
    (hc : boundary p ends w = false) (hs : p (ends w).1 ≠ side)
    (env : W → Nat) (q : Nat) :
    sideProduct o u (fun v => p v == side) ends vs F (put env w q) =
    sideProduct o u (fun v => p v == side) ends vs F env := by
  unfold sideProduct
  apply localProduct_congr
  intro v hv
  have h : p v = side := by simpa using (List.mem_filter.mp hv).2
  rw [unrelated_update p ends v w hc (fun h' => hs (h'.symm.trans h))]

theorem fullNetwork_to_cut (l : Laws o) (s : CutScalar o) {u : R} (m : CutProductLaws o u)
    (p : V → Bool) (ends : W → V × V) (d : W → Nat) (vs : List V) (ws : List W)
    (hn : ws.Nodup) (F : V → (W → Nat) → R) (env : W → Nat) :
    let c := ws.filter (boundary p ends)
    let it := ws.filter (fun w => !(boundary p ends w))
    let a := it.filter (fun w => p (ends w).1)
    let b := it.filter (fun w => !(p (ends w).1))
    sumNetwork o d (fun e => localProduct o u (fun v => F v (incidentEnv ends v e)) vs) ws env =
      sumNetwork o d (fun e => o.smul
        (sumNetwork o d (sideProduct o u p ends vs F) a e)
        (sumNetwork o d (sideProduct o u (fun v => !(p v)) ends vs F) b e)) c env := by
  dsimp only
  let c := ws.filter (boundary p ends)
  let it := ws.filter (fun w => !(boundary p ends w))
  let a := it.filter (fun w => p (ends w).1)
  let b := it.filter (fun w => !(p (ends w).1))
  let L := sideProduct o u p ends vs F
  let B := sideProduct o u (fun v => !(p v)) ends vs F
  change _ = sumNetwork o d (fun e => o.smul (sumNetwork o d L a e) (sumNetwork o d B b e)) c env
  have hp := (byCut_perm p ends ws).symm
  rw [sumNetwork_perm s d _ hp hn]
  change sumNetwork o d _ (c++a++b) env = _
  rw [show c++a++b = c++(a++b) by rw [List.append_assoc], sumNetwork_append]
  apply sumNetwork_congr
  intro e
  rw [sumNetwork_append]
  have hfac (y : W → Nat) : localProduct o u (fun v => F v (incidentEnv ends v y)) vs =
      o.smul (L y) (B y) := by
    rw [← localProduct_perm m _ (List.filter_append_perm p vs), localProduct_append m]
    rfl
  have hL : ∀ w ∈ b, ∀ y i, L (put y w i) = L y := by
    intro w hw y i
    have hi := List.mem_filter.mp hw
    have hc : boundary p ends w = false := by simpa [it] using (List.mem_filter.mp hi.1).2
    have hs : p (ends w).1 = false := by simpa using hi.2
    have ff : (fun v => p v == true) = p := by funext v; simp
    simpa [L,ff] using sideProduct_fixed o u p ends vs F true w hc (by simp [hs]) y i
  have hB : ∀ w ∈ a, ∀ y i, B (put y w i) = B y := by
    intro w hw y i
    have hi := List.mem_filter.mp hw
    have hc : boundary p ends w = false := by simpa [it] using (List.mem_filter.mp hi.1).2
    have hs : p (ends w).1 = true := hi.2
    have ff : (fun v => p v == false) = (fun v => !(p v)) := by funext v; cases p v <;> rfl
    simpa [B,ff] using sideProduct_fixed o u p ends vs F false w hc (by simp [hs]) y i
  have hdis : ∀ w ∈ a, w ∉ b := by
    intro w ha hb
    have h₁ := (List.mem_filter.mp ha).2
    have h₂ := (List.mem_filter.mp hb).2
    simp [h₁] at h₂
  have mid (y : W → Nat) :
      sumNetwork o d (fun v => localProduct o u (fun z => F z (incidentEnv ends z v)) vs) b y =
        o.smul (L y) (sumNetwork o d B b y) := by
    simp only [hfac]
    exact sumNetwork_mul_left l s d L B b hL y
  refine (sumNetwork_congr d _ _ mid a e).trans ?_
  exact sumNetwork_mul_right s d L (sumNetwork o d B b) a
    (fun w hw y i => sumNetwork_put_fixed d B b w (hdis w hw) (hB w hw) y i) e

#print axioms fullNetwork_to_cut
end ArithmeticWire

namespace ArithmeticWire
variable {R : Type} {o : Ops R R} {W : Type} [DecidableEq W]
def envs (d : W → Nat) : List W → (W → Nat) → List (W → Nat)
  | [], env => [env]
  | a::as, env => (List.range (d a)).flatMap (fun i => envs d as (put env a i))

theorem sumNetwork_envs (l : Laws o) (s : CutScalar o) (d : W → Nat) (term : (W → Nat) → R)
    (ws : List W) (env : W → Nat) :
    sumNetwork o d term ws env = cutSum o term (envs d ws env) := by
  induction ws generalizing env with
  | nil => simp only [sumNetwork,envs,cutSum,s.addComm (term env) o.zero,s.zeroAdd]
  | cons w ws ih =>
    simp only [sumNetwork,envs,cutSum_flatMap l s]
    apply cutSum_congr
    intro i _
    exact ih _

theorem envs_length (d : W → Nat) (ws : List W) (env : W → Nat) :
    (envs d ws env).length = ArithmeticWeightedTree.product d ws := by
  induction ws generalizing env with
  | nil => rfl
  | cons w ws ih =>
    simp only [envs,ArithmeticWeightedTree.product]
    rw [ArithmeticWeightedTree.flat_const_length _ _ _ (fun i _ => ih _), List.length_range]

#print axioms sumNetwork_envs
#print axioms envs_length
end ArithmeticWire

namespace ArithmeticWire
open ArithmeticWeightedTree
variable {R : Type} {o : Ops R R} {W V : Type} [DecidableEq V] [DecidableEq W]

omit [DecidableEq V] [DecidableEq W] in
theorem boundary_prod_eq (p : V → Bool) (ends : W → V × V) (d : W → Nat) (ws : List W) :
    product d (ws.filter (boundary p ends)) = cutProduct (fun (_ : Unit) => boundary p ends) d ws () := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    cases h : boundary p ends w <;> simp [List.filter_cons,cutProduct,product,h] at ih ⊢ <;> rw [ih]

def networkEntry {I J : Type} (o : Ops R R) (u : R) (p : V → Bool) (ends : W → V × V)
    (d : W → Nat) (vs : List V) (ws : List W) (env : W → Nat)
    (L : V → I → (W → Nat) → R) (B : V → J → (W → Nat) → R) (i : I) (j : J) : R :=
  sumNetwork o d (fun e => localProduct o u (fun v =>
    if p v then L v i (incidentEnv ends v e) else B v j (incidentEnv ends v e)) vs) ws env

theorem network_rows_factor {I J : Type} (l : Laws o) (s : CutScalar o)
    {u : R} (m : CutProductLaws o u) (p : V → Bool) (ends : W → V × V)
    (d : W → Nat) (vs : List V) (ws : List W) (hn : ws.Nodup) (env : W → Nat)
    (L : V → I → (W → Nat) → R) (B : V → J → (W → Nat) → R) (indices : List I) :
    let k := cutProduct (fun (_ : Unit) => boundary p ends) d ws ()
    ∃ g : List (Vec R k), ∃ f : Vec R k → (J → R),
      Preserves (vecOps o k) (columnOps o) f ∧
      indices.map (fun i j => networkEntry o u p ends d vs ws env L B i j) = g.map f := by
  let c := ws.filter (boundary p ends)
  let it := ws.filter (fun w => !(boundary p ends w))
  let a := it.filter (fun w => p (ends w).1)
  let b := it.filter (fun w => !(p (ends w).1))
  let xs := envs d c env
  let F (i : I) (e : W → Nat) := sumNetwork o d (sideProduct o u p ends vs (fun v => L v i)) a e
  let G (j : J) (e : W → Nat) := sumNetwork o d
    (sideProduct o u (fun v => !(p v)) ends vs (fun v => B v j)) b e
  have hk : xs.length = cutProduct (fun (_ : Unit) => boundary p ends) d ws () := by
    rw [envs_length]
    exact boundary_prod_eq p ends d ws
  rw [← hk]
  refine ⟨indices.map (fun i => fromCut (F i) xs),
    fun x j => contractDot o xs.length x (fromCut (G j) xs),
    column_dot_preserves l s _ _,?_⟩
  rw [List.map_map]
  congr 1
  funext i j
  change _ = contractDot o xs.length (fromCut (F i) xs) (fromCut (G j) xs)
  rw [cut_dot]
  unfold networkEntry
  rw [fullNetwork_to_cut l s m p ends d vs ws hn (fun v e => if p v then L v i e else B v j e)]
  rw [sumNetwork_envs l s]
  apply cutSum_congr
  intro v _
  have hL : sideProduct o u p ends vs (fun v e => if p v then L v i e else B v j e) =
      sideProduct o u p ends vs (fun v => L v i) := by
    funext e
    apply localProduct_congr
    intro w hw
    simp [(List.mem_filter.mp hw).2]
  have hB : sideProduct o u (fun v => !(p v)) ends vs
      (fun v e => if p v then L v i e else B v j e) =
      sideProduct o u (fun v => !(p v)) ends vs (fun v => B v j) := by
    funext e
    apply localProduct_congr
    intro w hw
    have h : p w = false := by simpa using (List.mem_filter.mp hw).2
    simp [h]
  rw [hL,hB]
#print axioms network_rows_factor
end ArithmeticWire

namespace ArithmeticWeightedTree
open ArithmeticWire
theorem global_network_lower {R W V E : Type} [DecidableEq W] [DecidableEq V]
    {I J : E → Type} {o : Ops R R} (l : Laws o) (s : CutScalar o) (bz : Bezout o)
    {u : R} (m : CutProductLaws o u) (p : E → V → Bool) (ends : W → V × V)
    (d : W → Nat) (len rk : E → Nat) (vertices : List V) (wires : List W)
    (edges : List E) (hn : wires.Nodup) (env : W → Nat)
    (L : ∀ e, V → I e → (W → Nat) → R) (B : ∀ e, V → J e → (W → Nat) → R)
    (indices : ∀ e, List (I e))
    (valid : ∀ w ∈ wires, 1 ≤ d w)
    (minimal : ∀ e ∈ edges, ∀ n, HasSmallSpan (columnOps o) n
      ((indices e).map (fun i j => networkEntry o u (p e) ends d vertices wires env (L e) (B e) i j)) →
      rk e ≤ n) :
    product (fun e => (max 1 (rk e))^(len e)) edges ≤
      product (fun w => (d w)^(pathLength (fun e => boundary (p e) ends) len edges w)) wires := by
  apply cutting_lower _ d len rk edges wires valid
  intro e he
  obtain ⟨g,f,hp,hr⟩ := network_rows_factor l s m (p e) ends d vertices wires hn env (L e) (B e) (indices e)
  apply minimal e he
  rw [hr]
  exact factored_row_span_small o l bz _ g _ f hp
#print axioms global_network_lower
end ArithmeticWeightedTree
namespace ArithmeticWeightedTree
open ArithmeticWire
variable {E V : Type} [DecidableEq E]

/-- The edge route from the root to a vertex records its edges in order. A
path leaves the source on its route up to the common portion, then travels
down the remaining target route. -/
def rootedRoutePath (route : V → List E) (x y : V) : List E :=
  ((route x).filter (fun e => !(route y).contains e)).reverse ++
    ((route y).filter (fun e => !(route x).contains e))

def rootedSide (route : V → List E) (e : E) (x : V) : Bool :=
  (route x).contains e

theorem rooted_path_mem_iff (route : V → List E) (e : E) (x y : V) :
    e ∈ rootedRoutePath route x y ↔
      (rootedSide route e x != rootedSide route e y) = true := by
  simp only [rootedRoutePath,rootedSide,List.mem_append,List.mem_reverse,List.mem_filter]
  by_cases hx : e ∈ route x <;> by_cases hy : e ∈ route y <;>
    simp [hx,hy,List.contains_iff_mem]

theorem rooted_crossing_iff {W : Type} (route : V → List E)
    (ends : W → V × V) (e : E) (w : W) :
    boundary (rootedSide route e) ends w = true ↔
    e ∈ rootedRoutePath route (ends w).1 (ends w).2 := by
  exact (rooted_path_mem_iff route e (ends w).1 (ends w).2).symm

omit [DecidableEq E] in
theorem total_filter (f : E → Nat) (p : E → Bool) (es : List E) :
    total f (es.filter p) = total (fun e => if p e then f e else 0) es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases h : p e <;> simp [List.filter_cons,total,h,ih]

/-- Gauge by the edge enumeration, summing each selected edge once when that
enumeration is duplicate-free. This avoids requiring a metric-library log. -/
def rootedPathCost (route : V → List E) (len : E → Nat) (es : List E) (x y : V) : Nat :=
  total len (es.filter (fun e => (rootedRoutePath route x y).contains e))

theorem rooted_path_cost_eq {W : Type} (route : V → List E) (ends : W → V × V)
    (len : E → Nat) (es : List E) (w : W) :
    rootedPathCost route len es (ends w).1 (ends w).2 =
      pathLength (fun e => boundary (rootedSide route e) ends) len es w := by
  rw [rootedPathCost,total_filter,pathLength]
  congr 1
  funext e
  have h : (rootedRoutePath route (ends w).1 (ends w).2).contains e =
      boundary (rootedSide route e) ends w := by
    apply Bool.eq_iff_iff.mpr
    rw [List.contains_iff_mem]
    exact (rooted_crossing_iff route ends e w).symm
  rw [h]

#print axioms rooted_crossing_iff
#print axioms rooted_path_cost_eq
end ArithmeticWeightedTree
namespace ArithmeticWeightedTree
open ArithmeticWire
theorem rooted_integer_network_lower {R W V E : Type}
    [DecidableEq W] [DecidableEq V] [DecidableEq E]
    {I J : E → Type} {o : Ops R R} (l : Laws o) (s : CutScalar o) (bz : Bezout o)
    {u : R} (m : CutProductLaws o u) (route : V → List E) (ends : W → V × V)
    (d : W → Nat) (len rk : E → Nat) (vertices : List V) (wires : List W)
    (edges : List E) (hn : wires.Nodup) (env : W → Nat)
    (L : ∀ e, V → I e → (W → Nat) → R) (B : ∀ e, V → J e → (W → Nat) → R)
    (indices : ∀ e, List (I e))
    (valid : ∀ w ∈ wires, 1 ≤ d w)
    (minimal : ∀ e ∈ edges, ∀ n, HasSmallSpan (columnOps o) n
      ((indices e).map (fun i j => networkEntry o u (rootedSide route e) ends d vertices wires env (L e) (B e) i j)) →
      rk e ≤ n) :
    product (fun e => (max 1 (rk e))^(len e)) edges ≤
      product (fun w => (d w)^(rootedPathCost route len edges (ends w).1 (ends w).2)) wires := by
  simp only [rooted_path_cost_eq route ends len edges]
  exact global_network_lower l s bz m (rootedSide route) ends d len rk vertices wires edges hn env L B indices valid minimal
#print axioms rooted_integer_network_lower
end ArithmeticWeightedTree
namespace ArithmeticWire
variable {R V W : Type} [DecidableEq V] [DecidableEq W]

def registryEntry {port : V → Type} (o : Ops R R) (u : R) (ends : W → V × V)
    (d : W → Nat) (vs : List V) (ws : List W) (env : W → Nat)
    (localFactor : ∀ v, port v → (W → Nat) → R) (phys : ∀ v, port v) : R :=
  sumNetwork o d (fun e => localProduct o u
    (fun v => localFactor v (phys v) (incidentEnv ends v e)) vs) ws env

def mergePorts {port : V → Type} (p : V → Bool)
    (lhs rhs : ∀ v, port v) (v : V) : port v :=
  if p v then lhs v else rhs v

theorem registry_cut_entry {port : V → Type} (o : Ops R R) (u : R) (p : V → Bool)
    (ends : W → V × V) (d : W → Nat) (vs : List V) (ws : List W) (env : W → Nat)
    (localFactor : ∀ v, port v → (W → Nat) → R) (lhs rhs : ∀ v, port v) :
    registryEntry o u ends d vs ws env localFactor (mergePorts p lhs rhs) =
    networkEntry o u p ends d vs ws env (fun v l e => localFactor v (l v) e)
      (fun v r e => localFactor v (r v) e) lhs rhs := by
  unfold registryEntry networkEntry
  apply sumNetwork_congr
  intro e
  apply localProduct_congr
  intro v hv
  cases h : p v <;> simp [mergePorts,h]
#print axioms registry_cut_entry
end ArithmeticWire
namespace ArithmeticWeightedTree
open ArithmeticWire
theorem registry_rooted_integer_network_lower {R W V E : Type}
    [DecidableEq W] [DecidableEq V] [DecidableEq E] {port : V → Type}
    {I J : E → Type} {o : Ops R R} (l : Laws o) (s : CutScalar o) (bz : Bezout o)
    {u : R} (m : CutProductLaws o u) (route : V → List E) (ends : W → V × V)
    (d : W → Nat) (len rk : E → Nat) (vertices : List V) (wires : List W)
    (edges : List E) (hn : wires.Nodup) (env : W → Nat)
    (localFactor : ∀ v, port v → (W → Nat) → R)
    (lhs : ∀ e, I e → ∀ v, port v) (rhs : ∀ e, J e → ∀ v, port v)
    (indices : ∀ e, List (I e))
    (valid : ∀ w ∈ wires, 1 ≤ d w)
    (minimal : ∀ e ∈ edges, ∀ n, HasSmallSpan (columnOps o) n
      ((indices e).map (fun i j => registryEntry o u ends d vertices wires env localFactor
        (mergePorts (rootedSide route e) (lhs e i) (rhs e j)))) → rk e ≤ n) :
    product (fun e => (max 1 (rk e))^(len e)) edges ≤
      product (fun w => (d w)^(rootedPathCost route len edges (ends w).1 (ends w).2)) wires := by
  apply rooted_integer_network_lower l s bz m route ends d len rk vertices wires edges hn env
    (fun e v i t => localFactor v (lhs e i v) t)
    (fun e v j t => localFactor v (rhs e j v) t) indices valid
  simpa only [registry_cut_entry] using minimal
#print axioms registry_rooted_integer_network_lower
end ArithmeticWeightedTree
