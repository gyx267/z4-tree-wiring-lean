import Std
namespace ArithmeticAssembly

structure Ops (R : Type) where
  zero : R
  add : R → R → R
  mul : R → R → R

structure Laws {R : Type} (o : Ops R) : Prop where
  zero_add : ∀ x, o.add o.zero x = x
  add_zero : ∀ x, o.add x o.zero = x
  add_assoc : ∀ x y z, o.add (o.add x y) z = o.add x (o.add y z)
  add_comm : ∀ x y, o.add x y = o.add y x
  mul_zero : ∀ x, o.mul x o.zero = o.zero
  zero_mul : ∀ x, o.mul o.zero x = o.zero
  left_distrib : ∀ x y z, o.mul x (o.add y z) = o.add (o.mul x y) (o.mul x z)
  right_distrib : ∀ x y z, o.mul (o.add x y) z = o.add (o.mul x z) (o.mul y z)
  mul_assoc : ∀ x y z, o.mul (o.mul x y) z = o.mul x (o.mul y z)

def sum {R : Type} (o : Ops R) : (n : Nat) → (Fin n → R) → R
  | 0, _ => o.zero
  | n+1, f => o.add (sum o n (fun i => f i.castSucc)) (f (Fin.last n))

theorem sum_add {R : Type} {o : Ops R} (h : Laws o) (n : Nat) (f g : Fin n → R) :
    sum o n (fun i => o.add (f i) (g i)) = o.add (sum o n f) (sum o n g) := by
  induction n with
  | zero => exact (h.zero_add o.zero).symm
  | succ n ih =>
    simp only [sum, ih]
    rw [h.add_assoc, h.add_assoc]
    congr 1
    rw [← h.add_assoc, h.add_comm (sum o n (fun i => g i.castSucc)), h.add_assoc]

theorem sum_zero {R : Type} {o : Ops R} (h : Laws o) (n : Nat) :
    sum o n (fun _ => o.zero) = o.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum, ih, h.zero_add]

theorem sum_swap {R : Type} {o : Ops R} (h : Laws o) (n m : Nat) (f : Fin n → Fin m → R) :
    sum o n (fun i => sum o m (f i)) = sum o m (fun j => sum o n (fun i => f i j)) := by
  induction n with
  | zero => exact (sum_zero h m).symm
  | succ n ih =>
    simp only [sum]
    rw [ih]
    rw [sum_add h]

theorem mul_sum {R : Type} {o : Ops R} (h : Laws o) (n : Nat) (a : R) (f : Fin n → R) :
    o.mul a (sum o n f) = sum o n (fun i => o.mul a (f i)) := by
  induction n with
  | zero => exact h.mul_zero a
  | succ n ih => simp only [sum, h.left_distrib, ih]

theorem sum_mul {R : Type} {o : Ops R} (h : Laws o) (n : Nat) (f : Fin n → R) (a : R) :
    o.mul (sum o n f) a = sum o n (fun i => o.mul (f i) a) := by
  induction n with
  | zero => exact h.zero_mul a
  | succ n ih => simp only [sum, h.right_distrib, ih]

abbrev Mat (R : Type) (n m : Nat) := Fin n → Fin m → R
abbrev Ten (R : Type) (n m k : Nat) := Fin n → Fin m → Fin k → R

def left {R : Type} (o : Ops R) {a p b c : Nat}
    (L : Mat R a p) (T : Ten R p b c) : Ten R a b c :=
  fun i j k => sum o p (fun x => o.mul (L i x) (T x j k))

def right {R : Type} (o : Ops R) {a b q c : Nat}
    (U : Mat R q c) (T : Ten R a b q) : Ten R a b c :=
  fun i j k => sum o q (fun y => o.mul (T i j y) (U y k))

theorem adjacent_contractions_commute {R : Type} {o : Ops R} (h : Laws o)
    {a p b q c : Nat} (L : Mat R a p) (U : Mat R q c) (T : Ten R p b q) :
    left o L (right o U T) = right o U (left o L T) := by
  funext i j k
  unfold left right
  simp only [mul_sum h, sum_mul h, h.mul_assoc]
  exact sum_swap h p q _

/-- The physical local arrays L, G, U realized by single bonds of sizes p and q;
    equality is entrywise to the wire contraction (sum over both indices). -/
theorem three_site_upper {R : Type} {o : Ops R} (h : Laws o)
    {a p b q c : Nat} (T : Ten R a b c)
    (L : Mat R a p) (P : Mat R p a) (U : Mat R q c) (Q : Mat R c q)
    (hL : left o L (left o P T) = T)
    (hR : right o U (right o Q T) = T) :
    ∃ G : Ten R p b q, left o L (right o U G) = T := by
  refine ⟨left o P (right o Q T), ?_⟩
  rw [← adjacent_contractions_commute h P U, hR, hL]

#print axioms three_site_upper
def matvec {R : Type} (o : Ops R) {n m : Nat}
    (M : Mat R n m) (x : Fin m → R) : Fin n → R :=
  fun i => sum o m (fun j => o.mul (M i j) (x j))

def vecmat {R : Type} (o : Ops R) {n m : Nat}
    (x : Fin n → R) (M : Mat R n m) : Fin m → R :=
  fun j => sum o n (fun i => o.mul (x i) (M i j))

/-- Left and right row-module embeddings each have a left inverse on
    coefficient vectors, and the corresponding original fibers lie in their
    images. Produce a single three-core network with those exact bond sizes.
    The root core is computed by applying the two retractions to T. -/
theorem three_site_from_split_images {R : Type} {o : Ops R} (h : Laws o)
    {a p b q c : Nat} (T : Ten R a b c)
    (L : Mat R a p) (P : Mat R p a) (U : Mat R q c) (Q : Mat R c q)
    (splitL : ∀ x, matvec o P (matvec o L x) = x)
    (splitR : ∀ x, vecmat o (vecmat o x U) Q = x)
    (imgL : ∀ j k, ∃ x, (fun i => T i j k) = matvec o L x)
    (imgR : ∀ i j, ∃ x, T i j = vecmat o x U) :
    ∃ G : Ten R p b q, left o L (right o U G) = T := by
  apply three_site_upper h T L P U Q
  · funext i j k
    obtain ⟨x,hx⟩ := imgL j k
    change matvec o L (matvec o P (fun i => T i j k)) i = T i j k
    have hc := congrFun hx i
    rw [hx, splitL x]
    exact hc.symm
  · funext i j k
    obtain ⟨x,hx⟩ := imgR i j
    change vecmat o (vecmat o (T i j) Q) U k = T i j k
    have hc := congrFun hx k
    rw [hx, splitR x]

#print axioms three_site_from_split_images
end ArithmeticAssembly

