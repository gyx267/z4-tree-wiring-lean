import TriangleSeparation

/-! Balanced subdivisions of a triangle. Each of the three internally
disjoint paths has n positive-width bonds. Internal sites are arbitrary
matrices with a single physical state. -/
noncomputable section
open scoped BigOperators
namespace TriangleGap.Cycle

variable {K : Type*} [CommSemiring K]
abbrev Mat (K : Type*) (a b : ℕ) := Matrix (Fin a) (Fin b) K
abbrev Site (K : Type*) (a b : ℕ) := Fin 4 → Fin a → Fin b → K

/-- Route n a b p M: n bonds, outer widths a,b, product p and
transfer matrix M after summing the internal labels. -/
inductive Route : (n a b p : ℕ) → Mat K a b → Prop
  | edge {a : ℕ} (ha : 0 < a) : Route 1 a a a 1
  | step {n a b c p : ℕ} (ha : 0 < a) (X : Mat K a b) {Y : Mat K b c}
      (tail : Route n b c p Y) : Route (n+1) a c (a*p) (X*Y)

variable {n a b c p q r a' b' c' : ℕ}

theorem route_factor {M : Mat K a b} (h : Route n a b p M) :
    ∃ (s : ℕ) (L : Mat K a s) (R : Mat K s b), 0 < s ∧ s^n ≤ p ∧ L*R = M := by
  induction h with
  | @edge a ha => exact ⟨a,1,1,ha,by simp,Matrix.one_mul _⟩
  | @step n a b c p ha X Y _ ih =>
    obtain ⟨s,L,R,hs,hp,he⟩ := ih
    rcases le_total a s with h | h
    · refine ⟨a,1,X*Y,ha,?_,Matrix.one_mul _⟩
      rw [pow_succ', Nat.mul_comm a p, Nat.mul_comm a (a^n)]
      exact Nat.mul_le_mul_right a ((Nat.pow_le_pow_left h n).trans hp)
    · refine ⟨s,X*L,R,hs,?_,by rw [Matrix.mul_assoc,he]⟩
      rw [pow_succ']
      exact Nat.mul_le_mul h hp

theorem straight (hn : 0 < n) (ha : 0 < a) :
    Route n a a (a^n) (1 : Mat K a a) := by
  induction n with
  | zero => exact False.elim ((Nat.lt_irrefl 0) hn)
  | succ n ih =>
    cases n with
    | zero => simpa using (Route.edge (K := K) ha)
    | succ n =>
      have h := Route.step ha (1 : Mat K a a) (ih (Nat.succ_pos _))
      rw [Matrix.one_mul, ← pow_succ'] at h
      exact h

noncomputable def value (A : Site K a b) (B : Site K a' c) (C : Site K b' c')
    (M : Mat K a a') (N : Mat K b b') (P : Mat K c c') (x y z : Fin 4) :=
  ∑ i, ∑ j, ∑ u, ∑ k, ∑ v, ∑ w,
    A x i j * B y u k * C z v w * M i u * N j v * P k w

theorem identity_value (A : Site K a b) (B : Site K a c) (C : Site K b c) :
    value A B C 1 1 1 = contract A B C := by
  funext x y z
  simp [value,contract,Matrix.one_apply,mul_ite]

theorem distribute {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    (f : I → K) (g : J → K) (h : L → K) :
    (∑ i, f i) * (∑ j, g j) * (∑ k, h k) =
    ∑ i, ∑ j, ∑ k, f i * g j * h k := by
  rw [Finset.sum_mul_sum]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem compress {s t l : ℕ}
    (A : Site K a b) (B : Site K a' c) (C : Site K b' c')
    (L : Mat K a s) (R : Mat K s a') (D : Mat K b t)
    (E : Mat K t b') (F : Mat K c l) (G : Mat K l c') :
    ∃ (U : Site K s t) (V : Site K s l) (W : Site K t l),
      contract U V W = value A B C (L*R) (D*E) (F*G) := by
  let U : Site K s t := fun x α β => ∑ i, ∑ j, A x i j * L i α * D j β
  let V : Site K s l := fun y α γ => ∑ u, ∑ k, B y u k * R α u * F k γ
  let W : Site K t l := fun z β γ => ∑ v, ∑ w, C z v w * E β v * G γ w
  refine ⟨U,V,W,?_⟩
  funext x y z
  let H := fun i j u k v w α β γ =>
    A x i j * L i α * D j β * (B y u k * R α u * F k γ) * (C z v w * E β v * G γ w)
  let J := fun (p : Fin a × Fin b × Fin a' × Fin c × Fin b' × Fin c')
      (q : Fin s × Fin t × Fin l) =>
    H p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 q.1 q.2.1 q.2.2
  calc
    _ = ∑ q, ∑ p, J p q := by
      simp only [contract,J,H,Fintype.sum_prod_type]
      iterate 3
        apply Finset.sum_congr rfl
        intro _ _
      rename_i α _ β _ γ _
      simpa only [U,V,W,Fintype.sum_prod_type] using
        (distribute
          (fun p : Fin a × Fin b => A x p.1 p.2 * L p.1 α * D p.2 β)
          (fun p : Fin a' × Fin c => B y p.1 p.2 * R α p.1 * F p.2 γ)
          (fun p : Fin b' × Fin c' => C z p.1 p.2 * E β p.1 * G γ p.2))
    _ = ∑ p, ∑ q, J p q := Finset.sum_comm
    _ = _ := by
      simp only [value,Matrix.mul_apply,Fintype.sum_prod_type,J,H]
      iterate 6
        apply Finset.sum_congr rfl
        intro _ _
      rw [mul_assoc _ _ (∑ _, _), mul_assoc _ _ ((∑ _, _) * (∑ _, _)),
        ← mul_assoc (∑ _, _) (∑ _, _) (∑ _, _),distribute]
      simp only [Finset.mul_sum]
      iterate 3
        apply Finset.sum_congr rfl
        intro _ _
      ac_rfl


variable {i j k d : ℕ} {T : Fin 4 → Fin 4 → Fin 4 → K}

/-- The three paths are AB, AC, BC, with i, j, k bonds respectively. -/
noncomputable def Realizes (i j k : ℕ) (T : Fin 4 → Fin 4 → Fin 4 → K) (d : ℕ) : Prop :=
  ∃ (a b c a' b' c' p q r : ℕ) (A : Site K a b) (B : Site K a' c)
    (C : Site K b' c') (M : Mat K a a') (N : Mat K b b') (P : Mat K c c'),
    Route i a a' p M ∧ Route j b b' q N ∧ Route k c c' r P ∧
    value A B C M N P = T ∧ p*q*r = d

noncomputable def Best (i j k : ℕ) (T : Fin 4 → Fin 4 → Fin 4 → K) (d : ℕ) : Prop :=
  Realizes i j k T d ∧ ∀ p, Realizes i j k T p → d ≤ p

theorem reduce (h : Realizes i j k T d) :
    ∃ (s t l : ℕ) (U : Site K s t) (V : Site K s l) (W : Site K t l),
      0 < s ∧ 0 < t ∧ 0 < l ∧ contract U V W = T ∧ s^i*t^j*l^k ≤ d := by
  obtain ⟨_,_,_,_,_,_,_,_,_,A,B,C,_,_,_,hm,hn,hp,rfl,rfl⟩ := h
  obtain ⟨s,L,R,hs,h1,rfl⟩ := route_factor hm
  obtain ⟨t,D,E,ht,h2,rfl⟩ := route_factor hn
  obtain ⟨l,F,G,hl,h3,rfl⟩ := route_factor hp
  obtain ⟨U,V,W,eq⟩ := compress A B C L R D E F G
  exact ⟨s,t,l,U,V,W,hs,ht,hl,eq,Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3⟩

theorem extend_paths (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (A : Site K a b) (B : Site K a c) (C : Site K b c) (h : contract A B C = T) :
    Realizes i j k T (a^i*b^j*c^k) :=
  ⟨a,b,c,a,b,c,_,_,_,A,B,C,1,1,1,straight hi ha,straight hj hb,straight hk hc,
    (identity_value A B C).trans h,rfl⟩

theorem balanced (hn : 0 < n) (h : ProductOptimum T d) : Best n n n T (d^n) := by
  constructor
  · obtain ⟨a,b,c,A,B,C,ha,hb,hc,rfl,ht⟩ := h.1
    rw [Nat.mul_pow,Nat.mul_pow]
    exact extend_paths hn hn hn ha hb hc A B C (by funext x y z; exact ht x y z)
  · intro p hp
    obtain ⟨s,t,l,U,V,W,_,_,_,he,hd⟩ := reduce hp
    have lo := Nat.pow_le_pow_left (h.2 U V W (by intro x y z; rw [he])) n
    rw [Nat.mul_pow,Nat.mul_pow] at lo
    exact lo.trans hd

theorem star (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (T : Fin 4 → Fin 4 → Fin 4 → K) : Realizes i j k T (4^(i+j)) := by
  let D : Site K 4 1 := fun y u _ => if y = u then 1 else 0
  have he : contract T D D = T := by
    funext x y z
    simp [contract,D,mul_ite]
  simpa only [one_pow,mul_one,pow_add] using
    (extend_paths hi hj hk (by decide : 0 < 4) (by decide : 0 < 4)
      (by decide : 0 < 1) T D D he)

theorem long_bound (h : i+j ≤ k) (hc : 0 < c) (u : 4 ≤ a*c) (v : 4 ≤ b*c) :
    4^(i+j) ≤ a^i*b^j*c^k := by
  calc
    _ = 4^i * 4^j := pow_add _ _ _
    _ ≤ (a*c)^i * (b*c)^j := Nat.mul_le_mul (Nat.pow_le_pow_left u _) (Nat.pow_le_pow_left v _)
    _ = a^i*b^j*c^(i+j) := by rw [pow_add,mul_pow,mul_pow]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hc h)

theorem copy_bound (hi : i ≤ k) (hj : j ≤ k)
    (hc : 0 < c) (u : 4 ≤ a*c) (v : 4 ≤ b*c) (w : 16 ≤ a*b*c) :
    4^(i+j) ≤ a^i*b^j*c^k := by
  let m := min i j
  have h1 : m ≤ i := min_le_left _ _
  have h2 : m ≤ j := min_le_right _ _
  have h3 : m+(i-m)+(j-m) ≤ k := by unfold m; omega
  calc
    _ = 16^m * 4^(i-m) * 4^(j-m) := by
      rw [show i+j = 2*m+(i-m)+(j-m) by omega, pow_add,pow_add,pow_mul]
      rfl
    _ ≤ (a*b*c)^m * (a*c)^(i-m) * (b*c)^(j-m) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left w _) (Nat.pow_le_pow_left u _))
        (Nat.pow_le_pow_left v _)
    _ = a^i*b^j*c^(m+(i-m)+(j-m)) := by
      have ei : a^i = a^m * a^(i-m) := by rw [← pow_add,Nat.add_sub_of_le h1]
      have ej : b^j = b^m * b^(j-m) := by rw [← pow_add,Nat.add_sub_of_le h2]
      rw [ei,ej,pow_add,pow_add]
      simp only [mul_pow]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hc h3)

theorem short_bound (hi : i ≤ k) (hj : j ≤ k) (hk : k ≤ i+j)
    (u : 4 ≤ a*c) (v : 4 ≤ b*c) (w : 8 ≤ a*b*c) :
    2^(i+j+k) ≤ a^i*b^j*c^k := by
  let m := i+j-k
  have h1 : m+(k-j) = i := by unfold m; omega
  have h2 : m+(k-i) = j := by unfold m; omega
  have h3 : m+(k-j)+(k-i) = k := by omega
  calc
    _ = 8^m * 4^(k-j) * 4^(k-i) := by
      rw [show i+j+k = 3*m+2*(k-j)+2*(k-i) by omega, pow_add,pow_add,pow_mul,pow_mul,pow_mul]
      rfl
    _ ≤ (a*b*c)^m * (a*c)^(k-j) * (b*c)^(k-i) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left w _) (Nat.pow_le_pow_left u _))
        (Nat.pow_le_pow_left v _)
    _ = _ := by
      have ei : a^i = a^m * a^(k-j) := by rw [← pow_add,h1]
      have ej : b^j = b^m * b^(k-i) := by rw [← pow_add,h2]
      have ek : c^k = c^m * c^(k-j) * c^(k-i) := by rw [← pow_add,← pow_add,h3]
      rw [ei,ej,ek]
      simp only [mul_pow]
      ac_rfl


variable (R : Type*) [CommRing R] [Nontrivial R]

theorem copy_best (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (ik : i ≤ k) (jk : j ≤ k) :
    Best i j k (diagonal R) (4^(i+j)) := by
  refine ⟨star hi hj hk _,?_⟩
  intro p hp
  obtain ⟨s,t,l,U,V,W,_,_,hl,he,hd⟩ := reduce hp
  have h : ∀ x y z, contract U V W x y z = diagonal R x y z := by rw [he]; intros; rfl
  obtain ⟨_,u,v⟩ := diagonal_cut_bounds U V W h
  exact (copy_bound ik jk hl u v ((diagonal_optimum R).2 U V W h)).trans hd

theorem epr_best (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (ik : i ≤ k) (jk : j ≤ k) :
    Best i j k (epr R) (2^(i+j+min k (i+j))) := by
  constructor
  · rcases le_total k (i+j) with h | h
    · rw [min_eq_left h,pow_add,pow_add]
      exact extend_paths hi hj hk (by decide : 0 < 2) (by decide : 0 < 2)
        (by decide : 0 < 2) _ _ _ (by funext x y z; exact epr_witness R x y z)
    · rw [min_eq_right h,← two_mul,pow_mul]
      exact star hi hj hk _
  · intro p hp
    obtain ⟨s,t,l,U,V,W,_,_,hl,he,hd⟩ := reduce hp
    have h : ∀ x y z, contract U V W x y z = epr R x y z := by rw [he]; intros; rfl
    have u := cutB_of_identity U V W colB₁ colB₂ (fun x t => (h _ _ _).trans (epr_minorB R x t))
    have v := cutC_of_identity U V W colC₁ colC₂ (fun x t => (h _ _ _).trans (epr_minorC R x t))
    rcases le_total k (i+j) with hh | hh
    · rw [min_eq_left hh]
      exact (short_bound ik jk hh u v (epr_lower U V W h)).trans hd
    · rw [min_eq_right hh,← two_mul,pow_mul]
      exact (long_bound hh hl u v).trans hd

theorem sharp_threshold (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (ik : i ≤ k) (jk : j ≤ k) :
    cutsFour (epr R) ∧ cutsFour (diagonal R) ∧
    Best i j k (epr R) (2^(i+j+min k (i+j))) ∧ Best i j k (diagonal R) (4^(i+j)) ∧
    (2^(i+j+min k (i+j)) < (4:ℕ)^(i+j) ↔ k < i+j) := by
  refine ⟨epr_cuts R,diagonal_cuts R,epr_best R hi hj hk ik jk,copy_best R hi hj hk ik jk,?_⟩
  rw [show (4:ℕ) = 2^2 by decide, ← pow_mul,Nat.pow_lt_pow_iff_right (by decide : 1 < 2)]
  omega

theorem no_rank_formula (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (ik : i ≤ k) (jk : j ≤ k) (hshort : k < i+j) :
    ¬ ∃ f : ℕ → ℕ → ℕ → ℕ, ∀ S : Fin 4 → Fin 4 → Fin 4 → R,
      Best i j k S (f (flatA S).rank (flatB S).rank (flatC S).rank) := by
  rintro ⟨f,h⟩
  obtain ⟨⟨ea,eb,ec⟩,⟨da,db,dc⟩,e,g,gap⟩ := sharp_threshold R hi hj hk ik jk
  have he := h (epr R)
  have hg := h (diagonal R)
  rw [ea,eb,ec] at he
  rw [da,db,dc] at hg
  exact (not_le_of_gt (gap.mpr hshort)) ((g.2 _ hg.1).trans (he.2 _ e.1))

end TriangleGap.Cycle
