import ArithmeticResidueNCRT
namespace ArithmeticWire

section
variable (m a : Nat)

def redVec : (n : Nat) → Vec (Rep m) n → Vec (Rep a) n
  | 0, _ => ()
  | n+1, z => (red m a z.1,redVec n z.2)

theorem redVec_zero (n : Nat) :
    redVec m a n (vecOps (residueNOps m) n).zero = (vecOps (residueNOps a) n).zero := by
  induction n with
  | zero => rfl
  | succ n ih => exact pair_congr (reduce_zero m a) ih

theorem redVec_add (h : a+1 ∣ m+1) (n : Nat) (x y : Vec (Rep m) n) :
    redVec m a n ((vecOps (residueNOps m) n).add x y) =
      (vecOps (residueNOps a) n).add (redVec m a n x) (redVec m a n y) := by
  induction n with
  | zero => rfl
  | succ n ih => exact pair_congr (reduce_add m a h x.1 y.1) (ih x.2 y.2)

theorem redVec_neg (h : a+1 ∣ m+1) (n : Nat) (x : Vec (Rep m) n) :
    redVec m a n ((vecOps (residueNOps m) n).neg x) =
      (vecOps (residueNOps a) n).neg (redVec m a n x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact pair_congr (reduce_neg m a h x.1) (ih x.2)

theorem redVec_smul (h : a+1 ∣ m+1) (n : Nat) (c : Rep m) (x : Vec (Rep m) n) :
    redVec m a n ((vecOps (residueNOps m) n).smul c x) =
      (vecOps (residueNOps a) n).smul (red m a c) (redVec m a n x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact pair_congr (reduce_mul m a h c x.1) (ih x.2)

theorem redVec_span_forward (h : a+1 ∣ m+1) (n : Nat) {xs : List (Vec (Rep m) n)}
    {x : Vec (Rep m) n} (hx : Span (vecOps (residueNOps m) n) xs x) :
    Span (vecOps (residueNOps a) n) (xs.map (redVec m a n)) (redVec m a n x) := by
  exact span_image_forward ⟨redVec_zero m a n,redVec_add m a h n,redVec_neg m a h n,
    fun c => ⟨red m a c,redVec_smul m a h n c⟩,
    fun c => ⟨Fin.ofNat' (m+1) c.val,fun z => by
      rw [redVec_smul m a h,reduce_cast m a h]
      exact congrArg (fun t => (vecOps (residueNOps a) n).smul t (redVec m a n z))
        (Fin.ext (Nat.mod_eq_of_lt c.isLt))⟩⟩ hx

theorem redVec_span_lift (h : a+1∣m+1) (n : Nat) (xs : List (Vec (Rep m) n))
    {x : Vec (Rep a) n} (hx : Span (vecOps (residueNOps a) n) (xs.map (redVec m a n)) x) :
    ∃ x' : Vec (Rep m) n, Span (vecOps (residueNOps m) n) xs x' ∧ redVec m a n x'=x := by
  induction hx with
  | zero => exact ⟨_,.zero,redVec_zero m a n⟩
  | gen h =>
    obtain ⟨x,hx,he⟩ := List.mem_map.mp h
    exact ⟨x,.gen hx,he⟩
  | add _ _ h1 h2 =>
    obtain ⟨x,hx,he⟩ := h1
    obtain ⟨y,hy,hf⟩ := h2
    refine ⟨_,.add hx hy,?_⟩
    rw [redVec_add m a h,he,hf]
  | neg _ h1 =>
    obtain ⟨x,hx,he⟩ := h1
    exact ⟨_,.neg hx,(redVec_neg m a h n x).trans (congrArg _ he)⟩
  | smul c _ h1 =>
    obtain ⟨x,hx,he⟩ := h1
    let d := Fin.ofNat' (m+1) c.val
    have hd : red m a d = c := (reduce_cast m a h c.val).trans (Fin.ext (Nat.mod_eq_of_lt c.isLt))
    refine ⟨_,.smul d hx,?_⟩
    rw [redVec_smul m a h,hd,he]

/-- Local span equivalence transports along any reduction. -/
theorem redVec_span_equiv (h : a+1∣m+1) (n : Nat) (xs ys : List (Vec (Rep m) n))
    (hS : ∀ x, Span (vecOps (residueNOps m) n) xs x ↔ Span (vecOps (residueNOps m) n) ys x) :
    ∀ x, Span (vecOps (residueNOps a) n) (xs.map (redVec m a n)) x ↔
      Span (vecOps (residueNOps a) n) (ys.map (redVec m a n)) x := by
    intro x
    constructor
    · intro tx
      obtain ⟨z,hz,rfl⟩ := redVec_span_lift m a h n xs tx
      exact redVec_span_forward m a h n ((hS z).mp hz)
    · intro ty
      obtain ⟨z,hz,rfl⟩ := redVec_span_lift m a h n ys ty
      exact redVec_span_forward m a h n ((hS z).mpr hz)
end

section
variable (m a b : Nat)
local notation "U" => (residueNOps m)
local notation "A" => (residueNOps a)
local notation "B" => (residueNOps b)

noncomputable def joinVec (g : (a+1).gcd (b+1)=1) :
    (n : Nat) → Vec (Rep a) n → Vec (Rep b) n → Vec (Rep m) n
  | 0, _, _ => ()
  | n+1, x, y => (crtJoin m a b g x.1 y.1,joinVec g n x.2 y.2)

theorem joinVec_correct (g : (a+1).gcd (b+1)=1) (hm : m+1=(a+1)*(b+1))
    (n : Nat) (x : Vec (Rep a) n) (y : Vec (Rep b) n) :
    redVec m a n (joinVec m a b g n x y)=x ∧ redVec m b n (joinVec m a b g n x y)=y := by
  induction n with
  | zero => cases x; cases y; exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨h1,h2⟩ := crt_join_correct m a b hm g x.1 y.1
    obtain ⟨t1,t2⟩ := ih x.2 y.2
    exact ⟨pair_congr h1 t1,pair_congr h2 t2⟩

theorem crt_vec_inj (g : (a+1).gcd (b+1)=1) (hm : m+1=(a+1)*(b+1))
    (n : Nat) (x y : Vec (Rep m) n)
    (ha : redVec m a n x = redVec m a n y) (hb : redVec m b n x = redVec m b n y) :
    x=y := by
  induction n with
  | zero => cases x; cases y; rfl
  | succ n ih =>
    exact pair_congr (crt_injective m a b hm g (congrArg Prod.fst ha) (congrArg Prod.fst hb))
      (ih x.2 y.2 (congrArg Prod.snd ha) (congrArg Prod.snd hb))

theorem crt_span_iff (g : (a+1).gcd (b+1)=1) (hm : m+1=(a+1)*(b+1))
    (n : Nat) (xs : List (Vec (Rep m) n)) (x : Vec (Rep m) n) :
    Span (vecOps U n) xs x ↔
    Span (vecOps A n) (xs.map (redVec m a n)) (redVec m a n x) ∧
    Span (vecOps B n) (xs.map (redVec m b n)) (redVec m b n x) := by
  have ha : a+1∣m+1 := hm.symm ▸ Nat.dvd_mul_right _ _
  have hb : b+1∣m+1 := hm.symm ▸ Nat.dvd_mul_left _ _
  constructor
  · intro h
    exact ⟨redVec_span_forward m a ha n h,redVec_span_forward m b hb n h⟩
  · rintro ⟨sa,sb⟩
    obtain ⟨z,hz,ez⟩ := redVec_span_lift m a ha n xs sa
    obtain ⟨w,hw,ew⟩ := redVec_span_lift m b hb n xs sb
    let e := crtJoin m a b g 1 0
    let f := crtJoin m a b g 0 1
    have he := crt_join_correct m a b hm g 1 0
    have hf := crt_join_correct m a b hm g 0 1
    let vo := vecOps U n
    let y := vo.add (vo.smul e z) (vo.smul f w)
    have ha' : redVec m a n y=redVec m a n x := by
      unfold y vo
      rw [redVec_add m a ha,redVec_smul m a ha,redVec_smul m a ha]
      change (vecOps A n).add ((vecOps A n).smul (red m a (crtJoin m a b g 1 0)) _) _
        = _
      have hf' : red m a f = 0 := hf.1
      have vz : (vecOps (residueNOps a) n).smul 0 (redVec m a n w) =
          (vecOps (residueNOps a) n).zero := (residueNVectorModule a n).zeroScale _
      rw [he.1,hf',residueNScaleUnit,vz,
        (residueNVectorModule a n).rightZero,ez]
    have hb' : redVec m b n y=redVec m b n x := by
      unfold y vo
      rw [redVec_add m b hb,redVec_smul m b hb,redVec_smul m b hb]
      have he' : red m b e = 0 := he.2
      have hf' : red m b f = 1 := hf.2
      have vz : (vecOps (residueNOps b) n).smul 0 (redVec m b n z) =
          (vecOps (residueNOps b) n).zero := (residueNVectorModule b n).zeroScale _
      rw [he',hf',vz,residueNScaleUnit,
        (residueNVectorModule b n).leftZero,ew]
    exact (crt_vec_inj m a b g hm n y x ha' hb') ▸ Span.add (.smul e hz) (.smul f hw)

end
#print axioms crt_span_iff
end ArithmeticWire
