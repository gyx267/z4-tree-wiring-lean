import ArithmeticResidueNPrimePower
namespace ArithmeticWire

section
variable (m p : Nat)
local notation "Z" => Fin (m+1)
local notation "K" => Fin (p+1)

def reduceModN (a : Z) : K := Fin.ofNat' (p+1) a.val
def downIdeal (d : Nat) (x : Z) : K := Fin.ofNat' (p+1) (x.val/d)

private theorem divisor_good (d : Nat) (h0 : 0 < d) (hd : d*(p+1) ∣ m+1) :
    d * ((m+1)/d) = m+1 ∧ p+1 ∣ (m+1)/d := by
  have he : d ∣ m+1 := Nat.dvd_trans (Nat.dvd_mul_right _ _) hd
  have hq := (Nat.mul_comm _ _).trans (Nat.div_mul_cancel he)
  refine ⟨hq,Nat.dvd_of_mul_dvd_mul_left h0 ?_⟩
  rw [hq]
  exact hd

private theorem divide_reduce (d n : Nat) (h0 : 0 < d) (hd : d*(p+1) ∣ m+1) :
    (d*n)%(m+1) = d*(n%((m+1)/d)) ∧
    (d*n)%(m+1)/d%(p+1) = n%(p+1) := by
  obtain ⟨hq,hdq⟩ := divisor_good m p d h0 hd
  have h : (d*n)%(m+1) = d*(n%((m+1)/d)) := by
    conv => lhs; rw [← hq]
    exact Nat.mul_mod_mul_left d n _
  refine ⟨h,?_⟩
  rw [h,Nat.mul_div_cancel_left _ h0,Nat.mod_mod_of_dvd n hdq]

theorem downIdeal_zero (d : Nat) : downIdeal m p d (0 : Z) = 0 := by
  apply Fin.ext
  change (0/d)%(p+1) = 0
  simp

theorem downIdeal_add (d : Nat) (h0 : 0 < d) (hd : d*(p+1) ∣ m+1) (x y : Z)
    (hx : d ∣ x.val) (hy : d ∣ y.val) :
    d ∣ (x+y).val ∧
    downIdeal m p d (x+y) = downIdeal m p d x + downIdeal m p d y := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  have key : (x+y).val = (d*(a+b))%(m+1) := by
    rw [Fin.val_add,ha,hb,Nat.mul_add]
  refine ⟨⟨_, key.trans (divide_reduce m p d (a+b) h0 hd).1⟩,Fin.ext ?_⟩
  change (x+y).val/d%(p+1) = (x.val/d%(p+1) + y.val/d%(p+1))%(p+1)
  rw [key,(divide_reduce m p d (a+b) h0 hd).2,ha,hb,
    Nat.mul_div_cancel_left _ h0,Nat.mul_div_cancel_left _ h0,Nat.add_mod]

theorem downIdeal_mul (d : Nat) (h0 : 0 < d) (hd : d*(p+1) ∣ m+1) (a x : Z)
    (hx : d ∣ x.val) :
    d ∣ (a*x).val ∧ downIdeal m p d (a*x) = reduceModN m p a * downIdeal m p d x := by
  obtain ⟨b,hb⟩ := hx
  have key : (a*x).val = (d*(a.val*b))%(m+1) := by rw [Fin.val_mul,hb]; ac_rfl
  refine ⟨⟨_,key.trans (divide_reduce m p d (a.val*b) h0 hd).1⟩,Fin.ext ?_⟩
  change (a*x).val/d%(p+1) = (a.val%(p+1) * (x.val/d%(p+1)))%(p+1)
  rw [key,(divide_reduce m p d (a.val*b) h0 hd).2,hb,Nat.mul_div_cancel_left _ h0,Nat.mul_mod]

theorem downIdeal_neg (d : Nat) (h0 : 0 < d) (hd : d*(p+1) ∣ m+1) (x : Z)
    (hx : d ∣ x.val) :
    d ∣ (0-x).val ∧ downIdeal m p d (0-x) = 0-downIdeal m p d x := by
  obtain ⟨Q,hdQ⟩ := divisor_good m p d h0 hd
  obtain ⟨u,hu⟩ := hx
  let q := (m+1)/d
  have hq : d*q = m+1 := Q
  have key : (0-x).val = (d*(q-u))%(m+1) := by
    simp only [Fin.coe_sub,Fin.val_zero,Nat.add_zero,hu,Nat.mul_sub_left_distrib,hq]
  have hgood : d ∣ (0-x).val := ⟨_,key.trans (divide_reduce m p d (q-u) h0 hd).1⟩
  have hgoodx : d ∣ x.val := ⟨u,hu⟩
  refine ⟨hgood,?_⟩
  have hsum := (downIdeal_add m p d h0 hd x (0-x) hgoodx hgood).2
  have hcancel : x+(0-x) = 0 := (residueNLaws m).addNeg x
  rw [hcancel,downIdeal_zero] at hsum
  let a := downIdeal m p d x
  let b := downIdeal m p d (0-x)
  change b = 0-a
  have hneg : a+(0-a) = 0 := (residueNLaws p).addNeg a
  calc
    b = 0+b := (Fin.zero_add b).symm
    _ = (0-a+a)+b := by
      have hc : (0-a)+a = a+(0-a) := (residueNCutScalar p).addComm (0-a) a
      rw [hc,hneg]
    _ = (0-a)+(a+b) := (residueNCutScalar p).addAssoc _ _ _
    _ = 0-a := by
      change 0 = a+b at hsum
      rw [← hsum,Fin.add_zero]

theorem downIdeal_surjective (d : Nat) (h0 : 0 < d) (hd : d*(p+1) ∣ m+1) (y : K) :
    ∃ x : Z, d ∣ x.val ∧ downIdeal m p d x = y := by
  have hb := Nat.le_of_dvd (Nat.zero_lt_succ m) hd
  have hlt := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left y.isLt h0) hb
  let x : Z := ⟨d*y.val,hlt⟩
  refine ⟨x,⟨y.val,rfl⟩,Fin.ext ?_⟩
  change d*y.val/d%(p+1) = y.val
  rw [Nat.mul_div_cancel_left _ h0,Nat.mod_eq_of_lt y.isLt]

end

def allResidueVectors (p : Nat) : (n : Nat) → List (Vec (Fin (p+1)) n)
  | 0 => [()]
  | n+1 => (List.ofFn (fun a : Fin (p+1) => a)).flatMap
      (fun a => (allResidueVectors p n).map (fun w => (a,w)))

private theorem sum_constant_length {A : Type} (ls : List A) (c : Nat) :
    (ls.map (fun _ => c)).sum = ls.length*c := by
  induction ls with
  | nil => simp
  | cons a ls ih => simp [ih,Nat.succ_mul,Nat.add_comm]

theorem allResidueVectors_length (p n : Nat) : (allResidueVectors p n).length = (p+1)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [allResidueVectors,List.length_flatMap]
    simp only [List.length_map,ih,sum_constant_length,List.length_ofFn,Nat.pow_succ]
    exact Nat.mul_comm _ _

theorem allResidueVectors_complete (p n : Nat) (w : Vec (Fin (p+1)) n) :
    w ∈ allResidueVectors p n := by
  induction n with
  | zero => cases w; simp [allResidueVectors]
  | succ n ih =>
    rcases w with ⟨a,w⟩
    exact List.mem_flatMap.mpr ⟨a,List.mem_ofFn.mpr ⟨a,rfl⟩,
      List.mem_map.mpr ⟨w,ih w,rfl⟩⟩

theorem allResidueVectors_nodup (p n : Nat) : (allResidueVectors p n).Nodup := by
  induction n with
  | zero => simp [allResidueVectors]
  | succ n ih =>
    unfold allResidueVectors List.Nodup
    refine List.pairwise_flatMap.mpr ⟨?_,?_⟩
    · intro a ha
      rw [List.pairwise_map]
      apply List.Pairwise.imp _ ih
      intro x y hne he
      exact hne (congrArg Prod.snd he)
    · apply List.Pairwise.imp (R := fun a b : Fin (p+1) => a ≠ b)
      · intro a b ne x hx y hy eq
        obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
        obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
        exact ne (congrArg Prod.fst eq)
      · apply List.pairwise_iff_getElem.mpr
        intro i j hi hj hlt he
        rw [List.getElem_ofFn,List.getElem_ofFn] at he
        have hv := congrArg Fin.val he
        change i=j at hv
        omega

theorem residueN_full_span_generator_lower (p r : Nat) (hp : 1 < p+1)
    (gs : List (Vec (Fin (p+1)) r)) (full : ∀ x, Span (vecOps (residueNOps p) r) gs x) :
    r ≤ gs.length := by
  let candidates := (allResidueVectors p gs.length).map (evaluateCoefficients (vecOps (residueNOps p) r) gs)
  letI : DecidableEq (Vec (Fin (p+1)) r) :=
    fun x y => Classical.propDecidable (x=y)
  have len := arith_nodup_subset_length (allResidueVectors p r) candidates
    (allResidueVectors_nodup p r) (by
      intro x _
      obtain ⟨c,hc⟩ := span_element_has_coefficients (residueNVectorModule p r) (full x)
      exact List.mem_map.mpr ⟨c,allResidueVectors_complete p _ c,hc⟩)
  change (allResidueVectors p r).length ≤ ((allResidueVectors p gs.length).map _).length at len
  rw [List.length_map,allResidueVectors_length,allResidueVectors_length] at len
  exact Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge len (Nat.pow_lt_pow_of_lt hp h))

section
variable (m p : Nat)
local notation "Z" => Fin (m+1)
local notation "K" => Fin (p+1)
local notation "oo" => (residueNOps m)
local notation "ko" => (residueNOps p)

def diagGoodN (d : Z → Nat) : (n : Nat) → List Z → Vec Z n → Prop
  | 0, _, _ => True
  | _+1, [], _ => True
  | n+1, c::cs, x => d c ∣ x.1.val ∧ diagGoodN d n cs x.2

def diagProjectionN (d : Z → Nat) : (n : Nat) → (cs : List Z) → Vec Z n → Vec K cs.length
  | 0, cs, _ => (vecOps ko cs.length).zero
  | _+1, [], _ => ()
  | n+1, c::cs, x => (downIdeal m p (d c) x.1, diagProjectionN d n cs x.2)

theorem diagTransportN (d : Z → Nat) (n : Nat) (cs : List Z)
    (hb : ∀ c ∈ cs, 0 < d c ∧ d c*(p+1) ∣ m+1) :
    let u := vecOps oo n
    let v := vecOps ko cs.length
    let G := diagGoodN m d n cs
    let B := diagProjectionN m p d n cs
    (G u.zero ∧ B u.zero = v.zero) ∧
    (∀ x y, G x → G y → G (u.add x y) ∧ B (u.add x y) = v.add (B x) (B y)) ∧
    (∀ x, G x → G (u.neg x) ∧ B (u.neg x) = v.neg (B x)) ∧
    (∀ a x, G x → G (u.smul a x) ∧ B (u.smul a x) = v.smul (reduceModN m p a) (B x)) := by
  induction n generalizing cs with
  | zero =>
    have l := vecLaws (residueNLaws p) cs.length
    exact ⟨⟨trivial,rfl⟩,fun _ _ _ _ => ⟨trivial,l.zadd.symm⟩,
      fun _ _ => ⟨trivial,l.zneg.symm⟩,fun _ _ _ => ⟨trivial,(l.zsmul _).symm⟩⟩
  | succ n ih =>
    cases cs with
    | nil => exact ⟨⟨trivial,rfl⟩,fun _ _ _ _ => ⟨trivial,rfl⟩,
        fun _ _ => ⟨trivial,rfl⟩,fun _ _ _ => ⟨trivial,rfl⟩⟩
    | cons c cs =>
      obtain ⟨⟨gz,bz⟩,aa,gg,ss⟩ := ih cs (fun a ha => hb a (List.mem_cons_of_mem _ ha))
      obtain ⟨h0,hd⟩ := hb c (by simp)
      refine ⟨⟨⟨Nat.dvd_zero _,gz⟩,pair_congr (downIdeal_zero m p _) bz⟩,?_,?_,?_⟩
      · intro x y hx hy
        have h1 := downIdeal_add m p (d c) h0 hd x.1 y.1 hx.1 hy.1
        have h2 := aa x.2 y.2 hx.2 hy.2
        exact ⟨⟨h1.1,h2.1⟩,pair_congr h1.2 h2.2⟩
      · intro x hx
        have h1 := downIdeal_neg m p (d c) h0 hd x.1 hx.1
        have h2 := gg x.2 hx.2
        exact ⟨⟨h1.1,h2.1⟩,pair_congr h1.2 h2.2⟩
      · intro a x hx
        have h1 := downIdeal_mul m p (d c) h0 hd a x.1 hx.1
        have h2 := ss a x.2 hx.2
        exact ⟨⟨h1.1,h2.1⟩,pair_congr h1.2 h2.2⟩

theorem diagProjectionN_preserves_span (d : Z → Nat) (n : Nat) (cs : List Z)
    (hb : ∀ c ∈ cs, 0 < d c ∧ d c*(p+1) ∣ m+1)
    (gs : List (Vec Z n)) (hg : ∀ x ∈ gs, diagGoodN m d n cs x)
    {z : Vec Z n} (hz : Span (vecOps oo n) gs z) :
    diagGoodN m d n cs z ∧ Span (vecOps ko cs.length)
      (gs.map (diagProjectionN m p d n cs)) (diagProjectionN m p d n cs z) := by
  obtain ⟨⟨gz,bz⟩,ha,hn,hs⟩ := diagTransportN m p d n cs hb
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
    exact ⟨g,by rw [e]; exact .smul (reduceModN m p a) x.2⟩

end
end ArithmeticWire
