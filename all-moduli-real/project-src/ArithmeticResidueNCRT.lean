import ArithmeticResidueNRationalOptimum

namespace ArithmeticWire

abbrev Rep (n : Nat) := Fin (n+1)
def red (m a : Nat) (z : Rep m) : Rep a := Fin.ofNat' (a+1) z.val

theorem reduce_zero (m a : Nat) : red m a 0 = 0 := by
  apply Fin.ext
  change 0%(a+1)=0
  simp

theorem reduce_one (m a : Nat) (h : a+1 ∣ m+1) : red m a 1 = 1 := by
  apply Fin.ext
  change (1%(m+1))%(a+1) = 1%(a+1)
  exact Nat.mod_mod_of_dvd 1 h

theorem reduce_add (m a : Nat) (h : a+1 ∣ m+1) (x y : Rep m) :
    red m a (x+y) = red m a x + red m a y := by
  apply Fin.ext
  simp only [red, Fin.val_ofNat', Fin.val_add, Nat.mod_mod_of_dvd _ h, ← Nat.add_mod]

theorem reduce_mul (m a : Nat) (h : a+1 ∣ m+1) (x y : Rep m) :
    red m a (x*y) = red m a x * red m a y := by
  apply Fin.ext
  simp only [red, Fin.val_ofNat', Fin.val_mul, Nat.mod_mod_of_dvd _ h, ← Nat.mul_mod]

theorem reduce_neg (m a : Nat) (h : a+1 ∣ m+1) (x : Rep m) :
    red m a (0-x) = 0-red m a x := by
  have hc : red m a x + red m a (0-x) = 0 := by
    have hr : x+(0-x)=0 := (residueNLaws m).addNeg x
    rw [← reduce_add m a h,hr,reduce_zero]
  let b := red m a x
  let c := red m a (0-x)
  have hn : b+(0-b)=0 := (residueNLaws a).addNeg b
  change c=0-b
  calc
    c = 0+c := (Fin.zero_add _).symm
    _ = (0-b+b)+c := by
      have hm0 : (0-b)+b = b+(0-b) := (residueNCutScalar a).addComm (0-b) b
      rw [hm0,hn]
    _ = (0-b)+(b+c) := (residueNCutScalar a).addAssoc _ _ _
    _ = 0-b := by
      change b+c=0 at hc
      rw [hc,Fin.add_zero]

theorem common_divisor_product {a b c : Nat} (g : a.gcd b = 1)
    (ha : a ∣ c) (hb : b ∣ c) : a*b ∣ c := by
  obtain ⟨k,hk⟩ := ha
  have hd : b ∣ b.gcd a * k := Nat.dvd_gcd_mul_iff_dvd_mul.mpr (hk ▸ hb)
  rw [Nat.gcd_comm b a,g,Nat.one_mul] at hd
  obtain ⟨v,hv⟩ := hd
  exact ⟨v,by rw [hk,hv,Nat.mul_assoc]⟩

private theorem dvd_difference_of_mod_eq {a b q : Nat} (le : a ≤ b) (h : a%q = b%q) :
    q ∣ b-a := by
  have ha := Nat.mod_add_div a q
  have hb := Nat.mod_add_div b q
  refine ⟨b/q-a/q,?_⟩
  rw [Nat.mul_sub_left_distrib]
  omega

theorem crt_injective (m a b : Nat) (hm : m+1=(a+1)*(b+1))
    (g : (a+1).gcd (b+1)=1) :
    ∀ {x y : Rep m}, red m a x = red m a y → red m b x = red m b y → x=y := by
  intro x y ha hb
  apply Fin.ext
  have h1 := congrArg Fin.val ha
  have h2 := congrArg Fin.val hb
  change x.val%(a+1)=y.val%(a+1) at h1
  change x.val%(b+1)=y.val%(b+1) at h2
  let prove := fun {s t : Nat} (hs : s < m+1) (ht : t < m+1) (hle : s ≤ t)
      (h1 : s%(a+1)=t%(a+1)) (h2 : s%(b+1)=t%(b+1)) => by
        have hd : m+1 ∣ t-s := hm.symm ▸ common_divisor_product g
          (dvd_difference_of_mod_eq hle h1) (dvd_difference_of_mod_eq hle h2)
        have hlt : t-s < m+1 := by omega
        have hv : t-s=0 := by
          have hh := Nat.mod_eq_zero_of_dvd hd
          rwa [Nat.mod_eq_of_lt hlt] at hh
        exact Nat.le_antisymm hle (by omega)
  rcases Nat.le_total x.val y.val with hh | hh
  · exact prove x.isLt y.isLt hh h1 h2
  · exact (prove y.isLt x.isLt hh h1.symm h2.symm).symm

private theorem unit_of_gcd (a y : Nat) (g : (a+1).gcd y=1) :
    ∃ v : Rep a, v * Fin.ofNat' (a+1) y = 1 := by
  by_cases zero : a=0
  · subst a
    apply Exists.intro 0
    apply Fin.ext
    have h := (0 * Fin.ofNat' 1 y).isLt
    have h' := (1 : Fin 1).isLt
    omega
  have az : Fin.ofNat' (a+1) y ≠ (0 : Rep a) := by
    intro h
    have hh := congrArg Fin.val h
    change y%(a+1)=0 at hh
    rw [(Nat.gcd_eq_left_iff_dvd).mpr (Nat.dvd_of_mod_eq_zero hh)] at g
    omega
  obtain ⟨d,_,_,hd,hspan⟩ := residueN_positive_span_integer_ideal a _ az
  have hy := (hspan (Fin.ofNat' (a+1) y)).mp (.gen (by simp))
  change d ∣ y%(a+1) at hy
  have hh := Nat.mod_add_div y (a+1)
  have hdy : d∣y := hh ▸ Nat.dvd_add hy (Nat.dvd_mul_right_of_dvd hd _)
  have h1 := Nat.dvd_gcd hd hdy
  rw [g] at h1
  have he := Nat.dvd_one.mp h1
  obtain ⟨v,hv⟩ := singleton_multiple (residueNCyclicLaws a) ((hspan 1).mpr (by rw [he]; exact Nat.one_dvd _))
  exact ⟨v,hv.symm⟩

noncomputable def crtLeftIdempotent (m a b : Nat) (g : (a+1).gcd (b+1)=1) : Rep m :=
  Fin.ofNat' (m+1) (Classical.choose (unit_of_gcd a (b+1) g)).val *
  Fin.ofNat' (m+1) (b+1)

theorem reduce_cast (m a : Nat) (h : a+1 ∣ m+1) (x : Nat) :
    red m a (Fin.ofNat' (m+1) x) = Fin.ofNat' (a+1) x := by
  apply Fin.ext
  exact Nat.mod_mod_of_dvd x h

theorem crt_left_idempotent (m a b : Nat) (hm : m+1=(a+1)*(b+1))
    (g : (a+1).gcd (b+1)=1) :
    red m a (crtLeftIdempotent m a b g) = 1 ∧ red m b (crtLeftIdempotent m a b g) = 0 := by
  have ha : a+1∣m+1 := hm.symm ▸ Nat.dvd_mul_right _ _
  have hb : b+1∣m+1 := hm.symm ▸ Nat.dvd_mul_left _ _
  unfold crtLeftIdempotent
  constructor
  · rw [reduce_mul m a ha, reduce_cast m a ha,reduce_cast m a ha]
    rw [show Fin.ofNat' (a+1) (Classical.choose (unit_of_gcd a (b+1) g)).val =
        Classical.choose (unit_of_gcd a (b+1) g) from Fin.ext (Nat.mod_eq_of_lt (Fin.isLt _))]
    exact Classical.choose_spec (unit_of_gcd a (b+1) g)
  · rw [reduce_mul m b hb,reduce_cast m b hb,reduce_cast m b hb]
    have ht : Fin.ofNat' (b+1) (b+1) = 0 := Fin.ext (Nat.mod_self _)
    rw [ht,Fin.mul_zero]

noncomputable def crtJoin (m a b : Nat) (g : (a+1).gcd (b+1)=1) (x : Rep a) (y : Rep b) : Rep m :=
  crtLeftIdempotent m a b g * Fin.ofNat' (m+1) x.val +
    crtLeftIdempotent m b a (by rwa [Nat.gcd_comm]) * Fin.ofNat' (m+1) y.val

theorem crt_join_correct (m a b : Nat) (hm : m+1=(a+1)*(b+1))
    (g : (a+1).gcd (b+1)=1) (x : Rep a) (y : Rep b) :
    red m a (crtJoin m a b g x y) = x ∧ red m b (crtJoin m a b g x y) = y := by
  have ha : a+1∣m+1 := hm.symm ▸ Nat.dvd_mul_right _ _
  have hb : b+1∣m+1 := hm.symm ▸ Nat.dvd_mul_left _ _
  have hm' : m+1=(b+1)*(a+1) := hm.trans (Nat.mul_comm _ _)
  have g' : (b+1).gcd (a+1)=1 := (Nat.gcd_comm _ _).trans g
  have l := crt_left_idempotent m a b hm g
  have r := crt_left_idempotent m b a hm' g'
  unfold crtJoin
  constructor
  · rw [reduce_add m a ha,reduce_mul m a ha,reduce_mul m a ha,l.1,r.2,
      reduce_cast m a ha,Fin.zero_mul,Fin.add_zero,Fin.one_mul]
    exact Fin.ext (Nat.mod_eq_of_lt x.isLt)
  · rw [reduce_add m b hb,reduce_mul m b hb,reduce_mul m b hb,l.2,r.1,
      Fin.zero_mul,Fin.zero_add,Fin.one_mul,reduce_cast m b hb]
    exact Fin.ext (Nat.mod_eq_of_lt y.isLt)

#print axioms crt_join_correct
#print axioms crt_injective
end ArithmeticWire
