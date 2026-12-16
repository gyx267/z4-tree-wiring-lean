import ArithmeticResidueNChainUpper
namespace ArithmeticWire
section
variable (m : Nat)
local notation "Z" => Fin (m+1)
local notation "oo" => residueNOps m

private theorem leastOfWitness (P : Nat → Prop) (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → x ≤ y := by
  classical
  obtain ⟨x,hx⟩ := h
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases s : ∃ y < x, P y
    · obtain ⟨y,hy,hp⟩ := s
      exact ih y hy hp
    · exact ⟨x,hx,fun y hp => Nat.le_of_not_gt (fun hn => s ⟨y,hn,hp⟩)⟩

theorem residueNCyclicLaws : CyclicLaws oo where
  unit := fun a => ⟨1,(Fin.one_mul a).symm⟩
  zero := fun a => ⟨0,(Fin.zero_mul a).symm⟩
  add := fun a c d => ⟨c+d,((residueNCutScalar m).distribL c d a).symm⟩
  neg := fun a c => ⟨0-c,((residueNCutScalar m).negMul c a).symm⟩
  mul := fun a c d => ⟨c*d,(Fin.mul_assoc c d a).symm⟩

private theorem span_multiples {a b : Z} :
    Span oo [a] b ↔ ∃ t : Z, t*a = b := by
  constructor
  · intro h
    obtain ⟨t,ht⟩ := singleton_multiple (residueNCyclicLaws m) h
    exact ⟨t,ht.symm⟩
  · rintro ⟨t,rfl⟩
    exact .smul t (.gen (by simp))

theorem residueN_positive_span_integer_ideal (a : Z) (ha : a ≠ 0) :
    ∃ d : Nat, 0 < d ∧ d < m+1 ∧ d ∣ m+1 ∧
      ∀ b : Z, Span oo [a] b ↔ d ∣ b.val := by
  let P := fun k => ∃ b : Z, b.val = k ∧ 0 < b.val ∧ Span oo [a] b
  have haPos : 0 < a.val := by
    apply Nat.pos_of_ne_zero
    exact fun h => ha (Fin.ext h)
  obtain ⟨d,⟨c,hcd,hcPos,hc⟩,hdmin⟩ :=
    leastOfWitness P ⟨a.val,a,rfl,haPos,.gen (by simp)⟩
  have hp : 0 < d := hcd ▸ hcPos
  have hlt : d < m+1 := hcd ▸ c.isLt
  have hdvd : d ∣ m+1 := by
    apply Nat.dvd_of_mod_eq_zero
    by_cases h0 : (m+1) % d = 0
    · exact h0
    let q0 := (m+1)/d
    have hqr := Nat.mod_add_div (m+1) d
    have hmul : q0 * d < m+1 := by
      have ht : q0 * d = d * ((m+1)/d) := Nat.mul_comm _ _
      omega
    let q : Z := ⟨q0,Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hp) hmul⟩
    have hv : (q*c).val = q0*d := by
      rw [Fin.val_mul,hcd]
      exact Nat.mod_eq_of_lt hmul
    have hn : (0-q*c : Z).val = (m+1) % d := by
      rw [Fin.coe_sub, Fin.val_zero, hv]
      simpa only [Nat.add_zero] using (show (m+1-q0*d) % (m+1) = (m+1) % d from by
        have ht : q0*d = d*((m+1)/d) := Nat.mul_comm _ _
        have h1 : m+1-q0*d = (m+1)%d := by omega
        rw [h1, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ hp) hlt)])
    have hr : Span oo [a] (0-q*c) := .neg (.smul q hc)
    have hh := hdmin _ ⟨0-q*c,rfl,by omega,hr⟩
    have hlow := Nat.mod_lt (m+1) hp
    omega
  refine ⟨d,hp,hlt,hdvd,?_⟩
  intro b
  let q : Z := ⟨b.val/d,Nat.lt_of_le_of_lt (Nat.div_le_self _ _) b.isLt⟩
  have hprod : q.val*d ≤ b.val := Nat.div_mul_le_self _ _
  have hv : (q*c).val = q.val*d := by
    rw [Fin.val_mul,hcd,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hprod b.isLt)]
  have hq : q*c ≤ b := show (q*c).val ≤ b.val from hv.symm ▸ hprod
  constructor
  · intro hb
    apply Nat.dvd_of_mod_eq_zero
    have hr : (b-q*c).val = b.val % d := by
      rw [Fin.coe_sub_iff_le.mpr hq,hv]
      have hh := Nat.mod_add_div b.val d
      change b.val-(b.val/d)*d = b.val%d
      rw [Nat.mul_comm (b.val/d) d]
      omega
    have hspan : Span oo [a] (b-q*c) := by
      have he : (residueNOps m).add b ((residueNOps m).neg ((residueNOps m).smul q c)) = b-q*c := by
        apply Fin.ext
        change (b + (0-q*c)).val = (b-q*c).val
        simp only [Fin.val_add,Fin.coe_sub,Fin.val_zero,Nat.add_zero,Nat.add_mod_mod]
        rw [Nat.add_comm b.val]
      rw [← he]
      exact .add hb (.neg (.smul q hc))
    by_cases hr0 : b.val%d = 0
    · exact hr0
    have hh := hdmin _ ⟨b-q*c,rfl,by omega,hspan⟩
    have hlow := Nat.mod_lt b.val hp
    omega
  · intro hb
    have he : q*c = b := by
      apply Fin.ext
      rw [hv]
      change (b.val/d)*d = b.val
      exact Nat.div_mul_cancel hb
    exact he ▸ Span.smul q hc

end

def PrimeByDivisors (p : Nat) : Prop := 1 < p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

theorem powerDivisorIsPower {p : Nat} (hp : PrimeByDivisors p) (r d : Nat) (hd : d ∣ p^r) :
    ∃ s ≤ r, d = p^s := by
  induction r generalizing d with
  | zero =>
    have h : d ∣ 1 := hd
    exact ⟨0,Nat.le_refl _,Nat.dvd_one.mp h⟩
  | succ r ih =>
    rw [Nat.pow_succ] at hd
    obtain ⟨d1,d2,hd1,hd2,hd⟩ := Nat.dvd_mul.mp hd
    obtain ⟨s,hs,he⟩ := ih d1 hd1
    rcases hp.2 d2 hd2 with h | h
    · exact ⟨s, Nat.le_trans hs (Nat.le_succ _), by simpa [h,he] using hd.symm⟩
    · exact ⟨s+1, Nat.succ_le_succ hs, by simpa [h,he,Nat.pow_succ] using hd.symm⟩

theorem residueN_primePower_chain (m p r : Nat) (hp : PrimeByDivisors p)
    (hq : m+1 = p^r) : ResidueNChain m := by
  intro a b
  by_cases ha : a = 0
  · exact Or.inr ⟨0,(Fin.zero_mul b).trans ha.symm⟩
  by_cases hb : b = 0
  · exact Or.inl ⟨0,(Fin.zero_mul a).trans hb.symm⟩
  obtain ⟨da, _, _, hda, ega⟩ := residueN_positive_span_integer_ideal m a ha
  obtain ⟨db, _, _, hdb, egb⟩ := residueN_positive_span_integer_ideal m b hb
  rw [hq] at hda hdb
  obtain ⟨sa,_,hea⟩ := powerDivisorIsPower hp r da hda
  obtain ⟨sb,_,heb⟩ := powerDivisorIsPower hp r db hdb
  rcases Nat.le_total sa sb with le | le
  · apply Or.inl
    apply (span_multiples m).mp
    apply (ega b).mpr
    apply Nat.dvd_trans _ ((egb b).mp (.gen (by simp)))
    rw [hea,heb]
    exact Nat.pow_dvd_pow p le
  · apply Or.inr
    apply (span_multiples m).mp
    apply (egb a).mpr
    apply Nat.dvd_trans _ ((ega a).mp (.gen (by simp)))
    rw [hea,heb]
    exact Nat.pow_dvd_pow p le

#print axioms residueN_positive_span_integer_ideal
#print axioms residueN_primePower_chain
end ArithmeticWire
