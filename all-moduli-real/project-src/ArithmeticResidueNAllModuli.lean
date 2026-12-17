import ArithmeticResidueNCRTFront

namespace ArithmeticWire

private theorem leastWitnessNat (P : Nat → Prop) (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → x ≤ y := by
  classical
  obtain ⟨x,hx⟩ := h
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases s : ∃ y < x, P y
    · obtain ⟨y,hy,hp⟩ := s
      exact ih y hy hp
    · exact ⟨x,hx,fun y hp => Nat.le_of_not_gt (fun hn => s ⟨y,hn,hp⟩)⟩

theorem has_primeByDivisor {n : Nat} (hn : 1<n) :
    ∃ p, PrimeByDivisors p ∧ p∣n := by
  obtain ⟨p,⟨hp,hd⟩,hmin⟩ := leastWitnessNat (fun k => 1<k ∧ k∣n)
    ⟨n,hn,Nat.dvd_refl _⟩
  refine ⟨p,⟨hp,?_⟩,hd⟩
  intro d hd'
  by_cases h : d=1
  · exact Or.inl h
  · right
    have dp := Nat.le_of_dvd (show 0<p by omega) hd'
    have dz : 0<d := by
      apply Nat.pos_of_ne_zero
      intro e
      subst d
      simp at hd'
      omega
    exact Nat.le_antisymm dp (hmin d ⟨by omega,Nat.dvd_trans hd' hd⟩)

theorem factor_out_power (p : Nat) (hp : 1<p) (n : Nat) (hn : 0<n) :
    ∃ e k, 0<k ∧ n=p^e*k ∧ ¬p∣k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hd : p∣n
    · obtain ⟨k,he⟩ := hd
      have kp : 0<k := by
        apply Nat.pos_of_ne_zero
        intro ez
        subst k
        simp at he
        omega
      have kl : k<n := by
        rw [he]
        have hh := Nat.mul_lt_mul_of_pos_right hp kp
        rwa [Nat.one_mul] at hh
      obtain ⟨e,q,hq,hk,hnd⟩ := ih k kl kp
      refine ⟨e+1,q,hq,?_ ,hnd⟩
      rw [he,hk,Nat.pow_succ]
      ac_rfl
    · exact ⟨0,n,hn,by simp,hd⟩

theorem primePower_coprime_remainder (p r k : Nat) (hp : PrimeByDivisors p) (h : ¬p∣k) :
    (p^r).gcd k = 1 := by
  let d := (p^r).gcd k
  obtain ⟨s,_,hs⟩ := powerDivisorIsPower hp r d (Nat.gcd_dvd_left _ _)
  cases s with
  | zero => exact hs
  | succ s =>
    have h1 : p∣d := by
      rw [hs,Nat.pow_succ]
      exact Nat.dvd_mul_left _ _
    exact False.elim (h (Nat.dvd_trans h1 (Nat.gcd_dvd_right _ _)))

private theorem vecOne_unique (n : Nat) (x : Vec (Rep 0) n) :
    x = (vecOps (residueNOps 0) n).zero := by
  induction n with
  | zero => cases x; rfl
  | succ n ih =>
    have hx := x.1.isLt
    exact pair_congr (Fin.ext (show x.1.val=0 by omega)) (ih x.2)

theorem residueN_frontCompression_one : ResidueNFrontCompression 0 := by
  intro n xs
  let p : Preserves (vecOps (residueNOps 0) n) (vecOps (residueNOps 0) n) id :=
    ⟨rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl⟩
  refine ⟨0,Nat.zero_le _,id,id,p,p,fun _ => rfl,fun _ => rfl,?_,?_⟩
  · intro x _
    change resizeVec 0 0 n (resizeVec 0 n 0 x)=x
    have hz := vecOne_unique n x
    cases n with
    | zero => exact hz.symm
    | succ n => exact hz.symm
  · intro k
    refine ⟨fun _ => Nat.zero_le k,fun _ => ⟨[],Nat.zero_le k,fun x => ?_⟩⟩
    rw [vecOne_unique n x]
    exact ⟨fun _ => .zero,fun _ => .zero⟩

theorem residueN_frontCompression_all (m : Nat) : ResidueNFrontCompression m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    cases m with
    | zero => exact residueN_frontCompression_one
    | succ mm =>
      let N := (mm+1)+1
      have hn : 1<N := by dsimp [N]; omega
      obtain ⟨p,hp,hpd⟩ := has_primeByDivisor hn
      obtain ⟨r,k,hk,he,hr⟩ := factor_out_power p hp.1 N (by omega)
      have hrp : 0<r := by
        apply Nat.pos_of_ne_zero
        intro h
        subst r
        simp only [Nat.pow_zero,Nat.one_mul] at he
        exact hr (he ▸ hpd)
      have hP : 1<p^r := by
        have h1 := Nat.pow_lt_pow_of_lt hp.1 hrp
        simpa using h1
      have hkN : k<N := by
        rw [he]
        have hh := Nat.mul_lt_mul_of_pos_right hP hk
        rwa [Nat.one_mul] at hh
      cases p with
      | zero => exact False.elim (by have := hp.1; omega)
      | succ pp =>
        cases k with
        | zero => exact False.elim (by omega)
        | succ kk =>
          let a := (pp+1)^r-1
          have haa : a+1=(pp+1)^r := by dsimp [a]; omega
          have hmul : (mm+1)+1=(a+1)*(kk+1) := by rw [haa]; exact he
          have g : (a+1).gcd (kk+1)=1 := by
            rw [haa]
            exact primePower_coprime_remainder _ _ _ hp hr
          have hfa := residueN_primePower_frontCompression a pp r hp haa
          have hfb := ih kk (by dsimp [N] at hkN; omega)
          exact residueN_frontCompression_crt (mm+1) a kk g hmul hfa hfb

theorem residueN_freeSplit_all (m : Nat) : ArithmeticAssembly.Recursive.ResidueNFreeSplit m :=
  freeSplit_of_frontCompression m (residueN_frontCompression_all m)

#print axioms residueN_freeSplit_all
end ArithmeticWire
