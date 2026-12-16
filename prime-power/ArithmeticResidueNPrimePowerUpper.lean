import ArithmeticResidueNDiagonalRank
namespace ArithmeticWire

section
variable (m p : Nat)
local notation "Z" => Fin (m+1)
local notation "K" => Fin (p+1)
local notation "oo" => (residueNOps m)
local notation "ko" => (residueNOps p)

private theorem dgZero (d : Z → Nat) (n : Nat) (cs : List Z) :
    diagGoodN m d n cs (vecOps oo n).zero := by
  induction n generalizing cs with
  | zero => trivial
  | succ n ih =>
    cases cs with
    | nil => trivial
    | cons a cs => exact ⟨Nat.dvd_zero _,ih cs⟩

theorem diagGeneratorsGoodN (d : Z → Nat) (n : Nat) (cs : List Z)
    (hd : ∀ c ∈ cs, d c ∣ c.val) :
    ∀ x ∈ residueNDiagonalRows m n cs, diagGoodN m d n cs x := by
  induction n generalizing cs with
  | zero => intro x hx; exact True.intro
  | succ n ih =>
    cases cs with
    | nil => intro x hx; exact True.intro
    | cons c cs =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | ht
      · exact ⟨hd c (by simp),dgZero m d n cs⟩
      · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ht
        exact ⟨Nat.dvd_zero _,ih cs (fun b hb => hd b (List.mem_cons_of_mem _ hb)) y hy⟩

theorem diagProjectionSurjectiveN (d : Z → Nat) (n : Nat) (cs : List Z)
    (ln : cs.length ≤ n)
    (hb : ∀ c ∈ cs, 0 < d c ∧ d c*(p+1) ∣ m+1 ∧
      ∀ x : Z, Span oo [c] x ↔ d c ∣ x.val) :
    ∀ b : Vec K cs.length, ∃ z, Span (vecOps oo n) (residueNDiagonalRows m n cs) z ∧
      diagProjectionN m p d n cs z = b := by
  induction n generalizing cs with
  | zero =>
    have H : cs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero ln)
    subst cs
    intro b
    cases b
    exact ⟨(),.zero,rfl⟩
  | succ n ih =>
    cases cs with
    | nil => intro b; cases b; exact ⟨(vecOps oo (n+1)).zero,.zero,rfl⟩
    | cons c cs =>
      intro b
      rcases b with ⟨a,w⟩
      have ln' : cs.length ≤ n := Nat.le_of_succ_le_succ ln
      obtain ⟨y,hy,he⟩ := ih cs ln' (fun d hd => hb d (List.mem_cons_of_mem _ hd)) w
      let v := vecOps oo n
      let u := vecOps oo (n+1)
      let gs := residueNDiagonalRows m (n+1) (c::cs)
      have lifted : Span u gs ((residueNOps m).zero,y) := by
        apply lift_zero (residueNLaws m)
        · intro x hx
          exact .gen (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,hx,rfl⟩))
        · exact hy
      obtain ⟨h0,hd,hspan⟩ := hb c (by simp)
      obtain ⟨t,ht,hproj⟩ := downIdeal_surjective m p (d c) h0 hd a
      obtain ⟨v0,hv⟩ := singleton_multiple (residueNCyclicLaws m) ((hspan t).mpr ht)
      have pivot : Span u gs (c,v.zero) := .gen (by change (c,v.zero) ∈ (c,v.zero) :: _; simp)
      have scaled := Span.smul v0 pivot
      change Span u gs (((residueNOps m).smul v0 c),v.smul v0 v.zero) at scaled
      rw [← hv,(residueNVectorModule m n).scaleZero] at scaled
      have joined := Span.add scaled lifted
      change Span u gs ((residueNOps m).add t (residueNOps m).zero,v.add v.zero y) at joined
      rw [(residueNModules m).rightZero,(residueNVectorModule m n).leftZero] at joined
      exact ⟨(t,y),joined,pair_congr hproj he⟩

theorem residueN_diagonal_rank_of_common_ideal_quotient (hp : 1 < p+1)
    (hex : ∀ c : Z, c ≠ 0 → ∃ d : Nat, 0 < d ∧ d*(p+1) ∣ m+1 ∧
      ∀ x : Z, Span oo [c] x ↔ d ∣ x.val) : ResidueNDiagonalRank m := by
  classical
  let d := fun c : Z => if h : c ≠ 0 then Classical.choose (hex c h) else 1
  have prop (c : Z) (h : c ≠ 0) :
      0 < d c ∧ d c*(p+1) ∣ m+1 ∧ ∀ x : Z, Span oo [c] x ↔ d c ∣ x.val := by
    simpa only [d,dif_pos h] using Classical.choose_spec (hex c h)
  intro n cs ln nn r
  have hb : ∀ c ∈ cs, 0 < d c ∧ d c*(p+1) ∣ m+1 :=
    fun c hc => ⟨(prop c (nn c hc)).1,(prop c (nn c hc)).2.1⟩
  have hd : ∀ c ∈ cs, d c ∣ c.val :=
    fun c hc => ((prop c (nn c hc)).2.2 c).mp (.gen (by simp))
  constructor
  · rintro ⟨gs,hg,he⟩
    have gg : ∀ x ∈ gs, diagGoodN m d n cs x := by
      intro x hx
      exact (diagProjectionN_preserves_span m p d n cs hb _ (diagGeneratorsGoodN m d n cs hd)
        ((he x).mpr (.gen hx))).1
    have full : ∀ b, Span (vecOps ko cs.length) (gs.map (diagProjectionN m p d n cs)) b := by
      intro b
      obtain ⟨z,hz,rfl⟩ := diagProjectionSurjectiveN m p d n cs ln (fun c hc => prop c (nn c hc)) b
      exact (diagProjectionN_preserves_span m p d n cs hb gs gg ((he z).mp hz)).2
    have h := residueN_full_span_generator_lower p cs.length hp _ full
    rw [List.length_map] at h
    exact Nat.le_trans h hg
  · intro hr
    have hl : ∀ (n : Nat) (cs : List Z), cs.length ≤ n →
      (residueNDiagonalRows m n cs).length = cs.length := by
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
          simp [residueNDiagonalRows,ih cs hh]
    exact ⟨_,(hl n cs ln).symm ▸ hr, fun _ => Iff.rfl⟩

end

theorem residueN_primePower_diagonal_rank (m p r : Nat) (hp : PrimeByDivisors (p+1))
    (hq : m+1 = (p+1)^r) : ResidueNDiagonalRank m := by
  apply residueN_diagonal_rank_of_common_ideal_quotient m p hp.1
  intro c hc
  obtain ⟨d,hpos,hlt,hd,ideal⟩ := residueN_positive_span_integer_ideal m c hc
  refine ⟨d,hpos,?_,ideal⟩
  rw [hq] at hd hlt ⊢
  obtain ⟨s,hle,hs⟩ := powerDivisorIsPower hp r d hd
  have hslt : s < r := by
    apply Nat.lt_of_le_of_ne hle
    intro he
    rw [he] at hs
    omega
  rw [hs,← Nat.pow_succ]
  exact Nat.pow_dvd_pow _ hslt

theorem residueN_primePower_optimal_free_split (m p r : Nat) (hp : PrimeByDivisors (p+1))
    (hq : m+1 = (p+1)^r) : ArithmeticAssembly.Recursive.ResidueNFreeSplit m :=
  residueN_optimal_free_split m (residueN_primePower_chain m (p+1) r hp hq)
    (residueN_primePower_diagonal_rank m p r hp hq)

#print axioms residueN_primePower_diagonal_rank
#print axioms residueN_primePower_optimal_free_split
end ArithmeticWire
