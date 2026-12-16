import ArithmeticResidueNOneEdge
import ArithmeticResidueNConditionalUpper

namespace ArithmeticWire

/-- Total ideal divisibility of the scalar ring. In a finite chain ring this
holds, including for Z/p^a. -/
def ResidueNChain (m : Nat) : Prop :=
  ∀ a b : Fin (m+1), (∃ c, (residueNOps m).smul c a = b) ∨
    (∃ c, (residueNOps m).smul c b = a)

section
variable (m : Nat)
local notation "Z" => (Fin (m+1))
local notation "oo" => residueNOps m

theorem residueN_plus_shear_linear (n : Nat) (a : Vec Z n) :
    Preserves (vecOps oo (n+1)) (vecOps oo (n+1))
      (plusShear (vecOps oo n) a) := by
  let v := vecOps oo n
  have modlaws := (residueNVectorModule m) n
  constructor
  · apply pair_congr rfl
    change v.add (v.smul (residueNOps m).zero a) v.zero = v.zero
    rw [modlaws.zeroScale,modlaws.leftZero]
  · intro x y
    apply pair_congr rfl
    change v.add (v.smul ((residueNOps m).add x.1 y.1) a) (v.add x.2 y.2) =
      v.add (v.add (v.smul x.1 a) x.2) (v.add (v.smul y.1 a) y.2)
    rw [modlaws.addScale]
    exact shuffle_add modlaws _ _ _ _
  · intro x
    apply pair_congr rfl
    change v.add (v.smul ((residueNOps m).neg x.1) a) (v.neg x.2) =
      v.neg (v.add (v.smul x.1 a) x.2)
    rw [modlaws.negScale,modlaws.negAdd]
  · intro c x
    apply pair_congr rfl
    change v.add (v.smul ((residueNOps m).smul c x.1) a) (v.smul c x.2) =
      v.smul c (v.add (v.smul x.1 a) x.2)
    rw [modlaws.mulScale,modlaws.scaleAdd]

theorem residueN_minus_shear_linear (n : Nat) (a : Vec Z n) :
    Preserves (vecOps oo (n+1)) (vecOps oo (n+1))
      (minusShear (vecOps oo n) a) :=
  inverse_preserves ((residueN_plus_shear_linear m) n a)
    (shear_inverse_minus_plus (vecLaws (residueNLaws m) n) ((residueNVectorModule m) n) a)
    (shear_inverse_plus_minus (vecLaws (residueNLaws m) n) a)

theorem residueN_smith_first_pivot (n : Nat) (c : Z)
    (pTail : Vec Z n) (xs : List (Vec Z (n+1)))
    (pp : ∃ a, (vecOps oo n).smul c a = pTail)
    (firstDiv : ∀ x ∈ xs, ∃ b, (residueNOps m).smul b c = x.1) :
    ∃ (F G : Vec Z (n+1) → Vec Z (n+1)) (ys : List (Vec Z n)),
      Preserves (vecOps oo (n+1)) (vecOps oo (n+1)) F ∧
      Preserves (vecOps oo (n+1)) (vecOps oo (n+1)) G ∧
      (∀ x, G (F x) = x) ∧ (∀ x, F (G x) = x) ∧ ys.length = xs.length ∧
      F (c,pTail) = (c,(vecOps oo n).zero) ∧
      (∀ z,
        Span (vecOps oo (n+1)) (((c,pTail)::xs).map F) z ↔
          Span (vecOps oo (n+1))
            ((c,(vecOps oo n).zero) :: ys.map (fun x => ((residueNOps m).zero,x))) z) := by
  obtain ⟨a,hpa⟩ := pp
  let v := vecOps oo n
  let u := vecOps oo (n+1)
  let row : Vec Z (n+1) := (c,v.zero)
  let F := minusShear v a
  let G := plusShear v a
  let ys := xs.map fun x => (F x).2
  let orig := ((c,pTail)::xs).map F
  let target := row :: ys.map (fun x => ((residueNOps m).zero,x))
  have lv := vecLaws (residueNLaws m) n
  have mv := (residueNVectorModule m) n
  have lu := vecLaws (residueNLaws m) (n+1)
  have hp : F (c,pTail) = row := by
    apply pair_congr rfl
    change v.add pTail (v.neg (v.smul c a)) = v.zero
    rw [hpa,lv.addNeg]
  have headOrig : Span u orig row := by
    rw [← hp]
    apply Span.gen
    exact List.mem_map.mpr ⟨_,by simp,rfl⟩
  have headTarget : Span u target row := .gen (by simp [target])
  have subStep : ∀ (x : Vec Z (n+1)) (b : Z),
      (residueNOps m).smul b c = x.1 →
      u.add (F x) (u.neg (u.smul b row)) = ((residueNOps m).zero,(F x).2) := by
    intro x b hb
    apply pair_congr
    · change (residueNOps m).add x.1 ((residueNOps m).neg ((residueNOps m).smul b c)) = (residueNOps m).zero
      rw [hb,(residueNLaws m).addNeg]
    · change v.add (F x).2 (v.neg (v.smul b v.zero)) = (F x).2
      rw [mv.scaleZero,mv.negZero,mv.rightZero]
  refine ⟨F,G,ys,(residueN_minus_shear_linear m) n a,(residueN_plus_shear_linear m) n a,
    shear_inverse_plus_minus lv a,shear_inverse_minus_plus lv mv a,
    by simp [ys],hp,?_⟩
  change ∀ z, Span u orig z ↔ Span u target z
  intro z
  constructor
  · apply span_mono
    intro x hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
    rcases List.mem_cons.mp hq with he | ht
    · subst q; rw [hp]; exact headTarget
    · obtain ⟨b,hb⟩ := firstDiv q ht
      have res : Span u target ((residueNOps m).zero,(F q).2) := by
        apply Span.gen
        apply List.mem_cons_of_mem
        exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨q,ht,rfl⟩,rfl⟩
      rw [← subStep q b hb] at res
      have combined := Span.add (Span.smul b headTarget) res
      rw [lu.addSub] at combined
      exact combined
  · apply span_mono
    intro x hx
    rcases List.mem_cons.mp hx with he | ht
    · subst x; exact headOrig
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ht
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hw
      obtain ⟨b,hb⟩ := firstDiv q hq
      rw [← subStep q b hb]
      exact .add (.gen (List.mem_map.mpr ⟨q,List.mem_cons_of_mem _ hq,rfl⟩))
        (.neg (.smul b headOrig))



def residueNEntries : (n : Nat) → Vec Z n → List Z
  | 0, _ => []
  | n+1, x => x.1 :: residueNEntries n x.2

def residueNSwapTwo (n : Nat) (x : Vec Z (n+2)) : Vec Z (n+2) :=
  (x.2.1,(x.1,x.2.2))

theorem residueN_swap_linear (n : Nat) :
    Preserves (vecOps oo (n+2)) (vecOps oo (n+2))
      ((residueNSwapTwo m) n) :=
  ⟨rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl⟩

theorem residueN_swap_involutive (n : Nat) (x : Vec Z (n+2)) :
    (residueNSwapTwo m) n ((residueNSwapTwo m) n x) = x := by
  rcases x with ⟨a,b,w⟩
  rfl

def residueNOnTail (n : Nat) (f : Vec Z n → Vec Z n)
    (x : Vec Z (n+1)) : Vec Z (n+1) := (x.1,f x.2)

theorem residueN_on_tail_linear {n : Nat} {f : Vec Z n → Vec Z n}
    (p : Preserves (vecOps oo n) (vecOps oo n) f) :
    Preserves (vecOps oo (n+1)) (vecOps oo (n+1))
      ((residueNOnTail m) n f) :=
  ⟨pair_congr rfl p.zero,fun _ _ => pair_congr rfl (p.add _ _),
    fun _ => pair_congr rfl (p.neg _),fun _ _ => pair_congr rfl (p.smul _ _)⟩

theorem residueN_bring_entry_front (n : Nat) (p : Vec Z (n+1)) (c : Z)
    (hc : c ∈ (residueNEntries m) (n+1) p) :
    ∃ F G : Vec Z (n+1) → Vec Z (n+1),
      Preserves (vecOps oo (n+1)) (vecOps oo (n+1)) F ∧
      Preserves (vecOps oo (n+1)) (vecOps oo (n+1)) G ∧
      (∀ x, G (F x) = x) ∧ (∀ x, F (G x) = x) ∧ (F p).1 = c ∧
      (∀ x a, a ∈ (residueNEntries m) (n+1) (F x) ↔ a ∈ (residueNEntries m) (n+1) x) := by
  induction n with
  | zero =>
    change c ∈ p.1 :: [] at hc
    have hit : p.1 = c := (List.mem_singleton.mp hc).symm
    exact ⟨id,id,⟨rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl⟩,
      ⟨rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl⟩,fun _ => rfl,fun _ => rfl,hit,
      fun _ _ => Iff.rfl⟩
  | succ n ih =>
    rcases List.mem_cons.mp hc with he | ht
    · exact ⟨id,id,⟨rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl⟩,
        ⟨rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl⟩,fun _ => rfl,fun _ => rfl,he.symm,
        fun _ _ => Iff.rfl⟩
    · obtain ⟨f,g,pf,pg,left,right,hit,entries⟩ := ih p.2 ht
      let F := (residueNSwapTwo m) n ∘ (residueNOnTail m) (n+1) f
      let G := (residueNOnTail m) (n+1) g ∘ (residueNSwapTwo m) n
      refine ⟨F,G,preserves_comp ((residueN_on_tail_linear m) pf) ((residueN_swap_linear m) n),
        preserves_comp ((residueN_swap_linear m) n) ((residueN_on_tail_linear m) pg),?_,?_,hit,?_⟩
      · intro x
        change (residueNOnTail m) (n+1) g
          ((residueNSwapTwo m) n ((residueNSwapTwo m) n ((residueNOnTail m) (n+1) f x))) = x
        rw [residueN_swap_involutive]
        rcases x with ⟨a,w⟩
        exact pair_congr rfl (left w)
      · intro x
        change (residueNSwapTwo m) n ((residueNOnTail m) (n+1) f
          ((residueNOnTail m) (n+1) g ((residueNSwapTwo m) n x))) = x
        have hh : ∀ y, (residueNOnTail m) (n+1) f ((residueNOnTail m) (n+1) g y) = y := by
          rintro ⟨a,w⟩
          exact pair_congr rfl (right w)
        rw [hh,(residueN_swap_involutive m)]
      · intro x a
        change (a ∈ (f x.2).1 :: x.1 :: (residueNEntries m) n (f x.2).2) ↔
          (a ∈ x.1 :: (residueNEntries m) (n+1) x.2)
        simp only [List.mem_cons]
        have ee : (a = (f x.2).1 ∨ a ∈ (residueNEntries m) n (f x.2).2) ↔
            a ∈ (residueNEntries m) (n+1) x.2 :=
          (List.mem_cons).symm.trans (entries x.2 a)
        exact ⟨fun h => h.elim (fun h => Or.inr (ee.mp (Or.inl h)))
          (fun h => h.elim Or.inl (fun h => Or.inr (ee.mp (Or.inr h)))),
          fun h => h.elim (fun h => Or.inr (Or.inl h))
            (fun h => (ee.mpr h).elim Or.inl (fun h => Or.inr (Or.inr h)))⟩




theorem residueN_scalar_comm (x y : Z) : (residueNOps m).smul x y = (residueNOps m).smul y x := Fin.mul_comm x y

theorem residueN_vec_divisible (n : Nat) (c : Z) (x : Vec Z n)
    (h : ∀ b ∈ (residueNEntries m) n x, ∃ a, (residueNOps m).smul a c = b) :
    ∃ y, (vecOps oo n).smul c y = x := by
  induction n with
  | zero => cases x; exact ⟨(),rfl⟩
  | succ n ih =>
    rcases x with ⟨a,x⟩
    obtain ⟨b,hb⟩ := h a (by change a ∈ a :: (residueNEntries m) n x; simp)
    obtain ⟨y,hy⟩ := ih x (fun d hd => h d (List.mem_cons_of_mem a hd))
    exact ⟨(b,y),pair_congr (((residueN_scalar_comm m) c b).trans hb) hy⟩


theorem residueNScalarGreatest (chain : ResidueNChain m) (ls : List Z)
    (nz : ∃ x ∈ ls, x ≠ 0) :
    ∃ a ∈ ls, a ≠ 0 ∧ ∀ b ∈ ls, ∃ c, (residueNOps m).smul c a = b := by
  induction ls with
  | nil => simp at nz
  | cons a ls ih =>
    by_cases hz : ∃ x ∈ ls, x ≠ 0
    · obtain ⟨b,hb,hb0,hd⟩ := ih hz
      rcases chain a b with ⟨c,hc⟩ | ⟨c,hc⟩
      · have ha0 : a ≠ 0 := by
          intro h
          subst a
          exact hb0 (hc.symm.trans (Fin.mul_zero c))
        refine ⟨a,by simp,ha0,?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨1,Fin.one_mul _⟩
        · obtain ⟨e,he⟩ := hd x hx
          exact ⟨(residueNOps m).smul e c, (Fin.mul_assoc e c a).trans
            ((congrArg ((residueNOps m).smul e) hc).trans he)⟩
      · refine ⟨b,List.mem_cons_of_mem a hb,hb0,?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨c,hc⟩
        · exact hd x hx
    · have hn : a ≠ 0 := by
          obtain ⟨b,hb,hb0⟩ := nz
          rcases List.mem_cons.mp hb with rfl | hb
          · exact hb0
          · exact False.elim (hz ⟨b,hb,hb0⟩)
      refine ⟨a,by simp,hn,?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨1,Fin.one_mul _⟩
      · have hb0 : b = 0 := Classical.byContradiction (fun h => hz ⟨b,hb,h⟩)
        exact ⟨0,(Fin.zero_mul a).trans hb0.symm⟩

theorem residueN_min_valuation_entry (n : Nat) (xs : List (Vec Z n))
    (chain : ResidueNChain m)
    (nz : ∃ p ∈ xs, ∃ c ∈ residueNEntries m n p, c ≠ 0) :
    ∃ p ∈ xs, ∃ c ∈ residueNEntries m n p, c ≠ 0 ∧
      ∀ x ∈ xs, ∀ d ∈ residueNEntries m n x, ∃ b, (residueNOps m).smul b c = d := by
  let ls := xs.flatMap (residueNEntries m n)
  have ex : ∃ a ∈ ls, a ≠ 0 := by
    obtain ⟨x,hx,a,ha,hn⟩ := nz
    exact ⟨a,List.mem_flatMap.mpr ⟨x,hx,ha⟩,hn⟩
  obtain ⟨a,ha,hn,hh⟩ := residueNScalarGreatest m chain ls ex
  obtain ⟨x,hx,hm⟩ := List.mem_flatMap.mp ha
  exact ⟨x,hx,a,hm,hn,fun x hx d hd => hh d (List.mem_flatMap.mpr ⟨x,hx,hd⟩)⟩

theorem residueN_smith_reduce_any_nonzero_family (n : Nat) (xs : List (Vec Z (n+1)))
    (chain : ResidueNChain m) (nz : ∃ p ∈ xs, ∃ c ∈ (residueNEntries m) (n+1) p, c ≠ 0) :
    ∃ (c : Z) (F G : Vec Z (n+1) → Vec Z (n+1))
      (ys : List (Vec Z n)),
      c ≠ 0 ∧ Preserves (vecOps oo (n+1)) (vecOps oo (n+1)) F ∧
      Preserves (vecOps oo (n+1)) (vecOps oo (n+1)) G ∧
      (∀ x, G (F x) = x) ∧ (∀ x, F (G x) = x) ∧
      (∀ z,
        Span (vecOps oo (n+1)) (xs.map F) z ↔
          Span (vecOps oo (n+1))
            ((c,(vecOps oo n).zero) :: ys.map (fun x => ((residueNOps m).zero,x))) z) := by
  obtain ⟨p,hp,c,hc,c0,divis⟩ := (residueN_min_valuation_entry m) (n+1) xs chain nz
  obtain ⟨P,Q,pP,pQ,left,right,hP,hentries⟩ := (residueN_bring_entry_front m) n p c hc
  have hd : ∀ x ∈ xs, ∀ b ∈ (residueNEntries m) (n+1) (P x), ∃ a, (residueNOps m).smul a c = b :=
    fun x hx b hb => divis x hx b ((hentries x b).mp hb)
  have pdiv : ∃ a, (vecOps oo n).smul c a = (P p).2 := by
    apply (residueN_vec_divisible m)
    intro b hb
    exact hd p hp b (List.mem_cons_of_mem _ hb)
  have firstDiv : ∀ x ∈ xs.map P, ∃ b, (residueNOps m).smul b c = x.1 := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    exact hd z hz _ (by change (P z).1 ∈ (P z).1 :: _; simp)
  obtain ⟨A,B,ys,pA,pB,hleft,hright,_,_,hspan⟩ :=
    (residueN_smith_first_pivot m) n c (P p).2 (xs.map P) pdiv firstDiv
  refine ⟨c,A∘P,Q∘B,ys,c0,preserves_comp pP pA,preserves_comp pB pQ,?_,?_,?_⟩
  · intro x; simp [Function.comp,hleft,left]
  · intro x; simp [Function.comp,right,hright]
  · have hpPair : (c,(P p).2) = P p := by
      rw [← hP]
      rcases P p with ⟨a,b⟩
      rfl
    have hm : A (c,(P p).2) ∈ xs.map (A∘P) := by
      rw [hpPair]
      exact List.mem_map.mpr ⟨p,hp,rfl⟩
    intro z
    have compare : Span (vecOps oo (n+1)) (xs.map (A∘P)) z ↔
        Span (vecOps oo (n+1)) (((c,(P p).2)::xs.map P).map A) z := by
      have listE : (((c,(P p).2)::xs.map P).map A) = A (c,(P p).2) :: xs.map (A∘P) := by simp
      rw [listE]
      constructor
      · apply span_mono
        intro q hq
        exact .gen (List.mem_cons_of_mem _ hq)
      · apply span_mono
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact .gen hm
        · exact .gen hq
    exact compare.trans (hspan z)



def residueNDiagonalRows : (n : Nat) → List Z → List (Vec Z n)
  | 0, _ => []
  | _+1, [] => []
  | n+1, c::cs => (c,(vecOps oo n).zero) ::
      (residueNDiagonalRows n cs).map fun w => ((residueNOps m).zero,w)


theorem residueN_zero_inclusion_linear (n : Nat) :
    Preserves (vecOps oo n) (vecOps oo (n+1))
      (fun x : Vec Z n => ((residueNOps m).zero,x)) :=
  ⟨rfl,fun _ _ => pair_congr (residueNLaws m).zadd.symm rfl,
    fun _ => pair_congr (residueNLaws m).zneg.symm rfl,
    fun c _ => pair_congr ((residueNLaws m).zsmul c).symm rfl⟩

theorem residueN_entries_zero (n : Nat) (x : Vec Z n)
    (h : ∀ c ∈ (residueNEntries m) n x, c = 0) : x = (vecOps oo n).zero := by
  induction n with
  | zero => cases x; rfl
  | succ n ih =>
    rcases x with ⟨a,w⟩
    exact pair_congr (h a (by change a ∈ a :: (residueNEntries m) n w; simp))
      (ih w (fun d hd => h d (List.mem_cons_of_mem a hd)))

theorem residueN_range_identity {n : Nat} :
    Preserves (vecOps oo n) (vecOps oo n) id :=
  ⟨rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl⟩

-- Finite Smith row-span normalization terminates by strict decrease of the
-- number of ambient coordinates, not a guessed factorization width.
theorem residueN_diagonalize_finite_rows (chain : ResidueNChain m) :
    ∀ (n : Nat) (xs : List (Vec Z n)),
      ∃ (cs : List Z) (F G : Vec Z n → Vec Z n),
        cs.length ≤ n ∧ (∀ c ∈ cs, c ≠ 0) ∧
        Preserves (vecOps oo n) (vecOps oo n) F ∧
        Preserves (vecOps oo n) (vecOps oo n) G ∧
        (∀ x, G (F x) = x) ∧ (∀ x, F (G x) = x) ∧
        ∀ z, Span (vecOps oo n) (xs.map F) z ↔
          Span (vecOps oo n) ((residueNDiagonalRows m) n cs) z := by
  classical
  intro n
  induction n with
  | zero =>
    intro xs
    refine ⟨[],id,id,by simp,by simp,(residueN_range_identity m),(residueN_range_identity m),
      fun _ => rfl,fun _ => rfl,?_⟩
    intro z
    cases z
    exact ⟨fun _ => .zero,fun _ => .zero⟩
  | succ n ih =>
    intro xs
    by_cases nz : ∃ p ∈ xs, ∃ c ∈ (residueNEntries m) (n+1) p, c ≠ 0
    · obtain ⟨c,F,G,ys,c0,pF,pG,lg,rg,e⟩ := (residueN_smith_reduce_any_nonzero_family m) n xs chain nz
      obtain ⟨cs,A,B,ln,nn,pA,pB,lb,rb,h⟩ := ih ys
      let Q := (residueNOnTail m) n A
      let P := (residueNOnTail m) n B
      let OO := vecOps oo (n+1)
      let D := (c,(vecOps oo n).zero)
      let zz : Vec Z n → Vec Z (n+1) := fun x => ((residueNOps m).zero,x)
      refine ⟨c::cs,Q∘F,G∘P,by simpa using Nat.succ_le_succ ln,?_,
        preserves_comp pF ((residueN_on_tail_linear m) pA),
        preserves_comp ((residueN_on_tail_linear m) pB) pG,?_,?_,?_⟩
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact c0
        · exact nn d hd
      · intro x
        have hq : ∀ y, P (Q y) = y := by rintro ⟨a,w⟩; exact pair_congr rfl (lb w)
        simp [Function.comp,hq,lg]
      · intro x
        have hq : ∀ y, Q (P y) = y := by rintro ⟨a,w⟩; exact pair_congr rfl (rb w)
        simp [Function.comp,hq,rg]
      · intro z
        have h1 := span_equiv_map ((residueN_on_tail_linear m) pA) e z
        have h2 := span_equiv_cons (span_equiv_map ((residueN_zero_inclusion_linear m) n) h) D z
        have leftmap : xs.map (Q∘F) = (xs.map F).map Q := by simp
        have midmap : (D :: ys.map zz).map Q = D :: (ys.map A).map zz := by
          simp only [List.map_cons,List.map_map]
          have hd : Q D = D := pair_congr rfl pA.zero
          rw [hd]
          rfl
        rw [leftmap]
        rw [midmap] at h1
        exact h1.trans h2
    · refine ⟨[],id,id,by simp,by simp,(residueN_range_identity m),(residueN_range_identity m),
        fun _ => rfl,fun _ => rfl,?_⟩
      rw [List.map_id]
      change ∀ z, Span _ xs z ↔ Span _ [] z
      intro z
      constructor
      · apply span_mono
        intro x hx
        have hz : x = (vecOps oo (n+1)).zero := by
          apply (residueN_entries_zero m)
          intro c hc
          exact Classical.byContradiction (fun ht => nz ⟨x,hx,c,hc,ht⟩)
        rw [hz]
        exact .zero
      · apply span_mono
        intro x hx
        simp at hx




def ResidueNDiagonalRank : Prop := ∀ (n : Nat) (cs : List Z),
  cs.length ≤ n → (∀ c ∈ cs, c ≠ 0) → ∀ k,
  HasSmallSpan (vecOps oo n) k (residueNDiagonalRows m n cs) ↔ cs.length ≤ k

def pivotExpandN : (n : Nat) → (cs : List Z) → Vec Z cs.length → Vec Z n
  | 0, _, _ => ()
  | n+1, [], _ => (vecOps oo (n+1)).zero
  | n+1, _::cs, x => (x.1,pivotExpandN n cs x.2)

def pivotRestrictN : (n : Nat) → (cs : List Z) → Vec Z n → Vec Z cs.length
  | 0, cs, _ => (vecOps oo cs.length).zero
  | _+1, [], _ => ()
  | n+1, _::cs, x => (x.1,pivotRestrictN n cs x.2)

theorem pivot_expand_linearN (n : Nat) (cs : List Z) :
    Preserves (vecOps oo cs.length) (vecOps oo n) ((pivotExpandN m) n cs) := by
  induction n generalizing cs with
  | zero => exact ⟨rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl⟩
  | succ n ih =>
    cases cs with
    | nil =>
      have l := vecLaws (residueNLaws m) (n+1)
      exact ⟨rfl,fun _ _ => l.zadd.symm,fun _ => l.zneg.symm,fun c _ => (l.zsmul c).symm⟩
    | cons c cs =>
      have p := ih cs
      exact ⟨pair_congr rfl p.zero,fun x y => pair_congr rfl (p.add x.2 y.2),
        fun x => pair_congr rfl (p.neg x.2),fun a x => pair_congr rfl (p.smul a x.2)⟩

theorem pivot_restrict_linearN (n : Nat) (cs : List Z) :
    Preserves (vecOps oo n) (vecOps oo cs.length) ((pivotRestrictN m) n cs) := by
  induction n generalizing cs with
  | zero =>
    have l := vecLaws (residueNLaws m) cs.length
    exact ⟨rfl,fun _ _ => l.zadd.symm,fun _ => l.zneg.symm,fun c _ => (l.zsmul c).symm⟩
  | succ n ih =>
    cases cs with
    | nil => exact ⟨rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl⟩
    | cons c cs =>
      have p := ih cs
      exact ⟨pair_congr rfl p.zero,fun x y => pair_congr rfl (p.add x.2 y.2),
        fun x => pair_congr rfl (p.neg x.2),fun a x => pair_congr rfl (p.smul a x.2)⟩

theorem pivot_expand_splitN (n : Nat) (cs : List Z) (h : cs.length ≤ n) :
    ∀ x, (pivotRestrictN m) n cs ((pivotExpandN m) n cs x) = x := by
  induction n generalizing cs with
  | zero =>
    have he : cs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    subst cs
    intro x
    cases x
    rfl
  | succ n ih =>
    cases cs with
    | nil => intro x; cases x; rfl
    | cons c cs =>
      rintro ⟨a,w⟩
      exact pair_congr rfl (ih cs (Nat.le_of_succ_le_succ h) w)

theorem pivot_expand_recovers_diagonal_rowsN (n : Nat) (cs : List Z) :
    ∀ x ∈ (residueNDiagonalRows m) n cs, (pivotExpandN m) n cs ((pivotRestrictN m) n cs x) = x := by
  induction n generalizing cs with
  | zero => intro x hx; simp [residueNDiagonalRows] at hx
  | succ n ih =>
    cases cs with
    | nil => intro x hx; simp [residueNDiagonalRows] at hx
    | cons c cs =>
      intro x hx
      rcases List.mem_cons.mp hx with he | he
      · subst x
        apply pair_congr rfl
        change (pivotExpandN m) n cs ((pivotRestrictN m) n cs (vecOps oo n).zero) =
          (vecOps oo n).zero
        rw [((pivot_restrict_linearN m) n cs).zero,((pivot_expand_linearN m) n cs).zero]
      · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp he
        exact pair_congr rfl (ih cs w hw)

-- Finite cut certificate conditional on total ideal divisibility and the diagonal rank test.
-- Both compression maps are constructed.
theorem residueN_optimal_free_split (chain : ResidueNChain m) (diag : ResidueNDiagonalRank m) (n : Nat) (xs : List (Vec Z n)) :
    ∃ r ≤ n, ∃ (enc : Vec Z r → Vec Z n)
      (dec : Vec Z n → Vec Z r),
      Preserves (vecOps oo r) (vecOps oo n) enc ∧
      Preserves (vecOps oo n) (vecOps oo r) dec ∧
      (∀ x, dec (enc x) = x) ∧
      (∀ x, Span (vecOps oo n) xs x → enc (dec x) = x) ∧
      (∀ k, HasSmallSpan (vecOps oo n) k xs ↔ r ≤ k) := by
  obtain ⟨cs,F,G,ln,nn,pf,pg,left,right,h⟩ := (residueN_diagonalize_finite_rows m) chain n xs
  let E := (pivotExpandN m) n cs
  let D := (pivotRestrictN m) n cs
  have pE := (pivot_expand_linearN m) n cs
  have pD := (pivot_restrict_linearN m) n cs
  refine ⟨cs.length,ln,G∘E,D∘F,preserves_comp pE pg,preserves_comp pf pD,?_,?_,?_⟩
  · intro x
    change D (F (G (E x))) = x
    rw [right]
    exact (pivot_expand_splitN m) n cs ln x
  · intro x hx
    have diag_mem : Span (vecOps oo n) ((residueNDiagonalRows m) n cs) (F x) :=
      (h (F x)).mp (span_map pf hx)
    have recov := reconstruct_from_generators pE pD
      ((pivot_expand_recovers_diagonal_rowsN m) n cs) (F x) diag_mem
    change G (E (D (F x))) = x
    exact (congrArg G recov).trans (left x)
  · intro k
    have first := (split_map_preserves_generator_bounds pf pg left k xs).symm
    have middle := mutual_row_generation_preserves_generator_bounds k (xs.map F)
      ((residueNDiagonalRows m) n cs)
      (fun x hx => (h x).mp (.gen hx)) (fun x hx => (h x).mpr (.gen hx))
    exact first.trans (middle.trans (diag n cs ln nn k))



#print axioms residueN_diagonalize_finite_rows
#print axioms residueN_optimal_free_split
end
end ArithmeticWire
