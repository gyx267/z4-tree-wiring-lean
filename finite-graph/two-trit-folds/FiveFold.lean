import Inner

/-! A certificate gives the actual vertex map and the multiplicity of every
unordered nonloop binary pair. The two ternary pairs are recorded separately. -/
namespace TwoTrits

variable {V : Type}

structure ExactFold (g : Net V) (f : V → Five) : Prop where
  onto : ∀ i : Five, ∃ v, f v = i
  marked : ∃ a b c, f (g.mark a) = 0 ∧ f (g.mark b) = 1 ∧ f (g.mark c) = 2
  binary : ∀ k, tally (pairFee k f) g.bits =
      fee k (0,3) + fee k (0,4) + fee k (3,4) + fee k (1,2)
  tritB : ∀ k, pairFee k f g.fst = fee k (3,1)
  tritC : ∀ k, pairFee k f g.snd = fee k (4,2)

noncomputable def foldMap (d : Patch V) (c : V → R) (v : V) : Five :=
  if d.zone v = 0 then embed (c v) else if d.zone v = 1 then 1 else 2

theorem swap_fee (k : Edge Five) (f : V → Five) (e : Edge V) (b : Bool) :
    pairFee k f (orient e b) = pairFee k f e := by
  cases b
  · rfl
  · change fee k (f e.2,f e.1) = fee k (f e.1,f e.2)
    simp only [fee,ne_comm,or_comm]

theorem tally_perm (w : Edge V → Nat) {l r : List (Edge V)} (p : l.Perm r) :
    tally w l = tally w r := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [tally,ih]
  | swap => simp only [tally]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem inside_fee (k : Edge Five) (d : Patch V) (c : V → R)
    (es : List (Edge V)) (h : inside d.zone es) :
    tally (pairFee k (foldMap d c)) es =
      tally (pairFee k (embed ∘ c)) (es.filter (fun e => decide (d.zone e.1 = 0))) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have eq := h e (List.mem_cons_self ..)
    have more : inside d.zone es := fun a m => h a (List.mem_cons_of_mem _ m)
    by_cases z : d.zone e.1 = 0
    · have he : pairFee k (foldMap d c) e = pairFee k (embed ∘ c) e := by
        simp [pairFee,image,foldMap,z,eq.symm]
      simp [List.filter_cons,z,tally,he,ih more]
    · have he : pairFee k (foldMap d c) e = 0 := by
        simp [pairFee,image,foldMap,fee,z,eq.symm]
      simp [List.filter_cons,z,tally,he,ih more]

variable {g : Net V} {d : Patch V}

theorem fold_of_bad (hd : Framed g d) (cent : Demands d 0 d.p d.q 2)
    {c : V → R} (a : c (d.key 0) = 0) (p : c d.p = 1) (q : c d.q = 2)
    (bad : count c (internal d 0) < 4) : ExactFold g (foldMap d c) := by
  let f := foldMap d c
  have ma : f (d.key 0) = 0 := by simp +decide [f,foldMap,hd.key_zone,a,embed]
  have mb : f (d.key 1) = 1 := by simp +decide [f,foldMap,hd.key_zone]
  have mc : f (d.key 2) = 2 := by simp +decide [f,foldMap,hd.key_zone]
  have x : f d.p = 3 := by simp +decide [f,foldMap,hd.pa,p,embed]
  have y : f d.q = 4 := by simp +decide [f,foldMap,hd.qa,q,embed]
  have pb : f d.pB = 1 := by simp +decide [f,foldMap,hd.pb]
  have qb : f d.qB = 1 := by simp +decide [f,foldMap,hd.qb]
  have pc : f d.pC = 2 := by simp +decide [f,foldMap,hd.pc]
  have qc : f d.qC = 2 := by simp +decide [f,foldMap,hd.qc]
  have singletons := internal_triangle cent a p q bad
  constructor
  · intro i
    have cases5 : ∀ j : Five, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by decide
    rcases cases5 i with rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,ma⟩
    · exact ⟨_,mb⟩
    · exact ⟨_,mc⟩
    · exact ⟨_,x⟩
    · exact ⟨_,y⟩
  · obtain ⟨u,hu⟩ := hd.key_mark 0
    obtain ⟨v,hv⟩ := hd.key_mark 1
    obtain ⟨w,hw⟩ := hd.key_mark 2
    refine ⟨u,v,w,?_⟩
    rw [hu,hv,hw]
    exact ⟨ma,mb,mc⟩
  · intro k
    obtain ⟨z,b,perm,orientEq⟩ := hd.last
    have bitval : pairFee k f z = fee k (1,2) := by
      rw [← swap_fee _ _ _ b,← orientEq]
      simp only [pairFee,image,qb,qc]
    have innerVal : tally (pairFee k f) d.inner =
        fee k (3,4) + fee k (0,4) + fee k (0,3) := by
      rw [inside_fee k d c d.inner hd.local_edges]
      change tally (pairFee k (embed ∘ c)) (internal d 0) = _
      rw [central_fees,singletons,singletons,singletons]
      simp only [Nat.one_mul]
    rw [tally_perm _ perm,tally,bitval,innerVal]
    omega
  · intro k
    obtain ⟨i,hi⟩ := hd.first
    rw [← swap_fee _ _ _ i,← hi]
    change fee k (f d.p,f d.pB) = _
    rw [x,pb]
  · intro k
    obtain ⟨j,hj⟩ := hd.second
    rw [← swap_fee _ _ _ j,← hj]
    change fee k (f d.q,f d.pC) = _
    rw [y,pc]

/-- Sufficient local cut data for §3 and §4 of the accompanying proof. -/
structure Constructive (g : Net V) (d : Patch V) : Prop where
  frame : Framed g d
  centerTwo : Demands d 0 d.p d.q 2
  centerThree : Middle d
  sideB : Demands d 1 d.pB d.qB 1
  sideC : Demands d 2 d.pC d.qC 1

/-- No bound on the vertex or edge count. This theorem delivers cuts or a
concrete five-block image. It contains no premise about tensor feasibility. -/
theorem reduction (h : Cuts g) :
    BinaryCuts g ∨ (∃ f, ExactFold g f) ∨ (∃ d, Constructive g d) := by
  rcases raw_alternative h with base|⟨d,hd⟩
  · exact Or.inl base
  right
  by_cases neg : ∃ f, ExactFold g f
  · exact Or.inl neg
  right
  have cent := central h hd
  refine ⟨d,hd,cent,?_,left h hd,right h hd⟩
  intro c a p q
  exact Nat.le_of_not_gt (fun bad => neg ⟨_,fold_of_bad hd cent a p q bad⟩)

end TwoTrits
#print axioms TwoTrits.fold_of_bad
#print axioms TwoTrits.reduction
