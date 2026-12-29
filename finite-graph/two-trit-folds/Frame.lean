import Critical

/-! Recover the three blocks with orientations and relate all subsequent
cut computations to the same original list and the same two trits. -/
namespace TwoTrits
variable {V T : Type}

theorem inside_count {c : V → R} {l : List (Edge V)} (h : inside c l)
    [DecidableEq T] (f : R → T) : count (f ∘ c) l = 0 := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    have e0 := h e (List.mem_cons_self ..)
    have rest : inside c l := fun x m => h x (List.mem_cons_of_mem _ m)
    simp only [count,bit,Function.comp_apply,e0,if_true,ih rest,Nat.zero_add]

structure Patch (V : Type) where
  zone : V → R
  key : R → V
  inner : List (Edge V)
  p : V
  q : V
  pB : V
  qB : V
  pC : V
  qC : V

structure Framed (g : Net V) (d : Patch V) : Prop where
  local_edges : inside d.zone d.inner
  key_mark : ∀ i, ∃ j, g.mark j = d.key i
  key_zone : ∀ i, d.zone (d.key i) = i
  pa : d.zone d.p = 0
  qa : d.zone d.q = 0
  pb : d.zone d.pB = 1
  qb : d.zone d.qB = 1
  pc : d.zone d.pC = 2
  qc : d.zone d.qC = 2
  first : ∃ i, (d.p,d.pB) = orient g.fst i
  second : ∃ j, (d.q,d.pC) = orient g.snd j
  last : ∃ z k, g.bits.Perm (z :: d.inner) ∧ (d.qB,d.qC) = orient z k

theorem align {g : Net V} (h : Cuts g) {c : V → R} (s : split g c)
    (bad : lanes g c < 4) : ∃ d, Framed g d := by
  obtain ⟨one,x,y⟩ := critical_counts h s bad
  obtain ⟨z,inner,perm,sep,internal⟩ := single c one
  have degree : ∀ i : R, 2 ≤ bit (flag i) (image c z) +
      bit (flag i) (image c g.fst) + bit (flag i) (image c g.snd) := by
    intro i
    have ge := two_lanes h (flag_split s i)
    unfold lanes at ge
    rw [count_perm _ perm,count,inside_count internal, Nat.add_zero] at ge
    exact ge
  obtain ⟨i,j,k,tri⟩ := orient_triangle _ _ _ _ _ _ x y sep degree
  change triangle (orient (image c g.fst) i) (orient (image c g.snd) j)
    (orient (image c z) k) at tri
  rw [← image_orient,← image_orient,← image_orient] at tri
  let e := orient g.fst i
  let t := orient g.snd j
  let l := orient z k
  change c e.1 = c t.1 ∧ c e.2 = c l.1 ∧ c t.2 = c l.2 ∧
    c e.1 ≠ c e.2 ∧ c e.1 ≠ c t.2 ∧ c e.2 ≠ c t.2 at tri
  obtain ⟨h1,h2,h3,n1,n2,n3⟩ := tri
  let name : R → R := fun r => if r = c e.1 then 0 else if r = c e.2 then 1 else 2
  let zone := name ∘ c
  have pe : zone e.1 = 0 := by simp [zone,name]
  have pb : zone e.2 = 1 := by simp [zone,name,Ne.symm n1]
  have pc : zone t.2 = 2 := by simp [zone,name,Ne.symm n2,Ne.symm n3]
  have qa : zone t.1 = 0 := (congrArg name h1.symm).trans pe
  have qb : zone l.1 = 1 := (congrArg name h2.symm).trans pb
  have qc : zone l.2 = 2 := (congrArg name h3.symm).trans pc
  have surj : split g zone := by
    intro r
    have lift (a : V) (ha : zone a = r) : ∃ m, zone (g.mark m) = r := by
      obtain ⟨m,hm⟩ := s (c a)
      exact ⟨m,(congrArg name hm).trans ha⟩
    have : r = 0 ∨ r = 1 ∨ r = 2 := (by decide : ∀ w : R, w = 0 ∨ w = 1 ∨ w = 2) r
    rcases this with rfl|rfl|rfl
    · exact lift _ pe
    · exact lift _ pb
    · exact lift _ pc
  let key := fun r => g.mark (Classical.choose (surj r))
  let d : Patch V := ⟨zone,key,inner,e.1,t.1,e.2,l.1,t.2,l.2⟩
  refine ⟨d,?_⟩
  exact { local_edges := fun a m => congrArg name (internal a m)
          key_mark := fun r => ⟨Classical.choose (surj r),rfl⟩
          key_zone := fun r => Classical.choose_spec (surj r)
          pa := pe, qa := qa, pb := pb, qb := qb, pc := pc, qc := qc
          first := ⟨i,rfl⟩, second := ⟨j,rfl⟩, last := ⟨z,k,perm,rfl⟩ }

theorem raw_alternative {g : Net V} (h : Cuts g) :
    BinaryCuts g ∨ ∃ d, Framed g d := by
  by_cases bc : ∀ f : V → R, split g f → 4 ≤ lanes g f
  · exact Or.inl ⟨fun _ s => two_lanes h s,bc⟩
  right
  apply Classical.byContradiction
  intro no
  apply bc
  intro c s
  exact Nat.le_of_not_gt (fun bad => no (align h s bad))

variable {g : Net V} {d : Patch V}

theorem recut [DecidableEq T] (hd : Framed g d) (f : V → T) :
    price g f =
    2 ^ (bit f (d.qB,d.qC) + count f d.inner) *
        weight (bit f (d.p,d.pB)) * weight (bit f (d.q,d.pC)) := by
  obtain ⟨i,ei⟩ := hd.first
  obtain ⟨j,ej⟩ := hd.second
  obtain ⟨z,k,hz,ek⟩ := hd.last
  unfold price
  rw [ei,ej,ek,bit_orient,bit_orient,bit_orient,count_perm _ hz,count]

noncomputable def internal (d : Patch V) (i : R) : List (Edge V) :=
  d.inner.filter (fun e => decide (d.zone e.1 = i))

theorem localize {S : Type} [DecidableEq S] [DecidableEq T]
    {zone : V → R} {es : List (Edge V)} (same : inside zone es)
    (i : R) (a : V → S) (b : V → T)
    (on : ∀ x y, zone x = i → zone y = i → (a x = a y ↔ b x = b y))
    (off : ∀ x y, zone x = zone y → zone x ≠ i → a x = a y) :
    count a es = count b (es.filter fun e => decide (zone e.1 = i)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have eq := same e (List.mem_cons_self ..)
    have tail : inside zone es := fun f m => same f (List.mem_cons_of_mem _ m)
    by_cases hi : zone e.1 = i
    · have h := on e.1 e.2 hi (eq.symm.trans hi)
      simp [List.filter_cons,hi,count,bit,ih tail,h]
    · have h := off e.1 e.2 eq hi
      simp [List.filter_cons,hi,count,bit,ih tail,h]

end TwoTrits
#print axioms TwoTrits.raw_alternative
