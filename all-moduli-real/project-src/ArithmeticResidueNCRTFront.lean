import ArithmeticResidueNCRTCompression

namespace ArithmeticWire

private theorem diagonal_rows_resize (m n : Nat) (cs : List (Rep m)) (h : cs.length ≤ n) :
    ∀ x ∈ residueNDiagonalRows m n cs,
      resizeVec m cs.length n (resizeVec m n cs.length x) = x := by
  induction n generalizing cs with
  | zero => intro x hx; simp [residueNDiagonalRows] at hx
  | succ n ih =>
    cases cs with
    | nil => intro x hx; simp [residueNDiagonalRows] at hx
    | cons c cs =>
      intro x hx
      rcases List.mem_cons.mp hx with e | e
      · subst x
        apply pair_congr rfl
        change resizeVec m cs.length n (resizeVec m n cs.length (vecOps (residueNOps m) n).zero)
          = (vecOps (residueNOps m) n).zero
        rw [(resizeVec_preserves m n cs.length).zero,(resizeVec_preserves m cs.length n).zero]
      · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp e
        exact pair_congr rfl (ih cs (Nat.le_of_succ_le_succ h) v hv)

theorem frontCompression_from_diagonal (m : Nat) (chain : ResidueNChain m)
    (diag : ResidueNDiagonalRank m) : ResidueNFrontCompression m := by
  intro n xs
  obtain ⟨cs,F,G,hl,nn,pF,pG,lg,rg,h⟩ := residueN_diagonalize_finite_rows m chain n xs
  refine ⟨cs.length,hl,F,G,pF,pG,lg,rg,?_,?_⟩
  · intro x hx
    have hp := (h (F x)).mp (span_map pF hx)
    exact reconstruct_from_generators (resizeVec_preserves m cs.length n)
      (resizeVec_preserves m n cs.length) (diagonal_rows_resize m n cs hl) (F x) hp
  · intro k
    have first := (split_map_preserves_generator_bounds pF pG lg k xs).symm
    have middle := mutual_row_generation_preserves_generator_bounds k (xs.map F)
      (residueNDiagonalRows m n cs)
      (fun x hx => (h x).mp (.gen hx)) (fun x hx => (h x).mpr (.gen hx))
    exact first.trans (middle.trans (diag n cs hl nn k))

theorem residueN_primePower_frontCompression (m p r : Nat) (hp : PrimeByDivisors (p+1))
    (hq : m+1 = (p+1)^r) : ResidueNFrontCompression m :=
  frontCompression_from_diagonal m (residueN_primePower_chain m (p+1) r hp hq)
    (residueN_primePower_diagonal_rank m p r hp hq)

section
variable (m a b : Nat)
local notation "O" => (residueNOps m)
local notation "A" => (residueNOps a)
local notation "B" => (residueNOps b)

noncomputable def combineVecMaps (cg : (a+1).gcd (b+1)=1) (n k : Nat)
    (f : Vec (Rep a) n → Vec (Rep a) k) (g : Vec (Rep b) n → Vec (Rep b) k)
    (x : Vec (Rep m) n) : Vec (Rep m) k :=
  joinVec m a b cg k (f (redVec m a n x)) (g (redVec m b n x))

theorem combineVecMaps_correct (cg : (a+1).gcd (b+1)=1) (hm : m+1 = (a+1)*(b+1)) (n k : Nat)
    (f : Vec (Rep a) n → Vec (Rep a) k) (g : Vec (Rep b) n → Vec (Rep b) k)
    (x : Vec (Rep m) n) :
    redVec m a k (combineVecMaps m a b cg n k f g x) = f (redVec m a n x) ∧
    redVec m b k (combineVecMaps m a b cg n k f g x) = g (redVec m b n x) :=
  joinVec_correct m a b cg hm k _ _

theorem combineVecMaps_preserves (cg : (a+1).gcd (b+1)=1) (hm : m+1 = (a+1)*(b+1)) (n k : Nat)
    (f : Vec (Rep a) n → Vec (Rep a) k) (g : Vec (Rep b) n → Vec (Rep b) k)
    (pf : Preserves (vecOps A n) (vecOps A k) f) (pg : Preserves (vecOps B n) (vecOps B k) g) :
    Preserves (vecOps O n) (vecOps O k) (combineVecMaps m a b cg n k f g) := by
  have ha : a+1∣m+1 := hm.symm ▸ Nat.dvd_mul_right _ _
  have hb : b+1∣m+1 := hm.symm ▸ Nat.dvd_mul_left _ _
  let ea := fun x => (combineVecMaps_correct m a b cg hm n k f g x).1
  let eb := fun x => (combineVecMaps_correct m a b cg hm n k f g x).2
  constructor
  · apply crt_vec_inj m a b cg hm
    · rw [ea,redVec_zero m a,redVec_zero m a,pf.zero]
    · rw [eb,redVec_zero m b,redVec_zero m b,pg.zero]
  · intro x y
    apply crt_vec_inj m a b cg hm
    · rw [ea,redVec_add m a ha,redVec_add m a ha,ea,ea,pf.add]
    · rw [eb,redVec_add m b hb,redVec_add m b hb,eb,eb,pg.add]
  · intro x
    apply crt_vec_inj m a b cg hm
    · rw [ea,redVec_neg m a ha,redVec_neg m a ha,ea,pf.neg]
    · rw [eb,redVec_neg m b hb,redVec_neg m b hb,eb,pg.neg]
  · intro c x
    apply crt_vec_inj m a b cg hm
    · rw [ea,redVec_smul m a ha,redVec_smul m a ha,ea,pf.smul]
    · rw [eb,redVec_smul m b hb,redVec_smul m b hb,eb,pg.smul]

theorem residueN_frontCompression_crt (cg : (a+1).gcd (b+1)=1) (hm : m+1=(a+1)*(b+1))
    (ca : ResidueNFrontCompression a) (cb : ResidueNFrontCompression b) :
    ResidueNFrontCompression m := by
  intro n xs
  obtain ⟨ra,hra,fa,ga,pfa,pga,lga,rga,supa,ranka⟩ := ca n (xs.map (redVec m a n))
  obtain ⟨rb,hrb,fb,gb,pfb,pgb,lgb,rgb,supb,rankb⟩ := cb n (xs.map (redVec m b n))
  let r := max ra rb
  have hr : r ≤ n := Nat.max_le.mpr ⟨hra,hrb⟩
  let F := combineVecMaps m a b cg n n fa fb
  let G := combineVecMaps m a b cg n n ga gb
  let sAf := fun x => (combineVecMaps_correct m a b cg hm n n fa fb x).1
  let sBf := fun x => (combineVecMaps_correct m a b cg hm n n fa fb x).2
  let sAg := fun x => (combineVecMaps_correct m a b cg hm n n ga gb x).1
  let sBg := fun x => (combineVecMaps_correct m a b cg hm n n ga gb x).2
  refine ⟨r,hr,F,G,combineVecMaps_preserves m a b cg hm n n fa fb pfa pfb,
    combineVecMaps_preserves m a b cg hm n n ga gb pga pgb,?_,?_,?_,?_⟩
  · intro x
    apply crt_vec_inj m a b cg hm
    · change redVec m a n (G (F x)) = _
      rw [sAg,sAf,lga]
    · change redVec m b n (G (F x)) = _
      rw [sBg,sBf,lgb]
  · intro x
    apply crt_vec_inj m a b cg hm
    · change redVec m a n (F (G x)) = _
      rw [sAf,sAg,rga]
    · change redVec m b n (F (G x)) = _
      rw [sBf,sBg,rgb]
  · intro x hx
    have hv := (crt_span_iff m a b cg hm n xs x).mp hx
    apply crt_vec_inj m a b cg hm
    · change redVec m a n (resizeVec m r n (resizeVec m n r (F x))) = _
      rw [resizeVec_redVec,resizeVec_redVec,sAf]
      exact resize_supported_mono a n ra r (Nat.le_max_left _ _) hr _ (supa _ hv.1)
    · change redVec m b n (resizeVec m r n (resizeVec m n r (F x))) = _
      rw [resizeVec_redVec,resizeVec_redVec,sBf]
      exact resize_supported_mono b n rb r (Nat.le_max_right _ _) hr _ (supb _ hv.2)
  · intro k
    rw [crt_smallSpan_iff m a b cg hm,ranka,rankb]
    exact ⟨Nat.max_le.mpr,Nat.max_le.mp⟩

end
#print axioms residueN_frontCompression_crt
end ArithmeticWire
