import ArithmeticResidueNCRTSpan
namespace ArithmeticWire

private theorem pad_span_iff {R V : Type} (o : Ops R V) (l : List V) (n : Nat) (x : V) :
    Span o (l ++ List.replicate n o.zero) x ↔ Span o l x := by
  constructor
  · apply span_mono
    intro y hy
    rcases List.mem_append.mp hy with h | h
    · exact .gen h
    · rw [List.eq_of_mem_replicate h]
      exact .zero
  · exact span_mono (fun a ha => .gen (List.mem_append.mpr (Or.inl ha)))

private theorem zip_map_left_exact {A B C : Type} (f : A → B → C) (p : C → A)
    (hp : ∀ a b, p (f a b) = a) (xs : List A) (ys : List B) (h : xs.length=ys.length) :
    (List.zipWith f xs ys).map p = xs := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      simp only [List.zipWith,List.map_cons,hp,ih ys h]

private theorem zip_map_right_exact {A B C : Type} (f : A → B → C) (p : C → B)
    (hp : ∀ a b, p (f a b) = b) (xs : List A) (ys : List B) (h : xs.length=ys.length) :
    (List.zipWith f xs ys).map p = ys := by
  rw [List.zipWith_comm]
  exact zip_map_left_exact _ _ (fun b a => hp a b) ys xs h.symm

theorem crt_smallSpan_iff (m a b : Nat) (g : (a+1).gcd (b+1)=1) (hm : m+1=(a+1)*(b+1))
    (n k : Nat) (xs : List (Vec (Rep m) n)) :
    HasSmallSpan (vecOps (residueNOps m) n) k xs ↔
      HasSmallSpan (vecOps (residueNOps a) n) k (xs.map (redVec m a n)) ∧
      HasSmallSpan (vecOps (residueNOps b) n) k (xs.map (redVec m b n)) := by
  have ha : a+1∣m+1 := hm.symm ▸ Nat.dvd_mul_right _ _
  have hb : b+1∣m+1 := hm.symm ▸ Nat.dvd_mul_left _ _
  constructor
  · rintro ⟨ys,hy,he⟩
    exact ⟨⟨ys.map (redVec m a n),by simpa using hy,redVec_span_equiv m a ha n xs ys he⟩,
      ⟨ys.map (redVec m b n),by simpa using hy,redVec_span_equiv m b hb n xs ys he⟩⟩
  · rintro ⟨⟨L,hL,eL⟩,⟨R,hR,eR⟩⟩
    let l := L ++ List.replicate (k-L.length) (vecOps (residueNOps a) n).zero
    let r := R ++ List.replicate (k-R.length) (vecOps (residueNOps b) n).zero
    have hl : l.length=k := by simp [l]; omega
    have hr : r.length=k := by simp [r]; omega
    let ys := List.zipWith (joinVec m a b g n) l r
    have yl : ys.length = k := by simp [ys,hl,hr]
    have redL : ys.map (redVec m a n) = l :=
      zip_map_left_exact _ _ (fun x y => (joinVec_correct m a b g hm n x y).1) l r (hl.trans hr.symm)
    have redR : ys.map (redVec m b n) = r :=
      zip_map_right_exact _ _ (fun x y => (joinVec_correct m a b g hm n x y).2) l r (hl.trans hr.symm)
    refine ⟨ys,Nat.le_of_eq yl,?_⟩
    intro x
    rw [crt_span_iff m a b g hm n xs x,crt_span_iff m a b g hm n ys x,redL,redR]
    exact and_congr
      ((eL _).trans (pad_span_iff _ _ _ _).symm)
      ((eR _).trans (pad_span_iff _ _ _ _).symm)

def resizeVec (m : Nat) : (n k : Nat) → Vec (Rep m) n → Vec (Rep m) k
  | _, 0, _ => ()
  | 0, k+1, _ => (vecOps (residueNOps m) (k+1)).zero
  | n+1, k+1, x => (x.1,resizeVec m n k x.2)

theorem resizeVec_preserves (m n k : Nat) :
    Preserves (vecOps (residueNOps m) n) (vecOps (residueNOps m) k) (resizeVec m n k) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact ⟨rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl⟩
    | succ k =>
      let L := vecLaws (residueNLaws m) (k+1)
      exact ⟨rfl,fun _ _ => L.zadd.symm,fun _ => L.zneg.symm,fun c _ => (L.zsmul c).symm⟩
  | succ n ih =>
    cases k with
    | zero => exact ⟨rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl⟩
    | succ k =>
      let P := ih k
      exact ⟨pair_congr rfl P.zero, fun x y => pair_congr rfl (P.add x.2 y.2),
          fun x => pair_congr rfl (P.neg x.2),fun c x => pair_congr rfl (P.smul c x.2)⟩

theorem resizeVec_round (m n k : Nat) (h : n ≤ k) (x : Vec (Rep m) n) :
    resizeVec m k n (resizeVec m n k x) = x := by
  induction n generalizing k with
  | zero => cases x; rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => exact pair_congr rfl (ih k (Nat.le_of_succ_le_succ h) x.2)

theorem resizeVec_redVec (m a n k : Nat) (x : Vec (Rep m) n) :
    redVec m a k (resizeVec m n k x) = resizeVec a n k (redVec m a n x) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => exact redVec_zero m a (k+1)
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => exact pair_congr rfl (ih k x.2)

theorem resize_supported_mono (m n r s : Nat) (hre : r ≤ s) (hse : s ≤ n)
    (x : Vec (Rep m) n) (h : resizeVec m r n (resizeVec m n r x) = x) :
    resizeVec m s n (resizeVec m n s x)=x := by
  induction n generalizing r s with
  | zero => cases x; rfl
  | succ n ih =>
    cases s with
    | zero =>
      have hr : r=0 := Nat.eq_zero_of_le_zero hre
      subst r
      exact h
    | succ s =>
      cases r with
      | zero =>
        have hz : x=(vecOps (residueNOps m) (n+1)).zero := h.symm
        rw [hz,(resizeVec_preserves m (n+1) (s+1)).zero,(resizeVec_preserves m (s+1) (n+1)).zero]
      | succ r =>
        exact pair_congr rfl (ih r s (Nat.le_of_succ_le_succ hre) (Nat.le_of_succ_le_succ hse)
          x.2 (congrArg Prod.snd h))

/-- The least width can be witnessed by a single ambient change of basis
whose first r coordinates contain the entire row span. -/
def ResidueNFrontCompression (m : Nat) : Prop :=
    ∀ (n : Nat) (xs : List (Vec (Rep m) n)),
    ∃ r ≤ n, ∃ (F G : Vec (Rep m) n → Vec (Rep m) n),
      Preserves (vecOps (residueNOps m) n) (vecOps (residueNOps m) n) F ∧
      Preserves (vecOps (residueNOps m) n) (vecOps (residueNOps m) n) G ∧
      (∀ x, G (F x)=x) ∧ (∀ x, F (G x)=x) ∧
      (∀ x, Span (vecOps (residueNOps m) n) xs x → resizeVec m r n (resizeVec m n r (F x))=F x) ∧
      (∀ k, HasSmallSpan (vecOps (residueNOps m) n) k xs ↔ r≤k)

theorem freeSplit_of_frontCompression (m : Nat) (h : ResidueNFrontCompression m) :
    ArithmeticAssembly.Recursive.ResidueNFreeSplit m := by
  intro n xs
  obtain ⟨r,hr,F,G,pF,pG,lg,rg,hx,hk⟩ := h n xs
  refine ⟨r,hr,G ∘ resizeVec m r n,resizeVec m n r ∘ F,?_,?_,?_,?_,hk⟩
  · exact preserves_comp (resizeVec_preserves m r n) pG
  · exact preserves_comp pF (resizeVec_preserves m n r)
  · intro x; simp [Function.comp,rg,resizeVec_round m r n hr x]
  · intro x hx'
    simp [Function.comp,hx x hx',lg]

#print axioms crt_smallSpan_iff
end ArithmeticWire
