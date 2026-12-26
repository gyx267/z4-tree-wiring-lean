import Attachments
noncomputable section
open scoped BigOperators
open WireGraph
namespace TriangleGap.Branch
open Attach
abbrev Letter := Fin 4
abbrev Key := Fin 3
abbrev Word := Key → Letter
abbrev Tensor (K : Type*) := Letter → Letter → Letter → K

structure Net where
  V : Type
  E : Type
  [fv : Fintype V]
  [fe : Fintype E]
  [dv : DecidableEq V]
  [de : DecidableEq E]
  G : V → E → Prop
  pos : Key → V

attribute [instance] Net.fv Net.fe Net.dv Net.de

variable (N : Net) (s : Key) {K : Type*}
abbrev Box (v : N.V) := {k // N.pos k = v} → Letter
noncomputable def view (w : Word) (v : N.V) : Box N v := fun k => w k.val
noncomputable def readWord (x : (v : N.V) → Box N v) : Word := fun k => x (N.pos k) ⟨k,rfl⟩
noncomputable def eval (T : Tensor K) (w : Word) := T (w 0) (w 1) (w 2)

theorem view_read (x : (v : N.V) → Box N v) : view N (readWord N x) = x := by
  funext v k
  obtain ⟨i,rfl⟩ := k
  rfl

variable [CommSemiring K] {p : ℕ} {T : Tensor K}
noncomputable def Real (T : Tensor K) (p : ℕ) := Rep N.G (fun x => eval T (readWord N x)) p
noncomputable def Best (T : Tensor K) (p : ℕ) := Real N T p ∧ ∀ q, Real N T q → p ≤ q
abbrev Tables (D : N.E → ℕ) (K : Type*) := GroupLocal N.G (Box N) K D

theorem form : Real N T p ↔
    ∃ (D : N.E → ℕ) (_ : ∀ e, 0 < D e) (U : Tables N D K),
      (∏ e, D e) = p ∧ ∀ w, grouped N.G D U (view N w) = eval T w := by
  rw [Real,rep_iff]
  refine exists_congr fun D => exists_congr fun _ => exists_congr fun U => and_congr_right fun _ => ?_
  constructor
  · exact fun h w => congrFun h (view N w)
  · intro h
    funext x
    simpa only [view_read] using h (readWord N x)

noncomputable def up (k : Key) : N.V ⊕ Unit :=
  if k = s then .inr () else .inl (N.pos k)

noncomputable def grow : Net where
  V := N.V ⊕ Unit
  E := N.E ⊕ Unit
  G := join N.G (N.pos s) (fun _ => True) (fun _ _ => True)
  pos := up N s

noncomputable def drop (v : N.V) (x : Box N v) : Box (grow N s) (.inl v) :=
  fun k => x ⟨k.val,by
    have h : up N s k.val = .inl v := k.property
    unfold up at h
    split at h
    · contradiction
    · exact Sum.inl.inj h⟩

noncomputable def add (v : N.V) (x : Box (grow N s) (.inl v)) (a : Letter) : Box N v :=
  fun k => if h : k.val = s then a else
    x ⟨k.val,by change up N s k.val = .inl v; rw [up,if_neg h,k.property]⟩

noncomputable def leaf (a : Letter) : Box (grow N s) (.inr ()) := fun _ => a
noncomputable def pick (x : Box (grow N s) (.inr ())) :=
  x ⟨s,by change up N s s = _; simp [up]⟩

theorem leaf_eq (w : Word) :
    view (grow N s) w (.inr ()) = leaf N s (w s) := by
  funext k
  have h : up N s k.val = .inr () := k.property
  by_cases e : k.val = s
  · exact congrArg w e
  · simp [up,e] at h

theorem add_eq (v : N.V) (w : Word) :
    add N s v (view (grow N s) w (.inl v)) (w s) = view N w v := by
  funext k
  simp only [add,view]
  split
  · exact congrArg w (by assumption : k.val = s).symm
  · rfl

theorem unchanged {w w' : Word} (h : ∀ k, k ≠ s → w k = w' k) (v : N.V) :
    view (grow N s) w (.inl v) = view (grow N s) w' (.inl v) := by
  funext k
  apply h
  intro eq
  have hu : up N s k.val = .inl v := k.property
  simp [up,eq] at hu

variable (D : N.E → ℕ) (d : ℕ)
abbrev full := Sum.elim D (fun _ : Unit => d)
abbrev Extended (K : Type*) := Tables (grow N s) (full N D d) K
abbrev Aux (d : ℕ) := Unit → Fin d
noncomputable def trunk (U : Extended N s D d K) (v : N.V)
    (x : Box N v) (f : Ports N.G D v) (u : Aux d) :=
  U (.inl v) (drop N s v x)
    (old N.G (N.pos s) (fun _ => True) (fun _ _ => True) D (fun _ => d) v f u)

noncomputable def tip (U : Extended N s D d K) (a : Letter) (u : Aux d) :=
  U (.inr ()) (leaf N s a)
    (Attach.new N.G (N.pos s) (fun _ => True) (fun _ _ => True) D (fun _ => d) () u)

noncomputable def core (U : Extended N s D d K) (w : Word) (f : Labels D) (u : Aux d) :=
  ∏ v, trunk N s D d U v (view N w v) (fun e => f e.val) u

theorem separate (U : Extended N s D d K) (w : Word) :
    grouped (grow N s).G (full N D d) U (view (grow N s) w) =
      ∑ f : Labels D, ∑ u : Aux d, core N s D d U w f u * tip N s D d U (w s) u := by
  unfold grouped
  refine Eq.trans (Bridge.sum_split (Sum.elim D (fun _ : Unit => d))
    (fun g => ∏ v : N.V ⊕ Unit, U v (view (grow N s) w v) (fun e => g e.val))) ?_
  apply Finset.sum_congr rfl
  intro f _
  apply Finset.sum_congr rfl
  intro u _
  change (∏ v : N.V ⊕ Unit, _) = _
  rw [Fintype.prod_sum_type]
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro v _
    unfold trunk
    apply congrArg (U (.inl v) (drop N s v (view N w v)))
    funext e
    rcases e with ⟨e|e,h⟩ <;> rfl
  · rw [Fintype.prod_unique]
    change U (.inr ()) (view (grow N s) w (.inr ())) _ = _
    rw [leaf_eq]
    unfold tip
    apply congrArg (U (.inr ()) _)
    funext e
    rcases e with ⟨e|e,h⟩
    · exact False.elim h
    · rfl

noncomputable def fold (U : Extended N s D d K) (u₀ : Aux d) : Tables N D K :=
  fun v x f => if hv : v = N.pos s then
    ∑ u : Aux d, trunk N s D d U v x f u * tip N s D d U (x ⟨s,hv.symm⟩) u
    else trunk N s D d U v x f u₀

theorem fold_eval (U : Extended N s D d K) (u₀ : Aux d) (w : Word) :
    grouped N.G D (fold N s D d U u₀) (view N w) =
    grouped (grow N s).G (full N D d) U (view (grow N s) w) := by
  rw [separate]
  unfold grouped
  apply Finset.sum_congr rfl
  intro f _
  let A := fun v u => trunk N s D d U v (view N w v) (fun e => f e.val) u
  have ha : ∀ v, v ≠ N.pos s → ∀ u, A v u = A v u₀ := by
    intro v h u
    unfold A trunk
    rw [not_root _ _ _ _ _ _ v h _ u u₀]
  refine Eq.trans ?_ (root_sum (N.pos s) (fun _ : Unit => d) A (tip N s D d U (w s)) u₀ ha).symm
  apply Finset.prod_congr rfl
  intro v _
  unfold fold
  by_cases hv : v = N.pos s
  · rw [dif_pos hv,if_pos hv]; rfl
  · rw [dif_neg hv,if_neg hv]

noncomputable def copy (U : Tables N D K) : Extended N s D 4 K
  | .inl v => fun x f =>
      let a : Letter := if h : v = N.pos s then f ⟨.inr (),h,trivial⟩ else 0
      U v (add N s v x a) (fun e => f ⟨.inl e.val,e.property⟩)
  | .inr () => fun x f => if f ⟨.inr (),trivial⟩ = pick N s x then 1 else 0

theorem copy_eval (U : Tables N D K) (w : Word) :
    grouped (grow N s).G (full N D 4) (copy N s D U) (view (grow N s) w) =
    grouped N.G D U (view N w) := by
  rw [separate]
  unfold grouped
  apply Finset.sum_congr rfl
  intro f _
  rw [Fintype.sum_eq_single (fun _ => w s)]
  · change core N s D 4 (copy N s D U) w f _ * (if w s = w s then 1 else 0) = _
    rw [if_pos rfl,mul_one]
    apply Finset.prod_congr rfl
    intro v _
    simp only [trunk,copy]
    apply congrArg (fun z => U v z (fun e => f e.val))
    by_cases h : v = N.pos s
    · rw [dif_pos h]
      exact add_eq N s v w
    · rw [dif_neg h]
      funext k
      have hn : k.val ≠ s := fun e => h (e ▸ k.property.symm : v = N.pos s)
      simp only [add,dif_neg hn]
      rfl
  · intro u hu
    have ne : u () ≠ w s := by
      intro h
      apply hu
      funext t
      cases t
      exact h
    change _ * (if u () = w s then 1 else 0) = 0
    rw [if_neg ne,mul_zero]

theorem price : (∏ e : N.E ⊕ Unit, full N D d e) = (∏ e, D e) * d := by
  simp only [Fintype.prod_sum_type,Fintype.prod_unique,full,Sum.elim_inl,Sum.elim_inr]

theorem upper (h : Real N T p) : Real (grow N s) T (p*4) := by
  obtain ⟨D',hd,A,rfl,ha⟩ := (form N).mp h
  refine (form _).mpr ⟨full N D' 4,?_,copy N s D' A,price N D' 4,fun w => ?_⟩
  · rintro (e|e)
    · exact hd e
    · exact (by decide : 0 < 4)
  · rw [copy_eval,ha]

noncomputable def triple (x y z : Letter) : Word := ![x,y,z]
noncomputable def sample (x : Letter) (q : Letter × Letter) : Word :=
  if s = 0 then triple x q.1 q.2 else
  if s = 1 then triple q.1 x q.2 else triple q.1 q.2 x

theorem at_key (x : Letter) (q : Letter × Letter) : sample s x q s = x := by
  fin_cases s <;> rfl

theorem off_key (x y : Letter) (q : Letter × Letter) (k : Key) (h : k ≠ s) :
    sample s x q k = sample s y q k := by
  fin_cases s <;> fin_cases k <;> first | rfl | exact (h rfl).elim

theorem core_eq (U : Extended N s D d K) (x : Letter) (q : Letter × Letter)
    (f : Labels D) (u : Aux d) :
    core N s D d U (sample s x q) f u = core N s D d U (sample s 0 q) f u := by
  apply Finset.prod_congr rfl
  intro v _
  unfold trunk
  have h := unchanged N s (off_key s x 0 q) v
  exact congrArg (fun z => U (.inl v) z (old N.G (N.pos s) (fun _ => True)
      (fun _ _ => True) D (fun _ => d) v (fun e => f e.val) u)) h

end TriangleGap.Branch
namespace TriangleGap.Branch
open Attach
variable (N : Net) (s : Key) {K : Type*} [CommRing K] [Nontrivial K]
variable {T : Tensor K} {p : ℕ}

theorem bond (D : N.E → ℕ) (d : ℕ) (U : Extended N s D d K) (ht : cutsFour T)
    (hu : ∀ w, grouped (grow N s).G (full N D d) U (view (grow N s) w) = eval T w) :
    4 ≤ d := by
  let M : Matrix Letter (Letter × Letter) K := fun x q => eval T (sample s x q)
  have hm : M.rank = 4 := by
    fin_cases s
    · exact ht.1
    · exact ht.2.1
    · exact ht.2.2
  let P : Matrix Letter (Aux d) K := tip N s D d U
  let Q : Matrix (Aux d) (Letter × Letter) K := fun u q =>
    ∑ f, core N s D d U (sample s 0 q) f u
  have h : M = P * Q := by
    ext x q
    change eval T (sample s x q) = _
    rw [← hu,separate,at_key,Matrix.mul_apply,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    simp only [P,Q,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f _
    rw [core_eq,mul_comm]
  have hw := (Matrix.rank_mul_le_left P Q).trans P.rank_le_card_width
  rw [← h,hm] at hw
  simpa only [Aux,Fintype.card_fun,Fintype.card_unit,Fintype.card_fin,pow_one] using hw

theorem lower (ht : cutsFour T) (h : Real (grow N s) T p) :
    ∃ q d, Real N T q ∧ 4 ≤ d ∧ p = q*d := by
  obtain ⟨b,hb,U,hp,hu⟩ := (form _).mp h
  have ex : ∃ (D : N.E → ℕ) (d : ℕ), full N D d = b := by
    refine ⟨fun e => b (.inl e), b (.inr ()),?_⟩
    funext e
    rcases e with e|⟨⟩ <;> rfl
  obtain ⟨D,d,rfl⟩ := ex
  refine ⟨∏ e, D e,d,?_,bond N s D d U ht hu,hp.symm.trans (price N D d)⟩
  refine (form N).mpr ⟨D,fun e => hb (.inl e),fold N s D d U (fun _ => ⟨0,hb (.inr ())⟩),
    rfl,fun w => ?_⟩
  rw [fold_eval,hu]

theorem step (ht : cutsFour T) (h : Best N T p) : Best (grow N s) T (p*4) := by
  refine ⟨upper N s h.1,?_⟩
  intro r hr
  obtain ⟨q,d,hq,hd,rfl⟩ := lower N s ht hr
  exact Nat.mul_le_mul (h.2 q hq) hd

noncomputable def along : List Key → Net
  | [] => N
  | k :: ks => grow (along ks) k

theorem paths (ks : List Key) (ht : cutsFour T) (h : Best N T p) :
    Best (along N ks) T (p * 4^ks.length) := by
  induction ks with
  | nil => simpa [along] using h
  | cons k ks ih =>
    rw [along,List.length_cons,pow_succ,← Nat.mul_assoc]
    exact step _ k ht ih

open Bridge
variable (i j k : ℕ)
noncomputable def ringNet : Net where
  V := Vtx i j k
  E := Edge i j k
  G := inc
  pos := ![none,some none,some (some none)]

noncomputable def inward (v : Vtx i j k) : Box (ringNet i j k) v → Phys v :=
  match v with
  | none => fun x => x ⟨0,rfl⟩
  | some none => fun x => x ⟨1,rfl⟩
  | some (some none) => fun x => x ⟨2,rfl⟩
  | some (some (some _)) => fun _ => ()

noncomputable def outward (v : Vtx i j k) : Phys v → Box (ringNet i j k) v :=
  match v with
  | none => fun x _ => x
  | some none => fun x _ => x
  | some (some none) => fun x _ => x
  | some (some (some _)) => fun _ _ => 0

theorem inward_ok (w : Word) (v : Vtx i j k) :
    inward i j k v (view (ringNet i j k) w v) = input (w 0) (w 1) (w 2) v := by
  rcases v with _|(_|(_|_)) <;> rfl

theorem outward_ok (x y z : Letter) (v : Vtx i j k) :
    outward i j k v (input x y z v) = view (ringNet i j k) (triple x y z) v := by
  funext a
  obtain ⟨t,rfl⟩ := a
  fin_cases t <;> rfl

omit [Nontrivial K] in
theorem ring_iff : Real (ringNet i j k) T p ↔ OrdinaryRep i j k T p := by
  rw [form,ordinary_grouped]
  constructor
  · rintro ⟨d,hd,U,hp,h⟩
    refine ⟨d,hd,fun v x => U v (outward i j k v x),hp,fun x y z => ?_⟩
    refine Eq.trans ?_ (h (triple x y z))
    unfold grouped
    apply Finset.sum_congr rfl
    intro f _
    apply Finset.prod_congr rfl
    intro v _
    simp only [outward_ok]
    rfl
  · rintro ⟨d,hd,U,hp,h⟩
    refine ⟨d,hd,fun v x => U v (inward i j k v x),hp,fun w => ?_⟩
    refine Eq.trans ?_ (h (w 0) (w 1) (w 2))
    unfold grouped
    apply Finset.sum_congr rfl
    intro f _
    apply Finset.prod_congr rfl
    intro v _
    simp only [inward_ok]
    rfl

theorem branched_threshold (ks : List Key) (R : Type*) [CommRing R] [Nontrivial R]
    (hi : i ≤ k) (hj : j ≤ k) :
    Best (along (ringNet i j k) ks) (epr R)
      (2^(i+1+(j+1)+min (k+1) (i+1+(j+1))) * 4^ks.length) ∧
    Best (along (ringNet i j k) ks) (diagonal R) (4^(i+1+(j+1)) * 4^ks.length) ∧
    (2^(i+1+(j+1)+min (k+1) (i+1+(j+1))) * 4^ks.length <
      (4:ℕ)^(i+1+(j+1)) * 4^ks.length ↔ k+1 < i+1+(j+1)) := by
  obtain ⟨he,hd,be,bd,lt⟩ := raw_threshold R (Nat.succ_pos i) (Nat.succ_pos j)
    (Nat.succ_pos k) (Nat.succ_le_succ hi) (Nat.succ_le_succ hj)
  refine ⟨paths _ ks he ?_,paths _ ks hd ?_,?_⟩
  · simpa only [Best,ring_iff,RawBest] using be
  · simpa only [Best,ring_iff,RawBest] using bd
  · exact (Nat.mul_lt_mul_right (by positivity : 0 < (4:ℕ)^ks.length)).trans lt

noncomputable def hub : Net where
  V := Unit
  E := Empty
  pos := fun _ => ()
  G := fun _ _ => False

omit [Nontrivial K] in
theorem hub_best (S : Tensor K) : Best hub S 1 := by
  constructor
  · let A : Tables hub (fun _ => 1) K := fun _ x _ =>
      eval S (fun k => x ⟨k,rfl⟩)
    refine (form hub).mpr ⟨fun _ => 1,fun _ => Nat.zero_lt_one,A,?_,?_⟩
    · simp
    · intro w
      unfold grouped
      change (∑ f : (Empty → Fin 1), ∏ v : Unit, _) = _
      rw [Fintype.sum_unique,Fintype.prod_unique]
      rfl
  · intro q h
    obtain ⟨D,hd,_,rfl,_⟩ := (form hub).mp h
    exact Finset.prod_pos (fun e _ => hd e)

theorem tripod (ks : List Key) (ht : cutsFour T) :
    Best (along hub ks) T (4^ks.length) := by
  simpa only [one_mul] using paths hub ks ht (hub_best T)

omit [Nontrivial K] in
theorem decorated (r : N.V) {H J : Type} [Fintype H] [Fintype J]
    [DecidableEq H] [DecidableEq J] (hit : J → Prop) (extra : H → J → Prop)
    (h : Best N T p) :
    Opt (join N.G r hit extra)
      (extend (H := H) (X := Box N) (fun x => eval T (readWord N x))) p :=
  (optimum_iff N.G r hit extra).mpr h

end TriangleGap.Branch
