import CycleBridge
noncomputable section
open scoped BigOperators
open WireGraph
namespace TriangleGap.Attach
variable {V E H J : Type}
variable (G : V → E → Prop) (root : V) (hit : J → Prop) (extra : H → J → Prop)

noncomputable def join : (V ⊕ H) → (E ⊕ J) → Prop
  | .inl v,.inl e => G v e
  | .inl v,.inr j => v = root ∧ hit j
  | .inr _,.inl _ => False
  | .inr h,.inr j => extra h j

noncomputable def physical (X : V → Type) : (V ⊕ H) → Type
  | .inl v => X v
  | .inr _ => Unit

noncomputable def extend {X : V → Type} (T : (∀ v, X v) → K) (x : ∀ v : V ⊕ H, physical X v) :=
  T (fun v => x (.inl v))

variable (D : E → ℕ) (F : J → ℕ)
abbrev Ports {V E : Type} (G : V → E → Prop) (D : E → ℕ) (v : V) :=
  (e : {e // G v e}) → Fin (D e.val)
noncomputable def old (v : V) (s : Ports G D v) (u : Labels F) :
    Ports (join G root hit extra) (Sum.elim D F) (.inl v)
  | ⟨.inl e,h⟩ => s ⟨e,h⟩
  | ⟨.inr j,_⟩ => u j

noncomputable def new (h : H) (u : Labels F) :
    Ports (join G root hit extra) (Sum.elim D F) (.inr h)
  | ⟨.inl _,p⟩ => False.elim p
  | ⟨.inr j,_⟩ => u j

theorem not_root (v : V) (hv : v ≠ root) (s : Ports G D v) (u w : Labels F) :
    old G root hit extra D F v s u = old G root hit extra D F v s w := by
  funext e
  rcases e with ⟨e|j,p⟩
  · rfl
  · exact False.elim (hv p.1)

variable {X : V → Type} {K : Type*} [CommSemiring K]
variable [Fintype H] [Fintype J] [DecidableEq J] [DecidableEq V]

noncomputable def absorb
    (U : GroupLocal (join G root hit extra) (physical X) K (Sum.elim D F))
    (u₀ : Labels F) : GroupLocal G X K D :=
  fun v x s =>
    if v = root then
      ∑ u : Labels F, U (.inl v) x (old G root hit extra D F v s u) *
        ∏ h, U (.inr h) () (new G root hit extra D F h u)
    else U (.inl v) x (old G root hit extra D F v s u₀)

variable [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype E] [DecidableEq E] [Fintype H] in
theorem root_sum (A : V → Labels F → K) (B : Labels F → K)
    (u₀ : Labels F) (ha : ∀ v, v ≠ root → ∀ u, A v u = A v u₀) :
    (∑ u, (∏ v, A v u)*B u) =
    ∏ v, if v = root then ∑ u, A v u * B u else A v u₀ := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ root)]
  simp only [if_true, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ root), mul_right_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro v hv
  have h := (Finset.mem_erase.mp hv).1
  rw [if_neg h,ha v h]


theorem absorb_eval
    (U : GroupLocal (join G root hit extra) (physical X) K (Sum.elim D F))
    (u₀ : Labels F) :
    grouped (join G root hit extra) (Sum.elim D F) U =
    extend (H := H) (grouped G D (absorb G root hit extra D F U u₀)) := by
  funext x
  unfold extend grouped
  rw [Bridge.sum_split (Sum.elim D F)]
  apply Finset.sum_congr rfl
  intro f _
  let A := fun v u => U (.inl v) (x (.inl v))
    (old G root hit extra D F v (fun e => f e.val) u)
  let B := fun u => ∏ h, U (.inr h) () (new G root hit extra D F h u)
  have ha : ∀ v, v ≠ root → ∀ u, A v u = A v u₀ := by
    intro v hv u
    unfold A
    rw [not_root G root hit extra D F v hv _ u u₀]
  refine Eq.trans ?_ (root_sum root F A B u₀ ha)
  apply Finset.sum_congr rfl
  intro u _
  rw [Fintype.prod_sum_type]
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro v _
    unfold A
    apply congrArg (U (.inl v) (x (.inl v)))
    funext e
    rcases e with ⟨e|e,h⟩ <;> rfl
  · unfold B
    apply Finset.prod_congr rfl
    intro h _
    apply congrArg (U (.inr h) ())
    funext e
    rcases e with ⟨e|e,p⟩
    · exact False.elim p
    · rfl

noncomputable def pad (U : GroupLocal G X K D) :
    GroupLocal (join G root hit extra) (physical X) K (Sum.elim D (fun _ => 1))
  | .inl v => fun x g => U v x (fun e => g ⟨.inl e.val,e.property⟩)
  | .inr _ => fun _ _ => 1

theorem pad_eval (U : GroupLocal G X K D) :
    grouped (join G root hit extra) _ (pad G root hit extra D U) =
    extend (H := H) (grouped G D U) := by
  rw [absorb_eval G root hit extra D (fun _ => 1) _ (fun _ => 0)]
  have hp : absorb G root hit extra D (fun _ => 1)
      (pad G root hit extra D U) (fun _ => 0) = U := by
    funext v x s
    simp [absorb,pad,old,Fintype.sum_unique]
  rw [hp]

noncomputable def Rep (G : V → E → Prop) (T : (∀ v, X v) → K) (p : ℕ) :=
  ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
    (L : Layout V E W) (U : RawLocal L G X K), productCost L = p ∧ raw L G U = T

omit [Fintype H] [Fintype J] [DecidableEq J] in
theorem rep_iff {T : (∀ v, X v) → K} {p : ℕ} :
    Rep G T p ↔ ∃ (D : E → ℕ) (_ : ∀ e, 0 < D e) (A : GroupLocal G X K D),
       (∏ e, D e) = p ∧ grouped G D A = T := by
  constructor
  · rintro ⟨W,fw,dw,L,U,rfl,rfl⟩
    exact ⟨_,width_pos L,pack L G U,(product_eq L).symm,(WireGraph.normalize L G U).symm⟩
  · rintro ⟨D,h,A,rfl,rfl⟩
    let L := single V D h
    have hw : width L = D := single_width D h
    have he : ∃ B : GroupLocal G X K (width L), grouped G (width L) B = grouped G D A :=
      by rw [hw]; exact ⟨A,rfl⟩
    obtain ⟨U,hu⟩ := (fixed_layout L G _).mpr he
    exact ⟨_,inferInstance,inferInstance,L,U,by rw [product_eq,hw],hu⟩


variable [DecidableEq H]
variable {T : (∀ v, X v) → K} {p : ℕ}

theorem insert (h : Rep G T p) :
    Rep (join G root hit extra) (extend (H := H) T) p := by
  obtain ⟨d,hd,U,rfl,rfl⟩ := (rep_iff G).mp h
  apply (rep_iff _).mpr
  refine ⟨Sum.elim d (fun _ => 1),?_,pad G root hit extra d U,?_,pad_eval G root hit extra d U⟩
  · rintro (e|j)
    · exact hd e
    · exact Nat.zero_lt_one
  · simp [Fintype.prod_sum_type]

theorem remove (h : Rep (join G root hit extra) (extend (H := H) T) p) :
    ∃ q, Rep G T q ∧ q ≤ p := by
  obtain ⟨d,hd,U,rfl,hU⟩ := (rep_iff _).mp h
  have ds : ∃ (d₀ : E → ℕ) (f : J → ℕ), Sum.elim d₀ f = d := by
    refine ⟨fun e => d (.inl e),fun j => d (.inr j),?_⟩
    funext e
    cases e <;> rfl
  obtain ⟨d₀,f,rfl⟩ := ds
  let u : Labels f := fun j => ⟨0,hd (.inr j)⟩
  refine ⟨∏ e, d₀ e,(rep_iff G).mpr ⟨d₀,fun e => hd (.inl e),
    absorb G root hit extra d₀ f U u,rfl,?_⟩,?_⟩
  · rw [absorb_eval G root hit extra d₀ f U u] at hU
    funext x
    let y : (v : V ⊕ H) → physical X v := fun v =>
      match v with
      | .inl i => x i
      | .inr _ => ()
    exact congrFun hU y
  · rw [Fintype.prod_sum_type]
    have hp : 0 < ∏ j, f j := Finset.prod_pos (fun j _ => hd (.inr j))
    exact Nat.le_mul_of_pos_right _ hp

theorem budget_iff :
    (∃ q, Rep (join G root hit extra) (extend (H := H) T) q ∧ q ≤ p) ↔
    ∃ q, Rep G T q ∧ q ≤ p := by
  constructor
  · rintro ⟨q,h,le⟩
    obtain ⟨r,h',le'⟩ := remove G root hit extra h
    exact ⟨r,h',le'.trans le⟩
  · rintro ⟨q,h,le⟩
    exact ⟨q,insert G root hit extra h,le⟩

noncomputable def Opt (G : V → E → Prop) (S : (∀ v, X v) → K) (d : ℕ) :=
  Rep G S d ∧ ∀ q, Rep G S q → d ≤ q

theorem optimum_iff :
    Opt (join G root hit extra) (extend (H := H) T) p ↔ Opt G T p := by
  constructor
  · intro h
    have lo : ∀ q, Rep G T q → p ≤ q := fun q hq => h.2 q (insert G root hit extra hq)
    obtain ⟨q,hq,le⟩ := remove G root hit extra h.1
    exact ⟨(le_antisymm le (lo q hq)) ▸ hq,lo⟩
  · intro h
    refine ⟨insert G root hit extra h.1,?_⟩
    intro q hq
    obtain ⟨r,hr,le⟩ := remove G root hit extra hq
    exact (h.2 r hr).trans le

open Bridge
variable {i j k : ℕ}

noncomputable def target (i j k : ℕ) (S : Fin 4 → Fin 4 → Fin 4 → K)
    (x : (v : Vtx i j k) → Phys v) :=
  S (x none) (x (some none)) (x (some (some none)))

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    [Fintype H] [Fintype J] [DecidableEq J] [DecidableEq H] in
theorem cycle_rep (S : Fin 4 → Fin 4 → Fin 4 → K) :
    Rep inc (target i j k S) p ↔ OrdinaryRep i j k S p := by
  constructor
  · rintro ⟨W,fw,dw,L,U,he,h⟩
    exact ⟨W,fw,dw,L,U,he,fun x y z => congrFun h (input x y z)⟩
  · rintro ⟨W,fw,dw,L,U,he,h⟩
    refine ⟨W,fw,dw,L,U,he,?_⟩
    funext x
    have heq := h (x none) (x (some none)) (x (some (some none)))
    rw [input_eta] at heq
    exact heq

theorem decorated_cycle (v : Vtx i j k) (S : Fin 4 → Fin 4 → Fin 4 → K) :
    Opt (join inc v hit extra) (extend (H := H) (target i j k S)) p ↔ RawBest i j k S p := by
  rw [optimum_iff]
  simp only [Opt,cycle_rep,RawBest]

theorem decorated_threshold (v : Vtx i j k) (R : Type*) [CommRing R] [Nontrivial R]
    (ik : i ≤ k) (jk : j ≤ k) :
    cutsFour (epr R) ∧ cutsFour (diagonal R) ∧
    Opt (join inc v hit extra) (extend (H := H) (target i j k (epr R)))
      (2^(i+1+(j+1)+min (k+1) (i+1+(j+1)))) ∧
    Opt (join inc v hit extra) (extend (H := H) (target i j k (diagonal R)))
      (4^(i+1+(j+1))) ∧
    (2^(i+1+(j+1)+min (k+1) (i+1+(j+1))) < (4:ℕ)^(i+1+(j+1)) ↔ k+1 < i+1+(j+1)) := by
  rw [decorated_cycle,decorated_cycle]
  exact raw_threshold R (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _)
    (Nat.succ_le_succ ik) (Nat.succ_le_succ jk)


/- Two-point counterexample. A new degree-two site connects the old isolated pair. -/
namespace TwoPoint
noncomputable def isolated : Bool → Empty → Prop := fun _ _ => False
noncomputable def path : Bool ⊕ Unit → Bool → Prop
  | .inl b,e => b = e
  | .inr _,_ => True

abbrev bit (_ : Bool) := Fin 2
noncomputable def delta (R : Type*) [CommSemiring R] (x : ∀ b, bit b) : R :=
  if x true = x false then 1 else 0

variable (R : Type*) [CommSemiring R]
theorem impossible [Nontrivial R] (d : ℕ) : ¬ Rep isolated (delta R) d := by
  intro h
  obtain ⟨D,_,U,_,eq⟩ := (rep_iff _).mp h
  let r := fun b t => U b t (fun e => Empty.elim e.val)
  have val (i j : Fin 2) : r true i * r false j = if i = j then 1 else 0 := by
    let x : ∀ b, bit b := fun b => if b then i else j
    have ht := congrFun eq x
    unfold grouped at ht
    rw [Fintype.sum_unique,Fintype.prod_bool] at ht
    have he (b : Bool) : (fun e : {e // isolated b e} => (default : Labels D) e.val) =
        (fun e : {e // isolated b e} => Empty.elim e.val : Ports isolated D b) := by
      funext e
      exact Empty.elim e.val
    rw [he true,he false] at ht
    exact ht
  have bad : (r true 0 * r false 0) * (r true 1 * r false 1) =
      (r true 0 * r false 1) * (r true 1 * r false 0) := by ac_rfl
  simp [val] at bad

noncomputable def witness :
    GroupLocal path (physical bit) R (fun _ => 2)
  | .inl b => fun x f => if f ⟨b,rfl⟩ = x then 1 else 0
  | .inr _ => fun _ f => if f ⟨true,trivial⟩ = f ⟨false,trivial⟩ then 1 else 0

theorem possible : Rep path (extend (H := Unit) (delta R)) 4 := by
  apply (rep_iff _).mpr
  refine ⟨fun _ => 2,fun _ => (by decide : 0 < 2),witness R,by rw [Fintype.prod_bool]; rfl,?_⟩
  funext x
  let g : Labels (fun _ : Bool => 2) := fun b => x (.inl b)
  unfold grouped
  rw [Fintype.sum_eq_single g]
  · simp [Fintype.prod_sum_type,Fintype.prod_unique,Fintype.prod_bool,witness,g,extend,delta]
  · intro f hf
    simp only [Fintype.prod_sum_type,Fintype.prod_bool,Fintype.prod_unique,witness]
    by_cases ht : f true = x (.inl true)
    · have hn : f false ≠ x (.inl false) := by
        intro h
        apply hf
        funext b
        cases b
        · exact h
        · exact ht
      simp [hn]
    · simp [ht]
end TwoPoint

end TriangleGap.Attach
