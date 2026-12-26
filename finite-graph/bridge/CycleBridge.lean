import PathExpansion
noncomputable section
open scoped BigOperators
open WireGraph
namespace TriangleGap.Bridge
open Cycle
abbrev Edge (i j k : ℕ) := Fin (i+1) ⊕ Fin (j+1) ⊕ Fin (k+1)
abbrev Vtx (i j k : ℕ) := Option (Option (Option (Fin i ⊕ Fin j ⊕ Fin k)))
variable {K : Type*} {i j k : ℕ}

noncomputable def ends : Vtx i j k → Edge i j k × Edge i j k
  | none => (.inl 0,.inr (.inl 0))
  | some none => (.inl (Fin.last i),.inr (.inr 0))
  | some (some none) => (.inr (.inl (Fin.last j)),.inr (.inr (Fin.last k)))
  | some (some (some (.inl l))) => (.inl l.castSucc,.inl l.succ)
  | some (some (some (.inr (.inl l)))) => (.inr (.inl l.castSucc),.inr (.inl l.succ))
  | some (some (some (.inr (.inr l)))) => (.inr (.inr l.castSucc),.inr (.inr l.succ))

noncomputable def inc (v : Vtx i j k) (e : Edge i j k) :=
  e = (ends v).1 ∨ e = (ends v).2

theorem different (v : Vtx i j k) : (ends v).1 ≠ (ends v).2 := by
  have h {n : ℕ} (l : Fin n) : l.castSucc ≠ l.succ := by
    intro he
    have := congrArg Fin.val he
    simp at this
  rcases v with _|(_|(_|(l|l|l))) <;> simp [ends,h]

noncomputable def Phys : Vtx i j k → Type
  | none => Fin 4
  | some none => Fin 4
  | some (some none) => Fin 4
  | some (some (some _)) => Unit

noncomputable def input (x y z : Fin 4) : (v : Vtx i j k) → Phys v
  | none => x
  | some none => y
  | some (some none) => z
  | some (some (some _)) => ()

theorem input_eta (f : (v : Vtx i j k) → Phys v) :
    input (f none) (f (some none)) (f (some (some none))) = f := by
  funext v
  rcases v with _|(_|(_|p)) <;> rfl

abbrev Dims (i j k : ℕ) := Edge i j k → ℕ
abbrev Table (K : Type*) (d : Dims i j k) :=
  (v : Vtx i j k) → Phys v → Fin (d (ends v).1) → Fin (d (ends v).2) → K

noncomputable def fromTwo (d : Dims i j k) (v : Vtx i j k)
    (x : Fin (d (ends v).1)) (y : Fin (d (ends v).2))
    (e : {e // inc v e}) : Fin (d e.val) := by
  by_cases h : e.val = (ends v).1
  · exact Fin.cast (congrArg d h.symm) x
  · exact Fin.cast (congrArg d (e.property.resolve_left h).symm) y

noncomputable def tab (d : Dims i j k) (B : GroupLocal inc Phys K d) : Table K d :=
  fun v x u w => B v x (fromTwo d v u w)

noncomputable def loc (d : Dims i j k) (A : Table K d) : GroupLocal inc Phys K d :=
  fun v x f => A v x (f ⟨_,Or.inl rfl⟩) (f ⟨_,Or.inr rfl⟩)

theorem tab_loc (d : Dims i j k) (A : Table K d) : tab d (loc d A) = A := by
  funext v x u w
  simp [tab,loc,fromTwo,(different v).symm]

theorem loc_tab (d : Dims i j k) (B : GroupLocal inc Phys K d) : loc d (tab d B) = B := by
  funext v x f
  unfold loc tab
  apply congrArg (B v x)
  funext e
  obtain ⟨e,h⟩ := e
  rcases h with rfl|rfl <;> simp [fromTwo,(different v).symm]


noncomputable def dims (D : Dim i) (E : Dim j) (F : Dim k) : Dims i j k :=
  Sum.elim D (Sum.elim E F)

noncomputable def assemble
    (D : Dim i) (E : Dim j) (F : Dim k) (X : Inner K D) (Y : Inner K E) (Z : Inner K F)
    (A : Site K (D 0) (E 0)) (B : Site K (D (Fin.last i)) (F 0))
    (C : Site K (E (Fin.last j)) (F (Fin.last k))) : Table K (dims D E F)
  | none => A
  | some none => B
  | some (some none) => C
  | some (some (some (.inl t))) => fun _ => X t
  | some (some (some (.inr (.inl t)))) => fun _ => Y t
  | some (some (some (.inr (.inr t)))) => fun _ => Z t

theorem dims_surj (d : Dims i j k) :
    ∃ D E F, dims D E F = d := by
  refine ⟨fun l => d (.inl l), fun l => d (.inr (.inl l)), fun l => d (.inr (.inr l)), ?_⟩
  funext e
  rcases e with l|l|l <;> rfl

theorem assemble_eta (D : Dim i) (E : Dim j) (F : Dim k) (U : Table K (dims D E F)) :
    assemble D E F
      (fun l => U (some (some (some (.inl l)))) ())
      (fun l => U (some (some (some (.inr (.inl l))))) ())
      (fun l => U (some (some (some (.inr (.inr l))))) ())
      (U none) (U (some none)) (U (some (some none))) = U := by
  funext v x
  rcases v with _|(_|(_|(l|l|l))) <;> rfl

variable [CommSemiring K]

theorem sum_split {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (d : I ⊕ J → ℕ) (H : Labels d → K) :
    ∑ f, H f = ∑ g : (i : I) → Fin (d (.inl i)), ∑ h : (j : J) → Fin (d (.inr j)),
      H ((Equiv.sumPiEquivProdPi (fun x => Fin (d x))).symm (g,h)) := by
  symm
  rw [← Fintype.sum_prod_type' (fun g h =>
    H ((Equiv.sumPiEquivProdPi (fun x => Fin (d x))).symm (g,h)))]
  exact Fintype.sum_equiv (Equiv.sumPiEquivProdPi (fun x => Fin (d x))).symm _ _ (fun _ => rfl)

theorem price_split (D : Dim i) (E : Dim j) (F : Dim k) :
    ∏ e, dims D E F e = (∏ l, D l)*(∏ l, E l)*(∏ l, F l) := by
  simp only [Fintype.prod_sum_type,dims,Sum.elim_inl,Sum.elim_inr,mul_assoc]

theorem assemble_eval
    (D : Dim i) (E : Dim j) (F : Dim k) (X : Inner K D) (Y : Inner K E) (Z : Inner K F)
    (A : Site K (D 0) (E 0)) (B : Site K (D (Fin.last i)) (F 0))
    (C : Site K (E (Fin.last j)) (F (Fin.last k))) (x y z : Fin 4) :
    grouped inc (dims D E F) (loc _ (assemble D E F X Y Z A B C)) (input x y z) =
    value A B C (transfer D X) (transfer E Y) (transfer F Z) x y z := by
  rw [expand_value]
  unfold grouped
  rw [sum_split (dims D E F)]
  apply Finset.sum_congr rfl
  intro f _
  erw [sum_split (Sum.elim E F)]
  apply Finset.sum_congr rfl
  intro g _
  apply Finset.sum_congr rfl
  intro h _
  rw [Fintype.prod_option,Fintype.prod_option,Fintype.prod_option,
    Fintype.prod_sum_type,Fintype.prod_sum_type]
  simp only [weight,mul_assoc]
  rfl


/-- Ordinary wires, with exactly i, j, k internal sites and hence i+1,
j+1, k+1 bonds. The physical input is exhausted by input_eta. -/
noncomputable def OrdinaryRep (i j k : ℕ) (T : Fin 4 → Fin 4 → Fin 4 → K) (p : ℕ) :=
  ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
    (L : Layout (Vtx i j k) (Edge i j k) W) (U : RawLocal L inc Phys K),
    productCost L = p ∧ ∀ x y z, raw L inc U (input x y z) = T x y z

noncomputable def GroupedRep (i j k : ℕ) (T : Fin 4 → Fin 4 → Fin 4 → K) (p : ℕ) :=
  ∃ (d : Dims i j k) (_ : ∀ e, 0 < d e) (U : GroupLocal inc Phys K d),
    (∏ e, d e) = p ∧ ∀ x y z, grouped inc d U (input x y z) = T x y z

variable {p : ℕ} {T : Fin 4 → Fin 4 → Fin 4 → K}

theorem ordinary_grouped : OrdinaryRep i j k T p ↔ GroupedRep i j k T p := by
  constructor
  · rintro ⟨W,fw,dw,L,U,rfl,hu⟩
    exact ⟨width L,width_pos L,pack L inc U,(product_eq L).symm,
      fun x y z => by rw [← WireGraph.normalize]; exact hu x y z⟩
  · rintro ⟨d,hd,B,rfl,hb⟩
    let L := single (Vtx i j k) d hd
    have hw : width L = d := single_width d hd
    have h : ∃ U : GroupLocal inc Phys K (width L),
        grouped inc (width L) U = grouped inc d B := by rw [hw]; exact ⟨B,rfl⟩
    obtain ⟨A,ha⟩ := (fixed_layout L inc _).mpr h
    exact ⟨_,inferInstance,inferInstance,L,A,by rw [product_eq,hw],
      fun x y z => by rw [ha]; exact hb x y z⟩

theorem to_paths (h : GroupedRep i j k T p) :
    Realizes (i+1) (j+1) (k+1) T p := by
  obtain ⟨d,hd,B,rfl,hb⟩ := h
  obtain ⟨D,E,F,rfl⟩ := dims_surj d
  let U := tab _ B
  let X : Inner K D := fun l => U (some (some (some (.inl l)))) ()
  let Y : Inner K E := fun l => U (some (some (some (.inr (.inl l))))) ()
  let Z : Inner K F := fun l => U (some (some (some (.inr (.inr l))))) ()
  refine ⟨_,_,_,_,_,_,_,_,_,U none,U (some none),U (some (some none)),_,_,_,
    compress_route D X (fun t => hd (.inl t)),
    compress_route E Y (fun t => hd (.inr (.inl t))),
    compress_route F Z (fun t => hd (.inr (.inr t))),?_,(price_split D E F).symm⟩
  funext x y z
  rw [← assemble_eval]
  have he : assemble D E F X Y Z (U none) (U (some none)) (U (some (some none))) = U :=
    assemble_eta D E F U
  rw [he,show loc _ U = B from loc_tab _ B]
  exact hb x y z

theorem from_paths {m n l : ℕ} (h : Realizes m n l T p) :
    GroupedRep (m-1) (n-1) (l-1) T p := by
  obtain ⟨a,b,c,a',b',c',s,t,u,A,B,C,M,N,P,hm,hn,hl,rfl,rfl⟩ := h
  refine expand_route hm
    (fun m a a' s M => ∀ (A : Site K a b) (B : Site K a' c),
      GroupedRep (m-1) (n-1) (l-1) (value A B C M N P) (s*t*u)) ?_ A B
  intro i D X hd
  refine expand_route hn
    (fun n b b' t N => ∀ (C : Site K b' c') (A : Site K (D 0) b)
      (B : Site K (D (Fin.last i)) c), GroupedRep i (n-1) (l-1)
        (value A B C (transfer D X) N P) ((∏ x, D x)*t*u)) ?_ C
  intro j E Y he
  refine expand_route hl
    (fun l c c' u P => ∀ (C : Site K (E (Fin.last j)) c')
      (A : Site K (D 0) (E 0)) (B : Site K (D (Fin.last i)) c), GroupedRep i j (l-1)
        (value A B C (transfer D X) (transfer E Y) P) ((∏ x, D x)*(∏ x, E x)*u)) ?_
  intro k F Z hf C' A' B'
  refine ⟨dims D E F,?_,loc _ (assemble D E F X Y Z A' B' C'),price_split D E F,
    assemble_eval D E F X Y Z A' B' C'⟩
  rintro (x|x|x)
  · exact hd x
  · exact he x
  · exact hf x

theorem exact_bridge :
    OrdinaryRep i j k T p ↔ Realizes (i+1) (j+1) (k+1) T p :=
  ordinary_grouped.trans ⟨to_paths,fun h => from_paths h⟩


noncomputable def RawBest (i j k : ℕ) (T : Fin 4 → Fin 4 → Fin 4 → K) (p : ℕ) :=
  OrdinaryRep i j k T p ∧ ∀ d, OrdinaryRep i j k T d → p ≤ d

theorem best_iff : RawBest i j k T p ↔ Best (i+1) (j+1) (k+1) T p := by
  simp only [RawBest,Best,exact_bridge]

theorem balanced_raw (h : ProductOptimum T p) : RawBest i i i T (p^(i+1)) :=
  best_iff.mpr (balanced (Nat.succ_pos _) h)

theorem unit_log (W : Type) [Fintype W] (L : Layout (Vtx i j k) (Edge i j k) W) :
    logCost L (fun _ => 1) = Real.log (productCost L) := by
  rw [log_eq,product_eq,Nat.cast_prod,Real.log_prod]
  · simp only [one_mul]
  · intro e _
    exact_mod_cast (width_pos L e).ne'

variable (R : Type*) [CommRing R] [Nontrivial R]
theorem raw_threshold {m n l : ℕ} (hm : 0 < m) (hn : 0 < n) (hl : 0 < l)
    (ml : m ≤ l) (nl : n ≤ l) :
    cutsFour (epr R) ∧ cutsFour (diagonal R) ∧
    RawBest (m-1) (n-1) (l-1) (epr R) (2^(m+n+min l (m+n))) ∧
    RawBest (m-1) (n-1) (l-1) (diagonal R) (4^(m+n)) ∧
    (2^(m+n+min l (m+n)) < (4:ℕ)^(m+n) ↔ l < m+n) := by
  simpa only [best_iff,Nat.sub_add_cancel hm,Nat.sub_add_cancel hn,Nat.sub_add_cancel hl]
    using sharp_threshold R hm hn hl ml nl

theorem no_raw_rank_formula (ik : i ≤ k) (jk : j ≤ k) (hs : k+1 < (i+1)+(j+1)) :
    ¬ ∃ f : ℕ → ℕ → ℕ → ℕ, ∀ S : Fin 4 → Fin 4 → Fin 4 → R,
      RawBest i j k S (f (flatA S).rank (flatB S).rank (flatC S).rank) := by
  simp only [best_iff]
  exact Cycle.no_rank_formula R (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _)
    (Nat.succ_le_succ ik) (Nat.succ_le_succ jk) hs

end TriangleGap.Bridge
