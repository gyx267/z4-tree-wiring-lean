import Branches
noncomputable section
open scoped BigOperators
open WireGraph
namespace TriangleGap.Branch
open Attach

variable (N : Net)
structure Cut (N : Net) where
  s : Key
  A : N.V → Prop
  C : Finset N.E
  L : N.E → Prop
  place : ∀ k, A (N.pos k) ↔ k = s
  wall : ∀ v e, N.G v e → e ∉ C → (A v ↔ L e)

open scoped Classical
variable (c : Cut N) (D : N.E → ℕ)
abbrev Shared := (e : {e // e ∈ c.C}) → Fin (D e.val)
abbrev Rest := {e // e ∉ c.C}
abbrev LeftL := (e : {e : Rest N c // c.L e.val}) → Fin (D e.val.val)
abbrev RightL := (e : {e : Rest N c // ¬c.L e.val}) → Fin (D e.val.val)

noncomputable def splitLabels : Labels D ≃ Shared N c D × (LeftL N c D × RightL N c D) :=
  (Equiv.piEquivPiSubtypeProd (fun e => e ∈ c.C) (fun e => Fin (D e))).trans
    (Equiv.prodCongr (Equiv.refl _)
      (Equiv.piEquivPiSubtypeProd (fun e : Rest N c => c.L e.val) (fun e => Fin (D e.val))))

noncomputable def stitch (a : Shared N c D) (l : LeftL N c D) (r : RightL N c D) :=
  (splitLabels N c D).symm (a,l,r)

theorem stitch_eq (a : Shared N c D) (l : LeftL N c D) (r : RightL N c D) :
    (fun e : {e // e ∈ c.C} => stitch N c D a l r e.val) = a ∧
    (fun e : {e : Rest N c // c.L e.val} => stitch N c D a l r e.val.val) = l ∧
    (fun e : {e : Rest N c // ¬c.L e.val} => stitch N c D a l r e.val.val) = r := by
  have h := (splitLabels N c D).apply_symm_apply (a,l,r)
  exact ⟨congrArg Prod.fst h,congrArg (fun z => z.2.1) h,congrArg (fun z => z.2.2) h⟩

noncomputable def ports (v : N.V) (f : Labels D) : Ports N.G D v := fun e => f e.val

theorem port_eq (a : Shared N c D) (l l' : LeftL N c D) (r r' : RightL N c D)
    (v : N.V) (hl : c.A v → l = l') (hr : ¬c.A v → r = r') :
    ports N D v (stitch N c D a l r) = ports N D v (stitch N c D a l' r') := by
  obtain ⟨u,b,d⟩ := stitch_eq N c D a l r
  obtain ⟨u',b',d'⟩ := stitch_eq N c D a l' r'
  funext e
  by_cases he : e.val ∈ c.C
  · exact congrFun (u.trans u'.symm) ⟨e.val,he⟩
  have h := c.wall v e.val e.property he
  by_cases hv : c.A v
  · exact congrFun (b.trans ((hl hv).trans b'.symm)) ⟨⟨e.val,he⟩,h.mp hv⟩
  · exact congrFun (d.trans ((hr hv).trans d'.symm)) ⟨⟨e.val,he⟩,mt h.mpr hv⟩

variable {K : Type*} [CommRing K] [Nontrivial K] {T : Tensor K}

theorem cut_bound (hd : ∀ e, 0 < D e) (U : Tables N D K) (ht : cutsFour T)
    (hu : ∀ w, grouped N.G D U (view N w) = eval T w) :
    4 ≤ ∏ e ∈ c.C, D e := by
  let M : Matrix Letter (Letter × Letter) K := fun x q => eval T (sample c.s x q)
  have hm : M.rank = 4 := by
    unfold M
    generalize c.s = k
    fin_cases k
    · exact ht.1
    · exact ht.2.1
    · exact ht.2.2
  let l₀ : LeftL N c D := fun e => ⟨0,hd _⟩
  let r₀ : RightL N c D := fun e => ⟨0,hd _⟩
  let F := fun x q a l r v => U v (view N (sample c.s x q) v)
    (ports N D v (stitch N c D a l r))
  let P : Matrix Letter (Shared N c D) K := fun x a =>
    ∑ l, ∏ v : {v // c.A v}, F x (0,0) a l r₀ v.val
  let Q : Matrix (Shared N c D) (Letter × Letter) K := fun a q =>
    ∑ r, ∏ v : {v // ¬c.A v}, F 0 q a l₀ r v.val
  have h : M = P * Q := by
    ext x q
    change eval T (sample c.s x q) = _
    rw [← hu,grouped,← Equiv.sum_comp (splitLabels N c D).symm,
      Fintype.sum_prod_type,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro a _
    simp only [P,Q,Fintype.sum_prod_type,Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro r _
    change (∏ v, F x q a l r v) = _
    rw [← Fintype.prod_subtype_mul_prod_subtype c.A]
    apply congrArg₂ (· * ·)
    · apply Finset.prod_congr rfl
      intro v _
      unfold F
      apply congrArg₂ (U v.val)
      · funext k
        have hv : c.A (N.pos k.val) := k.property.symm ▸ v.property
        change sample _ _ _ k.val = sample _ _ _ k.val
        rw [(c.place _).mp hv,at_key,at_key]
      · exact port_eq N c D a l l r r₀ v.val (fun _ => rfl) (fun h => (h v.property).elim)
    · apply Finset.prod_congr rfl
      intro v _
      unfold F
      apply congrArg₂ (U v.val)
      · funext k
        have hv : ¬c.A (N.pos k.val) := k.property.symm ▸ v.property
        exact off_key c.s x 0 q k.val (mt (c.place _).mpr hv)
      · exact port_eq N c D a l l₀ r r v.val (fun h => (v.property h).elim) (fun _ => rfl)
  have hw := (Matrix.rank_mul_le_left P Q).trans P.rank_le_card_width
  rw [← h,hm] at hw
  rw [Finset.prod_subtype c.C (p := fun e => e ∈ c.C) (fun _ => Iff.rfl) D]
  simpa only [Shared,Fintype.card_pi,Fintype.card_fin] using hw

variable {b p : ℕ}
theorem packing (cuts : Fin b → Cut N)
    (hdj : (Finset.univ : Finset (Fin b)).toSet.PairwiseDisjoint (fun i => (cuts i).C))
    (ht : cutsFour T) (hr : Real N T p) : 4^b ≤ p := by
  obtain ⟨d,hd,U,rfl,hU⟩ := (form _).mp hr
  let S := Finset.univ.biUnion (fun i => (cuts i).C)
  have h : 4^b ≤ ∏ e ∈ S, d e := by
    unfold S
    rw [Finset.prod_biUnion hdj]
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      (Finset.prod_le_prod (s := (Finset.univ : Finset (Fin b))) (f := fun _ => (4:ℕ))
        (fun _ _ => Nat.zero_le _) (fun i _ => cut_bound N (cuts i) d hd U ht hU))
  have hpos : 0 < ∏ e ∈ Finset.univ \ S, d e := Finset.prod_pos (fun e _ => hd e)
  have eq := Finset.prod_sdiff (Finset.subset_univ S) (f := d)
  exact h.trans ((Nat.le_mul_of_pos_left _ hpos).trans_eq eq)

inductive Fed (S : Finset N.E) (color : N.E → Key) : N.E → Prop
  | start (e : N.E) (he : e ∈ S) (h : N.G (N.pos (color e)) e) : Fed S color e
  | next (e f : N.E) (v : N.V) (hf : Fed S color f) (he : e ∈ S)
      (h : color e = color f) (a : N.G v e) (b : N.G v f) : Fed S color e

structure Route (N : Net) where
  S : Finset N.E
  color : N.E → Key
  root : N.V
  supply : ∀ e ∈ S, Fed N S color e
  deliver : ∀ k, N.pos k = root ∨ ∃ e ∈ S, N.G root e ∧ color e = k

variable (r : Route N)
noncomputable def size (e : N.E) := if e ∈ r.S then 4 else 1
noncomputable def code (w : Word) : Labels (size N r) :=
  fun e => ⟨if e ∈ r.S then (w (r.color e)).val else 0,by
    by_cases h : e ∈ r.S
    · simpa only [size,h,if_true] using (w (r.color e)).isLt
    · simp [size,h]⟩

noncomputable def Compatible (v : N.V) (x : Box N v) (g : Ports N.G (size N r) v) (w : Word) :=
  view N w v = x ∧ ports N (size N r) v (code N r w) = g

theorem read_edge (e : N.E) (h : e ∈ r.S) (v : N.V) (a : N.G v e)
    {w z : Word} {f : Labels (size N r)}
    (hz : Compatible N r v (view N w v) (ports N (size N r) v f) z) :
    (f e).val = (z (r.color e)).val := by
  have hh : code N r z e = f e := congrFun hz.2 ⟨e,a⟩
  rw [← hh]
  simp [code,h]

theorem unique_labels (w : Word) (f : Labels (size N r))
    (h : ∀ v, ∃ z, Compatible N r v (view N w v) (ports N (size N r) v f) z) :
    f = code N r w := by
  have chain : ∀ e, Fed N r.S r.color e → (f e).val = (w (r.color e)).val := by
    intro e he
    induction he with
    | start e he hv =>
      obtain ⟨z,hz⟩ := h (N.pos (r.color e))
      have key : z (r.color e) = w (r.color e) := congrFun hz.1 ⟨_,rfl⟩
      rw [read_edge N r e he _ hv hz,key]
    | next e g v hg he hc a b ih =>
      obtain ⟨z,hz⟩ := h v
      have gS : g ∈ r.S := by cases hg <;> assumption
      rw [read_edge N r e he v a hz,hc,← read_edge N r g gS v b hz,ih]
  funext e
  apply Fin.ext
  by_cases he : e ∈ r.S
  · simpa only [code,he,if_true] using chain e (r.supply e he)
  · have ht := (f e).isLt
    simp [size,he] at ht
    simp [code,he,ht]

theorem read_center {w z : Word}
    (hz : Compatible N r r.root (view N w r.root) (ports N (size N r) r.root (code N r w)) z) :
    z = w := by
  funext k
  rcases r.deliver k with hk | ⟨e,he,ha,hk⟩
  · exact congrFun hz.1 ⟨k,hk⟩
  · have h := read_edge N r e he r.root ha hz
    apply Fin.ext
    simpa only [code,he,if_true,hk] using h.symm

omit [Nontrivial K] in
noncomputable def table (T : Tensor K) : Tables N (size N r) K :=
  fun v x g =>
    if h : ∃ z, Compatible N r v x g z then
      if v = r.root then eval T h.choose else 1
    else 0

omit [Nontrivial K] in
theorem table_eval (S : Tensor K) (w : Word) :
    grouped N.G (size N r) (table N r S) (view N w) = eval S w := by
  unfold grouped
  rw [Fintype.sum_eq_single (code N r w)]
  · have h (v : N.V) : ∃ z, Compatible N r v (view N w v)
        (ports N (size N r) v (code N r w)) z := ⟨w,rfl,rfl⟩
    rw [Finset.prod_eq_single r.root]
    · change table N r S r.root _ (ports N (size N r) _ (code N r w)) = _
      rw [table,dif_pos (h _),if_pos rfl,read_center N r (h _).choose_spec]
    · intro v _ hv
      change table N r S v _ (ports N (size N r) _ (code N r w)) = _
      rw [table,dif_pos (h _),if_neg hv]
    · simp
  · intro f hf
    have ht := mt (unique_labels N r w f) hf
    obtain ⟨v,hv⟩ := not_forall.mp ht
    apply Finset.prod_eq_zero (Finset.mem_univ v)
    change table N r S v _ (ports N (size N r) v f) = _
    rw [table,dif_neg hv]

omit [Nontrivial K] in
theorem routing (S : Tensor K) : Real N S (4^r.S.card) := by
  refine (form _).mpr ⟨size N r,?_,table N r S,?_,table_eval N r S⟩
  · intro e
    unfold size
    split <;> decide
  · simp only [size,← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
      Finset.prod_const]

theorem matched (cuts : Fin r.S.card → Cut N)
    (hdj : (Finset.univ : Finset (Fin r.S.card)).toSet.PairwiseDisjoint (fun i => (cuts i).C))
    (ht : cutsFour T) : Best N T (4^r.S.card) :=
  ⟨routing N r T,fun _ => packing N cuts hdj ht⟩

end TriangleGap.Branch
