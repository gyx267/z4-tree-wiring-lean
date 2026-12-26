import Certificates
noncomputable section
open scoped BigOperators Classical
open WireGraph
namespace TriangleGap.Branch
open Attach

variable (N : Net) {K : Type*} [CommRing K] [Nontrivial K] {T U : Tensor K} {p q b : ℕ}

theorem double_pack (cuts : Fin b → Cut N)
    (load : ∀ e, (Finset.univ.filter fun i => e ∈ (cuts i).C).card ≤ 2)
    (ht : cutsFour T) (hr : Real N T p) : 2^b ≤ p := by
  obtain ⟨d,hd,A,rfl,hA⟩ := (form _).mp hr
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [← pow_mul,Nat.mul_comm,pow_mul,← Finset.prod_pow]
  have h : (4:ℕ)^b ≤ ∏ i, ∏ e ∈ (cuts i).C, d e := by
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      (Finset.prod_le_prod (s := (Finset.univ : Finset (Fin b))) (f := fun _ => (4:ℕ))
        (fun _ _ => Nat.zero_le _) (fun i _ => cut_bound N (cuts i) d hd A ht hA))
  refine h.trans ?_
  have aux (i : Fin b) : (∏ e ∈ (cuts i).C, d e) =
      ∏ e, if e ∈ (cuts i).C then d e else 1 := by
    rw [← Finset.prod_filter]
    simp
  simp_rw [aux]
  rw [Finset.prod_comm]
  apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
  intro e _
  rw [← Finset.prod_filter,Finset.prod_const]
  exact Nat.pow_le_pow_right (hd e) (load e)

noncomputable def zipLabels (d f : N.E → ℕ) :
    (Labels d × Labels f) ≃ Labels (fun e => d e * f e) where
  toFun x e := finProdFinEquiv (x.1 e,x.2 e)
  invFun y := (fun e => (@finProdFinEquiv (d e) (f e) |>.symm <| y e).1,
    fun e => (@finProdFinEquiv (d e) (f e) |>.symm <| y e).2)
  left_inv := by intro x; simp
  right_inv := by intro y; funext e; exact finProdFinEquiv.apply_symm_apply _

omit [Nontrivial K] in
theorem multiply (h : Real N T p) (g : Real N U q) :
    Real N (fun x y z => T x y z * U x y z) (p*q) := by
  obtain ⟨d,hd,A,rfl,hA⟩ := (form _).mp h
  obtain ⟨f,hf,B,rfl,hB⟩ := (form _).mp g
  let C : Tables N (fun e => d e * f e) K := fun v x u =>
    A v x (fun e => ((@finProdFinEquiv (d e.val) (f e.val)).symm (u e)).1) *
    B v x (fun e => ((@finProdFinEquiv (d e.val) (f e.val)).symm (u e)).2)
  refine (form _).mpr ⟨_,fun e => Nat.mul_pos (hd e) (hf e),C,Finset.prod_mul_distrib,?_⟩
  intro w
  change _ = eval T w * eval U w
  rw [← hA,← hB]
  unfold grouped
  rw [← Equiv.sum_comp (zipLabels N d f),Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  simp only [C,zipLabels,Equiv.coe_fn_mk,Equiv.symm_apply_apply,Finset.prod_mul_distrib]

structure Lane (N : Net) (a z : Key) where
  S : Finset N.E
  supply : ∀ e ∈ S, Fed N S (fun _ => a) e
  finish : N.pos a = N.pos z ∨ ∃ e ∈ S, N.G (N.pos z) e

variable {a z : Key} (l : Lane N a z) (u v : Letter → Fin 2)

noncomputable def bits (e : N.E) := if e ∈ l.S then 2 else 1
noncomputable def broadcast (t : Fin 2) : Labels (bits N l) := fun e =>
  ⟨if e ∈ l.S then t.val else 0,by
    by_cases h : e ∈ l.S
    · simpa only [bits,h,if_true] using t.isLt
    · simp [bits,h]⟩

noncomputable def test (i : N.V) (x : Box N i) (g : Ports N.G (bits N l) i) (t : Fin 2) :=
  (∀ h : N.pos a = i, u (x ⟨a,h⟩) = t) ∧
  (∀ h : N.pos z = i, v (x ⟨z,h⟩) = t) ∧
  ∀ e : {e // N.G i e}, e.val ∈ l.S → (g e).val = t.val

theorem signal (w : Word) (f : Labels (bits N l)) :
    (∀ i, ∃ t, test N l u v i (view N w i) (ports N (bits N l) i f) t) ↔
    f = broadcast N l (u (w a)) ∧ u (w a) = v (w z) := by
  constructor
  · intro h
    have chain : ∀ e, Fed N l.S (fun _ => a) e → (f e).val = (u (w a)).val := by
      intro e he
      induction he with
      | start e he ha =>
        obtain ⟨t,ht⟩ := h (N.pos a)
        exact (ht.2.2 ⟨e,ha⟩ he).trans (congrArg Fin.val (ht.1 rfl).symm)
      | next e g i hg he _ h₁ h₂ ih =>
        obtain ⟨t,ht⟩ := h i
        have gS : g ∈ l.S := by cases hg <;> assumption
        exact (ht.2.2 ⟨e,h₁⟩ he).trans (((ht.2.2 ⟨g,h₂⟩ gS).symm).trans ih)
    constructor
    · funext e
      apply Fin.ext
      by_cases he : e ∈ l.S
      · simpa only [broadcast,he,if_true] using chain e (l.supply e he)
      · have ht := (f e).isLt
        simp [bits,he] at ht
        simp [broadcast,he,ht]
    · obtain ⟨t,ht⟩ := h (N.pos z)
      refine Eq.trans ?_ (ht.2.1 rfl).symm
      rcases l.finish with ha | ⟨e,he,hg⟩
      · exact ht.1 ha
      · exact Fin.ext ((chain e (l.supply e he)).symm.trans (ht.2.2 ⟨e,hg⟩ he))
  · rintro ⟨rfl,eq⟩ i
    refine ⟨u (w a),fun _ => rfl,fun _ => eq.symm,?_⟩
    intro e he
    simp only [ports,broadcast,he,if_true]

theorem triple_eta (w : Word) : triple (w 0) (w 1) (w 2) = w := by
  funext k
  fin_cases k <;> rfl

omit [Nontrivial K] in
theorem lane_real (R : Type*) [CommRing R] (a z : Key) (l : Lane N a z) :
    Real N (fun x y t => if u (triple x y t a) = v (triple x y t z)
      then (1 : R) else 0) (2^l.S.card) := by
  let A : Tables N (bits N l) R := fun i x g =>
    if ∃ t, test N l u v i x g t then 1 else 0
  refine (form _).mpr ⟨bits N l,?_,A,?_,?_⟩
  · intro e
    unfold bits
    split <;> decide
  · simp only [bits,← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
      Finset.prod_const]
  · intro w
    unfold grouped eval
    simp only [A,triple_eta,Finset.prod_boole,Finset.mem_univ,forall_true_left]
    rw [Fintype.sum_eq_single (broadcast N l (u (w a)))]
    · by_cases h : u (w a) = v (w z)
      · exact (if_pos ((signal N l u v w (broadcast N l (u (w a)))).mpr ⟨rfl,h⟩)).trans (if_pos h).symm
      · exact (if_neg (fun t => h (((signal N l u v w (broadcast N l (u (w a)))).mp t).2))).trans (if_neg h).symm
    · intro f hf
      exact if_neg (fun h => hf (((signal N l u v w f).mp h).1))

theorem epr_routes (R : Type*) [CommRing R] (ab : Lane N 0 1) (ac : Lane N 0 2)
    (bc : Lane N 1 2) :
    Real N (epr R) (2^(ab.S.card + ac.S.card + bc.S.card)) := by
  have h := multiply N (multiply N (lane_real N eHi eHi R 0 1 ab)
    (lane_real N eLo eHi R 0 2 ac)) (lane_real N eLo eLo R 1 2 bc)
  rw [pow_add,pow_add]
  convert h using 1
  funext x y z
  change (if eHi x = eHi y ∧ eLo x = eHi z ∧ eLo y = eLo z then (1:R) else 0) =
    (if eHi x = eHi y then 1 else 0) * (if eLo x = eHi z then 1 else 0) *
      (if eLo y = eLo z then 1 else 0)
  split_ifs <;> simp_all

theorem epr_exact (R : Type*) [CommRing R] [Nontrivial R] (ab : Lane N 0 1)
    (ac : Lane N 0 2) (bc : Lane N 1 2)
    (cuts : Fin (ab.S.card + ac.S.card + bc.S.card) → Cut N)
    (load : ∀ e, (Finset.univ.filter fun i => e ∈ (cuts i).C).card ≤ 2) :
    Best N (epr R) (2^(ab.S.card + ac.S.card + bc.S.card)) :=
  ⟨epr_routes N R ab ac bc,fun _ => double_pack N cuts load (epr_cuts R)⟩

end TriangleGap.Branch
