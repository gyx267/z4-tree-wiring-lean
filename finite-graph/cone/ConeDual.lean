import ConeCheck
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset
open scoped BigOperators
namespace TriangleGap.Cone9

abbrev Coeff := Fin 10 → ℝ

noncomputable def dot (g x : Coeff) := ∑ i, g i * x i
noncomputable def liftVec (v : Vec) : Coeff := fun i => coord v i.val
noncomputable def join (a : Fin 9 → ℝ) (t : ℝ) : Coeff := Fin.lastCases t a
noncomputable def cut (f : Form) : Coeff :=
  join (fun i => if f.1.testBit i.val then 1 else 0) (-(f.2 : ℝ))

theorem dot_join (g x : Fin 9 → ℝ) (t u : ℝ) :
    dot (join g t) (join x u) = (∑ i, g i * x i) + t*u := by
  unfold dot join
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.lastCases_last,Fin.lastCases_castSucc]

theorem cut_eval (f : Form) (r : Vec) :
    dot (cut f) (liftVec r) = (slack f r : ℝ) := by
  unfold dot cut join liftVec slack
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.lastCases_castSucc,Fin.lastCases_last,Fin.coe_castSucc,Fin.val_last,
    ite_mul,one_mul,zero_mul,select,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_add,
    Int.cast_ite,Int.cast_zero]
  simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Finset.univ_eq_empty,
    Finset.sum_empty,add_zero]
  rw [neg_mul,sub_eq_add_neg]

theorem cut_dot (f : Form) (x : Fin 9 → ℝ) :
    dot (cut f) (join x 1) = (∑ i ∈ edges f.1, x i) - f.2 := by
  rw [cut,dot_join,edges,Finset.sum_filter]
  simp only [ite_mul,one_mul,zero_mul,mul_one,sub_eq_add_neg]

theorem fromIndex {rs : Rows} {i : ℕ} (hi : i < rs.length) : row rs i ∈ rs := by
  simpa only [row,List.getElem?_eq_getElem hi,Option.getD_some] using List.getElem_mem hi

theorem toIndex {rs : Rows} {r : Vec} (hr : r ∈ rs) :
    ∃ i, i < rs.length ∧ row rs i = r := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  exact ⟨i,hi,by simp only [row,List.getElem?_eq_getElem hi,Option.getD_some]⟩

def NonnegOn (rs : Rows) (g : Coeff) := ∀ r ∈ rs, 0 ≤ dot g (liftVec r)

theorem rhs_nonneg {rs : Rows} {g : Coeff} (hg : NonnegOn rs g)
    (ts : Terms) (ht : ∀ t ∈ ts, t.1 < rs.length) :
    0 ≤ dot g (fun k => rhs rs ts k.val) := by
  induction ts with
  | nil => simp [dot,rhs]
  | cons t ts ih =>
    have hh := ih (fun u h => ht u (List.mem_cons_of_mem t h))
    have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) t.2) (hg _ (fromIndex (ht t (by simp))))
    refine (add_nonneg h hh).trans_eq ?_
    unfold dot
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp only [rhs,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul,liftVec]
    ring

theorem combination {old new : Rows} {g : Coeff} {f : Form} {c : Cert}
    (hg : NonnegOn new g)
    (ht : ∀ t ∈ c.parts, t.1 < new.length)
    (h : testPair old new f c = true)
    (hp : 0 < slack f (row old c.i)) (hn : slack f (row old c.j) < 0) :
    0 ≤ -dot (cut f) (liftVec (row old c.j)) * dot g (liftVec (row old c.i)) +
         dot (cut f) (liftVec (row old c.i)) * dot g (liftVec (row old c.j)) := by
  simp only [testPair,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
             List.mem_range,beq_iff_eq] at h
  obtain ⟨hd,hc⟩ := h
  apply nonneg_of_mul_nonneg_right _ (by exact_mod_cast hd : (0:ℝ) < c.den)
  refine (rhs_nonneg hg c.parts ht).trans_eq ?_
  rw [cut_eval,cut_eval]
  unfold dot
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hi := congrArg (Nat.cast (R := ℝ)) (hc k.val k.isLt)
  have ha : (((-slack f (row old c.j)).toNat : ℕ) : ℝ) = -(slack f (row old c.j) : ℝ) := by
    rw [← Int.cast_neg, ← Int.cast_natCast, Int.toNat_of_nonneg (neg_nonneg.mpr hn.le)]
  have hb : (((slack f (row old c.i)).toNat : ℕ) : ℝ) = (slack f (row old c.i) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hp.le]
  simp only [Nat.cast_mul,Nat.cast_add,ha,hb] at hi
  dsimp only
  rw [← hi]
  unfold liftVec
  ring

theorem stage_facts {old new : Rows} {g : Coeff} {f : Form}
    (h : GoodStage old new f) (hg : NonnegOn new g) :
    (∀ r ∈ old, 0 ≤ dot (cut f) (liftVec r) → 0 ≤ dot g (liftVec r)) ∧
    (∀ p ∈ old, ∀ n ∈ old, 0 < dot (cut f) (liftVec p) →
      dot (cut f) (liftVec n) < 0 →
      0 ≤ -dot (cut f) (liftVec n) * dot g (liftVec p) +
          dot (cut f) (liftVec p) * dot g (liftVec n)) := by
  obtain ⟨cs,allPairs,cov,keep,_,valid⟩ := h
  simp only [retained,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    List.contains_iff_mem] at keep
  simp only [validTerms,List.all_eq_true,decide_eq_true_eq] at valid
  rw [List.all_eq_true] at allPairs
  rw [covers,beq_iff_eq] at cov
  constructor
  · intro r hr h0
    rw [cut_eval] at h0
    have hs : 0 ≤ slack f r := by exact_mod_cast h0
    exact hg r ((keep r hr).resolve_left (not_lt.mpr hs))
  · intro p hp n hn h1 h2
    obtain ⟨i,hi,rfl⟩ := toIndex hp
    obtain ⟨j,hj,rfl⟩ := toIndex hn
    rw [cut_eval] at h1 h2
    have hpos : 0 < slack f (row old i) := by exact_mod_cast h1
    have hneg : slack f (row old j) < 0 := by exact_mod_cast h2
    have hm : (i,j) ∈ cs.map (fun c => (c.i,c.j)) := by
      rw [cov,pairIds,List.mem_flatMap]
      refine ⟨i,List.mem_range.mpr hi,?_⟩
      rw [if_pos hpos,List.mem_map]
      exact ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr hj,decide_eq_true hneg⟩,rfl⟩
    obtain ⟨c,hc,eq⟩ := List.mem_map.mp hm
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact combination hg (valid c hc) (allPairs c hc) hpos hneg

/-- A backwards multiplier for one half-space. On the old rays where
    the new form is negative, take the largest ratio, clipped at zero. -/
theorem multiplier {A : Type*} [DecidableEq A] (s : Finset A) (F G : A → ℝ)
    (keep : ∀ r ∈ s, 0 ≤ F r → 0 ≤ G r)
    (pairs : ∀ p ∈ s, ∀ n ∈ s, 0 < F p → F n < 0 →
        0 ≤ -F n * G p + F p * G n) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ r ∈ s, 0 ≤ G r - t * F r := by
  let neg := s.filter (fun i => F i < 0)
  by_cases hn : neg.Nonempty
  · obtain ⟨n,hm,hmax⟩ := Finset.exists_max_image neg (fun i => G i / F i) hn
    have nmem := Finset.mem_filter.mp hm
    let t := max 0 (G n / F n)
    refine ⟨t,le_max_left _ _,?_⟩
    intro r hr
    rcases lt_trichotomy (F r) 0 with h|h|h
    · have hle : G r / F r ≤ t :=
        (hmax r (Finset.mem_filter.mpr ⟨hr,h⟩)).trans (le_max_right _ _)
      exact sub_nonneg.mpr ((div_le_iff_of_neg h).mp hle)
    · simpa only [h,mul_zero,sub_zero] using keep r hr (le_of_eq h.symm)
    · have ht : t ≤ G r / F r := by
        apply max_le (div_nonneg (keep r hr h.le) h.le)
        rw [le_div_iff₀ h,div_mul_eq_mul_div,div_le_iff_of_neg nmem.2]
        nlinarith only [pairs r hr n nmem.1 h nmem.2]
      exact sub_nonneg.mpr ((le_div_iff₀ h).mp ht)
  · refine ⟨0,le_rfl,?_⟩
    intro r hr
    have h : 0 ≤ F r := le_of_not_gt (fun h => hn ⟨r,Finset.mem_filter.mpr ⟨hr,h⟩⟩)
    simpa using keep r hr h

def Dominated (rs : Rows) (x : Coeff) : Prop := ∀ g, NonnegOn rs g → 0 ≤ dot g x

theorem dot_sub (g f x : Coeff) (t : ℝ) :
    dot (fun i => g i - t*f i) x = dot g x - t*dot f x := by
  simp only [dot,sub_mul,mul_assoc,Finset.sum_sub_distrib,Finset.mul_sum]

theorem through_stage {old new : Rows} {x : Coeff} {f : Form}
    (hs : GoodStage old new f) (h : Dominated old x)
    (hf : 0 ≤ dot (cut f) x) : Dominated new x := by
  intro g hg
  obtain ⟨hk,hp⟩ := stage_facts hs hg
  obtain ⟨t,ht,hm⟩ := multiplier old.toFinset
    (fun r => dot (cut f) (liftVec r)) (fun r => dot g (liftVec r))
    (fun r hr => hk r (List.mem_toFinset.mp hr))
    (fun p h₁ n h₂ => hp p (List.mem_toFinset.mp h₁) n (List.mem_toFinset.mp h₂))
  have hn : NonnegOn old (fun i => g i - t*cut f i) := by
    intro r hr
    rw [dot_sub]
    exact hm r (List.mem_toFinset.mpr hr)
  have hub := h _ hn
  rw [dot_sub] at hub
  exact (mul_nonneg ht hf).trans (sub_nonneg.mp hub)

theorem through_chain {old last : Rows} {x : Coeff} {fs : List Form}
    (hc : Chain old fs last) (h : Dominated old x)
    (hf : ∀ f ∈ fs, 0 ≤ dot (cut f) x) : Dominated last x := by
  induction hc with
  | done => exact h
  | next hs _ ih =>
    exact ih (through_stage hs h (hf _ List.mem_cons_self))
      (fun _ hmem => hf _ (List.mem_cons_of_mem _ hmem))

theorem dot_unitRay (g : Coeff) (k : Fin 10) : dot g (liftVec (unitRay k.val)) = g k := by
  have hu (i : Fin 10) : liftVec (unitRay k.val) i = if i = k then 1 else 0 := by
    unfold liftVec unitRay coord
    rw [List.getElem?_map,List.getElem?_range i.isLt]
    simp [Fin.val_inj]
  simp only [dot,hu,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem start {x : Coeff} (hx : ∀ i, 0 ≤ x i) : Dominated startRows x := by
  intro g hg
  apply Finset.sum_nonneg
  intro i _
  have hu := hg (unitRay i.val) (List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩)
  rw [dot_unitRay] at hu
  exact mul_nonneg hu (hx i)

theorem dot_marked (w : Fin 9 → ℝ) (c : ℝ) (m a : ℕ) :
    dot (join w (-c)) (liftVec (marked m a)) =
      (a:ℝ) * (∑ i ∈ edges m, w i) - c := by
  have hv : liftVec (marked m a) = join (fun i => if m.testBit i.val then (a:ℝ) else 0) 1 := by
    funext k
    refine Fin.lastCases ?_ (fun i => ?_) k
    · rw [join,Fin.lastCases_last]
      change ((coord (marked m a) 9 : ℕ) : ℝ) = 1
      have h : coord (marked m a) 9 = 1 := by
        unfold coord marked
        rw [List.getElem?_append_right (by simp)]
        simp
      rw [h,Nat.cast_one]
    · rw [join,Fin.lastCases_castSucc,liftVec,Fin.coe_castSucc,coord,marked]
      rw [List.getElem?_append_left (by simpa only [List.length_map,List.length_range] using i.isLt),
        List.getElem?_map,List.getElem?_range i.isLt]
      simp
  rw [hv,dot_join,edges,Finset.mul_sum]
  rw [Finset.sum_filter]
  simp only [mul_ite,mul_zero,mul_one,sub_eq_add_neg]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]

theorem final_nonneg (w : Fin 9 → ℝ) (c : ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (h₁ : c ≤ ∑ e, w e) (ht : ∀ m ∈ trees, c ≤ 2 * ∑ e ∈ edges m, w e) :
    NonnegOn finalRows (join w (-c)) := by
  intro r hr
  simp only [finalRows,List.mem_append,List.mem_map,List.mem_singleton,List.mem_range] at hr
  rcases hr with ((⟨i,hi,rfl⟩ | rfl) | ⟨m,hm,rfl⟩)
  · let k : Fin 9 := ⟨i,hi⟩
    change 0 ≤ dot (join w (-c)) (liftVec (unitRay k.castSucc.val))
    rw [dot_unitRay _ k.castSucc,join,Fin.lastCases_castSucc]
    exact hw _
  · have he : edges 511 = Finset.univ := by decide
    rw [dot_marked,he,Nat.cast_one,one_mul]
    exact sub_nonneg.mpr h₁
  · rw [dot_marked,Nat.cast_ofNat]
    exact sub_nonneg.mpr (ht m hm)

theorem lower_of_chain {rs : Rows}
    (hc : Chain startRows forms rs) (htm : finalCheck rs = true)
    (w x : Fin 9 → ℝ) (c : ℝ)
    (hw : ∀ e, 0 ≤ w e) (hx : ∀ e, 0 ≤ x e)
    (h₂ : ∀ m ∈ twoCuts, 2 ≤ ∑ e ∈ edges m, x e)
    (h₃ : ∀ m ∈ threeCuts, 4 ≤ ∑ e ∈ edges m, x e)
    (h₁ : c ≤ ∑ e, w e) (ht : ∀ m ∈ trees, c ≤ 2 * ∑ e ∈ edges m, w e) :
    c ≤ ∑ e, w e * x e := by
  have hX : ∀ i, 0 ≤ join x 1 i := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [join,Fin.lastCases_last]
      exact zero_le_one
    · rw [join,Fin.lastCases_castSucc]
      exact hx _
  have hf : ∀ f ∈ forms, 0 ≤ dot (cut f) (join x 1) := by
    intro f hm
    rw [cut_dot]
    simp only [forms,List.mem_append,List.mem_map] at hm
    rcases hm with ⟨m,hm,rfl⟩ | ⟨m,hm,rfl⟩
    · exact sub_nonneg.mpr (by simpa using h₂ m hm)
    · exact sub_nonneg.mpr (by simpa using h₃ m hm)
  have h := through_chain hc (start hX) hf
  have hterm := final_nonneg w c hw h₁ ht
  simp only [finalCheck,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at htm
  have hy := h (join w (-c)) (fun r hr => hterm r (htm.1.1 r hr))
  rw [dot_join,mul_one,← sub_eq_add_neg] at hy
  exact sub_nonneg.mp hy

end TriangleGap.Cone9
