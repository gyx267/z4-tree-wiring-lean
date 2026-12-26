import WeightedEPR

/-! AI-developed weighted Steiner and universal full-rank median certificates. -/
noncomputable section
open scoped BigOperators Classical
namespace TriangleGap.Branch
open RealDistance

variable (N : Net) (w : N.E → ℝ) (hw : ∀ e, 0 ≤ w e) (hc : Connected N)

noncomputable def meetCost (v : N.V) : ℝ :=
  RealDistance.dist N w hc (N.pos 0) v + RealDistance.dist N w hc (N.pos 1) v + RealDistance.dist N w hc (N.pos 2) v

def WeightedSteiner (s : ℝ) : Prop :=
  (∃ S : Finset N.E, Spans N S ∧ weight N w S = s) ∧
  ∀ S : Finset N.E, Spans N S → s ≤ weight N w S

theorem meetCost_lower (bin : Binary N) {S : Finset N.E} (h : Spans N S) :
    ∃ v, meetCost N w hc v ≤ weight N w S := by
  obtain ⟨v,A,B,C,dab,dc,eq,ha,hb,hc'⟩ := three_arms bin h
  have arm (i : Key) (U : Finset N.E) (p : Reach N U (N.pos i) v) :
      RealDistance.dist N w hc (N.pos i) v ≤ weight N w U := dist_le N w hc p
  -- Graph reachability suffices; actual edge-disjoint supports partition S.
  unfold weight
  rw [← eq,Finset.sum_union dc,Finset.sum_union dab]
  exact ⟨v,add_le_add (add_le_add (arm _ _ ha) (arm _ _ hb)) (arm _ _ hc')⟩

include hw in
theorem meetCost_upper (v : N.V) :
    ∃ S, Spans N S ∧ weight N w S ≤ meetCost N w hc v := by
  let A := support N w hc (N.pos 0) v
  let B := support N w hc (N.pos 1) v
  let C := support N w hc (N.pos 2) v
  have all : ∀ i, Reach N (A ∪ B ∪ C) (N.pos i) v := by
    intro i
    fin_cases i
    · exact (support_reach N w hc _ _).mono
        (Finset.subset_union_left.trans Finset.subset_union_left)
    · exact (support_reach N w hc _ _).mono
        (Finset.subset_union_right.trans Finset.subset_union_left)
    · exact (support_reach N w hc _ _).mono Finset.subset_union_right
  exact ⟨A ∪ B ∪ C,fun i j => (all i).trans (all j).rev,
    (weight_union N w hw (A ∪ B) C).trans
      (add_le_add_right (weight_union N w hw A B) _)⟩

include hw in
theorem weighted_steiner_iff (bin : Binary N) (s : ℝ) :
    WeightedSteiner N w s ↔ (∃ v, meetCost N w hc v = s) ∧ ∀ v, s ≤ meetCost N w hc v := by
  constructor
  · rintro ⟨⟨S,hS,rfl⟩,lo⟩
    have h (v : N.V) : weight N w S ≤ meetCost N w hc v := by
      obtain ⟨T,ht,lt⟩ := meetCost_upper N w hw hc v
      exact (lo T ht).trans lt
    obtain ⟨v,hv⟩ := meetCost_lower N w hc bin hS
    exact ⟨⟨v,le_antisymm hv (h v)⟩,h⟩
  · rintro ⟨⟨v,rfl⟩,lo⟩
    have h (S : Finset N.E) (p : Spans N S) : meetCost N w hc v ≤ weight N w S := by
      obtain ⟨u,hu⟩ := meetCost_lower N w hc bin p
      exact (lo u).trans hu
    obtain ⟨S,hs,le⟩ := meetCost_upper N w hw hc v
    exact ⟨⟨S,hs,le_antisymm le (h S hs)⟩,h⟩

include hw hc in
theorem weighted_steiner_exists (bin : Binary N) : ∃ s, WeightedSteiner N w s := by
  obtain ⟨v,_,h⟩ := Finset.exists_min_image Finset.univ (meetCost N w hc)
    ⟨N.pos 0,Finset.mem_univ _⟩
  exact ⟨_,(weighted_steiner_iff N w hw hc bin _).mpr ⟨⟨v,rfl⟩,fun u => h u (Finset.mem_univ _)⟩⟩

variable {N}

theorem Fed.mem_edge {S : Finset N.E} {c : N.E → Key} {e : N.E}
    (h : Fed N S c e) : e ∈ S := by
  cases h <;> assumption

theorem Fed.constant_recolor {S T : Finset N.E} {a : Key} {c : N.E → Key} {e : N.E}
    (h : Fed N S (fun _ => a) e) (sub : S ⊆ T)
    (same : ∀ e ∈ S, c e = a) : Fed N T c e := by
  induction h with
  | start e he hv =>
    apply Fed.start e (sub he)
    rw [same e he]
    exact hv
  | next e f v hf he _ hv hu ih =>
    exact Fed.next e f v ih (sub he) ((same e he).trans (same f hf.mem_edge).symm) hv hu

theorem route_from_spans (bin : Binary N) {S : Finset N.E} (h : Spans N S) :
    ∃ r : Route N, r.S ⊆ S := by
  obtain ⟨v,A,B,C,dab,dc,eq,ha,hb,hc'⟩ := three_arms bin h
  obtain ⟨U,su,tu⟩ := ha.trail
  obtain ⟨V,sv,tv⟩ := hb.trail
  obtain ⟨W,sw,tw⟩ := hc'.trail
  let s := U ∪ V ∪ W
  let color : N.E → Key := fun e => if e ∈ U then 0 else if e ∈ V then 1 else 2
  have uColor (e : N.E) (h : e ∈ U) : color e = 0 := by simp [color,h]
  have vColor (e : N.E) (h : e ∈ V) : color e = 1 := by
    have no : e ∉ U := fun he => (Finset.disjoint_left.mp dab) (su he) (sv h)
    simp [color,no,h]
  have wColor (e : N.E) (h : e ∈ W) : color e = 2 := by
    have nu : e ∉ U := fun he => (Finset.disjoint_left.mp dc) (Finset.mem_union_left _ (su he)) (sw h)
    have nv : e ∉ V := fun he => (Finset.disjoint_left.mp dc) (Finset.mem_union_right _ (sv he)) (sw h)
    simp [color,nu,nv]
  have us : U ⊆ s := Finset.subset_union_left.trans Finset.subset_union_left
  have vs : V ⊆ s := Finset.subset_union_right.trans Finset.subset_union_left
  have ws : W ⊆ s := Finset.subset_union_right
  have supply (e : N.E) (he : e ∈ s) : Fed N s color e := by
    rcases Finset.mem_union.mp he with euv|ew
    · rcases Finset.mem_union.mp euv with eu|ev
      · exact (tu.fed.1 e eu).constant_recolor us uColor
      · exact (tv.fed.1 e ev).constant_recolor vs vColor
    · exact (tw.fed.1 e ew).constant_recolor ws wColor
  have deliver (k : Key) : N.pos k = v ∨ ∃ e ∈ s, N.G v e ∧ color e = k := by
    fin_cases k
    · rcases tu.fed.2 with eq|⟨e,he,hv⟩
      · exact .inl eq.symm
      · exact .inr ⟨e,us he,hv,uColor e he⟩
    · rcases tv.fed.2 with eq|⟨e,he,hv⟩
      · exact .inl eq.symm
      · exact .inr ⟨e,vs he,hv,vColor e he⟩
    · rcases tw.fed.2 with eq|⟨e,he,hv⟩
      · exact .inl eq.symm
      · exact .inr ⟨e,ws he,hv,wColor e he⟩
  refine ⟨⟨s,color,v,supply,deliver⟩,?_⟩
  change U ∪ V ∪ W ⊆ S
  rw [← eq]
  exact Finset.union_subset (Finset.union_subset (su.trans Finset.subset_union_left |>.trans Finset.subset_union_left)
    (sv.trans Finset.subset_union_right |>.trans Finset.subset_union_left)) (sw.trans Finset.subset_union_right)

variable (N)
include hw in
theorem steiner_priced_upper {R : Type*} [CommRing R] (T : Tensor R) (bin : Binary N)
    {S : Finset N.E} (h : Spans N S) :
    ∃ p, Priced N T w p ∧ p ≤ 2 * weight N w S := by
  obtain ⟨r,sub⟩ := route_from_spans bin h
  exact ⟨_,priced_route N T r w,mul_le_mul_of_nonneg_left (weight_le N w hw sub) (by norm_num)⟩

include hw in
theorem weighted_median_exact {R : Type*} [CommRing R] [Nontrivial R] (T : Tensor R)
    (l r : N.E → N.V) (ends : ∀ v e, N.G v e ↔ v = l e ∨ v = r e)
    (ht : cutsFour T) (v : N.V)
    (tight : 2 * meetCost N w hc v =
      RealDistance.dist N w hc (N.pos 0) (N.pos 1) + RealDistance.dist N w hc (N.pos 0) (N.pos 2) +
      RealDistance.dist N w hc (N.pos 1) (N.pos 2)) :
    OptCost N T w (RealDistance.dist N w hc (N.pos 0) (N.pos 1) + RealDistance.dist N w hc (N.pos 0) (N.pos 2) +
      RealDistance.dist N w hc (N.pos 1) (N.pos 2)) := by
  let p := RealDistance.dist N w hc (N.pos 0) (N.pos 1) + RealDistance.dist N w hc (N.pos 0) (N.pos 2) +
      RealDistance.dist N w hc (N.pos 1) (N.pos 2)
  have bin : Binary N := by
    intro e a b c ha hb hc'
    rcases (ends a e).mp ha with rfl|rfl <;>
      rcases (ends b e).mp hb with rfl|rfl <;>
      rcases (ends c e).mp hc' with rfl|rfl <;> simp
  have lower (q : ℝ) (hq : Priced N T w q) : p ≤ q := by
    obtain ⟨D,hD,rfl⟩ := (priced_iff N).mp hq
    exact weighted_perimeter_bound N w l r ends hw (RealDistance.dist N w hc)
      (dist_zero N w hw hc) (dist_sym N w hc) (dist_tri N w hw hc)
      (fun e => dist_link N w hc e _ _
        ((ends (l e) e).mpr (.inl rfl)) ((ends (r e) e).mpr (.inr rfl))) ht hD
  obtain ⟨S,hs,hle⟩ := meetCost_upper N w hw hc v
  obtain ⟨q,hq,hqle⟩ := steiner_priced_upper N w hw T bin hs
  have eq : q = p := le_antisymm (hqle.trans ((mul_le_mul_of_nonneg_left hle (by norm_num)).trans_eq tight))
    (lower q hq)
  change OptCost N T w p
  exact ⟨eq ▸ hq,lower⟩

end TriangleGap.Branch
