import PairRoutes
noncomputable section
open scoped BigOperators Classical
namespace TriangleGap.Branch
variable (N : Net)

structure Geometry (N : Net) where
  d : N.V → N.V → ℕ
  refl : ∀ x, d x x = 0
  sym : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ d x y + d y z
  link : ∀ e x y, N.G x e → N.G y e → d x y ≤ 1
  binary : ∀ e x y z, N.G x e → N.G y e → N.G z e → x = y ∨ x = z ∨ y = z

variable (g : Geometry N)
noncomputable def dist (i j : Key) := g.d (N.pos i) (N.pos j)
noncomputable def perim := dist N g 0 1 + dist N g 0 2 + dist N g 1 2
noncomputable def rad : Key → ℕ :=
  ![dist N g 0 1 + dist N g 0 2 - dist N g 1 2,
    dist N g 0 1 + dist N g 1 2 - dist N g 0 2,
    dist N g 0 2 + dist N g 1 2 - dist N g 0 1]

theorem triangles :
    dist N g 0 1 ≤ dist N g 0 2 + dist N g 1 2 ∧
    dist N g 0 2 ≤ dist N g 0 1 + dist N g 1 2 ∧
    dist N g 1 2 ≤ dist N g 0 1 + dist N g 0 2 := by
  unfold dist
  refine ⟨?_,g.tri _ _ _,?_⟩
  · rw [g.sym (N.pos 1) (N.pos 2)]
    exact g.tri _ _ _
  · rw [g.sym (N.pos 0) (N.pos 1)]
    exact g.tri _ _ _

theorem r0 : rad N g 0 = dist N g 0 1 + dist N g 0 2 - dist N g 1 2 := rfl
theorem r1 : rad N g 1 = dist N g 0 1 + dist N g 1 2 - dist N g 0 2 := rfl
theorem r2 : rad N g 2 = dist N g 0 2 + dist N g 1 2 - dist N g 0 1 := rfl

theorem radii (i j : Key) (h : i ≠ j) :
    rad N g i + rad N g j = 2 * dist N g i j := by
  have tr := triangles N g
  have s1 : dist N g 1 0 = dist N g 0 1 := g.sym _ _
  have s2 : dist N g 2 0 = dist N g 0 2 := g.sym _ _
  have s3 : dist N g 2 1 = dist N g 1 2 := g.sym _ _
  have ks : ∀ x : Key, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases ks i with rfl|rfl|rfl <;> rcases ks j with rfl|rfl|rfl <;>
    first | exact (h rfl).elim | (simp only [r0,r1,r2]; omega)

abbrev Level := Σ i, Fin (rad N g i)
theorem total : Fintype.card (Level N g) = perim N g := by
  have tr := triangles N g
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin,Key,Fin.sum_univ_three]
  rw [r0,r1,r2,perim]
  omega

noncomputable def inside (a : Level N g) (x : N.V) :=
  2 * g.d (N.pos a.1) x + a.2.val < rad N g a.1

noncomputable def ball (a : Level N g) : Cut N where
  s := a.1
  A := inside N g a
  C := Finset.univ.filter fun e =>
    (∃ x, N.G x e ∧ inside N g a x) ∧ (∃ y, N.G y e ∧ ¬inside N g a y)
  L := fun e => ∃ x, N.G x e ∧ inside N g a x
  place := by
    intro k
    constructor
    · intro hk
      by_contra hn
      have he := radii N g _ _ (Ne.symm hn)
      unfold dist at he
      unfold inside at hk
      omega
    · rintro rfl
      simp only [inside,g.refl,mul_zero,zero_add]
      exact a.2.isLt
  wall := by
    intro v e h hv
    refine ⟨fun h' => ⟨v,h,h'⟩,?_⟩
    intro hx
    by_contra hn
    exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx,v,h,hn⟩)

theorem level_eq {a b : Level N g} (h : a.1 = b.1) (k : a.2.val = b.2.val) : a = b := by
  rcases a with ⟨i,x⟩
  rcases b with ⟨j,y⟩
  change i = j at h
  subst j
  exact congrArg (Sigma.mk i) (Fin.ext k)

theorem across {a b : Level N g} {e : N.E} (ha : e ∈ (ball N g a).C)
    (hb : e ∈ (ball N g b).C) :
    (a.1 = b.1 ∧ a.2.val ≤ b.2.val + 1) ∨ (a.1 ≠ b.1 ∧ a.2.val = 0 ∧ b.2.val = 0) := by
  obtain ⟨⟨x,hx,ax⟩,_⟩ := (Finset.mem_filter.mp ha).2
  obtain ⟨⟨y,hy,by'⟩,z,hz,bz⟩ := (Finset.mem_filter.mp hb).2
  unfold inside at ax by' bz
  by_cases h : a.1 = b.1
  · refine Or.inl ⟨h,?_⟩
    have tr := g.tri (N.pos b.1) x z
    have ed := g.link e _ _ hx hz
    have e1 := congrArg (rad N g) h
    have e2 := congrArg (fun k => g.d (N.pos k) x) h
    dsimp only at e2
    omega
  · refine Or.inr ⟨h,?_⟩
    have tr := g.tri (N.pos a.1) x (N.pos b.1)
    have tr' := g.tri x y (N.pos b.1)
    rw [g.sym y (N.pos b.1)] at tr'
    have ed := g.link e _ _ hx hy
    have rs := radii N g _ _ h
    unfold dist at rs
    omega

theorem disjoint_centers {a b : Level N g} {x : N.V}
    (ha : inside N g a x) (hb : inside N g b x) : a.1 = b.1 := by
  by_contra hn
  have rs := radii N g _ _ hn
  unfold dist at rs
  have tr := g.tri (N.pos a.1) x (N.pos b.1)
  rw [g.sym x (N.pos b.1)] at tr
  unfold inside at ha hb
  omega

theorem at_most_two {a b c : Level N g} {e : N.E}
    (ha : e ∈ (ball N g a).C) (hb : e ∈ (ball N g b).C) (hc : e ∈ (ball N g c).C)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : False := by
  obtain ⟨x,hx,ax⟩ := (Finset.mem_filter.mp ha).2.1
  obtain ⟨y,hy,by'⟩ := (Finset.mem_filter.mp hb).2.1
  obtain ⟨z,hz,cz⟩ := (Finset.mem_filter.mp hc).2.1
  have same : a.1 = b.1 ∨ a.1 = c.1 ∨ b.1 = c.1 := by
    rcases g.binary e x y z hx hy hz with rfl|rfl|rfl
    · exact Or.inl (disjoint_centers N g ax by')
    · exact Or.inr (Or.inl (disjoint_centers N g ax cz))
    · exact Or.inr (Or.inr (disjoint_centers N g by' cz))
  have force {u v w : Level N g} (hu : e ∈ (ball N g u).C) (hv : e ∈ (ball N g v).C)
      (hw : e ∈ (ball N g w).C) (ne : u ≠ v) (eq : u.1 = v.1) : u.1 = w.1 := by
    by_contra hn
    have hvw : v.1 ≠ w.1 := fun h => hn (eq.trans h)
    have u0 := ((across N g hu hw).resolve_left (fun h => hn h.1)).2.1
    have v0 := ((across N g hv hw).resolve_left (fun h => hvw h.1)).2.1
    exact ne (level_eq N g eq (u0.trans v0.symm))
  have allsame : a.1 = b.1 ∧ a.1 = c.1 := by
    rcases same with h|h|h
    · exact ⟨h,force ha hb hc ab h⟩
    · exact ⟨force ha hc hb ac h,h⟩
    · have k := (force hb hc ha bc h).symm
      exact ⟨k,k.trans h⟩
  have x1 := allsame.1
  have x2 := allsame.2
  have x3 := x1.symm.trans x2
  have d1 : a.2.val ≠ b.2.val := fun h => ab (level_eq N g x1 h)
  have d2 : a.2.val ≠ c.2.val := fun h => ac (level_eq N g x2 h)
  have d3 : b.2.val ≠ c.2.val := fun h => bc (level_eq N g x3 h)
  have near {u v : Level N g} (hu : e ∈ (ball N g u).C) (hv : e ∈ (ball N g v).C)
      (eq : u.1 = v.1) : u.2.val ≤ v.2.val + 1 :=
    ((across N g hu hv).resolve_right (fun h => h.1 eq)).2
  have p1 := near ha hb x1
  have p2 := near hb ha x1.symm
  have p3 := near ha hc x2
  have p4 := near hc ha x2.symm
  have p5 := near hb hc x3
  have p6 := near hc hb x3.symm
  omega

variable {K : Type*} [CommRing K] [Nontrivial K] {T : Tensor K} {p : ℕ}

theorem perimeter_bound (ht : cutsFour T) (hr : Real N T p) :
    2^perim N g ≤ p := by
  let f := (Fintype.equivFinOfCardEq (total N g)).symm
  refine double_pack N (fun i => ball N g (f i)) ?_ ht hr
  intro e
  by_contra! h
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := Finset.two_lt_card.mp h
  exact at_most_two N g (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    (Finset.mem_filter.mp hc).2 (mt (fun h => f.injective h) ab) (mt (fun h => f.injective h) ac) (mt (fun h => f.injective h) bc)

theorem distance_exact (R : Type*) [CommRing R] [Nontrivial R] (ab : Lane N 0 1)
    (ac : Lane N 0 2) (bc : Lane N 1 2)
    (tight : ab.S.card + ac.S.card + bc.S.card = perim N g) :
    Best N (epr R) (2^perim N g) :=
  ⟨tight ▸ epr_routes N R ab ac bc,fun _ => perimeter_bound N g (epr_cuts R)⟩

theorem median_exact (r : Route N) (tight : r.S.card * 2 = perim N g)
    (ht : cutsFour T) : Best N T (4^r.S.card) := by
  refine ⟨routing N r T,?_⟩
  intro q h
  have b := perimeter_bound N g ht h
  rw [← tight,Nat.mul_comm,pow_mul] at b
  exact b

end TriangleGap.Branch
