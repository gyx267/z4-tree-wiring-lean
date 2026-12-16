import ExactWireLower
local instance : BEq (List Nat) := instBEqOfDecidableEq
namespace AddressTree
abbrev Address := List Nat

/-- A numbered finite rooted tree. Nonempty addresses name the edge from their immediate prefix. -/
structure Tree where
  vertices : List Address
  nodup : vertices.Nodup
  root : [] ∈ vertices
  prefix_closed : ∀ {a b : Address}, a <+: b → b ∈ vertices → a ∈ vertices

def Tree.edges (T : Tree) : List Address := T.vertices.filter (fun e => !e.isEmpty)

@[simp] theorem edge_mem {T : Tree} {e : Address} :
    e ∈ T.edges ↔ e ∈ T.vertices ∧ e ≠ [] := by
  cases e <;> simp [Tree.edges]

theorem edges_nodup (T : Tree) : T.edges.Nodup :=
  T.nodup.filter _

def route : Address → List Address
  | [] => []
  | i :: a => [i] :: (route a).map (List.cons i)

theorem route_mem {e x : Address} : e ∈ route x ↔ e ≠ [] ∧ e <+: x := by
  induction x generalizing e with
  | nil => simp [route]
  | cons i x ih =>
    cases e with
    | nil => simp [route]
    | cons j e =>
      rw [route,List.mem_cons,List.mem_map]
      constructor
      · rintro (h | ⟨b,hb,h⟩)
        · cases h
          exact ⟨by simp,x,rfl⟩
        · cases h
          obtain ⟨tail,rfl⟩ := (ih.mp hb).2
          exact ⟨by simp,tail,rfl⟩
      · rintro ⟨_,tail,h⟩
        have hj : j = i := by simpa using congrArg List.head? h
        have ht : e ++ tail = x := by simpa using congrArg List.tail h
        subst j
        by_cases he : e = []
        · exact Or.inl (by simp [he])
        · exact Or.inr ⟨e,ih.mpr ⟨he,tail,ht⟩,rfl⟩

theorem route_nodup (a : Address) : (route a).Nodup := by
  induction a with
  | nil => simp [route]
  | cons i a ih =>
    apply List.nodup_cons.mpr
    constructor
    · simp only [List.mem_map]
      rintro ⟨e,hm,h⟩
      have he : e = [] := by simpa using h
      exact (route_mem.mp hm).1 he
    · apply List.pairwise_map.mpr
      exact ih.imp (fun h q => h (List.cons.inj q).2)

theorem route_subset_edges {T : Tree} {x e : Address} (hx : x ∈ T.vertices)
    (he : e ∈ route x) : e ∈ T.edges := by
  obtain ⟨hn,hp⟩ := route_mem.mp he
  exact edge_mem.mpr ⟨T.prefix_closed hp hx,hn⟩
end AddressTree

namespace AddressTree
def side (e x : Address) : Bool := (route x).contains e

theorem side_snoc (a e : Address) (j : Nat) :
    side e (a ++ [j]) = (side e a || decide (e = a ++ [j])) := by
  apply Bool.eq_iff_iff.mpr
  simp only [side,Bool.or_eq_true,List.contains_iff_mem,route_mem,decide_eq_true_eq]
  constructor
  · rintro ⟨hn,hp⟩
    by_cases hle : e.length ≤ a.length
    · apply Or.inl
      refine ⟨hn,List.prefix_iff_eq_take.mpr ?_⟩
      have htake := List.prefix_iff_eq_take.mp hp
      rwa [List.take_append_of_le_length hle] at htake
    · right
      have hl := hp.length_le
      simp only [List.length_append,List.length_singleton] at hl
      have hlen : e.length = (a ++ [j]).length := by simp; omega
      rw [List.prefix_iff_eq_take.mp hp, hlen,List.take_length]
  · rintro (⟨hn,hp⟩ | rfl)
    · exact ⟨hn,hp.trans ⟨[j],rfl⟩⟩
    · simp

theorem side_snoc_diff (a e : Address) (j : Nat) :
    (side e a != side e (a ++ [j])) = decide (e = a ++ [j]) := by
  rw [side_snoc]
  by_cases h : e = a ++ [j]
  · subst e
    have hf : side (a ++ [j]) a = false := by
      apply Bool.eq_false_iff.mpr
      intro hc
      have hlen := (route_mem.mp (List.contains_iff_mem.mp hc)).2.length_le
      simp at hlen
      omega
    simp [hf]
  · simp [h]

inductive Step : Address → Address → Address → Prop
  | down (a : Address) (j : Nat) : Step a (a ++ [j]) (a ++ [j])
  | up (a : Address) (j : Nat) : Step (a ++ [j]) a (a ++ [j])

theorem Step.side_diff {x y e : Address} (h : Step x y e) (q : Address) :
    (side q x != side q y) = decide (q = e) := by
  cases h with
  | down a j => exact side_snoc_diff _ q _
  | up a j =>
    have h := side_snoc_diff y q j
    cases h1 : side q y <;> cases h2 : side q (y ++ [j]) <;> simp_all

inductive Walk : Address → Address → List Address → Prop
  | nil (x) : Walk x x []
  | cons {x y z e es} : Step x y e → Walk y z es → Walk x z (e :: es)

theorem Walk.mem_iff_cross {x y : Address} {es : List Address}
    (h : Walk x y es) (hn : es.Nodup) (q : Address) :
    q ∈ es ↔ (side q x != side q y) = true := by
  induction h with
  | nil => simp
  | @cons x mid y e es hstep hwalk ih =>
    have hn' := List.nodup_cons.mp hn
    have hs := hstep.side_diff q
    have hm := ih hn'.2
    by_cases hqe : q = e
    · subst q
      have hno : e ∉ es := hn'.1
      simp [hno] at hm
      simp at hs
      cases hx : side e x <;> cases hz : side e mid <;> cases hy : side e y <;>
        simp_all
    · simp [hqe] at hs ⊢
      rw [hs]
      simpa using hm

#print axioms Walk.mem_iff_cross
end AddressTree

namespace AddressTree
def common : Address → Address → Address
  | a :: x, b :: y => if a = b then a :: common x y else []
  | _, _ => []

theorem prefix_common (e x y : Address) :
    e <+: common x y ↔ e <+: x ∧ e <+: y := by
  induction x generalizing e y with
  | nil => cases e <;> simp [common]
  | cons a x ih =>
    cases y with
    | nil => cases e <;> simp [common]
    | cons b y =>
      cases e with
      | nil => simp
      | cons c e =>
        by_cases h : a = b
        · subst b
          simp [common,ih]
          constructor
          · rintro ⟨h,hx,hy⟩
            exact ⟨⟨h,hx⟩,h,hy⟩
          · rintro ⟨⟨h,hx⟩,_,hy⟩
            exact ⟨h,hx,hy⟩
        · simp [common,h]
          intro hc _ hc' _
          exact h (hc.symm.trans hc')

def downEdges (a : Address) : Address → List Address
  | [] => []
  | j :: r => (a ++ [j]) :: downEdges (a ++ [j]) r

theorem down_walk (a r : Address) : Walk a (a ++ r) (downEdges a r) := by
  induction r generalizing a with
  | nil => simpa [downEdges] using Walk.nil a
  | cons j r ih =>
    rw [show a ++ j :: r = (a ++ [j]) ++ r by simp]
    exact Walk.cons (.down a j) (ih _)

theorem down_len {a r e : Address} (h : e ∈ downEdges a r) : a.length < e.length := by
  induction r generalizing a e with
  | nil => simp [downEdges] at h
  | cons j r ih =>
    rw [downEdges,List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · have := ih h
      simp at this
      omega

theorem down_nodup (a r : Address) : (downEdges a r).Nodup := by
  induction r generalizing a with
  | nil => simp [downEdges]
  | cons j r ih =>
    apply List.nodup_cons.mpr
    exact ⟨fun h => (Nat.lt_irrefl _) (down_len h),ih _⟩

theorem Walk.append {x y z : Address} {es fs : List Address}
    (h : Walk x y es) (k : Walk y z fs) : Walk x z (es ++ fs) := by
  induction h with
  | nil => exact k
  | cons hs _ ih => exact Walk.cons hs (ih k)

theorem Walk.reverse {x y : Address} {es : List Address}
    (h : Walk x y es) : Walk y x es.reverse := by
  induction h with
  | nil => exact Walk.nil _
  | cons hs _ ih =>
    rw [List.reverse_cons]
    apply ih.append
    cases hs with
    | down => exact Walk.cons (.up _ _) (.nil _)
    | up => exact Walk.cons (.down _ _) (.nil _)

def simplePath (x y : Address) : List Address :=
  let a := common x y
  (downEdges a (x.drop a.length)).reverse ++ downEdges a (y.drop a.length)

theorem simplePath_walk (x y : Address) : Walk x y (simplePath x y) := by
  have hl := ((prefix_common (common x y) x y).mp (List.prefix_refl _)).1
  have hr := ((prefix_common (common x y) x y).mp (List.prefix_refl _)).2
  have hu := (down_walk (common x y) (x.drop (common x y).length)).reverse
  have hd := down_walk (common x y) (y.drop (common x y).length)
  rw [List.prefix_iff_eq_append.mp hl] at hu
  rw [List.prefix_iff_eq_append.mp hr] at hd
  exact hu.append hd

theorem down_mem {a r e : Address} (he : e ∈ downEdges a r) : e <+: a ++ r := by
  induction r generalizing a e with
  | nil => simp [downEdges] at he
  | cons j r ih =>
    rw [downEdges,List.mem_cons] at he
    rw [show a ++ j :: r = (a ++ [j]) ++ r by simp]
    rcases he with rfl | he
    · exact ⟨r,rfl⟩
    · exact ih he

theorem simplePath_nodup (x y : Address) : (simplePath x y).Nodup := by
  dsimp only [simplePath]
  apply List.pairwise_append.mpr
  refine ⟨?_,
    down_nodup _ _,?_⟩
  · rw [List.pairwise_reverse]
    exact (down_nodup _ _).imp (fun h q => h q.symm)
  · intro e h f k hEq
    subst f
    rw [List.mem_reverse] at h
    have hl := ((prefix_common (common x y) x y).mp (List.prefix_refl _)).1
    have hr := ((prefix_common (common x y) x y).mp (List.prefix_refl _)).2
    have hx := down_mem h
    have hy := down_mem k
    rw [List.prefix_iff_eq_append.mp hl] at hx
    rw [List.prefix_iff_eq_append.mp hr] at hy
    exact Nat.not_lt_of_ge (((prefix_common e x y).mpr ⟨hx,hy⟩).length_le) (down_len h)

theorem simplePath_mem_iff (x y e : Address) :
    e ∈ simplePath x y ↔ (side e x != side e y) = true :=
  (simplePath_walk x y).mem_iff_cross (simplePath_nodup x y) e

theorem simplePath_unique_edges {x y : Address} {es : List Address}
    (h : Walk x y es) (hn : es.Nodup) (e : Address) :
    e ∈ es ↔ e ∈ simplePath x y :=
  (h.mem_iff_cross hn e).trans (simplePath_mem_iff x y e).symm

#print axioms simplePath_walk
#print axioms simplePath_nodup
#print axioms simplePath_unique_edges
end AddressTree

namespace AddressTree
open ArithmeticWire ArithmeticWeightedTree

theorem nodup_perm_of_mem {as bs : List Address} (ha : as.Nodup) (hb : bs.Nodup)
    (h : ∀ e, e ∈ as ↔ e ∈ bs) : as.Perm bs := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => exact .nil
    | cons b bs => exact False.elim (List.not_mem_nil ((h b).mpr (by simp)))
  | cons a as ih =>
    have hm : a ∈ bs := (h a).mp (by simp)
    have hb' := (List.perm_cons_erase hm).nodup hb
    have hna := List.nodup_cons.mp ha
    have hnb := List.nodup_cons.mp hb'
    have h' : ∀ e, e ∈ as ↔ e ∈ bs.erase a := by
      intro e
      by_cases he : e = a
      · subst e
        exact ⟨fun a => False.elim (hna.1 a), fun a => False.elim (hnb.1 a)⟩
      · have hmem := h e
        rw [(List.perm_cons_erase hm).mem_iff] at hmem
        simpa [he] using hmem
    exact (List.Perm.cons a (ih hna.2 hnb.2 h')).trans (List.perm_cons_erase hm).symm

theorem sum_perm (len : Address → Nat) {as bs : List Address} (h : as.Perm bs) :
    total len as = total len bs := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [total,ih]
  | swap a b tail => simp [total,Nat.add_left_comm]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem simplePath_subset_edges {T : Tree} {x y e : Address} (hx : x ∈ T.vertices)
    (hy : y ∈ T.vertices) (he : e ∈ simplePath x y) : e ∈ T.edges := by
  have h := (simplePath_mem_iff x y e).mp he
  cases ex : side e x <;> cases ey : side e y
  · simp [ex,ey] at h
  · exact route_subset_edges hy (List.contains_iff_mem.mp ey)
  · exact route_subset_edges hx (List.contains_iff_mem.mp ex)
  · simp [ex,ey] at h

theorem tree_path_cost (T : Tree) {x y : Address} (hx : x ∈ T.vertices)
    (hy : y ∈ T.vertices) (len : Address → Nat) :
    rootedPathCost route len T.edges x y = total len (simplePath x y) := by
  apply sum_perm
  apply nodup_perm_of_mem ((edges_nodup T).filter _) (simplePath_nodup x y)
  intro e
  rw [List.mem_filter,List.contains_iff_mem]
  have hside (a : Address) : rootedSide route e a = side e a := by
    apply Bool.eq_iff_iff.mpr
    simp only [rootedSide,side,List.contains_iff_mem]
  have heq : e ∈ rootedRoutePath route x y ↔ e ∈ simplePath x y := by
    rw [rooted_path_mem_iff,simplePath_mem_iff,hside x,hside y]
  rw [heq]
  exact ⟨And.right,fun h => ⟨simplePath_subset_edges hx hy h,h⟩⟩

/-- Integer-weight lower bound with a constructed finite rooted tree, its
canonical least-common-ancestor paths, and one common network registry. -/
theorem tree_registry_lower {R W : Type} [DecidableEq W]
    (T : Tree) {port : Address → Type}
    {I J : Address → Type} {o : Ops R R} (l : Laws o) (s : CutScalar o) (bz : Bezout o)
    {u : R} (m : CutProductLaws o u) (ends : W → Address × Address)
    (d : W → Nat) (len rk : Address → Nat) (ws : List W) (hn : ws.Nodup) (env : W → Nat)
    (localFactor : ∀ v, port v → (W → Nat) → R)
    (lhs : ∀ e, I e → ∀ v, port v) (rhs : ∀ e, J e → ∀ v, port v)
    (indices : ∀ e, List (I e))
    (hend : ∀ w, (ends w).1 ∈ T.vertices ∧ (ends w).2 ∈ T.vertices)
    (valid : ∀ w ∈ ws, 1 ≤ d w)
    (minimal : ∀ e ∈ T.edges, ∀ n, HasSmallSpan (columnOps o) n
      ((indices e).map (fun i j => registryEntry o u ends d T.vertices ws env localFactor
        (mergePorts (rootedSide route e) (lhs e i) (rhs e j)))) → rk e ≤ n) :
    product (fun e => (max 1 (rk e))^(len e)) T.edges ≤
      product (fun w => (d w)^(total len (simplePath (ends w).1 (ends w).2))) ws := by
  have hl := registry_rooted_integer_network_lower l s bz m route ends d len rk T.vertices ws T.edges hn env
    localFactor lhs rhs indices valid minimal
  have heq : product (fun w => (d w)^(rootedPathCost route len T.edges (ends w).1 (ends w).2)) ws =
      product (fun w => (d w)^(total len (simplePath (ends w).1 (ends w).2))) ws := by
    congr 1
    funext w
    rw [tree_path_cost T (hend w).1 (hend w).2 len]
  exact heq ▸ hl

#print axioms route_nodup
#print axioms route_subset_edges
#print axioms tree_path_cost
#print axioms tree_registry_lower
end AddressTree
