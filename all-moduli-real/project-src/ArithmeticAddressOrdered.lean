import ArithmeticAddressTree
local instance : BEq (List Nat) := instBEqOfDecidableEq

namespace AddressTree
theorem child_not_prefix (a : Address) (i : Nat) : ¬ (a ++ [i] <+: a) := by
  intro p
  have h := p.length_le
  simp at h
  omega

theorem same_depth_prefix {x y a : Address} (hx : x <+: a) (hy : y <+: a)
    (hl : x.length = y.length) : x = y := by
  calc
    x = a.take x.length := List.prefix_iff_eq_take.mp hx
    _ = a.take y.length := congrArg (fun n => a.take n) hl
    _ = y := (List.prefix_iff_eq_take.mp hy).symm

theorem Step.describe {x y e : Address} (h : Step x y e) :
    (∃ i, y = x ++ [i] ∧ e = y) ∨ (∃ i, x = y ++ [i] ∧ e = x) := by
  cases h with
  | down a i => exact Or.inl ⟨i,rfl,rfl⟩
  | up a i => exact Or.inr ⟨i,rfl,rfl⟩

theorem down_eligible {a z : Address} {i : Nat}
    (h : (side (a ++ [i]) a != side (a ++ [i]) z) = true) : a ++ [i] <+: z := by
  have h0 : side (a ++ [i]) a = false := by
    apply Bool.eq_false_iff.mpr
    intro h1
    exact child_not_prefix a i (route_mem.mp (List.contains_iff_mem.mp h1)).2
  simp [h0] at h
  exact (route_mem.mp (List.contains_iff_mem.mp h)).2

theorem up_eligible {a z : Address} {i : Nat}
    (h : (side (a ++ [i]) (a ++ [i]) != side (a ++ [i]) z) = true) :
    ¬ a ++ [i] <+: z := by
  have hn : a ++ [i] ≠ [] := by simp
  have h0 : side (a ++ [i]) (a ++ [i]) = true :=
    List.contains_iff_mem.mpr (route_mem.mpr ⟨hn,List.prefix_refl _⟩)
  intro hz
  have h1 : side (a ++ [i]) z = true :=
    List.contains_iff_mem.mpr (route_mem.mpr ⟨hn,hz⟩)
  simp [h0,h1] at h

theorem Step.eligible_unique {x u v e f z : Address}
    (a : Step x u e) (b : Step x v f)
    (ha : (side e x != side e z) = true) (hb : (side f x != side f z) = true) :
    u = v ∧ e = f := by
  rcases a.describe with ⟨i,hu,he⟩ | ⟨i,hx,he⟩
  · subst e
    rcases b.describe with ⟨j,hv,hf⟩ | ⟨j,hx,hf⟩
    · subst f; subst u; subst v
      have h := same_depth_prefix (down_eligible ha) (down_eligible hb) (by simp)
      exact ⟨h,h⟩
    · subst f; subst u; subst x
      exact False.elim (up_eligible hb (List.IsPrefix.trans ⟨[i],rfl⟩ (down_eligible ha)))
  · subst e
    rcases b.describe with ⟨j,hv,hf⟩ | ⟨j,hx',hf⟩
    · subst f; subst v; subst x
      exact False.elim (up_eligible ha (List.IsPrefix.trans ⟨[j],rfl⟩ (down_eligible hb)))
    · subst f
      have hu : u <+: x := ⟨[i],hx.symm⟩
      have hv : v <+: x := ⟨[j],hx'.symm⟩
      have h1 := congrArg List.length hx
      have h2 := congrArg List.length hx'
      simp at h1 h2
      exact ⟨same_depth_prefix hu hv (by omega),rfl⟩

theorem Walk.simple_unique {x y : Address} {es fs : List Address}
    (h : Walk x y es) (k : Walk x y fs) (hn : es.Nodup) (kn : fs.Nodup) : es = fs := by
  induction h generalizing fs with
  | nil p =>
    cases fs with
    | nil => rfl
    | cons a as =>
      have hp := (k.mem_iff_cross kn a).mp (by simp)
      simp at hp
  | @cons x mid y a as hstep hwalk ih =>
    cases k with
    | nil =>
      have hp := ((Walk.cons hstep hwalk).mem_iff_cross hn a).mp (by simp)
      simp at hp
    | @cons x2 m2 y2 b bs kstep kwalk =>
      have ha := ((Walk.cons hstep hwalk).mem_iff_cross hn a).mp (by simp)
      have hb := ((Walk.cons kstep kwalk).mem_iff_cross kn b).mp (by simp)
      obtain ⟨rfl,rfl⟩ := hstep.eligible_unique kstep ha hb
      rw [ih kwalk (List.nodup_cons.mp hn).2 (List.nodup_cons.mp kn).2]

theorem simplePath_unique {x y : Address} {es : List Address}
    (h : Walk x y es) (hn : es.Nodup) : es = simplePath x y :=
  h.simple_unique (simplePath_walk x y) hn (simplePath_nodup x y)

#print axioms simplePath_unique
end AddressTree
