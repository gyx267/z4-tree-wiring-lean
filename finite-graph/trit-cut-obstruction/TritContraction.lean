import Weighted
import TritFactor

open scoped BigOperators
open TriangleGap TriangleGap.Branch WireGraph
noncomputable section
namespace Mixed.Five
open Factor

/-- A,B,C,X,Y are 0,1,2,3,4. Edge order AX,AY,XY,BC,XB,YC. -/
noncomputable def left : Fin 6 → Fin 5 := ![0,0,3,1,1,2]
noncomputable def right : Fin 6 → Fin 5 := ![3,4,4,2,3,4]
abbrev net : Net where
  V := Fin 5
  E := Fin 6
  G := fun v e => v = left e ∨ v = right e
  pos := ![0,1,2]

noncomputable def dims : Fin 6 → ℕ := ![2,2,2,2,3,3]

theorem simple : (∀ e, left e < right e) ∧
    ∀ e f, left e = left f → right e = right f → e = f := by decide

theorem positive : ∀ e, 0 < dims e := by decide

abbrev Quad := Pair × Pair × Trit × Trit

noncomputable def unpack (t z : Pair) (u v : Trit) : Labels dims
  | 0 => t.1
  | 1 => t.2
  | 2 => z.1
  | 3 => z.2
  | 4 => u
  | 5 => v

noncomputable def reindex : Quad ≃ Labels dims where
  toFun f := unpack f.1 f.2.1 f.2.2.1 f.2.2.2
  invFun g := ((g 0,g 1),(g 2,g 3),g 4,g 5)
  left_inv _ := rfl
  right_inv g := by funext e; fin_cases e <;> rfl

variable {K : Type*}

noncomputable def atSite (U : Tables net dims K) (x : Fin 5) (w : Word) (f : Labels dims) :=
  U x (view net w x) (fun e => f e.val)

theorem local_eq (U : Tables net dims K) (x : Fin 5) (w w' : Word) (f g : Labels dims)
    (hw : ∀ k, net.pos k = x → w k = w' k)
    (hg : ∀ e, net.G x e → f e = g e) :
    atSite U x w f = atSite U x w' g := by
  have eq : view net w x = view net w' x := by
    funext k
    exact hw _ k.property
  unfold atSite
  rw [eq]
  exact congrArg (U x (view net w' x)) (funext fun e => hg _ e.property)

noncomputable def terminal (U : Tables net dims K) : Matrix Site Pair K :=
  fun a t => atSite U 0 (triple a 0 0) (unpack t (0,0) 0 0)

noncomputable def west (U : Tables net dims K) (b : Site) (u : Trit) (l : Bit) :=
  atSite U 1 (triple 0 b 0) (unpack (0,0) (0,l) u 0)

noncomputable def east (U : Tables net dims K) (c : Site) (v : Trit) (l : Bit) :=
  atSite U 2 (triple 0 0 c) (unpack (0,0) (0,l) 0 v)

noncomputable def auxX (U : Tables net dims K) (i k : Bit) (u : Trit) :=
  atSite U 3 (triple 0 0 0) (unpack (i,0) (k,0) u 0)

noncomputable def auxY (U : Tables net dims K) (j k : Bit) (v : Trit) :=
  atSite U 4 (triple 0 0 0) (unpack (0,j) (k,0) 0 v)

variable [CommSemiring K]

set_option maxHeartbeats 1200000 in
theorem summand (U : Tables net dims K) (a b c : Site) (t z : Pair) (u v : Trit) :
    (∏ x : Fin 5, atSite U x (triple a b c) (unpack t z u v)) =
    terminal U a t * ((auxX U t.1 z.1 u * west U b u z.2) *
      (auxY U t.2 z.1 v * east U c v z.2)) := by
  rw [Fin.prod_univ_five]
  let f := fun x : Fin 5 => atSite U x (triple a b c) (unpack t z u v)
  have h0 : f 0 = terminal U a t := by
    apply local_eq
    · intro k; fin_cases k <;> first | exact fun _ => rfl | exact fun h => False.elim ((by decide : ¬_) h)
    · intro e; fin_cases e <;> first | exact fun _ => rfl | exact fun h => False.elim ((by decide : ¬_) h)
  have h1 : f 1 = west U b u z.2 := by
    apply local_eq
    · intro k; fin_cases k <;> first | exact fun _ => rfl | exact fun h => False.elim ((by decide : ¬_) h)
    · intro e; fin_cases e <;> first | exact fun _ => rfl | exact fun h => False.elim ((by decide : ¬_) h)
  have h2 : f 2 = east U c v z.2 := by
    apply local_eq
    · intro k; fin_cases k <;> first | exact fun _ => rfl | exact fun h => False.elim ((by decide : ¬_) h)
    · intro e; fin_cases e <;> first | exact fun _ => rfl | exact fun h => False.elim ((by decide : ¬_) h)
  have h3 : f 3 = auxX U t.1 z.1 u := by
    apply local_eq
    · intro k; fin_cases k <;> first | exact fun _ => rfl | exact fun h => False.elim ((by decide : ¬_) h)
    · intro e; fin_cases e <;> first | exact fun _ => rfl | exact fun h => False.elim ((by decide : ¬_) h)
  have h4 : f 4 = auxY U t.2 z.1 v := by
    apply local_eq
    · intro k; fin_cases k <;> first | exact fun _ => rfl | exact fun h => False.elim ((by decide : ¬_) h)
    · intro e; fin_cases e <;> first | exact fun _ => rfl | exact fun h => False.elim ((by decide : ¬_) h)
  change f 0 * f 1 * f 2 * f 3 * f 4 = _
  rw [h0,h1,h2,h3,h4]
  ac_rfl

/-- Exact reduction of the graph contraction. All 144 labelings occur once. -/
theorem unfold_contraction (U : Tables net dims K) (a b c : Site) :
    grouped net.G dims U (view net (triple a b c)) =
      ∑ t, terminal U a t * Factor.prod (half (auxX U) (west U)) (half (auxY U) (east U)) b c t := by
  change (∑ f : Labels dims, ∏ x : Fin 5, atSite U x (triple a b c) f) = _
  rw [← reindex.sum_comp (fun f => ∏ x : Fin 5, atSite U x (triple a b c) f)]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_prod_type,Factor.prod,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [Fintype.sum_prod_type,half,half,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => summand U a b c t z u v

end Mixed.Five
