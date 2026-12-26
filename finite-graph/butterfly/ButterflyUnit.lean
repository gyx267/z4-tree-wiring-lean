import WireMetric
noncomputable section
open scoped BigOperators Classical
open WireGraph
namespace TriangleGap.Butterfly.UnitGraph
open Branch

/- A, B, C, U, V, W, X are vertices 0 through 6. W checks parity.
   Each permitted edge is labeled by two distinct endpoints. -/
noncomputable def left : Fin 15 → Fin 13 := ![0,3,0,4,3,1,4,2,6,1,6,2,3,4,5]
noncomputable def right : Fin 15 → Fin 13 := ![7,7,8,8,9,9,10,10,11,11,12,12,5,5,6]
noncomputable abbrev net : Net where
  V := Fin 13
  E := Fin 15
  G := fun v e => v = left e ∨ v = right e
  pos := ![0,1,2]

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem simple : (∀ e, left e < right e) ∧
    ∀ e f, left e = left f → right e = right f → e = f := by decide

theorem binary : Binary net := by
  intro e x y z hx hy hz
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> rcases hz with rfl|rfl <;> simp

theorem w0 (v : Fin 13) : Walk net Finset.univ v v 0 := .nil

theorem forth (e : Fin 15) {x : Fin 13} {n : ℕ}
    (h : Walk net Finset.univ x (left e) n) :
    Walk net Finset.univ x (right e) (n+1) :=
  h.step e (Finset.mem_univ _) (.inl rfl) (.inr rfl)

theorem back (e : Fin 15) {x : Fin 13} {n : ℕ}
    (h : Walk net Finset.univ x (right e) n) :
    Walk net Finset.univ x (left e) (n+1) :=
  h.step e (Finset.mem_univ _) (.inr rfl) (.inl rfl)

theorem to_center (v : Fin 13) : Reach net Finset.univ v 5 := by
  fin_cases v
  · exact ⟨_,forth 12 (back 1 (forth 0 (w0 0)))⟩
  · exact ⟨_,forth 12 (back 4 (forth 5 (w0 1)))⟩
  · exact ⟨_,forth 13 (back 6 (forth 7 (w0 2)))⟩
  · exact ⟨_,forth 12 (w0 3)⟩
  · exact ⟨_,forth 13 (w0 4)⟩
  · exact ⟨_,w0 5⟩
  · exact ⟨_,back 14 (w0 6)⟩
  · exact ⟨_,forth 12 (back 1 (w0 7))⟩
  · exact ⟨_,forth 13 (back 3 (w0 8))⟩
  · exact ⟨_,forth 12 (back 4 (w0 9))⟩
  · exact ⟨_,forth 13 (back 6 (w0 10))⟩
  · exact ⟨_,back 14 (back 8 (w0 11))⟩
  · exact ⟨_,back 14 (back 10 (w0 12))⟩

theorem connected : Connected net :=
  fun x y => (to_center x).trans (to_center y).rev

noncomputable def levels : Key → Fin 13 → ℕ :=
  ![![0,4,4,2,2,3,4,1,1,3,3,5,5],
    ![4,0,4,2,4,3,2,3,5,1,5,1,3],
    ![4,4,0,4,2,3,2,5,3,5,1,3,1]]

theorem levels_lip (i : Key) (e : Fin 15) (x y : Fin 13)
    (hx : net.G x e) (hy : net.G y e) : levels i y ≤ levels i x + 1 := by
  have h : ∀ a b, levels a (left b) ≤ levels a (right b) + 1 ∧
      levels a (right b) ≤ levels a (left b) + 1 := by decide
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · exact Nat.le_succ _
  · exact (h i e).2
  · exact (h i e).1
  · exact Nat.le_succ _

theorem steiner : Steiner net 8 := by
  have lb : ∀ S, Spans net S → 8 ≤ S.card :=
    fun _ h => span_lower binary levels (by decide) levels_lip (by decide) h
  have a : Walk net Finset.univ (net.pos 0) (net.pos 0) 0 := .nil
  have b : Walk net Finset.univ (net.pos 1) (net.pos 0) 4 :=
    back 0 (forth 1 (back 4 (forth 5 (w0 1))))
  have c : Walk net Finset.univ (net.pos 2) (net.pos 0) 4 :=
    back 2 (forth 3 (back 6 (forth 7 (w0 2))))
  obtain ⟨S,hs,le⟩ := span_upper a b c
  exact ⟨⟨S,hs,le_antisymm le (lb S hs)⟩,lb⟩

abbrev Bit := Fin 2
abbrev Bits := Fin 15 → Bit

noncomputable def parity (a : Letter) : Bit :=
  if eHi a = eLo a then 0 else 1

noncomputable def send (a : Letter) : Bits :=
  ![eHi a,eHi a,eLo a,eLo a,eHi a,eHi a,eLo a,eLo a,parity a,parity a,parity a,parity a,eHi a,eLo a,parity a]

theorem decode : ∀ (k : Key) (a b : Letter),
    (∀ e : Fin 15, net.G (net.pos k) e → send a e = send b e) → a = b := by
  have h : ∀ a b : Letter, (eHi a = eHi b → eLo a = eLo b → a = b) ∧
      (eHi a = eHi b → parity a = parity b → a = b) ∧
      (eLo a = eLo b → parity a = parity b → a = b) := by decide
  intro k a b t
  fin_cases k
  · exact (h a b).1 (t 0 (.inl rfl)) (t 2 (.inl rfl))
  · exact (h a b).2.1 (t 5 (.inl rfl)) (t 9 (.inl rfl))
  · exact (h a b).2.2 (t 7 (.inl rfl)) (t 11 (.inl rfl))

noncomputable def accepts (v : Fin 13) (x : Box net v) (g : Attach.Ports net.G (fun _ => 2) v) :=
  ∃ a : Letter, (∀ k, x k = a) ∧ ∀ e, g e = send a e.val

theorem forced (w : Word) (f : Bits)
    (h : ∀ v, accepts v (view net w v) (fun e => f e.val)) :
    ∃ a : Letter, f = send a ∧ ∀ k, w k = a := by
  obtain ⟨a,_,ha⟩ := h 5
  have step (e j : Fin 15) (v : Fin 13) (he : net.G v e) (hj : net.G v j)
      (eq : ∀ b, send b e = send b j) (inJ : f j = send a j) : f e = send a e := by
    obtain ⟨b,_,hb⟩ := h v
    exact (hb ⟨e,he⟩).trans ((eq b).trans ((hb ⟨j,hj⟩).symm.trans (inJ.trans (eq a).symm)))
  have t12 : f 12 = send a 12 := ha ⟨12,.inr rfl⟩
  have t13 : f 13 = send a 13 := ha ⟨13,.inr rfl⟩
  have t14 : f 14 = send a 14 := ha ⟨14,.inl rfl⟩
  have t1 := step 1 12 3 (.inl rfl) (.inl rfl) (fun _ => rfl) t12
  have t3 := step 3 13 4 (.inl rfl) (.inl rfl) (fun _ => rfl) t13
  have t4 := step 4 12 3 (.inl rfl) (.inl rfl) (fun _ => rfl) t12
  have t5 := step 5 4 9 (.inr rfl) (.inr rfl) (fun _ => rfl) t4
  have t6 := step 6 13 4 (.inl rfl) (.inl rfl) (fun _ => rfl) t13
  have t7 := step 7 6 10 (.inr rfl) (.inr rfl) (fun _ => rfl) t6
  have t8 := step 8 14 6 (.inl rfl) (.inr rfl) (fun _ => rfl) t14
  have t9 := step 9 8 11 (.inr rfl) (.inr rfl) (fun _ => rfl) t8
  have t10 := step 10 14 6 (.inl rfl) (.inr rfl) (fun _ => rfl) t14
  have t11 := step 11 10 12 (.inr rfl) (.inr rfl) (fun _ => rfl) t10
  have t0 := step 0 1 7 (.inr rfl) (.inr rfl) (fun _ => rfl) t1
  have t2 := step 2 3 8 (.inr rfl) (.inr rfl) (fun _ => rfl) t3
  have eq : f = send a := by
    funext e
    fin_cases e
    · exact t0
    · exact t1
    · exact t2
    · exact t3
    · exact t4
    · exact t5
    · exact t6
    · exact t7
    · exact t8
    · exact t9
    · exact t10
    · exact t11
    · exact t12
    · exact t13
    · exact t14
  refine ⟨a,eq,?_⟩
  intro k
  obtain ⟨b,hb,t⟩ := h (net.pos k)
  have key : w k = b := hb ⟨k,rfl⟩
  rw [key]
  exact decode k b a (fun e he => (t ⟨e,he⟩).symm.trans (congrFun eq e))

theorem local_iff (w : Word) (f : Bits) :
    (∀ v, accepts v (view net w v) (fun e => f e.val)) ↔
    f = send (w 0) ∧ (w 0 = w 1 ∧ w 1 = w 2) := by
  constructor
  · intro h
    obtain ⟨a,eq,kw⟩ := forced w f h
    simp only [eq,kw,and_self]
  · rintro ⟨rfl,h₀,h₁⟩ v
    refine ⟨w 0,?_,fun _ => rfl⟩
    intro k
    change w k.val = w 0
    generalize k.val = i
    fin_cases i
    · rfl
    · exact h₀.symm
    · exact h₁.symm.trans h₀.symm

noncomputable def tables (R : Type*) [CommSemiring R] : Tables net (fun _ => 2) R :=
  fun v x g => if accepts v x g then 1 else 0

theorem coefficients (R : Type*) [CommSemiring R] (w : Word) :
    grouped net.G (fun _ => 2) (tables R) (view net w) = eval (diagonal R) w := by
  unfold grouped eval diagonal
  simp only [tables,Finset.prod_boole,Finset.mem_univ,forall_true_left]
  rw [Fintype.sum_eq_single (send (w 0))]
  · simp only [local_iff,eq_self_iff_true,true_and]
  · intro f hf
    exact if_neg (fun t => hf (((local_iff w f).mp t).1))

theorem realize (R : Type*) [CommSemiring R] :
    Branch.Real net (diagonal R) 32768 := by
  refine (form _).mpr ⟨fun _ => 2,fun _ => (by decide : 0 < 2),tables R,?_,coefficients R⟩
  change (∏ _e : Fin 15, 2) = (32768:ℕ)
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  decide

end TriangleGap.Butterfly.UnitGraph
