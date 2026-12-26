import WireMetric
noncomputable section
open scoped BigOperators Classical
open WireGraph
namespace TriangleGap.Butterfly.Core
open Branch

/- A, B, C, U, V, W, X are vertices 0 through 6. W checks parity.
   Each permitted edge is labeled by two distinct endpoints. -/
noncomputable def left : Fin 9 → Fin 7 := ![0,0,1,2,1,2,3,4,5]
noncomputable def right : Fin 9 → Fin 7 := ![3,4,3,4,6,6,5,5,6]
noncomputable abbrev net : Net where
  V := Fin 7
  E := Fin 9
  G := fun v e => v = left e ∨ v = right e
  pos := ![0,1,2]

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem simple : (∀ e, left e < right e) ∧
    ∀ e f, left e = left f → right e = right f → e = f := by decide

theorem binary : Binary net := by
  intro e x y z hx hy hz
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> rcases hz with rfl|rfl <;> simp

theorem w0 (v : Fin 7) : Walk net Finset.univ v v 0 := .nil

theorem forth (e : Fin 9) {x : Fin 7} {n : ℕ}
    (h : Walk net Finset.univ x (left e) n) :
    Walk net Finset.univ x (right e) (n+1) :=
  h.step e (Finset.mem_univ _) (.inl rfl) (.inr rfl)

theorem back (e : Fin 9) {x : Fin 7} {n : ℕ}
    (h : Walk net Finset.univ x (right e) n) :
    Walk net Finset.univ x (left e) (n+1) :=
  h.step e (Finset.mem_univ _) (.inr rfl) (.inl rfl)

theorem to_center (v : Fin 7) : Reach net Finset.univ v 5 := by
  fin_cases v
  · exact ⟨_,forth 6 (forth 0 (w0 0))⟩
  · exact ⟨_,forth 6 (forth 2 (w0 1))⟩
  · exact ⟨_,forth 7 (forth 3 (w0 2))⟩
  · exact ⟨_,forth 6 (w0 3)⟩
  · exact ⟨_,forth 7 (w0 4)⟩
  · exact ⟨_,w0 5⟩
  · exact ⟨_,back 8 (w0 6)⟩

theorem connected : Connected net :=
  fun x y => (to_center x).trans (to_center y).rev

noncomputable def levels : Key → Fin 7 → ℕ :=
  ![![0,2,2,1,1,2,3],
    ![2,0,2,1,3,2,1],
    ![2,2,0,3,1,2,1]]

theorem levels_lip (i : Key) (e : Fin 9) (x y : Fin 7)
    (hx : net.G x e) (hy : net.G y e) : levels i y ≤ levels i x + 1 := by
  have h : ∀ a b, levels a (left b) ≤ levels a (right b) + 1 ∧
      levels a (right b) ≤ levels a (left b) + 1 := by decide
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · exact Nat.le_succ _
  · exact (h i e).2
  · exact (h i e).1
  · exact Nat.le_succ _

theorem steiner : Steiner net 4 := by
  have lb : ∀ S, Spans net S → 4 ≤ S.card :=
    fun _ h => span_lower binary levels (by decide) levels_lip (by decide) h
  have a : Walk net Finset.univ (net.pos 0) (net.pos 0) 0 := .nil
  have b : Walk net Finset.univ (net.pos 1) (net.pos 0) 2 :=
    back 0 (forth 2 (w0 1))
  have c : Walk net Finset.univ (net.pos 2) (net.pos 0) 2 :=
    back 1 (forth 3 (w0 2))
  obtain ⟨S,hs,le⟩ := span_upper a b c
  exact ⟨⟨S,hs,le_antisymm le (lb S hs)⟩,lb⟩

abbrev Bit := Fin 2
abbrev Bits := Fin 9 → Bit

noncomputable def parity (a : Letter) : Bit :=
  if eHi a = eLo a then 0 else 1

noncomputable def send (a : Letter) : Bits :=
  ![eHi a,eLo a,eHi a,eLo a,parity a,parity a,eHi a,eLo a,parity a]

theorem decode : ∀ (k : Key) (a b : Letter),
    (∀ e : Fin 9, net.G (net.pos k) e → send a e = send b e) → a = b := by
  have h : ∀ a b : Letter, (eHi a = eHi b → eLo a = eLo b → a = b) ∧
      (eHi a = eHi b → parity a = parity b → a = b) ∧
      (eLo a = eLo b → parity a = parity b → a = b) := by decide
  intro k a b t
  fin_cases k
  · exact (h a b).1 (t 0 (.inl rfl)) (t 1 (.inl rfl))
  · exact (h a b).2.1 (t 2 (.inl rfl)) (t 4 (.inl rfl))
  · exact (h a b).2.2 (t 3 (.inl rfl)) (t 5 (.inl rfl))

noncomputable def accepts (v : Fin 7) (x : Box net v) (g : Attach.Ports net.G (fun _ => 2) v) :=
  ∃ a : Letter, (∀ k, x k = a) ∧ ∀ e, g e = send a e.val

theorem forced (w : Word) (f : Bits)
    (h : ∀ v, accepts v (view net w v) (fun e => f e.val)) :
    ∃ a : Letter, f = send a ∧ ∀ k, w k = a := by
  obtain ⟨a,_,ha⟩ := h 5
  have step (e j : Fin 9) (v : Fin 7) (he : net.G v e) (hj : net.G v j)
      (eq : ∀ b, send b e = send b j) (inJ : f j = send a j) : f e = send a e := by
    obtain ⟨b,_,hb⟩ := h v
    exact (hb ⟨e,he⟩).trans ((eq b).trans ((hb ⟨j,hj⟩).symm.trans (inJ.trans (eq a).symm)))
  have t6 : f 6 = send a 6 := ha ⟨6,.inr rfl⟩
  have t7 : f 7 = send a 7 := ha ⟨7,.inr rfl⟩
  have t8 : f 8 = send a 8 := ha ⟨8,.inl rfl⟩
  have t0 := step 0 6 3 (.inr rfl) (.inl rfl) (fun _ => rfl) t6
  have t1 := step 1 7 4 (.inr rfl) (.inl rfl) (fun _ => rfl) t7
  have t2 := step 2 6 3 (.inr rfl) (.inl rfl) (fun _ => rfl) t6
  have t3 := step 3 7 4 (.inr rfl) (.inl rfl) (fun _ => rfl) t7
  have t4 := step 4 8 6 (.inr rfl) (.inr rfl) (fun _ => rfl) t8
  have t5 := step 5 8 6 (.inr rfl) (.inr rfl) (fun _ => rfl) t8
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
    Branch.Real net (diagonal R) 512 := by
  refine (form _).mpr ⟨fun _ => 2,fun _ => (by decide : 0 < 2),tables R,?_,coefficients R⟩
  change (∏ _e : Fin 9, 2) = (512:ℕ)
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  decide

end TriangleGap.Butterfly.Core
