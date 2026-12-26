import ButterflyCore
import Weighted
import ConeMasks
noncomputable section
open scoped BigOperators Classical
namespace TriangleGap.Butterfly.Core
open Branch
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

noncomputable def twoColor (m : ℕ) : Fin 7 → Key :=
  match m with
  | 3 => ![1,0,0,0,0,0,0]
  | 20 => ![0,1,0,0,0,0,0]
  | 40 => ![0,0,1,0,0,0,0]
  | 70 => ![1,0,0,1,0,0,0]
  | 137 => ![1,0,0,0,1,0,0]
  | 268 => ![1,0,0,1,1,1,0]
  | 81 => ![0,1,0,1,0,0,0]
  | 292 => ![1,0,1,1,1,1,0]
  | 161 => ![1,0,1,0,1,0,0]
  | 162 => ![0,0,1,0,1,0,0]
  | 280 => ![1,1,0,1,1,1,0]
  | 82 => ![1,1,0,1,0,0,0]
  | 204 => ![1,0,0,1,1,0,0]
  | 390 => ![1,0,0,1,0,1,0]
  | 329 => ![1,0,0,0,1,1,0]
  | 401 => ![0,1,0,1,0,1,0]
  | 353 => ![1,0,1,0,1,1,0]
  | 228 => ![1,0,1,1,1,0,0]
  | 354 => ![0,0,1,0,1,1,0]
  | 402 => ![1,1,0,1,0,1,0]
  | 216 => ![1,1,0,1,1,0,0]
  | _ => fun _ => 0

noncomputable def isolated (m : ℕ) : Key :=
  match m with
  | 3 => 0
  | 20 => 1
  | 40 => 2
  | 70 => 0
  | 137 => 0
  | 268 => 0
  | 81 => 1
  | 292 => 1
  | 161 => 1
  | 162 => 2
  | 280 => 2
  | 82 => 2
  | 204 => 0
  | 390 => 0
  | 329 => 0
  | 401 => 1
  | 353 => 1
  | 228 => 1
  | 354 => 2
  | 402 => 2
  | 216 => 2
  | _ => 0

noncomputable def threeColor (m : ℕ) : Fin 7 → Key :=
  match m with
  | 60 => ![0,1,2,0,0,0,0]
  | 300 => ![0,1,2,0,0,0,1]
  | 169 => ![0,1,2,1,0,1,1]
  | 43 => ![0,1,2,1,1,1,1]
  | 163 => ![0,1,2,1,2,1,1]
  | 284 => ![0,1,2,0,0,0,2]
  | 86 => ![0,1,2,0,2,2,2]
  | 83 => ![0,1,2,1,2,2,2]
  | 23 => ![0,1,2,2,2,2,2]
  | 121 => ![0,1,2,1,0,0,0]
  | 182 => ![0,1,2,0,2,0,0]
  | 361 => ![0,1,2,1,0,0,1]
  | 422 => ![0,1,2,0,2,0,1]
  | 236 => ![0,1,2,0,0,1,1]
  | 110 => ![0,1,2,0,1,1,1]
  | 230 => ![0,1,2,0,2,1,1]
  | 358 => ![0,1,2,0,2,2,1]
  | 355 => ![0,1,2,1,2,2,1]
  | 295 => ![0,1,2,2,2,2,1]
  | 345 => ![0,1,2,1,0,0,2]
  | 406 => ![0,1,2,0,2,0,2]
  | 409 => ![0,1,2,1,0,1,2]
  | 283 => ![0,1,2,1,1,1,2]
  | 403 => ![0,1,2,1,2,1,2]
  | 220 => ![0,1,2,0,0,2,2]
  | 217 => ![0,1,2,1,0,2,2]
  | 157 => ![0,1,2,2,0,2,2]
  | _ => fun _ => 0

theorem twoValid (m : ℕ) (hm : m ∈ Cone9.twoCuts) :
    (∀ k, twoColor m (net.pos k) = twoColor m (net.pos (isolated m)) ↔ k = isolated m) ∧
    (∀ e, twoColor m (left e) ≠ twoColor m (right e) ↔ m.testBit e.val = true) := by
  simp only [Cone9.twoCuts,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals decide

theorem threeValid (m : ℕ) (hm : m ∈ Cone9.threeCuts) :
    (∀ k, threeColor m (net.pos k) = k) ∧
    (∀ e, threeColor m (left e) ≠ threeColor m (right e) ↔ m.testBit e.val = true) := by
  simp only [Cone9.threeCuts,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals decide

theorem twoCutBound {R : Type*} [CommRing R] [Nontrivial R]
    {D : Fin 9 → ℕ} (h : Fits net (diagonal R) D)
    (m : ℕ) (hm : m ∈ Cone9.twoCuts) :
    (2:ℝ) ≤ ∑ e ∈ Cone9.edges m, bitsOf (D e) := by
  obtain ⟨sep,edge⟩ := twoValid m hm
  have eq : Finset.univ.filter (fun e => twoColor m (left e) ≠ twoColor m (right e)) =
      Cone9.edges m := by
    ext e
    simp [Cone9.edges,edge]
  rw [← eq]
  exact two_bound net h (diagonal_cuts R) (twoColor m) left right
    (fun _ _ => Iff.rfl) (isolated m) sep

theorem threeCutBound {R : Type*} [CommRing R] [Nontrivial R]
    {D : Fin 9 → ℕ} (h : Fits net (diagonal R) D)
    (m : ℕ) (hm : m ∈ Cone9.threeCuts) :
    (4:ℝ) ≤ ∑ e ∈ Cone9.edges m, bitsOf (D e) := by
  obtain ⟨sep,edge⟩ := threeValid m hm
  have eq : Finset.univ.filter (fun e => threeColor m (left e) ≠ threeColor m (right e)) =
      Cone9.edges m := by
    ext e
    simp [Cone9.edges,edge]
  rw [← eq]
  exact three_bound net h (threeColor m) left right (fun _ _ => Iff.rfl) sep

noncomputable def route15 : Route net where
  S := Cone9.edges 15
  color := ![1,2,1,2,0,0,0,0,0]
  root := 0
  supply := by
    intro e he
    fin_cases e
    · exact Fed.next (N := net) 0 2 3 (Fed.start (N := net) 2 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    · exact Fed.next (N := net) 1 3 4 (Fed.start (N := net) 3 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    · exact Fed.start (N := net) 2 (by decide) (by decide)
    · exact Fed.start (N := net) 3 (by decide) (by decide)
    · exact False.elim ((by decide : ¬ (4:Fin 9) ∈ Cone9.edges 15) he)
    · exact False.elim ((by decide : ¬ (5:Fin 9) ∈ Cone9.edges 15) he)
    · exact False.elim ((by decide : ¬ (6:Fin 9) ∈ Cone9.edges 15) he)
    · exact False.elim ((by decide : ¬ (7:Fin 9) ∈ Cone9.edges 15) he)
    · exact False.elim ((by decide : ¬ (8:Fin 9) ∈ Cone9.edges 15) he)
  deliver := by decide

noncomputable def route53 : Route net where
  S := Cone9.edges 53
  color := ![0,0,0,0,2,2,0,0,0]
  root := 1
  supply := by
    intro e he
    fin_cases e
    · exact Fed.start (N := net) 0 (by decide) (by decide)
    · exact False.elim ((by decide : ¬ (1:Fin 9) ∈ Cone9.edges 53) he)
    · exact Fed.next (N := net) 2 0 3 (Fed.start (N := net) 0 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    · exact False.elim ((by decide : ¬ (3:Fin 9) ∈ Cone9.edges 53) he)
    · exact Fed.next (N := net) 4 5 6 (Fed.start (N := net) 5 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    · exact Fed.start (N := net) 5 (by decide) (by decide)
    · exact False.elim ((by decide : ¬ (6:Fin 9) ∈ Cone9.edges 53) he)
    · exact False.elim ((by decide : ¬ (7:Fin 9) ∈ Cone9.edges 53) he)
    · exact False.elim ((by decide : ¬ (8:Fin 9) ∈ Cone9.edges 53) he)
  deliver := by decide

noncomputable def route58 : Route net where
  S := Cone9.edges 58
  color := ![0,0,0,0,1,1,0,0,0]
  root := 2
  supply := by
    intro e he
    fin_cases e
    · exact False.elim ((by decide : ¬ (0:Fin 9) ∈ Cone9.edges 58) he)
    · exact Fed.start (N := net) 1 (by decide) (by decide)
    · exact False.elim ((by decide : ¬ (2:Fin 9) ∈ Cone9.edges 58) he)
    · exact Fed.next (N := net) 3 1 4 (Fed.start (N := net) 1 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    · exact Fed.start (N := net) 4 (by decide) (by decide)
    · exact Fed.next (N := net) 5 4 6 (Fed.start (N := net) 4 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    · exact False.elim ((by decide : ¬ (6:Fin 9) ∈ Cone9.edges 58) he)
    · exact False.elim ((by decide : ¬ (7:Fin 9) ∈ Cone9.edges 58) he)
    · exact False.elim ((by decide : ¬ (8:Fin 9) ∈ Cone9.edges 58) he)
  deliver := by decide

noncomputable def route205 : Route net where
  S := Cone9.edges 205
  color := ![0,0,1,2,0,0,2,2,0]
  root := 3
  supply := by
    intro e he
    fin_cases e
    · exact Fed.start (N := net) 0 (by decide) (by decide)
    · exact False.elim ((by decide : ¬ (1:Fin 9) ∈ Cone9.edges 205) he)
    · exact Fed.start (N := net) 2 (by decide) (by decide)
    · exact Fed.start (N := net) 3 (by decide) (by decide)
    · exact False.elim ((by decide : ¬ (4:Fin 9) ∈ Cone9.edges 205) he)
    · exact False.elim ((by decide : ¬ (5:Fin 9) ∈ Cone9.edges 205) he)
    · exact Fed.next (N := net) 6 7 5 (Fed.next (N := net) 7 3 4 (Fed.start (N := net) 3 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    · exact Fed.next (N := net) 7 3 4 (Fed.start (N := net) 3 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    · exact False.elim ((by decide : ¬ (8:Fin 9) ∈ Cone9.edges 205) he)
  deliver := by decide

noncomputable def route206 : Route net where
  S := Cone9.edges 206
  color := ![0,0,1,2,0,0,1,1,0]
  root := 4
  supply := by
    intro e he
    fin_cases e
    · exact False.elim ((by decide : ¬ (0:Fin 9) ∈ Cone9.edges 206) he)
    · exact Fed.start (N := net) 1 (by decide) (by decide)
    · exact Fed.start (N := net) 2 (by decide) (by decide)
    · exact Fed.start (N := net) 3 (by decide) (by decide)
    · exact False.elim ((by decide : ¬ (4:Fin 9) ∈ Cone9.edges 206) he)
    · exact False.elim ((by decide : ¬ (5:Fin 9) ∈ Cone9.edges 206) he)
    · exact Fed.next (N := net) 6 2 3 (Fed.start (N := net) 2 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    · exact Fed.next (N := net) 7 6 5 (Fed.next (N := net) 6 2 3 (Fed.start (N := net) 2 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    · exact False.elim ((by decide : ¬ (8:Fin 9) ∈ Cone9.edges 206) he)
  deliver := by decide

noncomputable def route246 : Route net where
  S := Cone9.edges 246
  color := ![0,0,0,0,2,2,0,0,0]
  root := 1
  supply := by
    intro e he
    fin_cases e
    · exact False.elim ((by decide : ¬ (0:Fin 9) ∈ Cone9.edges 246) he)
    · exact Fed.start (N := net) 1 (by decide) (by decide)
    · exact Fed.next (N := net) 2 6 3 (Fed.next (N := net) 6 7 5 (Fed.next (N := net) 7 1 4 (Fed.start (N := net) 1 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    · exact False.elim ((by decide : ¬ (3:Fin 9) ∈ Cone9.edges 246) he)
    · exact Fed.next (N := net) 4 5 6 (Fed.start (N := net) 5 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    · exact Fed.start (N := net) 5 (by decide) (by decide)
    · exact Fed.next (N := net) 6 7 5 (Fed.next (N := net) 7 1 4 (Fed.start (N := net) 1 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    · exact Fed.next (N := net) 7 1 4 (Fed.start (N := net) 1 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    · exact False.elim ((by decide : ¬ (8:Fin 9) ∈ Cone9.edges 246) he)
  deliver := by decide

noncomputable def route249 : Route net where
  S := Cone9.edges 249
  color := ![0,0,0,0,1,1,0,0,0]
  root := 2
  supply := by
    intro e he
    fin_cases e
    · exact Fed.start (N := net) 0 (by decide) (by decide)
    · exact False.elim ((by decide : ¬ (1:Fin 9) ∈ Cone9.edges 249) he)
    · exact False.elim ((by decide : ¬ (2:Fin 9) ∈ Cone9.edges 249) he)
    · exact Fed.next (N := net) 3 7 4 (Fed.next (N := net) 7 6 5 (Fed.next (N := net) 6 0 3 (Fed.start (N := net) 0 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    · exact Fed.start (N := net) 4 (by decide) (by decide)
    · exact Fed.next (N := net) 5 4 6 (Fed.start (N := net) 4 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    · exact Fed.next (N := net) 6 0 3 (Fed.start (N := net) 0 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    · exact Fed.next (N := net) 7 6 5 (Fed.next (N := net) 6 0 3 (Fed.start (N := net) 0 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    · exact False.elim ((by decide : ¬ (8:Fin 9) ∈ Cone9.edges 249) he)
  deliver := by decide

noncomputable def route347 : Route net where
  S := Cone9.edges 347
  color := ![1,2,0,2,1,0,1,0,1]
  root := 0
  supply := by
    intro e he
    fin_cases e
    · exact Fed.next (N := net) 0 6 3 (Fed.next (N := net) 6 8 5 (Fed.next (N := net) 8 4 6 (Fed.start (N := net) 4 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    · exact Fed.next (N := net) 1 3 4 (Fed.start (N := net) 3 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    · exact False.elim ((by decide : ¬ (2:Fin 9) ∈ Cone9.edges 347) he)
    · exact Fed.start (N := net) 3 (by decide) (by decide)
    · exact Fed.start (N := net) 4 (by decide) (by decide)
    · exact False.elim ((by decide : ¬ (5:Fin 9) ∈ Cone9.edges 347) he)
    · exact Fed.next (N := net) 6 8 5 (Fed.next (N := net) 8 4 6 (Fed.start (N := net) 4 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    · exact False.elim ((by decide : ¬ (7:Fin 9) ∈ Cone9.edges 347) he)
    · exact Fed.next (N := net) 8 4 6 (Fed.start (N := net) 4 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
  deliver := by decide

noncomputable def route357 : Route net where
  S := Cone9.edges 357
  color := ![0,0,1,0,0,2,2,0,2]
  root := 3
  supply := by
    intro e he
    fin_cases e
    · exact Fed.start (N := net) 0 (by decide) (by decide)
    · exact False.elim ((by decide : ¬ (1:Fin 9) ∈ Cone9.edges 357) he)
    · exact Fed.start (N := net) 2 (by decide) (by decide)
    · exact False.elim ((by decide : ¬ (3:Fin 9) ∈ Cone9.edges 357) he)
    · exact False.elim ((by decide : ¬ (4:Fin 9) ∈ Cone9.edges 357) he)
    · exact Fed.start (N := net) 5 (by decide) (by decide)
    · exact Fed.next (N := net) 6 8 5 (Fed.next (N := net) 8 5 6 (Fed.start (N := net) 5 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    · exact False.elim ((by decide : ¬ (7:Fin 9) ∈ Cone9.edges 357) he)
    · exact Fed.next (N := net) 8 5 6 (Fed.start (N := net) 5 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
  deliver := by decide

noncomputable def route366 : Route net where
  S := Cone9.edges 366
  color := ![0,0,1,0,0,1,1,0,1]
  root := 2
  supply := by
    intro e he
    fin_cases e
    · exact False.elim ((by decide : ¬ (0:Fin 9) ∈ Cone9.edges 366) he)
    · exact Fed.start (N := net) 1 (by decide) (by decide)
    · exact Fed.start (N := net) 2 (by decide) (by decide)
    · exact Fed.next (N := net) 3 1 4 (Fed.start (N := net) 1 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    · exact False.elim ((by decide : ¬ (4:Fin 9) ∈ Cone9.edges 366) he)
    · exact Fed.next (N := net) 5 8 6 (Fed.next (N := net) 8 6 5 (Fed.next (N := net) 6 2 3 (Fed.start (N := net) 2 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    · exact Fed.next (N := net) 6 2 3 (Fed.start (N := net) 2 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    · exact False.elim ((by decide : ¬ (7:Fin 9) ∈ Cone9.edges 366) he)
    · exact Fed.next (N := net) 8 6 5 (Fed.next (N := net) 6 2 3 (Fed.start (N := net) 2 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
  deliver := by decide

noncomputable def route369 : Route net where
  S := Cone9.edges 369
  color := ![0,0,0,0,1,2,0,0,0]
  root := 6
  supply := by
    intro e he
    fin_cases e
    · exact Fed.start (N := net) 0 (by decide) (by decide)
    · exact False.elim ((by decide : ¬ (1:Fin 9) ∈ Cone9.edges 369) he)
    · exact False.elim ((by decide : ¬ (2:Fin 9) ∈ Cone9.edges 369) he)
    · exact False.elim ((by decide : ¬ (3:Fin 9) ∈ Cone9.edges 369) he)
    · exact Fed.start (N := net) 4 (by decide) (by decide)
    · exact Fed.start (N := net) 5 (by decide) (by decide)
    · exact Fed.next (N := net) 6 0 3 (Fed.start (N := net) 0 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    · exact False.elim ((by decide : ¬ (7:Fin 9) ∈ Cone9.edges 369) he)
    · exact Fed.next (N := net) 8 6 5 (Fed.next (N := net) 6 0 3 (Fed.start (N := net) 0 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
  deliver := by decide

noncomputable def route410 : Route net where
  S := Cone9.edges 410
  color := ![0,0,0,2,1,0,0,1,1]
  root := 4
  supply := by
    intro e he
    fin_cases e
    · exact False.elim ((by decide : ¬ (0:Fin 9) ∈ Cone9.edges 410) he)
    · exact Fed.start (N := net) 1 (by decide) (by decide)
    · exact False.elim ((by decide : ¬ (2:Fin 9) ∈ Cone9.edges 410) he)
    · exact Fed.start (N := net) 3 (by decide) (by decide)
    · exact Fed.start (N := net) 4 (by decide) (by decide)
    · exact False.elim ((by decide : ¬ (5:Fin 9) ∈ Cone9.edges 410) he)
    · exact False.elim ((by decide : ¬ (6:Fin 9) ∈ Cone9.edges 410) he)
    · exact Fed.next (N := net) 7 8 5 (Fed.next (N := net) 8 4 6 (Fed.start (N := net) 4 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    · exact Fed.next (N := net) 8 4 6 (Fed.start (N := net) 4 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
  deliver := by decide

noncomputable def route413 : Route net where
  S := Cone9.edges 413
  color := ![0,0,0,2,2,0,0,2,2]
  root := 1
  supply := by
    intro e he
    fin_cases e
    · exact Fed.start (N := net) 0 (by decide) (by decide)
    · exact False.elim ((by decide : ¬ (1:Fin 9) ∈ Cone9.edges 413) he)
    · exact Fed.next (N := net) 2 0 3 (Fed.start (N := net) 0 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    · exact Fed.start (N := net) 3 (by decide) (by decide)
    · exact Fed.next (N := net) 4 8 6 (Fed.next (N := net) 8 7 5 (Fed.next (N := net) 7 3 4 (Fed.start (N := net) 3 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    · exact False.elim ((by decide : ¬ (5:Fin 9) ∈ Cone9.edges 413) he)
    · exact False.elim ((by decide : ¬ (6:Fin 9) ∈ Cone9.edges 413) he)
    · exact Fed.next (N := net) 7 3 4 (Fed.start (N := net) 3 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    · exact Fed.next (N := net) 8 7 5 (Fed.next (N := net) 7 3 4 (Fed.start (N := net) 3 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
  deliver := by decide

noncomputable def route423 : Route net where
  S := Cone9.edges 423
  color := ![1,2,1,0,0,2,0,2,2]
  root := 0
  supply := by
    intro e he
    fin_cases e
    · exact Fed.next (N := net) 0 2 3 (Fed.start (N := net) 2 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    · exact Fed.next (N := net) 1 7 4 (Fed.next (N := net) 7 8 5 (Fed.next (N := net) 8 5 6 (Fed.start (N := net) 5 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    · exact Fed.start (N := net) 2 (by decide) (by decide)
    · exact False.elim ((by decide : ¬ (3:Fin 9) ∈ Cone9.edges 423) he)
    · exact False.elim ((by decide : ¬ (4:Fin 9) ∈ Cone9.edges 423) he)
    · exact Fed.start (N := net) 5 (by decide) (by decide)
    · exact False.elim ((by decide : ¬ (6:Fin 9) ∈ Cone9.edges 423) he)
    · exact Fed.next (N := net) 7 8 5 (Fed.next (N := net) 8 5 6 (Fed.start (N := net) 5 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    · exact Fed.next (N := net) 8 5 6 (Fed.start (N := net) 5 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
  deliver := by decide

noncomputable def route434 : Route net where
  S := Cone9.edges 434
  color := ![0,0,0,0,1,2,0,0,0]
  root := 6
  supply := by
    intro e he
    fin_cases e
    · exact False.elim ((by decide : ¬ (0:Fin 9) ∈ Cone9.edges 434) he)
    · exact Fed.start (N := net) 1 (by decide) (by decide)
    · exact False.elim ((by decide : ¬ (2:Fin 9) ∈ Cone9.edges 434) he)
    · exact False.elim ((by decide : ¬ (3:Fin 9) ∈ Cone9.edges 434) he)
    · exact Fed.start (N := net) 4 (by decide) (by decide)
    · exact Fed.start (N := net) 5 (by decide) (by decide)
    · exact False.elim ((by decide : ¬ (6:Fin 9) ∈ Cone9.edges 434) he)
    · exact Fed.next (N := net) 7 1 4 (Fed.start (N := net) 1 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    · exact Fed.next (N := net) 8 7 5 (Fed.next (N := net) 7 1 4 (Fed.start (N := net) 1 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
  deliver := by decide

noncomputable def route473 : Route net where
  S := Cone9.edges 473
  color := ![0,0,0,2,1,0,0,2,1]
  root := 5
  supply := by
    intro e he
    fin_cases e
    · exact Fed.start (N := net) 0 (by decide) (by decide)
    · exact False.elim ((by decide : ¬ (1:Fin 9) ∈ Cone9.edges 473) he)
    · exact False.elim ((by decide : ¬ (2:Fin 9) ∈ Cone9.edges 473) he)
    · exact Fed.start (N := net) 3 (by decide) (by decide)
    · exact Fed.start (N := net) 4 (by decide) (by decide)
    · exact False.elim ((by decide : ¬ (5:Fin 9) ∈ Cone9.edges 473) he)
    · exact Fed.next (N := net) 6 0 3 (Fed.start (N := net) 0 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    · exact Fed.next (N := net) 7 3 4 (Fed.start (N := net) 3 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    · exact Fed.next (N := net) 8 4 6 (Fed.start (N := net) 4 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
  deliver := by decide

noncomputable def route486 : Route net where
  S := Cone9.edges 486
  color := ![0,0,1,0,0,2,1,0,2]
  root := 5
  supply := by
    intro e he
    fin_cases e
    · exact False.elim ((by decide : ¬ (0:Fin 9) ∈ Cone9.edges 486) he)
    · exact Fed.start (N := net) 1 (by decide) (by decide)
    · exact Fed.start (N := net) 2 (by decide) (by decide)
    · exact False.elim ((by decide : ¬ (3:Fin 9) ∈ Cone9.edges 486) he)
    · exact False.elim ((by decide : ¬ (4:Fin 9) ∈ Cone9.edges 486) he)
    · exact Fed.start (N := net) 5 (by decide) (by decide)
    · exact Fed.next (N := net) 6 2 3 (Fed.start (N := net) 2 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    · exact Fed.next (N := net) 7 1 4 (Fed.start (N := net) 1 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    · exact Fed.next (N := net) 8 5 6 (Fed.start (N := net) 5 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
  deliver := by decide

theorem routeWitness (m : ℕ) (hm : m ∈ Cone9.trees) :
    ∃ r : Route net, r.S = Cone9.edges m := by
  simp only [Cone9.trees,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨route15,rfl⟩
  · exact ⟨route53,rfl⟩
  · exact ⟨route58,rfl⟩
  · exact ⟨route205,rfl⟩
  · exact ⟨route206,rfl⟩
  · exact ⟨route246,rfl⟩
  · exact ⟨route249,rfl⟩
  · exact ⟨route347,rfl⟩
  · exact ⟨route357,rfl⟩
  · exact ⟨route366,rfl⟩
  · exact ⟨route369,rfl⟩
  · exact ⟨route410,rfl⟩
  · exact ⟨route413,rfl⟩
  · exact ⟨route423,rfl⟩
  · exact ⟨route434,rfl⟩
  · exact ⟨route473,rfl⟩
  · exact ⟨route486,rfl⟩

#print axioms twoValid
#print axioms threeValid
#print axioms twoCutBound
#print axioms threeCutBound
#print axioms routeWitness
end TriangleGap.Butterfly.Core

