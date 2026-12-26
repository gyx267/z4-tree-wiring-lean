import CutRoutes
import Mathlib.Data.Finset.Powerset
noncomputable section
open scoped BigOperators Classical
namespace TriangleGap.Butterfly.Core
open Branch

private theorem walk_sameColor {S : Finset (Fin 9)} {x y : Fin 7} {n : ℕ}
    (col : Fin 7 → Key)
    (h : ∀ e ∈ S, col (left e) = col (right e))
    (p : Walk net S x y n) : col x = col y := by
  induction p with
  | nil => rfl
  | step p e he a b ih =>
    have h' := h e he
    rcases a with rfl|rfl <;> rcases b with rfl|rfl
    · exact ih
    · exact ih.trans h'
    · exact ih.trans h'.symm
    · exact ih

theorem spansHitsTwoCut (S : Finset (Fin 9)) (hS : Spans net S)
    {m : ℕ} (hm : m ∈ Cone9.twoCuts) :
    (S ∩ Cone9.edges m).Nonempty := by
  obtain ⟨sep,edges_eq⟩ := twoValid m hm
  by_contra h
  have he : ∀ e ∈ S, twoColor m (left e) = twoColor m (right e) := by
    intro e he
    by_contra hcross
    exact h ⟨e,Finset.mem_inter.mpr ⟨he,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(edges_eq e).mp hcross⟩⟩⟩
  let i : Key := isolated m + 1
  have hd : i ≠ isolated m := (by decide : ∀ k : Key, k+1 ≠ k) (isolated m)
  obtain ⟨n,p⟩ := hS (isolated m) i
  exact hd ((sep i).mp (walk_sameColor (twoColor m) he p).symm)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem boolCover :
    ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool,
    ((b0 || b1) && ((b2 || b4) && ((b3 || b5) && ((b1 || (b2 || b6)) && ((b0 || (b3 || b7)) && ((b2 || (b3 || b8)) && ((b0 || (b4 || b6)) && ((b2 || (b5 || b8)) && ((b0 || (b5 || b7)) && ((b1 || (b5 || b7)) && ((b3 || (b4 || b8)) && ((b1 || (b4 || b6)) && ((b2 || (b3 || (b6 || b7))) && ((b1 || (b2 || (b7 || b8))) && ((b0 || (b3 || (b6 || b8))) && ((b0 || (b4 || (b7 || b8))) && ((b0 || (b5 || (b6 || b8))) && ((b2 || (b5 || (b6 || b7))) && ((b1 || (b5 || (b6 || b8))) && ((b1 || (b4 || (b7 || b8))) && (b3 || (b4 || (b6 || b7))))))))))))))))))))))) = true → ((b0 && (b1 && (b2 && b3))) || ((b0 && (b2 && (b4 && b5))) || ((b1 && (b3 && (b4 && b5))) || ((b0 && (b2 && (b3 && (b6 && b7)))) || ((b1 && (b2 && (b3 && (b6 && b7)))) || ((b1 && (b2 && (b4 && (b5 && (b6 && b7))))) || ((b0 && (b3 && (b4 && (b5 && (b6 && b7))))) || ((b0 && (b1 && (b3 && (b4 && (b6 && b8))))) || ((b0 && (b2 && (b5 && (b6 && b8)))) || ((b1 && (b2 && (b3 && (b5 && (b6 && b8))))) || ((b0 && (b4 && (b5 && (b6 && b8)))) || ((b1 && (b3 && (b4 && (b7 && b8)))) || ((b0 && (b2 && (b3 && (b4 && (b7 && b8))))) || ((b0 && (b1 && (b2 && (b5 && (b7 && b8))))) || ((b1 && (b4 && (b5 && (b7 && b8)))) || ((b0 && (b3 && (b4 && (b6 && (b7 && b8))))) || (b1 && (b2 && (b5 && (b6 && (b7 && b8))))))))))))))))))))) = true := by decide

set_option maxHeartbeats 0 in
theorem treeCoverCheck (S : Finset (Fin 9))
    (h : ∀ m ∈ Cone9.twoCuts, (S ∩ Cone9.edges m).Nonempty) :
    ∃ m ∈ Cone9.trees, Cone9.edges m ⊆ S := by
  have h3 : (decide ((0:Fin 9) ∈ S) || decide ((1:Fin 9) ∈ S)) = true := by
    obtain ⟨e,he⟩ := h 3 (by decide)
    obtain ⟨hin,hedge⟩ := Finset.mem_inter.mp he
    fin_cases e
    · change (0:Fin 9) ∈ S at hin
      simp [hin]
    · change (1:Fin 9) ∈ S at hin
      simp [hin]
    · exact False.elim ((by decide : ¬ (2:Fin 9) ∈ Cone9.edges 3) hedge)
    · exact False.elim ((by decide : ¬ (3:Fin 9) ∈ Cone9.edges 3) hedge)
    · exact False.elim ((by decide : ¬ (4:Fin 9) ∈ Cone9.edges 3) hedge)
    · exact False.elim ((by decide : ¬ (5:Fin 9) ∈ Cone9.edges 3) hedge)
    · exact False.elim ((by decide : ¬ (6:Fin 9) ∈ Cone9.edges 3) hedge)
    · exact False.elim ((by decide : ¬ (7:Fin 9) ∈ Cone9.edges 3) hedge)
    · exact False.elim ((by decide : ¬ (8:Fin 9) ∈ Cone9.edges 3) hedge)
  have h20 : (decide ((2:Fin 9) ∈ S) || decide ((4:Fin 9) ∈ S)) = true := by
    obtain ⟨e,he⟩ := h 20 (by decide)
    obtain ⟨hin,hedge⟩ := Finset.mem_inter.mp he
    fin_cases e
    · exact False.elim ((by decide : ¬ (0:Fin 9) ∈ Cone9.edges 20) hedge)
    · exact False.elim ((by decide : ¬ (1:Fin 9) ∈ Cone9.edges 20) hedge)
    · change (2:Fin 9) ∈ S at hin
      simp [hin]
    · exact False.elim ((by decide : ¬ (3:Fin 9) ∈ Cone9.edges 20) hedge)
    · change (4:Fin 9) ∈ S at hin
      simp [hin]
    · exact False.elim ((by decide : ¬ (5:Fin 9) ∈ Cone9.edges 20) hedge)
    · exact False.elim ((by decide : ¬ (6:Fin 9) ∈ Cone9.edges 20) hedge)
    · exact False.elim ((by decide : ¬ (7:Fin 9) ∈ Cone9.edges 20) hedge)
    · exact False.elim ((by decide : ¬ (8:Fin 9) ∈ Cone9.edges 20) hedge)
  have h40 : (decide ((3:Fin 9) ∈ S) || decide ((5:Fin 9) ∈ S)) = true := by
    obtain ⟨e,he⟩ := h 40 (by decide)
    obtain ⟨hin,hedge⟩ := Finset.mem_inter.mp he
    fin_cases e
    · exact False.elim ((by decide : ¬ (0:Fin 9) ∈ Cone9.edges 40) hedge)
    · exact False.elim ((by decide : ¬ (1:Fin 9) ∈ Cone9.edges 40) hedge)
    · exact False.elim ((by decide : ¬ (2:Fin 9) ∈ Cone9.edges 40) hedge)
    · change (3:Fin 9) ∈ S at hin
      simp [hin]
    · exact False.elim ((by decide : ¬ (4:Fin 9) ∈ Cone9.edges 40) hedge)
    · change (5:Fin 9) ∈ S at hin
      simp [hin]
    · exact False.elim ((by decide : ¬ (6:Fin 9) ∈ Cone9.edges 40) hedge)
    · exact False.elim ((by decide : ¬ (7:Fin 9) ∈ Cone9.edges 40) hedge)
    · exact False.elim ((by decide : ¬ (8:Fin 9) ∈ Cone9.edges 40) hedge)
  have h70 : (decide ((1:Fin 9) ∈ S) || (decide ((2:Fin 9) ∈ S) || decide ((6:Fin 9) ∈ S))) = true := by
    obtain ⟨e,he⟩ := h 70 (by decide)
    obtain ⟨hin,hedge⟩ := Finset.mem_inter.mp he
    fin_cases e
    · exact False.elim ((by decide : ¬ (0:Fin 9) ∈ Cone9.edges 70) hedge)
    · change (1:Fin 9) ∈ S at hin
      simp [hin]
    · change (2:Fin 9) ∈ S at hin
      simp [hin]
    · exact False.elim ((by decide : ¬ (3:Fin 9) ∈ Cone9.edges 70) hedge)
    · exact False.elim ((by decide : ¬ (4:Fin 9) ∈ Cone9.edges 70) hedge)
    · exact False.elim ((by decide : ¬ (5:Fin 9) ∈ Cone9.edges 70) hedge)
    · change (6:Fin 9) ∈ S at hin
      simp [hin]
    · exact False.elim ((by decide : ¬ (7:Fin 9) ∈ Cone9.edges 70) hedge)
    · exact False.elim ((by decide : ¬ (8:Fin 9) ∈ Cone9.edges 70) hedge)
  have h137 : (decide ((0:Fin 9) ∈ S) || (decide ((3:Fin 9) ∈ S) || decide ((7:Fin 9) ∈ S))) = true := by
    obtain ⟨e,he⟩ := h 137 (by decide)
    obtain ⟨hin,hedge⟩ := Finset.mem_inter.mp he
    fin_cases e
    · change (0:Fin 9) ∈ S at hin
      simp [hin]
    · exact False.elim ((by decide : ¬ (1:Fin 9) ∈ Cone9.edges 137) hedge)
    · exact False.elim ((by decide : ¬ (2:Fin 9) ∈ Cone9.edges 137) hedge)
    · change (3:Fin 9) ∈ S at hin
      simp [hin]
    · exact False.elim ((by decide : ¬ (4:Fin 9) ∈ Cone9.edges 137) hedge)
    · exact False.elim ((by decide : ¬ (5:Fin 9) ∈ Cone9.edges 137) hedge)
    · exact False.elim ((by decide : ¬ (6:Fin 9) ∈ Cone9.edges 137) hedge)
    · change (7:Fin 9) ∈ S at hin
      simp [hin]
    · exact False.elim ((by decide : ¬ (8:Fin 9) ∈ Cone9.edges 137) hedge)
  have h268 : (decide ((2:Fin 9) ∈ S) || (decide ((3:Fin 9) ∈ S) || decide ((8:Fin 9) ∈ S))) = true := by
    obtain ⟨e,he⟩ := h 268 (by decide)
    obtain ⟨hin,hedge⟩ := Finset.mem_inter.mp he
    fin_cases e
    · exact False.elim ((by decide : ¬ (0:Fin 9) ∈ Cone9.edges 268) hedge)
    · exact False.elim ((by decide : ¬ (1:Fin 9) ∈ Cone9.edges 268) hedge)
    · change (2:Fin 9) ∈ S at hin
      simp [hin]
    · change (3:Fin 9) ∈ S at hin
      simp [hin]
    · exact False.elim ((by decide : ¬ (4:Fin 9) ∈ Cone9.edges 268) hedge)
    · exact False.elim ((by decide : ¬ (5:Fin 9) ∈ Cone9.edges 268) hedge)
    · exact False.elim ((by decide : ¬ (6:Fin 9) ∈ Cone9.edges 268) hedge)
    · exact False.elim ((by decide : ¬ (7:Fin 9) ∈ Cone9.edges 268) hedge)
    · change (8:Fin 9) ∈ S at hin
      simp [hin]
  have h81 : (decide ((0:Fin 9) ∈ S) || (decide ((4:Fin 9) ∈ S) || decide ((6:Fin 9) ∈ S))) = true := by
    obtain ⟨e,he⟩ := h 81 (by decide)
    obtain ⟨hin,hedge⟩ := Finset.mem_inter.mp he
    fin_cases e
    · change (0:Fin 9) ∈ S at hin
      simp [hin]
    · exact False.elim ((by decide : ¬ (1:Fin 9) ∈ Cone9.edges 81) hedge)
    · exact False.elim ((by decide : ¬ (2:Fin 9) ∈ Cone9.edges 81) hedge)
    · exact False.elim ((by decide : ¬ (3:Fin 9) ∈ Cone9.edges 81) hedge)
    · change (4:Fin 9) ∈ S at hin
      simp [hin]
    · exact False.elim ((by decide : ¬ (5:Fin 9) ∈ Cone9.edges 81) hedge)
    · change (6:Fin 9) ∈ S at hin
      simp [hin]
    · exact False.elim ((by decide : ¬ (7:Fin 9) ∈ Cone9.edges 81) hedge)
    · exact False.elim ((by decide : ¬ (8:Fin 9) ∈ Cone9.edges 81) hedge)
  have h292 : (decide ((2:Fin 9) ∈ S) || (decide ((5:Fin 9) ∈ S) || decide ((8:Fin 9) ∈ S))) = true := by
    obtain ⟨e,he⟩ := h 292 (by decide)
    obtain ⟨hin,hedge⟩ := Finset.mem_inter.mp he
    fin_cases e
    · exact False.elim ((by decide : ¬ (0:Fin 9) ∈ Cone9.edges 292) hedge)
    · exact False.elim ((by decide : ¬ (1:Fin 9) ∈ Cone9.edges 292) hedge)
    · change (2:Fin 9) ∈ S at hin
      simp [hin]
    · exact False.elim ((by decide : ¬ (3:Fin 9) ∈ Cone9.edges 292) hedge)
    · exact False.elim ((by decide : ¬ (4:Fin 9) ∈ Cone9.edges 292) hedge)
    · change (5:Fin 9) ∈ S at hin
      simp [hin]
    · exact False.elim ((by decide : ¬ (6:Fin 9) ∈ Cone9.edges 292) hedge)
    · exact False.elim ((by decide : ¬ (7:Fin 9) ∈ Cone9.edges 292) hedge)
    · change (8:Fin 9) ∈ S at hin
      simp [hin]
  have h161 : (decide ((0:Fin 9) ∈ S) || (decide ((5:Fin 9) ∈ S) || decide ((7:Fin 9) ∈ S))) = true := by
    obtain ⟨e,he⟩ := h 161 (by decide)
    obtain ⟨hin,hedge⟩ := Finset.mem_inter.mp he
    fin_cases e
    · change (0:Fin 9) ∈ S at hin
      simp [hin]
    · exact False.elim ((by decide : ¬ (1:Fin 9) ∈ Cone9.edges 161) hedge)
    · exact False.elim ((by decide : ¬ (2:Fin 9) ∈ Cone9.edges 161) hedge)
    · exact False.elim ((by decide : ¬ (3:Fin 9) ∈ Cone9.edges 161) hedge)
    · exact False.elim ((by decide : ¬ (4:Fin 9) ∈ Cone9.edges 161) hedge)
    · change (5:Fin 9) ∈ S at hin
      simp [hin]
    · exact False.elim ((by decide : ¬ (6:Fin 9) ∈ Cone9.edges 161) hedge)
    · change (7:Fin 9) ∈ S at hin
      simp [hin]
    · exact False.elim ((by decide : ¬ (8:Fin 9) ∈ Cone9.edges 161) hedge)
  have h162 : (decide ((1:Fin 9) ∈ S) || (decide ((5:Fin 9) ∈ S) || decide ((7:Fin 9) ∈ S))) = true := by
    obtain ⟨e,he⟩ := h 162 (by decide)
    obtain ⟨hin,hedge⟩ := Finset.mem_inter.mp he
    fin_cases e
    · exact False.elim ((by decide : ¬ (0:Fin 9) ∈ Cone9.edges 162) hedge)
    · change (1:Fin 9) ∈ S at hin
      simp [hin]
    · exact False.elim ((by decide : ¬ (2:Fin 9) ∈ Cone9.edges 162) hedge)
    · exact False.elim ((by decide : ¬ (3:Fin 9) ∈ Cone9.edges 162) hedge)
    · exact False.elim ((by decide : ¬ (4:Fin 9) ∈ Cone9.edges 162) hedge)
    · change (5:Fin 9) ∈ S at hin
      simp [hin]
    · exact False.elim ((by decide : ¬ (6:Fin 9) ∈ Cone9.edges 162) hedge)
    · change (7:Fin 9) ∈ S at hin
      simp [hin]
    · exact False.elim ((by decide : ¬ (8:Fin 9) ∈ Cone9.edges 162) hedge)
  have h280 : (decide ((3:Fin 9) ∈ S) || (decide ((4:Fin 9) ∈ S) || decide ((8:Fin 9) ∈ S))) = true := by
    obtain ⟨e,he⟩ := h 280 (by decide)
    obtain ⟨hin,hedge⟩ := Finset.mem_inter.mp he
    fin_cases e
    · exact False.elim ((by decide : ¬ (0:Fin 9) ∈ Cone9.edges 280) hedge)
    · exact False.elim ((by decide : ¬ (1:Fin 9) ∈ Cone9.edges 280) hedge)
    · exact False.elim ((by decide : ¬ (2:Fin 9) ∈ Cone9.edges 280) hedge)
    · change (3:Fin 9) ∈ S at hin
      simp [hin]
    · change (4:Fin 9) ∈ S at hin
      simp [hin]
    · exact False.elim ((by decide : ¬ (5:Fin 9) ∈ Cone9.edges 280) hedge)
    · exact False.elim ((by decide : ¬ (6:Fin 9) ∈ Cone9.edges 280) hedge)
    · exact False.elim ((by decide : ¬ (7:Fin 9) ∈ Cone9.edges 280) hedge)
    · change (8:Fin 9) ∈ S at hin
      simp [hin]
  have h82 : (decide ((1:Fin 9) ∈ S) || (decide ((4:Fin 9) ∈ S) || decide ((6:Fin 9) ∈ S))) = true := by
    obtain ⟨e,he⟩ := h 82 (by decide)
    obtain ⟨hin,hedge⟩ := Finset.mem_inter.mp he
    fin_cases e
    · exact False.elim ((by decide : ¬ (0:Fin 9) ∈ Cone9.edges 82) hedge)
    · change (1:Fin 9) ∈ S at hin
      simp [hin]
    · exact False.elim ((by decide : ¬ (2:Fin 9) ∈ Cone9.edges 82) hedge)
    · exact False.elim ((by decide : ¬ (3:Fin 9) ∈ Cone9.edges 82) hedge)
    · change (4:Fin 9) ∈ S at hin
      simp [hin]
    · exact False.elim ((by decide : ¬ (5:Fin 9) ∈ Cone9.edges 82) hedge)
    · change (6:Fin 9) ∈ S at hin
      simp [hin]
    · exact False.elim ((by decide : ¬ (7:Fin 9) ∈ Cone9.edges 82) hedge)
    · exact False.elim ((by decide : ¬ (8:Fin 9) ∈ Cone9.edges 82) hedge)
  have h204 : (decide ((2:Fin 9) ∈ S) || (decide ((3:Fin 9) ∈ S) || (decide ((6:Fin 9) ∈ S) || decide ((7:Fin 9) ∈ S)))) = true := by
    obtain ⟨e,he⟩ := h 204 (by decide)
    obtain ⟨hin,hedge⟩ := Finset.mem_inter.mp he
    fin_cases e
    · exact False.elim ((by decide : ¬ (0:Fin 9) ∈ Cone9.edges 204) hedge)
    · exact False.elim ((by decide : ¬ (1:Fin 9) ∈ Cone9.edges 204) hedge)
    · change (2:Fin 9) ∈ S at hin
      simp [hin]
    · change (3:Fin 9) ∈ S at hin
      simp [hin]
    · exact False.elim ((by decide : ¬ (4:Fin 9) ∈ Cone9.edges 204) hedge)
    · exact False.elim ((by decide : ¬ (5:Fin 9) ∈ Cone9.edges 204) hedge)
    · change (6:Fin 9) ∈ S at hin
      simp [hin]
    · change (7:Fin 9) ∈ S at hin
      simp [hin]
    · exact False.elim ((by decide : ¬ (8:Fin 9) ∈ Cone9.edges 204) hedge)
  have h390 : (decide ((1:Fin 9) ∈ S) || (decide ((2:Fin 9) ∈ S) || (decide ((7:Fin 9) ∈ S) || decide ((8:Fin 9) ∈ S)))) = true := by
    obtain ⟨e,he⟩ := h 390 (by decide)
    obtain ⟨hin,hedge⟩ := Finset.mem_inter.mp he
    fin_cases e
    · exact False.elim ((by decide : ¬ (0:Fin 9) ∈ Cone9.edges 390) hedge)
    · change (1:Fin 9) ∈ S at hin
      simp [hin]
    · change (2:Fin 9) ∈ S at hin
      simp [hin]
    · exact False.elim ((by decide : ¬ (3:Fin 9) ∈ Cone9.edges 390) hedge)
    · exact False.elim ((by decide : ¬ (4:Fin 9) ∈ Cone9.edges 390) hedge)
    · exact False.elim ((by decide : ¬ (5:Fin 9) ∈ Cone9.edges 390) hedge)
    · exact False.elim ((by decide : ¬ (6:Fin 9) ∈ Cone9.edges 390) hedge)
    · change (7:Fin 9) ∈ S at hin
      simp [hin]
    · change (8:Fin 9) ∈ S at hin
      simp [hin]
  have h329 : (decide ((0:Fin 9) ∈ S) || (decide ((3:Fin 9) ∈ S) || (decide ((6:Fin 9) ∈ S) || decide ((8:Fin 9) ∈ S)))) = true := by
    obtain ⟨e,he⟩ := h 329 (by decide)
    obtain ⟨hin,hedge⟩ := Finset.mem_inter.mp he
    fin_cases e
    · change (0:Fin 9) ∈ S at hin
      simp [hin]
    · exact False.elim ((by decide : ¬ (1:Fin 9) ∈ Cone9.edges 329) hedge)
    · exact False.elim ((by decide : ¬ (2:Fin 9) ∈ Cone9.edges 329) hedge)
    · change (3:Fin 9) ∈ S at hin
      simp [hin]
    · exact False.elim ((by decide : ¬ (4:Fin 9) ∈ Cone9.edges 329) hedge)
    · exact False.elim ((by decide : ¬ (5:Fin 9) ∈ Cone9.edges 329) hedge)
    · change (6:Fin 9) ∈ S at hin
      simp [hin]
    · exact False.elim ((by decide : ¬ (7:Fin 9) ∈ Cone9.edges 329) hedge)
    · change (8:Fin 9) ∈ S at hin
      simp [hin]
  have h401 : (decide ((0:Fin 9) ∈ S) || (decide ((4:Fin 9) ∈ S) || (decide ((7:Fin 9) ∈ S) || decide ((8:Fin 9) ∈ S)))) = true := by
    obtain ⟨e,he⟩ := h 401 (by decide)
    obtain ⟨hin,hedge⟩ := Finset.mem_inter.mp he
    fin_cases e
    · change (0:Fin 9) ∈ S at hin
      simp [hin]
    · exact False.elim ((by decide : ¬ (1:Fin 9) ∈ Cone9.edges 401) hedge)
    · exact False.elim ((by decide : ¬ (2:Fin 9) ∈ Cone9.edges 401) hedge)
    · exact False.elim ((by decide : ¬ (3:Fin 9) ∈ Cone9.edges 401) hedge)
    · change (4:Fin 9) ∈ S at hin
      simp [hin]
    · exact False.elim ((by decide : ¬ (5:Fin 9) ∈ Cone9.edges 401) hedge)
    · exact False.elim ((by decide : ¬ (6:Fin 9) ∈ Cone9.edges 401) hedge)
    · change (7:Fin 9) ∈ S at hin
      simp [hin]
    · change (8:Fin 9) ∈ S at hin
      simp [hin]
  have h353 : (decide ((0:Fin 9) ∈ S) || (decide ((5:Fin 9) ∈ S) || (decide ((6:Fin 9) ∈ S) || decide ((8:Fin 9) ∈ S)))) = true := by
    obtain ⟨e,he⟩ := h 353 (by decide)
    obtain ⟨hin,hedge⟩ := Finset.mem_inter.mp he
    fin_cases e
    · change (0:Fin 9) ∈ S at hin
      simp [hin]
    · exact False.elim ((by decide : ¬ (1:Fin 9) ∈ Cone9.edges 353) hedge)
    · exact False.elim ((by decide : ¬ (2:Fin 9) ∈ Cone9.edges 353) hedge)
    · exact False.elim ((by decide : ¬ (3:Fin 9) ∈ Cone9.edges 353) hedge)
    · exact False.elim ((by decide : ¬ (4:Fin 9) ∈ Cone9.edges 353) hedge)
    · change (5:Fin 9) ∈ S at hin
      simp [hin]
    · change (6:Fin 9) ∈ S at hin
      simp [hin]
    · exact False.elim ((by decide : ¬ (7:Fin 9) ∈ Cone9.edges 353) hedge)
    · change (8:Fin 9) ∈ S at hin
      simp [hin]
  have h228 : (decide ((2:Fin 9) ∈ S) || (decide ((5:Fin 9) ∈ S) || (decide ((6:Fin 9) ∈ S) || decide ((7:Fin 9) ∈ S)))) = true := by
    obtain ⟨e,he⟩ := h 228 (by decide)
    obtain ⟨hin,hedge⟩ := Finset.mem_inter.mp he
    fin_cases e
    · exact False.elim ((by decide : ¬ (0:Fin 9) ∈ Cone9.edges 228) hedge)
    · exact False.elim ((by decide : ¬ (1:Fin 9) ∈ Cone9.edges 228) hedge)
    · change (2:Fin 9) ∈ S at hin
      simp [hin]
    · exact False.elim ((by decide : ¬ (3:Fin 9) ∈ Cone9.edges 228) hedge)
    · exact False.elim ((by decide : ¬ (4:Fin 9) ∈ Cone9.edges 228) hedge)
    · change (5:Fin 9) ∈ S at hin
      simp [hin]
    · change (6:Fin 9) ∈ S at hin
      simp [hin]
    · change (7:Fin 9) ∈ S at hin
      simp [hin]
    · exact False.elim ((by decide : ¬ (8:Fin 9) ∈ Cone9.edges 228) hedge)
  have h354 : (decide ((1:Fin 9) ∈ S) || (decide ((5:Fin 9) ∈ S) || (decide ((6:Fin 9) ∈ S) || decide ((8:Fin 9) ∈ S)))) = true := by
    obtain ⟨e,he⟩ := h 354 (by decide)
    obtain ⟨hin,hedge⟩ := Finset.mem_inter.mp he
    fin_cases e
    · exact False.elim ((by decide : ¬ (0:Fin 9) ∈ Cone9.edges 354) hedge)
    · change (1:Fin 9) ∈ S at hin
      simp [hin]
    · exact False.elim ((by decide : ¬ (2:Fin 9) ∈ Cone9.edges 354) hedge)
    · exact False.elim ((by decide : ¬ (3:Fin 9) ∈ Cone9.edges 354) hedge)
    · exact False.elim ((by decide : ¬ (4:Fin 9) ∈ Cone9.edges 354) hedge)
    · change (5:Fin 9) ∈ S at hin
      simp [hin]
    · change (6:Fin 9) ∈ S at hin
      simp [hin]
    · exact False.elim ((by decide : ¬ (7:Fin 9) ∈ Cone9.edges 354) hedge)
    · change (8:Fin 9) ∈ S at hin
      simp [hin]
  have h402 : (decide ((1:Fin 9) ∈ S) || (decide ((4:Fin 9) ∈ S) || (decide ((7:Fin 9) ∈ S) || decide ((8:Fin 9) ∈ S)))) = true := by
    obtain ⟨e,he⟩ := h 402 (by decide)
    obtain ⟨hin,hedge⟩ := Finset.mem_inter.mp he
    fin_cases e
    · exact False.elim ((by decide : ¬ (0:Fin 9) ∈ Cone9.edges 402) hedge)
    · change (1:Fin 9) ∈ S at hin
      simp [hin]
    · exact False.elim ((by decide : ¬ (2:Fin 9) ∈ Cone9.edges 402) hedge)
    · exact False.elim ((by decide : ¬ (3:Fin 9) ∈ Cone9.edges 402) hedge)
    · change (4:Fin 9) ∈ S at hin
      simp [hin]
    · exact False.elim ((by decide : ¬ (5:Fin 9) ∈ Cone9.edges 402) hedge)
    · exact False.elim ((by decide : ¬ (6:Fin 9) ∈ Cone9.edges 402) hedge)
    · change (7:Fin 9) ∈ S at hin
      simp [hin]
    · change (8:Fin 9) ∈ S at hin
      simp [hin]
  have h216 : (decide ((3:Fin 9) ∈ S) || (decide ((4:Fin 9) ∈ S) || (decide ((6:Fin 9) ∈ S) || decide ((7:Fin 9) ∈ S)))) = true := by
    obtain ⟨e,he⟩ := h 216 (by decide)
    obtain ⟨hin,hedge⟩ := Finset.mem_inter.mp he
    fin_cases e
    · exact False.elim ((by decide : ¬ (0:Fin 9) ∈ Cone9.edges 216) hedge)
    · exact False.elim ((by decide : ¬ (1:Fin 9) ∈ Cone9.edges 216) hedge)
    · exact False.elim ((by decide : ¬ (2:Fin 9) ∈ Cone9.edges 216) hedge)
    · change (3:Fin 9) ∈ S at hin
      simp [hin]
    · change (4:Fin 9) ∈ S at hin
      simp [hin]
    · exact False.elim ((by decide : ¬ (5:Fin 9) ∈ Cone9.edges 216) hedge)
    · change (6:Fin 9) ∈ S at hin
      simp [hin]
    · change (7:Fin 9) ∈ S at hin
      simp [hin]
    · exact False.elim ((by decide : ¬ (8:Fin 9) ∈ Cone9.edges 216) hedge)
  have H := boolCover (decide ((0:Fin 9) ∈ S)) (decide ((1:Fin 9) ∈ S)) (decide ((2:Fin 9) ∈ S)) (decide ((3:Fin 9) ∈ S)) (decide ((4:Fin 9) ∈ S)) (decide ((5:Fin 9) ∈ S)) (decide ((6:Fin 9) ∈ S)) (decide ((7:Fin 9) ∈ S)) (decide ((8:Fin 9) ∈ S)) (by simp only [h3,h20,h40,h70,h137,h268,h81,h292,h161,h162,h280,h82,h204,h390,h329,h401,h353,h228,h354,h402,h216,Bool.and_self])
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at H
  rcases H with h15|h53|h58|h205|h206|h246|h249|h347|h357|h366|h369|h410|h413|h423|h434|h473|h486
  · refine ⟨15,by decide,?_⟩
    intro e he
    rcases h15 with ⟨h0,h1,h2,h3⟩
    fin_cases e
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact False.elim ((by decide : ¬ (4:Fin 9) ∈ Cone9.edges 15) he)
    · exact False.elim ((by decide : ¬ (5:Fin 9) ∈ Cone9.edges 15) he)
    · exact False.elim ((by decide : ¬ (6:Fin 9) ∈ Cone9.edges 15) he)
    · exact False.elim ((by decide : ¬ (7:Fin 9) ∈ Cone9.edges 15) he)
    · exact False.elim ((by decide : ¬ (8:Fin 9) ∈ Cone9.edges 15) he)
  · refine ⟨53,by decide,?_⟩
    intro e he
    rcases h53 with ⟨h0,h2,h4,h5⟩
    fin_cases e
    · exact h0
    · exact False.elim ((by decide : ¬ (1:Fin 9) ∈ Cone9.edges 53) he)
    · exact h2
    · exact False.elim ((by decide : ¬ (3:Fin 9) ∈ Cone9.edges 53) he)
    · exact h4
    · exact h5
    · exact False.elim ((by decide : ¬ (6:Fin 9) ∈ Cone9.edges 53) he)
    · exact False.elim ((by decide : ¬ (7:Fin 9) ∈ Cone9.edges 53) he)
    · exact False.elim ((by decide : ¬ (8:Fin 9) ∈ Cone9.edges 53) he)
  · refine ⟨58,by decide,?_⟩
    intro e he
    rcases h58 with ⟨h1,h3,h4,h5⟩
    fin_cases e
    · exact False.elim ((by decide : ¬ (0:Fin 9) ∈ Cone9.edges 58) he)
    · exact h1
    · exact False.elim ((by decide : ¬ (2:Fin 9) ∈ Cone9.edges 58) he)
    · exact h3
    · exact h4
    · exact h5
    · exact False.elim ((by decide : ¬ (6:Fin 9) ∈ Cone9.edges 58) he)
    · exact False.elim ((by decide : ¬ (7:Fin 9) ∈ Cone9.edges 58) he)
    · exact False.elim ((by decide : ¬ (8:Fin 9) ∈ Cone9.edges 58) he)
  · refine ⟨205,by decide,?_⟩
    intro e he
    rcases h205 with ⟨h0,h2,h3,h6,h7⟩
    fin_cases e
    · exact h0
    · exact False.elim ((by decide : ¬ (1:Fin 9) ∈ Cone9.edges 205) he)
    · exact h2
    · exact h3
    · exact False.elim ((by decide : ¬ (4:Fin 9) ∈ Cone9.edges 205) he)
    · exact False.elim ((by decide : ¬ (5:Fin 9) ∈ Cone9.edges 205) he)
    · exact h6
    · exact h7
    · exact False.elim ((by decide : ¬ (8:Fin 9) ∈ Cone9.edges 205) he)
  · refine ⟨206,by decide,?_⟩
    intro e he
    rcases h206 with ⟨h1,h2,h3,h6,h7⟩
    fin_cases e
    · exact False.elim ((by decide : ¬ (0:Fin 9) ∈ Cone9.edges 206) he)
    · exact h1
    · exact h2
    · exact h3
    · exact False.elim ((by decide : ¬ (4:Fin 9) ∈ Cone9.edges 206) he)
    · exact False.elim ((by decide : ¬ (5:Fin 9) ∈ Cone9.edges 206) he)
    · exact h6
    · exact h7
    · exact False.elim ((by decide : ¬ (8:Fin 9) ∈ Cone9.edges 206) he)
  · refine ⟨246,by decide,?_⟩
    intro e he
    rcases h246 with ⟨h1,h2,h4,h5,h6,h7⟩
    fin_cases e
    · exact False.elim ((by decide : ¬ (0:Fin 9) ∈ Cone9.edges 246) he)
    · exact h1
    · exact h2
    · exact False.elim ((by decide : ¬ (3:Fin 9) ∈ Cone9.edges 246) he)
    · exact h4
    · exact h5
    · exact h6
    · exact h7
    · exact False.elim ((by decide : ¬ (8:Fin 9) ∈ Cone9.edges 246) he)
  · refine ⟨249,by decide,?_⟩
    intro e he
    rcases h249 with ⟨h0,h3,h4,h5,h6,h7⟩
    fin_cases e
    · exact h0
    · exact False.elim ((by decide : ¬ (1:Fin 9) ∈ Cone9.edges 249) he)
    · exact False.elim ((by decide : ¬ (2:Fin 9) ∈ Cone9.edges 249) he)
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
    · exact False.elim ((by decide : ¬ (8:Fin 9) ∈ Cone9.edges 249) he)
  · refine ⟨347,by decide,?_⟩
    intro e he
    rcases h347 with ⟨h0,h1,h3,h4,h6,h8⟩
    fin_cases e
    · exact h0
    · exact h1
    · exact False.elim ((by decide : ¬ (2:Fin 9) ∈ Cone9.edges 347) he)
    · exact h3
    · exact h4
    · exact False.elim ((by decide : ¬ (5:Fin 9) ∈ Cone9.edges 347) he)
    · exact h6
    · exact False.elim ((by decide : ¬ (7:Fin 9) ∈ Cone9.edges 347) he)
    · exact h8
  · refine ⟨357,by decide,?_⟩
    intro e he
    rcases h357 with ⟨h0,h2,h5,h6,h8⟩
    fin_cases e
    · exact h0
    · exact False.elim ((by decide : ¬ (1:Fin 9) ∈ Cone9.edges 357) he)
    · exact h2
    · exact False.elim ((by decide : ¬ (3:Fin 9) ∈ Cone9.edges 357) he)
    · exact False.elim ((by decide : ¬ (4:Fin 9) ∈ Cone9.edges 357) he)
    · exact h5
    · exact h6
    · exact False.elim ((by decide : ¬ (7:Fin 9) ∈ Cone9.edges 357) he)
    · exact h8
  · refine ⟨366,by decide,?_⟩
    intro e he
    rcases h366 with ⟨h1,h2,h3,h5,h6,h8⟩
    fin_cases e
    · exact False.elim ((by decide : ¬ (0:Fin 9) ∈ Cone9.edges 366) he)
    · exact h1
    · exact h2
    · exact h3
    · exact False.elim ((by decide : ¬ (4:Fin 9) ∈ Cone9.edges 366) he)
    · exact h5
    · exact h6
    · exact False.elim ((by decide : ¬ (7:Fin 9) ∈ Cone9.edges 366) he)
    · exact h8
  · refine ⟨369,by decide,?_⟩
    intro e he
    rcases h369 with ⟨h0,h4,h5,h6,h8⟩
    fin_cases e
    · exact h0
    · exact False.elim ((by decide : ¬ (1:Fin 9) ∈ Cone9.edges 369) he)
    · exact False.elim ((by decide : ¬ (2:Fin 9) ∈ Cone9.edges 369) he)
    · exact False.elim ((by decide : ¬ (3:Fin 9) ∈ Cone9.edges 369) he)
    · exact h4
    · exact h5
    · exact h6
    · exact False.elim ((by decide : ¬ (7:Fin 9) ∈ Cone9.edges 369) he)
    · exact h8
  · refine ⟨410,by decide,?_⟩
    intro e he
    rcases h410 with ⟨h1,h3,h4,h7,h8⟩
    fin_cases e
    · exact False.elim ((by decide : ¬ (0:Fin 9) ∈ Cone9.edges 410) he)
    · exact h1
    · exact False.elim ((by decide : ¬ (2:Fin 9) ∈ Cone9.edges 410) he)
    · exact h3
    · exact h4
    · exact False.elim ((by decide : ¬ (5:Fin 9) ∈ Cone9.edges 410) he)
    · exact False.elim ((by decide : ¬ (6:Fin 9) ∈ Cone9.edges 410) he)
    · exact h7
    · exact h8
  · refine ⟨413,by decide,?_⟩
    intro e he
    rcases h413 with ⟨h0,h2,h3,h4,h7,h8⟩
    fin_cases e
    · exact h0
    · exact False.elim ((by decide : ¬ (1:Fin 9) ∈ Cone9.edges 413) he)
    · exact h2
    · exact h3
    · exact h4
    · exact False.elim ((by decide : ¬ (5:Fin 9) ∈ Cone9.edges 413) he)
    · exact False.elim ((by decide : ¬ (6:Fin 9) ∈ Cone9.edges 413) he)
    · exact h7
    · exact h8
  · refine ⟨423,by decide,?_⟩
    intro e he
    rcases h423 with ⟨h0,h1,h2,h5,h7,h8⟩
    fin_cases e
    · exact h0
    · exact h1
    · exact h2
    · exact False.elim ((by decide : ¬ (3:Fin 9) ∈ Cone9.edges 423) he)
    · exact False.elim ((by decide : ¬ (4:Fin 9) ∈ Cone9.edges 423) he)
    · exact h5
    · exact False.elim ((by decide : ¬ (6:Fin 9) ∈ Cone9.edges 423) he)
    · exact h7
    · exact h8
  · refine ⟨434,by decide,?_⟩
    intro e he
    rcases h434 with ⟨h1,h4,h5,h7,h8⟩
    fin_cases e
    · exact False.elim ((by decide : ¬ (0:Fin 9) ∈ Cone9.edges 434) he)
    · exact h1
    · exact False.elim ((by decide : ¬ (2:Fin 9) ∈ Cone9.edges 434) he)
    · exact False.elim ((by decide : ¬ (3:Fin 9) ∈ Cone9.edges 434) he)
    · exact h4
    · exact h5
    · exact False.elim ((by decide : ¬ (6:Fin 9) ∈ Cone9.edges 434) he)
    · exact h7
    · exact h8
  · refine ⟨473,by decide,?_⟩
    intro e he
    rcases h473 with ⟨h0,h3,h4,h6,h7,h8⟩
    fin_cases e
    · exact h0
    · exact False.elim ((by decide : ¬ (1:Fin 9) ∈ Cone9.edges 473) he)
    · exact False.elim ((by decide : ¬ (2:Fin 9) ∈ Cone9.edges 473) he)
    · exact h3
    · exact h4
    · exact False.elim ((by decide : ¬ (5:Fin 9) ∈ Cone9.edges 473) he)
    · exact h6
    · exact h7
    · exact h8
  · refine ⟨486,by decide,?_⟩
    intro e he
    rcases h486 with ⟨h1,h2,h5,h6,h7,h8⟩
    fin_cases e
    · exact False.elim ((by decide : ¬ (0:Fin 9) ∈ Cone9.edges 486) he)
    · exact h1
    · exact h2
    · exact False.elim ((by decide : ¬ (3:Fin 9) ∈ Cone9.edges 486) he)
    · exact False.elim ((by decide : ¬ (4:Fin 9) ∈ Cone9.edges 486) he)
    · exact h5
    · exact h6
    · exact h7
    · exact h8

theorem spansContainsTree (S : Finset (Fin 9)) (hS : Spans net S) :
    ∃ m ∈ Cone9.trees, Cone9.edges m ⊆ S :=
  treeCoverCheck S (fun _ hm => spansHitsTwoCut S hS hm)

theorem fedReach {S : Finset (Fin 9)} {color : Fin 9 → Key} {e : Fin 9}
    (h : Fed net S color e) (v : Fin 7) (hv : net.G v e) :
    Reach net S (net.pos (color e)) v := by
  induction h generalizing v with
  | start e he h =>
    exact (show Reach net S (net.pos (color e)) (net.pos (color e)) from
      ⟨0,.nil⟩).step e he h hv
  | next e f u hf he eq a b ih =>
    rw [eq]
    exact (ih u b).step e he a hv

theorem routeSpans (r : Route net) : Spans net r.S := by
  have h (k : Key) : Reach net r.S (net.pos k) r.root := by
    rcases r.deliver k with h|⟨e,he,hv,hk⟩
    · rw [h]
      exact ⟨0,.nil⟩
    · have h := fedReach (r.supply e he) r.root hv
      rw [hk] at h
      exact h
  intro a b
  exact (h a).trans (h b).rev

theorem listedTreeSpans (m : ℕ) (hm : m ∈ Cone9.trees) :
    Spans net (Cone9.edges m) := by
  obtain ⟨r,hr⟩ := routeWitness m hm
  rw [← hr]
  exact routeSpans r

noncomputable def treeCosts (w : Fin 9 → ℝ) : Finset ℝ :=
  Cone9.trees.toFinset.image (fun m => ∑ e ∈ Cone9.edges m, w e)

theorem treeCosts_nonempty (w : Fin 9 → ℝ) : (treeCosts w).Nonempty := by
  refine ⟨_,Finset.mem_image.mpr ⟨15,?_,rfl⟩⟩
  exact List.mem_toFinset.mpr (by decide)

noncomputable def steinerPrice (w : Fin 9 → ℝ) : ℝ :=
  (treeCosts w).min' (treeCosts_nonempty w)

theorem steinerPrice_attained (w : Fin 9 → ℝ) :
    ∃ m ∈ Cone9.trees, steinerPrice w = ∑ e ∈ Cone9.edges m, w e := by
  have h : steinerPrice w ∈ treeCosts w := Finset.min'_mem _ _
  obtain ⟨m,hm,he⟩ := Finset.mem_image.mp h
  exact ⟨m,List.mem_toFinset.mp hm,he.symm⟩

theorem steinerPrice_le_span (w : Fin 9 → ℝ) (hw : ∀ e, 0 ≤ w e)
    (S : Finset (Fin 9)) (hS : Spans net S) :
    steinerPrice w ≤ ∑ e ∈ S, w e := by
  obtain ⟨m,hm,he⟩ := spansContainsTree S hS
  have hmin : steinerPrice w ≤ ∑ e ∈ Cone9.edges m, w e :=
    Finset.min'_le _ _ (Finset.mem_image.mpr ⟨m,List.mem_toFinset.mpr hm,rfl⟩)
  exact hmin.trans (Finset.sum_le_sum_of_subset_of_nonneg he (fun e _ _ => hw e))

theorem steinerPrice_exact (w : Fin 9 → ℝ) (hw : ∀ e, 0 ≤ w e) :
    (∃ S : Finset (Fin 9), Spans net S ∧ steinerPrice w = ∑ e ∈ S, w e) ∧
      ∀ S : Finset (Fin 9), Spans net S → steinerPrice w ≤ ∑ e ∈ S, w e := by
  obtain ⟨m,hm,he⟩ := steinerPrice_attained w
  exact ⟨⟨Cone9.edges m,listedTreeSpans m hm,he⟩,steinerPrice_le_span w hw⟩

#print axioms treeCoverCheck
#print axioms spansContainsTree
#print axioms steinerPrice_exact
end TriangleGap.Butterfly.Core

