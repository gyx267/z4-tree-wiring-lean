import ButterflyUnit
import Weighted
noncomputable section
open scoped BigOperators
namespace TriangleGap.Butterfly.UnitGraph
open Branch

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

/- Each row colors the thirteen vertices. The first six separate all
   terminals. The remaining three isolate C, A, and B respectively. -/
noncomputable def color : Fin 9 → Fin 13 → Key :=
  ![![0,1,2,1,0,1,1,1,0,1,2,1,1],
    ![0,1,2,0,0,0,1,0,0,1,0,1,2],
    ![0,1,2,1,2,2,2,0,0,1,2,1,2],
    ![0,1,2,0,0,0,2,0,0,0,0,2,2],
    ![0,1,2,0,2,2,2,0,0,0,2,1,2],
    ![0,1,2,1,2,1,1,0,2,1,2,1,1],
    ![0,0,1,0,0,0,0,0,0,0,1,0,1],
    ![0,1,1,1,1,1,1,1,1,1,1,1,1],
    ![0,1,0,0,0,0,0,0,0,1,0,0,0]]
noncomputable def crosses (i : Fin 9) (e : Fin 15) := color i (left e) ≠ color i (right e)
noncomputable instance (i : Fin 9) (e : Fin 15) : Decidable (crosses i e) :=
  inferInstanceAs (Decidable (color i (left e) ≠ color i (right e)))

theorem load : ∀ e, (Finset.univ.filter (fun i => crosses i e)).card = 2 := by decide

theorem price_sum (x : Fin 15 → ℝ) :
    (∑ i, ∑ e ∈ Finset.univ.filter (fun e => crosses i e), x e) = 2 * ∑ e, x e := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [← Finset.sum_filter,Finset.sum_const,load,two_smul,two_mul]

theorem exact_lower {R : Type*} [CommRing R] [Nontrivial R] (D : Fin 15 → ℕ)
    (h : Fits net (diagonal R) D) : (15:ℝ) ≤ ∑ e, bitsOf (D e) := by
  let b := fun (i : Fin 9) => if i.val < 6 then (4:ℕ) else 2
  have s : (∑ i, b i) = 30 := by decide
  have each : ∀ i, (b i : ℝ) ≤
      ∑ e ∈ Finset.univ.filter (fun e => crosses i e), bitsOf (D e) := by
    intro i
    by_cases hi : i.val < 6
    · have sep : ∀ j : Fin 9, j.val < 6 → ∀ k, color j (net.pos k) = k := by decide
      simp only [b,if_pos hi,Nat.cast_ofNat]
      exact three_bound net h (color i) left right (fun _ _ => Iff.rfl) (sep i hi)
    · have sep : ∀ j : Fin 9, ¬j.val < 6 →
          ∃ a, ∀ k, color j (net.pos k) = color j (net.pos a) ↔ k = a := by decide
      obtain ⟨a,ha⟩ := sep i hi
      simp only [b,if_neg hi,Nat.cast_ofNat]
      exact two_bound net h (diagonal_cuts R) (color i) left right (fun _ _ => Iff.rfl) a ha
  have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  rw [← Nat.cast_sum,s,price_sum] at total
  norm_num at total
  linarith

theorem exact_cost (R : Type*) [CommRing R] [Nontrivial R] :
    Best net (diagonal R) 32768 := by
  refine ⟨realize R,?_⟩
  intro p hp
  obtain ⟨D,h,rfl⟩ := (fits_real net).mp hp
  apply (bits_mono (by decide) (Finset.prod_pos (fun e _ => h.1 e))).mp
  rw [bits_prod _ D h.1,show (32768:ℕ) = 2^15 from rfl,power_bits]
  simpa only [Nat.cast_ofNat] using exact_lower D h

theorem strict (R : Type*) [CommRing R] [Nontrivial R] :
    Connected net ∧ Binary net ∧ Function.Injective net.pos ∧ Steiner net 8 ∧
      Best net (diagonal R) 32768 ∧ 32768 < (4:ℕ)^8 ∧ ¬Best net (diagonal R) (4^8) := by
  refine ⟨connected,binary,?_,steiner,exact_cost R,by decide,?_⟩
  · intro a b
    exact (by decide : ∀ i j, net.pos i = net.pos j → i = j) a b
  · intro h
    exact (by decide : ¬ (4:ℕ)^8 ≤ 32768) (h.2 _ (realize R))

theorem not_universal (R : Type*) [CommRing R] [Nontrivial R] :
    ¬∀ (N : Net), Connected N → Binary N → Function.Injective N.pos →
      ∀ s, Steiner N s → Best N (diagonal R) (4^s) := by
  intro h
  exact (strict R).2.2.2.2.2.2 (h net connected binary (strict R).2.2.1 8 steiner)

end TriangleGap.Butterfly.UnitGraph
