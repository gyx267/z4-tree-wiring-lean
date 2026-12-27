import TriangleEPR
import Mathlib.Tactic.FinCases

/-!
AI-developed code for merged butterfly lanes. A host edge carries just
the image of the active projection of the even-parity binary code of
length three. Thus even three overlapping lanes need only four letters.
-/
noncomputable section
namespace TriangleGap.Branch.Placement

noncomputable def digit (a : Fin 4) (i : Fin 3) : Fin 2 :=
  if i = 0 then eHi a else if i = 1 then eLo a else
    if eHi a = eLo a then 0 else 1

/-- Lane 0 reaches A,B. Lane 1 reaches A,C. Lane 2 reaches B,C. -/
noncomputable def wants (k i : Fin 3) : Prop := k.val + i.val ≠ 2

theorem recover (k : Fin 3) (a b : Fin 4)
    (h : ∀ i, wants k i → digit a i = digit b i) : a = b := by
  have t : ∀ x y : Fin 4,
      (digit x 0 = digit y 0 → digit x 1 = digit y 1 → x = y) ∧
      (digit x 0 = digit y 0 → digit x 2 = digit y 2 → x = y) ∧
      (digit x 1 = digit y 1 → digit x 2 = digit y 2 → x = y) := by decide
  fin_cases k
  · exact (t a b).1 (h 0 (by unfold wants; decide)) (h 1 (by unfold wants; decide))
  · exact (t a b).2.1 (h 0 (by unfold wants; decide)) (h 2 (by unfold wants; decide))
  · exact (t a b).2.2 (h 1 (by unfold wants; decide)) (h 2 (by unfold wants; decide))

noncomputable def active (f : Fin 3 → Bool) : ℕ :=
  (if f 0 then 1 else 0) + (if f 1 then 1 else 0) + (if f 2 then 1 else 0)

noncomputable def rawTag (f : Fin 3 → Bool) (a : Fin 4) : ℕ :=
  if active f = 0 then 0 else if active f = 1 then
    (digit a (if f 0 then 0 else if f 1 then 1 else 2)).val
  else a.val

private theorem checkMasks (P : (Fin 3 → Bool) → Prop)
    (h : ∀ x y z : Bool, P ![x,y,z]) (f : Fin 3 → Bool) : P f := by
  have eq : ![f 0, f 1, f 2] = f := by funext i; fin_cases i <;> rfl
  exact eq ▸ h (f 0) (f 1) (f 2)

theorem tag_lt (f : Fin 3 → Bool) (a : Fin 4) : rawTag f a < 2 ^ min 2 (active f) := by
  exact checkMasks (fun m => ∀ x, rawTag m x < 2 ^ min 2 (active m)) (by decide) f a

noncomputable def tag (f : Fin 3 → Bool) (a : Fin 4) : Fin (2 ^ min 2 (active f)) :=
  ⟨rawTag f a,tag_lt f a⟩

set_option maxHeartbeats 1500000 in
theorem tag_eq (f : Fin 3 → Bool) (a b : Fin 4) :
    tag f a = tag f b ↔ ∀ i, f i = true → digit a i = digit b i := by
  rw [Fin.ext_iff]
  exact checkMasks (fun m => ∀ x y, rawTag m x = rawTag m y ↔
    ∀ i, m i = true → digit x i = digit y i) (by decide) f a b

end TriangleGap.Branch.Placement
