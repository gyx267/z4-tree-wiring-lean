import Frame

/-! Derive the local port conditions using actual global recolorings. -/
namespace TwoTrits
variable {V : Type} {g : Net V} {d : Patch V}

def isolated (d : Patch V) (i : R) (s : V → Bool) (v : V) :=
  decide (d.zone v = i) && !s v

def moved (d : Patch V) (i j : R) (s : V → Bool) (v : V) :=
  if d.zone v = i ∧ s v = true then j else d.zone v

theorem isolated_split (hd : Framed g d) {i : R} {s : V → Bool}
    (base : s (d.key i) = false) :
    split g (isolated d i s) := by
  intro b
  cases b
  · have avail : ∃ j : R, j ≠ i := by
      by_cases z : i = 0
      · exact ⟨1,by rw [z]; decide⟩
      · exact ⟨0,Ne.symm z⟩
    obtain ⟨j,hj⟩ := avail
    obtain ⟨t,ht⟩ := hd.key_mark j
    exact ⟨t,by simp [isolated,ht,hd.key_zone,hj]⟩
  · obtain ⟨t,ht⟩ := hd.key_mark i
    exact ⟨t,by simp [isolated,ht,hd.key_zone,base]⟩

theorem moved_split (hd : Framed g d) {i : R} (j : R) {s : V → Bool}
    (base : s (d.key i) = false) :
    split g (moved d i j s) := by
  intro y
  obtain ⟨t,ht⟩ := hd.key_mark y
  refine ⟨t,?_⟩
  by_cases h : y = i
  · subst y
    simp [moved,ht,hd.key_zone,base]
  · simp [moved,ht,hd.key_zone,h]

theorem isolated_count (hd : Framed g d) (i : R) (s : V → Bool) :
    count (isolated d i s) d.inner = count s (internal d i) := by
  apply localize hd.local_edges i
  · intro x y hx hy
    simp [isolated,hx,hy]
  · intro x y xy ne
    simp [isolated,ne,xy.symm]

theorem moved_count (hd : Framed g d) {i j : R} (diff : i ≠ j) (s : V → Bool) :
    count (moved d i j s) d.inner = count s (internal d i) := by
  apply localize hd.local_edges i
  · intro x y hx hy
    cases a : s x <;> cases b : s y <;> simp [moved,hx,hy,a,b,diff,Ne.symm diff]
  · intro x y xy ne
    simp [moved,ne,xy.symm]

def expression {T : Type} [DecidableEq T] (d : Patch V) (f : V → T) (n : Nat) :=
    2 ^ (bit f (d.qB,d.qC) + n) *
        weight (bit f (d.p,d.pB)) * weight (bit f (d.q,d.pC))

theorem iso_bound (h : Cuts g) (hd : Framed g d) {i : R} {s : V → Bool}
    (base : s (d.key i) = false) :
    4 ≤ expression d (isolated d i s) (count s (internal d i)) := by
  have hp := h.two _ (isolated_split hd base)
  rw [recut hd,isolated_count hd] at hp
  exact hp

theorem move_bound (h : Cuts g) (hd : Framed g d) {i : R} (j : R)
    (diff : i ≠ j) {s : V → Bool} (base : s (d.key i) = false) :
    16 ≤ expression d (moved d i j s) (count s (internal d i)) := by
  have hp := h.three _ (moved_split hd j base)
  rw [recut hd,moved_count hd diff] at hp
  exact hp

def Demands (d : Patch V) (i : R) (x y : V) (k : Nat) : Prop :=
    ∀ s : V → Bool, s (d.key i) = false →
      (s x = true → 2 ≤ count s (internal d i)) ∧
      (s y = true → k ≤ count s (internal d i))

theorem central (h : Cuts g) (hd : Framed g d) : Demands d 0 d.p d.q 2 := by
  intro s base
  have lo := iso_bound h hd base
  have hi := move_bound h hd 1 (by decide) base
  have hj := move_bound h hd 2 (by decide) base
  by_cases n : 2 ≤ count s (internal d 0)
  · exact ⟨fun _ => n,fun _ => n⟩
  have tiny : count s (internal d 0) = 0 ∨ count s (internal d 0) = 1 := by omega
  rcases tiny with e|e <;> cases a : s d.p <;> cases b : s d.q <;>
    simp +decide [expression,bit,weight,isolated,moved,hd.pa,hd.qa,hd.pb,hd.qb,
      hd.pc,hd.qc,a,b,e] at lo hi hj ⊢

theorem left (h : Cuts g) (hd : Framed g d) : Demands d 1 d.pB d.qB 1 := by
  intro s base
  have lo := iso_bound h hd base
  have hi := move_bound h hd 0 (by decide) base
  have hj := move_bound h hd 2 (by decide) base
  by_cases n : 2 ≤ count s (internal d 1)
  · exact ⟨fun _ => n,fun _ => Nat.le_trans (by decide : 1 ≤ 2) n⟩
  have tiny : count s (internal d 1) = 0 ∨ count s (internal d 1) = 1 := by omega
  rcases tiny with e|e <;> cases a : s d.pB <;> cases b : s d.qB <;>
    simp +decide [expression,bit,weight,isolated,moved,hd.pa,hd.qa,hd.pb,hd.qb,
      hd.pc,hd.qc,a,b,e] at lo hi hj ⊢

theorem right (h : Cuts g) (hd : Framed g d) : Demands d 2 d.pC d.qC 1 := by
  intro s base
  have lo := iso_bound h hd base
  have hi := move_bound h hd 0 (by decide) base
  have hj := move_bound h hd 1 (by decide) base
  by_cases n : 2 ≤ count s (internal d 2)
  · exact ⟨fun _ => n,fun _ => Nat.le_trans (by decide : 1 ≤ 2) n⟩
  have tiny : count s (internal d 2) = 0 ∨ count s (internal d 2) = 1 := by omega
  rcases tiny with e|e <;> cases a : s d.pC <;> cases b : s d.qC <;>
    simp +decide [expression,bit,weight,isolated,moved,hd.pa,hd.qa,hd.pb,hd.qb,
      hd.pc,hd.qc,a,b,e] at lo hi hj ⊢

end TwoTrits
#print axioms TwoTrits.central
#print axioms TwoTrits.left
#print axioms TwoTrits.right
