import ConeMasks

/- All executable tests below are reduced by the Lean kernel (decide).
   Missing coordinates of an integer vector denote zero. -/
noncomputable section
namespace TriangleGap.Cone9

abbrev Vec := List ℕ
abbrev Rows := List Vec
abbrev Form := ℕ × ℕ
abbrev Terms := List (ℕ × ℕ)

noncomputable def coord (v : Vec) (i : ℕ) : ℕ := v[i]?.getD 0
noncomputable def row (rs : Rows) (i : ℕ) : Vec := rs[i]?.getD []

noncomputable def select (mask : ℕ) (r : Vec) (i : ℕ) : ℤ :=
  if mask.testBit i then (coord r i : ℤ) else 0

noncomputable def slack (f : Form) (r : Vec) : ℤ :=
  let q := select f.1 r
  q 0 + (q 1 + (q 2 + (q 3 + (q 4 + (q 5 + (q 6 + (q 7 + q 8))))))) -
    (f.2 : ℤ) * coord r 9

structure Cert where
  i : ℕ
  j : ℕ
  den : ℕ
  parts : Terms

noncomputable def rhs (rs : Rows) (ts : Terms) (k : ℕ) : ℕ :=
  (ts.map (fun t => t.2 * coord (row rs t.1) k)).sum

noncomputable def testPair (old new : Rows) (f : Form) (c : Cert) : Bool :=
  let p := row old c.i
  let n := row old c.j
  let a := (-slack f n).toNat
  let b := (slack f p).toNat
  decide (0 < c.den) &&
    (List.range 10).all (fun k =>
      c.den * (a * coord p k + b * coord n k) == rhs new c.parts k)

noncomputable def pairIds (old : Rows) (f : Form) : List (ℕ × ℕ) :=
  let js := (List.range old.length).filter (fun j => decide (slack f (row old j) < 0))
  (List.range old.length).flatMap (fun i =>
    if 0 < slack f (row old i) then js.map (fun j => (i,j)) else [])

noncomputable def covers (old : Rows) (f : Form) (cs : List Cert) : Bool :=
  cs.map (fun c => (c.i,c.j)) == pairIds old f

noncomputable def retained (old new : Rows) (f : Form) : Bool :=
  old.all (fun r => decide (slack f r < 0) || new.contains r)

noncomputable def dims (rs : Rows) : Bool :=
  rs.all (fun r => r.length == 10)

noncomputable def validTerms (new : Rows) (cs : List Cert) : Bool :=
  cs.all (fun c => c.parts.all (fun t => decide (t.1 < new.length)))

noncomputable def forms : List Form :=
  twoCuts.map (fun m => (m,2)) ++ threeCuts.map (fun m => (m,4))

noncomputable def unitRay (k : ℕ) : Vec :=
  (List.range 10).map (fun i => if i = k then 1 else 0)

noncomputable def startRows : Rows := (List.range 10).map unitRay

noncomputable def marked (m : ℕ) (a : ℕ) : Vec :=
  (List.range 9).map (fun i => if m.testBit i then a else 0) ++ [1]

noncomputable def finalRows : Rows :=
  (List.range 9).map unitRay ++ [marked 511 1] ++ trees.map (fun m => marked m 2)

noncomputable def finalCheck (rs : Rows) : Bool :=
  rs.all (fun r => finalRows.contains r) && finalRows.all (fun r => rs.contains r) &&
    rs.all (fun r => forms.all (fun f => decide (0 ≤ slack f r)))

def GoodStage (old new : Rows) (f : Form) : Prop :=
  ∃ cs, (List.all cs (testPair old new f) = true) ∧ covers old f cs = true ∧
    retained old new f = true ∧ dims new = true ∧ validTerms new cs = true

inductive Chain : Rows → List Form → Rows → Prop
  | done (r : Rows) : Chain r [] r
  | next {old new last : Rows} {f : Form} {fs : List Form} :
      GoodStage old new f → Chain new fs last → Chain old (f::fs) last

end TriangleGap.Cone9
