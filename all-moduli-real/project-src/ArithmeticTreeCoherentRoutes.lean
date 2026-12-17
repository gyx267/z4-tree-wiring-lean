import ArithmeticRecursiveTree
import ExactWireLower
namespace TreeCoherence
open ArithmeticWire ArithmeticWeightedTree
abbrev Phys {V : Type} (dims : V → Nat) := ∀ v, Fin (dims v)
abbrev CutPhys {V : Type} (dims : V → Nat) (p : V → Bool) (b : Bool) :=
  ∀ v : { v : V // p v = b }, Fin (dims v.1)

def merge {V : Type} {dims : V → Nat} (p : V → Bool)
    (a : CutPhys dims p true) (b : CutPhys dims p false) : Phys dims :=
  fun v => if q : p v = true then a ⟨v,q⟩ else b ⟨v, by cases hv : p v <;> simp_all⟩

def restrict {V : Type} {dims : V → Nat} (p : V → Bool) (b : Bool)
    (x : Phys dims) : CutPhys dims p b := fun v => x v.1

theorem merge_restrict {V : Type} {dims : V → Nat} (p : V → Bool) (x : Phys dims) :
    merge p (restrict p true x) (restrict p false x) = x := by
  funext v
  cases q : p v <;> simp [merge, restrict, q]

theorem restrict_merge {V : Type} {dims : V → Nat} (p : V → Bool)
    (a : CutPhys dims p true) (b : CutPhys dims p false) :
    restrict p true (merge p a b) = a ∧ restrict p false (merge p a b) = b := by
  constructor <;> (funext v; obtain ⟨v,hv⟩ := v; simp [restrict, merge, hv])

def side {V W R : Type} {dims : V → Nat} {p : V → Bool} {b : Bool}
    (C : ∀ v, Fin (dims v) → (W → Nat) → R) (v : V)
    (a : CutPhys dims p b) (e : W → Nat) (zero : R) : R :=
  if q : p v = b then C v (a ⟨v,q⟩) e else zero

def routedEntry {V W R : Type} [DecidableEq W] [DecidableEq V] {dims : V → Nat}
    (o : Ops R R) (u : R) (ends : W → V × V) (d : W → Nat)
    (vs : List V) (ws : List W) (env : W → Nat)
    (C : ∀ v, Fin (dims v) → (W → Nat) → R) (x : Phys dims) : R :=
  sumNetwork o d (fun e => localProduct o u (fun v =>
    C v (x v) (incidentEnv ends v e)) vs) ws env

theorem networkEntry_eq_routed {V W R : Type} [DecidableEq W] [DecidableEq V]
    {dims : V → Nat} (o : Ops R R) (u : R) (p : V → Bool)
    (ends : W → V × V) (d : W → Nat) (vs : List V) (ws : List W) (env : W → Nat)
    (C : ∀ v, Fin (dims v) → (W → Nat) → R)
    (a : CutPhys dims p true) (b : CutPhys dims p false) :
    networkEntry o u p ends d vs ws env (fun v a e => side C v a e o.zero)
      (fun v b e => side C v b e o.zero) a b =
    routedEntry o u ends d vs ws env C (merge p a b) := by
  unfold networkEntry routedEntry
  apply sumNetwork_congr
  intro e
  apply localProduct_congr
  intro v _
  cases q : p v <;> simp [q,merge,side]

/-- One target tensor and one collection of local contender coefficients,
not unrelated left/right coefficient families for each cut. -/
theorem coherent_routed_lower {V W E R : Type}
    [DecidableEq W] [DecidableEq V] [DecidableEq E] {dims : V → Nat} {o : Ops R R}
    (l : Laws o) (s : CutScalar o) (bz : Bezout o) {u : R}
    (m : CutProductLaws o u) (route : V → List E) (ends : W → V × V)
    (d : W → Nat) (len rk : E → Nat) (vertices : List V) (wires : List W)
    (edges : List E) (hn : wires.Nodup) (env : W → Nat)
    (C : ∀ v, Fin (dims v) → (W → Nat) → R)
    (T : Phys dims → R)
    (agree : ∀ x, routedEntry o u ends d vertices wires env C x = T x)
    (indices : ∀ e, List (CutPhys dims (rootedSide route e) true))
    (valid : ∀ w ∈ wires, 1 ≤ d w)
    (minimal : ∀ e ∈ edges, ∀ n, HasSmallSpan (columnOps o) n
      ((indices e).map (fun i j => T (merge (rootedSide route e) i j))) → rk e ≤ n) :
    product (fun e => (max 1 (rk e))^(len e)) edges ≤
      product (fun w => (d w)^(rootedPathCost route len edges (ends w).1 (ends w).2)) wires := by
  apply rooted_integer_network_lower l s bz m route ends d len rk vertices wires edges hn env
    (L := fun _ v a e => side C v a e o.zero)
    (B := fun _ v b e => side C v b e o.zero) indices valid
  intro e he n hspan
  apply minimal e he n
  have hf :
      (fun i j => networkEntry o u (rootedSide route e) ends d vertices wires env
        (fun v a w => side C v a w o.zero) (fun v b w => side C v b w o.zero) i j) =
      (fun i j => T (merge (rootedSide route e) i j)) := by
    funext i j
    exact (networkEntry_eq_routed o u _ ends d vertices wires env C i j).trans (agree _)
  rw [← hf]
  exact hspan

#print axioms merge_restrict
#print axioms restrict_merge
#print axioms networkEntry_eq_routed
#print axioms coherent_routed_lower
end TreeCoherence
