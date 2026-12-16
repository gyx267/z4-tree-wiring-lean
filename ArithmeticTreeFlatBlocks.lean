import ExactWireLower

namespace ArithmeticWire
variable {R W : Type} {o : Ops R R} [DecidableEq W]

/-- A factor depends only on the listed wires (outside assignments are inert). -/
def supportedOn (f : (W → Nat) → R) (ws : List W) : Prop :=
  ∀ w ∉ ws, ∀ env i, f (put env w i) = f env

theorem contracted_supported (d : W → Nat) (f : (W → Nat) → R) (sum support : List W)
    (h : supportedOn f support) (sub : ∀ w ∈ sum, w ∈ support) :
    supportedOn (sumNetwork o d f sum) support := by
  intro w hw e i
  exact sumNetwork_put_fixed d f sum w (fun hs => hw (sub w hs)) (h w hw) e i

theorem sumNetwork_independent_blocks (l : Laws o) (s : CutScalar o)
    (d : W → Nat) (f g : (W → Nat) → R) (a b : List W)
    (fb : ∀ w ∈ b, ∀ env i, f (put env w i) = f env)
    (ga : ∀ w ∈ a, ∀ env i, g (put env w i) = g env)
    (disj : ∀ w ∈ a, w ∉ b)
    (env : W → Nat) :
    sumNetwork o d (fun e => o.smul (f e) (g e)) (a++b) env =
      o.smul (sumNetwork o d f a env) (sumNetwork o d g b env) := by
  rw [sumNetwork_append]
  calc
    _ = sumNetwork o d (fun e => o.smul (f e) (sumNetwork o d g b e)) a env := by
      apply sumNetwork_congr
      intro e
      exact sumNetwork_mul_left l s d f g b fb e
    _ = _ := by
      apply sumNetwork_mul_right s
      intro w hw e i
      exact sumNetwork_put_fixed d g b w (disj w hw) (ga w hw) e i

/-- Internals are summed locally in each block. A block may also depend on
external wires (such as its parent bond), fixed until the next level. -/
structure LocalBlock (W R : Type) where
  internal : List W
  ports : List W
  factor : (W → Nat) → R

def GoodBlock (b : LocalBlock W R) : Prop :=
  supportedOn b.factor b.ports ∧ ∀ w ∈ b.internal, w ∈ b.ports

def Separated (a b : LocalBlock W R) : Prop :=
  (∀ w ∈ a.internal, w ∉ b.ports) ∧ ∀ w ∈ b.internal, w ∉ a.ports

theorem product_supported {u : R} (bs : List (LocalBlock W R))
    (good : ∀ b ∈ bs, GoodBlock b) :
    supportedOn (fun e => localProduct o u (fun b => b.factor e) bs)
      (bs.flatMap LocalBlock.ports) := by
  intro w hw e i
  apply localProduct_congr
  intro b hb
  exact (good b hb).1 w
    (fun hp => hw (List.mem_flatMap.mpr ⟨b,hb,hp⟩)) e i

theorem sumNetwork_block_collapse (l : Laws o) (s : CutScalar o)
    {u : R} (d : W → Nat)
    (bs : List (LocalBlock W R)) (good : ∀ b ∈ bs, GoodBlock b)
    (sep : bs.Pairwise Separated) (e : W → Nat) :
    sumNetwork o d (fun env => localProduct o u (fun b => b.factor env) bs)
      (bs.flatMap LocalBlock.internal) e =
    localProduct o u (fun b => sumNetwork o d b.factor b.internal e) bs := by
  induction bs generalizing e with
  | nil => rfl
  | cons z zs ih =>
    have tail : ∀ b ∈ zs, GoodBlock b := fun b h => good b (List.mem_cons_of_mem _ h)
    obtain ⟨sep1,sep2⟩ := List.pairwise_cons.mp sep
    change sumNetwork o d
      (fun env => o.smul (z.factor env) (localProduct o u (fun b => b.factor env) zs))
      (z.internal ++ zs.flatMap LocalBlock.internal) e =
      o.smul (sumNetwork o d z.factor z.internal e)
        (localProduct o u (fun b => sumNetwork o d b.factor b.internal e) zs)
    rw [sumNetwork_independent_blocks l s, ih tail sep2]
    · intro w hw e i
      obtain ⟨b,hb,hm⟩ := List.mem_flatMap.mp hw
      exact (good z List.mem_cons_self).1 w ((sep1 b hb).2 w hm) e i
    · intro w hw e i
      apply product_supported zs tail w _ e i
      intro hm
      obtain ⟨b,hb,hp⟩ := List.mem_flatMap.mp hm
      exact (sep1 b hb).1 w hw hp
    · intro w hw hm
      obtain ⟨b,hb,hi⟩ := List.mem_flatMap.mp hm
      exact (sep1 b hb).1 w hw ((tail b hb).2 w hi)

/-- One flattening step at a parent: summing its child bonds after all child
interiors gives the same value as summing the flat descendant wire list. -/
theorem sumNetwork_parent_collapse (l : Laws o) (s : CutScalar o)
    {u : R} (d : W → Nat) (bs : List (LocalBlock W R))
    (good : ∀ b ∈ bs, GoodBlock b) (sep : bs.Pairwise Separated)
    (parent : (W → Nat) → R) (top : List W)
    (independent : ∀ w ∈ bs.flatMap LocalBlock.internal, ∀ env i,
      parent (put env w i) = parent env)
    (e : W → Nat) :
    sumNetwork o d (fun env => o.smul
       (localProduct o u (fun b => b.factor env) bs) (parent env))
      (top ++ bs.flatMap LocalBlock.internal) e =
    sumNetwork o d (fun env => o.smul
       (localProduct o u (fun b => sumNetwork o d b.factor b.internal env) bs)
       (parent env)) top e := by
  rw [sumNetwork_append]
  apply sumNetwork_congr
  intro env
  rw [sumNetwork_mul_right s _ _ _ _ independent,
    sumNetwork_block_collapse l s d bs good sep]

#print axioms sumNetwork_parent_collapse
#print axioms sumNetwork_independent_blocks
#print axioms sumNetwork_block_collapse
end ArithmeticWire
