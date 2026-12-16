import ArithmeticAddressParentBridge
namespace ArithmeticAssembly.Recursive
open ArithmeticWire (sumNetwork put CutScalar LocalBlock GoodBlock Separated localProduct)
open ArithmeticWire (Residue4 residue4Ops)
local notation "ao" => treeZ4Ops
local notation "wo" => residue4Ops

def labelOf {W : Type} (dim : W → Nat) (k : W) (hk : 0 < dim k)
    (e : W → Nat) : Fin (dim k) := ⟨e k % dim k,Nat.mod_lt _ hk⟩

theorem wire_coords_stable {W : Type} [DecidableEq W] {dim : W → Nat}
    (ls : WireLabels dim ws) {w : W} (hw : w ∉ ls.keys) (env : W → Nat) (j : Nat) :
    ls.coords (put env w j) = ls.coords env := by
  induction ls with
  | nil => rfl
  | @cons ds k hk ls ih =>
    have ne : k ≠ w := fun h => hw (h ▸ List.mem_cons_self)
    have tail : w ∉ ls.keys := fun h => hw (List.mem_cons_of_mem _ h)
    change ((⟨put env w j k % dim k, Nat.mod_lt _ hk⟩ : Fin (dim k)), ls.coords (put env w j)) =
      ((⟨env k % dim k,Nat.mod_lt _ hk⟩ : Fin (dim k)), ls.coords env)
    exact ArithmeticWire.pair_congr (Fin.ext (by simp [put,ne])) (ih tail)

def packRegistryNode {W : Type} {dim : W → Nat}
    (k : W) (hk : 0 < dim k) (ls : WireLabels dim ws) (blocks : List (LocalBlock W Residue4))
    (G : Fin (dim k) → Coords ws → Residue4) : LocalBlock W Residue4 where
  internal := ls.keys ++ blocks.flatMap LocalBlock.internal
  ports := k :: (ls.keys ++ blocks.flatMap LocalBlock.internal)
  factor := fun env => treeZ4Ops.mul
    (localProduct wo 1 (fun b => b.factor env) blocks)
    (G (labelOf dim k hk env) (ls.coords env))

mutual
inductive RegisteredNode {W : Type} (dim : W → Nat) :
    {d : Nat} → (k : W) → (hk : 0 < dim k) →
    Wire Residue4 d (dim k) → Fin d →
    LocalBlock W Residue4 → Prop where
  | mk {d loc : Nat} {ds ws : List Nat} {k : W} {hk : 0 < dim k} {c : Codec d loc ds}
      {G : Fin loc → Fin (dim k) → Coords ws → Residue4}
      {i : Fin d} {hs : Wires Residue4 ds ws}
      {ls : WireLabels dim ws} {bs : List (LocalBlock W Residue4)} :
      RegisteredForest dim hs (c.decode i).2 ls bs →
      ls.keys.Nodup →
      bs.Pairwise Separated →
      (∀ w ∈ bs.flatMap LocalBlock.internal, w ∉ ls.keys) →
      k ∉ ls.keys ++ bs.flatMap LocalBlock.internal →
      RegisteredNode dim k hk (.mk c G hs) i (packRegistryNode k hk ls bs (G (c.decode i).1))
inductive RegisteredForest {W : Type} (dim : W → Nat) :
    {ds ws : List Nat} → Wires Residue4 ds ws → Coords ds → WireLabels dim ws →
    List (LocalBlock W Residue4) → Prop where
  | nil : RegisteredForest dim .nil () .nil []
  | cons {d : Nat} {ds ws : List Nat} {k : W} {hk : 0 < dim k}
      {h : Wire Residue4 d (dim k)} {hs : Wires Residue4 ds ws}
      {i : Fin d} {is : Coords ds} {ls : WireLabels dim ws}
      {b : LocalBlock W Residue4} {bs : List (LocalBlock W Residue4)} :
      RegisteredNode dim k hk h i b →
      RegisteredForest dim hs is ls bs →
      RegisteredForest dim (.cons h hs) (i,is) (.cons k hk ls) (b::bs)
end

theorem reg_node_ports {W : Type} {dim : W → Nat} {d : Nat} {k : W} {hk}
    {h : Wire Residue4 d (dim k)} {i : Fin d} {b : LocalBlock W Residue4}
    (r : RegisteredNode dim k hk h i b) : b.ports = k :: b.internal := by cases r; rfl

theorem reg_forest_port_bounds {W : Type} {dim : W → Nat} {ds ws : List Nat}
    {hs : Wires Residue4 ds ws} {is : Coords ds} {ls : WireLabels dim ws}
    {bs : List (LocalBlock W Residue4)} (r : RegisteredForest dim hs is ls bs) :
    ∀ b ∈ bs, ∀ w ∈ b.ports, w ∈ ls.keys ++ bs.flatMap LocalBlock.internal := by
  cases r with
  | nil => simp
  | cons rh rr =>
    intro b hb w hw
    rcases List.mem_cons.mp hb with eq|ht
    · subst b
      rw [reg_node_ports rh] at hw
      rcases List.mem_cons.mp hw with rfl|hm
      · exact List.mem_append.mpr (Or.inl List.mem_cons_self)
      · exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl hm)))
    · rcases List.mem_append.mp (reg_forest_port_bounds rr b ht w hw) with ha|hb
      · exact List.mem_append.mpr (Or.inl (List.mem_cons_of_mem _ ha))
      · exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr hb)))

mutual
theorem reg_node_good {W : Type} [DecidableEq W] {dim : W → Nat} {d : Nat} {k : W} {hk}
    {h : Wire Residue4 d (dim k)} {i : Fin d} {b : LocalBlock W Residue4}
    (r : RegisteredNode dim k hk h i b) : GoodBlock b := by
  cases r with
  | @mk _ loc ds ws k hk c G i hs ls bs r hn sep s kfree =>
    refine ⟨?_,fun w hw => List.mem_cons_of_mem _ hw⟩
    intro w hw env q
    have ne : k ≠ w := fun eq => hw (eq ▸ List.mem_cons_self)
    have hkeys : w ∉ ls.keys :=
      fun hm => hw (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl hm)))
    have hnch : w ∉ bs.flatMap LocalBlock.ports := by
      intro hit
      obtain ⟨b,hb,hw'⟩ := List.mem_flatMap.mp hit
      exact hw (List.mem_cons_of_mem _ (reg_forest_port_bounds r b hb w hw'))
    change treeZ4Ops.mul
        (localProduct wo 1 (fun b => b.factor (put env w q)) bs)
        (G (c.decode i).1 (labelOf dim k hk (put env w q)) (ls.coords (put env w q))) =
      treeZ4Ops.mul
        (localProduct wo 1 (fun b => b.factor env) bs)
        (G (c.decode i).1 (labelOf dim k hk env) (ls.coords env))
    have hp : localProduct wo 1 (fun b => b.factor (put env w q)) bs =
        localProduct wo 1 (fun b => b.factor env) bs :=
      ArithmeticWire.product_supported bs (reg_forest_good r) w hnch env q
    rw [hp, wire_coords_stable ls hkeys]
    have eq : labelOf dim k hk (put env w q) = labelOf dim k hk env :=
      Fin.ext (by simp [labelOf,put,ne])
    rw [eq]
theorem reg_forest_good {W : Type} [DecidableEq W] {dim : W → Nat} {ds ws : List Nat}
    {hs : Wires Residue4 ds ws} {is : Coords ds} {ls : WireLabels dim ws}
    {bs : List (LocalBlock W Residue4)} (r : RegisteredForest dim hs is ls bs) :
    ∀ b ∈ bs, GoodBlock b := by
  cases r with
  | nil => simp
  | cons rh rr =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hm
    · exact reg_node_good rh
    · exact reg_forest_good rr b hm
end

mutual
theorem registered_node_agrees {W : Type} [DecidableEq W] {dim : W → Nat}
    (s : CutScalar wo) {d : Nat} {k : W} {hk}
    {h : Wire Residue4 d (dim k)} {i : Fin d} {b : LocalBlock W Residue4}
    (r : RegisteredNode dim k hk h i b) (env : W → Nat) :
    sumNetwork wo dim b.factor b.internal env = evalNode ao h i (labelOf dim k hk env) := by
  cases r with
  | @mk _ loc ds ws k hk c G i hs ls bs r hn sep safe kfree =>
    change sumNetwork wo dim (fun e => treeZ4Ops.mul
        (localProduct wo 1 (fun b => b.factor e) bs)
        (G (c.decode i).1 (labelOf dim k hk e) (ls.coords e)))
        (ls.keys ++ bs.flatMap LocalBlock.internal) env =
      act ao (evalForest ao hs) (G (c.decode i).1 (labelOf dim k hk env)) (c.decode i).2
    calc
      _ = sumNetwork wo dim (fun e => treeZ4Ops.mul
          (localProduct wo 1 (fun b => b.factor e) bs)
          (G (c.decode i).1 (labelOf dim k hk env) (ls.coords e)))
          (ls.keys ++ bs.flatMap LocalBlock.internal) env := by
        apply sumNetwork_congr_off
        intro e he
        have eq : labelOf dim k hk e = labelOf dim k hk env :=
          Fin.ext (by simp only [labelOf]; rw [he k kfree])
        rw [eq]
      _ = _ := typed_to_flat_parent s hs _ _ ls hn bs (reg_forest_good r) sep
        (fun w h e q => congrArg _ (wire_coords_stable ls (safe w h) e q))
        (registered_forest_agrees s r) env
theorem registered_forest_agrees {W : Type} [DecidableEq W] {dim : W → Nat}
    (s : CutScalar wo) {ds ws : List Nat}
    {hs : Wires Residue4 ds ws} {is : Coords ds} {ls : WireLabels dim ws}
    {bs : List (LocalBlock W Residue4)} (r : RegisteredForest dim hs is ls bs) :
    ∀ env, localProduct wo 1 (fun b => sumNetwork wo dim b.factor b.internal env) bs =
      leafProduct treeZ4Unit (evalForest ao hs) is (ls.coords env) := by
  cases r with
  | nil => intro e; rfl
  | cons rh rr =>
    intro e
    simp only [localProduct,registered_node_agrees s rh e,registered_forest_agrees s rr e]
    rfl
end

/-- Root statement: all recursively registered local factors are multiplied
and summed once over the full descendant-wire list. -/
theorem registered_root_agrees {W : Type} [DecidableEq W] {dim : W → Nat}
    (s : CutScalar wo) {ds ws : List Nat}
    {hs : Wires Residue4 ds ws} {is : Coords ds} {ls : WireLabels dim ws}
    {bs : List (LocalBlock W Residue4)} (r : RegisteredForest dim hs is ls bs)
    (hn : ls.keys.Nodup) (sep : bs.Pairwise Separated)
    (safe : ∀ w ∈ bs.flatMap LocalBlock.internal, w ∉ ls.keys)
    (G : Coords ws → Residue4) (e : W → Nat) :
    sumNetwork wo dim (fun env => treeZ4Ops.mul
      (localProduct wo 1 (fun b => b.factor env) bs) (G (ls.coords env)))
      (ls.keys ++ bs.flatMap LocalBlock.internal) e =
    act ao (evalForest ao hs) G is :=
  typed_to_flat_parent s hs _ _ ls hn bs (reg_forest_good r) sep
    (fun w h e q => congrArg _ (wire_coords_stable ls (safe w h) e q))
    (registered_forest_agrees s r) e

#print axioms registered_root_agrees
#print axioms registered_node_agrees
end ArithmeticAssembly.Recursive
