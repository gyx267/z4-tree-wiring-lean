import ArithmeticResidueNPrimePowerUpper
import ArithmeticResidueNSubdivisionLower
namespace ArithmeticAssembly.Recursive.ModRouting
open AddressTree (Address simplePath)
open ArithmeticAssembly ArithmeticAssembly.Recursive
open ArithmeticWeightedTree (product total)
open ArithmeticWire (sumNetwork cutSum put CutScalar LocalBlock GoodBlock Separated localProduct
  registryEntry incidentEnv HasSmallSpan Span Preserves vecOps columnOps residueNOps residueNLaws
  residueNCutScalar residueNCutProduct)
variable {mm : Nat}
local notation "NR" => Fin (mm+1)
local notation "ao" => residueNTreeOps mm
local notation "wo" => residueNOps mm
local notation "ringL" => residueNTreeLaws mm
local notation "ringU" => residueNTreeUnit mm

mutual
inductive SameNode : {d w v : Nat} → Node NR d w → Wire NR d v → Prop where
  | mk {d w v loc : Nat} {ds ws vs : List Nat} {c : Codec d loc ds}
      {E : Mat NR d w} {P : Mat NR w d}
      {ns : Forest NR ds ws} {hs : Wires NR ds vs}
      {G : Fin loc → Fin v → Coords vs → NR} :
      0 < v → SameForest ns hs → SameNode (.mk c E P ns) (.mk c G hs)
inductive SameForest : {ds ws vs : List Nat} → Forest NR ds ws → Wires NR ds vs → Prop where
  | nil : SameForest .nil .nil
  | cons : SameNode n h → SameForest ns hs → SameForest (.cons n ns) (.cons h hs)
end


theorem cutSum_fin (s : CutScalar wo) (n : Nat) (f : Nat → NR) :
    cutSum wo f (List.range n) = sum ao n (fun i => f i.val) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, ArithmeticWire.cutSum_append s, ih]
    change ((ao).add (sum ao n (fun i => f i.val))
      ((ao).add (f n) (ao).zero)) =
      (ao).add (sum ao n (fun i => f i.val)) (f n)
    rw [(ringL).add_zero]

theorem sumNetwork_congr_off {W : Type} [DecidableEq W] (dim : W → Nat)
    (f g : (W → Nat) → NR) (ws : List W) (env : W → Nat)
    (same : ∀ e, (∀ w ∉ ws, e w = env w) → f e = g e) :
    sumNetwork wo dim f ws env = sumNetwork wo dim g ws env := by
  induction ws generalizing env with
  | nil => exact same env (by simp)
  | cons w ws ih =>
    simp only [sumNetwork]
    apply ArithmeticWire.cutSum_congr
    intro i _
    apply ih
    intro e he
    apply same
    intro x hx
    have hn : x ≠ w := fun eq => hx (eq ▸ List.mem_cons_self)
    have ht : x ∉ ws := fun he => hx (List.mem_cons_of_mem _ he)
    rw [he x ht]
    simp [put,hn]

theorem sumNetwork_wireLabels {W : Type} [DecidableEq W] {dim : W → Nat}
    (s : CutScalar wo) (ls : WireLabels dim ds) (hn : ls.keys.Nodup)
    (f : Coords ds → NR) (env : W → Nat) :
    sumNetwork wo dim (fun e => f (ls.coords e)) ls.keys env = sumCoords ao ds f := by
  induction ls generalizing env with
  | nil => rfl
  | @cons ds w h ls ih =>
    simp only [WireLabels.keys, sumNetwork, sumCoords]
    rw [cutSum_fin s]
    apply congrArg (sum ao (dim w))
    funext i
    have hn' : w ∉ ls.keys ∧ ls.keys.Nodup := List.nodup_cons.mp hn
    have keyAt : ∀ e : W → Nat, (∀ x ∉ ls.keys, e x = (put env w i.val) x) →
        e w = i.val := by
      intro e he
      simpa [put] using he w hn'.1
    calc
      _ = sumNetwork wo dim (fun e => f (i,ls.coords e)) ls.keys (put env w i.val) := by
        apply sumNetwork_congr_off
        intro e he
        change f (⟨e w % dim w,Nat.mod_lt _ h⟩,ls.coords e) = _
        have eq : (⟨e w % dim w,Nat.mod_lt _ h⟩ : Fin (dim w)) = i :=
          Fin.ext (by change e w % dim w = i.val; rw [keyAt e he, Nat.mod_eq_of_lt i.isLt])
        rw [eq]
      _ = _ := ih hn'.2 (fun is => f (i,is)) (put env w i.val)


/-- Verifies a parent's actual flat local-contraction semantics on the same
finite labels used by the typed contraction. Child equalities are induction
inputs; neither a flat whole-tree witness nor its desired equality is assumed. -/
theorem typed_to_flat_parent {W : Type} [DecidableEq W] {dim : W → Nat}
    (s : CutScalar wo) {ds ws : List Nat}
    (hs : Wires NR ds ws) (i : Coords ds) (G : Coords ws → NR)
    (ls : WireLabels dim ws) (hn : ls.keys.Nodup)
    (blocks : List (LocalBlock W NR))
    (good : ∀ b ∈ blocks, GoodBlock b) (sep : blocks.Pairwise Separated)
    (safe : ∀ w ∈ blocks.flatMap LocalBlock.internal, ∀ env q,
      G (ls.coords (put env w q)) = G (ls.coords env))
    (child : ∀ env,
      localProduct wo 1 (fun b => sumNetwork wo dim b.factor b.internal env) blocks =
        leafProduct ringU (evalForest ao hs) i (ls.coords env))
    (e : W → Nat) :
    sumNetwork wo dim (fun env => (ao).mul
      (localProduct wo 1 (fun b => b.factor env) blocks) (G (ls.coords env)))
      (ls.keys ++ blocks.flatMap LocalBlock.internal) e =
    act ao (evalForest ao hs) G i := by
  rw [act_eq_wire_sum (ringL).toLaws ringU]
  rw [← sumNetwork_wireLabels s ls hn (fun js => (ao).mul (leafProduct ringU (evalForest ao hs) i js) (G js)) e]
  calc
    _ = sumNetwork wo dim (fun env => (ao).mul
        (localProduct wo 1 (fun b => sumNetwork wo dim b.factor b.internal env) blocks)
        (G (ls.coords env))) ls.keys e :=
      ArithmeticWire.sumNetwork_parent_collapse (residueNLaws mm) s dim
        blocks good sep (fun env => G (ls.coords env)) ls.keys safe e
    _ = _ := by
      apply ArithmeticWire.sumNetwork_congr
      intro env
      rw [child]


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
    (k : W) (hk : 0 < dim k) (ls : WireLabels dim ws) (blocks : List (LocalBlock W NR))
    (G : Fin (dim k) → Coords ws → NR) : LocalBlock W NR where
  internal := ls.keys ++ blocks.flatMap LocalBlock.internal
  ports := k :: (ls.keys ++ blocks.flatMap LocalBlock.internal)
  factor := fun env => (ao).mul
    (localProduct wo 1 (fun b => b.factor env) blocks)
    (G (labelOf dim k hk env) (ls.coords env))

mutual
inductive RegisteredNode {W : Type} (dim : W → Nat) :
    {d : Nat} → (k : W) → (hk : 0 < dim k) →
    Wire NR d (dim k) → Fin d →
    LocalBlock W NR → Prop where
  | mk {d loc : Nat} {ds ws : List Nat} {k : W} {hk : 0 < dim k} {c : Codec d loc ds}
      {G : Fin loc → Fin (dim k) → Coords ws → NR}
      {i : Fin d} {hs : Wires NR ds ws}
      {ls : WireLabels dim ws} {bs : List (LocalBlock W NR)} :
      RegisteredForest dim hs (c.decode i).2 ls bs →
      ls.keys.Nodup →
      bs.Pairwise Separated →
      (∀ w ∈ bs.flatMap LocalBlock.internal, w ∉ ls.keys) →
      k ∉ ls.keys ++ bs.flatMap LocalBlock.internal →
      RegisteredNode dim k hk (.mk c G hs) i (packRegistryNode k hk ls bs (G (c.decode i).1))
inductive RegisteredForest {W : Type} (dim : W → Nat) :
    {ds ws : List Nat} → Wires NR ds ws → Coords ds → WireLabels dim ws →
    List (LocalBlock W NR) → Prop where
  | nil : RegisteredForest dim .nil () .nil []
  | cons {d : Nat} {ds ws : List Nat} {k : W} {hk : 0 < dim k}
      {h : Wire NR d (dim k)} {hs : Wires NR ds ws}
      {i : Fin d} {is : Coords ds} {ls : WireLabels dim ws}
      {b : LocalBlock W NR} {bs : List (LocalBlock W NR)} :
      RegisteredNode dim k hk h i b →
      RegisteredForest dim hs is ls bs →
      RegisteredForest dim (.cons h hs) (i,is) (.cons k hk ls) (b::bs)
end

theorem reg_node_ports {W : Type} {dim : W → Nat} {d : Nat} {k : W} {hk}
    {h : Wire NR d (dim k)} {i : Fin d} {b : LocalBlock W NR}
    (r : RegisteredNode dim k hk h i b) : b.ports = k :: b.internal := by cases r; rfl

theorem reg_forest_port_bounds {W : Type} {dim : W → Nat} {ds ws : List Nat}
    {hs : Wires NR ds ws} {is : Coords ds} {ls : WireLabels dim ws}
    {bs : List (LocalBlock W NR)} (r : RegisteredForest dim hs is ls bs) :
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
    {h : Wire NR d (dim k)} {i : Fin d} {b : LocalBlock W NR}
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
    change (ao).mul
        (localProduct wo 1 (fun b => b.factor (put env w q)) bs)
        (G (c.decode i).1 (labelOf dim k hk (put env w q)) (ls.coords (put env w q))) =
      (ao).mul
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
    {hs : Wires NR ds ws} {is : Coords ds} {ls : WireLabels dim ws}
    {bs : List (LocalBlock W NR)} (r : RegisteredForest dim hs is ls bs) :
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
    {h : Wire NR d (dim k)} {i : Fin d} {b : LocalBlock W NR}
    (r : RegisteredNode dim k hk h i b) (env : W → Nat) :
    sumNetwork wo dim b.factor b.internal env = evalNode ao h i (labelOf dim k hk env) := by
  cases r with
  | @mk _ loc ds ws k hk c G i hs ls bs r hn sep safe kfree =>
    change sumNetwork wo dim (fun e => (ao).mul
        (localProduct wo 1 (fun b => b.factor e) bs)
        (G (c.decode i).1 (labelOf dim k hk e) (ls.coords e)))
        (ls.keys ++ bs.flatMap LocalBlock.internal) env =
      act ao (evalForest ao hs) (G (c.decode i).1 (labelOf dim k hk env)) (c.decode i).2
    calc
      _ = sumNetwork wo dim (fun e => (ao).mul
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
    {hs : Wires NR ds ws} {is : Coords ds} {ls : WireLabels dim ws}
    {bs : List (LocalBlock W NR)} (r : RegisteredForest dim hs is ls bs) :
    ∀ env, localProduct wo 1 (fun b => sumNetwork wo dim b.factor b.internal env) bs =
      leafProduct ringU (evalForest ao hs) is (ls.coords env) := by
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
    {hs : Wires NR ds ws} {is : Coords ds} {ls : WireLabels dim ws}
    {bs : List (LocalBlock W NR)} (r : RegisteredForest dim hs is ls bs)
    (hn : ls.keys.Nodup) (sep : bs.Pairwise Separated)
    (safe : ∀ w ∈ bs.flatMap LocalBlock.internal, w ∉ ls.keys)
    (G : Coords ws → NR) (e : W → Nat) :
    sumNetwork wo dim (fun env => (ao).mul
      (localProduct wo 1 (fun b => b.factor env) bs) (G (ls.coords env)))
      (ls.keys ++ bs.flatMap LocalBlock.internal) e =
    act ao (evalForest ao hs) G is :=
  typed_to_flat_parent s hs _ _ ls hn bs (reg_forest_good r) sep
    (fun w h e q => congrArg _ (wire_coords_stable ls (safe w h) e q))
    (registered_forest_agrees s r) e


mutual
def catalogNode : {d w : Nat} → Wire NR d w → Address → List (Address × Nat)
  | _, w, .mk _ _ hs, base => (base,w) :: catalogForest hs base 0
def catalogForest : Wires NR ds ws → Address → Nat → List (Address × Nat)
  | .nil, _, _ => []
  | .cons n ns, base, k => catalogNode n (base++[k]) ++ catalogForest ns base (k+1)
end

mutual
theorem catalog_node_prefix :
    ∀ {d w} (h : Wire NR d w) (a : Address) (x : Address × Nat),
      x ∈ catalogNode h a → a <+: x.1
  | _, _, .mk _ _ hs, a, x, h => by
    rcases List.mem_cons.mp h with rfl | hm
    · exact List.prefix_refl _
    · obtain ⟨j,_,he⟩ := catalog_forest_prefix hs a 0 x hm
      exact (List.prefix_append _ _).trans he
theorem catalog_forest_prefix :
    ∀ {ds ws} (hs : Wires NR ds ws) (a : Address) (k : Nat) (x : Address × Nat),
      x ∈ catalogForest hs a k → ∃ j, k ≤ j ∧ (a ++ [j]) <+: x.1
  | _, _, .nil, _, _, _, hx => False.elim (List.not_mem_nil hx)
  | _, _, .cons h hs, a, k, x, hx => by
    rcases List.mem_append.mp hx with hl|hr
    · exact ⟨k,Nat.le_refl _,catalog_node_prefix h _ _ hl⟩
    · obtain ⟨j,hj,he⟩ := catalog_forest_prefix hs _ _ _ hr
      exact ⟨j,Nat.le_trans (Nat.le_succ k) hj,he⟩
end

theorem catalog_siblings_disjoint {d w ds ws}
    (h : Wire NR d w) (hs : Wires NR ds ws) (a : Address) (k : Nat) :
    ∀ x ∈ (catalogNode h (a++[k])).map Prod.fst, x ∉ (catalogForest hs a (k+1)).map Prod.fst := by
  intro x hx hy
  obtain ⟨p,hp,ep⟩ := List.mem_map.mp hx
  obtain ⟨q,hq,eq⟩ := List.mem_map.mp hy
  obtain ⟨j,hj,hj'⟩ := catalog_forest_prefix hs a (k+1) q hq
  have he := catalog_node_prefix h (a++[k]) p hp
  rw [ep] at he
  rw [eq] at hj'
  have eq := sibling_conflict a x he hj'
  omega

theorem catalog_base_free {ds ws} (hs : Wires NR ds ws) (a : Address) (k : Nat) :
    a ∉ (catalogForest hs a k).map Prod.fst := by
  intro h
  obtain ⟨x,hx,eq⟩ := List.mem_map.mp h
  obtain ⟨j,_,h⟩ := catalog_forest_prefix hs a k x hx
  rw [eq] at h
  have hl := h.length_le
  simp at hl
  omega

mutual
theorem catalog_node_nodup :
    ∀ {d w} (h : Wire NR d w) (a : Address), ((catalogNode h a).map Prod.fst).Nodup
  | _, _, .mk _ _ hs, a => List.nodup_cons.mpr ⟨catalog_base_free hs a 0,catalog_forest_nodup hs a 0⟩
theorem catalog_forest_nodup :
    ∀ {ds ws} (hs : Wires NR ds ws) (a : Address) (k : Nat),
      ((catalogForest hs a k).map Prod.fst).Nodup
  | _, _, .nil, _, _ => List.nodup_nil
  | _, _, .cons h hs, a, k => by
    rw [catalogForest,List.map_append]
    apply List.pairwise_append.mpr
    refine ⟨catalog_node_nodup h _,catalog_forest_nodup hs _ _,?_⟩
    intro x hx y hy eq
    subst y
    exact catalog_siblings_disjoint h hs a k x hx hy
end

def catalogLookup : List (Address × Nat) → Address → Nat
  | [], _ => 1
  | (a,w)::xs, k => if a = k then w else catalogLookup xs k

theorem catalog_lookup_correct (xs : List (Address × Nat)) (hn : (xs.map Prod.fst).Nodup)
    (a : Address) (w : Nat) (h : (a,w) ∈ xs) : catalogLookup xs a = w := by
  induction xs with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons x xs ih =>
    rcases x with ⟨k,v⟩
    rcases List.mem_cons.mp h with hp|hp
    · cases hp; simp [catalogLookup]
    · have hnn : k ∉ xs.map Prod.fst ∧ (xs.map Prod.fst).Nodup := List.nodup_cons.mp hn
      have ne : k ≠ a := by
        intro he
        subst k
        exact hnn.1 (List.mem_map.mpr ⟨(a,w),hp,rfl⟩)
      simp only [catalogLookup,ne,if_false]
      exact ih hnn.2 hp

mutual
theorem catalog_node_valid :
    ∀ {d w v} {n : Node NR d w} {h : Wire NR d v},
      SameNode n h → ∀ a : Address, ∀ p ∈ catalogNode h a, 0 < p.2
  | _, _, _, _, _, .mk hv h, a, p, hp => by
    rcases List.mem_cons.mp hp with rfl|hm
    · exact hv
    · exact catalog_forest_valid h _ _ _ hm
theorem catalog_forest_valid :
    ∀ {ds ws vs} {ns : Forest NR ds ws} {hs : Wires NR ds vs},
      SameForest ns hs → ∀ (a : Address) (k : Nat), ∀ p ∈ catalogForest hs a k, 0 < p.2
  | _, _, _, _, _, .nil, _, _, _, p => False.elim (List.not_mem_nil p)
  | _, _, _, _, _, .cons h hs, a, k, p, hp => by
    rcases List.mem_append.mp hp with hl|hr
    · exact catalog_node_valid h _ _ hl
    · exact catalog_forest_valid hs _ _ _ hr
end

mutual
theorem catalog_node_matches :
    ∀ {d w v} {n : Node NR d w} {h : Wire NR d v} {s : Shape d},
      SameNode n h → OnShapeN mm s n → ∀ a : Address,
      (catalogNode h a).map Prod.fst = nodeAddresses s a
  | _, _, _, _, _, _, .mk _ same, .mk shape, a => by
    simp only [catalogNode,nodeAddresses,List.map_cons,catalog_forest_matches same shape]
theorem catalog_forest_matches :
    ∀ {ds ws vs} {ns : Forest NR ds ws} {hs : Wires NR ds vs} {s : Shapes ds},
      SameForest ns hs → OnShapesN mm s ns → ∀ (a : Address) (k : Nat),
      (catalogForest hs a k).map Prod.fst = forestAddresses s a k
  | _, _, _, _, _, _, .nil, .nil, _, _ => rfl
  | _, _, _, _, _, _, .cons n ns, .cons s ss, a, k => by
    simp only [catalogForest,forestAddresses,List.map_append,catalog_node_matches n s,catalog_forest_matches ns ss]
end


def nodeSupport {d w} (h : Wire NR d w) (a : Address) : List Address :=
  (catalogNode h a).map Prod.fst

def forestSupport {ds ws} (hs : Wires NR ds ws) (a : Address) (j : Nat) : List Address :=
  (catalogForest hs a j).map Prod.fst


theorem forest_catalog_split {d w ds ws} (h : Wire NR d w)
    (hs : Wires NR ds ws) (a : Address) (k : Nat) :
    forestSupport (.cons h hs) a k = nodeSupport h (a++[k]) ++ forestSupport hs a (k+1) := by
  simp only [forestSupport,nodeSupport,catalogForest,List.map_append]


theorem nodup_internal_blocks (bs : List (LocalBlock Address NR))
    (goods : ∀ b ∈ bs, GoodBlock b) (sep : bs.Pairwise Separated)
    (nodes : ∀ b ∈ bs, b.internal.Nodup) : (bs.flatMap LocalBlock.internal).Nodup := by
  induction bs with
  | nil => exact List.nodup_nil
  | cons b bs ih =>
    obtain ⟨hsep,tsep⟩ := List.pairwise_cons.mp sep
    change (b.internal ++ bs.flatMap LocalBlock.internal).Nodup
    apply List.pairwise_append.mpr
    refine ⟨nodes b List.mem_cons_self, ih (fun b hb => goods b (List.mem_cons_of_mem _ hb))
      tsep (fun b hb => nodes b (List.mem_cons_of_mem _ hb)),?_⟩
    intro x hx y hy h
    subst y
    obtain ⟨v,hv,hx'⟩ := List.mem_flatMap.mp hy
    exact (hsep v hv).1 x hx ((goods v (List.mem_cons_of_mem _ hv)).2 x hx')

mutual
theorem registered_node_internal_nodup {dim : Address → Nat} {d : Nat} {k : Address} {hk}
    {h : Wire NR d (dim k)} {i : Fin d} {b : LocalBlock Address NR}
    (r : RegisteredNode dim k hk h i b) : b.internal.Nodup := by
  cases r with
  | @mk _ loc ds ws k hk c G i hs ls bs r hn sep safe kfree =>
    change (ls.keys ++ bs.flatMap LocalBlock.internal).Nodup
    exact List.pairwise_append.mpr ⟨hn,
      nodup_internal_blocks bs (reg_forest_good r) sep (registered_forest_internal_nodup r),
      fun x hx _ hy e => safe x (e.symm ▸ hy) hx⟩
theorem registered_forest_internal_nodup {dim : Address → Nat} {ds ws : List Nat}
    {hs : Wires NR ds ws} {is : Coords ds} {ls : WireLabels dim ws}
    {bs : List (LocalBlock Address NR)} (r : RegisteredForest dim hs is ls bs) :
    ∀ b ∈ bs, b.internal.Nodup := by
  cases r with
  | nil => simp
  | cons rh rr =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hm
    · exact registered_node_internal_nodup rh
    · exact registered_forest_internal_nodup rr b hm
end


theorem catalog_is_edges {ds ws vs} {ns : Forest NR ds ws} {hs : Wires NR ds vs}
    {ss : Shapes ds} (same : SameForest ns hs) (sh : OnShapesN mm ss ns) (loc : Nat) :
    forestSupport hs [] 0 = (canonicalAddressTree (.mk loc ss)).edges := by
  unfold AddressTree.Tree.edges
  change forestSupport hs [] 0 = ([] :: forestAddresses ss [] 0).filter (fun e => !e.isEmpty)
  simp only [List.filter_cons,List.isEmpty_nil, Bool.not_true,Bool.false_eq_true,if_false]
  have he : (forestAddresses ss [] 0).filter (fun e => !e.isEmpty) =
      forestAddresses ss [] 0 := by
    apply List.filter_eq_self.mpr
    intro e h
    cases e with
    | nil =>
      exact False.elim (catalog_base_free hs [] 0 ((catalog_forest_matches same sh [] 0).symm ▸ h))
    | cons _ _ => rfl
  rw [he]
  exact catalog_forest_matches same sh [] 0


def immediateWires : Wires NR ds ws → Address → Nat → List Address
  | .nil, _, _ => []
  | .cons _ hs, a, k => (a++[k]) :: immediateWires hs a (k+1)

def envPortCoords : (hs : Wires NR ds ws) → Address → Nat →
    (Address → Nat) → Option (Coords ws)
  | .nil, _, _, _ => some ()
  | @Wires.cons _ d w ds ws _ hs, a, k, env =>
    if h : 0 < w then
      (envPortCoords hs a (k+1) env).map (fun p => (⟨env (a++[k]) % w,Nat.mod_lt _ h⟩,p))
    else none

abbrev StaticCoeff (mm : Nat) := Nat → (Address → Nat) → Fin (mm+1)

def parentCoefficient {loc : Nat} {ds ws : List Nat}
    (hs : Wires NR ds ws) (a : Address) (G : Fin loc → Coords ws → NR) : (StaticCoeff mm) :=
  fun phys env => if h : 0 < loc then
    match envPortCoords hs a 0 env with
    | some js => G ⟨phys % loc,Nat.mod_lt _ h⟩ js
    | none => 0
  else 0

def nodeCoefficient {loc w : Nat} {ds ws : List Nat}
    (hs : Wires NR ds ws) (a : Address)
    (G : Fin loc → Fin w → Coords ws → NR) : (StaticCoeff mm) :=
  fun phys env => if hl : 0 < loc then
    if hw : 0 < w then
      match envPortCoords hs a 0 env with
      | some js => G ⟨phys % loc,Nat.mod_lt _ hl⟩ ⟨env a % w,Nat.mod_lt _ hw⟩ js
      | none => 0
    else 0
  else 0

mutual
def staticNode : Wire NR d w → Address → List (Address × (StaticCoeff mm))
  | .mk _ G hs, a => (a,nodeCoefficient hs a G)::staticForest hs a 0
def staticForest : Wires NR ds ws → Address → Nat → List (Address × (StaticCoeff mm))
  | .nil, _, _ => []
  | .cons h hs, a, k => staticNode h (a++[k]) ++ staticForest hs a (k+1)
end

mutual
def wirePhysicalNode : Wire NR d w → Address → Fin d → List (Address × Nat)
  | .mk c _ hs, a, i => (a,(c.decode i).1.val) :: wirePhysicalForest hs a 0 (c.decode i).2
def wirePhysicalForest : Wires NR ds ws → Address → Nat → Coords ds → List (Address × Nat)
  | .nil, _, _, _ => []
  | .cons h hs, a, k, i =>
    wirePhysicalNode h (a++[k]) i.1 ++ wirePhysicalForest hs a (k+1) i.2
end

mutual
theorem static_node_keys : ∀ {d w} (h : Wire NR d w) (a),
    (staticNode h a).map Prod.fst = (catalogNode h a).map Prod.fst
  | _, _, .mk _ _ hs, a => by simp only [staticNode,catalogNode,List.map_cons,static_forest_keys hs]
theorem static_forest_keys : ∀ {ds ws} (hs : Wires NR ds ws) (a k),
    (staticForest hs a k).map Prod.fst = (catalogForest hs a k).map Prod.fst
  | _, _, .nil, _, _ => rfl
  | _, _, .cons h hs, a, k => by
    simp only [staticForest,catalogForest,List.map_append,static_node_keys h,static_forest_keys hs]
end

mutual
theorem physical_node_keys : ∀ {d w} (h : Wire NR d w) (a) (i),
    (wirePhysicalNode h a i).map Prod.fst = (catalogNode h a).map Prod.fst
  | _, _, .mk _ _ hs, a, i => by
    simp only [wirePhysicalNode,catalogNode,List.map_cons,physical_forest_keys hs]
theorem physical_forest_keys : ∀ {ds ws} (hs : Wires NR ds ws) (a k) (i),
    (wirePhysicalForest hs a k i).map Prod.fst = (catalogForest hs a k).map Prod.fst
  | _, _, .nil, _, _, _ => rfl
  | _, _, .cons h hs, a, k, i => by
    simp only [wirePhysicalForest,catalogForest,List.map_append,physical_node_keys h,physical_forest_keys hs]
end

mutual
theorem physical_node_values :
    ∀ {d w v} {n : Node NR d w} {h : Wire NR d v} {s : Shape d},
      SameNode n h → OnShapeN mm s n → ∀ a i,
      (wirePhysicalNode h a i).map Prod.snd = portValues (nodePorts s) (nodeToPorts s i)
  | _, _, _, _, _, _, .mk _ same, .mk shape, a, i => by
    simp only [wirePhysicalNode,nodeToPorts,nodePorts,portValues,List.map_cons,
      physical_forest_values same shape]
theorem physical_forest_values :
    ∀ {ds ws vs} {ns : Forest NR ds ws} {hs : Wires NR ds vs} {s : Shapes ds},
      SameForest ns hs → OnShapesN mm s ns → ∀ a k i,
      (wirePhysicalForest hs a k i).map Prod.snd = portValues (forestPorts s) (forestToPorts s i)
  | _, _, _, _, _, _, .nil, .nil, _, _, _ => rfl
  | _, _, _, _, _, _, .cons n ns, .cons s ss, a, k, i => by
    simp only [wirePhysicalForest,forestToPorts,forestPorts,List.map_append,values_concat,
      physical_node_values n s,physical_forest_values ns ss]
end

theorem env_immediate_coords {dim : Address → Nat} :
    ∀ {ds ws} (hs : Wires NR ds ws) (a k) (ls : WireLabels dim ws),
      ls.keys = immediateWires hs a k → ∀ env,
      envPortCoords hs a k env = some (ls.coords env)
  | _, _, .nil, _, _, ls, _, _ => by cases ls; rfl
  | _, _, .cons h hs, a, k, ls, he, env => by
    cases ls with
    | cons q hq ls =>
      obtain ⟨hqk,hl⟩ := List.cons.inj he
      subst q
      simp only [envPortCoords,hq,dif_pos,env_immediate_coords hs a (k+1) ls hl env,
        Option.map_some,WireLabels.coords]
      rfl

def evalStatic (terms : List (Address × (StaticCoeff mm))) (phys env : Address → Nat) : NR :=
  ArithmeticWire.localProduct wo 1 (fun p => p.2 (phys p.1) env) terms

theorem eval_static_append (a b : List (Address × (StaticCoeff mm))) (phys env : Address → Nat) :
    evalStatic (a++b) phys env = (ao).mul (evalStatic a phys env) (evalStatic b phys env) :=
  ArithmeticWire.localProduct_append (residueNCutProduct mm) _ _ _

def WirePhysMatches (phys : Address → Nat) (keys : List (Address × Nat)) : Prop :=
  ∀ v j, (v,j) ∈ keys → phys v = j

theorem phys_matches_append {a b : List (Address × Nat)} {phys : Address → Nat}
    (h : WirePhysMatches phys (a++b)) : WirePhysMatches phys a ∧ WirePhysMatches phys b :=
  ⟨fun v i h' => h v i (List.mem_append.mpr (Or.inl h')),
   fun v i h' => h v i (List.mem_append.mpr (Or.inr h'))⟩


structure UniformNodeRegistration (dim : Address → Nat) (a : Address) {d : Nat}
    (h : Wire NR d (dim a)) (i : Fin d) where
  pos : 0 < dim a
  block : LocalBlock Address NR
  registered : RegisteredNode dim a pos h i block
  noParent : a ∉ block.internal
  cover : ∀ w, w ∈ block.ports ↔ w ∈ nodeSupport h a
  eval_agrees : ∀ phys env, WirePhysMatches phys (wirePhysicalNode h a i) →
    block.factor env = evalStatic (staticNode h a) phys env

structure UniformForestRegistration (dim : Address → Nat) (a : Address) (k : Nat)
    {ds ws : List Nat} (hs : Wires NR ds ws) (i : Coords ds) where
  labels : WireLabels dim ws
  blocks : List (LocalBlock Address NR)
  registered : RegisteredForest dim hs i labels blocks
  labelNodup : labels.keys.Nodup
  separated : blocks.Pairwise Separated
  labelFree : ∀ w ∈ blocks.flatMap LocalBlock.internal, w ∉ labels.keys
  cover : ∀ w, w ∈ labels.keys ++ blocks.flatMap LocalBlock.internal ↔
    w ∈ forestSupport hs a k
  roots : labels.keys = immediateWires hs a k
  eval_agrees : ∀ phys env, WirePhysMatches phys (wirePhysicalForest hs a k i) →
    ArithmeticWire.localProduct wo 1 (fun b => b.factor env) blocks =
      evalStatic (staticForest hs a k) phys env

mutual
theorem uniformRegisterNode {dim : Address → Nat} :
    ∀ {d w : Nat} (a : Address) (h : Wire NR d w) (i : Fin d), 0 < w →
    (∀ p ∈ catalogNode h a, 0 < p.2) →
    catalogConsistent dim (catalogNode h a) → (link : dim a = w) →
    Nonempty (UniformNodeRegistration dim a (link.symm ▸ h) i)
  | _, _, a, .mk c G hs, i, positive, allPos, agree, link => by
    subst link
    have lower : ∀ p ∈ catalogForest hs a 0, 0 < p.2 :=
      fun p h => allPos p (List.mem_cons_of_mem _ h)
    have matchDims : catalogConsistent dim (catalogForest hs a 0) :=
      fun a' w' h => agree a' w' (List.mem_cons_of_mem _ h)
    obtain ⟨sub⟩ := uniformRegisterForest a 0 hs (c.decode i).2 lower matchDims
    have hn : a ∉ sub.labels.keys ++ sub.blocks.flatMap LocalBlock.internal :=
      fun h => catalog_base_free hs a 0 ((sub.cover a).mp h)
    refine ⟨⟨positive,packRegistryNode a positive sub.labels sub.blocks (G (c.decode i).1),?_,hn,?_,?_⟩⟩
    · exact .mk sub.registered sub.labelNodup sub.separated sub.labelFree hn
    · intro w
      change (w ∈ a :: (sub.labels.keys ++ sub.blocks.flatMap LocalBlock.internal)) ↔
        w ∈ a :: forestSupport hs a 0
      simp only [List.mem_cons,sub.cover]
    · intro phys env ph
      have htail : WirePhysMatches phys (wirePhysicalForest hs a 0 (c.decode i).2) :=
        fun v j hm => ph v j (List.mem_cons_of_mem _ hm)
      have he := sub.eval_agrees phys env htail
      have hi0 := ph a (c.decode i).1.val List.mem_cons_self
      have hz : 0 < _ := Nat.zero_lt_of_lt (c.decode i).1.isLt
      have hcoord := env_immediate_coords hs a 0 sub.labels sub.roots env
      have hco : nodeCoefficient hs a G (phys a) env =
          G (c.decode i).1 (labelOf dim a positive env) (sub.labels.coords env) := by
        unfold nodeCoefficient
        simp only [hz,positive,dif_pos,hcoord,hi0]
        have eq : (⟨(c.decode i).1.val % _,Nat.mod_lt _ hz⟩ : Fin _) = (c.decode i).1 :=
          Fin.ext (Nat.mod_eq_of_lt (c.decode i).1.isLt)
        rw [eq]
        rfl
      change (ao).mul (ArithmeticWire.localProduct wo 1 (fun b => b.factor env) sub.blocks)
        (G (c.decode i).1 (labelOf dim a positive env) (sub.labels.coords env)) =
        (ao).mul (nodeCoefficient hs a G (phys a) env) (evalStatic (staticForest hs a 0) phys env)
      rw [he,hco,(ringL).mul_comm]
theorem uniformRegisterForest {dim : Address → Nat} :
    ∀ {ds ws : List Nat} (a : Address) (k : Nat) (hs : Wires NR ds ws) (i : Coords ds),
    (∀ p ∈ catalogForest hs a k, 0 < p.2) →
    catalogConsistent dim (catalogForest hs a k) →
    Nonempty (UniformForestRegistration dim a k hs i)
  | _, _, _, _, .nil, i, _, _ => ⟨⟨.nil,[],by cases i; exact .nil,List.nodup_nil,.nil,
      by simp [WireLabels.keys],by simp [forestSupport,catalogForest,WireLabels.keys],
      rfl,fun _ _ _ => rfl⟩⟩
  | _, _, a, k, @Wires.cons _ _ w _ _ hs1 hs2, i, allPos, agree => by
    let addr := a++[k]
    have agree' : catalogConsistent dim (catalogNode hs1 addr ++ catalogForest hs2 a (k+1)) := agree
    obtain ⟨ld,rd⟩ := catalog_consistent_append _ _ _ agree'
    have rootMem : (addr,w) ∈ catalogNode hs1 addr := by cases hs1; exact List.mem_cons_self
    have hw : dim addr = w := ld _ _ rootMem
    have lpos : ∀ p ∈ catalogNode hs1 addr, 0 < p.2 :=
      fun p hm => allPos p (List.mem_append.mpr (Or.inl hm))
    have rpos : ∀ p ∈ catalogForest hs2 a (k+1), 0 < p.2 :=
      fun p hm => allPos p (List.mem_append.mpr (Or.inr hm))
    obtain ⟨left⟩ := uniformRegisterNode addr hs1 i.1 (lpos _ rootMem) lpos ld hw
    obtain ⟨right⟩ := uniformRegisterForest a (k+1) hs2 i.2 rpos rd
    have bl : ∀ w ∈ left.block.ports, w ∉ forestSupport hs2 a (k+1) := by
      intro x hx
      apply catalog_siblings_disjoint hs1 hs2 a k x
      have ht := (left.cover x).mp hx
      cases hw
      exact ht
    have bl' : ∀ w ∈ left.block.internal, w ∉ forestSupport hs2 a (k+1) :=
      fun x hx => bl x ((reg_node_good left.registered).2 x hx)
    have hroot : addr ∉ forestSupport hs2 a (k+1) :=
      catalog_siblings_disjoint hs1 hs2 a k addr (List.mem_map.mpr ⟨(addr,w),rootMem,rfl⟩)
    have hhead : addr ∉ right.labels.keys := fun h => hroot ((right.cover addr).mp (List.mem_append.mpr (Or.inl h)))
    have hp : left.block.ports = addr :: left.block.internal := reg_node_ports left.registered
    have sepLeft : ∀ b ∈ right.blocks, Separated left.block b := by
      intro b hb
      have inside := reg_forest_port_bounds right.registered b hb
      refine ⟨fun x hx hp => bl' x hx ((right.cover x).mp (inside x hp)),?_⟩
      intro x hx hp
      exact bl x hp ((right.cover x).mp (inside x ((reg_forest_good right.registered b hb).2 x hx)))
    have hf : ∀ x ∈ (left.block :: right.blocks).flatMap LocalBlock.internal, x ∉ addr :: right.labels.keys := by
      intro x hx hq
      rcases List.mem_append.mp hx with hl|hr
      · rcases List.mem_cons.mp hq with eq|hm
        · exact left.noParent (eq ▸ hl)
        · exact bl' x hl ((right.cover x).mp (List.mem_append.mpr (Or.inl hm)))
      · rcases List.mem_cons.mp hq with eq|hm
        · exact hroot ((right.cover addr).mp (List.mem_append.mpr (Or.inr (eq ▸ hr))))
        · exact right.labelFree x hr hm
    have cov : ∀ x, x ∈ (addr :: right.labels.keys) ++
        (left.block :: right.blocks).flatMap LocalBlock.internal ↔
        x ∈ forestSupport (.cons hs1 hs2) a k := by
      intro x
      rw [forest_catalog_split]
      have hl : x ∈ left.block.ports ↔ x ∈ nodeSupport hs1 addr := by
        have hh := left.cover x
        cases hw
        exact hh
      rw [List.mem_append,List.mem_append]
      change _ ↔ x ∈ nodeSupport hs1 addr ∨ x ∈ _
      rw [← hl,hp]
      simp only [List.cons_append,List.flatMap_cons,List.mem_cons,List.mem_append,← right.cover]
      simp [or_assoc,or_comm,or_left_comm]
    cases hw
    refine ⟨⟨.cons addr left.pos right.labels,left.block::right.blocks,
      .cons left.registered right.registered, List.nodup_cons.mpr ⟨hhead,right.labelNodup⟩,
      List.pairwise_cons.mpr ⟨sepLeft,right.separated⟩,hf,cov,?_,?_⟩⟩
    · exact congrArg (List.cons addr) right.roots
    · intro phys env ph
      obtain ⟨ph1,ph2⟩ := phys_matches_append ph
      change (ao).mul (left.block.factor env)
        (ArithmeticWire.localProduct wo 1 (fun b => b.factor env) right.blocks) =
        evalStatic (staticNode hs1 addr ++ staticForest hs2 a (k+1)) phys env
      rw [left.eval_agrees phys env ph1,right.eval_agrees phys env ph2,eval_static_append]

end

theorem uniformRootRegistration {ds ws : List Nat} (hs : Wires NR ds ws)
    (p : ∀ x ∈ catalogForest hs [] 0, 0 < x.2) (i : Coords ds) :
    Nonempty (UniformForestRegistration (catalogLookup (catalogForest hs [] 0)) [] 0 hs i) :=
  uniformRegisterForest [] 0 hs i p
    (fun x w h => catalog_lookup_correct _ (catalog_forest_nodup hs [] 0) x w h)


def directEnds (e : Address) : Address × Address := (e.dropLast,e)

theorem env_port_local : ∀ {ds ws} (hs : Wires NR ds ws) (a k) (p q : Address → Nat),
    (∀ v ∈ immediateWires hs a k, p v = q v) → envPortCoords hs a k p = envPortCoords hs a k q
  | _, _, .nil, _, _, _, _, _ => rfl
  | _, _, .cons _ hs, a, k, p, q, h => by
    have ht := env_port_local hs a (k+1) p q (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hh := h (a++[k]) List.mem_cons_self
    simp [envPortCoords,ht,hh]

theorem incident_own (a : Address) (env : Address → Nat) :
    incidentEnv directEnds a env a = env a := by
  simp [incidentEnv,ArithmeticWire.incident,directEnds]

theorem incident_child (a : Address) (j : Nat) (env : Address → Nat) :
    incidentEnv directEnds a env (a++[j]) = env (a++[j]) := by
  simp [incidentEnv,ArithmeticWire.incident,directEnds,dropLast_edge]

theorem immediate_has_index : ∀ {ds ws} (hs : Wires NR ds ws) (a : Address) (k : Nat) (v : Address),
    v ∈ immediateWires hs a k → ∃ j, v = a++[j]
  | _, _, .nil, _, _, _, h => False.elim (List.not_mem_nil h)
  | _, _, .cons _ hs, a, k, v, h => by
    rcases List.mem_cons.mp h with h|h
    · exact ⟨k,h⟩
    · exact immediate_has_index hs a (k+1) v h

theorem incident_child_ports :
    ∀ {ds ws} (hs : Wires NR ds ws) (a k) (env : Address → Nat),
      envPortCoords hs a k (incidentEnv directEnds a env) = envPortCoords hs a k env := by
  intro ds ws hs a k env
  apply env_port_local
  intro v hv
  obtain ⟨j,rfl⟩ := immediate_has_index hs a k v hv
  exact incident_child a j env

theorem parent_coefficient_incident {loc ds ws} (hs : Wires NR ds ws) (a : Address)
    (G : Fin loc → Coords ws → NR) (p : Nat) (env : Address → Nat) :
    parentCoefficient hs a G p (incidentEnv directEnds a env) = parentCoefficient hs a G p env := by
  simp only [parentCoefficient,incident_child_ports]

theorem node_coefficient_incident {loc w ds ws} (hs : Wires NR ds ws) (a : Address)
    (G : Fin loc → Fin w → Coords ws → NR) (p : Nat) (env : Address → Nat) :
    nodeCoefficient hs a G p (incidentEnv directEnds a env) = nodeCoefficient hs a G p env := by
  simp only [nodeCoefficient,incident_child_ports,incident_own]

mutual
theorem static_node_incident :
    ∀ {d w} (h : Wire NR d w) a (x : Address × (StaticCoeff mm)),
      x ∈ staticNode h a → ∀ p env, x.2 p (incidentEnv directEnds x.1 env) = x.2 p env
  | _, _, .mk _ G hs, a, x, hx, p, env => by
    rcases List.mem_cons.mp hx with rfl|hm
    · exact node_coefficient_incident hs a G p env
    · exact static_forest_incident hs a 0 x hm p env
theorem static_forest_incident :
    ∀ {ds ws} (hs : Wires NR ds ws) a k (x : Address × (StaticCoeff mm)),
      x ∈ staticForest hs a k → ∀ p env, x.2 p (incidentEnv directEnds x.1 env) = x.2 p env
  | _, _, .nil, _, _, _, hx, _, _ => False.elim (List.not_mem_nil hx)
  | _, _, .cons h hs, a, k, x, hx, p, env => by
    rcases List.mem_append.mp hx with hl|hr
    · exact static_node_incident h (a++[k]) x hl p env
    · exact static_forest_incident hs a (k+1) x hr p env
end

def staticLookup : List (Address × (StaticCoeff mm)) → Address → (StaticCoeff mm)
  | [], _ => fun _ _ => 0
  | (v,c)::xs, a => if v = a then c else staticLookup xs a

theorem static_lookup_exact (xs : List (Address × (StaticCoeff mm))) (hn : (xs.map Prod.fst).Nodup)
    (x : Address × (StaticCoeff mm)) (h : x ∈ xs) : staticLookup xs x.1 = x.2 := by
  induction xs with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons y ys ih =>
    obtain ⟨a,c⟩ := y
    rcases List.mem_cons.mp h with rfl|h
    · simp [staticLookup]
    · have nn : a ∉ ys.map Prod.fst ∧ (ys.map Prod.fst).Nodup := List.nodup_cons.mp hn
      have ne : a ≠ x.1 := fun he => nn.1 (he.symm ▸ List.mem_map_of_mem h)
      simp only [staticLookup,ne,if_false,ih nn.2 h]

def staticRoot {loc ds ws} (hs : Wires NR ds ws) (G : Fin loc → Coords ws → NR) :
    List (Address × (StaticCoeff mm)) :=
  ([],parentCoefficient hs [] G) :: staticForest hs [] 0

theorem static_root_keys {loc ds ws} (hs : Wires NR ds ws) (G : Fin loc → Coords ws → NR) :
    (staticRoot hs G).map Prod.fst = [] :: forestSupport hs [] 0 := by
  simp only [staticRoot,List.map_cons,forestSupport,static_forest_keys]

theorem localProduct_map_exact {A B : Type} (p : A → B) (f : B → NR) (xs : List A) :
    localProduct wo 1 f (xs.map p) = localProduct wo 1 (fun a => f (p a)) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons,localProduct,ih]

theorem eval_static_registry {loc ds ws}
    (shape : Shape d) (hs : Wires NR ds ws) (G : Fin loc → Coords ws → NR)
    (phys : ∀ v, Fin (addressDimensions shape v)) (env : Address → Nat)
    (keys : (staticRoot hs G).map Prod.fst = (canonicalAddressTree shape).vertices) :
    ArithmeticWire.localProduct wo 1
      (fun v => staticLookup (staticRoot hs G) v (phys v).val (incidentEnv directEnds v env))
      (canonicalAddressTree shape).vertices =
    evalStatic (staticRoot hs G) (fun v => (phys v).val) env := by
  have hn := keys.symm ▸ (canonicalAddressTree shape).nodup
  rw [← keys]
  rw [localProduct_map_exact]
  unfold evalStatic
  apply ArithmeticWire.localProduct_congr
  intro x hx
  rw [static_lookup_exact _ hn x hx]
  rcases List.mem_cons.mp hx with rfl|hm
  · exact parent_coefficient_incident hs [] G _ env
  · exact static_forest_incident hs [] 0 x hm _ env


theorem uniform_static_contract {loc ds ws} (hs : Wires NR ds ws)
    (positive : ∀ x ∈ catalogForest hs [] 0, 0 < x.2) (G : Fin loc → Coords ws → NR)
    (l : Fin loc) (i : Coords ds) (phys env : Address → Nat)
    (hphys : WirePhysMatches phys (([],l.val) :: wirePhysicalForest hs [] 0 i)) :
    sumNetwork wo (catalogLookup (catalogForest hs [] 0))
      (evalStatic (staticRoot hs G) phys) (forestSupport hs [] 0) env =
      act ao (evalForest ao hs) (G l) i := by
  obtain ⟨r⟩ := uniformRootRegistration hs positive i
  have hn : (r.labels.keys ++ r.blocks.flatMap LocalBlock.internal).Nodup :=
    List.pairwise_append.mpr ⟨r.labelNodup,
      nodup_internal_blocks r.blocks (reg_forest_good r.registered)
        r.separated (registered_forest_internal_nodup r.registered),
      fun x hx _ hy e => r.labelFree x (e.symm ▸ hy) hx⟩
  have hp := AddressTree.nodup_perm_of_mem hn (catalog_forest_nodup hs [] 0) r.cover
  calc
    _ = sumNetwork wo (catalogLookup (catalogForest hs [] 0))
        (evalStatic (staticRoot hs G) phys) (r.labels.keys ++ r.blocks.flatMap LocalBlock.internal) env :=
      (ArithmeticWire.sumNetwork_perm (residueNCutScalar mm) _ _ hp hn env).symm
    _ = sumNetwork wo (catalogLookup (catalogForest hs [] 0))
        (fun e => (ao).mul (localProduct wo 1 (fun b => b.factor e) r.blocks)
          (G l (r.labels.coords e))) (r.labels.keys ++ r.blocks.flatMap LocalBlock.internal) env := by
      apply ArithmeticWire.sumNetwork_congr
      intro e
      have hr : WirePhysMatches phys (wirePhysicalForest hs [] 0 i) :=
        fun a j h => hphys a j (List.mem_cons_of_mem _ h)
      have hG : parentCoefficient hs [] G (phys []) e = G l (r.labels.coords e) := by
        have hl := hphys [] l.val List.mem_cons_self
        have hz : 0 < loc := Nat.zero_lt_of_lt l.isLt
        unfold parentCoefficient
        simp only [hz,dif_pos,env_immediate_coords hs [] 0 r.labels r.roots e,hl]
        have eq : (⟨l.val % loc,Nat.mod_lt _ hz⟩ : Fin loc) = l := Fin.ext (Nat.mod_eq_of_lt l.isLt)
        rw [eq]
      change (ao).mul (parentCoefficient hs [] G (phys []) e)
        (evalStatic (staticForest hs [] 0) phys e) = _
      rw [hG,r.eval_agrees phys e hr,(ringL).mul_comm]
    _ = _ := registered_root_agrees (residueNCutScalar mm) r.registered r.labelNodup r.separated r.labelFree (G l) env

theorem physical_root_matches {loc ds ws vs}
    {ss : Shapes ds} {ns : Forest NR ds ws} {hs : Wires NR ds vs}
    (sh : OnShapesN mm ss ns) (same : SameForest ns hs)
    (phys : ∀ v, Fin (addressDimensions (.mk loc ss) v))
    (fb : ∀ v, Fin (addressDimensions (.mk loc ss) v))
    (u : Fin (productDimension (loc::ds)))
    (decode : canonicalDecode (.mk loc ss) phys = u) :
    WirePhysMatches (fun v => (phys v).val)
      (([],((canonicalCodec loc ds).decode u).1.val) ::
        wirePhysicalForest hs [] 0 ((canonicalCodec loc ds).decode u).2) := by
  let s := Shape.mk loc ss
  let tagged := ([],((canonicalCodec loc ds).decode u).1.val) ::
    wirePhysicalForest hs [] 0 ((canonicalCodec loc ds).decode u).2
  have hk : tagged.map Prod.fst = nodeAddresses s [] := by
    simp only [tagged,s,List.map_cons,nodeAddresses,physical_forest_keys,catalog_forest_matches same sh]
  have hvals : tagged.map Prod.snd = portValues (nodePorts s) (nodeToPorts s u) := by
    simp only [tagged,s,List.map_cons,nodePorts,nodeToPorts,portValues,physical_forest_values same sh]
  have hv : (nodeAddresses s []).map (fun v => (phys v).val) = tagged.map Prod.snd := by
    rw [hvals,← canonical_physical_values s fb u]
    apply List.map_congr_left
    intro v hv
    rw [← decode]
    exact congrArg Fin.val (encode_decode_physical s fb phys v hv).symm
  have hp := List.zip_of_prod hk hv.symm
  have hm : tagged = (nodeAddresses s []).map (fun v => (v,(phys v).val)) := by
    rw [hp]
    have h := List.zip_map' (f := id) (g := fun v => (phys v).val) (l := nodeAddresses s [])
    simpa only [List.map_id,id_eq] using h
  intro v j hj
  change (v,j) ∈ tagged at hj
  rw [hm] at hj
  obtain ⟨x,_,hx⟩ := List.mem_map.mp hj
  obtain ⟨rfl,he⟩ := Prod.mk.inj hx
  exact he

def safeDirectEnds (tree : AddressTree.Tree) (e : Address) : Address × Address :=
  if e ∈ tree.edges then directEnds e else ([],[])

theorem safe_direct_endpoint_membership (tree : AddressTree.Tree) (e : Address) :
    (safeDirectEnds tree e).1 ∈ tree.vertices ∧ (safeDirectEnds tree e).2 ∈ tree.vertices := by
  by_cases he : e ∈ tree.edges
  · rw [safeDirectEnds,if_pos he]
    have hv := (AddressTree.edge_mem.mp he).1
    exact ⟨tree.prefix_closed (List.dropLast_prefix e) hv,hv⟩
  · simp [safeDirectEnds,he,tree.root]

theorem registry_safe_direct_eq {d} (s : Shape d) (dim : Address → Nat)
    (C : ∀ v, Fin (addressDimensions s v) → (Address → Nat) → NR)
    (phys : ∀ v, Fin (addressDimensions s v)) :
    let tree := canonicalAddressTree s
    registryEntry wo 1 (safeDirectEnds tree) dim tree.vertices tree.edges (fun _ => 0) C phys =
      registryEntry wo 1 directEnds dim tree.vertices tree.edges (fun _ => 0) C phys := by
  intro tree
  unfold registryEntry
  apply sumNetwork_congr_off
  intro e he
  apply ArithmeticWire.localProduct_congr
  intro v _
  congr 1
  funext w
  by_cases hm : w ∈ tree.edges
  · simp [ArithmeticWire.incidentEnv,ArithmeticWire.incident,safeDirectEnds,hm]
  · simp [ArithmeticWire.incidentEnv,he w hm]

def uniformRegistry {d loc ds ws} (s : Shape d) (hs : Wires NR ds ws)
    (G : Fin loc → Coords ws → NR) :
    ∀ v, Fin (addressDimensions s v) → (Address → Nat) → NR :=
  fun v p e => staticLookup (staticRoot hs G) v p.val e

/-- One static ordinary registry, correct simultaneously for all physical inputs. -/
theorem uniform_registry_correct {loc ds ws vs}
    {ss : Shapes ds} {ns : Forest NR ds ws} {hs : Wires NR ds vs}
    (sh : OnShapesN mm ss ns) (same : SameForest ns hs)
    (pos : PositiveShape (.mk loc ss))
    (G : Fin loc → Coords vs → NR) :
    let s := Shape.mk loc ss
    let tree := canonicalAddressTree s
    let dim := catalogLookup (catalogForest hs [] 0)
    ∀ phys, registryEntry wo 1 (safeDirectEnds tree) dim tree.vertices tree.edges (fun _ => 0)
      (uniformRegistry s hs G) phys =
      let u := canonicalDecode s phys
      let z := (canonicalCodec loc ds).decode u
      act ao (evalForest ao hs) (G z.1) z.2 := by
  intro s tree dim phys
  let u := canonicalDecode s phys
  let z := (canonicalCodec loc ds).decode u
  have hkeys : (staticRoot hs G).map Prod.fst = tree.vertices := by
    rw [static_root_keys,forestSupport,catalog_forest_matches same sh [] 0]
    rfl
  have hedges : forestSupport hs [] 0 = tree.edges := catalog_is_edges same sh loc
  rw [registry_safe_direct_eq s]
  unfold registryEntry
  rw [← hedges]
  have hp : WirePhysMatches (fun v => (phys v).val)
      (([],z.1.val) :: wirePhysicalForest hs [] 0 z.2) :=
    physical_root_matches sh same phys (defaultPhysical s pos) u rfl
  have hReal := uniform_static_contract hs (catalog_forest_valid same [] 0) G z.1 z.2
    (fun v => (phys v).val) (fun _ => 0) hp
  have hEq : (fun e => localProduct wo 1
      (fun v => uniformRegistry s hs G v (phys v) (ArithmeticWire.incidentEnv directEnds v e))
      tree.vertices) = evalStatic (staticRoot hs G) (fun v => (phys v).val) := by
    funext e
    exact eval_static_registry s hs G phys e hkeys
  rw [hEq]
  exact hReal


end ArithmeticAssembly.Recursive.ModRouting
