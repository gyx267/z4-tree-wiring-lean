import ArithmeticSubdivisionRoutedLower
namespace AddressTree.Subdivision
open AddressTree (Address simplePath)
open ArithmeticAssembly.Recursive
open ArithmeticWeightedTree (product total)
open ArithmeticWire (Residue4 residue4Ops registryEntry localProduct incidentEnv)
local notation "wo" => residue4Ops

def stretchEnds {W : Type} (D : Address → Nat) (ends : W → Address × Address) :
    W → Address × Address := fun w => (stretch D (ends w).1,stretch D (ends w).2)

theorem stretch_inj_iff (D : Address → Nat) (a b : Address) :
    stretch D a = stretch D b ↔ a = b := by
  constructor
  · intro h; simpa only [erase_stretch] using congrArg eraseZeros h
  · exact congrArg (stretch D)

theorem incident_stretch {W : Type} (D : Address → Nat) (ends : W → Address × Address)
    (v : Address) (env : W → Nat) :
    incidentEnv (stretchEnds D ends) (stretch D v) env = incidentEnv ends v env := by
  funext w
  simp [incidentEnv,ArithmeticWire.incident,stretchEnds,stretch_inj_iff]

/-- Inserted degree-two vertices have a singleton physical port and a
constant unit tensor if the attaining old wires are simply routed through
the subdivided path. Original vertices retain their ordinary local tensors. -/
def stretchCoefficients {W : Type} (D : Address → Nat) {dims : Address → Nat}
    (C : ∀ v, Fin (dims v) → (W → Nat) → Residue4) :
    ∀ v, Fin (extDims D dims v) → (W → Nat) → Residue4 :=
  fun v p env =>
    if h : stretch D (eraseZeros v) = v then
      C (eraseZeros v) (p.cast (by simp [extDims,h])) env
    else 1

theorem coefficient_value_eq {W : Type} {dims : Address → Nat}
    (C : ∀ v, Fin (dims v) → (W → Nat) → Residue4) {a b : Address}
    (eq : a = b) (i : Fin (dims a)) (j : Fin (dims b)) (h : i.val = j.val) (env : W→Nat) :
    C a i env = C b j env := by
  subst b
  exact congrArg (fun k => C a k env) (Fin.ext h)

theorem original_coefficient {W : Type} (D : Address → Nat) {dims : Address → Nat}
    (C : ∀ v, Fin (dims v) → (W → Nat) → Residue4) (x : ∀ v, Fin (extDims D dims v))
    (v : Address) (env : W → Nat) :
    stretchCoefficients D C (stretch D v) (x (stretch D v)) env =
      C v (pullOrig D dims x v) env := by
  unfold stretchCoefficients
  have he := erase_stretch D v
  rw [dif_pos (congrArg (stretch D) he)]
  exact coefficient_value_eq C he _ _ rfl env

theorem auxiliary_coefficient {W : Type} (D : Address → Nat) {dims : Address → Nat}
    (C : ∀ v, Fin (dims v) → (W → Nat) → Residue4) {e : Address} (ne : e ≠ [])
    (n : Nat) (hn : n < D e) (x : ∀ v, Fin (extDims D dims v)) (env : W → Nat) :
    stretchCoefficients D C (labelledSegment D e n) (x (labelledSegment D e n)) env = 1 := by
  unfold stretchCoefficients
  apply dif_neg
  intro h
  rw [erase_segment D ne,← terminal_segment D ne] at h
  exact (Nat.ne_of_lt hn) (segment_eq_index D h.symm)

theorem localProduct_units {A : Type} (xs : List A) :
    localProduct wo (1 : Residue4) (fun _ : A => 1) xs = 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => change 1 * localProduct wo 1 (fun _ : A => 1) xs = 1; rw [ih]; decide

theorem localProduct_flatMap {A B : Type} (f : B → Residue4) (g : A → List B) (xs : List A) :
    localProduct wo 1 f (xs.flatMap g) = localProduct wo 1 (fun a => localProduct wo 1 f (g a)) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.flatMap_cons,ArithmeticWire.localProduct_append z4CutProduct,ih]
    rfl

theorem segment_factor_product {W : Type} [DecidableEq W] (D : Address → Nat)
    {dims : Address → Nat} (C : ∀ v, Fin (dims v) → (W → Nat) → Residue4) (ends : W → Address × Address)
    (x : ∀ v, Fin (extDims D dims v)) {e : Address} (ne : e ≠ []) (env : W → Nat) :
    localProduct wo 1
      (fun v => stretchCoefficients D C v (x v) (incidentEnv (stretchEnds D ends) v env))
      (edgeSegments D e) =
    C e (pullOrig D dims x e) (incidentEnv ends e env) := by
  unfold edgeSegments
  rw [localProduct_map_exact,List.range_succ,ArithmeticWire.localProduct_append z4CutProduct]
  have hleft :
    localProduct wo 1
      (fun n => stretchCoefficients D C (labelledSegment D e n) (x (labelledSegment D e n))
        (incidentEnv (stretchEnds D ends) (labelledSegment D e n) env)) (List.range (D e)) = 1 := by
    calc
      _ = localProduct wo 1 (fun _ : Nat => 1) (List.range (D e)) := by
        apply ArithmeticWire.localProduct_congr
        intro n hn
        exact auxiliary_coefficient D C ne n (List.mem_range.mp hn) x _
      _ = _ := localProduct_units _
  rw [hleft,z4CutProduct.oneMul]
  change ArithmeticWire.residue4Ops.smul (stretchCoefficients D C (labelledSegment D e (D e)) (x (labelledSegment D e (D e)))
      (incidentEnv (stretchEnds D ends) (labelledSegment D e (D e)) env)) 1 = _
  rw [terminal_segment D ne,original_coefficient,incident_stretch,z4CutProduct.mulComm,z4CutProduct.oneMul]

theorem old_vertices_perm (T : AddressTree.Tree) : T.vertices.Perm ([]::T.edges) := by
  apply AddressTree.nodup_perm_of_mem T.nodup
  · refine List.nodup_cons.mpr ⟨fun h => (AddressTree.edge_mem.mp h).2 rfl,AddressTree.edges_nodup T⟩
  · intro e
    rw [List.mem_cons,AddressTree.edge_mem]
    constructor
    · intro h
      by_cases he : e = []
      · exact Or.inl he
      · exact Or.inr ⟨h,he⟩
    · rintro (rfl|h)
      · exact T.root
      · exact h.1

/-- Embed a single old ordinary registry into one ordinary registry of the
subdivided tree; auxiliary vertices carry unit factors and all physical
configurations are covered uniformly. -/
theorem ordinary_registry_stretched {W : Type} [DecidableEq W] (T : AddressTree.Tree)
    (D : Address → Nat) {dims : Address → Nat}
    (C : ∀ v, Fin (dims v) → (W → Nat) → Residue4) (ends : W → Address × Address)
    (wires : List W) (wdim : W → Nat) (env : W → Nat) (x : ∀ v, Fin (extDims D dims v)) :
    registryEntry wo 1 (stretchEnds D ends) wdim (subdividedTree T D).vertices wires env
      (stretchCoefficients D C) x =
    registryEntry wo 1 ends wdim T.vertices wires env C (pullOrig D dims x) := by
  unfold registryEntry
  apply ArithmeticWire.sumNetwork_congr
  intro b
  let f := fun v => stretchCoefficients D C v (x v) (incidentEnv (stretchEnds D ends) v b)
  let g := fun v => C v (pullOrig D dims x v) (incidentEnv ends v b)
  change localProduct wo 1 f ([] :: T.edges.flatMap (edgeSegments D)) = localProduct wo 1 g T.vertices
  rw [ArithmeticWire.localProduct_perm z4CutProduct g (old_vertices_perm T)]
  have hroot : f [] = g [] := by
    change f (stretch D []) = g []
    exact (original_coefficient D C x [] _).trans
      (congrArg (fun d => C [] (pullOrig D dims x []) d) (incident_stretch D ends [] b))
  simp only [localProduct,hroot,localProduct_flatMap]
  congr 1
  apply ArithmeticWire.localProduct_congr
  intro e he
  exact segment_factor_product D C ends x (AddressTree.edge_mem.mp he).2 b

theorem registered_distance_cost_stretched {W : Type} (T : AddressTree.Tree) (D : Address → Nat)
    (oldLen newLen : Address → Nat) (hsum : ∀ e ∈ T.edges, total newLen (edgeSegments D e) = oldLen e)
    (ends : W → Address × Address) (dim : W → Nat) (ws : List W)
    (hend : ∀ w, (ends w).1 ∈ T.vertices ∧ (ends w).2 ∈ T.vertices) :
    product (fun w => dim w ^ total newLen
      (simplePath (stretchEnds D ends w).1 (stretchEnds D ends w).2)) ws =
    product (fun w => dim w ^ total oldLen (simplePath (ends w).1 (ends w).2)) ws := by
  apply product_values
  intro w _
  exact congrArg (HPow.hPow (dim w))
    (original_distance_preserved T D oldLen newLen hsum (hend w).1 (hend w).2)

#print axioms ordinary_registry_stretched
#print axioms registered_distance_cost_stretched
end AddressTree.Subdivision
