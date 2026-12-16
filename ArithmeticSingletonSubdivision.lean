import ArithmeticUniformRoutedOptimum
namespace ArithmeticAssembly.Recursive
open ArithmeticWeightedTree (product total)
open ArithmeticWire (Residue4 HasSmallSpan columnOps residue4Ops)
local notation "wo" => residue4Ops

/-- Both inside and outside may have any finite number of added singleton
coordinates. The old full physical indexing is recovered in both slots,
and exact generator bounds are invariant. -/
theorem singleton_cut_rank_iff {I J U V : Type} [Subsingleton U] [Subsingleton V]
    (u : U) (v : V) (old : I → J → Residue4)
    (rows : List I) (padded : List (I × U)) (hr : ∀ i, i ∈ rows ↔ (i,u) ∈ padded) (k : Nat) :
    HasSmallSpan (columnOps wo) k (padded.map (fun (a : I × U) (b : J × V) => old a.1 b.1)) ↔
      HasSmallSpan (columnOps wo) k (rows.map old) := by
  have hm : ∀ r, r ∈ padded.map (fun (a : I × U) (b : J × V) => old a.1 b.1) ↔
      r ∈ ((rows.map old).map (fun g (b : J × V) => g b.1)) := by
    intro r
    constructor
    · intro h
      obtain ⟨⟨i,w⟩,hi,eq⟩ := List.mem_map.mp h
      have hwu : w = u := Subsingleton.elim _ _
      subst w
      exact List.mem_map.mpr ⟨old i,List.mem_map.mpr ⟨i,(hr i).mpr hi,rfl⟩,eq⟩
    · intro h
      obtain ⟨f,hf,e⟩ := List.mem_map.mp h
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hf
      exact List.mem_map.mpr ⟨(i,u),(hr i).mp hi,e⟩
  have he : ∀ j : J, (Prod.fst ((j,v) : J × V)) = j := fun _ => rfl
  exact (small_span_membership_iff (columnOps wo) _ _ hm k).trans
    (reindex_span_iff Prod.fst (fun j : J => (j,v)) he _ k)

def unitLegs : (n : Nat) → Coords (List.replicate n 1)
  | 0 => ()
  | n+1 => (0,unitLegs n)

instance unitLegs_subsingleton (n : Nat) : Subsingleton (Coords (List.replicate n 1)) where
  allEq x y := by
    induction n with
    | zero => cases x; cases y; rfl
    | succ n ih =>
      exact ArithmeticWire.pair_congr (Fin.ext ((Nat.lt_one_iff.mp x.1.isLt).trans
        (Nat.lt_one_iff.mp y.1.isLt).symm)) (ih x.2 y.2)

theorem finite_singleton_cut_rank_iff {I J : Type} (_u v : Nat)
    (old : I → J → Residue4) (rows : List I) (k : Nat) :
    HasSmallSpan (columnOps wo) k
      (rows.map (fun a (b : J × Coords (List.replicate v 1)) => old a b.1)) ↔
      HasSmallSpan (columnOps wo) k (rows.map old) := by
  let padded := rows.map (fun a => (a,unitLegs _u))
  have hl (i : I) : i ∈ rows ↔ (i,unitLegs _u) ∈ padded := by
    simp [padded]
  simpa only [padded,List.map_map,Function.comp_def] using
    singleton_cut_rank_iff (unitLegs _u) (unitLegs v) old rows padded hl k

theorem product_append_subdiv {A : Type} (f : A → Nat) (a b : List A) :
    product f (a++b) = product f a * product f b := by
  induction a with
  | nil => simp [product]
  | cons a as ih => simp [product,ih,Nat.mul_assoc]

theorem one_edge_cost_telescopes {A : Type} (edgeLength : A → Nat) (w : Nat) (segs : List A) :
    product (fun x => w ^ (edgeLength x)) segs = w ^ total edgeLength segs := by
  induction segs with
  | nil => rfl
  | cons a as ih =>
    simp only [product,total,ih,Nat.pow_add]

/-- The price of a direct network after splitting each edge is unchanged,
provided the new nonnegative integer edge lengths sum to the old length.
Positive widths are passed through each chain, including rank-zero width 1. -/
theorem subdivision_cost_telescopes {E S : Type}
    (rank : E → Nat) (segments : E → List S) (edgeLength : E → Nat) (subLength : S → Nat)
    (orig : S → E) (edges : List E)
    (coherent : ∀ e ∈ edges, ∀ s ∈ segments e, orig s = e)
    (lengths : ∀ e ∈ edges, total subLength (segments e) = edgeLength e) :
    product (fun s => (max 1 (rank (orig s))) ^ subLength s) (edges.flatMap segments) =
      product (fun e => (max 1 (rank e)) ^ edgeLength e) edges := by
  induction edges with
  | nil => rfl
  | cons e edges ih =>
    rw [List.flatMap_cons,product_append_subdiv,
      ih (fun x hx => coherent x (List.mem_cons_of_mem _ hx))
        (fun x hx => lengths x (List.mem_cons_of_mem _ hx))]
    change _ * _ = (max 1 (rank e)) ^ edgeLength e * _
    congr 1
    rw [product_values (segments e) _ (fun s => (max 1 (rank e)) ^ subLength s)
      (fun s hs => by rw [coherent e List.mem_cons_self s hs]),
      one_edge_cost_telescopes, lengths e List.mem_cons_self]

#print axioms singleton_cut_rank_iff
#print axioms subdivision_cost_telescopes
end ArithmeticAssembly.Recursive
