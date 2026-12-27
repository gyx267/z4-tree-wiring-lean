# Exact D4 metric formula: ordinary wiring and finite-graph bridge

AI-developed, with independent code and mathematical review. **This branch contains a conditional end-to-end Lean theorem, not an unconditional formalization of the full graph-theoretic classification.** The one explicitly stated structural graph premise remains separate. No priority or novelty claim is made.

## Metric objective

For a finite connected undirected incidence graph $N$ with three marked vertices $A,B,C$ (which may coincide) and nonnegative real edge rates $w$, write $d$ for its shortest-path distance. Set

$$
s_d(P,Q,W)=\min_U\{d(P,U)+d(Q,U)+d(W,U)\},
$$

$$
F_d(A,B,C)=\min_W(s_d(A,B,W)+s_d(A,C,W)+s_d(B,C,W)).
$$

The equivalent nine-distance placement formula and attainment are checked in Lean. Over a nonzero commutative ring, the intended exact ordinary-wire optimum is the minimum of $\sum_e w_e \log_2 D_e$ over positive integer dimensions giving the three-terminal four-letter copy tensor $D_4$.

## What is formalized

- `PlacementMetric`: independent finite minima, equality to the nine-distance placement objective, attainment.
- `PlacementBits`, `PlacementCode`: even-parity binary indicator code on overlapping supports, using at most two bits per edge. The local constraints and unique global wire-label assignment are checked over any commutative semiring. 
- `PlacementUpper`: actual ordinary `Net` tables of widths 1, 2, 4 achieve cost at most $F_d$ unconditionally for the hypotheses of connectedness and nonnegative weights. It uses the genuine shortest-path support construction in the weighted-metric modules.
- `LowerRounding`, `LowerPrice`: cut-product inequalities and simultaneous ternary-to-binary cost rounding by tight-cut uncrossing, with explicit coordinatewise product inequalities. This is a relaxation on arbitrary integer dimensions, not a claim that every product-cut feasible vector can realize (D_4).
- `PlacementLower`: cost of either of two spanning supports or three pair-supports with a common root is at least (F_d) when the certificate's edge multiplicities fit the capacity; this includes the explicit `touching_witness` operation.
- `LaneBridge`: expand each integer capacity to distinct parallel unit lanes; project supports and edge-use accounting back onto original edge identities; restrict any such graph to its terminal-bearing connected component and delete loops; transfer all unit cut constraints; restore the resulting graph witness. No additional graph assumption is concealed in these reductions.
- `CutRelaxationExact`: conditional equality of the actual ordinary-wire optimum, the bounded binary-lane cut minimum, and the arbitrary-integer product-cut minimum, with attainment at actual realizable widths ({1,2,4}).

## The sole remaining graph premise

`TriangleGap.Branch.Placement.ConnectedUnitWitness` is the following explicitly defined proposition in `LaneBridge.lean`:

```lean
∀ (M : Net) (a b : M.E → M.V),
  (∀ v e, M.G v e ↔ v = a e ∨ v = b e) →
  (∀ e, a e ≠ b e) → Connected M →
  Lower.UnitCuts a b M.pos (fun _ => 1) →
  Witness M (fun _ => 1)
```

Here `UnitCuts` requires every nontrivial terminal two-cut to cross at least two unit lanes and every three-terminal partition to cross at least four. `Witness` is either two simultaneous supports spanning all three marks, with per-edge use at most one, or three simultaneous rooted pair-supports using each edge at most once. The source uses the graph statement only as an ordinary theorem premise, never as an added axiom.

Given this premise, the public endpoints `exact_of_connected_witness` and `cut_relaxations_exact_of_connected_witness` establish the exact cost formula on actual ordinary tensor-contraction tables, including the existence of an actual minimum. They still retain the explicit premise above. No theorem silently assumes pointwise nonbinary feasibility.

The graph-theoretic proof of the premise is a separate research step; until it is incorporated as a checked Lean theorem, the full optimal-cost statement is conditional in Lean.

## Reproduction

From this branch, using Lean 4.19.0 and the pinned Mathlib checkout and dependencies:

```bash
bash finite-graph/metric-formula/replay.sh /absolute/path/to/lean /absolute/path/to/mathlib NEW_OUTPUT_DIR
```

The exact topological source list and SHA256 hashes are included in `module-paths.txt` and `SHA256SUMS`. Eighteen inherited main-branch source blobs and six shared butterfly/weighted-metric blobs were preserved byte-for-byte. Work's new source modules were copied to this branch; computationally irrelevant definitions in eight modules are explicitly marked `noncomputable` in release copies to prevent Lean compiler specialization symbols during the repository's existing strict replay, without changing their definitions or theorem statements.

The existing verifier screens source, recompiles all project .olean files in a fresh directory (warnings as errors, trust zero), replays kernel declarations with only the three standard Lean axioms, and prints public theorem signatures. See `verification.txt` for the observed result.
