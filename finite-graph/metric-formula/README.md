# Exact D4 metric formula: unconditional Lean theorem

AI-developed, with independent mathematical review and source audit. No claim of priority or novelty is made.

## Result

For a finite connected ordinary undirected incidence graph $N$ with three marked vertices $A,B,C$ (which may coincide), arbitrary nonnegative real rates $w_e$, and coefficients in any nonzero commutative ring, put $d$ for the shortest-path metric with these rates (a pseudometric if some rates vanish). Define

$$
s_d(P,Q,W)=\min_U [d(P,U)+d(Q,U)+d(W,U)],
$$

$$
F_d(A,B,C)=\min_W[s_d(A,B,W)+s_d(A,C,W)+s_d(B,C,W)].
$$

The exact ordinary one-shot D4 log cost, over all positive integer edge dimensions $D_e$ of genuine local wiring tensors, is $F_d(A,B,C)$. A minimizer exists with every $D_e\in\{1,2,4\}$. Both the bounded integer binary-lane cut program and the integer product-cut relaxation attain the same optimal value. The metric formula is equivalent to a nine-distance placement minimum; in ordinary graphs $s_d$ is the three-terminal Steiner tree minimum. The formula gives a polynomial-time algorithm by computing all-pairs shortest paths and the three independent median minima for each possible $W$.

This is an exact result about the three-terminal four-letter copy tensor, not arbitrary tensors or hypergraphs. The public weighted cost theorem assumes graph connectedness; repeated terminal marks, parallel edges and loops are permitted. The underlying unit-witness theorem does not require the connectedness hypothesis.

## Formal endpoints

All names are in `TriangleGap.Branch.Placement`:

- `weighted_D4_exact` is an actual ordinary-wire optimum and attained-width statement (not an inequality for idealized witnesses).
- `weighted_D4_cut_relaxations_exact` supplies an integer lane vector $k_e\in\{0,1,2\}$ with `UnitCuts`, a genuine fit at $D_e=2^{k_e}$, cost equal to the metric formula, and optimality against every arbitrary integer `ProductCuts` vector.
- `lower_productCuts` gives an unconditional lower bound for every integer product-cut feasible dimension vector.
- `unit_witness` proves the structural witness from unit cuts on all finite ordinary graphs, with no hidden graph or coding premise.

The separate public endpoint `fits_no3_iff` proves pointwise feasibility iff the product cuts for every finite ordinary incidence graph and any integer dimensions omitting 3 (including 1, 2 and all dimensions at least 4). The endpoint `fits_binary_iff` states the equivalent unit-cut criterion for power-of-two dimensions with exponents at most 2. These fixed-width results permit disconnected graphs, loops, parallel edges and repeated marks. Sufficiency even holds over commutative semirings; the iff statements use nonzero commutative rings for the necessary rank bounds.

Pointwise feasibility for arbitrary fixed mixed dimension-3 vectors is **not** implied by the cost equality. In particular the separate trit obstruction research is compatible with this result. Continuous relaxation, asymptotic cost, arbitrary tensors and general hypergraphs are not claimed here.

## How the gap was closed

The earlier conditional branch `c7cf52f66f971eb3b7d736a15334664e7789d760` established the full upper bound, binary price rounding and lower bound from a structural witness. Its sole missing premise was `ConnectedUnitWitness`, now proved rather than assumed. All 33 earlier sources are unchanged.

- `EdgeFlow`: directed edge-disjoint path theorem from cut bounds. Starting at zero signed integral flow, two residual augmentations construct a unit edge-capacitated signed flow; directed reachability gives a saturated separating cut if augmentation is impossible. Positive-flow path extraction and subtraction produce two edge-disjoint trails, without invoking a graph Menger axiom.
- `PairTrails`: two disjoint terminal spanning supports, or three edge-disjoint supports connecting the three terminal pairs. First take two A-B trails. Two C-to-their-vertex-set trails either attach to different A-B trails or split one into disjoint pieces, producing the pair supports. This works even for repeated marks; no block decomposition or simple common cycle is assumed.
- `AnchorFlow`: signed-flow augmentation between arbitrary source/target anchor sets, retaining the original trail endpoint divergence. The result either yields two disjoint trails with original and new endpoint pairing, or a one-edge separating cut. It allows shared vertices and does not require the original trail's interior to avoid anchors.
- `StructuralWitness`: apply anchored augmentation on each pair support together with all unused edges. If augmented paths connect crosswise, add the two remaining pair supports to obtain disjoint spanning supports. Otherwise either split the two paths at a shared vertex or use an unused connector and the other path to obtain the touching witness. If none of the three arcs augments, three one-edge cuts glue consistently into a three-terminal coloring with at most three crossing edges. The gluing uses monochromatic unused-edge components and shared-terminal anchor colors, without a graph planarity or interval-order assumption. The three-cut lower bound rules this out.
- `ExactD4`: instantiates the now-proved structural theorem in the earlier ordinary incidence, lane expansion and price machinery. The final weighted and cut relaxation endpoints contain no structural premise.
- `FixedWidths`: realizes any witness by the local binary indicator code, including the dual-span case with two full bit supports, and proves ordinary-wire zero padding preserves the contraction. The no-trit rounding lemma then supplies exact fixed-width sufficiency.

Previously checked modules include the local even-parity indicator construction (genuine tensor tables), exact finite minima, necessary cut inequalities over nonzero commutative rings, simultaneous tight-cut rounding for arbitrary integer dimensions, witness pricing, and the loop/component restoration machinery.

## Reproduction

From the branch use Lean 4.19.0 and the pinned Mathlib checkout and dependencies:

```bash
bash finite-graph/metric-formula/replay.sh /absolute/path/to/lean /absolute/path/to/mathlib NEW_OUTPUT_DIR
```

The exact topological source list and SHA256 hashes are provided in `module-paths.txt` and `SHA256SUMS`. See `verification.txt` for the observed fresh-source check.
