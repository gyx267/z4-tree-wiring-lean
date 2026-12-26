# Exact ordinary-wire copy-tensor costs on the butterfly

AI-developed mathematical proofs and implementation; no claim of priority. The butterfly is a classical network-coding graph, and the weighted graph in this example is a known Steiner integrality-gap construction. The same seven-vertex/nine-edge construction and the numerical Steiner/BCR gap 8 versus 7.5 appear in Filipecki and Van Vyve, [*Stronger Path-based Extended Formulation for the Steiner Tree Problem*](https://arpi.unipi.it/retrieve/744b91ac-f443-4f42-bc5a-266876362309/Steiner%20tree%20problem_manuscript.pdf), Fig. 2(b) and Table 1. Another discussion of the classical gap is [*New Geometry-Inspired Relaxations and Algorithms for the Metric Steiner Tree Problem*](https://www.cs.dartmouth.edu/~deepc/PUBS/CDV-full.pdf), Fig. 1. We claim only the displayed tensor-cost results and the verified formalization, not discovery of the graph or coding strategy. Priority of the arbitrary-width, arbitrary-real-tariff tensor theorem remains unestablished.

## Exact theorem

Use seven vertices `A,B,C,U,V,W,X` and nine edges, indexed as

```
AU AV BU CV BX CX UW VW WX
```

There are three four-letter physical terminals `A,B,C`; other vertices have singleton physical state. The tensor `diagonal R` is the indicator of equality of all three letters (D4). Work over any nontrivial commutative ring, with ordinary positive integer wire widths, free self-loops, and arbitrary nonnegative real edge tariffs `w`. The price is `logCost / log(2)` in the existing ordinary-wire model.

The theorem `TriangleGap.Butterfly.Core.all_weights_steiner` proves

```
OptCost net (diagonal R) w (min (∑ e, w e) (2 * steinerPrice w))
```

`steinerPrice_exact` proves that `steinerPrice w` is exactly the attained minimum tariff of a terminal-spanning edge subset in the original graph. No generic-graph optimum is asserted. Both attainment and the lower bound are formalized in the ordinary wire model, not just a continuous LP.

The all-width-two binary butterfly realizes D4: two bits are copied and their parity is passed through the central edge; the forced legal edge labels are unique for any equal physical triple, and absent otherwise. A width-four tree realizes D4 using the established routing construction.

As a corollary, if the six outer edges have tariff `a≥0` and the three radial edges tariff `b≥0`, the tree-weight minimum is `min(4a, 3a+2b)` (the seventeen explicit minimal trees have outer/radial counts `(4,0)`, `(3,2)`, `(4,2)` or `(3,3)`). The optimum is `min(6a+3b, 8a)`. This is strictly better than the tree construction exactly when `0<b<2a/3`.

## Unit-tariff counterexample

Subdivide the six outer edges once. The resulting simple connected graph has 13 vertices, 15 edges and three distinct terminals. `TriangleGap.Butterfly.UnitGraph.strict` formally verifies that its minimum terminal-spanning tree has eight edges, but the minimum ordinary dimension product for the same D4 tensor is `32768 = 2^15`, strictly below `4^8 = 65536`. `not_universal` refutes the universal Steiner-product formula for ordinary wires. The exact lower bound uses six 3-region partitions and three 2-region cuts, each edge covered twice.

## All-weight lower certificate

The core graph has 21 listed two-part terminal separators and 27 three-part separators. Each is given an explicit vertex coloring in `CutRoutes.lean`, checked by the kernel and connected to the existing tensor cut and triangle-product lower bounds. These force the log-width vector to meet sum bounds 2 and 4 respectively. The homogenized cone in ten dimensions consists of nonnegative coordinates and these 48 inequalities.

`cone/generate.py` constructs finite, integer, exact certificates. Every positive/negative pair is checked by a positive-denominator integer identity expressing it as a nonnegative combination of retained rays; every old nonnegative ray is retained; every pair is accounted for. Neither correctness of the generator nor correctness of adjacency pruning is assumed. The generator produces 2,911 pair identities (2,747 involving a nontrivial greedy decomposition; 11,261 reductions), and the final 27 rays are the nine coordinate rays at homogeneous height zero, the all-ones ray, and twice each of 17 tree indicators at height one. `ConeDual` proves an inductive dual-multiplier lower bound over real weights; `ConePart0` through `ConePart7` prove the complete 48-stage chain and final ray certificate. `ConeBound.lower` combines these facts. All finite certificates use kernel `decide`, not `native_decide`.

`SteinerWeight.lean` also proves, using a separate nine-Boolean coverage certificate, that every terminal-spanning edge set contains one of the seventeen listed tree subsets, and all seventeen admit actual routes. This establishes the geometric meaning of the minimum for arbitrary nonnegative real tariffs, including zeros.

`MetricLower.lean` provides a separate verified lower bound for the weighted three-terminal perimeter for a pseudometric satisfying the edge-length inequalities. It does not assert a general graph D4 optimum.

## Reproduction

With the locked Lean 4.19.0 and Mathlib v4.19.0, run from the repository:

```bash
bash finite-graph/butterfly/replay.sh /absolute/bin/lean /absolute/mathlib NEW_OUTPUT_DIR
```

The replay driver checks exact source hashes, dependency revisions, rejects project axioms/`sorry`/`native_decide`, rebuilds each module in isolation, replays declarations against the Lean kernel, and prints selected public theorem signatures and transitive axioms. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

To regenerate the finite certificates independently, run `python3 finite-graph/cone/generate.py NEW_DIRECTORY` and compare the eight generated `ConePart*.lean` files to those committed. All eight match byte-for-byte in the checked run.
