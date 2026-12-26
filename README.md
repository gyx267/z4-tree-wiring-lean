# Exact Z/4 wire-network optimum on rationally weighted subdivisions

**AI disclosure.** AI agents developed the mathematical argument, wrote the
Lean formalization, and performed the independent review and clean rebuild.
This is not a claim of human peer review, publication priority, or a solution
to general arithmetic tensor geometry.


## All positive moduli and real edge lengths

[Working paper: Exact Routing Cost for Tensor Networks on Subdivided Trees over Finite Residue Rings](paper/finite-tree-wiring.md)
contains a self-contained mathematical proof and relates it to the Lean development.

The [independently replayed Lean development](all-moduli-real/REPRODUCE.md)
proves the exact wire-cost minimum over Z/m for every positive integer m.
For each fixed finite subdivision **D**, one exact realizing registry is
optimal for every nonnegative real assignment of segment lengths. Rival
wire endpoints must be vertices of that same refined tree, including
inserted vertices. The result does not cover off-tree endpoints or claim
one registry works across all subdivisions.

The replay rebuilt 66 project modules with warnings treated as errors using
Lean 4.19.0 and pinned mathlib. This AI-developed extension is a scoped
formalization, not a claim to priority. See its [mathematical context and
attribution](all-moduli-real/REPRODUCE.md#mathematical-context) for Huang's
*Arithmetic Tensor Fields* (Theorems 3.3 and 3.7), Ye–Lim's tree-rank work,
and *Arithmetic Tensor Geometry*.

## Finite-graph normalization

The [finite-graph theorem](finite-graph/README.md) groups parallel wires
and sums out private loops on arbitrary finite graphs. It preserves the
tensor, cut ranks, nonloop width product and edge-weighted log costs with
free loops. The [loop tariff result](finite-graph/loop-cost/README.md)
proves that nonnegative private charges suffice for equivalence at every
budget, while preserving every layout's price requires free loops.
This representation equivalence does not give a general optimum.

## Separate three-site triangle example

The [independently replayed triangle example](triangle-gap/README.md) shows
that two tensors with the same three cut ranks (4, 4, 4) have exact minimum
width products 8 and 16. The Lean result holds over nonzero commutative
rings with identity. The [ordinary-wire extension](triangle-gap/ordinary/README.md)
proves the same optima for arbitrary finite lists of positive-width wires on
these three sites, including free private loops. It also checks the natural-log
costs and the zero-target caveat. The [terminal-host theorem](finite-graph/terminals/README.md)
transfers the same minima to every finite host containing the three terminal
edges, even with arbitrary scalar auxiliary sites and unit tariffs. This result
is separate from the finite-tree theorem and makes no priority claim.

## Three terminals on a simple cycle

The [cycle threshold theorem](finite-graph/cycles/README.md) solves the
grouped three-path model for the same pair of targets. If the terminal
path lengths are i,j,k bonds with k longest, the exact minimum products
are 2^(i+j+min(k,i+j)) and 4^(i+j). The gap holds exactly for k < i+j.
On a hexagon with evenly spaced terminals the products are 64 and 256.
All internal vertices have a single physical state. No extra chords or
branches are assumed in this cycle model.

The [ordinary-wire cycle bridge](finite-graph/bridge/README.md)
identifies the incidence and path models for every attainable cost, including
parallel wires, empty bundles and free private loops. The same sharp threshold
therefore holds for ordinary wires on the cycle.

The [one-point attachment theorem](finite-graph/attachments/README.md) preserves every budget and minimum on any finite base network when the added sites have singleton physical inputs and all new edges together meet at most one old vertex. This extends the cycle formulas to such attachments. A verified two-contact example changes feasibility.

## Three-terminal distances and branches

The [branch and routing results](finite-graph/branches/README.md) give the EPR minimum
$2^P$ for the sum $P$ of the three pairwise graph distances, with unit
tariffs and free loops. A matching median route gives the same minimum
for any tensor with three singleton ranks four. On a connected unicyclic
graph the copy minimum is $4^s$ for the smallest number $s$ of edges
connecting the terminals. The gap is strict precisely for three distinct
cycle projections with the longest arc shorter than the other two together.
The linked note distinguishes Lean proofs for explicit witnesses from
the graph arguments constructing them.

## Extension to prime-power moduli

The [independently replayed prime-power extension](prime-power/REPLAY.md)
proves exact attainment and optimality for every prime-power modulus and
every nonnegative rational assignment of segment lengths to a fixed
finite on-tree subdivision. It does not assert arbitrary moduli or extend
this prime-power result to real lengths. It uses only Lean 4.19.0 core/Std.

## Extension to real edge lengths

The [independently replayed real-length extension](real-lengths/REPLAY.md)
proves exact optimality for arbitrary nonnegative real edge lengths
using actual natural logarithms. For each fixed finite subdivision, a single
registry is optimal simultaneously for all length assignments and admissible
competitors. The extension uses pinned mathlib in addition to Lean 4.19.0.
The original rational result below remains core/Std-only.

## Original rational-length theorem

Lean 4.19.0, core/Std only. The endpoint is
`AddressTree.Subdivision.z4_uniform_rational_subdivision_optimum`
in `ArithmeticRationalSubdivision.lean`.

For each finite numbered rooted tree with positive physical dimensions
and each tensor over Z/4, choose a finite subdivision of each original
edge and assign arbitrary nonnegative rational lengths to the pieces.
The length of each original edge is derived as the sum of its pieces.
The original tensor extends to the refined vertex set by giving inserted
vertices singleton physical ports. One ordinary registry on stretched
original direct wires attains the exact cost, and every competing
ordinary local-factor registry realizing that tensor on the same refined
tree costs at least as much. Competitor wire ends may be at any original
or inserted vertex; wire lists are finite and duplicate-free with
positive dimensions. The competitor topology is otherwise unrestricted.

The comparison is an exact product of natural powers after clearing a
positive common denominator. The very same attaining registry works
under every equivalent fraction representation and every positive
common clearing scale. Both the original-edge rank product and the
refined-edge product agree with its cost. Per original edge the rank is
the exact minimal number of generators of the cut-row span.
`scaled_original_subdivision_sum` verifies that the recomputed original
lengths are scaled versions of the same rational sums.
`joint_scaled_subdivision_sum` verifies compatibility when original
fractions are supplied independently and equal those sums.

The theorem does not formalize real logarithms, arbitrary real lengths,
competitor sites off the compared tree, general moduli, or asymptotic
claims. It applies to each finite specified rational-weight subdivision;
it does not impose a bound on the number of inserted sites.

Replay:
```sh
sha256sum -c SHA256SUMS
LEAN_BIN=/path/to/lean-4.19.0/bin/lean bash check.sh
```
The checker builds in a fresh temporary olean directory, with warnings
as errors. The independently audited integer subdivision bundle is
carried byte-for-byte unchanged. The rational scaling module is copied
unchanged from the separately audited rational uniform optimum bundle.


## Background

- [Arithmetic Tensor Geometry](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex)
- [Oseledets, Tensor-Train Decomposition](https://doi.org/10.1137/090752286)
- [Grasedyck and Hackbusch, An Introduction to Hierarchical (H-) Rank and TT-Rank of Tensors with Examples](https://doi.org/10.2478/cmam-2011-0016)

The public README adds attribution and scope notes. The 46 Lean source
modules, toolchain pin, and replay script are unchanged from the independently
checked bundle (archive SHA-256:
`59857f37f8e39c7d4efff2b5e41c4d273afcf0676debd7d384505a25b82667c8`).
The endpoint's axiom check reports only `propext`, `Classical.choice`, and
`Quot.sound`.
