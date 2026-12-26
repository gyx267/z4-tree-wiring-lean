# Ordinary wires on a three-terminal cycle

This AI-developed Lean bridge connects [FiniteWire](../FiniteWire.lean)
and the [three-path result](../cycles/README.md) in both directions. No
mathematical priority claim. All names below are in `TriangleGap.Bridge`.

## Main statements

* `exact_bridge` equates **the full set of attainable product costs** for
  each target, over any commutative semiring. It does not merely transfer
  one selected optimum. In the incidence model the nonnegative integers
  i,j,k count **internal sites**. The path model uses i+1,j+1,k+1 bonds.
* `best_iff` identifies the minimum predicates. `balanced_raw` transports a
  certified grouped triangle optimum d to d^n for n bonds on each path.
* `raw_threshold` uses actual positive bond counts m,n,l with l longest.
  Over any nonzero commutative ring with identity, ordinary EPR and copy
  have terminal singleton ranks (4,4,4). Their minimum products are
  2^(m+n+min(l,m+n)) and 4^(m+n). The gap holds exactly when l < m+n.
  `no_raw_rank_formula` rules out a function of those ranks on that fixed
  ordinary cycle when the inequality is strict.
* `unit_log` identifies the unit-tariff sum of log widths with the natural
  logarithm of product cost. Loops are private and free. The product formula
  is not asserted for arbitrary tariffs.

## How the models match

1. [PathTransfer](PathTransfer.lean) sums assignments of a path with both
   terminal bond labels held fixed. A one-bond path gives the identity.
   Prepending one bond left multiplies the transfer by the new internal
   matrix. `compress_route` yields a route certificate. `expand_route`
   eliminates any such certificate into concrete widths and internal arrays
   with the very same transfer, endpoints, length and price.
2. [PathExpansion](PathExpansion.lean) expands the six endpoint sums of
   the old model into one sum per full path assignment. This also treats
   one-bond paths, where both endpoints must read the very same label.
3. [CycleBridge](CycleBridge.lean) gives the literal incidence relation
   of the cycle. Each vertex reads two distinct adjacent edge coordinates.
   The first three vertices A,B,C have physical type Fin 4 and the remaining
   ones have type Unit. `input_eta` proves that testing x,y,z exhausts all
   physical inputs. `loc_tab` and `tab_loc` identify arbitrary dependent
   grouped factors with two-port arrays, without a locality assumption.
   `assemble_eval` and `price_split` match contraction and product cost.
4. `ordinary_grouped` uses the existing finite-graph normalization and its
   inverse. Arbitrarily many positive-width wires can share each allowed
   edge, including none, and every vertex can have private loops. No chords,
   branches or extra physical inputs are included in this base cycle.
   All tensor entries are preserved; in particular every flattening of the
   same physical tensor is unchanged. The rank obstruction uses the three
   designated terminal flattenings, not the entire list of internal bond sizes.

## Reproduction

Follow [the triangle dependency setup](../../triangle-gap/README.md#lean-endpoints-and-replay).
In the same Mathlib checkout also cache the finite-graph imports. From the
repository root use an unused output path:

```bash
(cd "$MATHLIB" && lake exe cache get Mathlib.Analysis.SpecialFunctions.Log.Basic)
bash finite-graph/bridge/replay.sh "$LEAN_BIN" "$MATHLIB" /absolute/new-output-directory
```

The existing verifier replays [13 pinned modules](SHA256SUMS) with Lean
4.19.0, then inspects 24 theorems. [Recorded output](verification.txt)
includes [independent finite checks](check_small.py). The checks compare a
direct sum over positions with separately packed labels, local loop sums
and matrix multiplication for every physical entry of each sample. They
cover every ordered length triple in {1,2,3} cubed over four residue rings
with empty, parallel, simple and mixed layouts. These are sampled arrays,
not exhaustive checks over all coefficients.
