# Finite-graph wire normalization

AI-developed Lean 4.19.0 formalization. This is a representation theorem.
It does not compute the optimum of an arbitrary graph, assert a cut formula,
or claim mathematical priority. It generalizes the grouping step of the
[three-site example](../triangle-gap/ordinary/README.md).

## The model

Take a finite vertex set V and a finite set E of allowed unordered distinct
pairs, using one ID per pair. Set `inc v e` to membership of v in e. The Lean
proof takes this incidence predicate as input and never needs a special
number of endpoints. A finite set W indexes ordinary wires (for lists, use
positions). Each w has positive integer dimension d(w) and one tag:

- `inl e` for a shared wire on edge e,
- `inr v` for a private loop at v.

A loop is one shared index on the two ports at v, so only the diagonal of
a two-port factor is used. Each vertex reads its own physical letter,
the tuples of its incident wires and its private loop tuple. A single
assignment to all positions is summed with the product of these local
factors. The coefficient system is any commutative semiring.

## Result and proof

In [FiniteWire.lean](FiniteWire.lean), namespace `WireGraph`, set
D(e) equal to the product of the widths tagged by e, with empty product 1.
For every layout, the realizable tensors agree exactly with those of one
bond of dimension D(e) per edge and no loops (`fixed_layout`).

* `splitAll` bijects the original assignment with edge tuples and private
  tuples. `bundle_card` justifies indexing each edge tuple by Fin D(e).
  `normalize` uses the same code at every incidence and distributes the
  independent loop sums into local factors. It proves equality as functions
  of all physical letters. `cut_rank` specializes this to rank equality over
  commutative rings, for any row/column assembly of physical assignments.
* `lift_arrays` realizes any grouped factors on the original layout. Select
  the zero assignment of each private tuple and set all others to zero.
  Positivity ensures this is possible. No division is needed.
* `product_eq` identifies the nonloop product with the product of the D(e).
  `log_eq` gives, simultaneously for every real edge tariff w,

  ```text
  sum over nonloop i of w(edge i) log d(i) = sum over e of w(e) log D(e).
  ```

  These equalities use **free loops** and one common tariff on each bundle.
  For example, removing a charged private loop of width two drops its cost
  by log 2 at unit price. Different tariffs on parallel wires likewise need
  separate IDs or retained tariff data.
* `attainable` equates the sets of triples (tensor, product, entire weighted
  cost function) across all finite layouts and all positive grouped widths.
  The reverse inclusion uses one wire per edge. This transfers optima
  whenever they exist. It makes no existence claim for negative tariffs.

Empty and disconnected finite graphs are allowed. A graph with a new
auxiliary vertex has a different incidence problem. Grouping alone
does not remove such vertices. For a separate result about three terminals
with arbitrarily many scalar auxiliary sites see [terminal hosts](terminals/README.md).

The [cycle threshold result](cycles/README.md) handles grouped paths when
the terminal triangle is subdivided, and includes triangle-free cycles.

The [loop tariff theorem](loop-cost/README.md) distinguishes preservation
of every individual price (zero loop tariffs) from preservation of feasibility
at every budget for all edge tariffs and targets (nonnegative loop tariffs).

The [ordinary-wire cycle bridge](bridge/README.md)
identifies the incidence and path models for every attainable cost, including
parallel wires, empty bundles and free private loops. The same sharp threshold
therefore holds for ordinary wires on the cycle.

The [one-point attachment theorem](attachments/README.md) preserves every budget and minimum on any finite base network when the added sites have singleton physical inputs and all new edges together meet at most one old vertex. This extends the cycle formulas to such attachments. A verified two-contact example changes feasibility.

## Three-terminal distances and branches

The [branch and routing results](branches/README.md) give the EPR minimum
$2^P$ for the sum $P$ of the three pairwise graph distances, with unit
tariffs and free loops. A matching median route gives the same minimum
for any tensor with three singleton ranks four. On a connected unicyclic
graph the copy minimum is $4^s$ for the smallest number $s$ of edges
connecting the terminals. The gap is strict precisely for three distinct
cycle projections with the longest arc shorter than the other two together.
The linked note distinguishes Lean proofs for explicit witnesses from
the graph arguments constructing them.

## Reproduce

Use the [pinned Lean and Mathlib setup](../triangle-gap/README.md#lean-endpoints-and-replay).
With Bash, Git, Python 3.9+ and the indicated absolute paths, from repository root:

```bash
(cd "$MATHLIB" && lake exe cache get Mathlib.Analysis.SpecialFunctions.Log.Basic Mathlib.Data.Matrix.Rank Mathlib.Data.Fintype.BigOperators)
bash finite-graph/replay.sh "$LEAN_BIN" "$MATHLIB" /absolute/new-output-directory
```

The output directory must not exist. The unmodified checker from triangle-gap
builds this single independent [pinned source](SHA256SUMS) with warnings as
errors, then replays its declarations through Lean's kernel and prints types
and axioms for ten theorems. External dependencies are cached.
[Recorded output](verification.txt) includes the [finite checks](check_small.py).
They exhaust scalar binary tables on 0–4 vertices with up to two dimension-two
wires, including loops, and sample larger mixed-radix layouts. The numerical
log check uses tolerance. The Lean equality is exact.
