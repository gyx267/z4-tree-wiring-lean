# Three terminals in a larger finite host graph

This AI-developed result extends the [ordinary triangle](../../triangle-gap/ordinary/README.md)
by allowing auxiliary sites. It does not assert priority. See
[TerminalHost.lean](TerminalHost.lean), namespace `TriangleGap.Terminals`.

## Statement

Fix any finite undirected host graph with three designated terminals A, B, C,
each with four physical letters. All other vertices have a single physical
state. Wires may run on allowed edges with arbitrary positive integer widths
and multiplicities. A loop is always allowed and free. The price is the product
of widths over **all actual nonloop wires**, including auxiliary-to-auxiliary
wires. Its natural log is the unit-tariff sum of log widths.

For any target over a commutative semiring, every host realization yields
a direct three-site realization with no greater price (`lower`). This direction
does not require a triangle in the host. If AB, AC and BC are allowed,
feasibility at every product budget agrees in both directions (`within_iff`),
as do exact optimality predicates (`optimum_iff`), including for zero.

In particular, over every nonzero commutative ring with identity, the EPR and
four-label copy tensors have terminal ranks (4,4,4) and exact minimum prices
8 and 16, respectively. Their minimum natural-log prices are log 8 and log 16.
The same fixed graph supports both examples. See `separation` and
`no_rank_formula`. Extra cycles, chords and paths among auxiliary vertices
are allowed. These are statements about the three terminal flattenings.

## Why the reduction is valid

Encode every vertex other than B and C by an option: none is A and some h
is an auxiliary. Tag each wire by its endpoint pair after collapsing all
auxiliaries into A. Its original endpoint(s) in that cluster are retained in
p and q. This covers every unordered pair: AB and AC use p, AA uses both
p and q, and BC, BB and CC require neither. `ends` reconstructs the actual
endpoints for the adjacency and cost checks. Distinct positions are distinct
wires. `Respects` enforces locality within the cluster and the types of the
B and C factors restrict them to their incident ports.

Multiply A's factor by the product of all auxiliary factors on the same
assignment. This leaves the full coefficient sum unchanged (`collapse_tensor`).
Every internal wire becomes a private loop and every external wire keeps its
dimension. Hence price can only decrease (`collapse_price`). Conversely,
if the host contains the terminal triangle, set all auxiliary factors to
one and use just the original three sites. This preserves price exactly.
The argument invokes the previous ordinary-wire theorem directly. It uses
a dedicated endpoint encoding, not a machine-checked identification with
the incidence API of [FiniteWire.lean](../FiniteWire.lean).

## Limits and verification

The upper argument requires the actual three terminal edges. It is not an
argument for a triangle minor. Extra physical letters at auxiliary sites
and arbitrary weighted relocation are outside this theorem. For example,
moving a width-two wire from a tariff-one edge to a tariff-two edge can
increase its weighted cost. The [finite-graph normalization](../README.md)
does allow varying tariffs across edges because it never moves endpoints.

Follow the [ordinary dependency setup](../../triangle-gap/ordinary/README.md#reproduce)
then, from the repository root, use a fresh output path:

```bash
bash finite-graph/terminals/replay.sh "$LEAN_BIN" "$MATHLIB" /absolute/new-output-directory
```

The original replay checker rebuilds the [ten pinned sources](SHA256SUMS),
replays the logical declarations and prints the types and axioms of twelve
endpoints. [Recorded output](verification.txt) includes the [finite checks](check_small.py).
The latter enumerate prices for ordered lists of up to three width-two wires
on 3–6 sites and compare full terminal tensors before and after contraction
in random examples. Lean proves the optimality statements.
