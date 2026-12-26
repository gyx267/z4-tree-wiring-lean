# One-point attachments and their limit

AI-developed formalization and tests. No claim of mathematical priority.
All theorem names below are in `TriangleGap.Attach` in
[Attachments.lean](Attachments.lean).

## What survives an attachment

Take any finite incidence network G with a designated old vertex r and
arbitrary old physical types. Add finitely many new vertices and edges.
Old edges keep exactly their old incidences. Each new edge may meet new
vertices, but the only old vertex **any** new edge can meet is r. New
vertices have physical type Unit. The added network may contain cycles
and disconnected parts. Its internal bond dimensions need not be one.

Over any commutative semiring, for every target T on the original inputs,
`budget_iff` says that T is realizable within budget p on G exactly when
its extension is realizable within p on the enlarged network.
`optimum_iff` identifies the two minimum predicates, without assuming
a minimum exists. We use positive integer wire dimensions, unit tariffs,
product cost and free private loops as in [FiniteWire](../FiniteWire.lean).

* `rep_iff` converts ordinary parallel wires and private loops to one
  grouped bond per edge at equal product cost, in both directions.
* `absorb_eval` sums the added labels, multiplying all new local factors
  into the root table. All other original factors are independent of
  these labels. Distributivity gives the same coefficients. The product
  of new dimensions is at least one, so `remove` gives cost **at most**
  the starting price. This step need not preserve individual prices.
* `pad_eval` and `insert` extend a realization at unchanged cost by
  assigning dimension one to every new edge and factor one at new sites.

## Three terminals on a decorated cycle

`cycle_rep` converts the dependent physical input into the three terminal
arguments. `decorated_cycle` transports the [ordinary cycle optimum](../bridge/README.md)
to the enlarged graph. The attachment may meet a terminal or an internal
vertex. The result can be applied repeatedly for separate one-point additions.

For positive path lengths m, n, l in bonds, with l longest, over any
nonzero commutative ring with identity, `decorated_threshold` gives

| Target | Three terminal singleton ranks | Minimum product |
| --- | --- | --- |
| EPR | (4,4,4) | $2^{m+n+\min(l,m+n)}$ |
| Diagonal copy | (4,4,4) | $4^{m+n}$ |

The first minimum is strictly smaller exactly when $l<m+n$. The theorem
uses i, j, k internal sites, so the lengths are i+1, j+1, k+1. The ranks
refer to the target's terminal cuts. No claim about arbitrary new cut
capacities, arbitrary tariffs, or a universal optimum formula is needed.

## Why two contacts can change feasibility

Start with two isolated binary terminals. Even allowing private loops,
all realizable coefficient tables factor as a(x)b(y), so the products
of the diagonal and off-diagonal entries must agree. The binary identity
table violates that equality over every nontrivial commutative semiring
(`TwoPoint.impossible`). Add one Unit site between the two terminals.
Two width-two bonds and equality constraints at all three sites realize
the identity at product cost four (`TwoPoint.possible`). This witnesses
feasibility and makes no minimality claim for four. The example rules out
simply dropping the common-root hypothesis.

## Reproduction

Use the [bridge setup](../bridge/README.md#reproduction), then from the
repository root with a fresh output directory run

```bash
bash finite-graph/attachments/replay.sh "$LEAN_BIN" "$MATHLIB" /absolute/new-output-directory
```

The [recorded output](verification.txt) covers [14 pinned modules](SHA256SUMS)
including the bridge, kernel replay, and individual axiom reports.
The [independent check](check_small.py) covers all 64 subsets of the six
candidate edges on an old triangle and a second triangle sharing its root,
three root choices and four residue rings. It samples one set of tables
per case and compares all 6,144 physical entries. Separately, it exhausts
the 16 isolated binary table pairs over the two-element field and verifies
the two-contact witness.
