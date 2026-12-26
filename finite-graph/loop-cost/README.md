# When must private loops be free?

AI-developed Lean extension of [finite-graph normalization](../README.md).
No mathematical priority claim. [LoopBoundary.lean](LoopBoundary.lean)
uses the same layout, coefficient sum and grouped factors as FiniteWire.

Let the cost of a wire of dimension d be its tariff times the natural log
of d. Each ordinary shared wire on e has tariff w(e). Each private loop at
v now has tariff u(v). The grouped price omits loops.

| Comparison | Exact condition |
|---|---|
| One fixed layout, assuming u ≥ 0 | Each loop has zero tariff or width one |
| Every layout, for a fixed w | All loop tariffs are zero |
| Same feasibility below every real budget, for all w and targets, over all layouts | All loop tariffs are nonnegative |

The third row compares the existence of a realization priced **at most**
the budget. It does not demand that each particular realization keep its
individual price. Consequently the two optimization problems have identical
infima and, if a minimum exists, identical minima under nonnegative u.
The formal statement is budget equivalence. No existence assumption or
positivity on shared tariffs is needed.

## Proof

* `decompose` isolates the sum of private-loop charges. Under nonnegative
  loop tariffs its summands are nonnegative, so equality is termwise
  (`fixed_price_iff`).
* A single width-two loop at v costs u(v) log 2. Every grouped edge has
  width one. This tests the necessity in `universal_price` even for signed
  tariffs. Opposite charges can of course cancel in one specific layout.
* `budget_iff` uses normalization for the forward implication when dropping
  loops saves money. For the reverse implication, use the exact original
  tensor on one ordinary wire per edge with no private loops. Conversely,
  if some loop has negative tariff, take all shared tariffs zero. The
  width-two example realizes a tensor at a strictly negative budget, while
  every grouped price is zero. This proves necessity for the stated universal
  comparison. It need not fail at every fixed shared tariff or budget.

## Verification

Follow the [finite-graph setup](../README.md#reproduce) and run from
the repository root with a new output directory:

```bash
bash finite-graph/loop-cost/replay.sh "$LEAN_BIN" "$MATHLIB" /absolute/new-output-directory
```

The unmodified checker rebuilds [both pinned modules](SHA256SUMS) and
replays them in Lean 4.19.0. The [log](verification.txt) also includes
[exact integer checks](check_small.py) for powers of two, in units of log 2.
The bounded tests check price arithmetic and explicit negative witnesses.
The Lean theorem quantifies over arbitrary finite layouts and physical letters.
