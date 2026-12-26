# Ordinary wires on the three-site triangle

This AI-developed Lean extension closes the normalization step described in
the [grouped example](../README.md). It uses the original `TriangleGap.contract`,
flattenings, and `ProductOptimum` directly. The grouping argument was already
described in that example. No mathematical priority or human peer review is
claimed. See the parent README for related literature.

## What the theorem says

Use exactly three sites with four physical labels each. An ordinary layout
has a finite list of wires (positions indexed by `Fin n`). Each position has
a positive integer dimension and one of six unordered endpoint tags AB, AC,
BC, AA, BB, CC. Repeated positions with the same data are separate wires.
A private loop label is summed once at its own site. If a loop is drawn with
two ports, its local array is used on their diagonal. Each site sees only
incident labels. The same three local arrays serve all 64 physical entries.

For each distinct pair, multiply its wire dimensions, using 1 for an empty
pair. Call these three widths a, b, c. For **every fixed layout**, the set
of tensors it realizes equals the set realized by the grouped triangle of
widths a, b, c. This holds over a commutative semiring. The product of all
nonloop dimensions is exactly abc. With unit distances between sites and
free loops, the sum of natural logs is exactly log(abc).

| Target over a nonzero commutative ring with identity | Singleton ranks | Minimum ordinary product | Minimum log cost |
|---|---|---:|---:|
| Pair equality (EPR) | (4,4,4) | 8 | log 8 |
| Four-label copy | (4,4,4) | 16 | log 16 |

Consequently the three singleton ranks cannot determine minimum product even
when arbitrary finite parallel wires and private loops are permitted on these
sites. No auxiliary sites, general graph optimization, hyperedges, asymptotic
limits or approximate representations are modeled. The log statement uses
the natural logarithm. This extension is separate from the tree cost theorem.

## Proof map

All names below are in [TriangleGap.Ordinary](TriangleOrdinary.lean).

1. `restrictAll` and `six` split a single global label assignment bijectively
   into six tuples. `port_card` and `code` give each tuple an index of the
   correct size. The same equivalence is used at both ends of each pair.
2. `normalize` reindexes the full sum, then distributes the three private
   sums into the site factors. `cut_ranks` checks all three actual matrix ranks
   by equality of tensors over a commutative ring.
3. `lift_arrays` reverses the construction on the given layout. Use just the
   all-zero label tuple for each private loop bundle and put zero elsewhere.
   This avoids division by the number of loop assignments, which may vanish
   in the coefficient ring. `fixed_layout` states the two-way result.
4. `cost_eq` and `logCost_eq` start from costs indexed by individual positions.
   `attainable` equates entire attainable product sets with positive grouped
   widths, including for the zero tensor. A three-wire list suffices for the
   reverse inclusion.
5. `transfer`, `opt_iff`, `log_transfer`, `separation` and `no_rank_formula`
   connect the preceding facts to the original sharp bounds.

**Zero-target caveat.** The original `ProductOptimum` requires positive
attaining widths but allows zero-width competitors in its lower-bound clause.
An empty summation realizes zero with product 0. The ordinary positive-width
minimum for zero is 1, and `zero_exception` proves that the original predicate
fails at 1. The predicate equivalence `opt_iff` therefore assumes a nonzero
target. This issue does not affect either tensor in the table.

## Reproduce

Follow the [parent dependency setup](../README.md#lean-endpoints-and-replay)
for Lean 4.19.0 and Mathlib v4.19.0. Also cache the real logarithm module in
that same Mathlib checkout. From the repository root run

```bash
(cd "$MATHLIB" && lake exe cache get Mathlib.Analysis.SpecialFunctions.Log.Basic)
bash triangle-gap/ordinary/replay.sh "$LEAN_BIN" "$MATHLIB" /absolute/new-output-directory
```

The output path must not exist. Python 3.9+ suffices for the separate
[finite checks](check_small.py). The script runs the unmodified parent
checker with [nine pinned source hashes](SHA256SUMS), warnings as errors,
kernel replay and 16 theorem/axiom queries. Prebuilt external dependencies
are used. This is replay by Lean's own kernel. See [the recorded run](verification.txt).

The finite check exhausts one scalar entry over F₂ for every ordered layout
of at most three width-two wires with at most 12 local table bits. It also
samples full tensors with nine wires over four residue rings, including loops
and mixed radices, and checks a deliberately inconsistent endpoint permutation.
These checks compare contractions and products. Optimality follows from the
Lean proofs, not an enumeration of all competitors.
