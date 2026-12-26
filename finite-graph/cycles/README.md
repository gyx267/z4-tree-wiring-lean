# Exact separation threshold on a cycle with three terminals

AI-developed proof and formalization. This extends the [triangle comparison](../../triangle-gap/README.md)
to simple cycles, including triangle-free examples. No priority claim is made.
See [CycleThreshold.lean](CycleThreshold.lean), namespace `TriangleGap.Cycle`.

## Theorem

Take a cycle divided by three four-letter terminals A, B, C into internally
disjoint paths AB, AC, BC of positive integer edge counts i, j, k. Designate
a longest path as BC, so k ≥ i and k ≥ j. All internal sites have one physical
state and arbitrary two-index arrays. One positive integer bond width per
cycle edge is chosen independently. Cost is the product of **all** bond
widths, with a width-one bond available at unit product cost.

For every nonzero commutative ring with identity, the EPR triangle target
and four-letter diagonal target have the same three singleton ranks (4,4,4).
Their exact minimum products in this grouped path model are

```text
EPR        2^(i + j + min(k, i+j))
diagonal   4^(i + j).
```

Thus the gap for this pair occurs **exactly when k < i+j**. In that regime
no function of the three terminal ranks computes the exact optimum on this
fixed cycle. Equality for this pair outside that regime says nothing about
the existence of such a formula for other targets.

| Cycle | Path lengths | EPR | Diagonal |
|---|---|---:|---:|
| C3 | 1,1,1 | 8 | 16 |
| C4 | 1,1,2 | 16 | 16 |
| C5 | 1,2,2 | 32 | 64 |
| C6 | 2,2,2 | 64 | 256 |
| C6 | 1,2,3 | 64 | 64 |

The separate `balanced` theorem applies to **any** target over a commutative
semiring for which the existing grouped triangle predicate certifies optimum
d. Replacing each bond by a path of n positive-length steps (n bonds, n ≥ 1)
gives optimum d^n. It does not require a field or a rank hypothesis.

## Why these lower bounds are sharp

1. `Route` is an inductive certificate. One bond of width a transfers by
   the identity. Prepending a bond of width b and a local matrix X left
   multiplies the transfer by X and multiplies price by b. Thus the path
   may have arbitrary changing widths and local arrays. The endpoint sum in
   `value` contracts the three transfers with the terminal arrays.
2. `route_factor` factors a path transfer through a width s satisfying
   s^n ≤ path price. At each step choose the smaller of the previous factor
   width and the new width. No rank decomposition over a ring is required.
   `compress` absorbs the two factors of each path into the adjacent
   terminals by distributing and reordering finite sums. Consequently
   `reduce` gives a triangle with widths a,b,c and a^i b^j c^k no greater
   than the original price. `straight` and `extend_paths` supply the
   converse construction by identity matrices.
3. The triangle bounds give ac,bc ≥ 4 for both targets, abc ≥ 8 for EPR,
   and abc ≥ 16 for the diagonal. When k ≤ i+j, use

   ```text
   a^i b^j c^k = (abc)^(i+j-k) (ac)^(k-j) (bc)^(k-i).
   ```

   For EPR this gives 2^(i+j+k), attained by widths (2,2,2). When k ≥ i+j
   use (ac)^i (bc)^j c^(k-i-j) ≥ 4^(i+j). The star (4,4,1) realizes every
   four-letter target, so this bound is attained.
4. For the diagonal put m = min(i,j). Then

   ```text
   a^i b^j c^k = (abc)^m (ac)^(i-m) (bc)^(j-m) c^(k-max(i,j))
               ≥ 16^m 4^(i-m) 4^(j-m) = 4^(i+j).
   ```

   Again the star attains the bound. See `copy_best`, `epr_best`,
   `sharp_threshold` and `no_rank_formula`.

## Scope and replay

The formal model uses three matrix paths, with no internal branches, extra
chords, or additional physical inputs. It is a grouped model with unit edge
tariffs. The [general normalization](../README.md) treats raw parallel wires
and free loops separately. The [ordinary-wire bridge](../bridge/README.md)
now identifies that incidence API with this path API in Lean, including
the equality of attainable product costs. The [host theorem](../terminals/README.md)
instead allows arbitrary extra edges when the terminal triangle is present.

Use [the parent triangle setup](../../triangle-gap/README.md#lean-endpoints-and-replay)
and an unused output directory. From the repository root run

```bash
bash finite-graph/cycles/replay.sh "$LEAN_BIN" "$MATHLIB" /absolute/new-output-directory
```

The unchanged verification driver rechecks [nine pinned Lean sources](SHA256SUMS)
and prints the types and axioms of 16 endpoints. External dependencies are
cached. [Verification output](verification.txt) also includes
[bounded tests](check_small.py). The width search minimizes necessary
inequalities on widths 1–10, not over all tensor entries. The other tests
compare raw bond enumeration with matrix products and check explicit witnesses.
The unbounded statements follow from the Lean proofs.
