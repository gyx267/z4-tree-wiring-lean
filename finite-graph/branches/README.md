# Three terminals on branches, and an EPR distance formula

AI-developed proofs, verification and exposition. No claim of priority.
All new Lean names are in `TriangleGap.Branch`. The connected-graph
corollaries below use elementary graph arguments in addition to the Lean
theorems. The formalization boundary is listed at the end.

## Results

Use a finite connected undirected graph, unit edge tariffs, positive
integer dimensions, arbitrary ordinary parallel wires on its edges and
free private loops. The price is the product of non-loop wire dimensions.
Three physical letters A, B, C each range over four symbols. Other sites
have singleton physical state. Coefficients belong to a nonzero commutative
ring with identity. Write

$$
P=d(A,B)+d(A,C)+d(B,C)
$$

for the sum of unweighted shortest-path distances. The EPR target checks
three independent shared bits, one for each terminal pair. The copy
target is the indicator that all three letters coincide.

* Every tensor with the three singleton flattening ranks equal to four
  costs at least $2^P$.
* **EPR has minimum product $2^P$ on every such graph.** Shortest paths
  may overlap, including at a third terminal.
* If the three terminals have a common metric median, i.e. a vertex
  lying on some shortest path for each pair, **every** such full-rank
  target has minimum product $2^P$. This includes all trees.
* On a unicyclic graph, the copy minimum is $4^s$, where $s$ is the
  minimum number of edges in a connected subgraph spanning the terminals.
  The classification below specifies exactly when the two targets differ.

These statements concern the displayed cost, ranks and tensors. They do
not determine all tensor optima on arbitrary graphs. In particular the
copy formula is not asserted on general graphs.

## Why the perimeter is a lower bound

[Certificates.lean](Certificates.lean) proves `cut_bound`. Across a vertex
partition separating one terminal from the other two, fix the labels on
the crossing edges. Sum the remaining labels independently on each side.
The resulting flattening factors through a space indexed by crossing
labels, so the product of their widths is at least four. This also works
for a superset of crossing edges. Packing edge-disjoint cuts gives
`packing`. [PairRoutes.lean](PairRoutes.lean) proves `double_pack`:
if each edge occurs at most twice among $h$ cuts (repetitions allowed),
then $4^h$ is at most the square of the price, hence the price is at
least $2^h$.

[Distance.lean](Distance.lean) constructs exactly $P$ cuts. With $i,j,k$
the three distinct terminal indices, put

$$
R_i=d(i,j)+d(i,k)-d(j,k).
$$

These nonnegative integers sum to $P$ and satisfy $R_i+R_j=2d(i,j)$.
For each integer $0\le t<R_i$, take the boundary of

$$
A_{i,t}=\{x:2d(i,x)+t<R_i\}.
$$

Only terminal $i$ is inside. For a fixed center an edge crosses at most
two consecutive levels, by the unit distance bound along an edge.
If an edge crosses cuts from two different centers, the triangle
inequality through its two inside endpoints forces both levels to be
zero. A vertex cannot be inside balls from two distinct centers, and an
ordinary edge has at most two endpoints. Thus three different centers
cannot use the same edge. This proves `at_most_two` and `perimeter_bound`.
Counting levels with multiplicity handles odd perimeters without rounding.

## Matching upper bounds

For EPR, send the relevant bit along a shortest path for each pair.
Each endpoint tests its own bit and every internal site requires equality
of the two adjacent labels. For prescribed physical inputs there is one
consistent assignment if the bits match, none otherwise. One route with
$m$ edges costs $2^m$. Take the product of the three tests and pack
labels on shared edges by Cartesian product. The price is $2^P$.
The formal results are `signal`, `lane_real`, `multiply`, `epr_routes`
and `distance_exact`. A `Lane` is supplied by listing the edges of a
simple path from its source, using `Fed.start` on the first edge and
`Fed.next` thereafter. A zero-length path uses the local equality test.

For a median vertex, choose three shortest paths from it to the terminals.
Two paths cannot meet again away from the median: the shared vertex would
give a shorter route between their terminals. Therefore their union is
a tripod with $P/2$ edges. Carry each four-symbol letter to the center,
which evaluates the target. This gives a `Route`, with one color per arm,
and price $4^{P/2}=2^P$ by `median_exact`. A terminal at the median
needs no wire. More generally, `matched` applies whenever the number of
edges in a route equals the size of a disjoint cut packing.

## Complete connected unicyclic classification (graph argument)

Delete the cycle edges. Each resulting tree has a unique vertex on the
cycle. Call it the projection of each terminal in that tree. Write $b$
for the number of bridges whose deletion separates the terminals into
two nonempty groups. In particular a shared stem is counted once when
it separates the terminals, and zero times otherwise.

| Distinct projections | EPR minimum | Copy minimum |
| --- | --- | --- |
| One | $4^b$ | $4^b$ |
| Two, shorter arc length $d$ | $4^{b+d}$ | $4^{b+d}$ |
| Three, consecutive arc lengths $m,n,\ell$ with $\ell$ longest | $4^b 2^{m+n+\min(\ell,m+n)}$ | $4^{b+m+n}$ |

Each separating bridge contributes two to $P$ because it separates
exactly two pairs. No other bridge contributes. With one projection,
the tree median works and the entire cycle can be ignored. With two
projections, suppose A and B project to the same vertex $u$. Take the
median of A, B and $u$ in their tree. It lies on the A to B path and on
both paths to $u$. Continue to C using either shortest arc to the other
projection. This gives a common metric median and $P=2(b+d)$, even when
the two branches share a long stem. Both claims follow from the median
result.

With three projections, retain the three terminal paths and the cycle.
Every discarded component contacts the retained graph at just one vertex
and has no physical input. Apply the [attachment theorem](../attachments/README.md)
successively to discard or restore them. The three retained branches are
edge-disjoint. The ordinary [cycle formula](../bridge/README.md) applies
at their roots, and each added branch edge multiplies both minima by four.
Indeed [Branches.lean](Branches.lean) proves a general pendant move:
on any finite base network, move one of the three letters to a fresh
leaf at its current vertex. A width-four equality wire realizes the move.
Conversely, group all parallel wires and contract the leaf into its parent.
The new edge has grouped width at least four by the singleton flattening,
and the remaining price is feasible on the original network. This proves
`step`, `paths` and `branched_threshold`, with zero lengths allowed for
the branches. The key list grows from right to left. Repeating a key
lengthens its arm. The move leaves any other letters at the original site.

A minimum connecting subgraph uses all $b$ separating bridges. It also
needs zero, $d$, or $m+n$ cycle edges in the three rows, respectively.
In the last case one can omit the longest arc, and any spanning tree of
the three projected vertices on the cycle can omit at most one whole gap
after pruning. This proves the stated copy formula. The gap is **strict
exactly when there are three distinct projections and**
$\ell<m+n$. At equality either route around the cycle between the
longest arc's endpoints has the same length.

Example: take a triangle and put one terminal one edge beyond each
corner. Then $b=3$, $P=9$, and the minima are 512 and 1024. In contrast,
attach a fork to a triangle via a single stem edge, with A and B one
edge beyond the fork and C at another corner. There are three separating
bridges, not four. Here $d=1$ and both minima are 256.

## Scope of verification

* The Lean model `Net` records finite incidence and three locations.
  `Box` assigns a letter only where the corresponding terminal resides.
  `Real` uses ordinary layouts from [FiniteWire](../FiniteWire.lean),
  via `Attach.Rep`. The theorem `form` gives the grouped characterization.
  All three terminals may in principle coincide. Untouched sites have a
  function type on the empty index set and hence just one physical state.
* The Lean statements prove the branch operation, its iteration, the
  cycle application, tripods, the cut and routing certificates, the
  construction of all ball cuts, and the two tightness implications.
  `Geometry` accepts a symmetric integer pseudometric satisfying the
  triangle inequality, unit edge bound and at most two incident vertices
  per edge. `distance_exact` requires three supplied lanes whose total
  size matches the perimeter. `median_exact` requires an explicit route
  with twice its size equal to the perimeter. All cut construction and
  load bounds in these last two theorems are internal to the proofs.
* The passage from a connected simple graph to shortest-path witnesses,
  the projection case split for an arbitrary unicyclic graph, and
  relabeling a pruned graph as the canonical construction are mathematical
  arguments above. There is no Lean routine taking an arbitrary SimpleGraph
  and automatically extracting these witnesses.
* Theorem 8.8 of Ye and Lim, [Tensor Network Ranks](https://www.stat.uchicago.edu/~lekheng/work/tnr.pdf#page=25)
  ([arXiv](https://arxiv.org/abs/1801.02662)), already identifies tree
  network ranks by edge flattenings in its setting. The tree calculation
  is consistent with this prior result. The present verification of
  positive widths over commutative rings uses rank lower bounds and
  explicit equality wires. It does not assume the tree characterization
  extends unchanged to cycles. No systematic priority search is claimed.

## Reproduction and independent tests

Follow the [dependency setup](../bridge/README.md#reproduction), with
Python 3.10+ for the separate test script. Run from the repository root
with an unused output directory.

```bash
bash finite-graph/branches/replay.sh "$LEAN_BIN" "$MATHLIB" /absolute/new-output-directory
python3 finite-graph/branches/check_small.py
```

The unchanged [verifier](../../triangle-gap/replay.py) rebuilds the
[18 pinned modules](SHA256SUMS) with Lean 4.19.0, treats warnings as
errors, replays declarations at trust zero and prints statements and
axioms for 28 selected endpoints. See [verification.txt](verification.txt).

[check_small.py](check_small.py) uses only the Python standard library.
The finite checks in the log are separate from the proofs.

* It enumerates every connected labeled simple graph on three through
  five vertices, plus all connected labeled simple unicyclic graphs on
  six vertices, testing every unordered triple of distinct terminals.
  Across 4,430 graphs and 80,636 triples it compares the perimeter to
  the minimum binary logarithm of product cost under **cut constraints**
  by exhaustive edge allocations. Testing widths 1, 2 and 4 suffices
  for this relaxation: a 3 can be replaced by 2 because every cut with
  a 3 needs another factor of at least 2, and larger widths can be
  capped at 4. No rounding is applied to actual tensor realizations.
* It checks the ball cuts, and on unicyclic graphs also finds the minimum
  connecting subgraph by enumerating edge subsets. It detects 7,320
  shared-stem triples. These checks test the combinatorics. A cut-only
  search cannot certify the stronger copy lower bound in the strict case.
* It contracts sampled pendant tables entry by entry over four residue
  rings (10,240 comparisons). Independently it enumerates packed edge
  labels in the EPR construction for every connected labeled simple graph
  on three or four vertices (9,984 coefficients, including 115 terminal
  triples with overlapping paths in the chosen routes).
