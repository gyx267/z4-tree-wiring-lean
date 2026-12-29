# Decision procedure and larger checks

[Theorem and proof](TwoTrits.md) · [Implementation](classify.py) · [Independent tests](test_classify.py) · [Recorded results](solver-checks.txt)

This is an AI-developed reference implementation of the deletion test in §6. Use Python 3.10 or later. All code uses the standard library. From this directory run

~~~bash
python3 -B classify.py parity.json
python3 -B test_classify.py --all-labelings
~~~

## Input and interpretation

The input JSON has three properties. `n` is the number of vertices, numbered from 0. `marks` is a list of three distinct vertex numbers. `edges` is a list of triples `[u,v,D]` with positive integer dimension. The order is used to give every edge a stable zero-based index. Parallel edges, loops, unit dimensions and unmarked components are allowed. The procedure rejects more than two entries of dimension three, including any loops of that dimension.

For example the five-vertex obstruction can be specified as

~~~json
{"n":5,"marks":[0,1,2],"edges":[[0,3,2],[0,4,2],[3,4,2],[1,2,2],[3,1,3],[4,2,3]]}
~~~

Read the `by` field in the result.

| Value | Meaning |
|---|---|
| `two` or `three` | A failing cut. `cut` gives the color of each vertex. `product` is the literal product in the original dimensions. |
| `fold` | A negative certificate. The characters of `image` give the block for each vertex. Grouping all crossing dimensions gives exactly the original five-vertex obstruction. |
| `binary` | The capped baseline passes. The binary feasibility result supplies the fit. |
| `blocks` | The U,V,W assignment gives the critical partition, with U central. `center` lists its mark and its two trit ports. The central binary test passed. Each outer block provides two paths, x and y, and a branch to x. |

A step in any path is `[from, edge index, lane index, to]`. The two main paths run from the mark to the trit port. The branch runs from the bit port toward the first path. Empty paths indicate coincidence. An edge of dimension at least four has lane indices 0 and 1. Such edges can carry two bits by restricting to four labels. The implementation computes positive decisions, the relevant decomposition and outer routings. It uses the earlier binary theorem for general binary instances and the center. It does not synthesize arbitrary central tensor tables.

## Why deletion works

After discarding unit edges and loops, a binary lane is one edge in the auxiliary multigraph. Failure of the two-lane bound is equivalent to separation with no deletion or with a single lane deleted. Only a standalone lane can matter, since deleting one copy of a doubled edge leaves its twin.

Once this test passes, any three-block cut of fewer than four lanes uses exactly one between each pair of blocks. A doubled edge cannot occur there. Conversely, if deleting three standalone lanes separates the three marks, color each remaining component by its mark and assign an arbitrary color to every unmarked component. At most three lanes cross, so the same counting argument forces all three to cross. Every such triple is checked against the original product threshold, including triples found after the first product-feasible one. This prevents a locally useful partition from hiding a violation elsewhere. The procedure then examines one saved critical partition if needed. Running the same test inside U recovers the central obstruction or certifies its binary cuts. The outer routes use residual augmentation with cancellation.

## Independent checks

* All 3,756 six-vertex representatives were tested against literal partitions and the independent table or fold certificates. All 116,181 labeled critical cases were then checked against their orbit classifications with varying endpoint order and reversed edge lists on a deterministic subset. The latter run also checks the returned images, internal cuts and outer path incidences.
* The [nine-vertex example](parity.json) has a seven-vertex center whose three positions are 0, 3, 4. Inspecting all 512 complementary splits of its nine lanes finds no pair of disjoint spanning supports. For an explicit table construction let $x,y$ be the two bits of the letter and put $z=x\oplus y$. In file order put $x$ on the first three edges, $y$ on the next three, $z$ on the next three, then put the two ternary functions $s,t$ and the high bit $x$ on the final three edges. The checker joins the local indicator masks as sets of rows. The result for all 64 physical triples is the diagonal, with one witness per letter.
* The 15-vertex extension tests a genuine off-path branch, a width-seven carrier, a loop and a unit wire. An independently supplied set of masks contracts to the same 64 entries. Its global cuts were not brute-forced. An eight-vertex negative case has a subdivided interface and parallel edges. An additional path test requires cancelling an edge of the first path.
* A fixed seed generates 480 small multigraphs on three to eight vertices. Literal partitions give 217 binary successes, 260 two-cut failures and three further three-cut failures. The mixed cases are exercised by the dedicated examples and the six-point census. Five invalid inputs are rejected.

These checks exercise a Python decision procedure. They are separate from the [Lean endpoints](LeanScope.md).
