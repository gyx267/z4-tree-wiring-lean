# Exact unrestricted weighted D4 price: a shortest-path formula

AI-developed mathematical proof and executable construction. **No priority claim.** This is an extension of [the complete binary cut characterization](README.md). It treats unrestricted positive-integer edge dimensions, including width three, in the three-terminal one-shot ordinary tensor model. The theorem is established by a **written mathematical proof**; the full graph result is not yet a Lean theorem. The arithmetic layer has separate checked Lean endpoints, and the executable verifier constructs actual 0/1 tensors rather than only comparing numerical optima.

## The complete cost theorem

Let G be a finite undirected multigraph, with three marked positions A,B,C (possibly coincident), nonnegative real edge tariffs w_e, and coefficient ring R any nonzero commutative unital ring. Edges are ordinary wires, permitted arbitrary positive integer dimensions D_e. Self-loops can be set to width one. The target tensor D4 has three physical four-letter factors and is the indicator of equality. Its weighted dimension product is

    C = product_e D_e^{w_e},

and write L = log2 C = sum_e w_e log2 D_e. Assume the distinct terminal sites lie in one connected component; otherwise the target cannot be realized.

Use the shortest-path pseudometric d of G with these tariffs (all available graph edges, even if their eventual width is one). Let

    s(i,j,k) = min_v [d(i,v)+d(j,v)+d(k,v)].

This is the minimum weight of a connected subgraph spanning i,j,k, including if some marks coincide. The exact unrestricted ordinary-wire optimum is

    L* = min_W [s(A,B,W) + s(A,C,W) + s(B,C,W)].

Equivalently,

    L* = min_{U,V,W,X}
        [d(A,U)+d(A,V)+d(U,B)+d(V,C)
         +d(X,B)+d(X,C)+d(U,W)+d(V,W)+d(W,X)].

The auxiliary vertices range over the terminal component, with arbitrary coincidences. This is the shortest-path embedding cost of the classical nine-edge butterfly network, allowing path overlaps and role identifications. Fixing W makes the U,V,X minimizations independent and gives the first formula.

The same optimum is exactly the following finite integer cut optimization:

    minimize    sum_e w_e k_e
    subject to  k_e in {0,1,2}
                sum_{e crosses any terminal-separating two-cut} k_e >= 2
                sum_{e crosses any three-terminal partition} k_e >= 4.

Thus an optimum always exists with actual widths in {1,2,4}, **even though arbitrary fixed vectors containing dimension three are not classified by the binary theorem**. The unrestricted cost theorem does NOT claim that a product-cut-feasible width vector is itself realizable at those fixed widths, nor that the continuous relaxation of the integer program is exact. Zero rates, parallel edges, repeated terminals and path overlaps are allowed.

The formula gives a polynomial-time exact arithmetic algorithm: compute shortest-path distances on the terminal component, then for every W scan the vertex set once for each of its three medians. The post-distance search takes O(n²) arithmetic operations, not O(n⁴); Floyd-Warshall gives O(n³) including distance computation. With nonnegative rational tariffs this is a polynomial-time bit-complexity algorithm as well. Exact real tariffs are understood in the ordinary real-arithmetic comparison model. An explicit optimal width vector and local indicator witness can be obtained constructively below. This theorem concerns the D4 copy tensor only, not arbitrary tensors.

## 1. Necessary product cuts and binary characterization

By the residue-field rank and three-region contraction bounds, a realization at any positive integer widths D_e requires

    product across every separating two-cut >= 4,
    product across every three-terminal partition >= 16.

The general-width three-partition lower bound is the already Lean-checked TriangleGap.Branch.partition_bound, [Partitions.lean at fa84851](https://github.com/gyx267/z4-tree-wiring-lean/blob/fa84851ecafc58ae43c33393424cab1c8fd97d7f/finite-graph/butterfly/Partitions.lean). All uses of arbitrary-width lower bounds below are precisely these statements. For binary widths, the necessity also has the elementary triangle-slice proof in README.md.

The binary theorem in README.md shows that unit lines satisfy the two/three cut inequalities **if and only if** one-shot D4 is realizable. Its sufficient construction is stronger than a decision: it constructs either two terminal-spanning trees, or, after articulation reduction, a butterfly witness in a central three-anchor piece joined to the original terminals by two disjoint bit lanes along each of the arm pieces. Every edge of the witness is used as one binary line, the logical labels are forced uniquely, and only Boolean local 0/1 predicates are needed. We use this structured construction both for rounding and for the metric lower bound.

## 2. Unrestricted widths can be rounded without raising the optimal cost

We first prove a stronger rounding statement entirely about a given positive-integer dimension vector satisfying the two/three product cut bounds. It does not assume the vector already realizes D4.

**Rounding theorem.** There exist two {1,2,4}-valued vectors D^(0),D^(1), each realizable for D4, such that for every original edge

    D^(0)_e D^(1)_e <= D_e².

Consequently, for *any* nonnegative tariffs, at least one of the two realizable vectors has weighted log cost no greater than the original vector. The two vectors may coincide.

### 2.1 Preliminary lanes and articulation reduction

Initially replace width one by no line, widths two or three by one binary line, and every width at least four by two parallel binary lines. Call the resulting multigraph H. An original edge of width at least four keeps its two lanes parallel between the original endpoints. The two-cut product bound forces every terminal-separating two-cut of H to have at least two lines: a cut with zero lanes has product one; a cut with exactly one lane crosses only one original width-two-or-three edge of product smaller than four (other crossing widths are one). Thus there is a single connected component containing all terminals.

If the three-partition line bound already holds, both vectors are simply the rounded widths (1,2,4), and the binary theorem applies. Otherwise proceed as follows.

Recursively split at articulation vertices of H, exactly as Section 4 of README.md, keeping each component of H-v augmented with v. Parallel lanes of an original edge always lie in the same piece because they have the same endpoints; dimension-one edges may connect arbitrary pieces of H but never change a product cut. Every local terminal-separating product cut/partition needed in an active piece inherits the original product bound: assign all other pieces the color of v, and interpret an anchor at v as a real terminal at v or outside the piece represented by v. There are at most three distinct marked positions in any active piece. If every real mark lies in the same piece, restrict to it. Otherwise, a piece with one real mark other than v has two anchors, and at most one piece with two real marks other than v can have three anchors. Other pieces can be ignored or retain baseline rounded widths. Two-anchor pieces can already transport two bits by Menger, because of their rounded two-cut bound. A one-anchor piece needs no transport. Any three-anchor piece is reduced again until it has no articulation. This recursion terminates by strictly decreasing vertex count.

It suffices to construct the two plans in each active piece and join both plans at all articulation anchors. Edges of distinct pieces are disjoint, and local realization composes by equality of the shared four-letter anchor value (uniquely determined given equal real physical inputs). As in the binary proof, the terminal port constraints determine their common value, so fusing can use indicators. Edgewise bounds are preserved under joining. There is therefore only one possible unresolved central case: a 2-vertex-connected rounded piece with three distinct anchors and an original dimension vector inherited from G, meeting all required product cuts.

### 2.2 The only rounded obstruction

Every three-partition in such a central piece crosses at least three binary lines by its three two-cut inequalities. If it crosses exactly three, each region's boundary has two lines, so there is one line between each pair of regions.

If there is no common simple cycle of the three marked sites, the 2-fan/theta argument of README.md supplies two edge-disjoint spanning trees. These force at least four lines on every three-partition. Thus a rounded piece with a bad partition (three lines, not four) has a simple common terminal cycle. Fix any such cycle C0 and its three terminal arcs.

Every bad partition must cross exactly one binary edge on each of those three arcs (each joins different terminal colors), and no off-cycle edge. Thus all the components of H-E(C0) must be monochromatic. The easy butterfly and two-tree cases of README.md cannot occur: they would themselves realize D4 and exclude any bad partition. Hence a component with attachments on two adjacent open arcs is forced to their common terminal's color; a component containing a terminal touches only its incident arcs and is forced to that terminal; a single-arc component without a terminal is free to choose one of that arc's endpoint colors. This is exactly the safe case of the binary common-cycle proof.

For each arc, let its *permissible* unit edges be those whose unique crossing from one terminal color to the other can be chosen such that all components meeting that arc have consistent local colors and all forced A/B-type components lie on the correct sides. This condition depends only on that arc and attached components, as in README Section 5.1 (or the allowed gaps of Section 6). A bad partition supplies at least one permissible edge per arc. Conversely, any choice of one permissible edge on each arc gives a whole-graph bad partition, because the choices combine on the forced two-arc components with their common color, while each single-arc free component has only one local choice. Thus the bad partitions' crossing sets are the Cartesian product of the three nonempty permissible edge sets. No connectedness assumption on the color classes is needed for this argument.

Any permissible unit edge has original width two or three: if it were one lane of an original width at least four, its parallel twin would cross the exact same partition automatically. That would contradict the fact that permissible edges can be combined into a partition with precisely three crossing lines, one per region pair.

Let the smallest original dimension among the permissible edges on each arc be m_AB,m_AC,m_BC. Each belongs to {2,3}. Choose an edge attaining each minimum and combine them into one bad partition. Its original product is exactly m_AB m_AC m_BC: all other original crossing widths are one, since every edge of original dimension at least two has a rounded lane. The original product bound is at least 16. Since 2*2*3=12<16, at least two of the three minima equal three. In each of those two arcs, **every permissible crossing edge is an original width-three edge.**

### 2.3 Two plans hit every bad cut

Choose two different trit-only permissible arc sets S and T. The sets of original edges are disjoint: the cycle's three arcs use different binary edge IDs and each permissible edge has original width three, hence one lane only. Produce the first plan by upgrading every original edge in S to width four; produce the second by instead upgrading every edge in T to width four. All other edges retain baseline rounded width (1,2,4); in particular all other trits are lowered to two.

In either plan, each old bad three-partition crosses a permissible edge on the selected arc, now equipped with a second binary line. Hence all old bad three-partitions have at least four crossings, while all formerly good ones remain good since no baseline lane was removed. Every two-cut still has at least two lines. The binary theorem constructs D4 in each plan. Join plans from pieces as in Section 2.1.

For every original trit edge, either both plans give width two, or one gives width two and the other width four (never both upgrades). Thus the product of its two new dimensions is at most 8, while its original squared dimension is 9. For other edges both plans give no more than the original width. This proves the coordinatewise rounding inequality (unused pieces or loops can be lowered further). With logarithms and w_e>=0, the average of the two plan costs is no greater than the original cost. Choosing the cheaper plan proves the desired unrestricted rounding.

This theorem is about optimization, not about using the original trit label sets to realize D4 at a fixed vector. Lowering **some** dimensions and upgrading disjoint alternatives is essential; it is not an assertion that all trits can simply be rounded down.

## 3. Exact integer optimization and attainment

Every realizing arbitrary-width vector meets the product cut lower bounds, so Section 2 replaces it by a {1,2,4} realizing vector of no greater cost. Conversely every {1,2,4} realization is an admissible unrestricted realization. The restricted feasible vectors correspond exactly to the displayed integer program by expansion into k_e unit lines and the binary theorem. Therefore the full optimum equals that finite integer-program optimum. Since the graph is finite and there is at least one feasible vector (a width-four connected tree spanning the terminals), the minimum is attained, even when some tariffs are zero. No compactness or attainment assumption concerning unbounded original widths is needed.

In fact the same optimum is obtained if we minimize the original weighted logs over all integer vectors satisfying just the necessary product cut inequalities, whether or not those particular vectors realize D4. The rounding theorem applies to each such vector and yields an equal-or-cheaper genuine binary realization. This does not imply validity of the product inequalities as a fixed-vector realization test.

We next solve the integer optimum explicitly by the metric formula.

## 4. Metric formula: upper bound by a packed butterfly

Choose any placement of the nine-edge logical butterfly A,B,C,U,V,W,X on physical vertices (A,B,C fixed, the four auxiliary vertices arbitrary; roles need not be distinct). Connect each logical edge by a shortest physical path, which may have length zero if its endpoints coincide. Assign its own binary lane to that path, independently of all other paths. If m_e logical paths use a physical edge, pack their independent lanes into width 2^{m_e} (one when no path uses it). Its weighted logarithmic cost is exactly the sum of the nine shortest logical-edge lengths.

At each vertex use the Boolean indicator of the local constraints: copy labels along path interiors, enforce the logical source, parity, copies and sink decoding of the ordinary butterfly at all roles located there (see README Section 3.2); allow shared vertices and multiple path roles since their physical lane ports are distinct. For a zero-length logical edge, both roles are at one physical vertex; define the local predicate by existence of internal virtual bit labels making those local role constraints true. This remains a 0/1 predicate, and its contraction is exactly D4. Indeed any globally compatible assignment to the packed edge labels and physical inputs has local virtual witnesses, which assemble to a full logical butterfly assignment (path equality identifies every lane along its path). The logical butterfly has exactly one compatible assignment for equal physical input letters and none for unequal letters. Therefore each legal packed assignment is forced to the unique corresponding global bit values, and for equal physical inputs such a legal packed assignment exists. There is no multiplicity in the host contraction. Internal virtual witnesses are predicates on bits rather than extra freely summed graph labels.

This realizes D4 over any commutative semiring with cost the displayed nine-term distance expression. Taking the minimum yields an upper bound L*.

The recovered packed widths may exceed four if many shortest paths coincide. Section 2 caps these (already powers of two) at four without raising the cost: no trit upgrades are involved. The binary constructor then supplies a concrete local tensor at the capped widths. Equivalently, if capped lanes had a three-cut of just three crossings, the pair-count equations imply no crossing edge contributes two or more lanes, hence all crossing edges had exactly one original packed lane as well. That contradicts the necessary three-partition bound for the uncapped realization. Thus the cap maintains the binary cut conditions.

## 5. Metric formula: lower bound through the binary certificate

Start with any unrestricted realizing width vector and apply Sections 2-3 to obtain a no-more-expensive binary lane vector k_e in {0,1,2}. The constructive proof in README yields either of the following two structural witnesses. Unused lanes can only add nonnegative cost.

### 5.1 Two trees

The recursive articulation pieces may all be two-tree solutions, and joining the first trees at their anchors and the second trees likewise gives two edge-disjoint terminal-spanning connected subgraphs of the binary-lane graph. They can be pruned to trees. Pick the smaller-weight tree and choose its median v of the three terminal locations (one of the terminals if they coincide). Its three branches have total weight at most the tree weight; replacing them by shortest paths can only lower that weight. Thus

    2[d(A,v)+d(B,v)+d(C,v)]
      <= 2 * min(weight(tree1), weight(tree2))
      <= total weight of the two-tree witness.

Setting U=V=W=X=v in the nine-term metric expression gives exactly the left-hand side. So the metric minimum is no greater than the price of the realizing vector. This also handles a two-location problem (two paths; if one location repeated take v there) and the all-coincident problem (choose all roles there, price zero).

### 5.2 Central butterfly with disjoint two-bit arms

Alternatively the unique sequence of three-anchor articulation pieces culminates in a central butterfly witness with anchors A0,B0,C0 and auxiliary roles U,V,W,X. Whenever the recursive split separates the three marks as two in one component, one in another, the lone mark is connected to the cut vertex by two edge-disjoint paths and this cut vertex replaces it in the three-anchor subproblem. Splits with the articulation itself marked or with all marks in one piece either immediately reduce to that piece or give a two-tree global witness. Splits into three singleton-terminal branches also give two trees. Thus if the final witness is a central butterfly, each of the three final anchors corresponds to exactly one original terminal, and along every replaced proxy chain we have two bit-lane walks connecting the original terminal to its final anchor. These walks use disjoint unit edges from the various disjoint pieces; they may share vertices. The central graph witness consists of the six outer edge-paths and three spoke-paths of the logical butterfly, with disjoint unit edges, one possibly zero-length spoke. All its original terminal-arm paths are outside its central piece. If a replacement is unnecessary its arm has length zero.

Consequently the witness cost is bounded below by the nine shortest logical-edge distances for that central placement with anchors A0,B0,C0, **plus**

    2d(A,A0)+2d(B,B0)+2d(C,C0).

This follows because the concatenated arm walks and each of the nine physical paths have weight at least the corresponding distance; chosen unit lanes are disjoint even when the same original edge supports two lanes, so their total weight is bounded by the rounded log cost.

Use the triangle inequality to absorb the arm distances into the six outer logical terms: for example,

    d(A,U)+d(A,V)
      <= 2d(A,A0)+d(A0,U)+d(A0,V).

The analogous inequalities for B and C account for the other four outer terms. The three spoke terms are unchanged. Thus with the original physical terminals and the same U,V,W,X, the nine-term metric expression is no greater than the witness weight and hence no greater than the original unrestricted realizing cost.

Both structural cases prove the lower bound by the metric minimum, matching Section 4. The shortest-path formula is exact.

## 6. Simplification and complexity

For fixed W the choice of U only affects

    d(A,U)+d(B,U)+d(W,U),

and V and X similarly govern the pairs (A,C) and (B,C). Their three minimizations separate. The minimum of the three-distance sum to a triple of marked positions is exactly its weighted Steiner value: a tree spanning those positions has a median and disjoint branches whose distances are lower bounds on their path weights; conversely the union of three shortest paths from any proposed median is a connected spanning subgraph of no greater weight than the sum. (Delete unnecessary edges if desired.) This proves the first formula.

Compute APSP on the terminal component (Floyd-Warshall or repeated Dijkstra for nonnegative weights). For each candidate W scan all vertices, separately minimizing each triple distance sum; retain its argmins U,V,X, and take the best W. The search involves O(n²) arithmetic operations after APSP, storing only a constant number of candidate argmins per W. Recover nine shortest paths, pack their lanes, cap to width four, and invoke the binary constructor if needed. Thus a concrete optimal-width vector and local indicator network are accessible, not just the numerical optimum. Tariffs can be nonnegative rationals and handled exactly; if all terminal locations coincide, the minimum is zero; if exactly two distinct terminal locations, it is twice their distance. The formulas choose auxiliary placements yielding these values (and the two-cut lower bound agrees).

## 7. Executable independent tests and arithmetic certificates

Two scripts supplement construct.py:

    python3 finite-graph/binary-d4/round_cost.py
    python3 finite-graph/binary-d4/metric_cost.py

Both import construct.py and independently check actual local GF(2) indicator tables, exact diagonal support with one compatible label assignment, and local port incidence. Neither declares success merely because cut inequalities pass.

- round_cost.py implements the two-plan construction on any input vector assumed to satisfy both product cut inequalities. Its output includes the upgrade sets, both realized plans and the coordinatewise product inequality. The default tests exhaust all 8,192 vectors in {1,2,3,4} over two fixed six-edge hosts (complete four-vertex graph and a five-vertex graph with two trit branches). Of these, 3,886 satisfy an independent exhaustive product-cut oracle; both concrete rounded realizations verify on every feasible vector. 282 require nonempty upgrade sets. Additional deterministic fixtures include two entire three-edge trit arcs, articulation arms with widths 5,7,8, parallel edges, loops, and repeated terminal sites.
- metric_cost.py uses exact rational arithmetic and Floyd-Warshall pseudodistances, implements the O(n²) median search, recovers each of the nine shortest paths by traversing tight edges (no zero-weight cycling), and constructs the original packed butterfly and a capped binary witness. Both witness tables pass the independent checker. It compares the metric price to independently brute-forced k in {0,1,2} integer cut optimization for all connected simple graphs on 3 and 4 vertices under unit and deterministic unequal/zero tariffs (84 cases total), and 7 further weighted/parallel/repeated-terminal fixtures, including the seven-vertex butterfly at several weights.

For a custom graph JSON of the form

    {"n":5, "edges":[[0,3],[0,4],[3,4],[1,2],[3,1],[4,2]],
     "widths":[2,2,2,2,3,3], "terminals":[0,1,2]}

run

    python3 finite-graph/binary-d4/round_cost.py --input graph.json

For an exact weighted optimum supply instead a weights array, whose entries can be JSON integers, decimal numbers or rational strings (such as "3/7"), and run

    python3 finite-graph/binary-d4/metric_cost.py --input graph.json

The packed and capped output witnesses can also be passed to construct.py's independent certificate verifier after extracting their corresponding JSON field; their edge lists carry distinct binary lane IDs. Verification of the actual fixed output tables holds over arbitrary commutative semirings.

[OptimizationArithmetic.lean](OptimizationArithmetic.lean) is an independent Lean 4.19.0 (Std-only) module with checked endpoints average_width (the exact geometric-mean bound in integer form), roundWidth_cases, two_trit_minima, and two_trit_sets (the latter models independent permissible edge lists directly, proving two trit-only lists). It can be checked with

    lean --trust=0 -DwarningAsError=true finite-graph/binary-d4/OptimizationArithmetic.lean

All four endpoints have only standard axioms. The graph-theoretic rounding argument, Menger and arm decomposition, real log objective, and metric formula are still the written proof above, not yet full Lean formalizations. See optimization-verification.txt for actual tests.

## 8. Scope and previous results

We do not claim academic priority for the metric formula or the cut characterization. The butterfly and three-terminal Steiner medians are classical objects. Previous independently checked results are consistent with the formula: the exact butterfly all-weights price [fa84851](https://github.com/gyx267/z4-tree-wiring-lean/tree/fa84851ecafc58ae43c33393424cab1c8fd97d7f/finite-graph/butterfly), weighted EPR and Steiner metric [f193167](https://github.com/gyx267/z4-tree-wiring-lean/tree/f1931675a7d47b8e91ed041926dcac4353018a19/finite-graph/weighted-metric), arbitrary high-dimensional asymptotic copying [04cf75a](https://github.com/gyx267/z4-tree-wiring-lean/tree/04cf75adfa98e524c418698479b431f598633458/finite-graph/asymptotic-copy), and the splitting-off obstacle [d58a958](https://github.com/gyx267/z4-tree-wiring-lean/tree/d58a958c7614f36996177529e2f62acf132a0a28/finite-graph/splitting-obstruction). Unlike the earlier special graph and asymptotic results, the theorem here is an exact finite one-shot cost for unrestricted integer dimensions on every finite undirected graph with three physical marked locations and arbitrary nonnegative real tariffs, for this fixed D4 target tensor.

Further work: a complete formal graph proof in Lean and a literature priority audit. Fixed arbitrary width (including dimension 3) realizability, other target tensors, wider terminal sets, negative tariffs, and other network models are distinct questions. In particular the fixed-width trit obstruction does not contradict the optimization theorem.
