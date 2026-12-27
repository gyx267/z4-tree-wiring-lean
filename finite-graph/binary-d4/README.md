# Exact one-shot binary-wire D4 feasibility on undirected graphs

AI-developed research notes, two constructive proofs and an executable independent verifier. **No priority claim.** The new result here is the full binary-capacity cut characterization for the ordinary, undirected, one-shot three-terminal tensor model. The displayed general theorem is a **written mathematical proof**, not yet a Lean theorem. The companion program checks actual local tensor certificates; finite tests are not a substitute for the mathematical argument.

**Further result:** [Optimization.md](Optimization.md) extends this structural characterization to a complete *unrestricted* weighted integer-width optimum theorem, even with dimension 3 allowed: the exact price is a shortest-path butterfly metric minimum, computable by APSP and a quadratic median scan. This README remains the constructive binary/no-trit foundation; the fixed-vector case with trits is separate.

## 1. Statement

Let G be a finite undirected multigraph (parallel edges are distinct), with three marked terminal locations A, B, C. All other sites have singleton physical alphabet. Each marked terminal has four physical letters, equivalently two bits. Every edge has dimension 1 or 2; discard dimension-1 edges, so the remaining unit edges carry one bit each. Loops may be discarded (pin their labels to zero). The target is D4, the indicator of equality of all three four-letter inputs. Write

- a *two-terminal separating cut* for any bipartition separating two distinct terminal locations;
- a *three-terminal partition* for a partition into three sets with one distinct terminal location in each set.

Neither the regions nor their induced subgraphs need be connected.

**Theorem.** Over every nonzero commutative unital ring, D4 can be realized in this binary-width graph **if and only if** both conditions hold:

1. Every two-terminal separating cut contains at least two unit edges.
2. Every three-terminal partition crosses at least four unit edges.

The second condition is vacuous if terminal locations coincide. In the sufficient direction the local tensors can be 0/1 indicator tables over any commutative semiring: each equal physical triple has exactly one compatible label assignment, each unequal triple none. No real-field assumption, limiting argument, directed-edge restriction, repeated resource copy, or prior splitting-off theorem is needed.

In fact the following stronger, no-trit version holds. If the original positive integer dimensions D_e never equal 3 (1, 2 and every integer at least 4 are allowed), the exact test is

    product of D_e across every terminal-separating two-cut >= 4,
    product of D_e across every terminal-separating three-partition >= 16.

The construction only uses dimensions 1, 2 or 4 within the available labels. See Section 7. **No equivalence for general dimensions including 3 is asserted**.

## 2. Necessity for binary capacities

The ordinary flattening of D4 across a separated physical terminal has rank 4. Summing one region first factors that flattening through the tensor product of its crossing labels, of dimension the product of their dimensions. Choose a maximal ideal of the nonzero ring and reduce all table entries to its residue field. The indicator stays unchanged and the field rank inequality applies. Thus any separating two-cut has at least two unit edges.

If a three-partition has fewer than four unit crossings, the two-cut bounds on its three regions force exactly three crossings, with each region incident to two. Solving the three pair-count equations shows that there is one binary edge between each pair of regions. Contract internally within each region. This is an ordinary binary triangle, with local maps from the two incident bit labels (dimension 4) to the four physical letters. On the residue field, D4 has rank 4 across every terminal, so all three local maps must have full rank and hence be invertible.

But the binary triangle and D4 cannot be equivalent under invertible local maps. In the triangle tensor

    Theta = sum_{i,j,k=0,1} |i,j>_A |i,k>_B |j,k>_C ,

contracting the A port against a nonzero covector F (a 2-by-2 matrix) gives, up to row/column permutations, the matrix F tensor I_2 between B and C. Its rank is 2 rank(F), never 1. In contrast, D4 has a nonzero rank-one slice at every coordinate covector. Rank of matrix slices, as the first-party covector varies, is invariant under invertible local changes of basis. This is a contradiction over the residue field, in every characteristic.

The repository has a separate more general Lean-checked product lower bound for arbitrary dimensions, in TriangleGap.Branch.partition_bound (file finite-graph/butterfly/Partitions.lean, [commit fa84851](https://github.com/gyx267/z4-tree-wiring-lean/blob/fa84851ecafc58ae43c33393424cab1c8fd97d7f/finite-graph/butterfly/Partitions.lean)). The above binary argument is shorter and sufficient here.

## 3. Two explicit graph certificates for sufficiency

### 3.1 Two trees

Two edge-disjoint connected subgraphs each spanning the three terminals suffice. Prune each to a tree if desired. Use one tree for bit x and the other for bit y. At every used vertex enforce equality of the corresponding incident labels, and at each terminal set that bit to the physical bit. Every tree is connected, so given equal physical letters each used edge label is uniquely forced. Pin unused binary labels to zero at one endpoint. The two trees may meet at vertices: only the edge labels need be disjoint.

For two distinct terminal locations the same construction uses two edge-disjoint paths, by Menger's theorem. At a repeated physical location require its physical inputs to coincide. If all locations coincide the test is purely local.

### 3.2 Butterfly

Suppose there is a simple cycle through A, B, C (a simple cycle may have length two in a multigraph). Denote its three terminal arcs by AB, AC, BC; here an open arc excludes its two terminal endpoints. If an edge-connected subgraph outside the cycle edges has attachments U in the open AB arc, V in the open AC arc and X in the open BC arc, choose in it a tree spanning U,V,X and prune nonattachment leaves. This pruned tree has a median W, giving edge-disjoint paths UW,VW,WX (one may have length zero when W is an attachment). The six outer segments of the cycle, and these three spokes, are the butterfly template.

Use the source letter (x,y) at A. Carry x on A-U, U-B, U-W; carry y on A-V, V-C, V-W. At W require the binary label on W-X to equal x XOR y. At X copy that label toward B and C. B receives x and x XOR y, C receives y and x XOR y. They recover the two physical bits. All intermediate segment labels are repeated by equality, and every legal assignment is unique.

These are Boolean label predicates, not linear algebra performed in the coefficient ring. If two distinct paths meet at a vertex, multiply the local tables on their disjoint port sets. When one spoke has length zero, fuse the endpoint roles, substituting the shared virtual bit determined by the adjacent nonempty cycle segments. This leaves a local indicator. The contraction therefore gives exactly D4 over any commutative semiring.

Two immediate configurations on a common cycle will be useful:

- If a connected component of G with the *cycle edges removed* contains a terminal, say A, and any point of the closed opposite BC arc, take one tree as AB union AC, and the other as a component path from A to that point union BC. Their edge sets are disjoint. In particular, any component containing two marked terminals is an immediate case.
- If a component meets all three open terminal arcs, the butterfly construction above applies.

Paths outside cycle edges can contain other cycle vertices; they still use disjoint edges. The witness needs a subdivision of the butterfly's edge paths with possible identified vertices and fused zero spoke, not necessarily a vertex-disjoint topological minor.

## 4. Articulation reduction and 2-fan

All terminals must lie in one connected component by the two-cut condition. Ignore other components. For three distinct locations, reduce at an articulation vertex v. The components of G-v, augmented by v and its incident edges to each component, are edge-disjoint smaller graphs meeting only at v.

If all real terminals lie in one such piece, restrict to that piece. Otherwise, for each piece containing a real terminal other than v, take as its marks those terminals and v. Each piece has two or three distinct marks. Its two-cut and three-partition inequalities inherit from the original graph: assign all omitted pieces the color of v in a local partition. The mark v either is a real terminal or represents a real terminal outside the current piece, so every separated local mark represents a separated original terminal location. In the three-partition case the two local non-v marks and at least one outside/v real mark lie in three different regions. No assumption that partition regions are connected is needed.

Induct on the number of vertices. A piece with two marks has two edge-disjoint paths by Menger. Join the local solutions at v by using a common four-letter value, equal to its physical input if v is marked, otherwise summed locally over its four possibilities. Each piece enforces equality, hence all global labels and the summed value at v are unique for a fixed equal physical triple. The two-tree and butterfly constructions each determine the physical letter at each of their terminal sites from that site's incident used labels. This property is preserved by joining pieces: at an actual terminal retain its input, and when fusing at an unmarked articulation, each child determines the shared value. Consequently the local sum at v has at most one legal common label for a fixed port assignment, so it too is a 0/1 table. If all terminals previously lay in one piece, assign unused pieces fixed-zero labels. This proves sufficiency by reduction to the case with no articulation vertices.

A connected graph with three distinct vertices and no articulation is 2-vertex-connected (allowing parallel edges; loops unused). Choose a simple cycle containing A and B, using two internally vertex-disjoint A-B paths. If C is on the cycle, we have the common-cycle case. If not, by the 2-fan form of vertex Menger there are two internally disjoint paths from C to different cycle vertices x,y, meeting the cycle only at those endpoints. Their union is a third x-y path, with C in its interior. If one of the two original cycle x-y arcs contains both A and B (possibly at the endpoints), that arc together with the fan path is a common cycle. Otherwise A and B are strictly in different old arcs; the three x-y paths have one real terminal in each interior. Split each path at its real terminal. The three halves starting at x form a tree spanning all three terminals; the three halves ending at y form a second, edge-disjoint tree. This handles the case where there is no common cycle and completes the articulation reduction, subject only to Section 5.

## 5. Common-cycle argument by anchored Menger augmentation

Fix a simple common cycle C0, and assume neither immediate configuration of Section 3 applies. In G minus the edges of C0, every connected component containing cycle vertices then has one of the following types:

- contains a terminal and only attachments on its two incident arcs (possibly no additional attachment);
- has no terminal and meets just one open arc;
- has no terminal and meets exactly two open arcs, whose common terminal determines the only possible color in a size-three partition.

A component cannot meet all three open arcs, nor contain one terminal plus a point on its closed opposite arc, by assumption. Components with no cycle attachment may be ignored. Call a component touching two open arcs or containing a terminal *forced* to their common terminal's color; a component touching just one open arc and containing no terminal is free to choose either of that arc's endpoint colors.

For the terminal arc AB, define H_AB to have the edges of AB plus **all edges of every component of G-E(C0) touching the closed AB arc**, including those touching only an endpoint. Define its anchor sets

    S_A = {A} union (V(H_AB) intersect open AC),
    S_B = {B} union (V(H_AB) intersect open BC).

They are disjoint and nonempty. The safety assumptions imply that C is not in H_AB. All H_AB vertices of the other two arcs are anchors; none of their arc edges is in H_AB.

### 5.1 Some arc has anchor mincut at least two

A separating S_A-S_B cut in H_AB crosses at least one AB edge. A cut of size one must cross exactly one AB edge and no edge of any attached component. Thus the components are monochromatic, the A-forced/B-forced components have the required color, and all vertices before the unique cut edge on AB have color A, those after it color B. Conversely such a permissible edge and coloring give a size-one anchor cut.

If all three arcs have size-one anchor cuts, their colorings fit together: a component meeting two open arcs is forced to their common terminal on both arcs; a one-arc free component is colored by that arc; a terminal-containing component is forced to its real terminal. Color ignored components arbitrarily. The entire graph then has a three-terminal partition crossing exactly one edge on each of its three arcs and no other edge. This contradicts the three-partition bound. Therefore at least one arc, renamed AB, has S_A-S_B mincut at least two.

### 5.2 Preserve the A-start and B-end while finding two paths

By edge Menger there exist two edge-disjoint anchor-to-anchor paths; truncate each at the last source anchor and first subsequent sink anchor so no other anchor is internal. To obtain a useful pair, make the following integer-flow network. Replace each undirected H_AB edge by the two directed capacity-one arcs, except forbid arcs entering S_A or leaving S_B. Add super-source s with capacity-two arcs to each S_A anchor and super-sink t with capacity-two arcs from each S_B anchor. The truncated paths show capacity at least two. Initialize one flow unit on the original AB path (whose interior contains no anchors).

Augment once along a simple residual s-t path. Such an augmentation cannot reverse the positive s-A arc or B-t arc: that would reenter s or depart t. Thus after augmentation the total flow is two, with positive flow on both of these super-arcs. Cancel any antiparallel flow on original edges, preserving flow and leaving each physical edge used in at most one direction. Remove circulations and decompose into two simple directed paths. These are edge-disjoint physical anchor paths with no anchor interior, and at least one starts at A and at least one ends at B.

### 5.3 Convert the two paths to graph certificates

If these occurrences belong to different paths, we have paths A to w in S_B and z in S_A to B. Adjoin respectively the full BC and AC arcs. Each resulting connected subgraph spans A,B,C and they are edge-disjoint, giving Section 3.1.

Otherwise one path P runs from A to B; the other Q runs from z to w. If z=A or w=B, choose the different-path pairing just explained. Hence the remaining case has z on open AC, w on open BC. Their interiors contain no vertices of either of those arcs because such vertices in H_AB are anchors. All edges of P,Q avoid the other two arc edges.

If P and Q meet at some vertex v, split both there. The union of P's A-v segment, Q's v-w segment, and BC spans all terminals; the union of P's B-v segment, Q's v-z segment, and AC does likewise. They are edge-disjoint and give two trees.

Suppose instead that P and Q are vertex-disjoint. Q must meet the original open AB arc: if it used no AB edge or vertex, it would be contained in one connected off-cycle component meeting both open AC and open BC and also meeting the closed AB arc, by the definition of H_AB. If its AB contact is internal, this is the excluded three-open-arcs component; if it is A or B, an excluded terminal-plus-closed-opposite-arc component. Either contradiction proves the assertion. Along the original AB arc take a segment joining a P vertex to a Q vertex, with interior disjoint from both (take two consecutive contacts of differing types). It uses no edge of P or Q because those two paths have disjoint vertex sets and the connector's interior lies outside both.

The path P together with the unchanged AC and BC arcs is a new common simple cycle C1: P is simple, has no internal A/B-side anchors, and consequently no internal points of AC or BC. The Q path and the connector are wholly outside the C1 edges. Their connected union touches z on open AC, w on open BC, and a vertex of P (the new AB arc). If that last vertex is A or B, we have a terminal and a point of its closed opposite arc; otherwise we have an attachment on all three open arcs. Section 3 applies to C1. This proves the common-cycle case and the theorem.

## 6. Independent elementary alternative: shortest chain of overlapping free intervals

One can replace all of Section 5 by the following constructive argument, useful for checking the graph reasoning without a flow decomposition with prescribed endpoint arcs.

Under the same safety assumptions, color assignments for a size-three partition separate by arc as in Section 5.1. Select an arc, named AB, with no permissible cut edge. Number its vertices 0=A,...,N=B. For each component touching this arc and forced to A, its attachment positions must lie on the A side of the cut; force B analogously. Let L be the largest A-forced position, R the smallest B-forced position. Both exist, since A and B themselves are forced. Equality L=R is impossible: a cycle vertex belongs to exactly one off-cycle component. For the components attaining L and R, fix off-cycle paths PA from z_A to L and PB from z_B to R, where z_A is A or a point in open AC, z_B is B or a point in open BC. Their components are different, so the paths are edge-disjoint. If a forced component meets A itself, choose z_A=A; similarly at B.

If L>R, the forward arc L-to-B and A-to-R are disjoint. Join the former to PA and the whole AC arc, and the latter to PB and the whole BC arc. This gives the two-tree certificate.

If L<R, a candidate cut edge j between j and j+1 must satisfy L<=j<R. Each free component meeting AB has attachment interval [l,r], where l and r are its least and greatest attachment positions. It forbids exactly those cuts l<=j<r. Since no permissible cut exists, these free intervals cover every candidate edge.

Greedily set r_0=L. While r_{i-1}<R, choose a free interval satisfying l_i<r_{i-1}<r_i with the largest right endpoint r_i. Such an interval exists by coverage of the next edge; its left endpoint is strictly smaller than r_{i-1}, as the vertex at r_{i-1} belongs to either the forced component (i=1) or the previously selected free component with that vertex as its maximum, and different components have distinct attachment vertices. Each right endpoint strictly increases. The procedure ends at r_k>R because the forced vertex R cannot equal a free-component endpoint. The intervals are all different components. For i>=2, l_i>r_{i-2}: if l_i<r_{i-2}, this interval was a candidate already in the previous round and its larger right endpoint contradicts greedy maximality; equality of endpoints in distinct components is impossible. In particular

    l1 < L < r1,  l2 > L,  r_{i-2} < l_i < r_{i-1} < r_i,
    r_{k-1} < R < r_k

(for k=1 use r_0=L). Every l_i,r_i is internal to AB. In its free component choose an off-cycle path Q_i from l_i to r_i. These paths lie in pairwise disjoint components, and none meets the other two open arcs or a terminal. All their AB attachment vertices lie in the respective interval.

Build two paths: X starts from A along AB to l1, takes the odd-indexed Q_i in turn, using monotonically forward AB segments from r_i to l_{i+2} between them. Y starts at L, uses the even-indexed Q_i in the same way. These segments are edge-disjoint by the greedy inequalities. If k is even, X's final endpoint before extending is r_{k-1}<R, Y's is r_k>R. Extend X to R and Y to B along AB. Join X to PB and the whole BC arc; Y to PA and the whole AC arc. These give two edge-disjoint terminal-spanning trees.

If k is odd, extend X to B and Y to R (for k=1 Y is the AB segment from L to R). Because each odd component lies in its own interval, nonadjacent intervals are disjoint, and the connecting arc segments avoid those intervals except at endpoints, X is a simple A-to-B path whose interior avoids AC and BC. Thus C1 = X + BC + CA is a common simple cycle. The Y path, both PA/PB, and the original AB segment l1-to-L remain outside C1 edges; together they give a connected subgraph meeting z_A, z_B and l1 on open AB of C1. If an anchor is A or B, there is a terminal-plus-opposite-arc configuration (including the two-terminal case); otherwise the three open arcs are met. Apply Section 3. Thus all possible obstructions to a size-three partition lead constructively to either two trees or a butterfly, completing the alternate proof.

## 7. Integer widths other than 3 and exact discrete optimization

Return to arbitrary integer widths but forbid 3. Replace dimension 1 by zero unit lines, 2 by one line, and every dimension at least 4 by two parallel unit lines. Under the stated product cut inequalities each resulting two-cut has at least two lines. If some three-partition crosses fewer than four lines, the three two-cut bounds force exactly three lines, one between each distinct pair of parts. No crossing edge can contribute two parallel lines. Since dimension 3 is excluded, all three represented edges have dimension exactly 2 and other crossing edges have dimension 1. Their original product is only 8, contradicting the product lower bound 16. So the binary theorem applies. Pack each pair of lines into four labels of its original edge, with all other labels disallowed (and unused wires fixed to one label). Unique assignments remain unique.

Necessity follows from the general cut and three-partition product bounds already in the repository. It also has a short self-contained argument in the no-trit case: the two-cut rank argument gives the two-cut inequalities; on a three-partition collapse to three bundled dimensions alpha,beta,gamma, each a product of widths and hence never 3. If the least is 1 then the other two must each be at least 4, giving product at least 16. If they are all at least 2 but product less than 16, all three must be 2, the forbidden binary triangle of Section 2. This proves the claimed strengthening for all dimensions except 3.

**Optimization corollary.** For nonnegative real tariffs w_e, when allowed widths exclude 3, it suffices to optimize over k_e in {0,1,2}, width 2^{k_e}, with two-cut capacity at least 2 and three-partition capacity at least 4. The exact optimal log-base-two price in this restricted model is the minimum of sum_e w_e k_e over these constraints. Every feasible integer capacity vector realizes D4, and a larger width can be replaced by 4 without increasing any cost. In particular this also covers the powers-of-two and binary submodels. This is a finite discrete optimization characterization, not a universal closed-form Steiner formula; in general it is not asserted that its continuous relaxation is exact. If dimensions including 3 are allowed the rounded binary proof still applies when the rounded cuts satisfy both inequalities, but it does not settle the remaining case.

## 8. Independent executable certificate constructor

The dependency-free file construct.py implements **both** Section 5 (default) and Section 6 (--chain), including articulation recursion, vertex-fan Menger flows, arbitrary parallel edges, loops (fixed unused), and repeated terminal locations. Input is ordinary JSON, e.g.:

    {"n":7,"edges":[[0,3],[0,4],[1,3],[2,4],[1,6],[2,6],[3,5],[4,5],[5,6]],"terminals":[0,1,2]}

Vertices are 0,...,n-1 and edge IDs are the positions in the edge list. All input edges are binary; delete dimension-one edges and expand dimension-four-or-more edges into parallel binary lines before running, as above. Certificates are lists of local GF(2) parity equations (integer bit masks), indexed by vertex. Variables 0,...,m-1 are physical edge labels; m+2i and m+2i+1 are the two input bits at marked terminal i. Temporary virtual letters are eliminated locally by a unique XOR pivot. All equations are predicates on binary label indices; their tensor table entries are 0/1 in the chosen coefficient semiring.

    python3 finite-graph/binary-d4/construct.py --input graph.json > cert.json
    python3 finite-graph/binary-d4/construct.py --input graph.json --chain > cert2.json
    python3 finite-graph/binary-d4/construct.py --verify cert.json
    python3 finite-graph/binary-d4/construct.py --small 6

The verifier checks, independently of graph-cut enumeration and constructor path selection:
1. each equation contains only physical bits at its own terminal vertex and incident edge bits;
2. the global Boolean solution space has exactly dimension 2;
3. its restriction with all six physical bits set to zero has dimension zero (injectivity of physical projection);
4. the four terminal-equality equations are in its row span.

The projection is therefore exactly the two-dimensional diagonal subspace, with one and only one edge assignment per equal input. This is a direct check of the resulting tensor, not a simulation of a coding protocol requiring a directed acyclic graph.

Actual exhaustive test: all 33,864 labeled simple graphs on n=3,...,6 with three fixed distinct terminal labels; 16,015 pass the independently enumerated cuts and 17,849 fail. Both constructors verified an explicit local-equation certificate for every passing graph and rejected every failing graph. Additionally 12 deterministic overlapping-interval fixtures (length 1 to 12, exercising both parities), and eight multigraph/loop/repeated-terminal/disconnected/standard butterfly fixtures passed. See verification.txt for the command output. The construction and checker are Python, not a general Lean formalization.

### Lean-checked arithmetic component

[Rounding.lean](Rounding.lean) is an independent Lean 4.19.0 / Std-only module. The endpoints two_cut_round, three_cut_round, unit_pow_le, triangle_forced and no_trit_bundle_triangle have actual checked proofs. They formalize the exact arithmetic underlying Section 7: preservation of the product cut bounds under the specified integer-line rounding, the available-label inequality when no width is 3, and the forced binary triangle in the small-product case. Run:

    lean --trust=0 -DwarningAsError=true finite-graph/binary-d4/Rounding.lean

All five endpoints depend only on standard Lean axioms (the first three on propext/Quot.sound). This is **not** the formalization of Sections 2-6, Menger's theorem, or the certificate checker.

## 9. Relation to prior work and scope

The classical butterfly itself and XOR strategy are not new. Directed two-sink network coding classifications, e.g. [Classifying Networks for Network Coding (2011)](https://micsymposium.org/mics_2011_proceedings/mics2011_submission_25.pdf), concern a related but different setting (in particular directed acyclic networks); that is not used as a theorem about this undirected tensor model. The related graph literature includes Steiner-tree packing for strongly edge-connected terminal sets (Kriesell), and [Bérczi, Chandrasekaran, Király and Kulkarni, *Splitting-off in Hypergraphs*](https://arxiv.org/abs/2307.08555). The earlier independent [splitting obstruction branch](https://github.com/gyx267/z4-tree-wiring-lean/tree/d58a958c7614f36996177529e2f62acf132a0a28/finite-graph/splitting-obstruction) illustrates that connectivity-preserving hypergraph splitting-off may lose the three-partition bound even on the butterfly; our proof instead uses alternative cycles and actual local bit coding.

This proof establishes the binary/no-dimension-3 fixed-capacity characterization in the ordinary one-shot model. It does not establish academic priority, classify fixed arbitrary nonbinary capacities, or formalize the full graph argument in Lean. Its structural witness is used in the separate unrestricted exact minimum-cost theorem in [Optimization.md](Optimization.md). The graph decomposition, local construction and two independent common-cycle proofs give an explicit target for subsequent formalization.
