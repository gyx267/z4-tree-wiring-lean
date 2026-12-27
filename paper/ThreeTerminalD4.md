# Exact three-terminal copy-tensor wiring: a metric formula and a mixed-width obstruction

**AI-developed research manuscript — draft for mathematical review.**  
This document consolidates independent research branches of the repository gyx267/z4-tree-wiring-lean. It does not assert academic priority, peer review, or publication.

## Abstract

We study the exact realization of the three-party four-letter diagonal tensor by ordinary finite-dimensional undirected wires and arbitrary local tensors over a nonzero commutative unital ring. With nonnegative edge tariffs, the objective is the sum of tariff times the binary logarithm of wire dimension. We derive an exact formula for the unrestricted optimum using only shortest-path distances and three-terminal Steiner medians. We also establish that terminal-separating two-cut and three-partition inequalities characterize realizability at binary widths (and more generally when width three is absent). A rounding theorem shows that the same inequalities, although not sufficient for an arbitrary prescribed integer width vector, nevertheless give the exact minimum cost. In contrast, a five-vertex graph with two dimension-three wires satisfies both product-cut lower bounds but cannot realize the target over any field, or any nonzero commutative ring. These statements separate fixed-width feasibility from unrestricted optimization. The exact optimum is computable in cubic time in the real-arithmetic model. Machine-checked companion developments and their precise scope are described below.

## 1. Model and main results

Let $G=(V,E)$ be a finite undirected multigraph. There are three marked physical positions $A,B,C$ at vertices of $G$; the positions need not be distinct. Each physical position carries a letter in $\{0,1,2,3\}$. Each edge $e$ carries a single shared label in $[D_e]=\{0,\dots,D_e-1\}$, with positive integer dimension $D_e$. At a vertex we permit an arbitrary tensor over a nonzero commutative ring $R$ with identity, indexed by the incident labels and the physical letters there. Contracting the network means summing the product of these local tensors over all shared wire labels. The desired physical tensor is

$$
\Delta_4(a,b,c)=\begin{cases}1&a=b=c,\\0&\text{otherwise.}\end{cases}
$$

A dimension vector is *feasible* if a network with those dimensions contracts to $\Delta_4$ exactly. There is no approximation, postselection normalization, or requirement that local tensors be nonnegative or symmetric. A local Boolean predicate is interpreted as $0_R$ or $1_R$; XOR used in constructions is an operation on labels, not on ring coefficients. Unused labels can be excluded by such predicates. Self-loops can be set to dimension one: summing the common loop label into its local tensor has no effect on the other vertices.

Let $w_e\ge0$ be the tariff of edge $e$. Define the logarithmic cost and multiplicative cost by
$$
L(D)=\sum_e w_e\log_2D_e,\qquad C(D)=2^{L(D)}.
$$
The distinct terminal vertices must lie in one connected component. This follows from the flattening rank bound proved below; irrelevant components may be assigned dimension one and constant local tensors. We henceforth work in the terminal component.

For any bipartition of vertices separating marked positions, write $P_2(D)$ for the product of its crossing dimensions. A three-partition has three regions each containing exactly one of three distinct terminal vertices; write $P_3(D)$ for the corresponding crossing product (each crossing edge counted once). The regions are not required to be connected. If marks coincide, three-partitions are absent.

Let $d$ denote the shortest-path pseudometric defined by all graph edges with lengths $w_e$, independently of chosen dimensions, and put
$$
s(x,y,z)=\min_{v\in V}\bigl(d(x,v)+d(y,v)+d(z,v)\bigr).
$$
This is the minimum tariff of a connected subgraph containing $x,y,z$: a spanning tree of a connected subgraph has a median for the three marks, while a union of three shortest paths to any proposed median gives a connected subgraph.

**Theorem A (exact unrestricted cost).** Under these assumptions,
$$
\boxed{
\min_{D\ \mathrm{feasible}}L(D)=
\min_{W\in V}\left[s(A,B,W)+s(A,C,W)+s(B,C,W)\right].
}
$$
In particular, an optimum exists with every $D_e\in\{1,2,4\}$. It equals the optimum of the integer cut optimization
$$
\min\sum_e w_e k_e,\qquad k_e\in\{0,1,2\},
$$
where every separating two-cut has crossing sum at least two, and every three-partition has crossing sum at least four. It also equals the minimum cost over all positive integer vectors satisfying $P_2\ge4$, $P_3\ge16$.

**Theorem B (fixed capacities).** The product inequalities $P_2\ge4$ and $P_3\ge16$ are necessary for feasible widths. They are sufficient whenever no edge has dimension three, in particular at widths $1,2,4$. For arbitrary positive integer widths satisfying the inequalities, there exist two feasible vectors $D^{(0)},D^{(1)}$ in $\{1,2,4\}^E$ such that $D_e^{(0)}D_e^{(1)}\le D_e^2$ for every edge.

**Theorem C (strict fixed-width obstruction).** On vertices $A,B,C,X,Y$, with edges $AX,AY,XY,BC$ of dimension two and $XB,YC$ of dimension three, the minima of the two-cut products and three-partition products are respectively $4$ and $16$. Nevertheless $\Delta_4$ is impossible over every nonzero commutative ring.

Theorem A gives an exact finite optimization result, not an exact continuous linear programming relaxation, and not a general theorem for arbitrary target tensors. Theorem C establishes that the rounding in Theorem B is genuinely needed.

## 2. Necessary cut bounds

Choose a maximal ideal of $R$ and reduce all tensor entries to the residue field $K$. Since the target consists of zeros and ones, a realization over $R$ would yield one over $K$. Thus every impossibility established over all fields implies the corresponding impossibility over $R$.

For a separating two-cut, group tensors in each region and flatten the target into a matrix. The matrix is a sum of at most $P_2$ matrices of rank one. Its rank is four, since the two sides each contain a physical mark, and the four equal-letter assignments yield four independent rows and columns. Hence $P_2\ge4$.

For three regions, contract within each region and bundle all wires between each pair of regions. The resulting triangle has dimensions $p,q,r$ and one four-letter physical index at each corner. Every two-cut gives $pq,pr,qr\ge4$. Suppose $pqr<16$; order the dimensions as $p\le q\le r$. If $p=1$, then $q,r\ge4$, impossible. If $p\ge3$, the product is at least 27. If $p=2$ and $q\ge3$, the product is at least 18. Thus $p=q=2$, $r\in\{2,3\}$.

The corner incident to the two dimension-two wires has a $4\times4$ local matrix, which must be invertible by its physical flattening rank. Inverting this matrix implies that the four remaining slice products $P_iQ_j$, $i,j\in\{0,1\}$, are a basis of the space of diagonal $4\times4$ matrices; here $P_i$ is $4\times r$, $Q_j$ is $r\times4$. For each diagonal coordinate $a$, choose a row $p_a$ of one $P_i$ and column $q_a$ of one $Q_j$ whose product in coordinate $a$ is nonzero, and rescale to $p_aq_a=1$. Distinct coordinates have $p_aq_b=0$, since all four products are diagonal. The four vectors $q_a\in K^r$ are independent by pairing with the $p_a$. This contradicts $r<4$. Thus $P_3\ge16$, with no restriction on characteristic.

## 3. Binary cuts and structured witnesses

Replace each dimension-four wire by two parallel independent dimension-two lanes and delete dimension-one wires. Dimension two is one lane. In the resulting undirected multigraph $H$, necessary cut conditions are:
- every separating two-cut has at least two edges;
- every three-partition has at least four edges.

We prove sufficiency with a structured witness: either two edge-disjoint trees spanning the three terminals, or a central butterfly joined to the original marks by two bit lanes for each arm. This stronger statement will also be used in the metric lower bound.

### 3.1 Witnesses and local tensors

Two trees carry independent bits $x,y$ of the common four-letter value. Each tree uses equality predicates at its branches. All edges outside the witness are pinned to a fixed label. Given equal terminal letters, precisely one global labeling satisfies all predicates; given unequal letters, none does.

The nine-edge butterfly has abstract roles $A,B,C,U,V,W,X$ and edges
$$
AU,UB,AV,VC,BX,XC,UW,VW,WX.
$$
The role $A$ emits the two independent bits $x,y$, copied respectively through $U,V$ to $B,C$ and to $W$. The role $W$ sends $x\oplus y$ to $X$, which copies it to $B,C$. The role $B$ recovers $y=x\oplus(x\oplus y)$; $C$ recovers $x$ symmetrically. All relations are local label predicates, with a unique internal labeling for each equal physical assignment. Each logical edge can be an edge-disjoint path; paths may meet at vertices without mixing their labels. Roles may coincide, and a zero-length path is fused as a local constraint. Two bit lanes along each arm convey the entire letter to or from its central anchor.

### 3.2 Articulations and two anchors

If there is only one distinct marked vertex, use its local equality predicate. If exactly two distinct vertices are marked, the two-cut condition implies two edge-disjoint paths by edge Menger; they carry the two bits. A repeated physical position is incorporated as an equality constraint at its vertex.

For three distinct marks, discard edges outside their connected component. Split at an articulation vertex $v$ into pieces consisting of a component of $H-v$ together with $v$. If every mark is in a single piece, restrict to it. Otherwise, in each piece keep the marks it contains and include $v$ as an anchor for any external marks. Region assignments in the piece extend to the entire graph by coloring all other pieces with $v$'s color; consequently each active piece inherits its required cut inequalities. There is at most one piece with three distinct anchors. Remaining pieces have at most two and already admit the two-lane path construction. Recursion decreases vertex count. Two-tree witnesses join by identifying each bit at the articulation; a butterfly witness joins by transporting two lanes to the central anchors. In either case, the shared anchor letter is unique whenever the original physical letters agree. This justifies fusing local predicates without an extra multiplicity.

It remains to analyze a piece with three distinct anchors and no articulation. This proof uses standard finite graph versions of vertex and edge Menger (parallel edges allowed).

### 3.3 Common cycle or two trees

Find a simple cycle through $A,B$ using two internally vertex-disjoint paths. If it contains $C$, use it. Otherwise, vertex Menger supplies two paths from $C$ to distinct vertices $u,v$ of the cycle, with internal vertices outside it and disjoint except at $C$. The cycle provides two $u$-to-$v$ arcs. If one of them contains both $A,B$, including endpoints, it and the new path through $C$ give a common cycle. Otherwise $A,B$ lie strictly inside different arcs, while $C$ lies inside the third $u$-to-$v$ path. The resulting theta graph splits at the three marked vertices into two disjoint trees, one incident to $u$, the other to $v$.

Fix a common simple cycle $C_0$, with its three closed terminal arcs $AB,AC,BC$; their interiors are disjoint. Consider components of $H-E(C_0)$, retaining all vertices.

Two easy cases give a witness immediately:
1. An off-cycle component contains a marked vertex and a vertex of the opposite closed arc. For instance a path from $A$ to $BC$, together with $BC$, forms one tree, disjoint in edges from the other tree $AB\cup AC$.
2. An off-cycle component contains a point in each open arc. Take an off-cycle tree connecting such points $U\in AB,V\in AC,X\in BC$; its three branches from a median $W$ give $UW,VW,XW$. Combined with the subdivided cycle arcs these are exactly the butterfly above. Its branches may meet at a chosen point equal to the median.

In the absence of both cases, an off-cycle component containing a terminal is forced to that terminal's color in any three-partition with only three crossing edges. A component meeting two open arcs but containing no terminal must have the color of their shared endpoint. A component meeting one open arc without containing a terminal may take either endpoint's color. Components meeting no arc can be ignored. Each assertion follows because such a partition crosses each terminal arc exactly once and no off-cycle edge.

### 3.4 The remaining common-cycle case

For the closed arc $AB$, let $H_{AB}$ consist of that arc and every off-cycle component touching it, including components touching endpoints. Form anchor sets
$$
S_A=\{A\}\cup(V(H_{AB})\cap AC^\circ),\quad
S_B=\{B\}\cup(V(H_{AB})\cap BC^\circ).
$$
They are disjoint, and $C\notin H_{AB}$, by exclusion of the easy cases. A cut separating $S_A,S_B$ crosses at least one edge of $AB$. It has exactly one crossing edge if and only if that edge is a permissible location for changing the arc color: all attached off-cycle components are monochromatic, and forced components lie on their required sides. This equivalence follows directly by coloring the two pieces of the arc and then all components meeting it. Define the other two arc graphs and anchor sets symmetrically.

If every arc graph admits a one-edge anchor cut, combine their three chosen crossing locations. Components touching two arcs receive their common forced color, terminal components their terminal color, and free single-arc components their local color. This defines a whole-graph three-partition crossing exactly three cycle edges, contradicting the four-edge inequality. Thus some arc graph, say $H_{AB}$, has anchor min-cut at least two.

We require two edge-disjoint anchor paths, one starting at $A$ and one ending at $B$. Here is a direct flow justification of the endpoint refinement. Replace each undirected edge by both unit-capacity orientations, forbid entering $S_A$ and leaving $S_B$, and join a super-source to each $S_A$ and each $S_B$ to a super-sink with capacity two. Send one unit along the original $AB$ arc; the minimum-cut lower bound permits a second residual augmentation. Choose a simple augmenting path, which cannot cancel the first super-source edge into $A$ or the first edge from $B$ into the super-sink. Cancel opposing flows, remove cycles and decompose the resulting integral flow. This yields the required two paths, with no internal anchor.

If the distinguished start and end belong to different paths, write them $A\to w$, $z\to B$. Append the entire $BC$ arc to the first and $AC$ to the second. Their edges are disjoint, and each connects all three marks. If they belong to the same path, write the two paths $P:A\to B$ and $Q:z\to w$. If $z=A$ or $w=B$, the previous case applies after reassigning paths. Otherwise $z\in AC^\circ$, $w\in BC^\circ$. Their interiors avoid the other two arcs. If $P,Q$ share a vertex, split each at one such vertex and form disjoint connected subgraphs from the two opposite pairs of halves, appending respectively $BC$ and $AC$. If disjoint, $Q$ must touch the interior of the old $AB$ arc: otherwise its edges all lie in a single off-cycle component touching all three open arcs (or a terminal and its opposite arc), one of the excluded cases. To see the attachment to the old $AB$ arc, recall every component used by $H_{AB}$ touches that closed arc. 

Traverse the old $AB$ arc to find a path connector from $P$ to $Q$ with interior avoiding both. Its edge set and $Q$ avoid the new common cycle $P\cup AC\cup BC$, except at attachment vertices. Together they exhibit one off-cycle component of the new cycle that meets all three open arcs, or contains $A$ or $B$ and meets its opposite arc. One of the easy cases now applies. This concludes the binary witness proof.

The proof gives sufficient Boolean local tensors over every coefficient ring, while Section 2 proves necessity. This is the written common-cycle proof; the independent Lean graph development uses a different rooted-support characterization proved by terminal paths and signed-flow arguments. The formalized conclusion is the same, but the present individual graph-proof steps should not be mistaken for corresponding named Lean lemmas. 

## 4. Rounding arbitrary integer widths

Suppose a positive integer vector $D$ satisfies the necessary product cuts, without assuming it is feasible. Replace widths $1,2,3,\ge4$ by respectively $0,1,1,2$ binary lanes. Denote this baseline graph by $H$. A separating cut in $H$ with at most one lane has original product at most three; hence all its separating cuts have at least two lanes.

If every three-partition has at least four lanes, Section 3 gives a realization of the baseline dimensions in $\{1,2,4\}$, which serve as both required plans. Otherwise use the articulation recursion of Section 3. Every local cut or partition bound transfers: color other pieces with the articulation color, and note that original dimension-one edges do not affect products. Parallel lanes of a width-at-least-four edge are always in the same piece. Two-anchor pieces already satisfy their binary conditions. Only the central three-anchor piece can still violate a three-partition inequality.

In that piece, any violating partition crosses exactly three lanes: the two-cut conditions, summed over the three regions, give at least six boundary incidences. Each region then has exactly two boundary incidences, with one edge joining each pair of regions. Call such a partition bad. The theta and easy-cycle constructions of Section 3 cannot exist, since their feasibility would force the four-lane condition. There is therefore a common cycle, and its off-cycle components are of the safe types used in Section 3.4.

Every bad partition crosses exactly one edge of each terminal arc and no off-cycle edge. For each arc let its permissible set consist of those edges admitting a one-edge anchor cut in the associated arc graph. Conversely, any choice of one edge in each of the three permissible sets yields a bad partition, since shared components have consistent forced colors and free components touch only one arc. This Cartesian product description is crucial. The sets are nonempty because a bad partition exists.

A permissible edge must come from original dimension two or three: a parallel twin would necessarily cross the same partition. Choose, on each arc, a permissible edge of minimum original dimension $m_{AB},m_{AC},m_{BC}\in\{2,3\}$. Their combined partition has exactly the original product $m_{AB}m_{AC}m_{BC}$, since every other crossing width is one. The product is at least 16. As $2\cdot2\cdot3=12<16$, at least two minima are three. On each of those two arcs every permissible edge is a trit.

Choose two of these different arcs, and call their disjoint sets of permissible original edges $S,T$. In plan zero, give each trit of $S$ a second lane (dimension four). In plan one do the same for $T$. Other widths retain their baseline values. Each old bad partition gains at least one crossing lane; already satisfied cuts cannot become worse. Hence both plans satisfy the binary conditions. Compose them with the baseline plans on the other articulation pieces.

On a trit, the product of the two new widths is at most $4\cdot2=8<9$, since the upgraded sets are disjoint. On every other edge it is at most the square of its original width. Thus
$$
D_e^{(0)}D_e^{(1)}\le D_e^2
$$
for every edge. Taking logarithms and multiplying by nonnegative tariffs shows
$$
L(D^{(0)})+L(D^{(1)})\le2L(D).
$$
At least one of the feasible plans costs no more than the original vector. This establishes the rounding claim independently of whether the input was itself feasible.

If no original edge has dimension three, the baseline directly satisfies all three-partition bounds: any violating partition would cross exactly three lanes from three original dimension-two edges, giving product eight, impossible. Since the baseline widths are componentwise no larger than the original widths, its realization can be padded by zero on unused labels. The fixed-width sufficiency claim follows.

It also follows that minimizing over feasible arbitrary integer dimensions, over integer product-cut vectors, or over the finite set of binary cut vectors has the same minimum. In particular, the minimum is attained even with zero tariffs.

## 5. Exact metric formula

Define
$$
\begin{aligned}
F(A,B,C)=\min_{U,V,W,X\in V}\bigl(&d(A,U)+d(U,B)+d(U,W)\\
&+d(A,V)+d(V,C)+d(V,W)\\
&+d(B,X)+d(C,X)+d(W,X)\bigr).
\end{aligned}
$$
For fixed $W$, the other three auxiliary vertices minimize independently, yielding $F=\min_W[s(A,B,W)+s(A,C,W)+s(B,C,W)]$.

**Upper bound.** Select a minimizing quadruple. Route each of the nine abstract butterfly edges along a shortest path between the corresponding graph vertices. If several routes use one original edge, pack their independent bit labels into a single wire of dimension $2^m$, where $m$ is the number of routes using it. At internal path vertices use separate copy constraints for each lane; at butterfly roles use the predicates of Section 3.1. Coincident roles cause no difficulty: retain the virtual bit variables of the logical construction and sum their internal constraints locally. For any external labeling, the contraction is exactly the original butterfly contraction because this merely changes which finite sum is evaluated first. In particular there is exactly one global satisfying assignment when the three letters agree, and none otherwise. This argument does not assume disjoint paths or distinct auxiliary vertices. Its cost, counting every lane separately, is the nine-distance expression. Hence the unrestricted optimum is at most $F$. The rounding theorem guarantees that an optimal plan can also be chosen with widths at most four.

**Lower bound.** Start from any feasible vector. By Section 4 it can be replaced by a feasible binary-lane vector of no greater cost. Apply the structured binary witness theorem; its witness uses only its available lanes, whose tariffs are all nonnegative.

If the witness is two terminal-spanning trees with costs $T_0,T_1$, take a median $v$ of the cheaper tree. Then $\sum_{Z\in\{A,B,C\}}d(Z,v)\le\min(T_0,T_1)$, because the tree median branches are edge-disjoint. Place $U,V,W,X$ all at $v$, to obtain $F\le2\min(T_0,T_1)\le T_0+T_1$.

Otherwise the witness is a central butterfly at anchor positions $A_0,B_0,C_0$ with two lanes joining each physical terminal to its anchor. Each of the nine logical butterfly paths costs at least the distance between its endpoint roles. Each arm costs at least twice the distance from its physical terminal to its central anchor. Applying the triangle inequality to the two logical edges incident to each central anchor replaces it by its physical terminal, adding at most twice that arm distance. The resulting nine-distance expression bounds $F$ above by the witness cost. Therefore $F\le L(D)$ in both cases. Combined with the upper bound this proves Theorem A.

When all marks coincide, $F=0$. When precisely two distinct vertices $a,b$ occur, the two-lane path realization has cost $2d(a,b)$, and the preceding proof also applies. Alternatively, the repeated-position Steiner medians and triangle inequality give the same formula immediately. Zero tariffs do not invalidate the shortest-path or median arguments.

**Algorithm and complexity.** Compute all-pairs shortest-path distances (Floyd–Warshall uses $O(n^3)$ arithmetic operations). For each $W$, scan all vertices for each of its three Steiner medians, totaling $O(n^2)$ operations after distances. Thus the optimum and a minimizing nine-edge embedding are computable in $O(n^3)$ arithmetic operations, besides input reading and output construction. For rational tariffs, ordinary exact rational arithmetic also yields polynomial bit complexity. The claim for arbitrary specified real tariffs is in the real-arithmetic comparison model. The packing construction gives compact local predicate descriptions of optimal unrestricted tensors; explicitly listing large dense tensor tables is a separate output-size issue. The rounding construction gives a capped-width optimum, but the cubic numerical computation itself is not a claim that every explicit witness table is polynomial in size.

## 6. A fixed-capacity mixed-width obstruction

We now prove that the integer product cuts cannot be used as a fixed-capacity feasibility criterion when dimension three is allowed.

### 6.1 Graph and cuts

Take vertices $A,B,C,X,Y$ and exactly six edges:
$$
D_{AX}=D_{AY}=D_{XY}=D_{BC}=2,\qquad D_{XB}=D_{YC}=3.
$$

For bipartitions, fix the color of $A$ to zero; list $(B,C)$ as rows and $(X,Y)=(00,01,10,11)$ as columns. The crossing products are:

| $(B,C)$ | 00 | 01 | 10 | 11 |
|---|---:|---:|---:|---:|
| 01 | 6 | 8 | 72 | 24 |
| 10 | 6 | 72 | 8 | 24 |
| 11 | 9 | 12 | 12 | 4 |

For a three-partition fix $A,B,C$ to colors $0,1,2$ respectively, and use $X$'s color as row, $Y$'s as column:

| $X\backslash Y$ | 0 | 1 | 2 |
|---|---:|---:|---:|
| 0 | 18 | 72 | 24 |
| 1 | 24 | 24 | 16 |
| 2 | 72 | 144 | 24 |

The tables enumerate all allowed partitions, not only connected ones. Thus the minima are exactly 4 and 16.

### 6.2 Algebraic reduction

Work over an arbitrary field $K$. Suppose a realization exists. Let $i,j,k,l\in\{0,1\}$ index $AX,AY,XY,BC$ respectively, and $u,v\in\{0,1,2\}$ index $XB,YC$. Write the five local tensors as $A(a,i,j)$, $X(i,k,u)$, $Y(j,k,v)$, $B(b,u,l)$, $C(c,v,l)$.

The physical flattening at $A$ forces $A(a,(i,j))$ to be an invertible $4\times4$ matrix. Define
$$
P_i(b,(k,l))=\sum_u B(b,u,l)X(i,k,u),\qquad
Q_j((k,l),c)=\sum_v Y(j,k,v)C(c,v,l).
$$
Inverting the $A$ matrix shows that the four $P_iQ_j$ form a basis of diagonal $4\times4$ matrices: the prescribed contractions for the four physical values of $a$ are the four diagonal matrix units.

Put $V=K^2$ for the $k$ index and $L=K^2$ for the $l$ index. For each $b=a$ select a row $p_a\in(V\otimes L)^*$ of one $P_i$ and a column $q_a\in V\otimes L$ of one $Q_j$, with $p_aq_a=1$ after rescaling. Such a nonzero diagonal pairing exists because the slice products span all diagonal matrices. Off-diagonal vanishing gives $p_aq_b=\delta_{ab}$. Consequently the four $p_a$ and four $q_a$ are dual bases, and
$$
\sum_a q_ap_a=I_{V\otimes L}.
$$
Every row $p_{a,i}$ of each $P_i$ is a scalar multiple $\alpha_{ai}p_a$, as its other three dual pairings vanish. Every column $q_{a,j}$ of $Q_j$ is $\beta_{aj}q_a$. The vectors
$$
F_a=\alpha_a\otimes\beta_a,\qquad
\alpha_a=(\alpha_{a0},\alpha_{a1}),\quad
\beta_a=(\beta_{a0},\beta_{a1})
$$
are independent in $K^2\otimes K^2$: the diagonal coordinate of $P_iQ_j$ at $a$ is $\alpha_{ai}\beta_{aj}$, and the matrix of all four diagonal coordinates is invertible. In particular both factors of every $F_a$ are nonzero.

The $3\times4$ map with coefficients $X(i,k,u)$ has a nonzero kernel vector $r=(r_{ik})$. Regard its entries as a nonzero map $R:K^2\to V$, $ (R\alpha)_k=\sum_i r_{ik}\alpha_i$. For every $a,l$,
$$
0=\sum_{i,k}r_{ik}P_i(a,(k,l))
  =\sum_k (R\alpha_a)_k\, p_a(k,l).
$$
Thus $p_a$ annihilates $(R\alpha_a)\otimes L$. Likewise the kernel of the $Y$ compression gives a nonzero map $S:K^2\to V^*$ such that every covector of $(S\beta_a)\otimes L^*$ annihilates $q_a$. Both maps have rank one or two.

### 6.3 Excluding all ranks

**Both rank two.** In a two-dimensional vector space the annihilator of a nonzero line has dimension one. The preceding constraints imply
$$
p_a=s_a\otimes t_a,\quad q_a=w_a\otimes z_a
$$
with nonzero factors, $s_a$ spanning the annihilator of $R\alpha_a$, and $w_a$ spanning the kernel of $S\beta_a$. Projectively, $s_a$ is the image of $\alpha_a$ under a fixed invertible linear map, and $w_a$ is the image of $\beta_a$ under another. For example, coordinate quarter-turn $(x_0,x_1)\mapsto(-x_1,x_0)$ identifies a vector with its annihilating covector; it is invertible in characteristic two as well.

Define $M_a=w_as_a\in\operatorname{End}(V)$ and $N_a=z_at_a\in\operatorname{End}(L)$. The four $M_a$ form a basis, since they are the images of the independent $F_a$ under fixed invertible transformations and nonzero per-coordinate scalings. The dual completeness identity becomes
$$
\sum_a M_a\otimes N_a=I_V\otimes I_L.
$$
Expanding $I_V$ in this basis and comparing coefficients forces every $N_a$ to be a scalar multiple of $I_L$. Yet each $N_a$ is a nonzero rank-one map, whereas a scalar identity has rank zero or two. Contradiction.

**One rank one, the other rank two.** Suppose $R$ has rank one. Let $I=\{a:\alpha_a\in\ker R\}$. Independence of the $F_a$ gives $|I|\le2$, since all such vectors lie in a two-dimensional tensor-product subspace. For $a\notin I$, $p_a$ lies in $\operatorname{Ann}(\operatorname{im}R)\otimes L^*$, also of dimension two. Independence of the $p_a$ gives $4-|I|\le2$, so $|I|=2$, and the complementary $p_a$ span that subspace. By duality, $q_a$ for $a\in I$ belongs to $\operatorname{im}R\otimes L$. If $S$ is invertible, the first tensor factors of these two $q_a$ encode $\beta_a$ up to invertible linear transformation and scale, as above. Both first factors lie on the same fixed line $\operatorname{im}R$; hence the two corresponding $\beta_a$ are proportional. Their $\alpha_a$ also lie on the same line, $\ker R$, so their $F_a$ are dependent. Contradiction. The case of $R$ invertible and $S$ rank one is symmetric, exchanging vectors and covectors.

**Both rank one.** Define $J=\{a:\beta_a\in\ker S\}$. By the symmetric argument $|J|=2$, and $q_a$ for $a\notin J$ lies in the fixed two-dimensional subspace $\ker(\operatorname{im}S)\otimes L$. We already have $q_a\in\operatorname{im}R\otimes L$ for $a\in I$.

If $|I\cap J|=2$, two $F_a$ lie on the same line $\ker R\otimes\ker S$, impossible. If $|I\cap J|=1$, there is one $q_a$ in the intersection of the two fixed subspaces above; it is nonzero, so their first-factor lines coincide. Then the three $q_a$ indexed by $I\cup J^c$ belong to a single two-dimensional subspace, contradicting independence. Finally, if $I\cap J=\varnothing$, then $I\cup J$ consists of all four indices, so every $F_a$ lies in
$$
(\ker R\otimes K^2)+(K^2\otimes\ker S),
$$
whose dimension is $2+2-1=3$. This again contradicts independence.

All possible ranks have been excluded. No division by two was used, and all choices and dimension arguments are valid over every field. Residue-field reduction establishes impossibility over every nonzero commutative ring.

### 6.4 Why this does not contradict the optimum formula

The two width vectors that replace $(D_{XB},D_{YC})=(3,3)$ by respectively $(4,2)$ and $(2,4)$, retaining all other widths, satisfy the binary cut conditions. Their cut inequalities can be checked by substituting the new widths into the same finite enumeration as Section 6.1. These two plans have geometric mean no greater than the original mixed vector at each edge. Thus they achieve the unrestricted cost inequality while neither is componentwise dominated by the trit vector. Fixed-width feasibility and unrestricted price comparison are genuinely different.

## 7. Examples and relation to other tensor costs

### 7.1 Triangle, tree and butterfly

For a unit-tariff triangle on the three distinct terminal vertices, two vertices can be joined to a fixed terminal by two units of capacity each, giving cost four. The three-partition lower bound already gives four, so $\Delta_4$ costs exactly four bits. For a graph that is itself a tree, every edge of the minimal terminal subtree separates marked vertices, requiring dimension at least four. Thus the cost is twice the subtree tariff. These two examples show respectively the role of the three-partition bound and the usual tree-based upper bound.

The tree-based bound is not universally exact. Consider the nine-edge butterfly of Section 3.1, six outer edges of tariff 2 and three inner spokes of tariff 1. The minimum terminal-spanning tree tariff is 8, whereas the exact copy-tensor logarithmic cost is 15, by the companion all-weights theorem. Equivalently, subdivide each outer edge once and give all 15 resulting edges unit tariff. Independent finite cut certificates and the explicit bit construction verify cost 15, strictly below tree routing cost 16. This graph and its related Steiner integrality-gap numbers $8$ versus $7.5$ are known in the Steiner-tree relaxation literature [6]; the graph and basic butterfly topology are not claimed as new.

### 7.2 Pairwise correlation and the perimeter lower bound

A distinct target, denoted $\mathrm{EPR}$ in the companion development, gives each party the two bits associated with its two incident terminal pairs. Its physical coefficient is the product of three equality predicates, one per pair. Write
$$
P=d(A,B)+d(A,C)+d(B,C).
$$
Its exact logarithmic price is $P$: route the three independent pair bits on shortest paths, packing overlaps. To see the lower bound, it suffices to show that every resource vector $x_e=\log_2D_e$ with separating-cut capacity at least $r$ costs at least $rP/2$. For EPR the flattening rank yields $r=2$.

Put $\rho_i=(d(i,j)+d(i,k)-d(j,k))/2$ for each of the three marked positions. These radii are nonnegative, satisfy $\rho_i+\rho_j=d(i,j)$, and sum to $P/2$. The open balls $B_i(t)=\{v:d(i,v)<t\}$, $0<t<\rho_i$, separate mark $i$ from the others. Integrating their cut capacities gives at least $r\sum_i\rho_i$; the integrals are finite step-function sums. For any edge $uv$, the total measure of radii at which it crosses these cuts is
$$
\sum_i|\min(\rho_i,d(i,u))-\min(\rho_i,d(i,v))|\le w_{uv}.
$$
Indeed, maximal open balls are disjoint. If endpoints lie only in one ball, the clipped distance is 1-Lipschitz; if they lie in two different balls $i,j$, the sum is $\rho_i+\rho_j-d(i,u)-d(j,v)\le w_{uv}$ by the triangle inequality across the edge. If neither endpoint lies in a ball, the sum is zero. Summing over edges proves the bound. For one repeated mark, its corresponding radii are zero and the same argument applies. This also shows $L^*(\Delta_4)\ge P$. Unlike EPR, exact one-shot $\Delta_4$ is not determined solely by the three terminal pair distances: additional Steiner-distance information matters. For instance, a star with three spokes of tariff 1/2 and a triangle with three edges of tariff 1 both have pair distances (1,1,1); their exact copy-tensor costs are 3 and 4 respectively.

### 7.3 Beyond the one-shot target

The repository separately studies exact realizations of $\Delta_Q$ with arbitrary physical alphabet $Q$. Its written asymptotic-cost theorem (not part of the finite $\Delta_4$ Lean statement) gives, for each integer $r\ge1$,
$$
\frac{rP}{2}\le\log_2 \mu(G,2^r)\le
 P\left(\frac r2+\frac{11}{2}\sqrt r+2\log_2(r+1)+21\right),
$$
where $\mu$ is the minimum multiplicative cost. Thus the normalized high-copy logarithmic cost approaches $P/2$. Its lower bound is the preceding radius argument with $r$ from flattening rank $2^r$; its upper bound uses a triangle of pairwise label resources, an exact integer helper-filter construction, and routing through the graph. See the linked independent written proof for the full construction and quantitative constants. That appendix also states a fixed-resource asymptotic theorem, using the local-connectivity-preserving hypergraph splitting-off theorem of Bérczi, Chandrasekaran, Király and Kulkarni [5]. Its integer filtering core is formalized, but the arbitrary-$Q$ theorem and splitting-off argument are not claimed to be fully formalized by the present fixed-$\Delta_4$ development. These asymptotic results are contextual rather than assumptions in Theorems A–C.

## 8. Relation to previous work and limits of the claim

The butterfly is a standard motivating network-coding construction; network information flow and linear coding are developed in [1,2]. The present model is instead a static undirected tensor contraction with a prescribed exact physical tensor. The proof of sufficiency uses unique Boolean label assignments, not a claim that arbitrary linear codes over the coefficient ring solve an arbitrary network tensor problem.

The quantum max-flow/min-cut literature [3] already studies when a tensor-network flattening rank equals a cut product and includes failures of general cut-product sufficiency. Here the target is a specified three-party diagonal tensor and not merely a maximal-rank matrix; the mixed-width example satisfies both flattening bounds and the stronger three-region inequality. We do not claim that mixed-integer-dimension obstructions, or the particular result as a matter of publication priority, are unknown in the literature.

Terminal Steiner-tree packing [4] supplies important comparisons. Two disjoint spanning trees are one witness type in this paper, but the butterfly witness is another, so the classification is not a claim that the binary inequalities force a two-tree packing. Local-connectivity-preserving splitting-off [5] also does not by itself preserve the exact three-region inequality used in the one-shot theorem. The graph-tensor and asymptotic conversion setting of [7] provides context for the separate high-copy results. Neither asymptotic conversion nor classical Steiner approximation is used as a substitute for exact finite feasibility.

The principal mathematical claim in this manuscript is the combination of the exact cost formula, the trit-free fixed-width characterization, the rounding inequality and the specific all-field obstruction, in the stated finite undirected ordinary-wire model. Academic novelty, generalization to more than three physical parties, arbitrary target tensors, directed networks, and noncommutative coefficient rings remain outside the scope of the theorem. No assertion is made that the continuous cut relaxation is exact.


## 9. Machine verification and reproducibility

The theorem statements were developed with companion Lean formalizations. The proof in this manuscript is a readable mathematical derivation; it need not follow the same decomposition of lemmas as the code. In particular, the formal graph witness uses a terminal-path/signed-flow argument, and the fully formal trit rank proof uses a uniform signed-permutation argument rather than this manuscript's rank case split. They establish the same mathematical conclusions.

**Pinned source records.** All links point at immutable commits, not mutable branch heads.

| Result | Source and scope |
|---|---|
| Main exact $\Delta_4$ cost and cut relaxations | [Unconditional exact formula and fixed-width theorems](https://github.com/gyx267/z4-tree-wiring-lean/tree/86b81a0095043e3e3c10bf9feb8a5b99110ba098/finite-graph/metric-formula). Endpoints in the namespace TriangleGap.Branch.Placement: weighted_D4_exact, weighted_D4_cut_relaxations_exact, lower_productCuts, unit_witness, fits_binary_iff and fits_no3_iff. The latter two cover respectively binary-lane feasibility and positive integer dimensions with no width three. No unproved structural graph premise remains. The literal weighted_D4_exact and weighted_D4_cut_relaxations_exact endpoints assume Connected N; the manuscript removes components with no terminal and states the disconnected-terminal impossibility separately. The exact-cost endpoint includes an attained actual 1/2/4-valued realization; the cut-relaxation endpoint includes a minimizing integer lane vector. The fixed-width endpoints are not restricted to connected graphs. |
| Binary witness, common-cycle and rounded-cost written proof | [Binary D4 proof](https://github.com/gyx267/z4-tree-wiring-lean/blob/b8f1111372495c944a91bc9ea355275c3a89b597/finite-graph/binary-d4/README.md), [Optimization](https://github.com/gyx267/z4-tree-wiring-lean/blob/b8f1111372495c944a91bc9ea355275c3a89b597/finite-graph/binary-d4/Optimization.md). |
| Earlier conditional metric bridge (historical) | [Conditional release](https://github.com/gyx267/z4-tree-wiring-lean/tree/c7cf52f66f971eb3b7d736a15334664e7789d760/finite-graph/metric-formula). The structural witness premise was explicit in this stage. It is not the final unconditional statement. |
| All-field five-vertex trit obstruction | [Formal ordinary-wire obstruction](https://github.com/gyx267/z4-tree-wiring-lean/tree/9c60fedf1e5cdf5c1dc2692fe1a6caa947af679e/finite-graph/trit-cut-obstruction). The endpoint Mixed.Five.obstruction combines attained cut minima with impossibility; Mixed.Five.ordinary_impossible covers ordinary wires at the grouped widths. |
| Weighted EPR and Steiner medians | [Weighted metric](https://github.com/gyx267/z4-tree-wiring-lean/tree/f1931675a7d47b8e91ed041926dcac4353018a19/finite-graph/weighted-metric). |
| Butterfly all tariffs and strict tree gap | [Butterfly theorem](https://github.com/gyx267/z4-tree-wiring-lean/tree/fa84851ecafc58ae43c33393424cab1c8fd97d7f/finite-graph/butterfly). |
| Arbitrary-alphabet asymptotic results | [Written asymptotic appendix and formal integer filter](https://github.com/gyx267/z4-tree-wiring-lean/tree/04cf75adfa98e524c418698479b431f598633458/finite-graph/asymptotic-copy). These are not unconditional arbitrary-Q Lean endpoints. |
| Splitting-off limitation | [Terminal partition obstruction](https://github.com/gyx267/z4-tree-wiring-lean/tree/d58a958c7614f36996177529e2f62acf132a0a28/finite-graph/splitting-obstruction). |

The toolchain is Lean 4.19.0 with Mathlib commit c44e0c8ee63ca166450922a373c7409c5d26b00b. The branch replay scripts compile their pinned source lists in fresh output directories with warnings as errors and strict trust settings. The independent replay checker screens for admitted propositions, unauthorized axioms and unsafe declarations and checks safe project declarations in the kernel. Its accepted axioms are the usual Lean foundational ones: propext, Classical.choice, and Quot.sound. This is machine verification of the exact formal statements and dependencies, not independent peer-reviewed approval of the manuscript or a literature-priority certificate.

The trit obstruction's recorded strict fresh replay completed with **27 modules, 916 safe declarations, 530 theorem declarations and zero warnings**, with only the three standard axioms. The explicit cut enumeration and every-field impossibility are included in this scope; the separate 14-endpoint elementary core is supplemental.

The exact-cost development's full clean strict fresh replay completed with **39 modules, 1,205 safe declarations, 759 theorem declarations and zero warnings**, with only the three standard axioms. All nine public signature and axiom checks passed. These are the recorded checks of the unconditional source tree, not accumulated historical counts; the two replay counts overlap in shared dependencies and should not be summed.

The repository branches are intentionally independent. To reproduce the formal checks, use the exact indicated source trees, their SHA256 manifests, and the replay command in each README. The example cut tables in Section 6 can independently be reproduced by enumerating $2^4$ binary colorings with $A=0$, excluding those with $A=B=C$; and by enumerating the $3^2$ assignments to $X,Y$ with the terminals fixed to distinct colors. The comparison of optimization and fixed-width feasibility does not depend on empirical searches.

## 10. References

1. R. Ahlswede, N. Cai, S.-Y. R. Li, R. W. Yeung, “Network information flow,” *IEEE Transactions on Information Theory* 46(4), 1204–1216 (2000). [DOI](https://doi.org/10.1109/18.850663).
2. S.-Y. R. Li, R. W. Yeung, N. Cai, “Linear network coding,” *IEEE Transactions on Information Theory* 49(2), 371–381 (2003). [DOI](https://doi.org/10.1109/TIT.2002.807285).
3. S. X. Cui, M. H. Freedman, O. Sattath, R. Stong, G. Minton, “Quantum Max-flow/Min-cut,” *Journal of Mathematical Physics* 57, 062206 (2016). [DOI](https://doi.org/10.1063/1.4954231), [arXiv:1508.04644](https://arxiv.org/abs/1508.04644).
4. M. Kriesell, “Edge-disjoint trees containing some given vertices in a graph,” *Journal of Combinatorial Theory, Series B* 88(1), 53–65 (2003). [DOI](https://doi.org/10.1016/S0095-8956(02)00013-8).
5. K. Bérczi, K. Chandrasekaran, T. Király, S. Kulkarni, “Splitting-off in Hypergraphs.” [arXiv:2307.08555](https://arxiv.org/abs/2307.08555).
6. B. Filipecki, M. Van Vyve, “Stronger path-based extended formulation for the Steiner tree problem.” [DOI](https://doi.org/10.1002/net.21901); see Fig. 2(b) and Table 1 in the [author manuscript](https://arpi.unipi.it/retrieve/744b91ac-f443-4f42-bc5a-266876362309/Steiner%20tree%20problem_manuscript.pdf).
7. P. Vrana, M. Christandl, “Entanglement distillation from Greenberger-Horne-Zeilinger shares,” *Communications in Mathematical Physics* 352, 621–627 (2017). [DOI](https://doi.org/10.1007/s00220-017-2861-6), [arXiv:1603.03964](https://arxiv.org/abs/1603.03964).

## Appendix A. 中文概览（阅读指引，不代替证明）

研究的问题不是一般的黎曼猜想或所有张量网络，而是一个非常明确的有限图优化问题：在任意无向图上，使用不同维数的普通连线，让三个指定位置精确地共享同一个四值变量，怎样使总成本最低？

设每条边的单位价格为 $w_e$，维数为 $D_e$，成本按 $\sum_e w_e\log_2D_e$ 计。结论是：依赖整张图的精确最优值可以通过九条逻辑蝴蝶网络连线的最短路嵌入得到，只需计算图上最短路和三个点的最小距离和。固定一个中心 $W$，分别计算 $A,B,W$、$A,C,W$、$B,C,W$ 的最小距离和，再对所有 $W$ 取最小值。这使原来似乎需要搜索任意整数维数和局部张量的优化问题，变成了三次时间复杂度的图算法。

证明的重要环节是区分两件事：

- 固定边维数时，所有两区域割的维数乘积至少为 4、所有三终端分区的乘积至少为 16 是必要条件。在没有维数 3 的情况下，它们还是充分条件。
- 如果允许优化时重新分配维数，这两个条件对最低成本是精确的。即使原有维数中有 3，也可以构造两套仅用 1、2、4 的可行配置，其中至少一套的总成本不高于原配置。这不代表原配置本身可行。

一个只有五个顶点的反例说明差别：四条二维边、两条三维边，同时满足上述两种割条件，却不能在任何非零交换环上实现目标。证明不是有限实验：通过矩阵分解、对角基和二维空间的秩分类，逐一排除所有可能。另有 Lean 形式化版本，适用于任意域，再通过极大理想的剩余域推广至任意非零交换环。

数学结果的边界也应明确：这里证明的是三终端四值对角张量的特殊精确问题，而不是所有张量、所有终端数量或一般网络编码问题。文献中已有蝴蝶网络、Steiner 树松弛和一般的割秩反例。本稿为 AI 完成的研究整理，已经过项目内证明与形式化核验；是否达到学术原创、新颖或发表标准，仍需要独立的文献核查和同行评议。
