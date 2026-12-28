# Exact three-terminal GHZ wiring on undirected graphs

*An integer cut theorem, a shortest-path formula and a minimal mixed-dimension obstruction*

**AI-developed research draft for human review.** The earlier manuscript is preserved separately. Section 8 identifies the formal statements, the additional arguments in this revision and the limits of the verification.

## Abstract

How much edge dimension is needed to copy one four-valued symbol exactly to three specified positions? We allow arbitrary local tensors over any nonzero commutative ring with identity. An edge of positive integer dimension $D_e$ costs $w_e\log_2 D_e$ with $w_e\ge 0$. The unrestricted minimum on a finite undirected multigraph is the minimum, over a common vertex $W$, of the sum of three Steiner tree costs, one for $W$ and each pair of positions. An optimum uses only dimensions $1,2,4$. Two types of product inequalities determine the same minimum over integer dimensions. At prescribed dimensions they characterize feasibility if dimension three is absent. A five-vertex network shows precisely how optimization and pointwise feasibility can differ. It meets both bounds and fails over every field, hence over every such ring. We also show that any such failure requires at least five vertices, six edges and two edges of dimension three.

## 1. Model and statements

A wire of dimension $D$ carries one label in $[D]=\{0,\ldots,D-1\}$. Let $G=(V,E)$ be a finite undirected multigraph. Three **positions** are placed at vertices $A,B,C$, with repetitions allowed. Each has a separate physical index in $[4]$. A local table $T_v$ over a nonzero commutative unital ring $R$ has as arguments the physical indices at $v$ and one label for each incident edge. The positive integer vector $D$ *fits* if

$$
\sum_{i\in\prod_{e\in E}[D_e]}\ \prod_{v\in V}
T_v\big((a,b,c)|_v,i|_v\big)
=\Delta_4(a,b,c)=\mathbf{1}_{a=b=c}
$$

for every physical input. The restriction sign on the tuple means retaining exactly the positions at the vertex. An edge has the same label at both ends. A loop can be summed into its local table, or pinned at zero. Parallel labels bundle by multiplying their dimensions. Enlarging a label set preserves any construction by setting extra entries to zero. The displayed equality is literal. There is no limit or normalization.

Over the complex numbers this is the standard local restriction of a graph tensor made of unnormalized EPR pairs to $\mathrm{GHZ}_4$ on the marked parties. A helper has a scalar output. When positions coincide their outputs lie at one party. For the restriction formalism and folding vertices together see Christandl et al. [RT, §§2.2, 3.1, 5.1, Lemma 4]. We use its finite sum formulation to work over rings. The task fixes a particular output tensor, in contrast to maximizing a matrix rank over an input-output cut [QMF].

For a partition $\pi$ of $V$, let $\delta\pi$ consist of edges with ends in different blocks, counted once. Blocks need not be connected. We impose **product cuts**

$$
\prod_{e\in\delta\pi}D_e\ \ge\
\begin{cases}
4 &\text{for two blocks, each containing a position},\\
16 &\text{for three blocks, each containing a position}.
\end{cases}
\tag{1}
$$

The second family is empty when positions coincide. **Lane cuts** for $k_e\in\{0,1,2\}$ require the sum of crossing $k_e$ to be at least two and four respectively. They are (1) for $D_e=2^{k_e}$. A lane is an independent bit label.

Let $L(D)=\sum_e w_e\log_2 D_e$ for real tariffs $w_e\ge 0$. If the marked vertices are separated by components, (1) fails for every $D$ and there is no feasible price. Otherwise work on their component. Components with no positions contribute only scalar factors that can be absorbed at a marked vertex. Conversely they can contribute one by pinning labels. They can use unit widths at an optimum. For cuts one can extend a partition by assigning each extra component to a single block.

Write $d$ for shortest-path distance using **all** edges of the terminal component with lengths $w_e$, independently of the chosen dimensions. For any three vertices put

$$
s(x,y,z)=\min_v\{d(x,v)+d(y,v)+d(z,v)\}.
$$

This is the minimum cost of a tree containing the three vertices. Three shortest paths to $v$ give a connected union of at most the displayed cost. Conversely the median of three vertices in a tree splits their minimal subtree into edge-disjoint branches. Repeated arguments contribute separately and zero lengths are allowed.

**Theorem A (unrestricted price).** When the marked vertices lie in one component, define

$$
F=\min_W\{s(A,B,W)+s(A,C,W)+s(B,C,W)\}.
\tag{2}
$$

Then

$$
\min_{D\text{ fits}} L(D)
=\min_{D\text{ satisfies (1)}} L(D)
=\min_{k\text{ satisfies lane cuts}}\sum_e w_e k_e
=F .
$$

The first two minima range over positive **integer** dimensions. A fitting vector with entries in $\{1,2,4\}$ attains all three minima, using its binary logarithms in the third.

**Theorem B (fixed dimensions and rounding).** Fitting implies (1). If no edge has dimension three, the converse holds. More generally each vector satisfying (1) admits two fitting vectors $D^{(0)},D^{(1)}$ with entries in $\{1,2,4\}$ and

$$
D^{(0)}_eD^{(1)}_e\le D_e^2\qquad(e\in E).
\tag{3}
$$

One of the plans may raise an individual dimension. The two plans work simultaneously for all tariffs. The cheaper one can depend on the tariffs.

**Theorem C (mixed dimensions).** Take distinct vertices $A,B,C,X,Y$. The only wires are

$$
D_{AX}=D_{AY}=D_{XY}=D_{BC}=2,\qquad D_{XB}=D_{YC}=3 .
\tag{4}
$$

Both bounds in (1) are attained, yet this vector fails to fit over any allowed ring.

![The butterfly with edge tariffs and the five-vertex graph with prescribed dimensions](D4Networks.svg)

*Figure 1. Filled vertices are terminals. The numbers in (a) are tariffs for the example in Section 7.2. Those in (b) are wire dimensions in (4).*

Sections 2–4 prove B, Section 5 proves A and Section 6 proves C. Section 7 proves a size bound for C and identifies the graph optimization associated with two bits.

## 2. Folding and a saturated triangle

Reducing all entries modulo a maximal ideal preserves every finite contraction and the target. Thus it suffices for necessity to work over an arbitrary field $K$. A two-block flattening is a sum of at most $\prod_{e\in\delta\pi}D_e$ outer products, indexed by crossing labels. The target has rank four, witnessed by the four constant assignments on each side. This proves the first bound.

For three blocks, contract within each block and bundle each pair of boundary label sets. This gives the usual matrix multiplication tensor $\langle p,q,r\rangle$ as resource, with one output at each corner. Order the three dimensions as $p\le q\le r$. Each pair product is at least four. If $pqr<16$, then $p=q=2$ and $r=2$ or $3$. Indeed $p=1$ forces $q,r\ge4$, while $p\ge2,q\ge3$ gives at least 18.

**Prior result and scope.** Christandl, Lucia, Vrana and Werner [CLVW, §5.1, pp. 15–16] explicitly state that $\langle2,2,3\rangle$ degenerates to $\mathrm{GHZ}_4$ but has no such exact restriction in their complex setting. This is in the discussion after Proposition 15. The proposition itself treats equal bonds. In their construction following (30), four triples with sum five survive. Kopparty, Moshkovitz and Zuiddam [KMZ, Thms. 5.1 and 6.1] give, for $e\le h\le l$ in their algebraically closed field setting,

$$
\underline Q(\langle e,h,l\rangle)
=\operatorname{GR}(\langle e,h,l\rangle)
=eh-\left\lfloor\frac{\max(e+h-l,0)^2}{4}\right\rfloor .
$$

Here $\underline Q$ is border subrank. The values at $(2,2,2)$ and $(2,2,3)$ are 3 and 4. The former excludes an exact four-level output. The latter leaves the exact question open by this test. The next elementary argument supplies the obstruction uniformly in the characteristic.

**Saturation lemma.** If a corner has adjacent dimensions $p,q$ with $pq=4$ and the triangle fits $\Delta_4$, its opposite dimension $r$ is at least four.

*Proof.* The first corner is a square matrix from the pair $(i,j)$ to the physical letter $a$. It has rank four by the physical flattening. The other two corners give $P_i\in K^{4\times r}$ and $Q_j\in K^{r\times4}$. The four diagonal matrix units are obtained by the invertible mixing of the products $P_iQ_j$ at the first corner. Thus these products form a basis of the diagonal subspace. For each coordinate $a$, choose a product with nonzero $aa$ entry. Take its row $p_a$ from $P_i$ and its column $q_a$ from $Q_j$, rescaling the row to pair to one. Every mixed product is diagonal, so $p_a q_b=\delta_{ab}$. The four columns are independent. This proves the lemma and (1). $\square$

For comparison, the exact subrank at $(2,2,3)$ is three over every field. To see the lower bound, label three letters by

$$
(0,0,0),\quad(0,1,1),\quad(1,0,2).
$$

At each corner accept a physical letter precisely on its indicated pair of incident labels. The three pair lists join to just these triples. Indeed the third coordinate determines the first two. Each equal assignment has a unique internal witness. This construction works over any allowed ring.

## 3. The binary structure theorem

Replace each edge by $k_e$ parallel unit lanes, deleting zeroes and loops, to get $H$. We need the following graph statement. All disjointness in it concerns **edges**. A support is a set of edges carrying connections between the named vertices. A connection from a vertex to itself uses no edges.

**Lemma 1 (two types of witness).** Suppose every separating two-cut in $H$ has at least two edges and every three-block terminal partition has at least four. Then $H$ contains either

1. two disjoint supports each spanning all three positions, or
2. a vertex $W$ and three disjoint supports spanning $(A,B,W)$, $(A,C,W)$ and $(B,C,W)$ respectively.

Each support can be pruned to a tree on its required vertices. In the second alternative the three medians split the supports into nine paths. These give the butterfly with a central vertex $W$ and one branching vertex per pair. Branching vertices may coincide and a path may have length zero. We require no injective embedding of the abstract vertices.

### 3.1. Interpreting a witness

Represent a letter by two bits $(x,y)$. In the first alternative copy one bit on each tree. In the second, the three trees in the displayed order carry $x$, $y$, $x\oplus y$. At $W$ impose the parity relation. At a marked position match the two corresponding bits of its letter. Any two of these three bits determine the letter. Within each tree use equality at internal vertices and pin every unused lane. Crossing trees at a vertex simply use different arguments of its table.

These are zero-one predicates in $R$. XOR is a function of labels in a two-element alphabet. It requires no hypothesis on the characteristic. For an equal assignment the used bits are uniquely determined. Any satisfying assignment forces equality of all letters. For a zero-length connection the corresponding relation is imposed at its single vertex, summing any purely local bit there. This is regrouping a finite contraction. Consequently each alternative fits. By Section 2 every such witness also forces the two stated cuts.

### 3.2. Reducing the graph

Work by induction on the number of vertices. If all positions coincide take empty supports. With two distinct vertices use two edge-disjoint paths given by edge Menger. Retain only the component with the marks.

At a cut vertex $v$, take each component of $H-v$ together with $v$ and its incident edges into the component. In a piece replace all external positions by $v$. Every required partition extends by giving the other pieces the color of $v$, so both cut bounds pass to this smaller instance. At most one piece can have three distinct marked vertices. Indeed any such piece needs at least two original positions away from $v$. In every two-vertex terminal instance take two disjoint paths. If there is no three-position piece, join the first paths and the second paths separately at $v$. If there is one, extend its witness to each external position by the two paths in the corresponding piece. For the second type of witness use one path for each of the two supports requiring that position. Empty auxiliary pieces need no edges. This proves the induction step.

We may therefore assume three distinct terminals and no cut vertex. A simple cycle through $A,B$ exists by vertex Menger, using an alternate path to the edge if $A,B$ are adjacent. If $C$ is off the cycle, the two-fan version of Menger gives two paths from $C$ to distinct cycle vertices $u,v$, internally disjoint and avoiding the cycle internally. If either closed $u,v$ arc contains both $A,B$, it gives a common cycle with the fan. Otherwise $A,B,C$ are interior to different branches of a theta graph between $u,v$. Splitting those branches at the marks gives the first alternative, with trees centered at $u$ and $v$.

### 3.3. A common cycle

Write $AB,AC,BC$ for the three closed terminal arcs of a common simple cycle $Z$. Delete its edges, retaining its vertices. Call the resulting components attachments. Two cases finish at once.

* If an attachment meets $A$ and the opposite closed arc $BC$, connect $A$ to $BC$ in the attachment and include $BC$. The other support is $AB\cup AC$. Permute the marks as needed.
* If one attachment meets all three open arcs, choose a point on each and connect them in the attachment by a tree. From its median $W$ take the three disjoint branches to the chosen points. The union of each branch with its corresponding closed arc gives the second alternative.

Exclude these cases. An attachment containing a terminal can meet only the two incident arcs. One meeting two open arcs must use their common terminal's color in any three-block partition of size three. Indeed each arc must change color once, leaving no crossing edge off the cycle. A terminal-free attachment meeting only one open arc has the two endpoint colors available, subject to the location of that change.

For $AB$, take the graph $H_{AB}$ formed by this arc and all attachments meeting it, including at its ends. In it consider disjoint sets

$$
S_A=\{A\}\cup(V(H_{AB})\cap AC^\circ),\qquad
S_B=\{B\}\cup(V(H_{AB})\cap BC^\circ).
$$

Here $C\notin H_{AB}$ by the first exclusion. A one-edge cut separating the sets must cut the arc once and keep every attachment in this graph monochromatic. Conversely a cut location is permissible whenever the two resulting arc colors extend in this way with the prescribed anchor colors. Define the other arc graphs likewise.

If each arc graph admitted such a cut, the three choices could be combined independently. An attachment touching more than one arc receives its forced color on every arc it touches. An unforced one is assigned by just one arc. This would produce a partition of size three. Hence some arc graph, say $H_{AB}$, has anchor cut size at least two.

### 3.4. Retaining the endpoints

We claim there are two edge-disjoint $S_A$–$S_B$ paths, one starting at $A$ and one ending at $B$, possibly the same path. Use both unit orientations of each edge, omit arcs entering $S_A$ or leaving $S_B$, and attach a source and sink with capacity two to each appropriate anchor. A cut of capacity less than two would have to put the entire anchor sets on their prescribed sides and thus contradict the undirected cut bound. Start with one unit along the original arc $AB$. A simple residual augmenting path cannot cancel a source or sink edge already used. Cancel opposite flows on original edges and remove cycles. Decomposing the integral flow gives the claim, with no internal anchors.

If the designated endpoints occur on different paths, append $BC$ to the path from $A$ and $AC$ to the one ending at $B$. These supports are disjoint and span the marks. Otherwise write $P:A\to B$ and $Q:z\to w$. Reassign endpoints if $z=A$ or $w=B$. In the remaining case $z\in AC^\circ$ and $w\in BC^\circ$. If the paths meet, swap their tails at a meeting point and use the preceding construction, erasing any closed detours.

If they are vertex-disjoint, $Q$ must touch the interior of the original $AB$. Otherwise it lies in one attachment meeting $z,w$ and also touching $AB$ by definition of $H_{AB}$. This would be one of the two excluded cases. Along $AB$ take a segment joining $P$ to $Q$ with interior meeting neither. It has no edge of either path, even if it consists of a single edge. In the new common cycle $P\cup AC\cup BC$ the segment and $Q$ lie off the cycle edges. Their component meets both other open arcs at $z,w$ and meets $P$ either internally or at an endpoint. The two immediate constructions of Section 3.3 now apply. This completes Lemma 1. $\square$

## 4. Two simultaneous rounding plans

Give dimensions $1,2,3,\ge4$ respectively $0,1,1,2$ baseline lanes. A two-cut of fewer than two lanes would have product at most three. A failing three-block partition must have exactly three lanes, since summing the two-cut bounds of the three blocks counts each crossing lane twice. Each block then has boundary size two, so **each pair** of blocks is joined by exactly one lane. Its original dimension is either two or three. A doubled edge could not contribute just one lane.

If no partition fails, Lemma 1 gives both plans using the baseline. Otherwise apply the cut-vertex reduction of Section 3.2 to the baseline graph. Products as well as lane counts transfer, since all other pieces can take the articulation color. Deleted unit dimensions do not affect products. Parallel twins always stay together. Two-position pieces already admit the path construction. There must remain a piece with three distinct anchors and a failing partition, for otherwise gluing would produce a fit of the entire baseline, contrary to Section 2. There is at most one such piece at each split.

In that piece a theta witness or either immediate construction would likewise contradict the failing partition. We have a common cycle as in Section 3.3. Call a partition of size three *bad*. It cuts exactly one edge on each arc. The triples of crossing edges of bad partitions form the Cartesian product of the three nonempty sets of permissible locations defined there. One direction follows by restricting the coloring. The other follows from consistency of the forced colors on shared attachments.

Choose on each arc a permissible edge of least original dimension. By independence these three minima have product at least 16. Since $2\cdot2\cdot3<16$, at least two arcs have minimum three. On each of those arcs **all** permissible edges have dimension three. In plan zero give a second lane to all permissible edges on the first such arc. In plan one do this on the other. Every bad partition is repaired in each plan, and larger cuts remain large. Use Lemma 1 and extend along the unchanged two-position pieces.

The two upgrade sets are disjoint. On a three-dimensional edge the product of new dimensions is at most $4\cdot2<9$. Elsewhere both dimensions are at most the original one. This proves (3). In particular, even **one** edge of dimension three cannot cause a failure of the baseline for an input satisfying (1). If there is at most one, pad the fitting baseline by zeroes. This proves B and the stated refinement.

## 5. Pricing the witnesses

Take any integer vector satisfying (1). Taking logarithms in (3) and using $w_e\ge0$ shows that at least one fitting binary plan costs at most $L(D)$. Apply Lemma 1 to that plan. The sum of the costs of its disjoint supports cannot exceed the cost of the plan.

For two spanning supports, each costs at least $s(A,B,C)$. At a minimizing median $v$ we have

$$
F\le s(A,B,v)+s(A,C,v)+s(B,C,v)
\le 2\big(d(A,v)+d(B,v)+d(C,v)\big)=2s(A,B,C).
$$

For the second witness, the three costs dominate $s(A,B,W),s(A,C,W),s(B,C,W)$ individually. Thus $F$ is a lower bound in every case.

Conversely, choose a minimizer $W$ in (2) and an optimal tree for each term. Use the three pair labels $x,y,x\oplus y$ of Section 3.1. Where two trees overlap, store both labels in one four-valued wire. Where all three overlap, store $x,y$ and reconstruct $x\oplus y$ at both ends. This is lossless on satisfying assignments because the tree equalities transport the relation at $W$ throughout the three trees. Decoding an edge recovers a unique assignment of its three virtual labels and conversely. The edge cost is at most its multiplicity times $w_e$. This fitting, capped construction therefore costs at most $F$. Necessity in (1) proves equality in A.

If all positions coincide the answer is zero. If just two vertices $a,b$ occur, it is $2d(a,b)$. With $m$ edges and $n$ vertices, reading and minimizing parallel lengths, computing all-pairs shortest paths and scanning three medians for each $W$ takes $O(m+n^3)$ real arithmetic and comparison operations, with $O(n^2)$ work after distances. Rational tariffs give polynomial bit complexity by exact arithmetic, for instance after clearing denominators. Dense local tensor tables can be large. The construction outputs trees and local predicates without enumerating their full tables.

## 6. Why the five-vertex network fails

### 6.1. The cut data

For (4) fix $A$ at color zero. First take columns $(X,Y)=00,01,10,11$ and rows $(B,C)=01,10,11$. Then fix $(A,B,C)=(0,1,2)$ and index rows and columns by $X$ and $Y$ in order $0,1,2$. Multiplying exactly the crossing dimensions gives

$$
P_2=\begin{pmatrix}6&8&72&24\\6&72&8&24\\9&12&12&4\end{pmatrix},
\qquad
P_3=\begin{pmatrix}18&72&24\\24&24&16\\72&144&24\end{pmatrix}.
$$

Their minima are four and sixteen. Replacing the two dimensions $(3,3)$ by $(4,2)$ or $(2,4)$ gives the same minima and two fitting vectors by B. Each replacement exceeds one prescribed dimension.

### 6.2. Saturation gives two dual bases

Assume a fit over a field $K$. Use bits $i,j,k,\ell$ on $AX,AY,XY,BC$ and three-valued labels $u,v$ on $XB,YC$. Denote the tables by their vertex names. Set

$$
\begin{aligned}
P_i(b,(k,\ell))&=\sum_u B(b,u,\ell)X(i,k,u),\\
Q_j((k,\ell),c)&=\sum_v Y(j,k,v)C(c,v,\ell).
\end{aligned}
$$

The physical flattening at $A$ again forces its $4\times4$ matrix to be invertible. Thus the four $P_iQ_j$ form a basis of the diagonal matrices. As in Section 2 choose a row $p_a$ and a column $q_a$ for each $a$ with $p_a q_b=\delta_{ab}$. Here the internal space indexed by $(k,\ell)$ has dimension exactly four. Hence the two families are dual bases and $\sum_a q_a p_a=I_4$.

Every row $a$ of $P_i$ annihilates the other three $q_b$, and similarly for columns of $Q_j$. Thus

$$
P_i(a,-)=\alpha_{ai}p_a,\qquad
Q_j(-,a)=\beta_{aj}q_a .
$$

The four products $\alpha_a\otimes\beta_a$ form a basis of $K^2\otimes K^2$, since their entries are the diagonal coordinates of the four independent products $P_iQ_j$. In particular all factors are nonzero.

### 6.3. The two compressions cannot coexist

We use column coordinates $p_a^\ell=(p_a(k,\ell))_k$ and $q_a^\ell=(q_a(k,\ell))_k$. Transposes are algebraic, with no conjugation. Because $X$ compresses four pairs $(i,k)$ into three coordinates $u$, there is a nonzero $2\times2$ array $M$ such that $\sum_{i,k}M_{ki} X(i,k,u)=0$ for every $u$. Likewise obtain $N\ne0$ from $Y$. Substituting the factorization above gives

$$
(M\alpha_a)^\top p_a^\ell=0,\qquad
(N\beta_a)^\top q_a^\ell=0 .
\tag{5}
$$

Let $J(x_0,x_1)=(-x_1,x_0)$. For every nonzero vector $x$, its annihilator under the coordinate pairing is spanned by $Jx$, also in characteristic two. Move $M,N$ onto the columns in (5). Since $\alpha_a,\beta_a$ are nonzero, there are scalars $t_{a\ell},z_{a\ell}$ with

$$
M^\top p_a^\ell=t_{a\ell}J\alpha_a,\qquad
N^\top q_a^\ell=z_{a\ell}J\beta_a.
$$

This works even for singular $M,N$. Transposing the dual-basis identity and taking its $(\ell,m)$ block now yields

$$
\sum_a t_{a\ell} z_{am}(J\alpha_a)(J\beta_a)^\top
=\delta_{\ell m}M^\top N .
\tag{6}
$$

The four outer products form a basis of the $2\times2$ matrices. Write $c_a$ for the coordinates of $M^\top N$ in that basis. Coefficient comparison for all $\ell,m$ in (6) gives $t_a z_a^\top=c_a I_2$. The left side has rank at most one. Therefore every $c_a=0$, so $M^\top N=0$.

Since $M\otimes N$ is a nonzero map, it cannot kill every basis vector $\alpha_a\otimes\beta_a$. Fix $a$ with $x=M\alpha_a\ne0$ and $y=N\beta_a\ne0$. We have $x^\top y=0$. By (5), $p_a^\ell$ and $q_a^\ell$ are multiples of $Jx$ and $Jy$. But $(Jx)^\top(Jy)=x^\top y=0$. Summing the pairings over $\ell$ gives $p_aq_a=0$, contradicting $p_aq_a=1$. The residue-field argument proves C. $\square$

The obstruction occurs after two separate compressions. Folding $X$ into $B$ and $Y$ into $C$ gives the feasible triangle $(2,2,4)$. Section 7 explains why **every** proper folding of (4) is feasible.

## 7. Two consequences of the structure theorem

The arguments in this section are written consequences. They have no separate Lean endpoints in the cited snapshots.

### 7.1. Minimum size of a counterexample

**Proposition 2.** Any instance satisfying (1) that fails to fit has at least five vertices, at least six edges and at least two edges of dimension three. Instance (4) attains all three bounds.

*Proof.* The last bound follows from Section 4. Positions must occupy three distinct vertices, since with at most two distinct vertices the two-cut bound supplies two baseline paths whenever needed. Bundle parallel edges and ignore loops and dimensions one.

We first prove sufficiency on at most four vertices. Add an isolated helper $H$ for the three-vertex case. If the baseline passes the lane cuts we are done. Otherwise take a bad partition and rename so $H$ is on the side of $A$. By Section 4 there is a single edge of dimension two or three between each pair of blocks. Thus $BC$ is present. Each of $B,C$ has exactly one link to $\{A,H\}$, of dimension two or three. The only remaining possible edge is $AH$.

* If both links end at $A$, ignore $H$.
* If both end at $H$, then $D_{AH}\ge4$ by the cut isolating $A$. Carry the full letter to $H$ and use $H$ as the first corner.
* If just one ends at $H$, say $BH$, replace $AH,HB$ in series by a label of dimension $\min(D_{AH},D_{HB})$, treating an absent edge as dimension one. The product of this minimum with $D_{AC}D_{BC}$ is at least 16 by the two partitions putting $H$ with $A$ and with $B$. Equality along the two wires transmits that smaller label.

In every case we obtain a triangle of product at least 16 with all three dimensions at most three. In increasing order they dominate $(2,3,3)$. An explicit four-letter construction there uses the triples

$$
(0,0,1),\quad (0,1,0),\quad (1,1,2),\quad (1,2,1).
$$

Apply the pair-list predicates of Section 2. With the first coordinate fixed at zero, the other two belong to $\{0,1\}$ and their permitted pairs are $(0,1),(1,0)$. With first coordinate one they belong to $\{1,2\}$ and the permitted pairs are $(1,2),(2,1)$. There are exactly four witnesses. This proves the vertex bound.

For the edge bound, choose a failing instance satisfying (1) with the fewest edges, breaking ties by fewest vertices. The simplifications above preserve both the cuts and failure. Remove isolated helpers. A helper of degree one may be deleted, and a helper of degree two may be suppressed using the smaller of its two dimensions. Indeed every partition of the reduced graph extends with the same crossing product by placing the helper at the appropriate neighbor. Any reduced fit lifts by pinning or relaying a label. A terminal of degree one has incident dimension at least four. Move its position to its neighbor and delete the leaf. Each reduced partition extends with the leaf in the neighbor's block, and a reduced fit lifts by transmitting the full letter to that neighbor. None of these reductions is possible by minimality. An isolated terminal would violate (1). Consequently the three terminals have degree at least two and at least two helpers each have degree at least three. The degree sum is at least twelve. $\square$

A folding merges vertices, retaining all physical positions and grouping the crossing labels. A partition of the folded graph pulls back with exactly the same crossing product. Hence every proper folding of (4) satisfies (1) on at most four vertices and fits. In particular the five-vertex failure cannot be certified by a failed exact restriction on a smaller folded graph. This statement concerns unrestricted local maps after folding.

### 7.2. The relation to Steiner rooted orientations

**Proposition 3.** For distinct $A,B,C$ the two lane cuts are equivalent to orientability of the lane multigraph with two arc-disjoint paths from $A$ to $B$ and two from $A$ to $C$. Disjointness is required separately for each destination.

*Proof.* In such an orientation each set missing the root and containing a destination needs two entering arcs. For a three-block partition, count entering arcs for the two nonroot blocks separately. They are disjoint, giving four crossings. Conversely orient the two trees of Lemma 1 away from $A$. In the other alternative orient the $ABW$ and $ACW$ trees away from $A$ and the $BCW$ tree away from $W$. To $B$ use the path in $ABW$ and the walk through $W$ in $ACW$ followed by $BCW$. They are disjoint, and any detours can be erased. Interchange $B,C$ for the other destination. Orient any unused lanes arbitrarily. $\square$

In the bidirected cut relaxation for Steiner tree [FV, §1.1], put a nonnegative weight $z_{uv}$ on each oriented copy of each edge, with $z_{uv}+z_{vu}\le1$ per edge. Require incoming weight at least one for each set missing $A$ and containing $B$ or $C$. Minimize $\sum_{e=uv}w_e(z_{uv}+z_{vu})$. **Restricting all arc values to half-integers gives optimum $F/2$.** An oriented lane contributes $1/2$ to its direction. Conversely, doubling a half-integral solution gives at most two lanes per edge and meets the two required counts by the incoming-cut argument. Apply A. Whether the unrestricted continuous optimum is always the same requires a separate argument. An orientation alone specifies no causal schedule for a communication protocol.

For example take a six-cycle $A,U,B,X,C,V,A$ with tariff two on every cycle edge. Add spokes $WU,WV,WX$ of tariff one. This is the familiar instance in [FV, Fig. 2(b), Table 1]. Its minimum spanning cost for the terminals is eight. Formula (2) gives fifteen, beating the price sixteen of two independent tree copies. The corresponding half-integral value $7.5$ is already recorded for the continuous relaxation on this example. The finite checks accompanying this revision enumerate all 512 edge subsets and all $3^9$ capped lane vectors.

## 8. Relation to the literature and scope of formal checking

The matrix multiplication example in Section 2 is a precedent for failure of exact restriction at maximal border subrank. Its dimensions already violate the three-block product bound ($12<16$). Instance (4) passes that bound. Common-base quantum max-flow equals quantum min-cut for the rank objective [QMF, Thm. 3.8]. The same work gives an $8$ versus at most $7$ rank gap for mixed dimensions [QMF, Ex. 3.15]. Neither statement as written tests the three-party diagonal output here. The many-copy GHZ rate in [VC, Thm. 1] is a different invariant. A unit-bit triangle has edge connectivity two but fails (1).

The numerical lane thresholds already occur in undirected multicast. Li and Li [LL, §III, Thm. 3] bound throughput by partition strength. For three members and unit lanes, strength at least two gives exactly the counts two and four. The tensor necessity of the three-block bound here uses the saturation lemma. The lower bounds of [AY, §III.A] concern integral, half-integral and fractional tree packing. At terminal connectivity two the stated integral guarantee gives one tree. In a directed acyclic network [JM, §5] studies the butterfly when coding beats a single routing tree. Our graph initially has no orientations. Its witnesses can share vertices and are used in a static contraction. For Steiner rooted orientations [KL, Thm. 1.1] gives a general sufficient condition of connectivity $2k$. [BHIS, Thm. 1.1] already gives a decision algorithm for fixed $k$ and a fixed number of destinations. Our consequence concerns $k=2$ and two destinations, with explicit cuts and a half-integral cost formula. These comparisons give no priority guarantee.

**Formal correspondence.** Two immutable source families are relevant.

* [Metric sources, 86b81a0](https://github.com/gyx267/z4-tree-wiring-lean/tree/86b81a0095043e3e3c10bf9feb8a5b99110ba098/finite-graph/metric-formula). Assume a connected ordinary incidence graph, nonnegative real tariffs and a nontrivial commutative ring. The theorem `weighted_D4_exact` includes an attained fit with dimensions $1,2,4$. The companion `weighted_D4_cut_relaxations_exact` gives a minimizing lane plan and compares it with all product-cut vectors. The cut lower bound `lower_productCuts` has no coefficient parameter. Section 1 supplies the component reduction in prose. The fixed-width equivalences `fits_binary_iff` and `fits_no3_iff` require no connectivity. The lane counts are at most two. `Lower.round_both` yields two cut plans, with fitting supplied separately. `Witness` describes supports with a pointwise usage bound. The Lean proof uses signed flows and terminal paths. The common-cycle argument here is an alternative proof.
* [Mixed sources, 9c60fed](https://github.com/gyx267/z4-tree-wiring-lean/tree/9c60fedf1e5cdf5c1dc2692fe1a6caa947af679e/finite-graph/trit-cut-obstruction). `Mixed.Five.obstruction` gives both attained minima and impossibility on (4) over nontrivial commutative rings. `Mixed.Five.ordinary_impossible` covers arbitrary ordinary layouts of exactly those grouped widths. The linear algebra in `Mixed.rank_false` is over fields. Section 6 follows its projection argument.

The historical verification records report successful kernel replays of 39 and 27 modules respectively. The dependency lists overlap. This revision checked the pinned source fingerprints, statements and recorded outputs, and independently checked the finite examples. It did not recompile Lean. Propositions 2 and 3, the complexity discussion and the literature comparisons are outside those formal endpoints. The accompanying literature audit and verification notes give the precise scope.

**Disclosure.** AI performed the mathematical development, source comparison, drafting and computational checks in this version. The manuscript awaits independent review. A human taking authorship must check the mathematics and citations, establish the provenance and significance of the contributions, follow any applicable disclosure requirements and take responsibility for the final text. No human endorsement, peer review or publication is implied.

## References

- **[AY]** A. Al-Bashabsheh and A. Yongacoglu. [On the Capacity Bounds of Undirected Networks](https://arxiv.org/pdf/0804.4455v1). 2008, §III.A.
- **[BHIS]** K. Bérczi, F. Hörsch, A. Imolay and T. Schwarcz. [Fixed-Parameter Tractability and Hardness for Steiner Rooted and Locally Connected Orientations](https://arxiv.org/pdf/2511.02081v1). 2025, §§1.2 and 4.
- **[CLVW]** M. Christandl, A. Lucia, P. Vrana and A. H. Werner. [Tensor network representations from the geometry of entangled states](https://arxiv.org/pdf/1809.08185v3). 2020, §5.1.
- **[FV]** B. Filipecki and M. Van Vyve. [Stronger Path-based Extended Formulation for the Steiner Tree Problem](https://arpi.unipi.it/retrieve/744b91ac-f443-4f42-bc5a-266876362309/Steiner%20tree%20problem_manuscript.pdf). Author manuscript, §1.1, Table 1 and Figs. 2–3. [Published version](https://doi.org/10.1002/net.21901).
- **[JM]** W. Janssen and E. D. Manley. [Classifying Networks for Network Coding](https://micsymposium.org/mics_2011_proceedings/mics2011_submission_25.pdf). 2011, §5.
- **[KL]** T. Király and L. C. Lau. [Approximate Min-Max Theorems of Steiner Rooted-Orientations of Hypergraphs](https://cs.uwaterloo.ca/~lapchi/papers/ori-conf.pdf). Conference version, Thm. 1.1.
- **[KMZ]** S. Kopparty, G. Moshkovitz and J. Zuiddam. [Geometric rank of tensors and subrank of matrix multiplication](https://arxiv.org/pdf/2002.09472v3). *Discrete Analysis*, 2023, article 1, §§2, 5–6.
- **[LL]** Z. Li and B. Li. [Network Coding in Undirected Networks](https://iqua.ece.toronto.edu/papers/ciss04.pdf). 2004, §III, Thm. 3.
- **[QMF]** S. X. Cui, M. H. Freedman, O. Sattath, R. Stong and G. Minton. [Quantum Max-flow/Min-cut](https://arxiv.org/pdf/1508.04644v3). 2016, §3.
- **[RT]** M. Christandl, V. Lysikov, V. Steffan, A. H. Werner and F. Witteveen. [The resource theory of tensor networks](https://arxiv.org/pdf/2307.07394v3). 2024 version, §§2.2, 3 and 5.
- **[VC]** P. Vrana and M. Christandl. [Entanglement distillation from Greenberger–Horne–Zeilinger shares](https://arxiv.org/pdf/1603.03964v2). 2016 version, Thm. 1.
