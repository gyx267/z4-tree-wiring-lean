# Two ternary bonds and one forbidden five-block image

*An exact fixed-dimension criterion for three-terminal four-letter copying*

**AI-developed research note for independent human review.** This answers the [specific question](https://github.com/gyx267/z4-tree-wiring-lean/blob/52078ec24923f369dac5eb1a230766bcb85e6aa2/paper/NextQuestion.zh.md) posed after the earlier manuscript. The proof below uses the earlier binary and five-vertex theorems. Its scope is independent of the six-vertex computation. It makes no claim of historical priority.

## 1. Statement

Use the ordinary model of [Exact three-terminal GHZ wiring, §§1–2](https://github.com/gyx267/z4-tree-wiring-lean/blob/52078ec24923f369dac5eb1a230766bcb85e6aa2/paper/ThreeTerminalD4.revised.md). Let $G$ be a finite undirected multigraph with three **distinct** marked vertices. Each edge $e$ has positive integer dimension $D_e$. The same internal label in $\{0,\ldots,D_e-1\}$ is seen by both ends. Each mark has a physical letter in $\{0,1,2,3\}$. A fit over a ring $R$ consists of one table at each vertex, depending on its incident labels and its physical letter if present. Summing their product over all internal labels must give $\Delta_4(a,b,c)=\mathbf 1_{a=b=c}$.

A **product cut** requires a crossing product at least 4 for every partition into two blocks separating the marks, and at least 16 for every partition into three blocks with one mark per block. Crossing products include each edge between different blocks once.

Define $C_5$ on marked vertices $A,B,C$ and helpers $X,Y$ by

$$
D_{AX}=D_{AY}=D_{XY}=D_{BC}=2,\qquad
D_{XB}=D_{YC}=3.
$$

Every other pair has dimension one. A **five-block image** assigns all vertices to five nonempty blocks named $A,B,C,X,Y$ and takes the product of crossing dimensions for each unordered block pair. There is one mark in each of $A,B,C$, in any order. No connectivity is required within a block. We say an image is dominated by $C_5$ if each of its ten dimensions is at most the indicated dimension, including the four unit dimensions.

**Theorem.** Suppose at most two edges have dimension exactly three. Over any nontrivial commutative ring with identity the following are equivalent.

1. The network fits $\Delta_4$.
2. All product cuts hold and there is no five-block image dominated by $C_5$.
3. All product cuts hold and there is no five-block image equal to $C_5$.

The remaining dimensions may be arbitrary positive integers other than three. In particular the theorem covers two trits and all other widths in $\{1,2,4\}$. No extra connectedness assumption is needed. Width-one edges and loops can be ignored. The condition counts dimension-three edges **before** any optional bundling. A missing trit can be represented by a dummy loop when discussing cuts.

Two earlier results are used as inputs.

* [B, binary sufficiency](https://github.com/gyx267/z4-tree-wiring-lean/blob/86b81a0095043e3e3c10bf9feb8a5b99110ba098/finite-graph/metric-formula/FixedWidths.lean#L82). [Every fit obeys both product cuts](https://github.com/gyx267/z4-tree-wiring-lean/blob/86b81a0095043e3e3c10bf9feb8a5b99110ba098/finite-graph/metric-formula/LowerPrice.lean#L16). For dimensions $2^{k_e}$ with $k_e\in\{0,1,2\}$, the two lane bounds 2 and 4 suffice. The constructive implication works over commutative semirings. The three positions in this input may coincide.
* [C, fixed five-vertex obstruction](https://github.com/gyx267/z4-tree-wiring-lean/blob/9c60fedf1e5cdf5c1dc2692fe1a6caa947af679e/finite-graph/trit-cut-obstruction/TritObstruction.lean#L136). $C_5$ has no fit over any of the stated rings.

A fit descends to every image by summing over the labels internal to each block and grouping the others. It then extends to larger dimensions by zero padding. C therefore proves the obstruction in (2). Together with necessity in B this gives $1\Rightarrow2\Rightarrow3$. We prove $3\Rightarrow1$.

In fact under the product cuts any dominated image already equals $C_5$. Pull back partitions of the five blocks. The split $\{A\},\{B,X\},\{C,Y\}$ has product at most $2^4=16$, forcing all four binary bonds to attain their bounds. The split $\{A,X,Y\},\{B\},\{C\}$ then requires $2D_{XB}D_{YC}\ge16$. Both remaining dimensions must be three.

## 2. A critical partition

Replace each width $1,2,3,\ge4$ temporarily by $0,1,1,2$ parallel **bit lanes**, respectively. Write $s$ for the number of crossing lanes. Every two-block terminal cut has $s\ge2$, because one lane alone has original dimension at most three. If every three-block terminal partition has $s\ge4$, B and padding finish the proof.

Otherwise fix **any** three-block terminal partition with $s<4$. The three individual boundaries each have at least two lanes and their sum is $2s$. Thus $s=3$ and each boundary has exactly two. Solving the three degree equations gives exactly one lane between every pair of blocks. A two-lane edge cannot occur there. Each interface therefore has a single nonunit wire of dimension two or three. The product is at least 16. With at most two trits the three dimensions must be $3,3,2$, of product 18. Both trits are on the boundary. All internal wires now have dimensions one, two or at least four.

Relabel the blocks and their terminals so the trits meet the central block $U$ containing mark $A$. Denote the outer blocks containing $B,C$ by $V,W$. Write the endpoints of the two trits as $p\in U,p_B\in V$ and $q\in U,p_C\in W$. The bit between $V,W$ has endpoints $q_B,q_C$. Endpoints of different wires within a block may coincide with each other or with the mark.

~~~text
               U  (mark A)
             p             q
             | 3         3 |
            p_B           p_C
       V  (mark B)     W  (mark C)
            q_B ----2---- q_C
~~~

Each block now has one terminal and two ports. All internal cuts and paths below are taken in the lane graph **induced on that block**.

## 3. What the global cuts imply inside a block

**Lemma 1.** In every block, every internal cut separating its mark from one of its trit ports has at least two lanes. In each outer block the bit port belongs to the component of its mark.

*Proof.* Consider the side $S$ of an internal cut that omits the mark.

* If $S$ contains both ports, the complementary part of that block, isolated against everything else, contains the mark and has no nonunit external wire. Its crossing product is precisely the internal product, at least four.
* If $S$ contains just a trit port, move $S$ into the block at the opposite end of this trit. No mark moves. No other nonunit interface has an endpoint in $S$. The new three-block product is $18P/3=6P$, where $P$ is the internal cut product. Hence $P\ge3$. Internally there are no trits, so $P\ge4$. In either case at least two lanes cross.
* If $S$ contains just a bit port, move it across that interface. Now the product is $9P\ge16$, so $P\ge2$ and at least one lane crosses. Together with the first case this proves the claimed connectivity.

When a port coincides with the mark the corresponding separation is impossible, as required. $\square$

**Lemma 2.** Either the central block admits a binary fit for three four-letter positions $A,p,q$, or $G$ has a five-block image equal to $C_5$.

*Proof.* Any separating two-cut of the three positions separates the mark from at least one trit port, so Lemma 1 gives two lanes. If all its three-block terminal partitions have at least four lanes, apply B, including when positions coincide.

Otherwise the same boundary sum as in §2 gives exactly one lane between each pair of the three new blocks. They contain $A,p,q$ separately. Name them $A,X,Y$ in that order and keep the two outer blocks intact as $B,C$. There is no trit internal to $U$. Consequently each of those three single lanes is one original dimension-two wire, with no other nonunit wire on its interface. The original external wires give $XB,YC,BC$ of dimensions $3,3,2$ respectively. This is exactly the required image. $\square$

Under condition (3) only the fit alternative remains. A central fit acts as a distributor of **arbitrary functions** of the common letter. For functions $s,t$ to the two trit alphabets, sum the two auxiliary physical indices $i,j$ locally against the indicators for $s(i)=u,t(j)=v$. The resulting block table is

$$
\sum_{i,j}\Delta_4(a,i,j)\mathbf1_{s(i)=u}\mathbf1_{t(j)=v}
=\mathbf1_{s(a)=u}\mathbf1_{t(a)=v}.
$$

If either index is at the mark or both are at one vertex, all the indicated finite sums still belong to one local table.

## 4. Distributing a trit and a bit in the outer blocks

**Lemma 3.** Let $b$ be an outer mark, $P$ its trit port and $Q$ its bit port. Under Lemma 1, write the physical letter as $2x+y$, $x,y\in\{0,1\}$. For every function $f:\{0,1,2,3\}\to\{0,1,2\}$ this block realizes

$$
\mathbf1_{u=f(2x+y)}\mathbf1_{r=x}
$$

on its trit and bit labels $u,r$.

*Proof.* If $b\ne P$, the edge form of Menger's theorem gives two edge-disjoint paths from $b$ to $P$. If $b=P$ take two empty paths at that vertex. Since $Q$ is in the same component, choose a shortest unweighted path from $Q$ to the union of their vertices. It may have length zero. No edge of it belongs to either original path, since it stops at the first vertex of the union.

Send $x$ on a path containing the meeting point, and $y$ on the other. Copy $x$ along the new branch to $Q$. At $P$ both bits are available, so impose $u=f(2x+y)$. Impose $r=x$ at $Q$. A vertex shared by both main paths has separate arguments for the two lanes. The branch uses a local equality on the chosen bit. Empty paths and coincident ports impose the same relations directly. Pin all unused lanes. Every allowed physical letter has exactly one internal assignment and forbidden outputs have none. Two lanes in the same original wire use the first four labels as pairs of bits. Extra labels are rejected. $\square$

Only the elementary two-path case of edge Menger is needed. For completeness, orient one unit copy of each undirected lane both ways, route one path, and augment in the residual graph. If augmentation fails, the set reachable from the source gives a cut of capacity one. After augmentation cancel opposite uses of the same lane, delete flow cycles and extract two paths. Thus sharing vertices never costs an extra lane.

## 5. The final three tables

Choose the following functions of a letter. Each column is a wire function, with $r$ on the outer bit, $s$ on the $U,V$ trit and $t$ on the $U,W$ trit.

| Letter | $r$ | $s$ | $t$ |
|---:|---:|---:|---:|
| 0 | 0 | 0 | 1 |
| 1 | 0 | 1 | 0 |
| 2 | 1 | 1 | 2 |
| 3 | 1 | 2 | 1 |

By Lemma 2 use $(s(a),t(a))$ at $U$. By Lemma 3 use $(r(b),s(b))$ at $V$ and $(r(c),t(c))$ at $W$. These are exactly the three pair projections of the $(2,3,3)$ indicator construction in [§7.1 of the preceding manuscript](https://github.com/gyx267/z4-tree-wiring-lean/blob/52078ec24923f369dac5eb1a230766bcb85e6aa2/paper/ThreeTerminalD4.revised.md).

A compatible pair of outer rows must have the same $r$. For $r=0$ the two trit values lie in $\{0,1\}$, and the only allowed central pairs there are $(0,1),(1,0)$. For $r=1$ they lie in $\{1,2\}$, where the only central pairs are $(1,2),(2,1)$. In each case the three rows have the same letter. Conversely every common letter gives exactly one triple of boundary labels. The contraction therefore equals $\Delta_4$ over every allowed ring. This proves the theorem. $\square$

## 6. Consequences and limits

* Given a product-feasible input in the stated class, **one** critical partition suffices. If the central test passes, the tables above fit the whole graph, ruling out any forbidden image. If it fails, its three new blocks give an explicit negative certificate. There is no need to optimize the original choice of partition.
* A polynomial decision method follows directly. In the baseline graph, enumerate sets of three lanes whose deletion puts the three marks in distinct components. Each critical partition has such a deletion set. Conversely assign each remaining component to its own marked block, assigning unmarked components arbitrarily. At most three lanes cross and the two-cut bounds force exactly three. Apply the same test to $U$. With $n$ vertices and $m$ edges there are at most $2m$ lanes. Straight enumeration takes $O((m+1)^3(n+m))$ elementary graph operations. To check the product-cut premise first, test for a one-lane or zero-lane separating cut by single deletions and connectivity, then check the original dimensions on every separating triple. For such a triple all three deleted lanes must cross the resulting partition. Thus the crossing product in the original widths is determined by the deletion set. Values above four can be treated as four for these tests.
* In particular failure in this class is independent of the characteristic or the presence of zero divisors in the nonzero commutative coefficient ring. The proof uses no lifting from a residue field.
* The hypothesis on ternary edges matters to the proof. With more such edges an internal single lane may carry dimension three, and a critical partition could have three ternary interfaces. The argument does not classify those instances, larger copy alphabets, border restrictions or asymptotic rates.

The [six-vertex certificate study](README.md) independently checks the prediction in a finite domain. It has no role as a proof of the unrestricted vertex count. The underlying binary theorem and five-vertex obstruction have their own [formal scopes](../../paper/Verification.md). This note presents a mathematical proof, with a [separate account of the formal checks](LeanScope.md). AI performed the derivation, implementation and drafting. Human authors must verify the arguments, prior work and provenance before assuming responsibility for a submission.
