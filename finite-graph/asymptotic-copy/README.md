# Three-terminal copy tensors: asymptotic minimum cost and fixed-resource capacity

AI-developed mathematical appendix. Theorems A and B below are mathematical proofs, not complete Lean statements. Their exact integer helper-filtering core is formalized separately in `Filter.lean` (see Section 7). The companion verifier is finite arithmetic and coefficient testing, not a substitute for a proof or a claim of priority.

## Setting and statements

Let $R$ be a nonzero commutative ring with identity. A graph is finite, undirected, and may have parallel edges; free private loops can be absorbed into local tables. Each edge $e$ has dimension $D_e$, a positive integer, and the convention for edge contraction is the sum over the single shared label. Three designated terminals $A,B,C$ each have a physical letter in $[Q]$; all other sites have a singleton physical alphabet. This appendix extends the physical alphabet to arbitrary finite $Q$; the existing repository Lean model fixes `Letter = Fin 4`, so neither Theorem A nor Theorem B is a consequence of that already formalized model without this extension. The target is
$$
    D_Q(x_A,x_B,x_C)=\mathbf 1[x_A=x_B=x_C].
$$
The terminals may coincide, in which case a local table reads all physical letters at that vertex. All coefficients in the constructions below are 0 or 1; the constructions themselves also work over commutative semirings. The ring hypothesis is used for the lower bounds.

For edge rates $w_e\ge 0$, put
$$
 C_w(D)=\prod_e D_e^{w_e},\qquad
 \mu_w(G,Q)=\min\{C_w(D): D_Q\text{ is realizable}\}.
$$
Assume the marked vertices belong to one connected component. For each $Q\ge 1$ a realization exists by a tree spanning the marked vertices. The minimum exists: any feasible cost bound leaves finitely many choices of positive-integer widths on the strictly positive-rate edges. The zero-rate edges, however wide, do not affect the objective, so one can minimize over the finitely many feasible positive-rate width patterns.

Write
$$
 P_w=d_w(A,B)+d_w(A,C)+d_w(B,C)
$$
for the perimeter in the nonnegative weighted shortest-path pseudometric.

**Theorem A (variable-width asymptotic price, with an explicit error bound).** For every integer $r\ge 1$,
$$
 \frac{rP_w}{2}\ \le\ \log_2\mu_w(G,2^r)\
 \le\ P_w\left(\frac r2+\frac{11}{2}\sqrt r+2\log_2(r+1)+21\right).
$$
In particular
$$
 \lim_{r\to\infty}\frac{\log_2\mu_w(G,2^r)}{r}=\frac{P_w}{2}.
$$
The proof of this theorem is self-contained apart from elementary graph facts and uses no hypergraph splitting-off result.

For a second problem, fix nonnegative integer bit capacities $k_e$; the $n$-fold resource has edge widths $D_e=2^{nk_e}$. Here widths are resources provided in advance, not variables in a new optimization. Let $Q_n$ be the largest positive integer $Q$ for which the $n$-fold resource realizes $D_Q$. For at least two distinct terminal locations let
$$
 \lambda=\min_{S:\;S\text{ separates two marked locations}}\sum_{e\in\delta(S)}k_e.
$$

**Theorem B (fixed-resource terminal capacity).** For at least two distinct terminal locations,
$$
 \lim_{n\to\infty}\frac{\log_2 Q_n}{n}=\lambda .
$$
The proof for three distinct terminal locations uses the local-connectivity-preserving hypergraph splitting-off theorem of Bérczi, Chandrasekaran, Király and Kulkarni. It is not merely the all-vertices minimum-cut theorem: cuts enclosing no designated terminal do not enter $\lambda$.

If all terminals coincide, arbitrary $D_Q$ is one local table with every edge width unrestricted or one; $\mu_w=1$ and the fixed-resource $Q_n$ has no finite maximum. If there are exactly two distinct sites, the target reduces to equality of two letters with an additional local check for repeated letters. For Theorem B, Menger's theorem on the multigraph of binary lines gives $\lambda$ edge-disjoint paths between the two sites and a direct realization of $D_{2^{n\lambda}}$. If $\lambda=0$, any split between terminal locations has only dimension-one crossing edges; the lower bound below implies $Q_n=1$. If disconnected terminal locations have no connecting graph path at all, there is no variable-width realization for $Q>1$; the finite-distance statement of Theorem A excludes that case. Extra disconnected components with no terminals can use width one or fixed zero labels. For the lower bound, their contraction is a scalar independent of the terminal letters and can be absorbed into the local table at any vertex of the terminal component; its other edge factors have cost at least one. Thus we may first delete all such components (or equivalently truncate their infinite center distances at the finite radii in Section 2).

## 1. The cut inequality over the coefficient ring

For a partition separating at least one physical terminal letter from the others, condition on the $N=\prod_{e\in\delta(S)}D_e$ crossing labels and sum over internal labels independently on the two sides. This gives a factorization of the corresponding physical flattening through $R^N$. After fixing the repeated letters on each side to the same input, this flattening contains the $Q\times Q$ identity. Choose any maximal ideal of the nonzero unital commutative ring $R$ and apply the residue-field map to all table entries. The identity stays the identity, so the ordinary field rank inequality gives
$$
  \prod_{e\in\delta(S)}D_e\ge Q .
$$
The maximal ideal is used only for the lower bound; the constructions use no residue-field lift, divisions, roots of unity or characteristic assumptions.

## 2. The weighted perimeter lower bound

Let $x_e=\log_2 D_e$. Fix a realization of $D_{2^r}$; every separating cut has $x$-capacity at least $r$. Set
$$
 \rho_i=\tfrac12(d_w(i,j)+d_w(i,k)-d_w(j,k))
 \quad(\{i,j,k\}=\{A,B,C\}).
$$
The triangle inequality gives $\rho_i\ge0$, $\rho_i+\rho_j=d_w(i,j)$, and $\sum_i\rho_i=P_w/2$. For $0<t<\rho_i$, the set
$S_i(t)=\{v:d_w(i,v)<t\}$ contains terminal $i$ and neither of the other two. (If locations coincide, the corresponding radii are zero.) Thus
$$
 \int_0^{\rho_i}\sum_{e\in\delta(S_i(t))}x_e\,dt\ \ge\ r\rho_i.
$$
Each integral is just a finite step-function sum. An edge $uv$ is counted with total length
$$
 L_{uv}=\sum_i |\min(d_w(i,u),\rho_i)-\min(d_w(i,v),\rho_i)|.
$$
The open maximal balls $d_w(i,v)<\rho_i$ are pairwise disjoint, since $\rho_i+\rho_j=d_w(i,j)$. If both endpoints belong to the same ball, or one to no ball, the distance Lipschitz inequality bounds the only potentially nonzero term by $w_{uv}$. If endpoints belong to distinct balls $i,j$, the two terms sum to
$\rho_i+\rho_j-d_w(i,u)-d_w(j,v)\le w_{uv}$, using the path through $uv$. If neither is in a ball, the load is zero. Hence $L_e\le w_e$ for every edge, including zero-rate edges. Summing all inequalities and using $x_e\ge0$ proves
$$
 rP_w/2\ \le\sum_e x_e L_e\ \le\sum_e w_e x_e=\log_2 C_w.
$$

## 3. Binary triangle resource with explicit finite filtering

The binary triangle resource is the three-party tensor
$$
 \Theta_M=\sum_{i,j,k=0}^{M-1}|i,j\rangle_A\,|j,k\rangle_B\,|k,i\rangle_C ;
$$
when $M=2^q$ it consists of $q$ independent shared bits on each of the three pairs. Indices may be grouped by Cartesian product.

Choose an integer $g$ maximizing
$$
 H=\{(i,j,k)\in [0,M-1]^3:i+j+k=g\},\quad h=|H|.
$$
There are $3M-2$ possible sums, so $h\ge M^3/(3M-2)\ge M^2/3$. Knowing either pair of coordinates of an element of $H$ determines the third. Hence each party has an injective local projection of $H$ and an inverse on its projected set. Use any fixed enumeration of $H$.

Define integer functions
$$
\begin{aligned}
 f_A(i,j)&=i^2+2ij,\\
 f_B(j,k)&=j^2+2j(k-g),\\
 f_C(k,i)&=(k-g)^2+2(k-g)i .
\end{aligned}
$$
Their sum is $(i+j+k-g)^2$. The use of this square follows the degeneration idea of Vrana–Christandl, [Entanglement distillation from Greenberger-Horne-Zeilinger shares](https://arxiv.org/html/1603.03964v2), Eq. (5)–(6) (2016). Here we give a different exact implementation with auxiliary shared labels and 0/1 tables, not polynomial interpolation over an infinite field.

For $t\ge1$ independent blocks of $\Theta_M$, let $F_A,F_B,F_C$ be the sums of the respective $f$ values over the blocks. Since $0\le g\le3(M-1)$, all three absolute values are bounded by $Kt$ with $K=15M^2$. Supply one additional shared three-party helper label
$$
 (u,v)\in[-Kt,Kt]^2,\qquad L=(2Kt+1)^2.
$$
If encoded with $\ell=\lceil\log_2 L\rceil$ bits, use a fixed bijection between the first $L$ bit strings (as integers) and this square; every unused binary string gives a zero local table entry.

At party $A$, the local 0/1 table checks $u=F_A$; at $B$, it checks $v=F_B$; at $C$, it checks $-u-v=F_C$. Each party also checks that every local pair lies in the projection of $H$ and that its inverse tuple of $t$ elements of $H$ equals the prescribed physical output label (in any fixed enumeration of $H^t$). Equivalently, for a physical label $z$ decoded as a legal tuple of triples, party $A$ compares its local pair in each block with the first and second coordinates of the corresponding triple in $z$; party $B$ compares the second and third; party $C$ compares the third and first. No unobserved edge coordinate is consulted by a local table. The inverse on a projected set is unique by the defining sum equality, and a pair outside this set matches no output label. For a choice of triangle edge indices, the first two tests fix a unique candidate helper label, and the last test succeeds if and only if
$$
 \sum_{b=1}^t(i_b+j_b+k_b-g)^2=0
$$
as an equality of integers. This holds if and only if all block triples lie in $H$. For equal physical labels in $H^t$ there is exactly one consistent edge and helper assignment; for unequal labels there is none. Thus the contracted coefficient is exactly $D_{h^t}$, over any commutative semiring. The exponents, squares and signs in these tests are ordinary integer indexing predicates; they are not evaluated in the coefficient ring. There are no negative coefficients or hidden cancellation. Padding or projecting the common output alphabet from $h^t$ to any smaller $Q$ is a local 0/1 restriction.

The helper size satisfies, for $M=2^q$,
$$
 \ell\le 2\log_2(31tM^2)+1\le 4q+2\log_2 t+11 .
$$
Indeed $2Kt+1=30tM^2+1\le31tM^2$, and $2\log_2 31+1<11$.

### Implementing the resources on the host graph

For each pair of terminals choose a shortest weighted path and send a shared bit along it by the endpoint and intermediate equality tests. Each edge then has $2^m$ width, where $m$ counts the pair paths using that edge; overlapping paths use distinct packed bit positions. The three pair bits are precisely the resource $\Theta_2$. Each compatible signal assignment along a path is unique, and each unused edge or bit position is pinned to zero. A zero-edge path (coincident locations, not merely zero total rate) provides the shared bit at one physical site (the ports can be directly identified, or a sum can be absorbed into the local table). For three distinct terminal locations, one triangle copy costs $2^{P_w}$.

A single shared helper bit can be built along any tree connecting the terminals by equality of all incident bit ports at each used vertex. Its labels are uniquely determined by the common bit. For the variable-width price, a spanning tree of the union of two of the shortest pair paths has weight at most $P_w$, so each of the $\ell$ helper bits costs at most $2^{P_w}$. For fixed resources, if $\lambda>0$, a tree connecting the terminals exists in the positive-capacity support; each of $\ell$ extra whole copies of the resource can supply one such helper bit by using one available binary line on each tree edge and pinning all other lines to zero.

Resources are composed by multiplying edge widths, not by postulating additional free edges. For tensor-product resources and local maps, the underlying label space is the Cartesian product of the original spaces, and finite distributivity implements the desired contraction with the packed labels. The weighted products of the individual costs multiply, including in the presence of overlapping paths. The three party-local filtering tables are composed with the endpoint maps; introducing or eliminating an intermediate physical output at an original site is just local tensor composition (finite summation). None of the auxiliary shared signals is a new physical edge of the host graph.

## 4. Proof of the finite upper bound in Theorem A

For exactly two distinct sites, send the $r$ bits of the physical letter along a shortest weighted path, check equality and equal repeated letters at their site, and obtain cost $2^{r d_w}=2^{rP_w/2}$. The all-coincident case was treated above. Hence assume three distinct locations.

Take $q=1+\lceil\sqrt r\rceil\ge2$, $M=2^q$, and
$$
 t=\left\lceil\frac r{2q-2}\right\rceil .
$$
The integer bound $h\ge M^2/3\ge2^{2q-2}$ implies $h^t\ge2^r$, so use the filtering construction to realize $D_{2^r}$ after restricting the output alphabet. It uses $qt$ copies of the binary triangle resource and $\ell$ helper bits. Therefore its graph cost has logarithm at most $P_w(qt+\ell)$. The estimates
$$
\begin{aligned}
 qt+\ell
 &\le r/2+\frac{r}{2(q-1)}+5q+2\log_2 t+11\\
 &\le r/2+(11/2)\sqrt r+2\log_2(r+1)+21
\end{aligned}
$$
follow from $q-1\ge\sqrt r$, $q\le\sqrt r+2$, and $1\le t\le r+1$. This proves the explicit bound. Combined with Section 2, it proves Theorem A and the stated limit even when some distances or $P_w$ are zero.

## 5. Fixed-resource capacity via hypergraph restriction

For completeness, this section treats a different problem, with the binary capacities $k_e$ fixed in advance. We use an external graph-theoretic theorem but no complex-valued tensor operations.

For a hypergraph with integer edge multiplicities, associate one shared bit with each hyperedge copy. Its party tensor is the sum over all hyperedge labels of the product of the local incident-label basis symbols. The original graph with $k_e$ parallel binary lines per edge is precisely such a tensor. All vertex-local output maps are permitted; on elimination of an auxiliary party its local output has the singleton alphabet.

We invoke [Bérczi, Chandrasekaran, Király and Kulkarni, *Splitting-off in Hypergraphs*, arXiv:2307.08555v4](https://arxiv.org/html/2307.08555v4), Definitions 1.1–1.2 and Theorem 1.1 (ICALP 2024; journal version JCTB 176, 2026, 319–383). The theorem gives a complete h-splitting-off of any chosen vertex $s$, isolating $s$ while preserving the pairwise hyperedge mincuts of all vertices other than $s$. The primitive operations are as follows, phrased for unit-multiplicity copies; an integer-weight operation repeats the corresponding primitive on that many distinct copies.

* A merge takes two hyperedges $e,f$ with precisely the common endpoint $s$ and replaces them by $e\cup f$, still containing $s$. At $s$ use the local map $ |x,y\rangle\mapsto\mathbf 1[x=y]|x\rangle$ on their two ports; at every other vertex only one of these two ports exists. This is the shared-bit tensor of the union. Other ports are unchanged.
* A trim removes $s$ from one hyperedge. If its other endpoints are nonempty, use the row map with both entries 1 at $s$; for a fixed surviving bit the discarded port is uniquely determined. If the resulting hyperedge is empty, discard it entirely and use the row map $(1,0)$ instead, giving scalar 1. Empty hyperedges never contribute to any cut. Similarly a singleton hyperedge at a surviving terminal can later be removed with a row map $(1,0)$ at that terminal; such labels are cut-irrelevant. These conventions avoid unwanted factors of two, particularly in positive characteristic.

The local maps are all 0/1 restrictions, and each surviving shared label has one assignment to all the input labels it replaces. After applying the theorem at each nonterminal in turn, $s$ is isolated at that step and can be removed without changing any remaining pairwise mincut. Thus the original graph tensor locally restricts to a hypergraph tensor solely on the three distinct terminals, with every pairwise terminal mincut preserved. The operations preserve connectivity, not general three-way partition cut values. In particular a finite single-copy argument that requires a three-way cut bound on the resulting hypergraph would require a separate theorem.

After discarding singletons, this hypergraph has $p$ triple edges and three pair multiplicities which we denote in nondecreasing order by $a\le b\le c$. Relabeling the multiplicities does not affect the argument. Its minimum separating cut value is
$\lambda=p+a+b$. It contains $a$ pair triangles and, after removing them, at least $b-a$ edges on each of two distinct pairs, sharing a terminal. These two pair collections give $b-a$ independent GHZ bits by equality along the two-edge path; the $p$ triple bits are already GHZ. All unused labels may be pinned to zero.

If $a=0$ we obtain $\lambda$ bits per resource copy directly. If $a>0$, fix $M=2^q$, $q\ge2$. In $qt$ copies of the original graph resource, there are $a$ independent triangle families each with $t$ blocks of alphabet $M$. Apply the Section 3 filter separately to each family, using $a\ell$ helper bits produced in $a\ell=O(\log t)$ extra original-resource copies when $q$ is fixed. The $p+b-a$ other GHZ bits per original copy remain available from the $qt$ main copies. Thus for $n_0=qt+a\ell$,
$$
 \log_2 Q_{n_0}\ge a t(2q-2)+(p+b-a)qt .
$$
For fixed $q$, dividing by $n_0$ and letting $t\to\infty$ gives $\limsup_{n\to\infty}\log_2 Q_n/n\ge\lambda-2a/q$. For every fixed positive block size $n_0$, repeat its realization $\lfloor n/n_0\rfloor$ times on disjoint copies and pin unused whole copies' labels to zero. The resulting copy dimension is at least $Q_{n_0}^{\lfloor n/n_0\rfloor}$. Hence $\liminf_n\log_2 Q_n/n\ge \log_2 Q_{n_0}/n_0$, removing any subsequence issue. Letting $q\to\infty$ proves the lower bound $\lambda$. The upper bound $\log_2 Q_n\le n\lambda$ is Section 1 applied to a minimum separating terminal cut. This proves Theorem B over the stated coefficient ring. For $\lambda>0$ the helpers always exist as above; for $\lambda=0$ the upper bound and the trivial constant target settle the case.

Theorem B is consistent with the all-party complex SLOCC asymptotic conversion rate in the 2016 work of Vrana–Christandl cited in Section 3. Here the designated-terminal reduction uses the 2024/2026 hypergraph splitting-off result, and the actual three-terminal filtering uses explicit integer predicates and extra original graph copies, not degeneration interpolation or a field-size assumption.

## 6. What remains open in the finite problem

Neither result says that $D_4$ can be realized from a single resource copy whenever its terminal cuts have capacity two, or even whenever its two- and three-way partition lower bounds hold. For example the single binary triangle has all terminal cuts of size two but cannot realize $D_4$ (the finite triangle obstruction in this repository). Additional copies and the helper are essential in the construction given here. Conversely these extra copies have sublinear asymptotic cost; they explain why the exact finite copy obstruction and the asymptotic perimeter formula are compatible.

For a three-terminal hypergraph obtained by splitting-off, minimum cut $\lambda\ge2$ implies either it can already realize $D_4$ using two shared bits, or (after discarding singletons) it is the ordinary triangle with one edge on each pair and no triple edge: if $a=0$, $p+b\ge2$ gives the required GHZ bits; if $p+b-a\ge2$, the direct bits suffice; if $p+b-a=1$ and $a\ge1$, one triangle supplies one GHZ bit by a two-edge path; if $p+b-a=0$, then $p=0$, $a=b$, and either $a\ge2$ or $c>a$ allows two edge-disjoint two-edge paths spanning the three terminals. The only remaining $a=b=c=1$ case is the triangle. This observation is about the terminal hypergraph selected by the splitting-off process, not a characterization of single-copy D4 on the original graph.

Run the independent small verifier from repository root:

```bash
python3 finite-graph/asymptotic-copy/check_small.py
```
It tests the exact integer filtering, local coefficient uniqueness, padded helper labels, and the weighted ball-load inequality; it is not a Lean kernel check.


## 7. Lean verification boundary

[Filter.lean](Filter.lean) is an independent Lean 4.19.0 source using the repository's pinned Mathlib version. It formalizes the integer filtering and exact local coefficient contraction, not the complete graph-level Theorems A and B.

* For arbitrary positive or zero block parameters, `square_identity`, `sum_squares`, and `good_iff_zero` show that the local integer exponent tests agree exactly with the blockwise triple-sum test. `pairA_unique`, `pairB_unique`, and `pairC_unique` establish the three local inverses.
* `signed_injective`, `signed_surjective`, `support_good`, `support_words`, `support_unique` and `support_exists` prove correctness and uniqueness of signed finite helper labels. `entryA`, `entryB`, `entryC` are actual local 0/1 indicator tables; their three-table finite contraction is `filtered`. `filter_eval` proves it equals the exact copy tensor over any commutative semiring. `fA_bound`, `fB_bound`, `fC_bound`, `SA_bound`, `SB_bound`, `SC_bound` and `filter_eval_bounded` give the uniform signed helper bound $15M^2t$.
* `word_cardinality`, `helper_cardinality`, and `exists_large_fiber` prove the block alphabet count and an integer pigeonhole bound, using $3M$ possible sum buckets (the slightly sharper $3M-2$ count used in the written proof is not needed for the stated error bound). `exists_large_binary_fiber` and `exists_binary_output_embedding` construct the finite output alphabet restriction for $q\ge2$ and $r\le(2q-2)t$.
* The most direct endpoint is `exists_exact_binary_filter`: for arbitrary $q,t,r$ in that range it proves there exist a sum value and an injective map from the $2^r$ physical letters into the legal block alphabet, such that the actual finite contraction equals the $D_{2^r}$ indicator tensor for **any** commutative semiring.
* The file uses the native finite product helper alphabet of dimension $(2B+1)^2$. Its binary padding, graph-specific tree and path implementations, graph metric lower bound, cost multiplication, hypergraph splitting operations and limiting asymptotic estimates are written mathematical arguments, not part of this Lean file.

Verification was performed by elaboration and kernel checking with trust zero and warnings as errors, directly from the complete source. Reproduction with the pinned Lean executable and a Mathlib checkout with the relevant imports built or cached:

```bash
# Set MATHLIB to the pinned Mathlib directory.
# Set LEAN_BIN to the Lean 4.19.0 executable.
export LEAN_PATH="$MATHLIB/.lake/build/lib/lean:$(find "$MATHLIB/.lake/packages" -path '*/.lake/build/lib/lean' -type d | paste -sd:)"
"$LEAN_BIN" --trust=0 -DwarningAsError=true --stdin < finite-graph/asymptotic-copy/Filter.lean
```

Recorded local check: exit code 0, no compiler warnings; each of the nine printed proof endpoints uses only the standard Lean axioms. The square identity uses only `propext` and `Quot.sound`; all other printed endpoints use `propext`, `Classical.choice`, and `Quot.sound`. This is a source-level Lean verification of the filtering module, not a claim that the complete graph results have been formalized.
