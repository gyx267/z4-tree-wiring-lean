# Weighted EPR distances, central-block reduction, and cactus graphs

AI-developed mathematical proofs and verification. No priority claim.

## Scope and conventions

Let $G=(V,E)$ be a finite connected undirected graph, initially simple for
the block/cactus classification. The weighted EPR theorem also allows parallel
base edges and ordinary private loops in the incidence model. Each edge has a
nonnegative real rate $w_e$. Grouped positive integer widths are $D_e$.
Measure cost in bits:
$$
 L(D)=\sum_{e\in E}w_e\log_2 D_e.
$$
Thus a unit-width edge costs zero. Private loops are free. Ordinary parallel
wires having the same edge tariff can be grouped without changing the
contracted tensor or cost, and the inverse construction uses one ordinary
wire per grouped bond. Coefficients lie in a nonzero commutative ring with
identity. There are three physical letters, each in a four-letter alphabet
and at a designated vertex, possibly co-located. Other physical state sets
are singletons. A tensor is called *full single-terminal rank* if all three
singleton flattenings have rank 4 (in the existing repository's sense).
The targets `epr` and `diagonal` have this property. The latter is $D_4$.

Write $d(x,y)$ for weighted shortest-path distance; zero distances are
allowed. Put $P=d(A,B)+d(A,C)+d(B,C)$, and write $s_w$ for the least
total tariff of a connected edge support spanning the three physical sites.
For a tensor $T$, `Opt(T,G)` means the least attainable bit cost.

The minimum, not merely an infimum, exists for every target: route its
letters along any finite connecting tree to a root and evaluate $T$ there.
This realizes some finite cost $L_0$. Under this cost bound, each positive
rate edge has width at most $2^{L_0/w_e}$. There are only finitely many cost
values from these integer widths, and zero rate edges cannot add values to
this set. At least one value is attained, so the smallest attainable value
is attained. The same argument applies to all subgraphs used below.

## I. The exact weighted EPR formula (Lean formalized)

For **all** full single-terminal rank tensors, any separating cut has
$\prod_{e\in\delta(U)}D_e\ge4$, by the ordinary grouped-wire flattening
factorization. Thus its bit capacity $\sum_{e\in\delta(U)}\log_2D_e$
is at least 2.

For terminal $i$, with other terminal indices $j,k$, define
$$
 r_i=\frac{d(i,j)+d(i,k)-d(j,k)}2,\qquad
 f_i(x)=\max\{r_i-d(i,x),0\}.
$$
Then $r_i\ge0$, $r_i+r_j=d(i,j)$ for distinct indices, and
$\sum_i r_i=P/2$. The potential $f_i$ has value $r_i$ at its own
terminal and zero at the other two. If two terminals coincide or have
distance zero, their two corresponding radii are zero. Their empty layer
families cause no problem.

Each level cut $\{x:f_i(x)>t\}$ for $0\le t<r_i$ separates the $i$th
terminal from both other physical letters. Using the finitely many distinct
potential values as breakpoints, take the sum of the cut bounds weighted
by consecutive breakpoint differences. This is an exact finite sum, not
a limit. It gives
$$
 2r_i\le\sum_{uv\in E}|f_i(u)-f_i(v)|\log_2 D_{uv}.
$$
The positive supports of the three $f_i$ are disjoint: two simultaneous
positive values at $x$ would contradict $r_i+r_j=d(i,j)\le d(i,x)+d(j,x)$. Each $f_i$ is 1-Lipschitz in the pseudometric.
If the positive support at both endpoints of an edge is the same (or one
is empty), the total absolute potential change is at most $d(u,v)$.
If they belong to different centers $i,j$, both positive, the total change
is
$$
 r_i-d(i,u)+r_j-d(j,v)=d(i,j)-d(i,u)-d(j,v)\le d(u,v).
$$
Consequently $\sum_i|f_i(u)-f_i(v)|\le d(u,v)\le w_{uv}$.
This holds for zero rate edges too: all their potential changes vanish.
Summing the layer bounds yields $P\le L(D)$.

For EPR, independently choose a shortest path for each of $AB,AC,BC$
and transmit its relevant shared bit along every edge on the path. Their
overlaps use Cartesian products of labels. At each vertex, impose the
path-bit equalities with 0/1 tables, independently for each lane. Given the
three physical letters, there is precisely one consistent assignment if
all three required equalities hold, none otherwise. The total bit cost is
the sum of the three path lengths, exactly $P$. Nonnegative rates ensure
a shortest walk can be stripped of cycles, so a minimum has a simple-path
representative. A path of length zero at co-located sites is a local
equality test.

**Conclusion:** `Opt(epr,G)=P`, and `Opt(T,G) >= P` for every full
single-terminal rank target. This proof is formalized by `MetricLower.lean`
and `WeightedEPR.lean`. The latter defines $d$ using minimum weighted
reachable edge supports and extracts actual lanes of equal weight, without
assuming shortest-path certificates. The exact equality concerns original
ordinary-wire `OptCost`, not just a grouped-width relaxation.

## II. Weighted three-terminal Steiner identity and median exactness (Lean formalized)

For each vertex $v$, the union of the three shortest paths from the
physical sites to $v$ spans the three and has total rate at most
$d(A,v)+d(B,v)+d(C,v)$. Conversely any spanning support contains a tree
connecting all three. The three terminal-to-median arms in that tree are
edge-disjoint and their rates sum to at most the rate of the support. The
distance along each arm is at least the corresponding shortest-path
distance. Hence
$$
 s_w=\min_{v\in V}\bigl(d(A,v)+d(B,v)+d(C,v)\bigr).
$$
This also holds if some terminals coincide.

Route all four-letter inputs along such a tree, using width 4 on each used
edge, and evaluate an arbitrary target at the median/root. This gives
$\operatorname{Opt}(T,G)\le2s_w$. If a vertex belongs to a shortest
path for every pair, then $\sum_i d(i,v)=P/2$; the general lower bound
and routing upper bound coincide. Every full single-terminal rank tensor
has minimum cost $P$ in this case. In particular, this extends to
co-location and zero-length edges.

`WeightedSteiner.lean` proves these assertions directly in the finite
incidence graph. It uses edge-disjoint arms extracted from arbitrary
spanning supports, builds `Route` certificates, and proves
`weighted_steiner_iff`, `weighted_steiner_exists`,
`route_from_spans`, `steiner_priced_upper`, and
`weighted_median_exact`. No graph-library conversion or unstated shortest
path hypothesis is required. In general $\operatorname{Opt}(D_4,G)$
need not equal $2s_w$; the butterfly counterexample is consistent.

## III. Central-block reduction (written proof, not yet Lean)

Form the block-vertex incidence tree $\mathcal{B}(G)$: its nodes are
every original vertex and every maximal vertex-biconnected edge block
(including each bridge as a two-vertex block). A block-node is joined to
all original vertices in that block. For the one-vertex graph there is
only an original vertex node. This is a tree. Indeed, standard block
properties give a unique block containing each edge, at most one shared
vertex between distinct blocks, and containment of each simple cycle in
a single block. The incidence graph is connected. A shortest cycle in
it would have at least three block-nodes. Adjacent blocks share only the
specified vertex; nonadjacent blocks cannot share an extra vertex (a
two-edge shortcut would give a shorter incidence cycle). Joining successive
shared vertices by simple paths inside their blocks then creates a simple
cycle using edges of multiple blocks, a contradiction.

In this tree, take the unique tree median $m$ of the three original
terminal nodes. This median is also defined when some nodes coincide.
There are two cases.

* If $m$ is an original vertex $v$, take the central graph $B$
  to be the single vertex. Each terminal outside $v$ is in its own
  component off $v$, and its attachment $a_i=v$.
* If $m$ is a block-node $B$, the three terminals lie in distinct
  components of $\mathcal{B}(G)-m$. Each has the first original vertex
  $a_i\in V(B)$ on its path from $m$. These three attachments are distinct.
  A terminal at its attachment has no arm edges.

Each outside component corresponds to a network sharing exactly one
attachment vertex with the central graph. The components containing
terminals give arms, and all other outside components have no physical
inputs. Distinct arms have disjoint edge sets, sharing at most a central
attachment. Denote $d_i=d(t_i,a_i)$, the weighted distance from the
terminal to its attachment. The distance can be computed within the arm:
a walk leaving the arm must first reach the attachment, and any outside
excursion returns there or is irrelevant. Nonnegative weights allow
deleting such excursions.

**Theorem.** For every full single-terminal rank target $T$,
$$
 \boxed{\operatorname{Opt}(T,G)=
     2\sum_i d_i+\operatorname{Opt}(T,B)}.
$$
On the right, the three physical letters are moved to their designated
attachments. If the central graph is a vertex, its optimum is zero,
since a single local table can evaluate $T$.

**Lower bound.** Consider any grouped realization. In a nonempty arm,
use the weighted layers of the potential
$f(x)=\max(d_i-d(t_i,x),0)$ on arm vertices and zero everywhere
else. At the arm attachment it vanishes. All levels between zero and
$d_i$ isolate exactly the one terminal carried by that arm. No central
or other arm edge crosses these cuts. Along every arm edge the total
charged layer width is at most its nonnegative tariff. Thus the
single-terminal rank cut bound gives arm cost at least $2d_i$.
The same bound is trivial if $d_i=0$. Sum over the three edge-disjoint
arms. Non-terminal outside components have nonnegative cost.

For each central attachment, sum all labels of every attached outside
component together with the local table at the attachment. Each sum is a
finite sum of products in the ring, with the central bond labels and
original external physical letters left as arguments. It defines a
new local table at the attachment with exactly those physical letters.
Different components share no edges, so these local sums may be performed
independently. If several arms meet at a single central vertex, perform
all their sums in that one table. The resulting realization on $B$ has
the same full target tensor, coefficient by coefficient, and retains
exactly the original central edge widths. Therefore the original total
cost is at least $2\sum_i d_i+\operatorname{Opt}(T,B)$.

**Upper bound.** Choose an optimal grouped realization on $B$.
For each arm transmit its four-letter terminal along a shortest route to
its attachment with equality tests of width 4; the cost is $2d_i$.
Compose the transmitted letters with the central attachment's original
local table. Put width 1 and a constant unit factor on all unused edges
and extra vertices. Distinct arms cannot interfere because their edge
sets are disjoint. The finite contraction exactly reproduces the target,
and its cost attains the claimed lower bound.

This reduction explicitly uses no property of the central block except
finiteness and connectivity. It does not solve the arbitrary central
biconnected block optimization. The same decomposition gives
$$
 P_G=2\sum_i d_i+P_B,\qquad s_w(G)=\sum_i d_i+s_w(B).
$$
The perimeter identity follows because between two distinct terminal
arms any walk passes through both attachments and a central connecting
walk; outside branches cannot shorten it. The central-vertex case
is the same statement with central distances zero. For the Steiner
identity, any spanning support must connect each outside terminal to
its attachment (hence contain arm edges of total rate at least $d_i$)
and connect the attachments inside the central graph: paths leaving it
can only return at the same attachment and may be discarded. Conversely
combine shortest arms with a least central spanning support. This gives
the matching upper bound. Terminals at their attachments contribute
zero.

## IV. Weighted cactus classification (written proof, not yet Lean)

A finite connected simple cactus has each block either a bridge or a
simple cycle. If its central block is a single vertex, the central cost
of every target is zero. A bridge cannot be the tree median with three
distinct attachment vertices; the bridge case therefore reduces to a
central vertex. For a simple cycle with three distinct terminal
attachments, let $m,n,\ell$ be the total rates along its three
consecutive arcs, where $\ell\ge m,n$. Zero rates and ties are allowed.

For $D_4$, compress each path's transfer matrix through a least bond
width on that path. If these three least widths are $a,b,c\ge1$, the
triangle bond assignment has the same tensor: choose a bond of least
width, factor the transfer into the two path partial contractions,
and absorb those matrices into endpoint tensors. This needs no division
or rank factorization. The weighted cost of the original paths is at
least $m\alpha+n\beta+\ell\gamma$, where
$(\alpha,\beta,\gamma)=(\log_2a,\log_2b,\log_2c)$.
The existing triangle cut and diagonal separation theorems give
$$
 \alpha+\beta+\gamma\ge4,\quad
 \alpha+\gamma\ge2,\quad\beta+\gamma\ge2.
$$
If $m\le n\le\ell$, the weighted expression is
$$
 m(\alpha+\beta+\gamma)+(n-m)(\beta+\gamma)+(\ell-n)\gamma
 \ge 2(m+n).
$$
Use the symmetric argument if $n<m$. A width-4 routing along the two
shorter arcs attains equality. Thus
$$
 \operatorname{Opt}(D_4,B)=2(m+n),\qquad
 \operatorname{Opt}(epr,B)=m+n+\min(\ell,m+n).
$$
The EPR identity uses the distance formula, since the other two arcs
are no longer than the longest. A shortest Steiner support of the cycle
uses the two smaller arcs and costs $m+n$: pruning nonterminal leaves
from any supporting tree leaves such a pair of arcs, and nonnegative
rates ensure pruning does not increase cost.

Together with the central-block reduction:
$$
 \boxed{\operatorname{Opt}(D_4,G)=2s_w(G)
 \quad\text{for every finite connected simple cactus.}}
$$
The exact strict gap between D4 and EPR occurs iff the central node is a
cycle block with three distinct attachment vertices and
$\ell<m+n$. Multiple cycles on the terminal arms do not themselves
produce a further gap. All weighted Steiner, distance, and cost
identities include zero-rate edges and ties.

## Verification boundary

Sections I and II are kernel-checked in `WeightedEPR.lean` and
`WeightedSteiner.lean` together with the separately developed
`MetricLower.lean` and the earlier reusable modules. Sections III and IV
are written graph and tensor contraction proofs; they are **not claimed
as fully Lean formalized**. The independent finite script
`check_blocks.py` tests the graph combinatorics and edge load with exact
integer weights, including zero rates and repeated terminal sites; these
tests are not the unbounded proof.

None of the above asserts a general Steiner formula on arbitrary
non-cactus biconnected graphs, or mathematical novelty over all existing
literature.
