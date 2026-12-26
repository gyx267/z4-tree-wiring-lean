# Complete hypergraph splitting-off cannot preserve the three-terminal partition bound

AI-developed structural observation. This is a limitation of a proposed graph reduction for the finite copy-tensor problem, **not** a counterexample to single-copy $D_4$ realizability. The host is the ordinary unweighted seven-vertex butterfly core. No originality claim is made.

## Claim

Let the three terminals be $A,B,C$ and the four auxiliaries be $U,V,X,W$. Every edge has unit bit capacity. The edge set is

$$
 \{AU,AV,BU,BX,CV,CX,WU,WV,WX\}.
$$

Equivalently the outer cycle is $A-U-B-X-C-V-A$, plus the three spokes from $W$ to $U,V,X$. The graph has the following properties:

1. Every pair of terminals has edge mincut exactly two.
2. Every partition of its vertices into three parts, with one terminal in each part, crosses at least four edges; the minimum is exactly four.
3. There are no two edge-disjoint trees each spanning the three terminals.
4. **Every** complete local-connectivity-preserving h-splitting-off sequence eliminating the four auxiliary vertices, using the primitive operations of Bérczi–Chandrasekaran–Király–Kulkarni, and never splitting at a terminal, results (up to empty hyperedges) in exactly the ordinary triangle: one hyperedge on each pair of terminals and no triple edge. In particular no such sequence can preserve a weak three-partition value at least four.

Here the reference is [Splitting-off in Hypergraphs, arXiv:2307.08555v4](https://arxiv.org/html/2307.08555v4), Definitions 1.1–1.2, Theorem 1.1, and Definition 5.1 (the latter defines the weak partition quantity). The operations below are those specifically defined in this source, not an arbitrary coding transformation.

## Proof of the graph properties

For claim 1, the outer six-cycle contains all terminals, so any cut separating two terminals crosses at least two of its edges. Conversely each terminal has degree two, and its singleton cut has two edges.

For claim 2, a three-partition separating the three terminals crosses at least one outer-cycle edge on each of the three length-two arcs joining successive terminals. If there were only three crossing edges in the whole graph, each such outer arc would cross exactly once and the three spokes would have to be internal. Naming the parts by their terminals, we would then have

$$
 U\in\{A,B\},\qquad V\in\{A,C\},\qquad X\in\{B,C\}.
$$

The three internal spokes require all of $U,V,X$ to be in the same part as $W$, which is impossible because the displayed three sets have empty intersection. Thus at least four edges cross. The partition $\{A,U,V,W\},\{B,X\},\{C\}$ has exactly four crossing edges.

For claim 3, suppose two disjoint edge sets each contain a connected subgraph spanning $A,B,C$. Choose a tree from each subgraph and prune its nonterminal leaves. Every terminal belongs to both resulting trees and has total graph degree two, so it has degree exactly one in each. Hence both edges incident with every terminal are used, with one by each tree. A nonterminal used by a pruned tree has degree at least two in that tree. Since $U,V,X$ have graph degree three, none can belong to both trees. Color each of $U,V,X$ by its tree: its two terminal-incident edges are both used, so this color is defined and unique. At $A$, $AU$ and $AV$ have different tree colors, requiring $U$ and $V$ to differ. At $B$, $U$ and $X$ must differ; at $C$, $V$ and $X$ must differ. This asks for three pairwise distinct colors from two possibilities, a contradiction.

This is a necessary-condition proof: no assumption is made that a single tree is spanning all original vertices, and pruning does not remove a marked terminal.

## Why the splitting-off outcome is forced

Treat weighted integer hyperedges as distinct unit copies. Track each nonempty current hyperedge copy by a set of original edges (its ancestry). Initially a single ordinary edge is its own ancestry. Maintain:

* the ancestry is a connected subgraph of the original graph containing every vertex of the current hyperedge;
* ancestries of distinct current hyperedge copies are edge-disjoint.

For an h-merge, the two current hyperedges intersect in precisely the auxiliary vertex $s$, and the new hyperedge is their union (retaining $s$ at that step). Both ancestries contain $s$, so their union is connected; their old edge sets are disjoint by induction. An h-trim removes the auxiliary vertex $s$ only from the hyperedge, not from the original ancestral subgraph. The unchanged ancestry still connects all surviving endpoints. In particular previously removed auxiliary vertices may remain internal to ancestries; connectivity is in the original graph, not its current trimmed vertex set. An empty hyperedge, if any, can simply be discarded together with its ancestry. Each primitive preserves disjointness of the surviving ancestries. The same argument applies one copy at a time to an integer-weight operation.

Every split is at a nonterminal. An h-merge with intersection exactly its split vertex and an h-trim preserve the incidence degree of every other vertex, including the three terminals. Thus, after removing the four auxiliary vertices, every terminal still has incidence degree two (counting any singleton hyperedges, before discarding them). Local connectivity preservation keeps pairwise terminal mincuts equal to two. In the resulting terminal hypergraph, every singleton-terminal cut therefore has size at least two, but its incidence degree is just two, so there are no singleton hyperedges at the terminals.

Let $a,b,c$ be the multiplicities on the three terminal pairs, and $p$ the multiplicity on the whole terminal triple. The three singleton-cut equations are

$$
 p+a+b=2,\qquad p+a+c=2,\qquad p+b+c=2.
$$

Subtracting yields $a=b=c$, and $p+2a=2$. The only possibilities in nonnegative integers are:

* $p=2$, $a=b=c=0$; or
* $p=0$, $a=b=c=1$.

The first possibility would give two connected edge-disjoint ancestral subgraphs of the original graph, each spanning all three terminals. Claim 3 excludes it. Therefore every permitted complete sequence ending at the three terminals must yield precisely the second possibility. The cited theorem guarantees existence of a complete local-connectivity-preserving sequence; this conclusion applies to every such sequence, not just one ordering or heuristic.

For clarity, the **weak three-partition value** of a terminal-only hypergraph is the sum, over hyperedges, of the number of partition parts they meet minus one (as in BCKK Definition 5.1). Thus for the partition into three distinct terminal singletons, every pair edge contributes one and every triple edge contributes two: the value is $a+b+c+2p$. On an ordinary graph with pair edges only, this reduces to the ordinary count of crossing graph edges. The forced resulting triangle has weak value $3$, not $4$. In contrast, the excluded two-triple outcome would have weak value $4$. Thus exact preservation of terminal pairwise mincuts cannot suffice to preserve the weak three-way lower bound used in the finite problem.

## Interpretation

This does not disprove the sufficiency of two-cut and three-partition bounds for general graph tensor realizability or for binary linear coding. Indeed the original host here is the standard butterfly: its XOR code realizes the two-bit copy tensor; the previous repository work gives a corresponding exact 0/1 construction even over arbitrary coefficient rings. (The present observation is about the restricted operations of BCKK, not about all local 0/1 tensors.) A standard copy realization sends $x$ from $A$ to $U$, $y$ to $V$, sends $x$ from $U$ to $B$ and to $W$, sends $y$ from $V$ to $C$ and to $W$, sends $x+y$ in the binary alphabet from $W$ to $X$, and copies that last bit from $X$ to $B,C$. Both terminals recover the pair $(x,y)$ from their received bits; fixed physical inputs determine a unique consistent assignment if and only if all three physical letters agree. Its vertex tables are indicators, so the label XOR is not an operation in the coefficient ring.

The forced splitting-off result therefore gives a precise obstacle: a connectivity-preserving merge/trim proof cannot by itself reduce general one-shot two-bit multicasting to a successful terminal-only three-node resource. This is compatible with the asymptotic fixed-resource result: the triangle still has asymptotic copy capacity two, although finite binary triangle $D_4$ fails.

## Finite independent check of vertex minimality for simple graphs

This observation uses seven vertices and is vertex-minimal in the class of finite simple graphs with three distinct designated terminals, according to the companion exhaustive verifier. It checks all $2^{\binom n2}$ labeled simple graphs for $n=3,4,5,6$ with terminals fixed to three specified labels. Relabeling covers all choices of distinct terminals. It verifies the two-cut and three-partition conditions directly, then tests all complementary edge subsets for terminal connectivity on edge-deletion-minimal graphs satisfying those conditions. The cut conditions and the existence of a packing are monotone under edge addition; any graph satisfying the cut conditions contains such an edge-deletion-minimal subgraph. It finds 16,015 feasible graphs among 33,864 total, of which 934 are edge-deletion-minimal, and every such minimal graph admits the packing. This computational minimality statement is limited to simple graphs and these vertex counts; it is not needed for the structural theorem above and is not a general Lean proof.

## Lean certificate and reproduction

[SplitObstruction.lean](SplitObstruction.lean) is an independent Lean 4.19.0 source with the repository's pinned Mathlib. Its `two_cut`, `terminal_degrees`, `three_cut` and `three_cut_attained` exhaust the explicit binary or ternary color assignments. `no_pack_cert` proves the two-color contradiction from the necessary terminal and nonterminal degree conditions of pruned trees. `degree2_cases`, `forced_triangle` and `forced_weak_three` check the final multiplicity equations. The graph-to-local-certificate deduction and the general h-splitting ancestry argument are the written arguments above, not general Lean graph-theoretic statements.

The four printed endpoints were directly checked with Lean 4.19.0, trust zero, warnings as errors, with exit zero and no compiler warnings; they use only standard axioms (the binary cut theorem uses none). From the repository root with `MATHLIB` the pinned Mathlib directory and `LEAN_BIN` the Lean executable:

```bash
export LEAN_PATH="$MATHLIB/.lake/build/lib/lean:$(find "$MATHLIB/.lake/packages" -path '*/.lake/build/lib/lean' -type d | paste -sd:)"
"$LEAN_BIN" --trust=0 -DwarningAsError=true --stdin < finite-graph/splitting-obstruction/SplitObstruction.lean
python3 finite-graph/splitting-obstruction/check_small.py
```

The separate exhaustive Python check is finite enumeration, not a substitute for the proof or the Lean certificate.
