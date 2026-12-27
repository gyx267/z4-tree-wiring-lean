# A mixed-width obstruction to the three-terminal D4 cut criterion

**AI-developed mathematical argument; independent AI review.** No claim of
academic priority is made. Sections 1–8 present an independently reviewed written proof
and its early standalone finite and algebraic certificates. Section 9 gives
the complete Lean-formalized impossibility theorem for arbitrary nonzero
commutative rings and the connected ordinary wire model.

## Statement and scope

Use the ordinary tensor-network convention in which each undirected edge
has one shared label of the specified finite dimension, and each graph
vertex is assigned an arbitrary local tensor over a nonzero commutative
unital ring. Contract by summing over every shared edge label. Terminals
have physical labels in a set of size four, and the other vertices have
singleton physical labels. Write

$$D_4(a,b,c)=\begin{cases}1&a=b=c,\\0&\text{otherwise.}\end{cases}$$

Let A,B,C be three terminals, X,Y be two auxiliary vertices, and let the
six edges have dimensions as follows.

| Edge | AX | AY | XY | BC | XB | YC |
|---|---:|---:|---:|---:|---:|---:|
| dimension | 2 | 2 | 2 | 2 | 3 | 3 |

The graph can be drawn schematically as

    A
   / \     AX, AY, XY, BC: dimension 2
  X---Y    XB, YC: dimension 3
  |   |
  B---C

**Theorem.** Every two-part vertex partition separating terminals has
crossing-dimension product at least 4, and every three-part partition with
one terminal per part has crossing-dimension product at least 16.
Nevertheless this graph with exactly the listed dimensions does not
realize D4 over *any* nonzero commutative ring. In particular there is no
realization over any field, including fields of characteristic two.

The impossibility is not restricted to nonnegative or 0/1 tensors, to
deterministic communication, or to tensors linear in their edge labels.
It allows arbitrary local tensor entries, so cancellations are included.

## 1. Exact cut certificates

For two-part partitions, fix the color of A to 0 and use binary colors.
The table displays crossing products, with columns ordered by (X,Y).

| (B,C) | (0,0) | (0,1) | (1,0) | (1,1) |
|---|---:|---:|---:|---:|
| (0,1) | 6 | 8 | 72 | 24 |
| (1,0) | 6 | 72 | 8 | 24 |
| (1,1) | 9 | 12 | 12 | 4 |

Thus the exact minimum is 4, attained by the singleton cut {A}.

For three-part partitions, fix A=0, B=1, C=2. Rows correspond to X and
columns to Y.

| X \ Y | 0 | 1 | 2 |
|---|---:|---:|---:|
| 0 | 18 | 72 | 24 |
| 1 | 24 | 24 | 16 |
| 2 | 72 | 144 | 24 |

The exact minimum is 16, attained by the partition
{A}, {B,X}, {C,Y}. Every relevant coloring is represented in the tables:
permute colors to fix the listed terminal colors.

## 2. Reduction to four diagonal matrix products

Suppose a realization exists over a field K. Index AX, AY, XY, BC
respectively by binary labels \(i,j,k,\ell\), and XB, YC by ternary labels
\(u,v\). Denote the five tensors by \(\mathsf A,\mathsf B,\mathsf C,\mathsf X,\mathsf Y\).
Their contraction is

$$
 D_4(a,b,c)=
 \sum_{i,j,k,\ell,u,v}
 \mathsf A(a,i,j)\mathsf X(i,k,u)\mathsf Y(j,k,v)
 \mathsf B(b,u,\ell)\mathsf C(c,v,\ell).
$$

The A-versus-BC flattening of D4 has rank 4, since its four rows have
distinct unit entries. It factors through the four-dimensional pair
\((i,j)\). Hence the square 4-by-4 matrix
\(\mathsf A_{a,(i,j)}\) is invertible.

For each \(i,j\) put

$$
 (P_i)_{b,(k,\ell)}=\sum_u\mathsf B(b,u,\ell)\mathsf X(i,k,u),
 \qquad
 (Q_j)_{(k,\ell),c}=\sum_v\mathsf Y(j,k,v)\mathsf C(c,v,\ell).
$$

These are 4-by-4 matrices. The four target A slices are the four
diagonal matrix units. Since the matrix at A is invertible, the four
products \(P_iQ_j\) also form a basis of the space of diagonal 4-by-4
matrices.

Write \(p_{a,i}\) for row \(a\) of \(P_i\) and \(q_{a,j}\) for column
\(a\) of \(Q_j\). Diagonality gives

$$ p_{a,i}q_{b,j}=0\qquad(a\ne b). $$

For each \(a\), at least one diagonal entry of some \(P_iQ_j\) in position
\(a\) is nonzero, because the four products span the diagonal space.
Choose one such row and column for each \(a\), and scale to define
\(p_a,q_a\) with \(p_aq_a=1\). Then \(p_aq_b=\delta_{ab}\).
Consequently the four \(p_a\)'s and the four \(q_a\)'s are dual bases.
Every \(p_{a,i}\) is a multiple of \(p_a\): it annihilates the other
three basis vectors \(q_b\). Likewise every \(q_{a,j}\) is a multiple
of \(q_a\). Thus there are nonzero vectors \(\alpha_a,\beta_a\in K^2\)
with

$$ p_{a,i}=(\alpha_a)_i p_a,\qquad q_{a,j}=(\beta_a)_j q_a.$$

It follows that

$$ (P_iQ_j)_{a,a}=(\alpha_a)_i(\beta_a)_j. $$

Since the diagonal products form a basis, the four-by-four matrix
of these entries (row \(a\), column \((i,j)\)) is invertible. In
particular the four rank-one tensors

$$ F_a=\alpha_a\otimes\beta_a,\quad a=0,1,2,3 $$

are linearly independent in \(K^2\otimes K^2\).

## 3. Kernel constraints from the trit edges

Let \(V=K^2\) be the space indexed by \(k\) and \(L=K^2\) that indexed
by \(\ell\). Thus \(p_a\in(V\otimes L)^*\), \(q_a\in V\otimes L\).

The three-by-four matrix with entries
\(\mathsf X(i,k,u)\), row \(u\), column \((i,k)\), has a nonzero
kernel vector \(r=(r_{ik})\). Define a nonzero linear map \(R:K^2\to V\)
by \((R\alpha)_k=\sum_i r_{ik}\alpha_i\).
For each \(\ell\), the kernel relation implies

$$
 0=\sum_{i,k}r_{ik}(P_i)_{a,(k,\ell)}
   =\sum_k(R\alpha_a)_k\,p_a(k,\ell).
$$

Equivalently,

$$p_a((R\alpha_a)\otimes L)=0. \tag{X}$$

Similarly choose a nonzero kernel vector \(s=(s_{jk})\) of the
three-by-four matrix \(\mathsf Y(j,k,v)\). Define \(S:K^2\to V^*\)
by \((S\beta)(e_k)=\sum_j s_{jk}\beta_j\) for the standard basis
\(e_k\) of \(V\). The analogous relation is

$$((S\beta_a)\otimes L^*)(q_a)=0. \tag{Y}$$

This notation means vanishing for every vector or covector in the
second factor. Each of the maps \(R,S\) has rank either 1 or 2.
We derive a contradiction in all four possible rank cases.

## 4. Case: both kernel maps have rank 2

Because \(\alpha_a,\beta_a\) are nonzero and \(R,S\) are invertible,
(X) places \(p_a\) in the tensor product of the one-dimensional annihilator
of \(R\alpha_a\) with \(L^*\). Similarly (Y) places \(q_a\) in the
tensor product of the one-dimensional kernel of \(S\beta_a\) with \(L\).
Thus write

$$
 p_a=s_a\otimes t_a,\qquad q_a=w_a\otimes z_a
$$

with each factor nonzero, \(s_a\in V^*,t_a\in L^*,w_a\in V,z_a\in L\).
The line \(K s_a\) is the annihilator of \(R\alpha_a\); the line
\(K w_a\) is the kernel of \(S\beta_a\).

In dimension two, the annihilator-line map and covector-kernel-line map
are induced by invertible linear maps: in a fixed basis the formula
\((x,y)\mapsto(-y,x)\) supplies an annihilator or kernel vector.
This is invertible in every characteristic. Since R and S are also
invertible, the four operators

$$ M_a=w_a s_a\in\operatorname{End}(V) $$

are nonzero scalar multiples of the images of the four \(F_a\)'s
under a single linear isomorphism \(K^2\otimes K^2\simeq
\operatorname{End}(V)\). More explicitly, send the first factor by
the invertible map determining \(s_a\), the second by the invertible
map determining \(w_a\), and switch the order to form the outer
product. Scalar multiples arise only from the choice of generators
of the annihilator lines. Therefore the four \(M_a\)'s are a basis of
\(\operatorname{End}(V)\).

Define \(N_a=z_a t_a\in\operatorname{End}(L)\), a nonzero rank-one
operator. The dual-basis identity \(\sum_a q_a p_a=I_{V\otimes L}\)
becomes

$$
 \sum_a M_a\otimes N_a=I_V\otimes I_L.
$$

Write \(I_V=\sum_a c_a M_a\). Comparison of the four coefficients
in the first-factor basis requires \(N_a=c_a I_L\) for every \(a\).
This is impossible: \(N_a\) has rank one; \(c_a I_L\) has rank zero
or two. This comparison does not divide by 2 or invoke a
characteristic-zero argument.

## 5. Cases where a kernel map has rank 1

Suppose first that \(R\) has rank 1. Put

$$ I=\{a:\alpha_a\in\ker R\}. $$

The space \(\ker R\otimes K^2\) has dimension 2. Independence of the
\(F_a\)'s therefore gives \(|I|\le2\). On the other hand, for
\(a\notin I\), (X) places the independent \(p_a\)'s in the two-dimensional
space \(\operatorname{Ann}(\operatorname{im}R)\otimes L^*\).
Hence \(|I^c|\le2\), and \(|I|=|I^c|=2\).

These two \(p_a\)'s with \(a\in I^c\) span that two-dimensional
space. By duality each \(q_a\) with \(a\in I\) lies in its
annihilator, namely

$$ q_a\in (\operatorname{im}R)\otimes L \qquad(a\in I). \tag{1} $$

Here the annihilator equality follows by completing a basis of the
line \(\operatorname{im}R\) to a basis of V.

**Case rank(R)=1, rank(S)=2.** For each \(a\in I\), (Y) also gives
\(q_a\in\ker(S\beta_a)\otimes L\). Since \(q_a\ne0\), those two
one-dimensional factors in V must coincide:
\(\ker(S\beta_a)=\operatorname{im}R\). (Tensoring two distinct
lines in V with L gives subspaces with zero intersection.)
Invertibility of S then forces the two \(\beta_a\)'s, \(a\in I\),
to be proportional. Their \(\alpha_a\)'s are also proportional,
being in the line \(\ker R\). Therefore their \(F_a\)'s are
proportional, contradicting independence.

**Case rank(R)=2, rank(S)=1.** The preceding argument is symmetric
after reversing the rows and columns and interchanging \(\alpha,R\)
with \(\beta,S\).

**Case rank(R)=rank(S)=1.** Put \(J=\{a:\beta_a\in\ker S\}\).
The dual argument gives \(|J|=2\), and (Y) gives

$$ q_a\in \ker(\operatorname{im}S)\otimes L \qquad(a\in J^c), \tag{2} $$

where \(\ker(\operatorname{im}S)\) is the common kernel in V of the
one-dimensional space of covectors \(\operatorname{im}S\).

* If \(|I\cap J|=2\), the two corresponding \(F_a\)'s are in
  the common one-dimensional space \(\ker R\otimes\ker S\).
* If \(|I\cap J|=1\), take \(b\in I\setminus J\). Its nonzero \(q_b\)
  lies in both spaces (1) and (2). The V factor lines must therefore
  coincide. Then the three distinct basis vectors indexed by
  \(I\cup J^c\) all lie in one two-dimensional space, a contradiction.
* If \(|I\cap J|=0\), every \(F_a\) lies in
  \((\ker R\otimes K^2)+(K^2\otimes\ker S)\). The two summands have
  dimension 2 and intersect in dimension 1 (choose bases extending
  the two kernel lines). Their sum has dimension 3, contradicting
  four-vector independence.

This exhausts the cases. No division by an integer, algebraic closure,
genericity, sign, or characteristic hypothesis was used.

## 6. Consequence for nonzero commutative rings

If a realization over a nonzero commutative unital ring existed, choose
a maximal ideal and apply the quotient homomorphism to all local tensor
entries. Finite tensor contraction commutes with this homomorphism,
which maps 0 and 1 to the distinct field elements 0 and 1. It would
yield a realization of the same D4 over the residue field. The field
proof excludes this.

Thus both multiplicative cut inequalities (even with their exact
minimum values attained) are insufficient in the arbitrary-width
ordinary tensor model. This example is also consistent with a sufficiency
result restricted to graphs whose edge dimensions are binary powers;
rounding a trit down to one binary lane gives a three-cut with only three
lanes.

## 7. Concrete feasible upgrades

This obstruction concerns the specified fixed dimensions, not graph
topology alone. Upgrade just XB from dimension 3 to 4 and treat it as two
binary lanes. Keep a single binary lane in YC (pin unused trit labels to
zero in its local constraints). The following two edge-disjoint
terminal-spanning subgraphs can independently route the two bits
of the four-valued letter:

* first lane: AX, BC, XB(1);
* second lane: AY, XY, YC, XB(2).

All these subgraphs are trees, and their paths may meet at vertices but
not on the same binary lane. For each tree, enforce equality of its
binary labels and the corresponding physical bit at every terminal.
Multiply the two sets of equality constraints locally and fix every
unused label. The result is exactly D4, with a unique assignment for
equal physical letters, over any commutative semiring. Upgrading YC
instead gives the reflected construction. Upgrading BC from 2 to 4
also suffices via the two trees AX, BC(1), XB and AY, XY, YC, BC(2).

The original width product is \(2^4 3^2=144\). A dimension-wise
nondecreasing integer upgrade cannot reach feasibility without changing
at least one dimension, hence increasing this product by at least
\(4/3\). The XB or YC upgrade achieves product 192 and is therefore
optimal **among dimension-wise nondecreasing upgrades** for the
unweighted product. If nonmonotone modifications are allowed, setting
XB to 4 and reducing YC to 2 gives the same solution at product 128.
We do not claim optimality among all width assignments on the graph.

In particular, the original fixed-width impossibility does not establish
an optimization gap for unrestricted nonnegative edge fees. The two feasible
binary assignments (in edge-table order) (2,2,2,2,4,2) and
(2,2,2,2,2,4) have coordinatewise average base-two log widths
(1,1,1,1,1.5,1.5), bounded above by the original log widths since
log₂(3)>1.5. At least one costs no more than the original pattern for
every nonnegative weighted sum of log widths. The unobstructed unrestricted
cost question is treated by a separate structural/metric argument; this
note proves fixed-dimension nonrealizability and does not contradict a
weighted optimum achieved by binary width assignments.

The finite checker also reports that upgrading AX, AY or XY alone to
4 leaves a rounded binary three-cut of size 3. This is only a statement
about the rounded resource, not a proof of arbitrary-coefficient
impossibility for those upgraded mixed-width cases.

## 8. Independent finite checks

The Python script reproduces the cut tables, verifies the explicit
upgrade route edge sets, and exhausts 165,888 candidate minimal local
supports in the narrower nonnegative 0/1 unique-assignment model.
For each of the four equal physical triples such a realization must
have one witness. Two distinct witnesses cannot use the same local
pair at any terminal, since swapping just that terminal's physical
letter would allow an unequal triple. Relabeling the four letters
allows the four pairs at A to be fixed to (0,0),(0,1),(1,0),(1,1).
The script chooses the remaining labels in every possible witness,
requiring distinct terminal pairs at B and C; then enumerates all
assignments admitted by the union of these four local supports.
Every candidate has an off-diagonal assignment or a nonunique equal
assignment. This exhaustive check is a consistency check, **not**
the proof over fields.

To reproduce the finite checks:

    python3 check_small.py
    lean --trust=0 -DwarningAsError=true --stdin < CutCertificate.lean

Both were run successfully with Python 3.12 and Lean 4.19.0.
The four finite Lean lemmas use only propext (verified by the included
print-axioms commands), with no admitted propositions or native
decision axioms. The finite certificate alone does not formalize the all-fields proof.
The complete end-to-end formalization is now provided separately below,
using a simpler projected-column argument.

A second module, `TritCore.lean`, independently kernel-checks the pure
finite algebra used in Sections 2, 4 and 5: expansion of a row or column
against a supplied dual-completeness identity, bilinear scaling,
coefficient extraction against a supplied left inverse of the M-basis
matrix, and the contradiction that a nonzero outer product equals a
scalar identity (using the hypothesis that a scalar with square zero is
zero). Further lemmas prove that three dual vectors cannot lie in a
two-vector span, that a nonzero one-dimensional annihilator condition
allows explicit two-factor decomposition, and that a union of two
shared-kernel conditions contradicts tensor dual completeness. These are
standalone algebraic sublemmas using only Std and explicit scalar-law
assumptions. They do not derive all basis/inverse hypotheses from arbitrary
local tensors, nor assemble the complete rank-case dichotomy, graph
semantics, or residue-field reduction. Fourteen printed endpoints depend
only on the three standard axioms (thirteen need just `propext` and
`Quot.sound`; the factorization lemma also uses `Classical.choice`).
The independent replay command was

    lean --trust=0 -DwarningAsError=true --stdin < TritCore.lean

Both standalone Lean files compiled without warnings.

## 9. Complete Lean formalization in the ordinary model

The earlier rank-case argument in Sections 2--6 has also been replaced
in Lean by a single projected-column lemma which does not split into
four possibilities. This is a complete formal proof of the same fixed
mixed-width nonrealizability, including the graph contraction,
not merely a conditional algebraic sublemma.

The following files assemble the theorem:

* [TritFactor.lean](TritFactor.lean): a four-dimensional slice gives
  inverse square matrices from the three-terminal diagonal contraction;
  diagonal and off-diagonal products extract normalized dual bases,
  together with independent product coefficients. The two trit
  contractions provide the two nonzero 2-by-2 kernel maps.
* [RankCases.lean](RankCases.lean): **one proof handles singular and
  nonsingular kernel maps and every field characteristic**. Project the
  first factor of each dual vector along the transpose of its kernel
  map. The result is perpendicular to the corresponding original
  nonzero coefficient vector. Signed quarter-turn identifies the
  one-dimensional annihilator; this conclusion does not require a
  nonzero projected vector, so the proportionality multiplier can be
  zero. Comparing coefficients in the signed-permuted product basis
  yields a scalar identity equal to an outer product on the second
  binary factor, forcing the product to vanish. Thus the two kernel
  maps have zero cross-pairing matrix. The original product basis
  detects some pair of nonzero images, which must be perpendicular.
  Their local annihilator lines are therefore perpendicular in the
  binary factor. This forces the corresponding dual inner product to
  vanish, contradicting its value 1. There is no division by 2.
* [TritContraction.lean](TritContraction.lean): the actual six-edge
  incidence graph, the explicit equivalence between its 144 grouped
  labelings and the paired binary/trit variables, and exact sum/product
  factorization into the five local arrays. There are no extra symmetry,
  nonnegativity, or support assumptions on local arrays.
* [TritObstruction.lean](TritObstruction.lean): `Mixed.Five.field_impossible`
  rules out the grouped contraction over every field; `Mixed.Five.impossible`
  maps an arbitrary nonzero commutative ring to the residue field of a
  maximal ideal. `Mixed.Five.ordinary_impossible` transfers the result
  to the ordinary wire model using normalization, for every layout with
  the specified grouped widths. `Mixed.Five.obstruction` combines the
  exact attained two-cut product minimum 4 and three-partition product
  minimum 16 on this same connected binary-incidence graph with the
  nonrealizability conclusion. Here **binary incidence** means at most
  two endpoint vertices per edge, not binary *widths*. Each edge of this
  particular graph has exactly two endpoint vertices.

The three files in `../butterfly/` used by the import chain are verbatim
copies of the existing verified dependency source (commit
`fa84851ecafc58ae43c33393424cab1c8fd97d7f`); their Git blob hashes were
checked against that commit. The independent formalization branch
includes these three dependencies rather than depending on an unmerged
branch at runtime. The earlier 14-endpoint Std core remains an independent
supplement; the complete proof uses Mathlib and the ordinary graph model.
The supplemental Std core and computable definitions in the new modules
are marked explicitly `noncomputable` to suppress compiler specializations
that the strict replay checker intentionally does not whitelist. No theorem
statement or proof body was changed for this purpose.

Replay from repository root with the pinned Lean 4.19.0 and Mathlib
commit `c44e0c8ee63ca166450922a373c7409c5d26b00b` and its cache:

    (cd "$MATHLIB" && lake exe cache get \
      Mathlib.Algebra.BigOperators.Fin \
      Mathlib.Algebra.BigOperators.Group.Finset.Basic \
      Mathlib.Algebra.Field.ZMod \
      Mathlib.Algebra.Ring.Defs \
      Mathlib.Analysis.SpecialFunctions.Log.Basic \
      Mathlib.Data.Fintype.Basic \
      Mathlib.Data.Fintype.BigOperators \
      Mathlib.Data.Fintype.Prod \
      Mathlib.Data.Matrix.Rank \
      Mathlib.LinearAlgebra.Dimension.Constructions \
      Mathlib.LinearAlgebra.FiniteDimensional.Lemmas \
      Mathlib.LinearAlgebra.FreeModule.StrongRankCondition \
      Mathlib.LinearAlgebra.Matrix.NonsingularInverse \
      Mathlib.LinearAlgebra.Matrix.SemiringInverse \
      Mathlib.LinearAlgebra.Matrix.ToLin \
      Mathlib.RingTheory.Ideal.Maximal \
      Mathlib.RingTheory.Ideal.Quotient.Basic \
      Mathlib.Tactic.FinCases \
      Mathlib.Tactic.Ring)
    bash finite-graph/trit-cut-obstruction/replay.sh "$LEAN_BIN" "$MATHLIB" /absolute/new-output-directory

The unmodified project replay verifies the exact source manifest,
rebuilds all 27 modules in a fresh output directory, rejects project
axioms, admitted propositions, unapproved unsafe declarations, and native-decision
axioms, and independently replays the safe kernel declarations. See
[verification.txt](verification.txt) for the recorded clean build,
kernel verdict, and public theorem signatures. The locked fresh replay
completed successfully with 27 modules, 916 safe declarations and 530
theorem declarations, using only `propext`, `Classical.choice`, and
`Quot.sound`. All 27 source builds were warning-free. These are fixed-width
statements, not a claim that the graph's unrestricted price optimization
problem is solved by the counterexample.

## Related literature and priority

This is a three-terminal exact copy-tensor obstruction, not a claim that
the general quantum max-flow/min-cut counterexample phenomenon is new.
See, for example, Cui, Freedman, Sattath, Stong and Minton,
[Quantum Max-flow/Min-cut](https://arxiv.org/abs/1508.04644), for
matrix-rank flow versus cut products, and Vrana and Christandl,
[Entanglement distillation from Greenberger-Horne-Zeilinger shares](https://arxiv.org/abs/1603.03964),
for asymptotic tensor conversion. The present finite obstruction applies
to a fixed D4 target even after imposing the stronger three-partition
cut inequality, not just the ordinary two-way flattening rank bounds.
No literature-priority claim is made.
