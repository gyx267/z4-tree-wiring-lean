# Equal cut ranks, different exact triangle costs

**Status.** AI agents developed this Lean formalization, mathematical exposition, and independent replay. It is not a claim of mathematical priority or human peer review. It is separate from the finite-tree theorem in the parent directory.

## Result

Fix a nonzero commutative ring with identity and three sites A, B, C, each with four physical labels. Use one grouped bond on each pair AB, AC, BC, of widths a, b, c respectively. A realization uses the same three local arrays for every coefficient:

    T(x,y,z) = Σ_i Σ_j Σ_k U(x,i,j) V(y,i,k) W(z,j,k).

The indices i, j, k have a, b, c possible values respectively. The objective is the product abc of the positive integer widths. A width-one bond can be omitted.

| Tensor | Value is 1 precisely when | Singleton flattening ranks | Minimum product | Attaining widths |
| --- | --- | --- | ---: | --- |
| Pair-equality triangle (EPR) | The three labels, as two-bit pairs, are (i,j), (i,k), (j,k) for some bits i,j,k | (4,4,4) | 8 | (2,2,2) |
| Four-label copy tensor (D₄) | x = y = z | (4,4,4) | 16 | (4,4,1) |

All other coefficients are zero. So the three cut ranks do not determine the exact optimum, even with the graph, coefficient ring, and physical dimensions fixed. This includes Z/mZ for every m ≥ 2, prime or composite. It does not include the zero ring.

## Why the copy tensor costs more

Each flattening has four rows and an identity minor of size four. Every realization therefore satisfies ab ≥ 4, ac ≥ 4, and bc ≥ 4. These three inequalities alone have minimum product 8. Each cut also has least factorization width four in either orientation.

For the copy tensor over a field, suppose ab = 4. The local matrix U, with combined column label (i,j), maps the four contracted vectors from y = z to the four coordinate vectors, so is invertible. Thus for y ≠ z, every inner product Σ_k V(y,i,k)W(z,j,k) is zero. For each y = z, at least one coordinate (i_y,j_y) yields a nonzero inner product. Pairing V(y,i_y,·) with W(z,j_z,·) gives a nonsingular diagonal matrix of rank four, so c ≥ 4. The other orientations follow by relabeling. Under the three cut inequalities and abc < 16, only the unordered triples (2,2,2) and (2,2,3) occur, and both are excluded. The Lean proof checks a finite width lemma in the kernel; it does not enumerate field elements.

For a nonzero commutative ring, a proposed realization descends to the field obtained by quotienting by a maximal ideal, without changing any widths. The attaining arrays are defined directly in the original ring using 0 and 1. For Z/mZ there is also a direct descent to the field modulo a prime divisor of m.

## Scope and normalization

Lean checks the **three-site, direct pairwise grouped model with one exact contraction and width-product cost**. The lower bound quantifies arbitrary local arrays; it does not assume cut feasibility or a width ordering.

The [ordinary-wire extension](ordinary/README.md) now formalizes the following
normalization in a ninth module, with its own replay command. For a finite list of ordinary pairwise wires on the same three sites, take the product of widths for each unordered pair and use the tuple of their labels as one mixed-radix index. The empty tuple gives width one. Sum each site's private loop labels into its own factor. Distributivity and reindexing preserve every coefficient and the product of the widths of the nonloop wires. Conversely, the grouped layout is an ordinary layout with at most one wire per pair. Hence the minima also agree for this endpoint-only convention. When distances between distinct sites are one and loops are free, the usual sum of log-widths is the log of the product. The positive-width attainable cost sets agree even for zero. The existing grouped optimum predicate also tests zero-width rivals, so its two-way equivalence with the ordinary predicate assumes a nonzero target. See [the boundary theorem](ordinary/TriangleOrdinary.lean).

No auxiliary sites, hyperedges, border or asymptotic realizations, or general cyclic optimization formula are covered.

## Literature

- Ke Ye and Lek-Heng Lim, [*Tensor Network Ranks*](https://arxiv.org/abs/1801.02662), §§5, 9 and Theorem 10.10. This gives the graph-rank setting, the gap between cyclic and multilinear rank data, and the matrix-multiplication construction. Our pair-equality tensor is the size-two matrix-multiplication tensor up to local relabeling. The present product cost is a separate scalar objective.
- Matthias Christandl, Angelo Lucia, Péter Vrana, and Albert H. Werner, [*Tensor network representations from the geometry of entangled states*](https://doi.org/10.21468/SciPostPhys.9.3.042), [§5.1, Proposition 15 and the nonuniform example that follows](https://arxiv.org/pdf/1809.08185#page=15). Their exact complex-field restriction obstructions cover the uniform width-two case and the (2,2,3) obstruction for GHZ with four levels. Together with the elementary cut and width comparisons, this covers the complex-field obstruction used here. Their degenerations are not exact realizations in our model. We do not claim the complex case as new; the verified scope here includes the nonzero commutative-ring and residue-ring statements, without a priority claim.

## Lean endpoints and replay

- [TriangleGap.triangle_separation and TriangleGap.no_cut_rank_formula](sources/TriangleSeparation.lean): the matched-cut comparison and its consequence.
- [TriangleGap.diagonal_exact_product_min](sources/TriangleExact.lean): lower and attained upper bound over every field.
- [TriangleGap.diagonal_commRing_exact_product_min and TriangleGap.diagonal_zmod_exact_product_min](sources/TriangleModuli.lean): the ring and modulus statements.
- [TriangleGap.cut_only_product_min](sources/TriangleCuts.lean) and [TriangleGap.epr_optimum](sources/TriangleEPRBound.lean): the cut relaxation and pair-equality optimum.
- [Verification notes](CHECKED.md) describe the checked snapshot and what the replay verifies.

Use Python 3, Bash, Git, Lean **4.19.0**, and a clean, cached Mathlib **v4.19.0** checkout. Outside this directory, the following commands prepare the dependencies with Elan. A full Mathlib cache is not required:

    git clone --depth 1 --branch v4.19.0 https://github.com/leanprover-community/mathlib4.git mathlib-v4.19.0
    MATHLIB="$(cd mathlib-v4.19.0 && pwd)"
    (
      cd "$MATHLIB"
      lake exe cache get  \
        Mathlib.Algebra.BigOperators.Fin \
        Mathlib.Algebra.BigOperators.Group.Finset.Basic \
        Mathlib.Algebra.Field.ZMod \
        Mathlib.Algebra.Ring.Defs \
        Mathlib.Data.Fintype.Basic \
        Mathlib.Data.Fintype.BigOperators \
        Mathlib.Data.Fintype.Prod \
        Mathlib.Data.Matrix.Rank \
        Mathlib.LinearAlgebra.Dimension.Constructions \
        Mathlib.LinearAlgebra.FiniteDimensional.Lemmas \
        Mathlib.LinearAlgebra.FreeModule.StrongRankCondition \
        Mathlib.LinearAlgebra.Matrix.ToLin \
        Mathlib.RingTheory.Ideal.Maximal \
        Mathlib.RingTheory.Ideal.Quotient.Basic \
        Mathlib.Tactic.FinCases \
        Mathlib.Tactic.Ring
    )
    LEAN_BIN="$(cd "$MATHLIB" && elan which lean)"

Then run from the repository root, passing a **new** output directory, preferably outside the working tree. The first argument must be the actual Lean binary rather than Elan's shim.

    bash triangle-gap/replay.sh "$LEAN_BIN" "$MATHLIB" "/path/to/new-audit-output"

The script checks exact dependency commits and source hashes, builds all eight project modules from source, replays the logical declarations in Lean, and records the theorem types and axioms. Look for a final PASS line. Nothing is published by the script; no tree-proof files are needed.
