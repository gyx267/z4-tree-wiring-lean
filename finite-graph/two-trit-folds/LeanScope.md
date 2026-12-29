# What the new Lean files prove

[Proof](TwoTrits.md) · [Finite certificates](README.md) · [Fresh build, replay and printed signatures](lean-checks.txt)

The six files use Lean 4.19.0 and its shipped Std library. They have no dependency on a Mathlib installation or on declarations in the earlier branches. The independent replay uses the repository's unchanged [checker](../../triangle-gap/Replay.lean).

## Main endpoint

[TwoTrits.reduction](FiveFold.lean#L117) proves, for an arbitrary vertex type and an arbitrary finite list of binary lanes with two separately specified trit edges, the following implication.

~~~lean
(h : Cuts g) →
  BinaryCuts g ∨ (∃ f, ExactFold g f) ∨ (∃ d, Constructive g d)
~~~

The alternatives are sufficient for the mathematical proof. The Lean statement does not assert that they are mutually exclusive. The quantification is over arbitrary lists, including parallel entries and loops. It is independent of the 15-slot census.

* [Net and Cuts](Critical.lean#L79) have three positions, a list of binary edges and two trit edges. The definition `price` here is the product of the dimensions crossing a given coloring. There is no weighted optimization. `split` means all colors occur among the marks. A two-color split requires product at least 4 and a three-color split at least 16. Each crossing bit contributes a factor two and each crossing trit a factor three.
* [The critical count](Critical.lean#L117) forces exactly one crossing ordinary lane and both trits. A fixed finite check [orients the three pairs of colors](Critical.lean#L154). [Alignment](Frame.lean#L42) recovers the actual endpoints, an internal list, the matching marked vertices, a permutation of the original binary list and the allowed endpoint reversals. This is derived from the cut premise.
* [The three local demands](Ports.lean#L73) quantify over all vertex bipartitions with the block's mark on the false side. A separated trit port demands two internal lanes, a separated bit port one. The proof uses explicit recolorings of the same graph. Coincident ports are allowed. [Middle](Inner.lean#L29) is the additional four-lane requirement for the three named positions in the center.
* [The internal triangle](Inner.lean#L53) counts the single lane opposite each color if Middle fails. [fold_of_bad](FiveFold.lean#L54) produces a map of the original vertices to `Fin 5`, with 0, 1, 2, 3, 4 standing for A, B, C, X, Y. [ExactFold](FiveFold.lean#L9) checks surjectivity, placement of the marks and the multiplicities of **every** unordered nonloop pair for the binary list and the two trits. It certifies the exact image.
* [Constructive](FiveFold.lean#L108) packages the frame, the center's two types of cuts and the outer port bounds. This name refers to the cut data needed by the written construction. The logical proof uses classical choice and does not extract an executable routing algorithm.
* [Table.unique_rows](Table.lean#L24) identifies all compatible exterior labels symbolically. [Table.contract_all](Table.lean#L46) sums the eighteen exterior assignments for each of the 64 input triples over the natural numbers. The proof uses kernel reduction. This is a statement about the three interface tables once realized.

## Transfer to the paper

For the requested widths, delete unit wires and view each dimension-four wire as two binary lanes. This preserves products and alphabets by a label bijection. A missing trit can be represented by a loop in the cut model. For arbitrary larger dimensions the written proof uses the capped lane baseline, works with the original product in the critical partition, and pads the result. These transfers are explained in the paper.

The new files do **not** define the previous ring-valued `Fits`, compile the original binary or mixed snapshots together, or prove the complete ring-valued equivalence end to end. The use of the earlier binary and five-vertex results, the two-path construction and branch, local tensor composition, the coefficient-ring transfer and the decision-time bound remain written steps. The earlier [verification notes](../../paper/Verification.md) give the pinned source families for B and C. There is no inference of impossibility from a failed search.

## Replay

From this directory run the following, using a fresh absolute path for the output.

~~~bash
bash replay.sh /absolute/path/to/lean /absolute/new-output
~~~

The checked run used Lean commit `6caaee842e9495688c1567e78c0e68dbb96942aa`. The script verifies the parent checker's SHA-256, builds from source with trust level zero and warnings as errors, starts a separate replay from the standard imports, and prints public signatures and axiom dependencies. The full declaration trace is written to `kernel.log` in the new output directory. The six modules replayed **236 declarations including 126 theorem declarations**. These are declaration counts, including generated auxiliary theorems. The allowed dependencies reported were `propext`, `Classical.choice` and `Quot.sound`.

During development the unchanged replay checker rejected generated unsafe specializations of list filtering and a specialized bit-count call. The affected proof-only definitions were marked noncomputable. The final fresh replay passed under the same checker and policy. The checker reports skipped compiler symbols separately from the replayed declarations. No project axiom or admitted proof was used.
