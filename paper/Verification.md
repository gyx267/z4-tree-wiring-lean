# Verification notes for Exact three-terminal GHZ wiring

[Revised manuscript](ThreeTerminalD4.revised.md) · [Literature audit in Chinese](LiteratureAudit.md) · [Research question](NextQuestion.zh.md) · [Actual check output](finite-checks.txt)

The [original manuscript](https://github.com/gyx267/z4-tree-wiring-lean/blob/bd3676c50a0986c6ce4bc815e673de27659ae9a9/paper/ThreeTerminalD4.md) remains unchanged. This revision adds a second manuscript and supporting material. AI performed the audit and the finite checks. The observations below separate what the two archived Lean developments state, what was checked against their pinned source text and what still needs mathematical review.

## Definitions and theorem boundaries

The metric snapshot is [86b81a0095043e3e3c10bf9feb8a5b99110ba098](https://github.com/gyx267/z4-tree-wiring-lean/tree/86b81a0095043e3e3c10bf9feb8a5b99110ba098/finite-graph/metric-formula). The mixed snapshot is [9c60fedf1e5cdf5c1dc2692fe1a6caa947af679e](https://github.com/gyx267/z4-tree-wiring-lean/tree/9c60fedf1e5cdf5c1dc2692fe1a6caa947af679e/finite-graph/trit-cut-obstruction). The following links go to individual lines in those snapshots. A ring below is a nontrivial commutative ring with identity. Zero divisors are permitted.

| Claim | Pinned declarations | Exact scope |
|---|---|---|
| Model | [Net and Box](https://github.com/gyx267/z4-tree-wiring-lean/blob/86b81a0095043e3e3c10bf9feb8a5b99110ba098/finite-graph/branches/Branches.lean#L7), [Layout and width](https://github.com/gyx267/z4-tree-wiring-lean/blob/86b81a0095043e3e3c10bf9feb8a5b99110ba098/finite-graph/FiniteWire.lean#L14), [Charge, Priced, OptCost, Fits and priced_iff](https://github.com/gyx267/z4-tree-wiring-lean/blob/86b81a0095043e3e3c10bf9feb8a5b99110ba098/finite-graph/butterfly/Weighted.lean#L39) | Finite vertex and edge types. Three positions can coincide and each letter is in Fin 4. A layout can use multiple wires per edge and local private labels. Grouped width is a product. Fits requires positive widths and exact contraction. OptCost includes attainment. |
| Incidence | [Binary and Connected](https://github.com/gyx267/z4-tree-wiring-lean/blob/86b81a0095043e3e3c10bf9feb8a5b99110ba098/finite-graph/butterfly/WireMetric.lean#L8), [unit_witness](https://github.com/gyx267/z4-tree-wiring-lean/blob/86b81a0095043e3e3c10bf9feb8a5b99110ba098/finite-graph/metric-formula/ExactD4.lean#L21) | Ordinary endpoints give the incidence predicate, including loops and parallel edges. Binary means at most two distinct incident vertices per edge. It says nothing about dimension two. Connected concerns every pair of vertices. |
| A, distance | [minimum support and dist](https://github.com/gyx267/z4-tree-wiring-lean/blob/86b81a0095043e3e3c10bf9feb8a5b99110ba098/finite-graph/weighted-metric/WeightedEPR.lean#L30), [threeCost, nine, median and formula](https://github.com/gyx267/z4-tree-wiring-lean/blob/86b81a0095043e3e3c10bf9feb8a5b99110ba098/finite-graph/metric-formula/PlacementMetric.lean#L15) | Distance minimizes the sum of tariffs over a connecting edge set. With nonnegative lengths one can delete all but a simple path. The formula minimizes three median terms over a common vertex. |
| A, optimum | [weighted_D4_exact](https://github.com/gyx267/z4-tree-wiring-lean/blob/86b81a0095043e3e3c10bf9feb8a5b99110ba098/finite-graph/metric-formula/ExactD4.lean#L28), [lower_productCuts](https://github.com/gyx267/z4-tree-wiring-lean/blob/86b81a0095043e3e3c10bf9feb8a5b99110ba098/finite-graph/metric-formula/ExactD4.lean#L40), [weighted_D4_cut_relaxations_exact](https://github.com/gyx267/z4-tree-wiring-lean/blob/86b81a0095043e3e3c10bf9feb8a5b99110ba098/finite-graph/metric-formula/ExactD4.lean#L49) | Connected ordinary graph and nonnegative real tariffs. The ring statements give an attained optimum in widths 1, 2, 4 and a lane plan that fits and costs at most every positive integer product-cut vector. The lower bound alone has no ring parameter. The manuscript reduces extra components in §1. Separated marks make the problem infeasible. |
| B, necessity | [rank_obstruction](https://github.com/gyx267/z4-tree-wiring-lean/blob/86b81a0095043e3e3c10bf9feb8a5b99110ba098/triangle-gap/sources/TriangleFieldLower.lean#L19), [diagonal_commRing_exact_product_min](https://github.com/gyx267/z4-tree-wiring-lean/blob/86b81a0095043e3e3c10bf9feb8a5b99110ba098/triangle-gap/sources/TriangleModuli.lean#L58), [from_fit](https://github.com/gyx267/z4-tree-wiring-lean/blob/86b81a0095043e3e3c10bf9feb8a5b99110ba098/finite-graph/metric-formula/LowerPrice.lean#L16) | Over a field an adjacent product of four forces the opposite dimension to be at least four. Over a ring the triangle product is at least sixteen, attained at 4, 4, 1. Every ordinary fit implies the stated product cuts. No connectivity premise for this implication. |
| B, binary support | [Witness](https://github.com/gyx267/z4-tree-wiring-lean/blob/86b81a0095043e3e3c10bf9feb8a5b99110ba098/finite-graph/metric-formula/PlacementLower.lean#L21), [Serves](https://github.com/gyx267/z4-tree-wiring-lean/blob/86b81a0095043e3e3c10bf9feb8a5b99110ba098/finite-graph/metric-formula/PlacementCode.lean#L19), [connected_unit_witness](https://github.com/gyx267/z4-tree-wiring-lean/blob/86b81a0095043e3e3c10bf9feb8a5b99110ba098/finite-graph/metric-formula/ExactD4.lean#L15), [lane_witness_of_connected](https://github.com/gyx267/z4-tree-wiring-lean/blob/86b81a0095043e3e3c10bf9feb8a5b99110ba098/finite-graph/metric-formula/LaneBridge.lean#L381) | The two alternatives bound uses per edge. The structural premise needed by the lane construction has itself been proved. Shared vertices are allowed. The cycle argument in the paper is a separate presentation. |
| B, rounding | [Split, Triple, ProductCuts and UnitCuts](https://github.com/gyx267/z4-tree-wiring-lean/blob/86b81a0095043e3e3c10bf9feb8a5b99110ba098/finite-graph/metric-formula/LowerRounding.lean#L56), [round_both](https://github.com/gyx267/z4-tree-wiring-lean/blob/86b81a0095043e3e3c10bf9feb8a5b99110ba098/finite-graph/metric-formula/LowerRounding.lean#L331), [fits_unitCuts](https://github.com/gyx267/z4-tree-wiring-lean/blob/86b81a0095043e3e3c10bf9feb8a5b99110ba098/finite-graph/metric-formula/FixedWidths.lean#L82) | The rounding result gives two cut plans with a pointwise product bound and no coefficient assumption. Each fits by a separate sufficient condition over a commutative semiring. Neither plan has to fit within the original widths. |
| B, fixed widths | [coefficient assumptions](https://github.com/gyx267/z4-tree-wiring-lean/blob/86b81a0095043e3e3c10bf9feb8a5b99110ba098/finite-graph/metric-formula/FixedWidths.lean#L7), [fits_no3](https://github.com/gyx267/z4-tree-wiring-lean/blob/86b81a0095043e3e3c10bf9feb8a5b99110ba098/finite-graph/metric-formula/FixedWidths.lean#L89), [fits_no3_iff](https://github.com/gyx267/z4-tree-wiring-lean/blob/86b81a0095043e3e3c10bf9feb8a5b99110ba098/finite-graph/metric-formula/FixedWidths.lean#L98), [fits_binary_iff](https://github.com/gyx267/z4-tree-wiring-lean/blob/86b81a0095043e3e3c10bf9feb8a5b99110ba098/finite-graph/metric-formula/FixedWidths.lean#L104) | The forward construction works over a commutative semiring. Both equivalences use rings and ordinary endpoints, without connectivity. The first excludes dimension three on every edge. The second assumes the exponents are bounded by two. The one-trit observation in §4 is a written consequence. |
| C, field obstruction | [net and dims](https://github.com/gyx267/z4-tree-wiring-lean/blob/9c60fedf1e5cdf5c1dc2692fe1a6caa947af679e/finite-graph/trit-cut-obstruction/TritContraction.lean#L11), [extract_dual](https://github.com/gyx267/z4-tree-wiring-lean/blob/9c60fedf1e5cdf5c1dc2692fe1a6caa947af679e/finite-graph/trit-cut-obstruction/TritFactor.lean#L80), [rank_false](https://github.com/gyx267/z4-tree-wiring-lean/blob/9c60fedf1e5cdf5c1dc2692fe1a6caa947af679e/finite-graph/trit-cut-obstruction/RankCases.lean#L245), [field_impossible](https://github.com/gyx267/z4-tree-wiring-lean/blob/9c60fedf1e5cdf5c1dc2692fe1a6caa947af679e/finite-graph/trit-cut-obstruction/TritObstruction.lean#L20) | A, B, C, X, Y are 0, 1, 2, 3, 4. Edge order is AX, AY, XY, BC, XB, YC. Dual bases and the projection argument work over an arbitrary field. |
| C, ring and layout | [impossible](https://github.com/gyx267/z4-tree-wiring-lean/blob/9c60fedf1e5cdf5c1dc2692fe1a6caa947af679e/finite-graph/trit-cut-obstruction/TritObstruction.lean#L45), [ordinary_impossible](https://github.com/gyx267/z4-tree-wiring-lean/blob/9c60fedf1e5cdf5c1dc2692fe1a6caa947af679e/finite-graph/trit-cut-obstruction/TritObstruction.lean#L53), [obstruction](https://github.com/gyx267/z4-tree-wiring-lean/blob/9c60fedf1e5cdf5c1dc2692fe1a6caa947af679e/finite-graph/trit-cut-obstruction/TritObstruction.lean#L136) | A hypothetical fit maps to a residue field. The example has distinct marks, positive widths, a connected ordinary graph, both exact cut minima and no fit. The layout statement fixes the grouped widths exactly. It makes no assertion against enlarged widths. |

The common-cycle proof, the complexity discussion, the minimum-size proof and the orientation and half-integral consequences are not certified as written by the snapshots. The finite checks below cannot rule out arbitrary tensors over a field. In particular, infeasibility in C rests on the algebraic proof, independently supported by the archived Lean endpoint.

## Reproduction

From the directory containing `paper/`, run with Python 3.9 or newer, standard library only, with assertions enabled.

```bash
python3 -B paper/check_d4.py
```

This run checks the manifest structure and the finite examples. To reproduce the source checks as well, point the script to two checkouts at the exact commits above and to the unchanged baseline manuscript.

```bash
python3 -B paper/check_d4.py \
  --base /path/to/paper/ThreeTerminalD4.md \
  --metric-root /path/to/metric-checkout \
  --trit-root /path/to/mixed-checkout
```

The recorded run used Python 3.12.16 and `--flat` with separate, basename-indexed source directories downloaded from the pinned commits. All 39 and 27 source fingerprints in [LeanSources.tsv](LeanSources.tsv) matched. The two lists have 21 files in common with identical bytes, giving 45 distinct sources. The original manuscript SHA-256 was `09e903a76ff0333f34af30c9942671e9e3d1121f3ee5217887f3521544b51e03`.

* The indicator tables were contracted at every physical input for the three triangles. The script counts the four leading triples in the CLVW construction and evaluates the KMZ numerical formula. It does not infer exact restrictions from degenerations.
* For C it computes 12 binary partitions and 9 three-colour partitions, checks both rounded plans and enumerates all 51 proper vertex identifications. The latter test checks inherited cuts. Feasibility of all those folds is proved in §7.1.
* For one helper it checks all 4,096 assignments from widths 1, 2, 3, 4 to the six possible edges. Of these, 1,222 fail the cuts, 2,780 pass the binary baseline and 94 require the triangle argument. Width one represents a missing edge. The general bound uses a written reduction.
* The seven-vertex example is checked by 512 edge subsets, a distance computation and 19,683 capped lane plans. The result is tree cost 8 and two-bit cost 15.
* The orientation test enumerates every integral split per edge in two finite families. It compares reachability by directed cut capacities to the unsigned two- and three-block conditions. It covers 729 capacity profiles on four vertices and 1,024 on five vertices. The proof in §7.2 concerns all sizes.

## Historical Lean records

The [metric record](https://github.com/gyx267/z4-tree-wiring-lean/blob/86b81a0095043e3e3c10bf9feb8a5b99110ba098/finite-graph/metric-formula/verification.txt) reports 39 modules, 1,205 declarations, 759 theorem declarations. The [mixed record](https://github.com/gyx267/z4-tree-wiring-lean/blob/9c60fedf1e5cdf5c1dc2692fe1a6caa947af679e/finite-graph/trit-cut-obstruction/verification.txt) reports 27 modules, 916 declarations, 530 theorem declarations. Both record Lean 4.19.0, Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b` and kernel replay with `propext`, `Classical.choice` and `Quot.sound`. The metric record also describes an earlier rejected build and the resolution before the archived successful replay.

The files and reports were read and checked against the stated scopes. **This revision did not invoke Lean or change any Lean source.** For an independent kernel replay use the original [metric script](https://github.com/gyx267/z4-tree-wiring-lean/blob/86b81a0095043e3e3c10bf9feb8a5b99110ba098/finite-graph/metric-formula/replay.sh) and [mixed script](https://github.com/gyx267/z4-tree-wiring-lean/blob/9c60fedf1e5cdf5c1dc2692fe1a6caa947af679e/finite-graph/trit-cut-obstruction/replay.sh) from their respective checkouts. Each requires an absolute Lean executable, a matching built Mathlib checkout and a fresh output directory.

```bash
bash finite-graph/metric-formula/replay.sh "$LEAN_BIN" "$MATHLIB" /absolute/new-metric-output
bash finite-graph/trit-cut-obstruction/replay.sh "$LEAN_BIN" "$MATHLIB" /absolute/new-mixed-output
```

No priority claim follows from a fingerprint check, a successful enumeration or a kernel replay. The literature audit identifies the exact prior claims used and the limits of access to original versions.

## Reference copies

These SHA-256 fingerprints identify the sixteen PDF copies consulted for the [evidence table](LiteratureAudit.md). The two RT rows use one paper. See the links there for versions and pages. Access to the 2003 Kriesell paper was limited to bibliographic metadata, so the Kriesell file listed here is his later summary. A publisher may regenerate a PDF without changing its text. No third-party PDF is redistributed.

| Reference | SHA-256 |
|---|---|
| arXiv 0804.4455 | `fcdbc567ea1237c145a518a61a76ebee76495a45396cf927b19c8973afbefb62` |
| arXiv 0908.2847 | `33e5024a4bc023c3d54a86d292612e2e875725793d0e1da32819f224e90d4a74` |
| arXiv 1508.04644 | `9eb46dec58396e6f7df977c1fe0c7054931607152b432ccbf72b36bec7420c9d` |
| arXiv 1603.03964 | `5c14c424554d3efc2c949bd2082e1b8e5f033e416e833fb3b3ef11bec4478810` |
| arXiv 1809.08185 | `424ea497f50432ccc0f5c07fa559ba87150dfb86f3686920da5e2c7d77f63b00` |
| arXiv 1910.03315 | `aa7cc1803863e10eba43f05750b198bc15e1bcd4448ea0097ad2af26cc8db74f` |
| arXiv 2002.09472 | `0050e7f436164ff0e08fc97ae03eb15e2c14a0fa62852b9d1a3e471f57414ca0` |
| arXiv 2307.07394 | `4c77b74c1d2fa34bf6d5cb79b2800d2a9fe4c0d64206782ecec9239ba8d07b5e` |
| arXiv 2307.08555 | `fa31691f3a2078817a9723f6b80bba191ef466cf7709640a6cf8c6a72e5a6057` |
| arXiv 2511.02081 | `8e934bcff09d1fe77f5e931c618bf55fca3adc07bc53a674651dec523ec0cbbc` |
| Janssen & Manley | `4196eab813341b8761ced64116a9186cc0c30888b548b072417bfed2533126b4` |
| Filipecki & Van Vyve (author manuscript) | `131588c638ac7a65690fcc266fc155b50ac902585bfff5d2cf5994e09627817c` |
| Kriesell (Hamburg 313) | `15de81cf8d867016ea26e377dec5a2c8debd3680ab8111fe0298f609ddc9601d` |
| Király & Lau (conference) | `42d076e6622f73973c4b76d5904747f141f17c44c1a860522f48e89426926882` |
| Li & Li (CISS 2004) | `341b70d76d15e106d7f91c3cd09dc73e843371aad22073229f132e0d53c65a3e` |
| Li, Li, Jiang & Lau | `60ad971f5d986b0c821a57912f0d35ad9b847e2781fe4227106d148ddc9cd334` |
