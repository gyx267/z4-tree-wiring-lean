# All positive moduli and real weighted trees: source and audit

This directory contains all 66 Lean project modules from the independently
replayed development. It is self-contained with respect to project source.
AI agents produced the development and did the independent review.
This is not human peer review or a claim to mathematical priority.

**Main theorem:** `AddressTree.Subdivision.ModRouting.all_moduli_uniform_real_subdivision_optimum`
in `project-src/ArithmeticResidueNAllModuliRealOptimum.lean`.
It uses mathlib's `Real.log`, for any positive residue-ring modulus and
arbitrary nonnegative real segment lengths, on each fixed finite tree
subdivision. One realizing ordinary registry is selected before every
allowed weighting and contender. The theorem compares finite positive-width
ordinary wires between vertices of that same refined tree. It does not allow
off-tree vertices, arbitrary metric spaces, or require a common registry
across different subdivisions.

## Exact inputs

- `PROOF-SOURCE-SHA256SUMS`: each of the 66 original proof files. The 46
  root + 11 prime-power files come from
  [public Git commit e56af5c647c66b85ff590fcb6c75872300480d01](https://github.com/gyx267/z4-tree-wiring-lean/tree/e56af5c647c66b85ff590fcb6c75872300480d01).
  The 6 all-moduli rational files were recovered byte-for-byte against their
  prior reviewed SHA-256 values. The last 3 real modules also match the exact
  independently reviewed inputs. `MODULE-GRAPH.tsv` records build order, proof layer,
  and direct imports; `MODULES` is its replay order.
- Lean: official 4.19.0, compiler commit `6caaee842e94`.
- Mathlib: release `v4.19.0`, immutable commit
  `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Its exact upstream
  `lake-manifest.json` is pinned in `pins/`, including each transitive
  package revision. No Mathlib source or precompiled files are bundled.
- `audit/lean/` contains the clean-replay endpoint outputs and
  endpoint/axiom probe; `audit/math-read.md` is the separate mathematical read
  of the exact sources. That report describes its own role and leaves
  compilation to the Lean evidence. The final theorem's printed axiom set:
  `propext`, `Classical.choice`, and `Quot.sound`.

## Replay

Prerequisites: Git, Bash, Python 3, a SHA-256 utility, and official matching
Lean and Lake. Optional local inspection without building:

```sh
bash check.sh --inspect
```

Get Mathlib in a separate directory and pin before fetching dependencies:

```sh
git clone https://github.com/leanprover-community/mathlib4.git /path/to/mathlib4
git -C /path/to/mathlib4 checkout --detach c44e0c8ee63ca166450922a373c7409c5d26b00b
(cd /path/to/mathlib4 && lake exe cache get Mathlib.Analysis.SpecialFunctions.Log.Basic)
bash check.sh /path/to/mathlib4
```

Use explicit `LEAN_BIN` and `LAKE_BIN` paths to the same release if needed
for the final check. Cache setup normally needs network and retrieves
Mathlib/project dependency artifacts, not these proofs. To avoid the
third-party cache, build the imported library target from the pinned
Mathlib sources with `lake build Mathlib.Analysis.SpecialFunctions.Log.Basic`
in that checkout instead. Do not rerun an unpinned `lake update` to change the
lockfile. For offline replay, provision the pinned dependency checkout and
its build outputs in advance.

The check uses a fresh temporary output directory, compiles the 66 project
modules with warnings-as-errors, and runs the endpoint/axiom probe. To retain
a new replay log without changing this source tree, use Bash with pipefail,
e.g. `set -o pipefail; bash check.sh /path/to/mathlib4 2>&1 | tee new-replay.log`,
then record its SHA-256 and the Git revision checked out. The included logs
are selected outputs from the independent audit. The audit rebuilt all 66
project modules from source with warnings treated as errors.

## Mathematical context

- [Wanhong Huang, *Arithmetic Tensor Fields*](https://huang-wanhong.com/2026/12/16/arithmetic-tensor-fields/), Theorems 3.3 and 3.7: typed simultaneous Smith minima and CRT; specializing to subtree sorts gives the direct cut dimensions.
- [Ke Ye and Lek-Heng Lim, *Tensor Network Ranks*](https://arxiv.org/abs/1801.02662): tree tensor-network ranks and edge-cut flattenings over fields.
- [*Arithmetic Tensor Geometry*](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex): wire-network language and length/log-dimension cost framework.

The scoped result here is a Lean formalization including a routed cut lower
bound for arbitrary valid contenders on the refined tree and the exact real
cost identity. It makes no mathematical priority or firstness claim.
