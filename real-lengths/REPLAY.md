# Z/4 tensor wiring on finite real-weighted tree subdivisions

**AI disclosure.** AI agents developed the mathematical argument, wrote the
Lean formalization, and independently reviewed and replayed the proof.
This is not a claim of human peer review or publication priority.

The theorem `AddressTree.Subdivision.z4_uniform_real_subdivision_optimum`,
in `ArithmeticRealSubdivision.lean`, extends the repository's rational-length
result to arbitrary **nonnegative real** segment lengths on a specified finite
subdivision of a rooted tree. The old physical dimensions are positive; any
inserted vertex has physical dimension one. The local tensors are over Z/4.
Every competing finite registry has positive wire dimensions and its wire ends
are at old or inserted vertices of the same subdivision. For each fixed
subdivision, the same attaining registry works for **every** length assignment
and every admissible competing registry.

For a network the cost is the sum, over its wires, of the wire's path length
times the natural logarithm of its dimension. The minimum is the sum over
original edges of their length times `log(max(1, r))`, where `r` is the
least number of generators of the row span across that cut, and an original
edge's length is the sum of its segment lengths.

The companion theorem in `ArithmeticPointwiseSubdivision.lean` verifies
the stronger componentwise comparison: the product of all wire dimensions
crossing each refined segment is minimized simultaneously. Path accounting,
positivity of the cut products, and monotonicity of the logarithm give the
real-weighted comparison. All finite subdivisions are allowed, but the theorem
does not quantify a single registry over different subdivision choices.
It does not address negative weights, off-tree sites, or other moduli.

## Reproduce

Use Bash, Git, a SHA-256 checksum utility, Lean 4.19.0 and its Lake on PATH.
From this supplement directory:

```sh
# Optional if the manifest just came from a verified checkout:
sha256sum -c SHA256SUMS.real   # or: shasum -a 256 -c SHA256SUMS.real

git clone https://github.com/gyx267/z4-tree-wiring-lean.git z4-base
git -C z4-base checkout --detach 95c05ca1e6077953db7ffba620c9ce60e1cbfaba

git clone --branch v4.19.0 --depth 1 https://github.com/leanprover-community/mathlib4.git
(cd mathlib4 && lake exe cache get Mathlib/Analysis/SpecialFunctions/Log/Basic.lean)

bash check-real.sh ./mathlib4 ./z4-base
```

When the base files and this supplement are in the same directory, the second
argument can be omitted. If the supplement is in a subdirectory, pass the base
source directory explicitly as in the example. `toolchain-versions.lock` pins the Lean
commit, mathlib commit, and Git blob of mathlib's exact upstream Lake manifest,
which records the transitively pinned package revisions. `base-source.sha256`
pins the 46 original Lean files and their toolchain file. The script checks
those source hashes and compiles all 48 Lean modules in a fresh temporary
object directory with warnings as errors. It uses already-prepared pinned
mathlib objects, not prebuilt objects from this Z/4 project. Both public
extension endpoints report only `propext`, `Classical.choice`, and `Quot.sound`.
