# Exact Z/pᵏ wiring optimum on rationally weighted tree subdivisions

**AI disclosure.** AI agents developed the mathematical argument, wrote the
Lean formalization, and independently reviewed and replayed the proof. This
is not a claim of human peer review, publication priority, or a solution to
general arithmetic tensor geometry.

The endpoint is
`AddressTree.Subdivision.ModRouting.primePower_uniform_rational_subdivision_optimum`
in `ArithmeticResidueNRationalOptimum.lean`. It applies to prime-power
moduli and tensors on the finite rooted trees encoded by the project's
`Shapes` interface. Original physical dimensions are positive. For each
specified finite subdivision, new vertices have one-dimensional physical
ports. The input tensor is extended by ignoring those trivial ports.

For an original edge e, let r(e) be the least number of generators of the
module spanned by the rows of the corresponding tensor flattening over the
residue ring. The optimal direct registry assigns width max(1,r(e)) to the
stretched original edge. Its coefficients and widths are chosen before the
lengths: the same registry realizes the tensor and attains the minimum for
every assignment of nonnegative rational segment lengths, all equivalent
fraction encodings, and every positive common clearing denominator.

The formal objective is the product of positive wire dimensions raised to
their path lengths after clearing denominators. The endpoint proves equality
with the product over original edges of max(1,r(e)) raised to the cleared
original length; that length is the sum of the segment lengths. It also
proves the equal refined-edge product and a lower bound for every competing
ordinary registry that realizes the tensor on the same refined tree.
Competitors may connect any original or inserted vertices with a finite
duplicate-free list of wire labels of positive dimensions, and routing
distances follow the unique tree paths.

The theorem does not assert a shared registry across different subdivision
choices, arbitrary real lengths for prime-power moduli, general moduli, or
off-tree auxiliary sites. A separate conditional theorem parameterizes the
scalar free-split property; only the prime-power instance is discharged here.

## Reproduce

Requires Bash and official Lean 4.19.0 (compiler commit `6caaee842e94`), plus
`sha256sum` or `shasum`. The proof uses Lean core and Std only; it does not
require mathlib. Run from this supplement's directory:

```sh
git clone https://github.com/gyx267/z4-tree-wiring-lean.git z4-base
git -C z4-base checkout --detach 95c05ca1e6077953db7ffba620c9ce60e1cbfaba
bash check-prime-power.sh ./z4-base
```

If the supplement and base source files are in the same directory, omit the
argument. For a supplement in a repository subdirectory, pass the repository
root explicitly. The script verifies the base and supplement manifests and
rebuilds all 57 Lean modules into a fresh temporary directory with warnings
as errors. The endpoint's `#print axioms` reports only `propext`,
`Classical.choice`, and `Quot.sound`.
