# Weighted EPR distance and three-terminal Steiner certificates

AI-developed proofs and verification. No priority claim.

* WeightedEPR.lean: RealDistance.dist defines the graph metric as the minimum tariff among reachable finite edge supports. A minimum and the distance axioms are proved, and a lane with exactly the minimum weight is extracted. weighted_epr_exact proves that the ordinary-wire OptCost of EPR equals the sum of the three weighted pair distances.
* WeightedSteiner.lean: weighted_steiner_iff identifies the minimum spanning-support weight with the minimum sum of three vertex distances. route_from_spans constructs a routing certificate on a subset of any spanning support. steiner_priced_upper realizes any target at bit cost at most twice that support weight. weighted_median_exact proves equality with the perimeter for singleton-rank-4 targets when a metric median exists.
* BLOCK-CACTUS.md: rigorous written graph/tensor proofs of the central-block reduction and D4 cactus formula. These two extensions are not claimed to be fully Lean formalized. check_blocks.py checks the graph combinatorics on finite examples with integer tariffs, zero rates and repeated terminal sites.

All cost results are in bit units (ordinary logarithmic cost divided by log 2), for nonnegative real tariffs and a nonzero commutative coefficient ring. No general D4 Steiner equality is asserted for arbitrary graphs.

## Reproduce

Place this feature directory at finite-graph/weighted-metric. It requires integration of the companion butterfly shared modules into finite-graph/butterfly: WireMetric.lean, Partitions.lean, Weighted.lean, and MetricLower.lean. These are not duplicated on this feature branch.

Use the repository's pinned Lean 4.19.0 and Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b dependency setup.

    bash finite-graph/weighted-metric/replay.sh /path/to/bin/lean /path/to/mathlib4 /absolute/new-output-directory
    python3 finite-graph/weighted-metric/check_blocks.py

The replay wrapper invokes the existing triangle-gap/replay.py and pins 24 top-level source hashes in SHA256SUMS. If companion sources change, first audit and independently rebuild/replay, then refresh the manifest. No Mathlib cache, shared Lean source, or binary is duplicated. verification.txt records the clean-source build, independent trust-zero replay, axiom checks and finite combinatorial checks.
