/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Nondeterministic.UniqueDisjointnessUpper.Partition
public import CslibFrontier.Computability.Communication.Nondeterministic.UniqueDisjointnessUpper.Cover

/-!
# Upper bounds on the partition rank and covering rank of unique disjointness

Root umbrella module re-exporting Igor S. Sergeev's upper bounds on the SUM-rank
(`partitionCoverNumber`) and OR-rank (`coverNumber`) of `uniqueDisjointnessRel`
[Sergeev2026UniqueDisjointness]:

1. **SUM-rank / partition cover number** (`UniqueDisjointnessUpper.Partition`,
   [Sergeev2026UniqueDisjointness, §2, Theorem 1, pp. 3–4]):
   `partitionCoverNumber_uniqueDisjointnessRel_le_shifted`,
   `partitionCoverNumber_uniqueDisjointnessRel_cube_le`,
   `partitionCoverNumber_uniqueDisjointnessRel_le`,
   `exists_partitionCoverNumber_uniqueDisjointnessRel_le_rpow`, and
   `eventually_partitionCoverNumber_uniqueDisjointnessRel_lt`.
2. **OR-rank / covering number** (`UniqueDisjointnessUpper.Cover`,
   [Sergeev2026UniqueDisjointness, §3, Theorem 2, pp. 4–6]):
   `exists_coverNumber_uniqueDisjointnessRel_le`,
   `two_pow_mul_coverNumber_uniqueDisjointnessRel_le`, and
   `exists_poly_coverNumber_uniqueDisjointnessRel`.

## Implementation notes

The shared internal weight-slice, Hamming-syndrome, and Lovász–Stein bridge
(`UniqueDisjointnessUpper.CoverBridge`) is imported privately by both
`UniqueDisjointnessUpper.Partition` and `UniqueDisjointnessUpper.Cover`.

## References

* [V. Kaibel, S. Weltge, *A short proof that the extension complexity of the correlation polytope
  grows exponentially*][KaibelWeltge2015], §2 (proof of Theorem 1, p. 3) and §3 (p. 3)
* [I. S. Sergeev, *Upper Bounds for the Monotone Rank of the Unique Disjointness Matrix*]
  [Sergeev2026UniqueDisjointness], §2 (Theorem 1) and §3 (Theorem 2)
-/
