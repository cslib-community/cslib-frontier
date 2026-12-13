/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.HoffmanSingletonMooreAndFriendship.ConferenceAndPaley
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.HoffmanSingletonMooreAndFriendship.Friendship
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.HoffmanSingletonMooreAndFriendship.HoffmanSingleton
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.HoffmanSingletonMooreAndFriendship.MooreBoundsAndStronglyRegular
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.HoffmanSingletonMooreAndFriendship.StronglyRegularKrein
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.HoffmanSingletonMooreAndFriendship.StronglyRegularRationality

/-!
# Moore Bounds, Strongly Regular Obstructions, Hoffman–Singleton, and Friendship

Umbrella re-export module for pure-Mathlib, strictly zero-`Real` (`assert_not_exists Real`)
algebraic and extremal graph theory on Moore graphs, strongly regular graphs, and friendship graphs.

The development is organized into six topic submodules under
`CslibFrontier.Foundations.Combinatorics.SimpleGraph.HoffmanSingletonMooreAndFriendship`:

* `MooreBoundsAndStronglyRegular`: general diameter-`d` and diameter-`2` Moore bounds (`mooreBound`,
  odd-cycle sharpness), `IsStronglyRegular`, rectangular double-counting, complement `SRG`
  parameters, and the Bose–Mesner quadratic identity `A² = (k - μ) I + (λ - μ) A + μ J`.
* `StronglyRegularRationality`: Tier 1 (Bose, 1963) pure-`ℚ`/`ℤ` rationality and eigenvalue
  multiplicity integrality dichotomy via orthogonal-hyperplane involution splitting and spectral
  idempotents.
* `StronglyRegularKrein`: Tier 2 (Scott, 1973) Krein inequalities via a pure-`ℚ` Bose–Mesner
  idempotent cubic sum-of-squares identity.
* `ConferenceAndPaley`: Tier 3 (Belevitch, 1950; van Lint–Seidel, 1966) conference graph two-square
  theorem via bordered Seidel orthogonality, Bruck–Ryser four-variable reduction, and Aubry descent;
  concrete nonexistence witnesses across all three tiers; and finite-field Paley `SRG` realizations.
* `HoffmanSingleton`: Hoffman–Singleton (1960) `k ∈ {2, 3, 7, 57}` classification of girth-`5`
  Moore graphs, local characterization, and explicit realizations of `C_5`, Kneser's Petersen graph,
  and Robertson's `50`-vertex Hoffman–Singleton graph.
* `Friendship`: Erdős–Rényi–Sós (1966) Friendship Theorem characterizing finite nonempty friendship
  graphs as odd-order windmill graphs, paired with `windmillGraph t`.

## Main definitions

* `Cslib.Combinatorics.MooreAndFriendship.mooreBound`,
  `Cslib.Combinatorics.MooreAndFriendship.commonNeighborCard`,
  `Cslib.Combinatorics.MooreAndFriendship.IsStronglyRegular`,
  `Cslib.Combinatorics.MooreAndFriendship.srgDiscriminant`,
  `Cslib.Combinatorics.MooreAndFriendship.srgTraceOrth`,
  `Cslib.Combinatorics.MooreAndFriendship.paleySRGGraph`,
  `Cslib.Combinatorics.MooreAndFriendship.IsMooreGraphGirthFive`,
  `Cslib.Combinatorics.MooreAndFriendship.PetersenMooreVertex`,
  `Cslib.Combinatorics.MooreAndFriendship.petersenMooreGraph`,
  `Cslib.Combinatorics.MooreAndFriendship.HoffmanSingletonVertex`,
  `Cslib.Combinatorics.MooreAndFriendship.hoffmanSingletonAdj`,
  `Cslib.Combinatorics.MooreAndFriendship.hoffmanSingletonGraph`,
  `Cslib.Combinatorics.MooreAndFriendship.IsFriendshipGraph`,
  `Cslib.Combinatorics.MooreAndFriendship.IsWindmillGraph`,
  `Cslib.Combinatorics.MooreAndFriendship.windmillGraph`.

## Main results

* `Cslib.Combinatorics.MooreAndFriendship.card_le_mooreBound_of_forall_edist_le`,
  `Cslib.Combinatorics.MooreAndFriendship.card_le_sq_add_one_of_forall_edist_le_two`,
  `Cslib.Combinatorics.MooreAndFriendship.card_cycleGraph_odd_eq_mooreBound`.
* `Cslib.Combinatorics.MooreAndFriendship.IsStronglyRegular.degree_mul_eq_and_compl`,
  `Cslib.Combinatorics.MooreAndFriendship.IsStronglyRegular.adjMatrix_sq_eq`,
  `Cslib.Combinatorics.MooreAndFriendship.IsStronglyRegular`
  (`.rationality_and_multiplicity_integrality`),
  `Cslib.Combinatorics.MooreAndFriendship.IsStronglyRegular.scott_krein_bounds`,
  `Cslib.Combinatorics.MooreAndFriendship.IsStronglyRegular.conference_exists_sq_add_sq`,
  `Cslib.Combinatorics.MooreAndFriendship.not_exists_isStronglyRegular_obstruction_witnesses`,
  `Cslib.Combinatorics.MooreAndFriendship.isStronglyRegular_paleySRGGraph`.
* `Cslib.Combinatorics.MooreAndFriendship.isMooreGraphGirthFive_iff_isStronglyRegular`,
  `Cslib.Combinatorics.MooreAndFriendship.exists_isMooreGraphGirthFive_iff_local`,
  `Cslib.Combinatorics.MooreAndFriendship.hoffman_singleton_classification`,
  `Cslib.Combinatorics.MooreAndFriendship.isMooreGraphGirthFive_cycleGraph_five`,
  `Cslib.Combinatorics.MooreAndFriendship.isMooreGraphGirthFive_petersenMooreGraph`,
  `Cslib.Combinatorics.MooreAndFriendship.isMooreGraphGirthFive_hoffmanSingletonGraph`.
* `Cslib.Combinatorics.MooreAndFriendship.erdos_renyi_sos_friendship_iff`,
  `Cslib.Combinatorics.MooreAndFriendship.IsFriendshipGraph.odd_card`,
  `Cslib.Combinatorics.MooreAndFriendship.isFriendshipGraph_windmillGraph`.

## Implementation notes

This file is a thin `public import` umbrella preserving the exact public namespace
`Cslib.Combinatorics.MooreAndFriendship` and `assert_not_exists Real` guarantee for downstream
clients.

## References

* C. Godsil and G. Royle, *Algebraic Graph Theory* [GodsilRoyle2001].
* A. J. Hoffman and R. R. Singleton, *On Moore graphs with diameters 2 and 3* (1960).
* R. C. Bose, *Strongly regular graphs, partial geometries and partially balanced designs* (1963).
* L. L. Scott Jr., *A condition on Higman's parameters* (1973).
* V. Belevitch, *Theorem of 2n-terminal networks with application to conference telephony* (1950).
* J. H. van Lint and J. J. Seidel, *Equilateral point sets in elliptic geometry* (1966).
* P. Erdős, A. Rényi, and V. T. Sós, *On a problem of graph theory* (1966).
-/

assert_not_exists Real
