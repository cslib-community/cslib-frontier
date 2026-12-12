/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.DecisionTree.SimplicialTopologyAndSwitching.Homology
public import CslibFrontier.Computability.DecisionTree.SimplicialTopologyAndSwitching.Evasiveness
public import CslibFrontier.Computability.DecisionTree.SimplicialTopologyAndSwitching.Switching

/-!
# Simplicial topology, Whitehead collapsibility, evasiveness, and switching bounds

Umbrella module re-exporting finite abstract simplicial complexes
(`Cslib.Combinatorics.AbstractSimplicialComplex`), their reduced homology and Whitehead
collapsibility, simplicial decision-tree evasiveness, and multi-stage Håstad switching `AC⁰`
circuit lower bounds [Hastad1986], [Jukna2012], [RivestVuillemin1976].

## Submodules

* `CslibFrontier.Computability.DecisionTree.SimplicialTopologyAndSwitching.Homology`: finite
  abstract simplicial complexes, `outsideIndicator`, `reducedEulerChar`, `kFaces`, `linkInduced`,
  `map`, `singleVertex`, `IsFreeFacePair`, `WhiteheadCollapsible`, augmented boundary matrices and
  `reducedBetti`, chain nilpotence `∂_k * ∂_{k+1} = 0`, invariance of reduced Betti numbers under
  Whitehead collapses and monotone embeddings, and the elementary `p`-group orbit-counting
  congruence.
* `CslibFrontier.Computability.DecisionTree.SimplicialTopologyAndSwitching.Evasiveness`: concrete
  zero-Euler-characteristic witness `wedgeCircleSphereComplex` (`χ̃ = 0`, `β̃₁ = β̃₂ = 1`),
  cone-gluing collapsibility, per-input evasiveness, and full decision-tree complexity for
  non-Whitehead-collapsible complexes.
* `CslibFrontier.Computability.DecisionTree.SimplicialTopologyAndSwitching.Switching`:
  `HasLinkPersistenceCount`, multi-stage Håstad switching `AC⁰` circuit size lower bounds, depth-`2`
  monotone DNF circuits for outside indicators, and the asymmetric zero-Euler-characteristic family
  `wedgeJoinSkeleton`.

## Main definitions

* `Cslib.Combinatorics.AbstractSimplicialComplex`
* `Cslib.Combinatorics.AbstractSimplicialComplex.outsideIndicator`,
  `Cslib.Combinatorics.AbstractSimplicialComplex.reducedEulerChar`,
  `Cslib.Combinatorics.AbstractSimplicialComplex.linkInduced`,
  `Cslib.Combinatorics.AbstractSimplicialComplex.IsFreeFacePair`,
  `Cslib.Combinatorics.AbstractSimplicialComplex.WhiteheadCollapsible`
* `Cslib.Combinatorics.AbstractSimplicialComplex.boundaryMatrix`,
  `Cslib.Combinatorics.AbstractSimplicialComplex.reducedBetti`
* `Cslib.Combinatorics.AbstractSimplicialComplex.wedgeCircleSphereComplex`,
  `Cslib.Combinatorics.AbstractSimplicialComplex.wedgeJoinSkeleton`,
  `Cslib.Combinatorics.AbstractSimplicialComplex.HasLinkPersistenceCount`

## Main results

* `Cslib.Combinatorics.AbstractSimplicialComplex.boundaryMatrix_mul_succ_eq_zero`
* `Cslib.Combinatorics.AbstractSimplicialComplex.WhiteheadCollapsible.reducedEulerChar_eq_zero`,
  `Cslib.Combinatorics.AbstractSimplicialComplex.WhiteheadCollapsible.reducedBetti_eq_zero`
* `Cslib.Combinatorics.AbstractSimplicialComplex.reducedEulerChar_sub_one_dvd_of_pGroup_transitive`,
  `Cslib.Combinatorics.AbstractSimplicialComplex.not_whiteheadCollapsible_of_pGroup_transitive`
* `AbstractSimplicialComplex.exists_queries_eq_univ_of_not_whiteheadCollapsible`,
  `AbstractSimplicialComplex.decisionTree_complexity_eq_card_of_not_whiteheadCollapsible`,
  `AbstractSimplicialComplex.decisionTree_complexity_eq_card_of_reducedBetti_pos`
* `Cslib.Combinatorics.AbstractSimplicialComplex.exists_depth_le_two_circuit_outsideIndicator`
* `Cslib.Combinatorics.AbstractSimplicialComplex.ac0_size_lower_bound_of_hasLinkPersistenceCount`,
  `Cslib.Combinatorics.AbstractSimplicialComplex.ac0_size_lower_bound_wedgeJoinSkeleton`,
  `Cslib.Combinatorics.AbstractSimplicialComplex.ac0_size_lower_bound_wedgeJoinSkeleton_half`

## Implementation notes

Downstream callers may import this umbrella module for the full API or import `Homology`,
`Evasiveness`, or `Switching` directly to keep their transitive dependency footprint minimal.

## References

* [J. Håstad, *Almost optimal lower bounds for small depth circuits*][Hastad1986]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
* [R. L. Rivest, J. Vuillemin, *On recognizing graph properties from adjacency
  matrices*][RivestVuillemin1976]
-/
