/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.TuttePolynomialAndStanleyReciprocity.ActivityAndBeta
public import CslibFrontier.Foundations.Combinatorics.TuttePolynomialAndStanleyReciprocity.Flows
public import CslibFrontier.Foundations.Combinatorics.TuttePolynomialAndStanleyReciprocity.StanleyReciprocity

/-!
# Multigraph Tutte polynomial, Crapo activity, Whitney NBC, Tutte flows, and Stanley reciprocity

Umbrella module re-exporting the algebraic and enumerative theory of the Tutte polynomial on finite
edge-indexed multigraphs (allowing self-loops and parallel edges) without `Real`:

* `TuttePolynomialAndStanleyReciprocity.Basic`: `EdgeGraph`, connectivity (`EdgeAdj`, `WalkSteps`,
  `EdgeConn`, `connSetoid`), `compCount`, `edgeRank`, `edgeNullity`, `IsLoop`, `IsBridge`,
  `IsOrdinary`, `deleteEdge`, `contractEdge`, `edgeDisjointUnion`, `flipOrient`, and rank–nullity
  deletion–contraction lemmas.
* `TuttePolynomialAndStanleyReciprocity.TuttePoly`: `tuttePoly`, deletion–contraction recurrences,
  disjoint-union multiplicativity, orientation invariance, coefficient nonnegativity and degree
  bounds, the division-free universal recipe `eq_tutteRecipeEval`, and the evaluation atlas at
  `(1, 1)`, `(2, 1)`, `(1, 2)`, `(2, 2)`, and `(0, 0)`.
* `TuttePolynomialAndStanleyReciprocity.ActivityAndBeta`: Crapo's (1969) activity expansion
  `tuttePoly_eq_sum_activities` and Crapo's (1967) beta-invariant nonnegativity and duality
  `betaInvariant_nonneg_and_duality`.
* `TuttePolynomialAndStanleyReciprocity.ChromaticAndNBC`: `chromPoly`, proper coloring evaluation
  and Tutte specialization `eval_chromPoly_nat_and_tutte`, and Whitney's (1932) no-broken-circuit
  theorem `chromPoly_eq_sum_nbcCount` via the Blass–Sagan (1997) involution.
* `TuttePolynomialAndStanleyReciprocity.Flows`: Tutte's (1954) group-independent nowhere-zero
  `H`-flow theorem `card_nowhereZeroFlows_eq_tuttePoly` and Tutte's (1950) integer nowhere-zero
  `k`-flow equivalence `exists_intNowhereZeroKFlow_iff`.
* `TuttePolynomialAndStanleyReciprocity.StanleyReciprocity`: acyclic orientations
  `IsAcyclicOrient`, Stanley's (1973) chromatic reciprocity theorem
  `stanley_chromatic_reciprocity`, and
  `#AcyclicOrientations(G) = (-1)^{|V|} χ_G(-1) = T_G(2, 0)`
  (`card_acyclicOrientations_eq_chromPoly_neg_one_and_tutte`).

## References

* [B. Bollobás, *Modern Graph Theory*, Chapter X][Bollobas1998]
* [R. P. Stanley, *Enumerative Combinatorics*, Vol. 2][Stanley1999]
* W. T. Tutte (1950, 1954); H. Whitney (1932); H. H. Crapo (1967, 1969); R. P. Stanley (1973);
  A. Blass and B. E. Sagan (1997)
-/

assert_not_exists Real
