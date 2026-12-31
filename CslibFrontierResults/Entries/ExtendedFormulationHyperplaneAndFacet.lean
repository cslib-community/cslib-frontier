/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation.HyperplaneSeparation
import CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation.FacetComplexity

/-!
# Collected results: hyperplane separation and facet extension complexity

Registers the two cited extended-formulation endpoints in
`CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation.HyperplaneSeparation` and
`CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation.FacetComplexity`:

* `fiorini-hyperplane-separation`: Fiorini's hyperplane separation lower bound on nonnegative
  factorizations, nonnegative rank, and polytope extended formulations
  ([Rothvoss2017], Section 2, Lemma 5, pp. 6-7).
* `fmptw-facet-extension-complexity`: the facet-count `(ii)` direction of Yannakakis's
  factorization theorem packaged in `ℕ∞` via `facetExtensionComplexity`, paired with the earlier
  `(i) <-> (iii)` equivalence in `ExtendedFormulation.lean`
  ([FioriniMassarPokuttaTiwaryDeWolf2015], Section 3.1, Theorem 3, pp. 8-9).

## References

* Christian Reitwiessner and Samuel Schlesinger, `CslibFrontierResults.Registry`
* Phillipp Schoppmann,
  `CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation.FacetExtension`
* Erik Demaine and Samuel Schlesinger,
  `CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation.Reduction`
* [Rothvoss2017], Section 2, Lemma 5 (pp. 6-7, `arXiv:1311.2369v4`)
* [FioriniMassarPokuttaTiwaryDeWolf2015], Section 3.1, Theorem 3 (pp. 8-9, `arXiv:1111.0837v4`)
-/

register_result "fiorini-hyperplane-separation" where
  title := "Fiorini hyperplane separation lower bound for nonnegative rank and extension complexity"
  topic := "combinatorial optimization"
  sources := [
    { paper := Rothvoss2017,
      theorem := "Lemma 5",
      locator := "Section 2, pp. 6-7 (arXiv:1311.2369v4)" }
  ]
  theorems := [
    Cslib.ForMathlib.frobeniusInner_le_of_hasNonnegFactorization,
    Cslib.ForMathlib.frobeniusInner_le_of_nonnegRank_le,
    Cslib.ForMathlib.frobeniusInner_div_le_of_nonnegRank_le,
    Cslib.ForMathlib.frobeniusInner_le_of_forall_rectangle,
    Cslib.ForMathlib.frobeniusInner_slackMatrix_le_of_hasExtendedFormulation,
    Cslib.ForMathlib.frobeniusInner_slackMatrix_div_le_of_hasExtendedFormulation
  ]
  review := .recorded
  scope := "Over any linearly ordered field K and finite index types mu, nu, for matrices \
    W, S : Matrix mu nu K, 0 <= B with S i j <= B everywhere, and alpha : K: if every \
    combinatorial rectangle supported in supp(S) satisfies frobeniusInner W rec.toMatrix <= alpha \
    (or every combinatorial rectangle unconditionally in frobeniusInner_le_of_forall_rectangle), \
    and S admits a rank-r nonnegative factorization (or S.nonnegRank <= r), then \
    frobeniusInner W S <= r * B * alpha, and frobeniusInner W S / (B * alpha) <= r when 0 < B \
    and 0 < alpha. Keeping W K-valued and restricting rectangles via rec.SupportedIn S avoids \
    extended-real -infinity entries while strictly generalizing the unrestricted form; 0 <= alpha \
    follows from the empty rectangle and 0 <= S i j from HasNonnegFactorization, while 0 <= B \
    handles empty index types. The slackMatrix theorems specialize via \
    nonnegRank_slackMatrix_le_extensionComplexity_of_forall_le to any valid inequality family \
    A *ᵥ x <= b on a nontrivial polytope P = convexHull K (Set.range V)."

register_result "fmptw-facet-extension-complexity" where
  title := "FMPTW Theorem 3 (ii): facet-count extension complexity equivalence"
  topic := "combinatorial optimization"
  sources := [
    { paper := FioriniMassarPokuttaTiwaryDeWolf2015,
      theorem := "Theorem 3 (item (ii) facet-count equivalence)",
      locator := "Section 3.1, pp. 8-9 (arXiv:1111.0837v4)" }
  ]
  theorems := [
    Cslib.ForMathlib.facetExtensionComplexity_eq_extensionComplexity_of_isPolytope,
    Cslib.ForMathlib.facetExtensionComplexity_eq_extensionComplexity_and_nonnegRank_slackMatrix,
    Cslib.ForMathlib.facetExtensionComplexity_le_iff_extensionComplexity_le_iff_nonnegRank_le
  ]
  corollaries := [
    Cslib.ForMathlib.nonnegRank_slackMatrix_le_facetExtensionComplexity_of_forall_le,
    Cslib.ForMathlib.HasPolytopeExtension.nonnegRank_slackMatrix_le_of_forall_le
  ]
  review := .recorded
  scope := "Covers the geometric facet-count part (ii) of FMPTW Theorem 3, packaged in ENat via \
    facetExtensionComplexity P over R^iota ([Fintype ι], [Finite μ], [Finite ν]) atop Phillipp \
    Schoppmann's FacetExtension.lean bridges and the earlier (i) <-> (iii) equivalence \
    (extensionComplexity_eq_nonnegRank_slackMatrix and \
    extensionComplexity_le_iff_nonnegRank_slackMatrix_le) in ExtendedFormulation.lean. For every \
    compact convex polytope (IsPolytope P), facetExtensionComplexity P = extensionComplexity P; \
    for nontrivial polytopes P = {x | A *ᵥ x <= b} = convexHull ℝ (Set.range V) (P.Nontrivial, \
    equivalent to 1 <= affineDim P), all three quantities coincide in ENat; and for every \
    positive budget 0 < r they are equivalent without a dimension restriction (the singleton {0} \
    fails only at r = 0, and unbounded sets such as Set.univ on Fin 1 -> ℝ have \
    extensionComplexity = 0 but facetExtensionComplexity = top). Historical credit for the \
    factorization theorem goes to Yannakakis (1991), kept in scope because Yannakakis1991 is \
    paywalled (HTTP 403) per manual/sources.md#yannakakis91."
