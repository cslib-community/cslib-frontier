/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation.FacetExtension

/-!
# Collected results: facet-count form of Yannakakis's extension complexity theorem
-/

register_result "yannakakis-facet-extension-theorem" where
  title := "Yannakakis's theorem in geometric facet-count form"
  topic := "combinatorial optimization"
  sources := [
    { paper := FioriniMassarPokuttaTiwaryDeWolf2015,
      theorem := "Theorem 3",
      locator := "Section 3.1 (arXiv:1111.0837v4)" }
  ]
  theorems := [
    HasPolytopeExtension.hasExtendedFormulation,
    HasExtendedFormulation.hasPolytopeExtension_of_isPolytope,
    hasExtendedFormulation_iff_hasPolytopeExtension_of_isPolytope,
    hasPolytopeExtension_of_nonnegRank_slackMatrix_le,
    hasExtendedFormulation_iff_hasPolytopeExtension_iff_nonnegRank_le,
    hasExtendedFormulation_iff_hasPolytopeExtension_iff_nonnegRank_le_of_nontrivial
  ]
  corollaries := [
    Cslib.Polyhedra.IsPolytope.ncard_facets_le_of_ineq_eq,
    Cslib.Polyhedra.IsPolytope.exists_irredundant_facets_le,
    hasPolytopeExtension_iff_exists_linearImage
  ]
  review := .recorded
  reviewNote := "Bibliography and section/theorem locators for \
    FioriniMassarPokuttaTiwaryDeWolf2015 match manual/sources.md (arXiv:1111.0837v4, Section 3.1, \
    Theorem 3); independent non-author primary-source inspection (polytope vs polyhedron \
    extension Q, finite spanning set V vs vertices, and dim P ≥ 1 / r ≥ 1 vs r : ℕ conventions) \
    is pending."
  scope := "(1) Model: finite-dimensional real polytopes P ⊆ ι → ℝ ([Fintype ι], K = ℝ), \
    bounded compact convex V/H-polytopes via Cslib.Polyhedra.IsPolytope and geometric facets \
    Cslib.Polyhedra.facets. \
    (2) Polytope extension definition: HasPolytopeExtension P r asks for a compact \
    convex polytope Q ⊆ (ι → ℝ) × (Fin d → ℝ) with Prod.fst '' Q = P and (facets Q).ncard ≤ r, \
    proved equivalent (hasPolytopeExtension_iff_exists_linearImage) to finite-dimensional \
    linear or affine projections Q' ⊆ Fin d → ℝ → P. \
    (3) Proven equivalence (FMPTW15 Theorem 3 numbering): (iii) HasExtendedFormulation P r ↔ \
    (ii) HasPolytopeExtension P r holds for every IsPolytope P and all r : ℕ (even P empty or \
    singleton and r = 0); including (i) (A.slackMatrix b V).nonnegRank ≤ r holds for all r : ℕ \
    when P.Nontrivial (equivalently 1 ≤ affineDim P, matching Theorem 3's dim P ≥ 1 hypothesis) \
    and unconditionally when 0 < r. \
    (4) Irredundant facet representation: proved for every compact convex polytope via \
    Cslib.Polyhedra.IsPolytope.exists_irredundant_facets_le without requiring \
    InequalitySystem.IsRegular; (i) ⇒ (ii) prunes zero columns of T to guarantee boundedness of \
    the slack lift Q. \
    (5) Attribution: originally Yannakakis (1991), formalized via the clean Theorem 3 \
    three-way statement in Fiorini–Massar–Pokutta–Tiwary–de Wolf (2015). \
    (6) Scope boundary: semidefinite and conic extensions and Rothvoß's lower bound for the \
    perfect matching polytope remain open under #3611."
