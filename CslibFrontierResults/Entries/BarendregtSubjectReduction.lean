/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.SubjectReduction

/-! # Subject reduction for pure type systems -/

register_result "barendregt-pts-subject-reduction" where
  title := "Subject reduction for full beta reduction in pure type systems"
  topic := "lambda calculus"
  sources := [
    { paper := Barendregt1991, theorem := "Theorem 2.4",
      locator := "Journal of Functional Programming 1(2):125-154 (1991), p. 131; \
        PTS specifications and typing rules in Definitions 3.1-3.2, pp. 135-136" }
  ]
  theorems := [Cslib.LambdaCalculus.PureTypeSystem.Typing.subject_reduction_star]
  corollaries := [Cslib.LambdaCalculus.PureTypeSystem.Typing.subject_reduction]
  review := .recorded
  reviewNote := "Not yet checked against the primary source by a non-author."
  scope := "Finite full beta-reduction sequences preserve typing in every pure type system \
    Specification S, generalizing Barendregt's Theorem 2.4 for the eight lambda-cube corners \
    (recovered via Cube.specification) to arbitrary sort alphabets, axioms, and product rules \
    without functionality or normalization hypotheses (matching the general PTS \
    subject-reduction theorem in Barendregt 1992, Section 5.2). Terms use de Bruijn indices \
    and specialize Barendregt 1991 Definitions 3.1-3.2 to sort-only constants (C = S), with \
    reduction permitted inside type annotations and binder bodies. Single head-entry context \
    conversion is proved in Typing.convertContext; multi-entry context reduction is not \
    packaged separately."
