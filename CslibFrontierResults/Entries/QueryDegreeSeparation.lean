/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.QueryComplexity.DegreeSeparation

/-! # Query complexity versus real polynomial degree separation (`log₃ 6`) -/

register_result "query-complexity-degree-separation" where
  title := "Kushilevitz / Nisan–Wigderson log₃ 6 separation between decision-tree depth and real \
    polynomial degree"
  topic := "query complexity"
  sources := [
    { paper := BuhrmanDeWolf2002,
      theorem := "Section 4.3, Example 3 (citing Nisan–Wigderson 1995 footnote 1)",
      locator := "TCS 288(1):21–43 (2002), CWI preprint dectree.pdf, \
        Section 4.3, Example 3 (p. 11)" }
  ]
  theorems := [
    Cslib.QueryComplexity.degree_kushilevitz6,
    Cslib.QueryComplexity.complexity_kushilevitzIter,
    Cslib.QueryComplexity.degree_kushilevitzIter,
    Cslib.QueryComplexity.complexity_eq_degree_rpow_kushilevitzIter
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by up-srccheck-batch-a against \
    BuhrmanDeWolf2002 CWI preprint dectree.pdf (SHA-256 70020196); NisanWigderson1995 and \
    KushilevitzNisan1997 paywalled/unverified; not human review."
  scope := "Deterministic decision-tree complexity DecisionTree.complexity versus exact real \
    multilinear polynomial degree QueryComplexity.degree on total Boolean functions BitString n \
    → Bool (originating with Kushilevitz / Nisan–Wigderson 1995 and recorded in \
    Kushilevitz–Nisan 1997 and Buhrman–de Wolf 2002). Defines Kushilevitz's 6-variable \
    hemi-icosahedron function kushilevitz6 (exact degree 3, full sensitivity at 0) and its \
    t-fold iterated composition kushilevitzIter t on 6 ^ t variables, proving \
    DecisionTree.complexity (kushilevitzIter t) = 6 ^ t, degree (kushilevitzIter t) = 3 ^ t, \
    and (DecisionTree.complexity (kushilevitzIter t) : ℝ) = (degree (kushilevitzIter t) : ℝ) ^ \
    log₃ 6 for all t : ℕ. Communication-complexity log-rank corollaries are not included."
