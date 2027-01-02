/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.MachineLearning.Rademacher.Regularization

/-!
# Rademacher complexity of regularized classes
-/

register_result "rademacher-regularization" where
  title := "Rademacher complexity of KL balls and normalized strongly convex penalties"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Remark 4.6",
      locator := "CUP prepublication 2024-08-16, pp. 86–87 (PDF pp. 111–112)" }
  ]
  theorems := [
    Cslib.MachineLearning.empiricalRademacherComplexity_le_of_klDiv,
    Cslib.MachineLearning.rademacherAverage_le_of_midpoint
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    0244683ed7778b1441fc5d676899081a8cb94175 \
    (https://github.com/cslib-community/cslib-frontier/pull/26351#independent-source-check)."
  scope := "Positive sample size. The general result requires midpoint closure, \
    a nonnegative penalty and evaluation control by the scaled midpoint distance."
