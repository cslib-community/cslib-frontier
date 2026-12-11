/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.LinearAlgebra.Matrix.WeightedLeastSquares

/-!
# Single-observation monotonicity of weighted least squares
-/

register_result "weighted-least-squares-single-weight-monotonicity" where
  title := "Single-observation update and monotonicity of weighted least squares"
  topic := "matrix analysis"
  sources := [
    { paper := XuGaoHu2027, theorem := "Lemma 3.1", locator := "STOC submission 1326, PDF p. 6" }
  ]
  theorems := [
    Cslib.LeastSquares.rankOneEstimate_eq,
    Cslib.LeastSquares.rankOneEstimate_monotone_or_antitone
  ]
  review := .agentReviewed
  reviewNote := "reviewer-neon-6a8b-pr9692 checked XuGaoHu2027, Section 2 and Lemma 3.1 \
    (PDF pp. 5–6), against the Gram matrix and estimate definitions and proofs. \
    https://github.com/cslib-community/cslib-frontier/pull/9692#issuecomment-7295468552"
  scope := "Over a finite real design, the rank-one formula gives the inverse-matrix estimate \
    after adding an observation to an arbitrary positive definite Gram matrix with an \
    arbitrary base response vector. Every linear target is monotone or antitone on the whole \
    nonnegative weight interval, including zero."
