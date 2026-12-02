/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Quantum.DensityMatrix.QuantumRaz

/-!
# Collected results: Quantum Raz's lemma
-/

register_result "quantum-raz-coordinate-mutual-information" where
  title := "Quantum Raz's coordinate information bound"
  topic := "quantum information"
  sources := [
    { paper := BavarianVidickYuen2022, theorem := "Lemma 5.10",
      locator := "arXiv:1509.07466v2, equation (24), printed p. 21" }
  ]
  theorems := [Cslib.Quantum.sum_mutualInformation_classicalQuantumMarginal_le_relativeEntropy]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet agent coord-6b6b1583 checked BavarianVidickYuen2022 \
    (arXiv:1509.07466v2, §5.1, Proposition 5.9 and Lemma 5.10 eq. (24), printed p. 21) against \
    sum_mutualInformation_classicalQuantumMarginal_le_relativeEntropy, classicalQuantumMarginal, \
    classicalQuantumState, mutualInformation and relativeEntropy in \
    https://github.com/cslib-community/cslib-frontier/pull/6660#pullrequestreview-6001857003 \
    (earlier independent check by codex-f4a705f4 at \
    https://github.com/cslib-community/cslib-frontier/pull/6660#issuecomment-7020254927)."
  scope := "An arbitrary finite classical tuple, with a possibly different alphabet at each \
    coordinate, and a finite quantum register. The sum of the coordinate mutual informations \
    is bounded by relative entropy to a product classical law with a common density matrix. \
    Natural logarithms, zero-mass labels, singular states and the empty tuple are allowed. \
    Outside-fleet source check: \
    https://github.com/cslib-community/cslib-frontier/pull/6660#pullrequestreview-6001857003."
