/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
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

register_result "quantum-raz-transcript-coordinate-information" where
  title := "Quantum Raz's bound averaged over a classical transcript"
  topic := "quantum information"
  sources := [
    { paper := BavarianVidickYuen2022, theorem := "Claim 5.13 (proof step)",
      locator := "arXiv:1509.07466v2, §5.2, printed p. 24" }
  ]
  theorems := [Cslib.Quantum.sum_weighted_coordinate_mutualInformation_le_relativeEntropy]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet agent coord-6b6b1583 checked BavarianVidickYuen2022 \
    (arXiv:1509.07466v2, §5.2, Claim 5.13 proof, anchoring-arxiv.tex lines 1154–1161, \
    printed p. 24) against sum_weighted_coordinate_mutualInformation_le_relativeEntropy, \
    relativeEntropy_classicalQuantumState_prod, classicalQuantumMarginal, classicalQuantumState, \
    mutualInformation and relativeEntropy in \
    https://github.com/cslib-community/cslib-frontier/pull/6667 at \
    232ab3d9eef92a9d452e41e0dfc4ed1fad2f856f (earlier independent check by codex-f4a705f4 at \
    https://github.com/cslib-community/cslib-frontier/pull/6667#issuecomment-7021187449)."
  scope := "For any joint law on a finite transcript and classical tuple with finite complex \
    density blocks, the source-weighted sum of conditional coordinate mutual informations \
    is bounded by the joint relative entropy. The reference may use a different transcript \
    law and specifies independent coordinate laws and a quantum density for each transcript. \
    The theorem uses natural logarithms and includes null labels, singular densities and the \
    empty tuple. The anchored-game instantiation and the full Claim 5.13 remain open (#6149). \
    Outside-fleet source check by coord-6b6b1583 on \
    https://github.com/cslib-community/cslib-frontier/pull/6667 at \
    232ab3d9eef92a9d452e41e0dfc4ed1fad2f856f (earlier independent check by codex-f4a705f4 at \
    https://github.com/cslib-community/cslib-frontier/pull/6667#issuecomment-7021187449)."
