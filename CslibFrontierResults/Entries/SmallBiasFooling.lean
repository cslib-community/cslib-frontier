/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.SmallBias.Fooling

/-!
# Collected results: small-bias fooling of low-degree and linear-form Boolean tests
-/

open Cslib.BitString in
register_result "small-bias-low-degree-and-linear-fooling" where
  title := "Small-bias fooling of low-degree, affine-subspace, and linear-form Boolean tests"
  topic := "pseudorandomness and derandomization"
  sources := [
    { paper := ODonnell2014,
      theorem := "Proposition 3.12, Proposition 6.13(1), Lemma 6.38, Definition 6.46, \
        Exercise 6.32(a)",
      locator := "arXiv:2105.10386v1, Sec. 3.2 pp. 72-73, Sec. 6.1 pp. 146-147, \
        Sec. 6.4 p. 157, Sec. 6.5 p. 160, Sec. 6.6 p. 168" }
  ]
  theorems := [
    kWiseSmallBias_fools_lowDegree,
    dens_le_of_isKWiseSmallBias_lowDegree,
    smallBias_fools_inAffineSubspace,
    smallBias_fools_factorsThroughLinearForms
  ]
  corollaries := [
    sum_abs_fourierCoeff_inAffineSubspace_le_one,
    isKWiseIndependent_outputDist_evenParityGen,
    prefixWeightGen_fools_isSymmetric
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by up-srccheck-batch-b (not human review); \
    separate from ordinary independent code review. Verified against ODonnell2014 \
    arXiv:2105.10386v1 (SHA-256 624b3357: Prop. 3.12 pp. 72-73 for affine subspace spectral \
    norm <= 1 without independence/consistency assumptions, Def. 6.11 & Prop. 6.13(1) pp. \
    146-147, Lemma 6.38 p. 157, Def. 6.46 p. 160, Ex. 6.32(a) p. 168; Lean also proves \
    variance-sharpened d-wise small-bias bounds, density cap M_d eps^2 / (1 + M_d eps^2), \
    rank-free linear-form fooling, evenParityGen, and prefixWeightGen). NaorNaor1993 and \
    AlonGoldreichHastadPeralta1992 are paywalled/inaccessible from this environment (unverified) \
    and credited historically in scope."
  scope := "Builds on small-bias spaces introduced by Naor–Naor (1993) and \
    Alon–Goldreich–Håstad–Peralta (1992) (both paywalled/unverified) and the Fourier-analytic \
    treatment in O'Donnell (2014). Proves fooling bounds on the Boolean cube ι → Bool: every \
    d-wise ε-biased distribution fools degree-≤ d Boolean indicators within √(M_d · μ(1 - μ)) · ε \
    ≤ (√M_d / 2) · ε (and bounds the density of any degree-≤ d predicate avoiding its support by \
    M_d ε² / (1 + M_d ε²)), every ε-biased distribution ε-fools any 𝔽₂-affine subspace indicator \
    via spectral norm ≤ 1, and every ε-biased distribution fools any Boolean function factoring \
    through |κ| parity forms (without linear-independence hypotheses) within \
    (√(2^|κ| - 1) / 2) · ε. Also constructs explicit m-wise independent evenParityGen and \
    sparse (N + 1)-image weight-matching prefixWeightGen generators."
