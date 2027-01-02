/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.MachineLearning.PACLearning.MeasurableNatarajan
import CslibFrontier.MachineLearning.PACLearning.NatarajanAgnostic
import CslibFrontier.MachineLearning.PACLearning.NatarajanLowerBound
import CslibFrontier.MachineLearning.PACLearning.NatarajanUpperBound

/-!
# Collected results: measurable-domain multiclass PAC learning and linear Natarajan bounds

Registers the measurable-domain generalization of the multiclass fundamental theorem and two-sided
quantitative sample-complexity bounds (`NatarajanLowerBound.lean`, co-authored by Karn Seth and
Samuel Schlesinger, extending the countable-domain entry in `PACLowerBounds.lean`) together with
the Natarajan dimension bounds for linear and multi-vector multiclass predictors
(`MeasurableNatarajan.lean`, Shalev-Shwartz and Ben-David 2014, §29.3.3).
-/

open Cslib.MachineLearning.PACLearning

register_result "measurable-multiclass-pac-fundamental-theorem" where
  title := "Measurable-domain multiclass PAC fundamental theorem and two-sided sample complexity"
  topic := "statistical learning"
  sources := [
    { paper := ShalevShwartzBenDavid2014,
      theorem := "Section 29.2, Theorem 29.3 (6-way equivalence and two-sided realizable and \
        agnostic sample-complexity bounds)",
      locator := "HUJI official author PDF (SHA-256 5ad0c69c), §29.2 Theorem 29.3, p. 403" }
  ]
  theorems := [
    tfae_hasFiniteNatarajanDim_of_hasMeasurableDoubleSample,
    isPACLearnable_realizable_iff_hasFiniteNatarajanDim_of_hasMeasurableDoubleSample,
    isRPACLearnable_realizable_iff_hasFiniteNatarajanDim_of_hasMeasurableDoubleSample,
    isPACLearnable_univ_iff_hasFiniteNatarajanDim_of_hasMeasurableDoubleSample,
    isRPACLearnable_univ_iff_hasFiniteNatarajanDim_of_hasMeasurableDoubleSample,
    sampleComplexity_realizable_bounds_of_hasFiniteNatarajanDim,
    sampleComplexity_univ_bounds_of_hasFiniteNatarajanDim
  ]
  corollaries := [
    sampleComplexity_realizable_le_of_natarajan_of_hasMeasurableDoubleSample,
    isPACLearnable_realizable_of_natarajan_of_hasMeasurableDoubleSample,
    measure_pi_not_isRepresentative_le_of_natarajan_of_hasMeasurableDoubleSample,
    hasUniformConvergence_univ_of_natarajan_of_hasMeasurableDoubleSample,
    sampleComplexity_univ_le_of_natarajan_of_hasMeasurableDoubleSample,
    isPACLearnable_univ_of_natarajan_of_hasMeasurableDoubleSample
  ]
  review := .recorded
  scope := "Measurable-domain generalization of ShalevShwartzBenDavid2014 Theorem 29.3 \
    (distinct from the countable-domain entry multiclass-pac-fundamental-theorem in \
    PACLowerBounds.lean). On an arbitrary measurable domain α with [MeasurableSingletonClass α], \
    finite label type β with [MeasurableSingletonClass β] [DecidableEq β] (without requiring \
    [Nonempty β]), and Borel permissibility HasMeasurableDoubleSample (lossClass C) \
    (Permissible.lean), tfae_hasFiniteNatarajanDim_of_hasMeasurableDoubleSample establishes the \
    6-way equivalence of uniform convergence (HasUniformConvergence over Set.univ, with \
    IsRepresentative requiring 0 < m and IsProbabilityMeasure D), agnostic ERM learnability, \
    agnostic PAC learnability, realizable PAC learnability, realizable ERM learnability, and \
    HasFiniteNatarajanDim C, accompanied by deterministic and randomized realizable and agnostic \
    iff characterizations. For finite Natarajan dimension d = (natarajanDim C).untop hC and \
    k = Fintype.card β, sampleComplexity_univ_bounds_of_hasFiniteNatarajanDim proves for \
    deterministic learners (sampleComplexity IsPACLearnerFor) the two-sided agnostic bound \
    (d + 64 log (1 / (4 δ))) / (1024 ε^2) ≤ sampleComplexity ≤ \
    ⌈natarajanAgnosticSampleSize d k (ε / 2) δ⌉ = \
    ⌈(393216 d (log k + 1) + 128 log (4 / δ)) / ε^2⌉ for d ≥ 1, ε ≤ 1/4, δ ≤ 1/8 (matching \
    Theorem 29.3(2) with explicit constants, adding the dimension restriction d ≥ 1 omitted in \
    the textbook, and using log k + 1 which matches O(d log k) for k ≥ 2 and remains valid at \
    k = 1). sampleComplexity_realizable_bounds_of_hasFiniteNatarajanDim proves the two-sided \
    realizable bound ((d - 1) + 8 log (1 / (2 δ))) / (64 ε) ≤ sampleComplexity ≤ \
    ⌈natarajanSampleSize d k ε δ⌉ = ⌈(8 / ε) (d log (48 / ε) + 2 d log k + log (4 / δ))⌉ for \
    d ≥ 2, ε ≤ 1/8, δ < 1/14 (matching Theorem 29.3(3) with explicit constants, adding the \
    dimension restriction d ≥ 2 omitted in the textbook, and dropping the textbook's extra \
    log d factor in d log (k d / ε)). The uniform-convergence lower bound of Theorem 29.3(1) \
    and infinite-label DS-dimension characterizations are not claimed here; learners are \
    arbitrary semantic maps without running-time claims. Historical origins Natarajan1989 and \
    BenDavidCesaBianchiHausslerLong1995 (paywalled), Vershynin2018 (§8.3 chaining), and \
    BlumerEhrenfeuchtHausslerWarmuth1989 / Pollard1984 (permissibility) are credited here."

register_result "natarajan-dim-multiclass-linear-predictors" where
  title := "Natarajan dimension upper bound for linear multiclass predictors H_Ψ"
  topic := "statistical learning"
  sources := [
    { paper := ShalevShwartzBenDavid2014,
      theorem := "Section 29.3.3, Theorem 29.7 (Equation (29.1), linear multiclass \
        predictors H_Ψ)",
      locator := "HUJI official author PDF (SHA-256 5ad0c69c), §29.3.3, Eq. (29.1) and \
        Theorem 29.7, pp. 405-406" }
  ]
  theorems := [
    natarajanDim_multiclassLinearClass_le
  ]
  corollaries := [
    natarajanDim_linearArgmaxClass_le,
    card_le_finrank_of_natarajanShatters_linearArgmaxClass,
    hasFiniteNatarajanDim_multiclassLinearClass,
    hasFiniteNatarajanDim_linearArgmaxClass,
    hasUniformConvergence_univ_multiclassLinearClass,
    isPACLearnable_univ_multiclassLinearClass,
    sampleComplexity_realizable_multiclassLinearClass_le,
    sampleComplexity_univ_multiclassLinearClass_le
  ]
  review := .recorded
  scope := "ShalevShwartzBenDavid2014 §29.3.3 Theorem 29.7 (pp. 405-406). For any domain α, \
    any finite nonempty linearly ordered label space β (generalizing [k]), and any \
    d-dimensional class-sensitive feature map Ψ : α → β → (Fin d → ℝ), \
    multiclassLinearClass Ψ = {x ↦ argmaxScore (fun y => w ⬝ᵥ Ψ x y) | w : Fin d → ℝ} \
    formalizes H_Ψ from Equation (29.1) with deterministic least-index tie-breaking \
    (argmaxScore, matching the §29.3.1 p. 404 tie-breaking rule; whereas the textbook proof \
    on p. 406 writes strict inequalities without treating ties explicitly, Lean handles ties \
    rigorously by orienting shattering witnesses g₀ = min f₀ f₁ < g₁ = max f₀ f₁ and reducing \
    to Halfspaces.positivityClass). natarajanDim_multiclassLinearClass_le proves \
    natarajanDim (multiclassLinearClass Ψ) ≤ d in ℕ∞ (including the d = 0 boundary), derived \
    from the coordinate-free finite-dimensional bound \
    natarajanDim (linearArgmaxClass Φ) ≤ Module.finrank ℝ V guarded by [FiniteDimensional ℝ V]. \
    Combined with Borel Caratheodory σ-compact permissibility \
    (hasMeasurableDoubleSample_lossClass_multiclassLinearClass, assuming only measurability of \
    x ↦ Ψ x y and [MeasurableSingletonClass β], with no topology on α), the listed corollaries \
    yield uniform convergence, agnostic PAC learnability, and realizable/agnostic \
    sample-complexity upper bounds on arbitrary measurable domains."

register_result "natarajan-dim-multi-vector-linear-predictors" where
  title := "Two-sided Natarajan dimension bounds for multi-vector linear multiclass predictors"
  topic := "statistical learning"
  sources := [
    { paper := ShalevShwartzBenDavid2014,
      theorem := "Section 29.3.3, Corollary 29.8 (multi-vector linear multiclass predictors)",
      locator := "HUJI official author PDF (SHA-256 5ad0c69c), §29.3.3, Corollary 29.8, p. 406" }
  ]
  theorems := [
    natarajanDim_multiVectorLinearClass_bounds,
    le_natarajanDim_multiVectorLinearClass,
    natarajanDim_multiVectorLinearClass_le
  ]
  corollaries := [
    hasFiniteNatarajanDim_multiVectorLinearClass,
    hasUniformConvergence_univ_multiVectorLinearClass,
    isPACLearnable_univ_multiVectorLinearClass,
    sampleComplexity_realizable_multiVectorLinearClass_le,
    sampleComplexity_univ_multiVectorLinearClass_le
  ]
  review := .recorded
  scope := "ShalevShwartzBenDavid2014 §29.3.3 Corollary 29.8 (p. 406). On Fin n → ℝ with a \
    finite nonempty linearly ordered label space β of size k = Fintype.card β (generalizing \
    [k]), multiVectorLinearClass n β = {x ↦ argmaxScore (fun y => w y ⬝ᵥ x) | \
    w : β → Fin n → ℝ} formalizes the multi-vector linear predictor class H_Ψ (equivalent to \
    the block-encoded feature map Ψ : ℝ^n × [k] → ℝ^(nk) in Corollary 29.8) with deterministic \
    least-index tie-breaking (argmaxScore). natarajanDim_multiVectorLinearClass_bounds proves \
    the two-sided bound ((k - 1) * (n - 1) : ℕ) ≤ natarajanDim (multiVectorLinearClass n β) ≤ \
    (n * (k - 1) : ℕ) in ℕ∞: the lower bound ((k - 1) * (n - 1) : ℕ) ≤ natarajanDim \
    (le_natarajanDim_multiVectorLinearClass) is unchanged from the textbook's \
    (k - 1)(n - 1) ≤ Ndim(H_Ψ) (reducing to 0 when k ≤ 1 or n ≤ 1 by natural-number \
    subtraction), whereas the upper bound natarajanDim ≤ (n * (k - 1) : ℕ) \
    (natarajanDim_multiVectorLinearClass_le) strictly sharpens the textbook's kn upper bound \
    (n(k - 1) versus the book's kn, strictly smaller for all n ≥ 1 and implying ≤ kn since \
    k - 1 ≤ k) by subtracting a fixed reference class weight vector w y₀ via translation \
    invariance of argmaxScore (argmaxScore_sub_const). At n = 0 or k = 1 both sides give 0. \
    Combined with Borel Caratheodory σ-compact permissibility \
    (hasMeasurableDoubleSample_lossClass_multiVectorLinearClass), the listed corollaries yield \
    unconditional uniform convergence, agnostic PAC learnability, and realizable/agnostic \
    sample-complexity upper bounds on uncountable Fin n → ℝ."
