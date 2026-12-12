/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.MachineLearning.Kernel.Basic
import CslibFrontier.MachineLearning.Kernel.Generalization
import CslibFrontier.MachineLearning.Kernel.Representer

/-! # Reproducing kernel Hilbert spaces, Representer Theorem, and kernel generalization bounds -/

register_result "moore-aronszajn-scalar-rkhs" where
  title := "Moore–Aronszajn scalar RKHS construction and positive semidefiniteness of \
    classical kernels"
  topic := "statistical learning"
  sources := [
    { paper := Aronszajn1950,
      theorem := unverified,
      locator := unverified },
    { paper := MohriRostamizadehTalwalkar2018,
      theorem := "Theorem 6.8; Examples 6.4–6.5",
      locator := "§6.2, pp. 108–111, 116 (2nd ed. author PDF pp. 125–128, 133)" },
    { paper := ShalevShwartzBenDavid2014,
      theorem := "Section 16.2",
      locator := "§16.2, pp. 217–222" }
  ]
  theorems := [
    Cslib.MachineLearning.Kernel.posSemidef_toOpKernel_iff,
    Cslib.MachineLearning.Kernel.scalarKernel_scalarRKHS,
    Cslib.MachineLearning.Kernel.posSemidef_polyKernel,
    Cslib.MachineLearning.Kernel.posSemidef_expKernel,
    Cslib.MachineLearning.Kernel.posSemidef_gaussianKernel
  ]
  review := .recorded
  reviewNote := "Awaiting independent non-author PR review of recorded Mohri 2018 and \
    Shalev-Shwartz–Ben-David 2014 locators (Aronszajn 1950 primary PDF unverified); not human \
    review."
  scope := "Builds the real scalar kernel bridge on top of Mathlib's operator-valued RKHS \
    interface: a real kernel K : Matrix X X ℝ is positive semidefinite iff its operator lift \
    toOpKernel K is positive semidefinite (posSemidef_toOpKernel_iff), yielding the canonical \
    real RKHS ScalarRKHS K with scalarKernel (ScalarRKHS K) = K (scalarKernel_scalarRKHS, the \
    existence half of Moore–Aronszajn; uniqueness up to evaluation-preserving isometry is \
    Mathlib's RKHS.equiv / RKHS.coe_equiv). Also proves positive semidefiniteness of the \
    polynomial (c ≥ 0, degree d), exponential (γ ≥ 0), and Gaussian RBF (σ ≠ 0) kernels on \
    arbitrary real inner product spaces. Complex-valued kernels and Mercer's integral-operator \
    expansion are not included."

register_result "generalized-representer-theorem" where
  title := "Generalized Representer Theorem and RKHS Tikhonov RLM Gram-matrix reduction"
  topic := "statistical learning"
  sources := [
    { paper := ScholkopfHerbrichSmola2001,
      theorem := "Theorem 1 (Nonparametric Representer Theorem)",
      locator := "§2, pp. 419–421 (COLT/EuroCOLT 2001, LNCS 2111)" },
    { paper := MohriRostamizadehTalwalkar2018,
      theorem := "Theorem 6.11",
      locator := "§6.3.2, p. 117 (2nd ed. author PDF p. 134)" },
    { paper := ShalevShwartzBenDavid2014,
      theorem := "Theorem 16.1",
      locator := "§16.2, pp. 218–219" }
  ]
  theorems := [
    Cslib.MachineLearning.Kernel.norm_sum_smul_feature_sq,
    Cslib.MachineLearning.Kernel.exists_minimizer_eq_sum_smul_feature,
    Cslib.MachineLearning.Kernel.exists_eq_sum_smul_feature_of_strictMonoOn,
    Cslib.MachineLearning.IsRLM.exists_eq_sum_smul_feature,
    Cslib.MachineLearning.Kernel.isMinOn_tikhonov_sum_smul_feature_iff,
    Cslib.MachineLearning.Kernel.exists_isRLM_tikhonov_rkhs
  ]
  review := .recorded
  reviewNote := "Awaiting independent non-author PR review against Schölkopf–Herbrich–Smola \
    2001 (LNCS 2111), Mohri 2018, and Shalev-Shwartz–Ben-David 2014; not human review."
  scope := "For any real reproducing kernel Hilbert space H over X (possibly \
    infinite-dimensional) and finite sample x : Fin m → X, orthogonal projection onto the \
    finite-dimensional sample span yields both the existence form of the Generalized Representer \
    Theorem for nondecreasing regularizers Ω on [0, ∞) (exists_minimizer_eq_sum_smul_feature) \
    and the strict form for strictly increasing Ω on [0, ∞) \
    (exists_eq_sum_smul_feature_of_strictMonoOn). Losses L : (Fin m → ℝ) → ℝ are real-valued \
    (matching Shalev-Shwartz–Ben-David Theorem 16.1; extended-real ℝ ∪ {+∞} hard-constraint \
    losses as in Schölkopf–Herbrich–Smola Theorem 1 and Mohri Theorem 6.11 are not modeled). \
    Also proves the Gram-matrix norm identity, equivalence between infinite-dimensional RKHS \
    Tikhonov RLM and finite-dimensional Gram-matrix minimization, and global existence of a \
    Tikhonov RLM rule over Set.univ for continuous bounded-below pointwise losses without \
    [ProperSpace H]."

register_result "rkhs-rademacher-margin-generalization-bounds" where
  title := "Rademacher complexity and margin generalization bounds for RKHS norm balls"
  topic := "statistical learning"
  sources := [
    { paper := MohriRostamizadehTalwalkar2018,
      theorem := "Theorem 6.12, Corollary 6.13, and Theorem 5.9",
      locator := "§5.4 p. 96 (PDF p. 113) and §6.3.3 pp. 118–119 (2nd ed. author PDF pp. \
        135–136)" },
    { paper := BartlettMendelson2002,
      theorem := "Lemma 22",
      locator := "§4, p. 477 (JMLR 3)" },
    { paper := ShalevShwartzBenDavid2014,
      theorem := "Section 16.2",
      locator := "§16.2, pp. 217–222" }
  ]
  theorems := [
    Cslib.MachineLearning.Kernel.rkhsBall_eq_linearPredictors,
    Cslib.MachineLearning.Kernel.linearPredictors_eq_rkhsBall_of_inner_eq,
    Cslib.MachineLearning.Kernel.empiricalRademacherComplexity_rkhsBall_le_sqrt,
    Cslib.MachineLearning.Kernel.empiricalRademacherComplexity_rkhsBall_le,
    Cslib.MachineLearning.Kernel.rademacherComplexity_rkhsBall_le,
    Cslib.MachineLearning.Kernel.rkhsBall_margin_bound,
    Cslib.MachineLearning.Kernel.rkhsBall_empirical_margin_bound,
    Cslib.MachineLearning.Kernel.rkhsBall_uniform_margin_bound,
    Cslib.MachineLearning.Kernel.exists_isRLM_kernelSoftSVM,
    Cslib.MachineLearning.Kernel.exists_isRLM_kernelRidge
  ]
  review := .recorded
  reviewNote := "Awaiting independent non-author PR review against Mohri 2018, \
    Bartlett–Mendelson 2002 (JMLR 3), and Shalev-Shwartz–Ben-David 2014; not human review."
  scope := "Establishes representation independence of the radius-B RKHS hypothesis ball across \
    all real Hilbert-space feature maps realizing the same kernel \
    (linearPredictors_eq_rkhsBall_of_inner_eq), trace and diagonal-bounded empirical and \
    expected Rademacher complexity bounds R̂_S(rkhsBall H B) ≤ B √(∑ K(S i, S i)) / m ≤ B r / √m \
    (using the factor-1 Rademacher convention of Mohri Theorem 6.12 rather than the factor-2 \
    convention of Bartlett–Mendelson Lemma 22), and fixed-margin, data-dependent trace, and \
    uniform-in-margin generalization bounds on finite PMF sample domains X (with Mohri Theorem \
    5.9 eq. 5.42's constant behavior inherited from Rademacher.UniformMargin). Also establishes \
    unconditional global existence of Kernel Soft-SVM and Kernel Ridge Regression minimizers in \
    any real RKHS. Infinite measurable domains are not covered for the PMF margin bounds."
