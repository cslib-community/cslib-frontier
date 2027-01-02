/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Probability.ReverseHypercontractivity.CorrelatedSpaces

/-!
# Reverse hypercontractivity for simple semigroups, Doeblin kernels, and correlated spaces
-/

register_result "simple-semigroup-plogsob-reverse-hypercontractivity" where
  title := "Log-Sobolev inequalities and reverse hypercontractivity for simple reversible Markov \
    semigroups and their products"
  topic := "probability"
  sources := [
    { paper := MosselOleszkiewiczSen2013,
      theorem := "Lemma 3.5, Corollary 1.9, Corollary 1.11",
      locator := "arXiv:1108.1210v5, Section 1.3 p. 4, Section 1.4 p. 5, Section 3 p. 11, \
        Section 6 p. 15" }
  ]
  theorems := [
    Cslib.Probability.ReverseHypercontractivity.simpleSemigroup_satisfiesPLogSob_one,
    Cslib.Probability.ReverseHypercontractivity.simpleSemigroup_satisfiesPLogSob,
    Cslib.Probability.ReverseHypercontractivity.simpleSemigroup_pi_satisfiesPLogSob,
    Cslib.Probability.ReverseHypercontractivity.simpleSemigroup_pi_reverseHC
  ]
  corollaries := [
    Cslib.Probability.ReverseHypercontractivity.simpleSemigroup_semigroup
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point primary-source check \
    (not human review) passed (SOURCE PASS) at commit 30054ba0b387b6e230e81954d408217c29e7dd32 \
    on https://github.com/cslib-community/cslib-frontier/pull/25938."
  scope := "Finite state spaces ([Fintype]) with strictly positive stationary distributions \
    (∀ x, 0 < μ.pmf x) and simple reversible generator L f x = f x - E_μ[f] \
    (simpleSemigroup, with closed-form semigroup T_t f x = e^(-t) f x + (1 - e^(-t)) E_μ[f] \
    in simpleSemigroup_semigroup), matching MosselOleszkiewiczSen2013 Section 1.2 (p. 3). \
    simpleSemigroup_satisfiesPLogSob_one proves Lemma 3.5 (p. 11, reproducing Bobkov-Tetali \
    2006): 1-log-Sobolev with constant C = 4 (not claimed optimal; see Remark 3.6, p. 11). \
    simpleSemigroup_satisfiesPLogSob and simpleSemigroup_pi_satisfiesPLogSob prove Corollary \
    1.9 (p. 4) for single spaces and arbitrary finite tensor products over finite index ι, \
    generalizing r ∈ [0, 1] to all r ≤ 1 via Holder-conjugate duality. \
    simpleSemigroup_pi_reverseHC proves Corollary 1.11 (p. 5; proof p. 15) for finite products \
    of simple semigroups (recovering the single-coordinate case at ι = Unit), generalizing \
    q < p < 1 to closed q ≤ p with p < 1, strictly positive f, and t ≥ log((1 - q) / (1 - p)). \
    Infinite spaces and non-reversible chains are out of scope."

register_result "simple-semigroup-improved-reverse-hypercontractivity" where
  title := "Improved reverse hypercontractivity and rho-correlated small-set expansion bounds \
    for simple Markov semigroups"
  topic := "probability"
  sources := [
    { paper := MosselOleszkiewiczSen2013,
      theorem := "Theorem 1.12, Corollary 7.2, Lemma 7.4",
      locator := "arXiv:1108.1210v5, Section 1.4 p. 5, Section 7 pp. 15-17 (Definition 7.3, \
        eqs. (7.4)-(7.5))" }
  ]
  theorems := [
    Cslib.Probability.ReverseHypercontractivity.simpleSemigroup_reverseHC_nonpos,
    Cslib.Probability.ReverseHypercontractivity.simpleSemigroup_reverseHC_nonneg,
    Cslib.Probability.ReverseHypercontractivity.simpleSemigroup_pi_reverseHC_nonpos,
    Cslib.Probability.ReverseHypercontractivity.simpleSemigroup_pi_reverseHC_nonneg,
    Cslib.Probability.ReverseHypercontractivity.simpleSemigroup_pi_two_function_reverseHC,
    Cslib.Probability.ReverseHypercontractivity.rhoCorrelatedPi_reverse_small_set_expansion
  ]
  corollaries := [
    Cslib.Probability.ReverseHypercontractivity.simpleSemigroup_pi_uniformBool_semigroup_eq_noiseOp,
    Cslib.Probability.ReverseHypercontractivity.noiseOp_reverseHC_zero
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point primary-source check \
    (not human review) passed (SOURCE PASS) at commit 30054ba0b387b6e230e81954d408217c29e7dd32 \
    on https://github.com/cslib-community/cslib-frontier/pull/25938."
  scope := "Improved reverse hypercontractivity and small-set expansion bounds (from Theorem \
    1.12, Corollary 7.2, and Lemma 7.4) for single and arbitrary finite product simple reversible \
    semigroups ([Fintype], strictly positive stationary measures μ) and Definition 7.3 \
    ρ-correlated finite product spaces (rhoCorrelatedPair, rhoCorrelatedPi); optimality of these \
    bounds is left open in the Lean scope. simpleSemigroup_reverseHC_nonpos and \
    simpleSemigroup_pi_reverseHC_nonpos prove the improved q ≤ p ≤ 0 branch (t ≥ log((2 - q) / \
    (2 - p))) of Theorem 1.12 (p. 5; proof pp. 15-16), and simpleSemigroup_reverseHC_nonneg and \
    simpleSemigroup_pi_reverseHC_nonneg prove the improved 0 ≤ q ≤ p < 1 branch \
    (t ≥ log((1 - q)(2 - p) / ((1 - p)(2 - q)))), for strictly positive f including closed \
    q = p. simpleSemigroup_pi_two_function_reverseHC proves Corollary 7.2 (p. 17, eq. (7.4)) \
    for finite products (covering single spaces via ι = Unit), 0 < p, q < 1, nonnegative \
    f, g, and t ≥ log((2 - p)(2 - q) / (4(1 - p)(1 - q))). \
    rhoCorrelatedPi_reverse_small_set_expansion proves the improved Lemma 7.4 (p. 17, eq. (7.5)) \
    bound ε ^ ((2 - √ρ) / (1 - √ρ)) for 0 ≤ ρ < 1, 0 ≤ ε, sets A, B of product measure at least \
    ε, and arbitrary FinDist marginals μ i (zero-mass states allowed via support restriction; \
    ρ = 0 gives ε ^ 2). Optimality is left open: MosselOleszkiewiczSen2013 explicitly improves \
    the time threshold at p = 0 in Remark 7.1 (p. 16), strengthens the small-set exponent near \
    ρ = 1 in Remark 7.7 (p. 18), and notes Borell's tighter uniform-Boolean constant in Remark \
    1.13 (p. 5). Corollaries simpleSemigroup_pi_uniformBool_semigroup_eq_noiseOp and \
    noiseOp_reverseHC_zero specialize the improved Theorem 1.12 bound at p = 0, q ≤ 0, \
    0 ≤ ρ ≤ 2 / (2 - q) onto Cslib.BitString.noiseOp."

register_result "doeblin-product-kernel-reverse-hypercontractivity" where
  title := "Reverse hypercontractivity and small-set expansion for Doeblin-bounded product Markov \
    kernels"
  topic := "probability"
  sources := [
    { paper := MosselOleszkiewiczSen2013,
      theorem := "Proposition 8.1, Corollary 8.2, Lemma 8.3",
      locator := "arXiv:1108.1210v5, Section 8 pp. 18-19 (eqs. (8.1)-(8.3))" }
  ]
  theorems := [
    Cslib.Probability.ReverseHypercontractivity.kernelPi_reverseHC_nonpos,
    Cslib.Probability.ReverseHypercontractivity.kernelPi_reverseHC_nonneg,
    Cslib.Probability.ReverseHypercontractivity.kernelPi_two_function_reverseHC,
    Cslib.Probability.ReverseHypercontractivity.jointPi_reverse_small_set_expansion
  ]
  corollaries := [
    Cslib.Probability.ReverseHypercontractivity.bind_doeblinResidual,
    Cslib.Probability.ReverseHypercontractivity.kernelApply_eq_simpleSemigroup_doeblinResidual
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point primary-source check \
    (not human review) passed (SOURCE PASS) at commit 30054ba0b387b6e230e81954d408217c29e7dd32 \
    on https://github.com/cslib-community/cslib-frontier/pull/25938."
  scope := "Finite heterogeneous product Markov kernels kernelPi K : (∀ i, α i) → \
    FinDist ℝ (∀ i, β i) and finite heterogeneous coordinate joint laws P i : \
    FinDist ℝ (α i × β i) over arbitrary FinDist marginals (zero-mass states allowed via \
    internal support restriction), strictly generalizing the i.i.d. homogeneous setup K^⊗n on \
    (Ω^n, μ^⊗n) in MosselOleszkiewiczSen2013 Section 8. The one-function bounds \
    kernelPi_reverseHC_nonpos (q ≤ p ≤ 0) and kernelPi_reverseHC_nonneg (0 ≤ q ≤ p < 1) prove \
    Proposition 8.1 (pp. 18-19) for strictly positive f (∀ y, 0 < f y) via the Doeblin \
    residual factorization K = T_{-log(1 - α₀)} ∘ S and μ S = μ K (eq. (8.2), p. 19; \
    corollaries kernelApply_eq_simpleSemigroup_doeblinResidual and bind_doeblinResidual). \
    By contrast, the two-function bound kernelPi_two_function_reverseHC proves Corollary 8.2 \
    (p. 19) for 0 < p, q < 1 and nonnegative f, g (∀ x, 0 ≤ f x, ∀ y, 0 ≤ g y; with p, q \
    symmetric in the threshold, matching the Lemma 8.3 proof convention ‖f‖_p ‖g‖_q). In these \
    three theorems the Doeblin density bound α₀ * ((μ i).bind (K i)).pmf y ≤ (K i x).pmf y is \
    guarded by 0 < (μ i).pmf x and requires α₀ < 1 so -log(1 - α₀) is finite (α₀ ≤ 0 allows \
    only q = p in the one-function bounds and no 0 < p, q < 1 in the two-function bound). \
    jointPi_reverse_small_set_expansion proves Lemma 8.3 (p. 19, eq. (8.3)) for all \
    0 < α₀ ≤ 1 (including the independent endpoint α₀ = 1 with exponent 2) and ε ≥ 0; an \
    inline private counterexample witnesses Remark 8.4 (p. 19) showing α₀ > 0 cannot be \
    dropped. Infinite spaces and kernels without a positive Doeblin lower bound are out of \
    scope."

register_result "correlated-chain-reverse-hypercontractivity" where
  title := "Multivariate k-step correlated-chain reverse hypercontractivity on finite product \
    spaces"
  topic := "probability"
  original := true
  sources := []
  theorems := [
    Cslib.Probability.ReverseHypercontractivity.chainApply_reverseHC,
    Cslib.Probability.ReverseHypercontractivity.simpleSemigroup_pi_chain_reverseHC
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point primary-source check \
    (not human review) passed (SOURCE PASS) at commit 30054ba0b387b6e230e81954d408217c29e7dd32 \
    on https://github.com/cslib-community/cslib-frontier/pull/25938."
  scope := "Independent library-level k-variate Markov-chain reverse hypercontractivity extension \
    (not a numbered theorem of MosselOleszkiewiczSen2013, which supplies the single-step simple \
    semigroup and Doeblin inputs in Corollary 1.11 and Proposition 8.1). chainApply_reverseHC \
    inductively combines reverse Holder with caller-supplied single-step kernel reverse \
    hypercontractivity along a (k + 1)-step finite Markov chain (chainApply) for r 0 ≤ 1, \
    0 < r j.castSucc, p j.castSucc < r j.castSucc, p (Fin.last k) ≤ r (Fin.last k), and \
    strictly positive f j, concluding ∏_j ‖f_j‖_{L^(p_j)(μ_j)} ≤ E_{μ_0}[chainApply K f]. \
    simpleSemigroup_pi_chain_reverseHC instantiates each step with product ρ_j-mixing kernels \
    FinDist.mix (FinDist.point (x i)) (μ i) (ρ j) (0 < ρ j ≤ 1) over arbitrary finite \
    product marginals μ i (zero-mass states allowed via internal support restriction) under \
    r j.succ < 1 and log((1 - r_j (p_j / r_j)') / (1 - r_{j+1})) ≤ -log(ρ_j). Non-strictly-\
    positive f_j, ρ_j = 0, and infinite state spaces are outside the stated hypotheses."
