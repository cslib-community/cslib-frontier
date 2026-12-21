/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Communication.HiddenMatching.MatchingFourier

/-! # Matching-inclusion Fourier identities and `L₁` bias bounds for Hidden Matching -/

register_result "hidden-matching-fourier-bias-bounds" where
  title := "Exact partial-matching inclusion identity and KKL-based Fourier L₁ bias bounds for \
    Hidden Matching"
  topic := "communication complexity"
  sources := [
    { paper := GavinskyKempeKerenidisRazDeWolf2007,
      theorem := "Theorem 1, Lemma 5, and Lemma 6",
      locator := "§1 p. 3 and §3 pp. 9–12 (arXiv:quant-ph/0611209v3; published STOC pagination \
        unverified)" },
    { paper := BarYossefJayramKerenidis2004,
      theorem := "Section 2 and Theorem 5.1",
      locator := "§2 pp. 5–6 and §5 pp. 10–12 (ECCC TR04-036; published STOC pagination \
        unverified)" }
  ]
  theorems := [
    Cslib.Communication.card_partialMatching,
    Cslib.Communication.chi_parityVec,
    Cslib.Communication.prob_exists_edgeVertices_eq,
    Cslib.Communication.choose_div_choose_two_mul_le,
    Cslib.Communication.hm_set_expect_edge_sq_le,
    Cslib.Communication.bhm_set_l1_bias_sq_le
  ]
  review := .recorded
  reviewNote := "Awaiting independent non-author PR review against arXiv:quant-ph/0611209v3 and \
    ECCC TR04-036 (published STOC pagination unverified); not human review."
  scope := "Proves the exact cardinality of ordered partial matchings PartialMatching n m, the \
    exact matching-inclusion probability choose m k / choose (2 * n) (2 * k) for even subsets \
    of size 2 * k (matching Gavinsky et al. Lemma 5), the ratio decay bound \
    (k / (2 * n))^k for 2 * m ≤ n, the expected squared degree-2 edge-parity Fourier weight \
    bound for HM_n (hm_set_expect_edge_sq_le), and the KKL/Level-k-based expected L₁ \
    distinguishing bias bound for BHM_{n, m} (bhm_set_l1_bias_sq_le, matching Gavinsky et al. \
    Theorem 1 for uniform sets A ⊆ {0, 1}^{2n} with 3 log(1 / α) ≤ √n). Note that \
    Bar-Yossef–Jayram–Kerenidis §5 proves its HM_n lower bound combinatorially rather than via \
    Fourier analysis; this module formalizes the combinatorial and Fourier-analytic bias core, \
    not the end-to-end Yao/quantum one-way protocol separation itself."
