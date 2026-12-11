/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.QueryComplexity.Quantum.CollisionLowerBound

/-! # Sharp `Ω(n^{1/3})` quantum query lower bound for the Collision problem -/

register_result "quantum-collision-query-lower-bound" where
  title := "Sharp Ω(n^{1/3}) quantum query lower bound for the 2-to-1 Collision problem with \
    range size n"
  topic := "quantum complexity"
  sources := [
    { paper := Kutin2005,
      theorem := "Theorem 1.1 (r = 2 case)",
      locator := "§1 p. 30 and §3 pp. 33–34 (Theory of Computing 1(2), PDF pp. 2, 5–6)" },
    { paper := Aaronson2002Collision,
      theorem := "Lemma 1 (degree-2T oracle-indicator polynomial representation)",
      locator := "§3, p. 4 (arXiv:quant-ph/0111102v1; published STOC pagination unverified)" }
  ]
  theorems := [
    Cslib.Quantum.isTwoToOne_card_image,
    Cslib.Quantum.collision_isIndPoly_lower_bound,
    Cslib.Quantum.collision_query_lower_bound,
    Cslib.Quantum.collision_query_lower_bound_measureOut,
    Cslib.Quantum.collision_tv_dist_oneToOne,
    Cslib.Quantum.collision_tv_dist_twoToOne
  ]
  review := .agentReviewed
  reviewNote := "Checked 2026-12-11 at commit eced5af688 by reviewer-t1-1c-wave2a (agent review, \
    not human review) against Kutin 2005 ToC 1(2) PDF (SHA-256 e62b616d, §1 Thm. 1.1 p. 30, \
    §2 Lemma 2.2 p. 32, §3 pp. 33–34), Aaronson 2002 arXiv:quant-ph/0111102v1 (SHA-256 64c84bbc, \
    §3 Lemma 1 p. 4; published STOC pagination unverified), and all 6 Lean declarations; \
    paywalled Aaronson–Shi 2004 JACM PDF was not inspected and is credited in scope."
  scope := "Proves the sharp small-range Ω(n^{1/3}) quantum value-query lower bound \
    n ≤ 76800 * T³ (and indicator-polynomial degree bound n ≤ 9600 * d³) for distinguishing \
    2-to-1 from 1-to-1 functions f : Fin n → Fin n (all even n, range size n, arbitrary \
    per-symbol oracle unitary family step, error (1/3, 2/3)), matching the r = 2 case of \
    Kutin Theorem 1.1 (and the small-range sharpening of Aaronson–Shi 2004, paywalled). Also \
    computes the exact k = 2 total variation separation (0 vs. 3 / 4) witnessing the \
    StatisticalDifference (2 / 3) (1 / 3) promise reduction. General r-to-1 dependence \
    Ω((n/r)^{1/3}), Element Distinctness Ω(n^{2/3}), and relativized Turing-machine \
    diagonalization for SZK^A ⊄ BQP^A are not formalized here."
