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
      theorem := "Theorem 1.1 and Lemma 2.2",
      locator := "§1 p. 30 and §2–3 pp. 32–34 (Theory of Computing 1(2), pp. 29–36)" },
    { paper := Aaronson2002Collision,
      theorem := "Lemma 1, Lemma 2, and Theorem 3",
      locator := "§3–4, pp. 4–9 (arXiv:quant-ph/0111102v1; published STOC pagination \
        unverified)" },
    { paper := AaronsonShi2004,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Quantum.isTwoToOne_card_image,
    Cslib.Quantum.collision_isIndPoly_lower_bound,
    Cslib.Quantum.collision_query_lower_bound,
    Cslib.Quantum.collision_query_lower_bound_measureOut,
    Cslib.Quantum.collision_tv_dist_oneToOne,
    Cslib.Quantum.collision_tv_dist_twoToOne
  ]
  review := .recorded
  reviewNote := "Awaiting independent non-author PR review against Theory of Computing 1(2) \
    (Kutin 2005) and arXiv:quant-ph/0111102v1 (Aaronson 2002); Aaronson–Shi 2004 published \
    JACM PDF remains unverified; not human review."
  scope := "Proves the sharp small-range Ω(n^{1/3}) quantum value-query lower bound \
    n ≤ 76800 * T³ (and indicator-polynomial degree bound n ≤ 9600 * d³) for distinguishing \
    2-to-1 from 1-to-1 functions f : Fin n → Fin n (all even n, range size n, arbitrary \
    per-symbol oracle unitary family step, error (1/3, 2/3)), matching the r = 2 case of \
    Kutin Theorem 1.1. Also computes the exact k = 2 total variation separation (0 vs. 3 / 4) \
    witnessing the StatisticalDifference (2 / 3) (1 / 3) promise reduction. General r-to-1 \
    dependence Ω((n/r)^{1/3}), Element Distinctness Ω(n^{2/3}), and relativized Turing-machine \
    diagonalization for SZK^A ⊄ BQP^A are not formalized here."
