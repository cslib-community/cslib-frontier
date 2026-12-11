/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.VanDerWaerdenSchrijver
import CslibFrontier.Foundations.Combinatorics.GurvitsMixedDiscriminant

/-!
# Gurvits capacity, Schrijver permanent bounds, mixed discriminants, and Alexandrov–Fenchel
-/

register_result "gurvits-capacity-and-schrijver-permanent-bound" where
  title := "Gurvits's H-stable polynomial capacity inequality and Schrijver's permanent bound"
  topic := "combinatorics"
  sources := [
    { paper := Gurvits2008,
      theorem := "Theorem 2.4, Corollary 2.5, Corollary 2.7, and Theorem 4.10",
      locator := "Electronic Journal of Combinatorics 15(1) #R66 (2008), §2 pp. 7–8 and \
        §4 p. 16 (SHA-256 67d3cd18)" },
    { paper := LaurentSchrijver2010,
      theorem := "Proposition 1, Theorem 1, and Corollaries 1a–1c",
      locator := "CWI author PDF perma5.pdf, §2 p. 4 and §4 pp. 7–8 (SHA-256 1b28b1c3; \
        published Amer. Math. Monthly 117(10):903–911, 2010)" },
    { paper := Schrijver1998,
      theorem := "Corollaries 1a and 1b",
      locator := "CWI author preprint countpms2.ps, §3 p. 7 and §4 p. 8 (SHA-256 df6b52af; \
        published J. Combin. Theory Ser. B 72(1):122–135, 1998)" }
  ]
  theorems := [
    Cslib.VanDerWaerden.gurvits_capacity_lower_bound,
    Matrix.gurvits_regular_permanent_lower_bound,
    Matrix.schrijver_permanent_lower_bound,
    Equiv.schrijver_card_filter_forall_rel_ge
  ]
  corollaries := [
    Cslib.VanDerWaerden.gurvits_step,
    Cslib.VanDerWaerden.sliceDeriv_isHStable
  ]
  review := .recorded
  scope := "Proves Gurvits's degree-refined capacity lower bound p.capacity * ∏ i, gurvitsFactor \
    (min (D i) (n - i)) ≤ p.coeff (1, …, 1) for every homogeneous degree-n H-stable polynomial p \
    with nonnegative real coefficients and coordinate degrees at most D i (with gurvits_step \
    proved for arbitrary homogeneous degree d). Deduces Schrijver's permanent lower bound \
    ((k - 1)^(k - 1) / k^(k - 2))^n ≤ A.permanent for every k-regular nonnegative integer matrix \
    (2 ≤ k) and for perfect matchings of k-regular bipartite graphs. Uniqueness of extremal \
    polynomials (Gurvits2008 §5) is outside this entry."

register_result "gurvits-bapat-mixed-discriminant-and-alexandrov-fenchel" where
  title := "Bapat's mixed discriminant theorem, operator Schrijver bounds, and Alexandrov–Fenchel"
  topic := "matrix analysis"
  sources := [
    { paper := Gurvits2006,
      theorem := "Section 2 Facts 1–5 and Section 4 Theorem 4.1",
      locator := "arXiv:math/0406420v1, §2 pp. 3–4 and §4 pp. 9–10 (SHA-256 583042de; \
        published Adv. Math. 200(2):435–454, 2006)" },
    { paper := Gurvits2008,
      theorem := "Remark 1.1 eq. (5), Example 2.3(3), Example 2.6(2), Corollary 2.7, and \
        Section 6 Comment 2",
      locator := "Electronic Journal of Combinatorics 15(1) #R66 (2008), §1 p. 3, §2 pp. 6–8, \
        and §6 p. 22 (SHA-256 67d3cd18)" },
    { paper := BorceaBranden2008,
      theorem := "Proposition 2.4",
      locator := "arXiv:math/0607755v5, §2 p. 4 (SHA-256 f8806277; published Duke Math. J. \
        143(2):205–223, 2008)" }
  ]
  theorems := [
    Matrix.factorial_div_pow_le_mixedDiscriminant,
    Matrix.mixedDiscriminant_pos_iff_exists_linearIndependent,
    Matrix.operator_schrijver_mixedDiscriminant_lower_bound,
    Matrix.voorhoeve_gurvits_permanent_lower_bound_nat,
    Matrix.mixedDiscriminant_alexandrov_fenchel,
    Matrix.permanent_alexandrov_fenchel
  ]
  corollaries := [
    Matrix.detLinearForm_isHStable,
    Matrix.gurvits_rank_mixedDiscriminant_lower_bound,
    Matrix.exp_neg_lt_mixedDiscriminant,
    Matrix.exp_neg_lt_permanent,
    Matrix.sharp_operator_schrijver_mixedDiscriminant_lower_bound,
    Matrix.schrijver_permanent_lower_bound_real_of_card_support_le,
    Matrix.sharp_schrijver_permanent_lower_bound_real,
    Matrix.schrijver_bregman_permanent_pincer,
    Matrix.cubic_bipartite_permanent_pincer,
    Matrix.mixedDiscriminant_pair_logConcave
  ]
  review := .recorded
  scope := "Real symmetric positive semidefinite formalization of Bapat's conjecture \
    n! / n^n ≤ mixedDiscriminant Q (with exact attainment at n⁻¹ • 1; uniqueness of the \
    minimizer and complex Hermitian matrices are outside this entry), the Panov–Bapat linear \
    independence positivity criterion, determinantal H-stability, Friedland's strict exp (-n) \
    lower bounds (1 ≤ n), operator and real-sparse Schrijver bounds with K_{k, k}-exact tail \
    refinements, the division-free Voorhoeve–Gurvits cubic bound 9 * 4^(n-2) ≤ 2 * 3^(n-2) * \
    A.permanent (2 ≤ n), Schrijver–Brégman two-sided pincers, Alexandrov's mixed discriminant \
    inequality for arbitrary real symmetric A and PSD B, Q_r, Egorychev's signed permanent \
    Alexandrov–Fenchel inequality, and two-matrix mixed discriminant log-concavity. Paywalled \
    or Russian originals Bapat1989, Panov1985, Friedland1979, Voorhoeve1979, Alexandrov1938, \
    Egorychev1981, and Bregman1973 (as well as BorceaBranden2009 on stability preservers) are \
    credited historically here."
