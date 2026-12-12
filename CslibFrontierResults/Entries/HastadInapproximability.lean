/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.PCP.Approximation.Hastad.Hardness
import CslibFrontier.Computability.PCP.Approximation.Hastad.PerfectSatHardness

/-!
# Collected results: Håstad's optimal inapproximability for MAX-E3LIN-2 and MAX-E3SAT
-/

register_result "hastad-max-e3lin-2-inapproximability" where
  title := "MAX-E3LIN-2 is NP-hard to approximate beyond the random-assignment threshold 1/2 \
    (factor 2 − ε), and gapLin_{1−δ, 1/2+ε} is NP-hard"
  topic := "hardness of approximation"
  sources := [
    { paper := Hastad2001,
      theorem := "Theorem 5.4",
      locator := "Section 5, author PDF pp. 27–28 / JACM 48(4) pp. 821–822" },
    { paper := Goldreich2007DraftR5,
      theorem := "Theorem 10.9 (corrected separated range)",
      locator := "r5.pdf; PDF page 80 / printed page 462" }
  ]
  theorems := [
    Cslib.Complexity.GapExactThreeLin_npHard,
    Cslib.Complexity.GapLin_npHard_of_lt,
    Cslib.Complexity.P_eq_NP_of_maxExactThreeLin_approx
  ]
  scope := "For every 0 < δ, 0 < ε with 1/2 + ε < 1 − δ, GapExactThreeLin (1 − δ) (1/2 + ε) \
    (systems of parity equations on three distinct variables, e.scope.length = 3 ∧ e.scope.Nodup, \
    encoded by encCSP encBool encNat) and GapLin (1 − δ) (1/2 + ε) (XORSAT.System under \
    XORSAT.encoding) are NP-hard under native multi-tape polynomial-time many-one promise \
    reductions (PromiseProblem.NPHard). Instances in both problems are unweighted List-encoded \
    equation multisets whose satisfaction proportions count equations with multiplicity, with \
    repeated equations permitted (realizing the rational noiseMask r weights by enumeration). For \
    every ρ > 1/2 (factor 2 − ε), any polynomial-time ρ-approximation algorithm for \
    distinct-variable MAX-E3LIN-2 returning the list of true variables implies P enc = NP enc for \
    every instance encoding enc. Proved from small-soundness Label Cover \
    (GapLabelCover_npHard_pow via Raz–Holenstein parallel repetition) and Håstad's folded Long \
    Code 3-bit test (gapLabelCover_dichotomy_lt_one), with unweighted rational noise rate 1/m and \
    degenerate repeated-variable equations dropped and absorbed by choosing the repetition count \
    k large. Goldreich's literal Theorem 10.9 omits an upper bound on ε; the formalized range \
    1/2 + ε < 1 − δ restricts to separated thresholds."

register_result "hastad-max-e3sat-imperfect-completeness-inapproximability" where
  title := "MAX-E3SAT (imperfect completeness) is NP-hard to approximate beyond the \
    random-assignment threshold 7/8 (factor 8/7 − ε)"
  topic := "hardness of approximation"
  sources := [
    { paper := Hastad2001,
      theorem := "Theorem 6.1",
      locator := "Section 6, author PDF p. 38 / JACM 48(4) p. 831" }
  ]
  theorems := [
    Cslib.Complexity.GapMaxExactThreeSAT_npHard,
    Cslib.Complexity.P_eq_NP_of_maxExactThreeSAT_approx
  ]
  scope := "For every 0 < δ, 0 < ε with 7/8 + ε < 1 − δ, GapMaxExactThreeSAT (1 − δ) (7/8 + ε) \
    (CNF ℕ formulas with three distinct variables per clause, CNF.IsExactThreeDistinct, encoded \
    by encCNF) is NP-hard under native multi-tape polynomial-time many-one promise reductions. \
    Formulas are unweighted lists that may contain repeated clauses. Both the optimal satisfied \
    fraction and the returned assignment's satisfied-clause count use list multiplicity. For \
    every ρ > 7/8 (factor 8/7 − ε), any polynomial-time ρ-approximation algorithm for \
    distinct-variable MAX-E3SAT returning the list of true variables implies P enc = NP enc for \
    every instance encoding enc, matching Johnson's 7/8-approximation \
    (exists_polyTime_maxExactThreeSAT_approx). Proved by composing GapExactThreeLin_npHard with \
    the four-clause XOR gadget (CSP.toCNFBounded 3 CSP.paritySem). Completeness is imperfect \
    (1 − δ < 1); for Håstad's Theorem 6.5 (perfect completeness 1 vs 7/8 + ε on satisfiable \
    E3-CNF formulas), see hastad-max-e3sat-perfect-completeness-inapproximability."

register_result "hastad-max-e3sat-perfect-completeness-inapproximability" where
  title := "Satisfiable MAX-E3SAT (perfect completeness) is NP-hard to approximate beyond the \
    random-assignment threshold 7/8 (factor 8/7 − ε)"
  topic := "hardness of approximation"
  sources := [
    { paper := Hastad2001,
      theorem := "Theorem 6.5",
      locator := "Section 6, Theorem 6.5 (author PDF, Feb. 18, 2002, p. 42; proof pp. 42–49)" }
  ]
  theorems := [
    Cslib.Complexity.GapMaxExactThreeSAT_one_npHard,
    Cslib.Complexity.GapExactThreeSAT_seven_div_eight_add_npHard,
    Cslib.Complexity.P_eq_NP_of_satisfiable_maxExactThreeSAT_approx
  ]
  review := .agentReviewed
  reviewNote := "Automated non-author agent source check (0 human reviews) by \
    reviewer-a29a-14800-r1 \
    (https://github.com/cslib-community/cslib-frontier/pull/14800#issuecomment-7624423731) \
    against Johan Håstad's Feb. 18, 2002 author PDF (https://johanhastad.se/optimalinap.pdf, \
    pp. 7–9, 27–29, 38, 42–49); paywalled JACM 48(4) pagination was not inspected."
  scope := "For every 0 < ε < 1/8, GapMaxExactThreeSAT 1 (7/8 + ε) (satisfiable CNF ℕ formulas \
    with three pairwise distinct variables per clause, CNF.IsExactThreeDistinct, vs. value at \
    most 7/8 + ε, encoded by encCNF) and GapExactThreeSAT (7/8 + ε) (repeated literals permitted) \
    are NP-hard under native multi-tape polynomial-time many-one promise reductions \
    (PromiseProblem.NPHard). Formulas are unweighted lists that may contain repeated clauses, \
    with satisfied proportions counted with list multiplicity. For every ρ > 7/8 (factor \
    8/7 − ε), any polynomial-time algorithm A : CNF ℕ → List ℕ returning the list of true \
    variables that satisfies at least ρ · |φ| clauses on every satisfiable \
    CNF.IsExactThreeDistinct formula implies P enc = NP enc for every instance encoding enc, \
    matching Johnson's 7/8-approximation (exists_polyTime_maxExactThreeSAT_approx). The proof \
    uses smooth, large-image Label Cover (exists_GapSmoothLabelCover_npHard) together with a \
    dyadic multi-scale mixture of Håstad's perfect-completeness 3S_δ test \
    (gapSmoothLabelCover_sat_dichotomy) and a two-sided folded unweighted E3-CNF reduction \
    (SatReduction.reduceSat), establishing the exact published Theorem 6.5 statement with no \
    weakened assumptions."
