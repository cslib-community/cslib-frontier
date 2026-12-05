/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Knapsack

/-!
# Collected results: Grigoriev's knapsack sum-of-squares degree lower bound
-/

register_result "grigoriev-knapsack-sos" where
  title := "Grigoriev's knapsack sum-of-squares (static Positivstellensatz) degree lower bound, \
    with matching upper bounds"
  topic := "proof complexity"
  sources := [
    { paper := Grigoriev2001Knapsack,
      theorem := "Theorem (i), Remark 0.8 (staircase lower bound), and p. 5 degree-2 refutations",
      locator := "HAL copy hal-03047197v1 (18 pp., printed page numbers; Computational Complexity \
        10(2), 2001, 139–154), Definition 0.5 (pp. 3–4), equation (0.7) (p. 4), degree-2 \
        identities, Theorem (i), and Remark 0.8 (p. 5), Section 1 mapping B and Lemmas 1.3–1.4 \
        (p. 7)" }
  ]
  theorems := [
    Cslib.Logic.PL.SOS.not_refutableInDegree_subsetSumPoly_one,
    Cslib.Logic.PL.SOS.refutableInDegree_two_subsetSumPoly_one_of_lt_zero,
    Cslib.Logic.PL.SOS.refutableInDegree_two_subsetSumPoly_one_of_card_lt,
    Cslib.Logic.PL.SOS.refutableInDegree_subsetSumPoly_one_iff_of_lt_zero_or_card_lt
  ]
  corollaries := [
    Cslib.Logic.PL.SOS.refutableInDegree_subsetSumPoly_one_iff_of_lt_succ
  ]
  scope := "Direct source correspondences vs. companion library results on the unit-weight 0/1 \
    knapsack system [Algebraic.subsetSumPoly (fun _ => 1) r] ++ Algebraic.boolAxioms ι F \
    (equation (0.7), p. 4) for equations-only static Positivstellensatz (PS_>, represented \
    natively by Cslib.Logic.PL.SOS = Cslib.Logic.PL.SOS.Psatz ∅) over any strictly ordered field \
    F (generalizing the source's ℝ; SOS.Refutation uses nonnegative scalar weights C c * s ^ 2 \
    with c ≥ 0, which agrees with Grigoriev's unweighted squares over ℝ): \
    (1) Direct from Grigoriev (2001): SOS.not_refutableInDegree_subsetSumPoly_one formalizes \
    Theorem (i) and Remark 0.8's staircase lower bound (p. 5) through the permutation-symmetric \
    pseudo-expectation SOS.knapsackPseudoExpectation (no refutation of degree at most \
    min n (2 * k + 3) for k < r < n - k); SOS.refutableInDegree_two_subsetSumPoly_one_of_lt_zero \
    and SOS.refutableInDegree_two_subsetSumPoly_one_of_card_lt formalize the explicit degree-2 \
    refutations for r < 0 and n < r (p. 5); and \
    SOS.refutableInDegree_subsetSumPoly_one_iff_of_lt_zero_or_card_lt formalizes p. 5's \
    exterior degree-2 statement for [Nonempty ι] (n ≥ 1), adding the explicit exclusion of \
    degree 1 via evaluation at x_i = r / n (without [Nonempty ι], n = 0 and r ≠ 0 admits a \
    degree-0 refutation). \
    (2) Companion interior threshold (corollary, not proved in Grigoriev 2001, whose Remark 0.8 \
    rewrites the lower bound as a staircase and asks in the following paragraph on p. 5 how close \
    the lower bounds are to upper bounds): SOS.refutableInDegree_subsetSumPoly_one_iff_of_lt_succ \
    pairs Theorem (i) with an explicit degree-(2k + 4) falling-factorial sum-of-squares \
    construction (using X_i ↦ 1 - X_i symmetry) and degree-(n + 1) Nullstellensatz completeness \
    to give the exact interior degree threshold min (2 * min j (n - 1 - j) + 4) (n + 1) for \
    j < n and j < r < j + 1. \
    (3) Out of scope here: part (ii) (dynamic Positivstellensatz calculus PC_>); see the \
    library-original entry knapsack-box-psatz for the 0/1 box-inequality Positivstellensatz \
    bounds."

register_result "knapsack-box-psatz" where
  title := "Exact 0/1 box-inequality Positivstellensatz degree thresholds for unit-weight knapsack"
  topic := "proof complexity"
  original := true
  sources := []
  theorems := [
    Cslib.Logic.PL.SOS.Psatz.not_refutableInDegree_subsetSumPoly_one,
    Cslib.Logic.PL.SOS.Psatz.refutableInDegree_subsetSumPoly_one_iff_of_lt_zero_or_card_lt,
    Cslib.Logic.PL.SOS.Psatz.refutableInDegree_subsetSumPoly_one_iff_of_lt_succ
  ]
  scope := "Library-original static Positivstellensatz (Cslib.Logic.PL.SOS.Psatz) degree lower \
    bound and exact matching upper bounds on the unit-weight 0/1 knapsack system \
    insert (Algebraic.subsetSumPoly (fun _ => 1) r) (Psatz.booleanAxioms ι F) together with the \
    explicit 0/1 box inequalities Psatz.boxIneqs ι F (X_i ≥ 0, 1 - X_i ≥ 0) over any strictly \
    ordered field F and [Fintype ι], built by conditioning Grigoriev's (2001) pseudo-expectation \
    on disjoint box-inequality products: \
    (1) Psatz.not_refutableInDegree_subsetSumPoly_one rules out refutations of degree d ≤ k + 1 \
    whenever k < r < n - k (via Psatz.knapsackPseudoExpectation, whose conditioning prefactor is \
    positive under k < r < n - k and |A| + |B| ≤ k + 1). \
    (2) Psatz.refutableInDegree_subsetSumPoly_one_iff_of_lt_zero_or_card_lt gives the exact \
    exterior threshold 1 ≤ d for [Nonempty ι] (n ≥ 1) and r < 0 or n < r (without [Nonempty ι], \
    n = 0 and r ≠ 0 admits a degree-0 refutation). \
    (3) Psatz.refutableInDegree_subsetSumPoly_one_iff_of_lt_succ gives the exact interior \
    threshold min j (n - 1 - j) + 2 ≤ d for j < n and j < r < j + 1, halving the equations-only \
    threshold min (2 * min j (n - 1 - j) + 4) (n + 1) whenever 2 * min j (n - 1 - j) + 4 ≤ n + 1 \
    (when 2 * k + 4 > n + 1, equations-only SOS saturates at n + 1, e.g. both thresholds equal 2 \
    for n = 1, r = 1/2, and they are 4 vs. 6 for n = 5, j = 2). \
    Dynamic Positivstellensatz calculus (PC_>) is not formalized here."
