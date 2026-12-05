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
    Cslib.Logic.PL.SOS.refutableInDegree_subsetSumPoly_one_iff_of_lt_zero_or_card_lt,
    Cslib.Logic.PL.SOS.refutableInDegree_subsetSumPoly_one_iff_of_lt_succ,
    Cslib.Logic.PL.SOS.Psatz.not_refutableInDegree_subsetSumPoly_one,
    Cslib.Logic.PL.SOS.Psatz.refutableInDegree_subsetSumPoly_one_iff_of_lt_zero_or_card_lt,
    Cslib.Logic.PL.SOS.Psatz.refutableInDegree_subsetSumPoly_one_iff_of_lt_succ
  ]
  scope := "Direct source correspondences vs. additional library results on the unit-weight 0/1 \
    knapsack system [Algebraic.subsetSumPoly (fun _ => 1) r] ++ Algebraic.boolAxioms ι F \
    (equation (0.7), p. 4) over any strictly ordered field F (generalizing the source's ℝ; \
    SOS.Refutation uses nonnegative scalar weights C c * s ^ 2 with c ≥ 0, which agrees with \
    Grigoriev's unweighted squares over ℝ): \
    (1) Direct from Grigoriev (2001) for equations-only static Positivstellensatz (PS_>, \
    represented natively by Cslib.Logic.PL.SOS = Cslib.Logic.PL.SOS.Psatz ∅): \
    SOS.not_refutableInDegree_subsetSumPoly_one formalizes Theorem (i) and Remark 0.8's staircase \
    lower bound (p. 5) through the permutation-symmetric pseudo-expectation \
    SOS.knapsackPseudoExpectation (no refutation of degree at most min n (2 * k + 3) for \
    k < r < n - k); SOS.refutableInDegree_two_subsetSumPoly_one_of_lt_zero and \
    SOS.refutableInDegree_two_subsetSumPoly_one_of_card_lt formalize the explicit degree-2 \
    refutations for r < 0 and n < r (p. 5). \
    (2) Additional results proved directly in this formalization (not proved in Grigoriev 2001, \
    whose Remark 0.8 rewrites the lower bound as a staircase and asks in the following paragraph \
    on p. 5 how close the lower bounds are to upper bounds): \
    for equations-only SOS, SOS.refutableInDegree_subsetSumPoly_one_iff_of_lt_zero_or_card_lt \
    combines the p. 5 degree-2 refutations with degree-1 impossibility at x_i = r / n, and \
    SOS.refutableInDegree_subsetSumPoly_one_iff_of_lt_succ pairs Theorem (i) with an explicit \
    degree-(2k + 4) falling-factorial sum-of-squares construction (using X_i ↦ 1 - X_i symmetry) \
    and degree-(n + 1) Nullstellensatz completeness to give the exact interior degree threshold \
    min (2 * min j (n - 1 - j) + 4) (n + 1) for j < r < j + 1; \
    for Positivstellensatz with explicit 0/1 box inequalities Psatz.boxIneqs ι F \
    (X_i ≥ 0, 1 - X_i ≥ 0 in SOS.Psatz), conditioning Grigoriev's pseudo-expectation on disjoint \
    box-inequality products gives Psatz.knapsackPseudoExpectation and the lower bound \
    Psatz.not_refutableInDegree_subsetSumPoly_one (no refutation of degree at most k + 1 for \
    k < r < n - k), matched to the exact integer by \
    Psatz.refutableInDegree_subsetSumPoly_one_iff_of_lt_zero_or_card_lt (threshold 1 outside \
    [0, n]) and Psatz.refutableInDegree_subsetSumPoly_one_iff_of_lt_succ (threshold \
    min j (n - 1 - j) + 2 for j < r < j + 1). \
    (3) Out of scope here: part (ii) (dynamic Positivstellensatz calculus PC_>)."
