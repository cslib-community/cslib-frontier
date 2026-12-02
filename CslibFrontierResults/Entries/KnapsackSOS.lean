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
  title := "Grigoriev: exact sum-of-squares (static Positivstellensatz) degree bounds for the \
    unit-weight 0/1 knapsack problem"
  topic := "proof complexity"
  sources := [
    { paper := Grigoriev2001Knapsack,
      theorem := "Theorem (i), p. 5 degree-2 refutations, and Remark 0.8",
      locator := "HAL copy hal-03047197v1 (18 pp., Computational Complexity 10(2), 2001, \
        139–154), Definition 0.5 (pp. 3–4), equation (0.7) (p. 4), degree-2 identities, \
        Theorem (i), and Remark 0.8 (p. 5)" }
  ]
  theorems := [
    Cslib.Logic.PL.SOS.not_refutableInDegree_subsetSumPoly_one,
    Cslib.Logic.PL.SOS.refutableInDegree_two_subsetSumPoly_one_of_lt_zero,
    Cslib.Logic.PL.SOS.refutableInDegree_two_subsetSumPoly_one_of_card_lt,
    Cslib.Logic.PL.SOS.refutableInDegree_subsetSumPoly_one_iff_of_lt_zero_or_card_lt,
    Cslib.Logic.PL.SOS.refutableInDegree_subsetSumPoly_one_iff_of_lt_succ
  ]
  scope := "Formalizes part (i) of Grigoriev (2001) for static Positivstellensatz (PS_>, \
    represented natively by Cslib.Logic.PL.SOS = Cslib.Logic.PL.SOS.Psatz ∅) on the unit-weight \
    0/1 knapsack system [Algebraic.subsetSumPoly (fun _ => 1) r] ++ Algebraic.boolAxioms ι F \
    (equation (0.7), p. 4) over any strictly ordered field F, generalizing the source's ℝ. \
    SOS.not_refutableInDegree_subsetSumPoly_one proves via the permutation-symmetric \
    pseudo-expectation SOS.knapsackPseudoExpectation that for k : ℕ with k < r < n - k there is \
    no sum-of-squares refutation of degree at most min n (2 * k + 3) (Theorem (i), p. 5). \
    SOS.refutableInDegree_two_subsetSumPoly_one_of_lt_zero, \
    SOS.refutableInDegree_two_subsetSumPoly_one_of_card_lt, \
    SOS.refutableInDegree_subsetSumPoly_one_iff_of_lt_zero_or_card_lt, and \
    SOS.refutableInDegree_subsetSumPoly_one_iff_of_lt_succ establish the matching upper bounds \
    and exact degree threshold min (2 * min j (n - 1 - j) + 4) (n + 1) for j < r < j + 1 and \
    degree 2 for r < 0 or n < r (Remark 0.8, p. 5). Part (ii) (dynamic Positivstellensatz \
    calculus PC_>) is not formalized here."
