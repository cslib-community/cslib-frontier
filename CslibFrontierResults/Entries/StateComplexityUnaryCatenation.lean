/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.StateComplexity.Unary

/-! # Collected results: state complexity of unary catenation -/

register_result "state-complexity-unary-catenation" where
  title := "Unary catenation of coprime-state DFA languages can need mn states"
  topic := "automata theory"
  sources := [
    { paper := Yu1997,
      theorem := "§5.1, unary list entry L1L2 : mn (if (m, n) = 1)",
      locator := "Vol. 1, Ch. 2, §5.1, p. 97" }
  ]
  theorems := [
    Language.exists_stateComplexity_mul_eq_mul_of_coprime
  ]
  review := .recorded
  scope := "Lower-bound half of Yu's unary entry: for coprime m, n ≥ 2 there are languages of \
    state complexity m and n (Language.stateComplexity, the number of left quotients, which \
    equals the minimal complete DFA size) whose catenation has state complexity mn. The \
    witnesses are the words of length ≡ m - 1 (mod m) and ≡ n - 1 (mod n); they constrain only \
    lengths, so the statement holds over every nonempty alphabet, a unary one included. The \
    proof uses Mathlib's Chicken McNugget theorem (frobeniusNumber_pair). The chapter states \
    the entry without proof. The matching upper bound mn for all unary m- and n-state languages \
    is not formalized, and neither are the cases m = 1 or n = 1."
