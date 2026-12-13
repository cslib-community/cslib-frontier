/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.StateComplexity.Unary

/-! # Collected results: state complexity over a unary alphabet -/

register_result "state-complexity-unary" where
  title := "Unary catenation and star can need mn and (n - 1)^2 + 1 states"
  topic := "automata theory"
  sources := [
    { paper := Yu1997,
      theorem := "§5.1, unary list entries (L2)* : (n - 1)^2 + 1 and L1L2 : mn (if (m, n) = 1)",
      locator := "Vol. 1, Ch. 2, §5.1, p. 97" }
  ]
  theorems := [
    Language.exists_stateComplexity_mul_eq_mul_of_coprime,
    Language.exists_stateComplexity_kstar_eq_of_unary
  ]
  review := .recorded
  scope := "Lower-bound halves of Yu's two unary entries, for Language.stateComplexity (the \
    number of left quotients, which equals the minimal complete DFA size). Catenation: for \
    coprime m, n ≥ 2 there are languages of state complexity m and n whose catenation has state \
    complexity mn. Star: for n ≥ 3 there is a language of state complexity n whose star has \
    state complexity (n - 1)^2 + 1. The witnesses are the words of length ≡ m - 1 (mod m) (resp. \
    n - 1); they constrain only lengths, so the statements hold over every nonempty alphabet, a \
    unary one included. The proofs locate the largest missing length (mn - 2, by Mathlib's \
    frobeniusNumber_pair, and n(n - 2)); a length set whose largest gap is N gives state \
    complexity N + 2. The chapter states both entries without proof. The matching upper bounds \
    for all unary languages are not formalized, nor are m = 1, n = 1 or n ≤ 2."
