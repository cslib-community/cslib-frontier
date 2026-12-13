/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.StateComplexity.Concat

/-! # Collected results: state complexity of catenation -/

register_result "state-complexity-catenation" where
  title := "State complexity of catenation: the tight bound m·2^n − 2^(n-1)"
  topic := "automata theory"
  sources := [
    { paper := Yu1997,
      theorem := "Theorems 5.1, 5.2 and 5.3",
      locator := "Vol. 1, Ch. 2, §5.1.1, pp. 97–100" }
  ]
  theorems := [
    DFA.stateComplexity_accepts_mul_le_sub,
    DFA.stateComplexity_accepts_mul_le,
    Language.exists_stateComplexity_mul_eq,
    DFA.stateComplexity_accepts_mul_le_of_card_eq_one,
    Language.exists_stateComplexity_mul_top_eq
  ]
  corollaries := [
    DFA.leftQuotient_mul_eq,
    DFA.mem_catStates,
    DFA.mem_catStates_nil,
    DFA.mem_catStates_append_singleton,
    DFA.mem_mul_iff_catStates
  ]
  review := .recorded
  scope := "Upper bound (Theorem 5.2): for Mathlib DFAs with m and n states, k of the first \
    automaton's states accepting, the catenation of their languages has at most m·2^n − k·2^(n-1) \
    left quotients, hence at most m·2^n − 2^(n-1). The theorem holds for all k, including Yu's \
    excluded k = 0 (then the catenation is empty). Instead of Yu's pair automaton it uses the \
    equivalent pairs (A.eval x, DFA.catStates A B x) and counts the admissible ones. Tightness \
    (Theorem 5.1) is proved for all m ≥ 1 and n ≥ 2 over any alphabet with three distinct \
    letters a, b, c, using Yu's witnesses. For m ≥ 2 these are Figs. 15 and 16 (other letters \
    act like c). Reachability builds the second component by induction on a bound for its \
    elements, which replaces Yu's explicit words, and separation uses b^(n-1-k) and \
    c a^(m-1-i) b^(n-1) as in the chapter. For m = 1 the witness is Σ* and Fig. 14 (other \
    letters act like b), with separation by a^j as in the chapter. For \
    Theorem 5.3 (n = 1), both halves are proved: the bound m, and its attainment by the words \
    with at least m - 1 letters a, as the catenation of Yu's counter language with ⊤."
