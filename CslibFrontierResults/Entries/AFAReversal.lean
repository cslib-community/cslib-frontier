/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Automata.AFA

/-! # Collected results: alternating finite automata and reversal -/

register_result "afa-reversal-dfa" where
  title := "Alternating finite automata and reversal: n-state AFA ↔ 2^n-state DFA for the reversal"
  topic := "automata theory"
  sources := [
    { paper := Yu1997,
      theorem := "Theorem 2.13, Theorem 2.14 (\"only if\" part) and Corollary 2.1",
      locator := "Vol. 1, Ch. 2, §2.3.4–2.3.5, pp. 61–62" }
  ]
  theorems := [
    AFA.stateComplexity_reverse_accepts_le,
    DFA.exists_isSAFA_accepts_eq_reverse,
    DFA.exists_isSAFA_clog
  ]
  corollaries := [
    AFA.accepts_reverseDFA,
    AFA.isRegular_accepts,
    DFA.accepts_reverseAFA,
    AFA.two_le_stateComplexity_reverse_startsWith
  ]
  review := .recorded
  scope := "Defines AFA as in the chapter (start state, final states, and for each state q and \
    letter a an arbitrary Boolean function g q a of the vector of results of all states), with \
    vectors represented as sets of states, Yu's extension g(w, u) as AFA.evalVec and acceptance \
    by the start state on the characteristic vector of the final states; s-AFA (AFA.IsSAFA) are \
    AFA whose functions ignore the start state. Theorem 2.13: the reversal of the language of an \
    AFA is accepted by the DFA on vectors (AFA.reverseDFA), so it has state complexity at most \
    2^n for n states, and AFA languages are regular. Theorem 2.14, only-if part: a language \
    accepted by a complete DFA with at most 2^k states has a reversal accepted by an s-AFA with k \
    + 1 states (Option (Fin k)); the construction encodes DFA states injectively by k bits as in \
    the chapter, decoding with Function.invFun, and lets the start state report acceptance. \
    Corollary 2.1 follows with k = ⌈log₂ n⌉ (Nat.clog). The 'if' part of Theorem 2.14 (a (k + \
    1)-state s-AFA for the reversal gives a 2^k-state DFA, said to follow from Theorem 2.13) \
    fails as stated for k = 0: the one-state s-AFA AFA.startsWith a accepts a Σ*, whose reversal \
    Σ* a has state complexity at least 2 (AFA.two_le_stateComplexity_reverse_startsWith). Theorem \
    2.13 itself gives 2^(k+1) states. Theorem 2.12 (AFA to NNFA) is not formalized."
