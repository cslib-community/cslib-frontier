/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.KMP.Automaton
import CslibFrontier.Algorithms.Lean.SuffixAutomaton.SizeBounds
import CslibFrontier.Algorithms.Lean.SuffixAutomaton.SuffixLink

/-!
# Pattern-matching automata (Handbook of Formal Languages Vol. 2, Ch. 9)
-/

register_result "string-matching-dfa-minimal" where
  title := "The string-matching automaton is the unique minimal (|p| + 1)-state DFA for Σ* p"
  topic := "automata theory"
  sources := [
    { paper := CrochemoreHancart1997, theorem := unverified,
      locator := "Volume 2, Chapter 9, §6, pp. 399–462" },
    { paper := CLRS2009, theorem := unverified,
      locator := "Section 32.3" }
  ]
  theorems := [
    Cslib.Algorithms.Lean.KMP.eval_stringMatchingDFA_val,
    Cslib.Algorithms.Lean.KMP.accepts_stringMatchingDFA,
    Cslib.Algorithms.Lean.KMP.card_le_of_accepts_suffixMatchLang,
    Cslib.Algorithms.Lean.KMP.existsUnique_iso_stringMatchingDFA
  ]
  corollaries := [
    Cslib.Algorithms.Lean.KMP.accepts_take_iff_mem_kmpMatchesList,
    Cslib.Algorithms.Lean.KMP.accepts_take_iff_mem_ahoCorasick_occurrences,
    Cslib.Algorithms.Lean.KMP.patternDist_eq_zero_iff_exists_take_accepts
  ]
  scope := "Over any alphabet with decidable equality (including unary and empty alphabets) and \
    any pattern p : List α, stringMatchingDFA p is a computable (|p| + 1)-state Mathlib DFA \
    recognizing {w | p <:+ w}. It is reachable and reduced unconditionally, hence minimal in state \
    count and unique up to unique DFA isomorphism. Does not claim an online construction time \
    bound on a machine model (see Algorithms.WordRAM.KMP for linear-time KMP matching). Primary \
    chapter text not locally inspected."

register_result "suffix-automaton-minimal" where
  title := "The endpos suffix automaton is the unique minimal complete DFA for Suffix(w)"
  topic := "automata theory"
  sources := [
    { paper := CrochemoreHancart1997, theorem := unverified,
      locator := "Volume 2, Chapter 9, §7, pp. 399–462" },
    { paper := BlumerBlumerHausslerEhrenfeuchtChenSeiferas1985, theorem := unverified,
      locator := "pp. 31–55" }
  ]
  theorems := [
    Cslib.Algorithms.Lean.SuffixAutomaton.endpos_eq_iff_suffix_rightCongruence,
    Cslib.Algorithms.Lean.SuffixAutomaton.accepts_suffixDFA,
    Cslib.Algorithms.Lean.SuffixAutomaton.card_le_of_accepts_suffixLang,
    Cslib.Algorithms.Lean.SuffixAutomaton.existsUnique_iso_suffixDFA
  ]
  corollaries := [
    Cslib.Algorithms.Lean.SuffixAutomaton.accepts_factorDFA,
    Cslib.Algorithms.Lean.SuffixAutomaton.patternDist_eq_zero_iff_mem_accepts_factorDFA
  ]
  scope := "For any finite word w over any alphabet with decidable equality, suffixDFA w is a \
    computable complete Mathlib DFA on Option (EndposState w) recognizing {u | u <:+ w}, and \
    factorDFA w shares its transitions with all active states accepting to recognize \
    {u | u <:+: w}. Minimality and unique isomorphism hold over any nonempty alphabet (so the sink \
    state is reachable). Primary papers not locally inspected."

register_result "suffix-automaton-linear-size-bounds" where
  title := "Sharp 2n - 1 state and 3n - 4 transition bounds for the suffix automaton, and 2n - 2 \
    states for the minimal factor automaton"
  topic := "automata theory"
  sources := [
    { paper := BlumerBlumerHausslerEhrenfeuchtChenSeiferas1985, theorem := unverified,
      locator := "pp. 31–55" },
    { paper := CrochemoreHancart1997, theorem := unverified,
      locator := "Volume 2, Chapter 9, §7, pp. 399–462" }
  ]
  theorems := [
    Cslib.Algorithms.Lean.SuffixAutomaton.length_add_one_le_card_endposState,
    Cslib.Algorithms.Lean.SuffixAutomaton.card_endposState_le,
    Cslib.Algorithms.Lean.SuffixAutomaton.card_endposState_extremal,
    Cslib.Algorithms.Lean.SuffixAutomaton.card_dawgTransitions_le,
    Cslib.Algorithms.Lean.SuffixAutomaton.card_dawgTransitions_extremal,
    Cslib.Algorithms.Lean.SuffixAutomaton.factorRightContext_eq_iff_leftQuotient_eq,
    Cslib.Algorithms.Lean.SuffixAutomaton.card_factorClasses_le,
    Cslib.Algorithms.Lean.SuffixAutomaton.factorDFA_not_isReduced_extremal
  ]
  scope := "Over any alphabet with decidable equality: active (non-sink) DAWG states satisfy \
    |w| + 1 ≤ |Q| ≤ 2|w| - 1 for |w| ≥ 2 (exact 1 for |w| = 0 and 2 for |w| = 1), tight on \
    a :: b^{n-1} (a ≠ b); active transitions satisfy |E| ≤ 3|w| - 4 for |w| ≥ 3, tight on \
    a :: b^{n-2} ++ [c] (a, b, c distinct); active states of the minimal factor automaton satisfy \
    |factorClasses w| ≤ 2|w| - 2 for |w| ≥ 3, with factorDFA non-reduced on a :: b^{n-1}. Does not \
    claim linear-time online DAWG construction on a machine model. Primary papers not locally \
    inspected."

register_result "suffix-automaton-suffix-links-and-online-split" where
  title := "Suffix-link tree, trim minimality, and online state-splitting recurrence for suffix \
    automata"
  topic := "automata theory"
  sources := [
    { paper := CrochemoreHancart1997, theorem := unverified,
      locator := "Volume 2, Chapter 9, §7, pp. 399–462" },
    { paper := BlumerBlumerHausslerEhrenfeuchtChenSeiferas1985, theorem := unverified,
      locator := "pp. 31–55" }
  ]
  theorems := [
    Cslib.Algorithms.Lean.SuffixAutomaton.endpos_eq_iff_leftQuotient_eq,
    Cslib.Algorithms.Lean.SuffixAutomaton.endpos_eq_state_iff,
    Cslib.Algorithms.Lean.SuffixAutomaton.eq_suffixLink_iff,
    Cslib.Algorithms.Lean.SuffixAutomaton.maxLen_suffixLink_add_one,
    Cslib.Algorithms.Lean.SuffixAutomaton.mem_suffixLinkChain_fullState_iff,
    Cslib.Algorithms.Lean.SuffixAutomaton.card_endposState_le_coaccessible,
    Cslib.Algorithms.Lean.SuffixAutomaton.card_splitStates_le_one,
    Cslib.Algorithms.Lean.SuffixAutomaton.card_endposClasses_append_singleton
  ]
  scope := "Over any alphabet with decidable equality (empty or nonempty): endpos equivalence \
    matches Mathlib Language.leftQuotient for suffixLang w, each active class is a contiguous \
    suffix interval of longestWord w q down to minLen w q, the partial suffix link is the unique \
    strict inclusion cover with maxLen + 1 = minLen, accepting states of suffixDFA w are exactly \
    the suffix-link chain from fullState w to rootState w, every DFA recognizing suffixLang w \
    with finitely many co-accessible states has at least Fintype.card (EndposState w) \
    co-accessible states, and appending one \
    letter splits at most one endpos class with exact recurrence \
    |endposClasses (w ++ [a])| = |endposClasses w| + 1 + |splitStates w a|. Does not claim \
    executable linear-time online construction. Primary papers not locally inspected."
