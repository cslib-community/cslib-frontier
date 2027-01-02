/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Automata.OneWayLiveness.LowerBound

/-! # Collected results: two-way deterministic automata for one-way liveness -/

register_result "sakoda-sipser-one-way-liveness-short-proof" where
  title := "Two-way deterministic automata for one-way liveness on h lanes need \
    2^{⌊(h-2)/7⌋-1} states, over any alphabet containing four fixed letters"
  topic := "automata theory"
  sources := [
    { paper := AnthropicCryptoNotes2026SakodaSipser,
      theorem := "Theorem 1.1",
      locator := "note 000166 at crypto-notes commit a9d52cd52, §1 (tex/intro.tex); proved in \
        §§3-5 and in the note's Lean file Main.lean (two_pow_le_states)" }
  ]
  theorems := [Cslib.Automata.OneWayLiveness.two_pow_le_two_mul_card]
  corollaries := [
    Cslib.Automata.OneWayLiveness.two_pow_le_two_mul_card_of_twoWayDA,
    Cslib.Automata.OneWayLiveness.exists_language_eq_live,
    Cslib.Automata.OneWayLiveness.accepts_guessPath
  ]
  scope := "SOURCE: for h ≥ 2 and Σ_h ⊆ Σ ⊆ B_h, every two-way deterministic automaton (turning \
    anywhere, stay moves, halting anywhere, rejecting by running forever) recognizing Live(Σ) has \
    at least 2^{⌊(h-2)/7⌋-1} states. LEAN: two_pow_le_two_mul_card states 2^{(h-2)/7} ≤ 2 * #K \
    for TwoWayHaltingDA K α and any alphabet α with a map layer to relations on Fin h whose range \
    contains fourLetters h; the bound does not depend on α, so it covers the four-letter and the \
    full 2^{h*h}-letter alphabets. COROLLARIES: the same bound for CSLib's TwoWayDA; 2^{#H} states \
    suffice (subset automaton); the h-state one-way NFA guessPath recognizes liveness. NOT \
    COVERED: the better exponent of §5, the binary and Fin 4 formulations, the polynomial \
    formulation of the conjecture (SakodaSipser) and §6."

register_result "one-way-liveness-two-way-deterministic-exponential" where
  title := "Two-way deterministic automata for one-way liveness OWL_h satisfy \
    4(s+2)^2 ≥ 2^{⌊(h-2)/31⌋}"
  topic := "automata theory"
  sources := [
    { paper := OpenAI2026OneWayLiveness,
      theorem := "Theorem 1.1 (deterministic half)",
      locator := "preprint of 25 September 2026 at revision a2bbc6fd7, p. 2, §1.1; comparator \
        lean/ComparatorChallenges/OneWayLiveness.lean, main_theorem, second conjunct" }
  ]
  theorems := [Cslib.Automata.OneWayLiveness.two_pow_le_of_accepts_iff_live]
  scope := "SOURCE: every s-state two-way deterministic automaton (partial transitions, stay \
    moves, accepting states) equivalent to OWL_h over the full relation alphabet, h ≥ 2, has \
    4(s+2)^2 ≥ 2^{⌊(h-2)/31⌋}, and 4(s+1)^2 under time-zero acceptance. LEAN: \
    two_pow_le_of_accepts_iff_live is the comparator's second conjunct for TwoWayPartialDA \
    (Fin s) with head positions in ℕ in place of Fin (length + 2). The proof goes through the \
    short proof's stronger bound 2^{⌊(h-2)/7⌋} ≤ 2 s, not through the source's Brauer-monoid \
    argument (§§2-5), which is not formalized. NOT COVERED: the first conjunct, a two-way NFA \
    with h + 3 states and no left moves; the library gives the one-way Mathlib NFA guessPath \
    with h states instead."
