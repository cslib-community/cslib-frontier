/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Automata.Transducers.StandardForm

/-! # Collected results: standard form for finite transducers -/

register_result "finite-transducer-standard-form" where
  title := "Every finite transducer is equivalent to one in standard form"
  topic := "automata theory"
  sources := [
    { paper := Yu1997,
      theorem := "Theorem 2.17",
      locator := "Vol. 1, Ch. 2, §2.4, p. 69" }
  ]
  theorems := [
    Cslib.Automata.WordTransducer.exists_rationalTransducer
  ]
  scope := "Cslib.Automata.WordTransducer is Yu's finite transducer (Q, Σ, Δ, σ, s, F) (§2.4, \
    p. 66): finitely many moves, each reading an input word and writing an output word, and \
    WordTransducer.Translates T u v says that some run from the starting state to a final state \
    reads u and writes v. A Cslib.Automata.RationalTransducer reads at most one letter and writes \
    at most one letter in each move, which is Yu's standard form (p. 69). The theorem states that \
    for finite alphabets in Type every WordTransducer T has a RationalTransducer T' with \
    Transducer.Translates T' u v ↔ T.Translates u v for all u, v. Yu's proof splits each move \
    into single-letter moves through new states; here the equivalence is derived from Nivat's \
    characterization (entry nivat-rational-relations): runs of T are the words over the alphabet \
    of moves accepted by a DFA, and the morphisms reading off input and output labels map them \
    to the translated pairs."
