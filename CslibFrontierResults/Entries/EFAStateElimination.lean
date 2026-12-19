/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Automata.EFA

/-! # Collected results: extended finite automata and state elimination -/

register_result "efa-state-elimination" where
  title := "Eliminating a state of an extended finite automaton preserves its language"
  topic := "automata theory"
  sources := [
    { paper := Yu1997,
      theorem := "Definition 3.1 and the state elimination step",
      locator := "Vol. 1, Ch. 2, §3.3, p. 75" }
  ]
  theorems := [
    Cslib.Automata.EFA.language_eliminate
  ]
  corollaries := [
    Cslib.Automata.EFA.reads_eliminate_iff,
    Cslib.Automata.EFA.exists_regularExpression
  ]
  scope := "Cslib.Automata.EFA is Yu's extended finite automaton (Q, Σ, δ, s, F) of \
    Definition 3.1: δ labels every pair of states with a regular expression, 0 for an absent \
    transition, and a word is accepted when it splits as w₁ ⋯ wₙ along a state sequence from s \
    to a final state with each wᵢ in the language of the label between consecutive states (n = \
    0 allowed). EFA.eliminate q relabels the transition from p to r by e_pr + e_pq e_qq* e_qr \
    on the states other than q, as in Yu's pivotal step; the theorem states that this \
    preserves the language when q is neither the starting state nor final. The corollaries \
    state that elimination preserves the words read between any two states other than q, and \
    that the language of an EFA with finitely many states over a finite alphabet is denoted by \
    a regular expression. The latter is not proved by running the full elimination algorithm \
    of §3.3: the language is the image of the regular language of state sequences under the \
    substitution sending a pair of states to the language of its label, which is regular by \
    closure under regular substitution."
