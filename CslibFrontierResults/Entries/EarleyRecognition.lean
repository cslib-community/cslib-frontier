/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.Earley.Basic
import CslibFrontier.Algorithms.Lean.Earley.Chart

/-! # Collected results on Earley recognition against Mathlib context-free grammars -/

register_result "earley-recognition-schema" where
  title := "Earley recognition soundness, completeness, and dynamic filtering from bottom-up Earley"
  topic := "algorithms"
  sources := [
    { paper := SikkelNijholt1997,
      theorem := "Schema 3.11 (canonical Earley), correctness, and Proposition 5.4 (filtering \
        from bottom-up to canonical Earley)",
      locator := "Volume 2, Chapter 2, Schema 3.11 (p. 72), correctness (p. 74), and \
        Proposition 5.4 (p. 81)" },
    { paper := Earley1970, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Algorithms.Lean.Earley.derives_iff,
    Cslib.Algorithms.Lean.Earley.derives_recognizes_iff,
    Cslib.Algorithms.Lean.Earley.derives_iff_bottomUpDerives_and_leftReachable,
    Cslib.Algorithms.Lean.Earley.derives_iff_bottomUpDerives_of_isGoalItem
  ]
  corollaries := [
    Cslib.Algorithms.Lean.Earley.mem_chart_iff,
    Cslib.Algorithms.Lean.Earley.recognize_eq_true_iff,
    Cslib.Algorithms.Lean.Earley.closeChartAux_eq_chart_of_le
  ]
  scope := "Formalizes bottom-up Earley (Schema 3.10) and canonical Earley (Schema 3.11) directly \
    against Mathlib's `ContextFreeGrammar.Derives` and `ContextFreeGrammar.language` for arbitrary \
    context-free grammars, including nullable (`ε`) and left-recursive productions, with canonical \
    goal items `[S → γ •, 0, |w|]` (`IsGoalItem`). Proves the exact item characterization, \
    dynamic left-context filtering from bottom-up to canonical Earley (Proposition 5.4) with goal \
    item preservation, and an executable terminating finite chart closure (`chart`, \
    `recognize`) matching `Derives` within `itemBound rules w` closure rounds (no Word-RAM \
    or Turing-machine runtime bound is claimed). Primary paywalled texts were not locally \
    inspected, so independent source verification remains open."
