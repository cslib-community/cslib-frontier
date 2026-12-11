/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Kolmogorov.UniversalMachine

/-! # Existence of a universal Turing machine -/

register_result "goldreich-universal-turing-machine" where
  title := "Existence of a universal Turing machine"
  topic := "computability"
  sources := [
    { paper := Goldreich2006DraftR1, theorem := "Theorem 1.9",
      locator := "December 2006 r1.pdf, printed p. 33, PDF p. 58 (Definition 1.8)" }
  ]
  theorems := [Turing.MultiTapeTM.exists_isUniversal]
  scope := "One finite-state deterministic binary multi-tape machine interprets every machine \
    of that model with any state numbering. On the framed description followed by the raw bit \
    word, the interpreter halts with output o exactly when the source halts with o on that \
    word. Theorem 1.9 imposes no resource bound."
