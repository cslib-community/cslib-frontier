/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.NativeEvaluation

/-! # Unambiguous auxiliary pushdown automata for LogCFL -/

register_result "logcfl-unambiguous-auxiliary-pushdown" where
  title := "LogCFL equals unambiguous auxiliary pushdown polynomial time and its complement"
  topic := "space complexity"
  sources := [
    { paper := PavanVinodchandran2026LogCFL, theorem := "Theorem",
      locator := "ECCC TR26-340, §2, pp. 1–3" }
  ]
  theorems := [Cslib.Complexity.LogCFL_eq_UAuxPDA]
  corollaries := [Cslib.Complexity.LogCFL_eq_coUAuxPDA]
  review := .agentReviewed
  reviewNote := "reviewer-neon-6a8b-pr9646 checked both statements against the indexed Section 2 \
    theorem, inspected the model definitions, and traced acceptance and reversed polarity. \
    https://github.com/cslib-community/cslib-frontier/pull/9646#issuecomment-7307186939"
  scope := "For each injective binary encoding, LogCFL uses Sudborough's logarithmic-workspace, \
    polynomial-time AuxPDA characterization. Visited work cells are charged and the stack is \
    uncharged. UAuxPDA counts accepting occurrence traces with a polynomial all-branches \
    halting clock. The complement equality reverses the selected verdict while all other branches \
    reject. Issue #7920 tracks equivalence with logspace reducibility to context-free languages."
