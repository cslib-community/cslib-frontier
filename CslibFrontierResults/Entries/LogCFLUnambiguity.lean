/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.LogCFL.Unambiguous

/-! # Unambiguous auxiliary pushdown automata for LogCFL -/

register_result "logcfl-unambiguous-auxiliary-pushdown" where
  title := "LogCFL equals unambiguous auxiliary pushdown polynomial time, closed under complement"
  topic := "space complexity"
  sources := [
    { paper := PavanVinodchandran2026, theorem := "Theorem",
      locator := "ECCC TR26-340, §2, pp. 1–3" }
  ]
  theorems := [Cslib.Complexity.LogCFL_eq_UAuxPDA]
  corollaries := [Cslib.Complexity.coUAuxPDA_eq_UAuxPDA, Cslib.Complexity.compl_mem_LogCFL_iff]
  review := .recorded
  reviewNote := "Source theorem and locator copied from the statement check of the equivalent \
    headlines in the superseded #9646 \
    (https://github.com/cslib-community/cslib-frontier/pull/9646#issuecomment-7307186939); \
    not re-checked against these declarations."
  scope := "For each injective binary encoding, LogCFL uses Sudborough's logarithmic-workspace, \
    polynomial-time AuxPDA characterization. Visited work cells are charged and the stack is \
    uncharged. UAuxPDA counts accepting occurrence traces with a polynomial all-branches \
    halting clock. Issue #7920 tracks equivalence with logspace reducibility to context-free \
    languages."
