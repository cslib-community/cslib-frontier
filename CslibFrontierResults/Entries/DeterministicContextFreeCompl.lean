/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Automata.DPDA.Compl
import CslibFrontier.Computability.Languages.DeterministicContextFree

/-! # Complementation of deterministic context-free languages -/

register_result "dcfl-closure-under-complementation" where
  title := "Closure of deterministic context-free languages under complementation"
  topic := "automata theory"
  sources := [
    { paper := AutebertBerstelBoasson1997,
      theorem := "Theorem 5.2",
      locator := "§5.2, pp. 111–174 (preprint 1997CFLPDA.pdf, p. 36)" },
    { paper := GinsburgGreibach1966,
      theorem := "Theorem 2.1",
      locator := "p. 630" }
  ]
  theorems := [Cslib.Language.IsDeterministicContextFree.compl]
  corollaries := [
    Cslib.Automata.DPDA.language_compl,
    Cslib.Automata.DPDA.accepts_compl_iff
  ]
  review := .recorded
  reviewNote := "Awaiting independent non-author PR review and direct primary-PDF source check; \
    not human review."
  scope := "Every deterministic context-free language L : Language Symbol over a finite alphabet \
    (recognized by a finite DPDA accepting by final state with full input consumption) has \
    complement Lᶜ in DCFL. The underlying DPDA construction DPDA.compl handles blocked input \
    moves, stack emptying, trailing ε-bursts (including empty-word acceptance), finite-stack \
    ε-cycles, and unbounded-stack ε-loops without finiteness hypotheses on the machine, and \
    preserves finiteness of the control state set (2 * |State| + 3 states) and stack alphabet \
    (|Γ| + 1 symbols). The transition table is noncomputable (classical on M.accept and ε-loop \
    predicates) and asserts language closure rather than an executable decision procedure."
