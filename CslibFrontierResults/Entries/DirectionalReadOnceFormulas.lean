/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.QueryComplexity.AndOrTree.DirectionalGate

/-! # Optimal directional evaluation of binary read-once formulas -/

register_result "directional-read-once-formulas" where
  title := "One directional algorithm attains both query budgets of a binary read-once formula"
  topic := "query complexity"
  sources := [
    { paper := Amano2011Directional, theorem := "Theorem 3.1",
      locator := "CJTCS 2011, Article 3, §3, p. 4 (printed and PDF)" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.PosFormula.exists_directional_optimal,
    Cslib.Circuits.Boolean.PosFormula.directionalBudget_var,
    Cslib.Circuits.Boolean.PosFormula.directionalBudget_and,
    Cslib.Circuits.Boolean.PosFormula.directionalBudget_or
  ]
  corollaries := [
    Cslib.Circuits.Boolean.PosFormula.DirectionalStrategy.computes
  ]
  review := .agentReviewed
  reviewNote := "Agent directional-registry-source checked Amano, CJTCS 2011, Article 3, §3, \
    Theorem 3.1 (p. 4) and Lemma 3.2 and equation (3.1) (p. 5), at commit \
    76b68c57440870fd546408203034880935be5cd8, against the audited landing \
    927fb0960199e6e28f4090ebfb330ab0b7a49698. \
    See https://github.com/cslib-community/cslib-frontier/pull/26267#issuecomment-8307796330. \
    Saks–Wigderson is historical credit only."
  scope := "Variable leaves, binary AND/OR gates, and no repeated variable. A gate uses the same \
    two fixed child strategies in either order; the compilation samples the child trees and \
    order coin independently and short-circuits. For each output bit, the ordinary expected \
    number of queries is maximized over assignments with that output. One zero-error strategy \
    attains both recursive budgets, and each directional competitor has a lower-bound witness \
    for each output. Competitors do not include arbitrary correlated mixtures of deterministic \
    directional trees or order-dependent child strategies. No unbounded-fan-in, \
    unrestricted-optimality, or NAND transport claim."
