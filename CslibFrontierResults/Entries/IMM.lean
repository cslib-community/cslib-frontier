/-
Copyright (c) 2026 Joonion Bae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joonion Bae
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.WordRAM.IMM

/-! # Influence Maximization via Martingales on the randomized word RAM -/

register_result "imm-word-ram" where
  title := "Approximation and expected running time of IMM under the triggering model"
  topic := "algorithmic game theory"
  sources := [
    { paper := TangShiXiao2015, theorem := "Theorem 4",
      locator := "SIGMOD 2015, §3.4, p. 1545, Algorithms 1–3 and §2.2, pp. 1540–1541" }
  ]
  theorems := [Cslib.Algorithms.WordRAM.immRun_spec]
  review := .agentReviewed
  reviewNote := "Non-author Codex agent /root/m7_source_check compared immRun_spec and its \
    definitions with the SIGMOD 2015 proceedings, §§2.2–2.3, Algorithms 1–3, equations \
    (5), (6), (9) and Theorem 4. The review accepted the input encoding and sampling \
    operations described here."
  scope := "For any triggering model on n ≥ 2 vertices and m edges, 1 ≤ k ≤ n, \
    0 < ε ≤ 1 and ℓ ≥ 0, the same program returns exactly k seeds, achieves a \
    (1 − 1/e − ε) approximation with probability at least 1 − n^(−ℓ), and takes at most \
    256 · 66050 (n + m)(k + ℓ) ln(n)/ε² instructions in expectation through the first halt. \
    The word width must cover immWordBound, including bias addresses potentially exponential \
    in the maximum in-degree. A uniform root draw and an indexed Bernoulli trial at an exact \
    conditional bias each cost one instruction. Four floor-preserving ratios encode the \
    parameters. The program builds the thresholds. Graph and bias preprocessing, parameter \
    conversion, fair-bit simulation and external decoding are outside the clock."
