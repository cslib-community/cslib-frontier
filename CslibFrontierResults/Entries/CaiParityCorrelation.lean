/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.Hastad.ParityCorrelation

/-!
# Collected results: Cai's average-case parity error lower bound for constant-depth circuits
-/

register_result "cai-parity-correlation" where
  title := "Cai: small constant-depth circuits err on nearly half of inputs on parity"
  topic := "circuit complexity"
  sources := [
    { paper := Cai1989, theorem := "Theorem 2.1", locator := "Section 2" }
  ]
  theorems := [Cslib.cai_parity_circuit_error_lower_bound]
  scope := "For every k ≥ 2, there exists α : ℕ → ℝ tending to 1/2 such that for every input \
    width n : ℕ, every Circuit Unbounded.signature n 1 (DAG of NOT and unbounded fan-in AND/OR \
    gates, with nullary AND/OR as constants) of AND/OR depth at most k \
    (C.depthWith Unbounded.andOrCost ≤ k, negations free in depth; hence also every circuit with \
    C.depth ≤ k) and total gate count C.size ≤ exp(n^(1 / (4(k + 1)))) (counting NOT, AND, OR \
    and nullary gates, excluding input wires) disagrees with parity n on strictly more than \
    α n · 2^n inputs. Cai (1989) §2 defines depth and size on alternating formulas with literals \
    at the leaves; every such formula compiles to an Unbounded.signature circuit of at most the \
    same AND/OR depth. Proved in this library from Håstad's switching-lemma correlation estimate \
    (abs_parity_agree_sub_half_le and two_pow_mul_parity_bias_le_size)."
