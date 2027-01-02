/-
Copyright (c) 2026 Anthropic, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.Threshold.CommonSubcube
import CslibFrontier.Computability.Circuit.Boolean.Threshold.ParityGates

/-!
# Collected results: how many threshold gates parity needs

Registers Theorem 1.1 (the gate lower bound for parity in depth `d`) and Theorem 1.2 (a common
subcube for `m` threshold functions) of note 000147 of crypto-notes. The counting circuit, the
remarks on 99% of the inputs and the other corollaries of the note are not formalized here.
-/

register_result "parity-threshold-circuit-gate-lower-bound" where
  title := "Threshold circuits of depth d for parity need more than \
    (d - 1) / 10⁵ · (n / ⌈log n⌉²) ^ (1 / (d - 1)) gates"
  topic := "circuit complexity"
  sources := [
    { paper := AnthropicCryptoNotes2026ParityThreshold,
      theorem := "Theorem 1.1",
      locator := "note 000147 at crypto-notes commit a9d52cd52, PDF p. 2 (§1, Theorem 1.1); \
        proved in §4 on p. 9" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.WeightedThreshold.lt_size_of_computes_parity,
    Cslib.Circuits.Boolean.WeightedThreshold.lt_size_of_computes_parity_of_depth_le
  ]
  scope := "SOURCE: for n ≥ 3 and d ≥ 2, a threshold circuit (real weights, any fan-in) of depth \
    exactly d (gates on a longest path from an input bit to the output) computing the parity of n \
    bits has more than (d - 1) / 10^5 · (n / ⌈log₂ n⌉²)^(1/(d - 1)) gates, the output gate \
    included. LEAN: lt_size_of_computes_parity states this for every circuit of the library over \
    WeightedThreshold.signature (real-weight threshold gates of any arity, ties accepted, size = \
    number of gates, inputs free) with c.depth = d that computes parity n on every input, with \
    the same constant; lt_size_of_computes_parity_of_depth_le assumes c.depth ≤ d and d ≤ c.size \
    instead. DEVIATION: the library's depth counts paths that start at gates without arguments \
    as well as at inputs, while the paper counts only paths from input bits; the proof uses only \
    depth at most d and at least d gates. The library's exact depth implies both; the paper's \
    implies them after the gates that no input reaches are absorbed as constants into the \
    thresholds, a pruning that is not formalized here."

register_result "threshold-functions-common-subcube" where
  title := "Any m threshold functions on n ≥ 10⁵ m k bits are constant on a common subcube of \
    dimension k ≥ log² (32 m)"
  topic := "circuit complexity"
  sources := [
    { paper := AnthropicCryptoNotes2026ParityThreshold,
      theorem := "Theorem 1.2",
      locator := "note 000147 at crypto-notes commit a9d52cd52, PDF p. 2 (§1, Theorem 1.2); \
        proved in §3, pp. 6–8" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.CommonSubcube.exists_constOn_of_isLTF,
    Cslib.Circuits.Boolean.CommonSubcube.exists_refines_constOn_of_isLTF
  ]
  scope := "SOURCE and LEAN: for positive integers m, k with k ≥ log₂²(32 m) and n ≥ 10^5 m k, any \
    m threshold functions on n bits (WeightedThreshold.IsLTF: real weights and threshold, ties \
    accepted) are constant (ImpagliazzoPaturiSaks.ConstOn) on a common subcube of dimension \
    exactly k. exists_refines_constOn_of_isLTF is the same statement inside a given subcube of \
    dimension at least 10^5 m k. DEVIATIONS (as in the Lean accompanying the note): only the \
    thresholds are perturbed, the input is chosen before the candidates, heavy bits are counted \
    instead of ranked, the free bits are a uniformly random k-set of candidates bounded by \
    Hoeffding's exponential moment for sampling without replacement, and the profit is \
    exponentiated (total weight / 2^price) instead of taking logarithms."
