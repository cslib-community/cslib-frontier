/-
Copyright (c) 2026 Alexej Hörner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexej Hörner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.Threshold.EdgeSlicing.ParityTight

/-! # Collected result: depth-two threshold circuits for parity need `Ω(n² / log n)` wires -/

register_result "depth-two-threshold-parity-skip-wire-elimination" where
  title := "Paturi–Saks skip-wire elimination: depth-two parity circuits slice the cube"
  topic := "circuit complexity"
  sources := [
    { paper := ZhouLi2026,
      theorem := "Lemma C.1 (Depth-2 Skip-Wire Elimination)",
      locator := "Appendix C, p. 19 (arXiv:2612.00239v3)" },
    { paper := PaturiSaks1994,
      theorem := "Lemma 1",
      locator := unverified }
  ]
  theorems := [
    Cslib.EdgeSlicing.D2.le_readers,
    Cslib.EdgeSlicing.D2.inputWires_ge
  ]
  review := .recorded
  reviewNote := "Awaiting an independent non-author source check. Checked by the author against \
    ZhouLi2026 Lemma C.1 only; the original PaturiSaks1994 Lemma 1 was not compared; not human \
    review."
  scope := "For a depth-two threshold circuit on N + 1 bits with arbitrary real bottom weights and \
    thresholds, arbitrary real skip wires from the inputs to the output and arbitrary real output \
    weights (Cslib.EdgeSlicing.D2), whose output flips whenever one input bit flips (so it \
    computes parity or its negation), proves N ≤ (20 · Nat.log 3 N + 8) · (2 · r_i) for every \
    input i, where r_i is the number of bottom gates reading i with nonzero weight, and hence \
    (N + 1) · N ≤ 2 · (20 · Nat.log 3 N + 8) · W_in for the number W_in of input wires into the \
    bottom layer. The source states the reduction to edge slicing, r_i ≥ S(N) / 2; combined here \
    with WangZhang2026 Theorem 1.1 (2) for S(N). Gates fire at ≥ threshold."

register_result "depth-two-threshold-parity-wire-count" where
  title := "Depth-two threshold circuits for parity need (N + 1)N / (2(20⌊log₃ N⌋ + 8)) wires"
  topic := "circuit complexity"
  sources := [
    { paper := ZhouLi2026,
      theorem := "Lemma C.1 combined with WangZhang2026 Theorem 1.1 (2)",
      locator := "Appendix C, p. 19 (arXiv:2612.00239v3)" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.WeightedThreshold.mul_le_wireCount_of_computes_parity_of_depth_le_two
  ]
  corollaries := [
    Cslib.Circuits.Boolean.WeightedThreshold.parity_depth_two_wireCount_tight
  ]
  review := .recorded
  reviewNote := "Awaiting an independent non-author source check. No source states this bound \
    with these constants; it is the one-line combination of the two cited results. Not human \
    review."
  scope := "Every c : Circuit WeightedThreshold.signature (N + 1) 1 with c.depth ≤ 2 computing \
    parity (N + 1) has (N + 1) · N ≤ 2 · (20 · Nat.log 3 N + 8) · c.wireCount. Together with \
    the existing Paturi–Saks construction exists_goldenRatio_parity_circuit at depth two \
    (wireCount ≤ 132 (N + 1)²), parity_depth_two_wireCount_tight shows that the minimal wire \
    count of depth-two threshold circuits for parity is n² up to a logarithmic factor. This \
    strengthens le_of_computes_parity_of_depth_le_two (n ≤ 6K² for n · K wires, about n^(3/2) \
    wires)."
