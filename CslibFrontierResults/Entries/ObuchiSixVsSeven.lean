/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.SixVsSeven

/-! # Obuchi (2026): six AND gates beat seven for a quadratic map -/

register_result "obuchi-six-vs-seven" where
  title := "A quadratic map F₂⁶ → F₂⁵ has multiplicative complexity 6 but needs 7 AND gates in \
    every quadratic circuit"
  topic := "circuit complexity"
  sources := [
    { paper := Obuchi2026SixSeven,
      theorem := "Theorem (MC(Q) = 6 < 7 = qMC(Q))",
      locator := "PROOF.md §1 (statement), §2 (both circuits), §4 (qMC ≥ 7), §5 (MC ≥ 6), \
        repository commit ec22ac162020" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.Zhegalkin.multiplicativeComplexity_sixVsSevenMap,
    Cslib.Circuits.Boolean.Zhegalkin.quadraticMultiplicativeComplexity_sixVsSevenMap
  ]
  scope := "Q is the source's map, with x₁, …, x₆ as inputs 0, …, 5 and q₁, …, q₅ as outputs \
    0, …, 4. multiplicativeComplexity is the least number of conjunction gates in a circuit over \
    {⊕, ∧, 1} computing all five outputs, with fanout, depth and ⊕ gates unrestricted; by \
    le_multiplicativeComplexity_iff this is the least number of AND gates of an XOR–AND circuit \
    whose AND inputs and outputs are affine forms in the inputs and earlier AND gates, the \
    source's circuit model. quadraticMultiplicativeComplexity (in ℕ∞) restricts to circuits in \
    which no AND input reads an AND gate, the source's level-one circuits. The source's remark \
    that the same minimum holds when all intermediate functions have degree at most two (PROOF.md \
    §6) is not formalized. The quadratic lower bound follows the source's Lean development: a \
    stored certificate of 1024 linear functionals checked by the kernel for all 64 × 64 pairs of \
    linear forms, not the hand proof of PROOF.md §4; the dimension count there is replaced by a \
    counting argument. Values are in Bool (⊕, ∧) instead of ZMod 2."
