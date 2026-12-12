/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.ValiantDepthReduction

/-! # Valiant's Boolean circuit depth reduction to depth-3 formulas -/

register_result "valiant-boolean-circuit-depth-reduction" where
  title := "Valiant's depth reduction from linear-size log-depth fan-in-≤2 Boolean circuits \
    to bounded-bottom-width depth-3 formulas"
  topic := "circuit complexity"
  sources := [
    { paper := Valiant1977,
      theorem := unverified,
      locator := unverified },
    { paper := Jukna2012,
      theorem := "Lemma 1.4 and Lemma 11.1",
      locator := "§1.1 p. 12 (bool-V7.pdf p. 19) and §11.1 pp. 298–299 (bool-V7.pdf pp. \
        305–306)" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.exists_depthThree_valiant_of_fanIn_le_two,
    Cslib.Circuits.Boolean.valiant_depth_reduction_linear_log,
    Cslib.Circuits.Boolean.not_linear_size_log_depth_of_depthThree_lb,
    Cslib.Circuits.Boolean.not_linear_size_log_depth_b2_of_depthThree_lb,
    Cslib.Circuits.Boolean.not_linear_size_log_depth_deMorgan_of_depthThree_lb
  ]
  review := .recorded
  reviewNote := "Awaiting independent non-author PR review against Jukna 2012 (bool-V7.pdf); \
    Valiant 1977 LNCS proceedings PDF remains unverified; not human review."
  scope := "Applies Valiant's DAG edge-removal lemma (Cslib.IsGrading.exists_sdiff) to any \
    fan-in-≤2 Boolean circuit over an arbitrary signature σ (covering both the full binary basis \
    B₂ = fullSignature 2 Bool and the De Morgan basis Boolean.signature). Proves the finite \
    depth-3 OR∘AND∘OR alternating-formula reduction (exists_depthThree_valiant_of_fanIn_le_two), \
    the asymptotic O(n)-size O(log n)-depth reduction to AltFormula n 3 of bottom clause width \
    ≤ ⌊n^ε⌋₊ and size ≤ 2^(K n / (Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1)) \
    (valiant_depth_reduction_linear_log), and the contrapositive transfer criteria ruling out \
    simultaneous linear-size log-depth circuits from depth-3 lower bounds. Applies to \
    SIZE-DEPTH(O(n), O(log n)) circuits; unrestricted-depth superlinear B₂ lower bounds and the \
    real-sum top-gate refinement of Jukna §11.1 are outside the scope of these theorems."
