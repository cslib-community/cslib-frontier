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
    { paper := Jukna2012,
      theorem := "Section 1.1 Lemma 1.4 (Valiant 1977 DAG edge-removal depth reduction) and \
        Section 11.1 Lemma 11.1 (Valiant 1983 depth-3 reduction from NC¹_lin, OR-top-gate Σ₃ \
        formula form)",
      locator := "bool-V7.pdf (SHA-256 c8eef126), §1.1 Lemma 1.4 printed p. 12 (PDF p. 19) \
        and §11.1 Lemma 11.1 printed pp. 298–299 (PDF pp. 305–306)" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.exists_depthThree_valiant_of_fanIn_le_two,
    Cslib.Circuits.Boolean.valiant_depth_reduction_linear_log,
    Cslib.Circuits.Boolean.not_linear_size_log_depth_of_depthThree_lb,
    Cslib.Circuits.Boolean.not_linear_size_log_depth_b2_of_depthThree_lb,
    Cslib.Circuits.Boolean.not_linear_size_log_depth_deMorgan_of_depthThree_lb
  ]
  review := .agentReviewed
  reviewNote := "Agent source and faithfulness audit by reviewer-t1-1c-wave2b on 2026-12-11 at \
    commit 8af21ca6d5a (not human review). Checked all 5 theorems in ValiantDepthReduction.lean \
    against Jukna2012 author draft bool-V7.pdf \
    (https://web.vu.lt/mif/s.jukna/boolean/bool-V7.pdf, 587 pp., SHA-256 c8eef126): §1.1 \
    Lemma 1.4 printed p. 12 (PDF p. 19) and §11.1 Lemma 11.1 printed pp. 298–299 (PDF \
    pp. 305–306). Moved paywalled historical original Valiant1977 to scope."
  scope := "Applies Valiant's DAG edge-removal lemma (Cslib.IsGrading.exists_sdiff; Jukna2012 \
    Lemma 1.4 counts path vertices d = 2^k, corresponding to Lean edge-depth C.depth < 2^k) to \
    any fan-in-≤2 Boolean circuit over an arbitrary signature σ (covering both the full binary \
    basis B₂ = fullSignature 2 Bool and the De Morgan basis Boolean.signature). Proves the \
    finite depth-3 OR∘AND∘OR alternating-formula reduction \
    (exists_depthThree_valiant_of_fanIn_le_two), the asymptotic O(n)-size O(log n)-depth \
    reduction to AltFormula n 3 of bottom clause width ≤ ⌊n^ε⌋₊ and size \
    ≤ 2^(K n / (Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1)) (valiant_depth_reduction_linear_log), \
    and the contrapositive transfer criteria ruling out simultaneous linear-size log-depth \
    circuits from depth-3 lower bounds. Applies to SIZE-DEPTH(O(n), O(log n)) circuits; \
    unrestricted-depth superlinear B₂ lower bounds and the real-sum top-gate refinement of \
    Jukna §11.1 are outside the scope of these theorems. Historical credits (paywalled): \
    Valiant (1977, MFCS / LNCS 53) and Valiant (1983, cited by Jukna Lemma 11.1)."
