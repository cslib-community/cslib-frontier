/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Quantum.QAC0Depth2Parity

/-! # Depth-2 `QAC⁰` impossibility for `Parity_n` and `Fanout_n` -/

register_result "qac0-depth2-parity" where
  title := "Depth-2 QAC⁰ circuits cannot cleanly compute Parity_n or Fanout_n"
  topic := "quantum complexity"
  sources := [
    { paper := PadeFennerGrierThierauf2020,
      theorem := "Theorem 4 and Theorem 20 (tightness at n = 3)",
      locator := "arXiv:2005.12169v1, §1 p. 3, §2 Defs. 2–3 and Thm. 4 pp. 4–5, \
        §3.2 Thm. 20 p. 9" },
    { paper := Moore1999,
      theorem := "Proposition 1 (2 ⇔ 3)",
      locator := "arXiv:quant-ph/9903046v3, §3 Prop. 1 and Fig. 3 p. 5" }
  ]
  theorems := [
    Cslib.Quantum.cleanlyComputesParity_iff_fanout,
    Cslib.Quantum.exists_depth2QAC_clean_parity_two,
    Cslib.Quantum.no_depth2QAC_clean_fanout,
    Cslib.Quantum.no_depth2QAC_clean_parity
  ]
  review := .agentReviewed
  reviewNote := "Non-author primary-source check by up-srccheck-batch-a against open-access PDFs \
    arXiv:2005.12169v1 (SHA-256 42c69b81) and arXiv:quant-ph/9903046v3 (SHA-256 fdb630be) \
    (agent review, not human review)."
  scope := "Exact unitary clean computation on finite register sizes n + 1 + a (n non-target \
    input bits, 1 target/control bit, arbitrary finite clean ancillas a : ℕ). Source PFGT \
    indexes total active qubits n_PFGT = n + 1, so Lean's 3 ≤ n corresponds to n_PFGT ≥ 4 \
    and n = 2 corresponds to n_PFGT = 3. Depth-2 QAC⁰ circuits are W₃ · L₂ · W₂ · L₁ · W₁ \
    with arbitrary single-qubit unitaries and two disjoint layers of nonempty multi-qubit CZ \
    gates (C_∅ Z = -I is a global phase absorbed into single-qubit layers). Clean simulation \
    requires exact action C |x, b, 0^a⟩ = |x, b ⊕ Parity(x), 0^a⟩ (resp. Fanout). Lean proves \
    the headline impossibility directly via Moore's equivalence and a 2×2 rank/variational \
    bound rather than PFGT's Entanglement Lemma (Lemma 7); depth ≥ 3 and approximate circuits \
    are out of scope."
