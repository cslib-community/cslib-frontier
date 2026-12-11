/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.QMA.StrongAmplification

/-!
# Collected results: Marriott–Watrous witness-preserving strong error reduction for `QMA`
-/

register_result "marriott-watrous-qma-strong-amplification" where
  title := "Marriott–Watrous witness-preserving strong error reduction for QMA(2/3, 1/3)"
  topic := "quantum complexity"
  sources := [
    { paper := MarriottWatrous2005,
      theorem := "Theorem 3.3 (at standard gap (2/3, 1/3))",
      locator := "arXiv:cs/0506068v1, Section 3 (Strong Error Reduction), Theorem 3.3, pp. 9–13" },
    { paper := Watrous2008,
      theorem := "Theorem 10 (at standard gap (2/3, 1/3))",
      locator := "arXiv:0804.3401v1, Section V.3 (Error reduction for QMA), pp. 21–23 \
        (Theorem 10, p. 23)" }
  ]
  theorems := [
    Cslib.Complexity.exists_strongAmplify_of_isQMAVerifier,
    Cslib.Quantum.UniformVerifierFamily.acceptProb_strongAmplify_le,
    Cslib.Quantum.UniformVerifierFamily.exists_one_sub_le_acceptProb_strongAmplify
  ]
  review := .agentReviewed
  reviewNote := "Checked 2026-12-11 at commit 0d67ba64b3 by reviewer-t1-1c-shard4 (agent review, \
    not human review) against MarriottWatrous2005 (https://arxiv.org/pdf/cs/0506068v1, \
    SHA-256 8c41b42e, §3 Thm. 3.3 pp. 9–13) and Watrous2008 (https://arxiv.org/pdf/0804.3401v1, \
    SHA-256 a60cd890, §V.3 pp. 21–23, Thm. 10 p. 23) and Lean declarations \
    exists_strongAmplify_of_isQMAVerifier, acceptProb_strongAmplify_le, and \
    exists_one_sub_le_acceptProb_strongAmplify (after removing @[simp]/rfl lemma \
    witnessLength_strongAmplify). Confirmed faithful specialization to the standard (2/3, 1/3) \
    QMA gap; general inverse-polynomial gap remains open in #2876. Computational Complexity 2005 \
    journal pagination was not inspected directly."
  scope := "UniformVerifierFamily over the self-inverse gate basis {H, NOT, CNOT, Toffoli} on \
    arbitrary PromiseProblem α with encoding enc : α ↪ List Bool. Constructs the alternating \
    coherent measurement amplifier UniformVerifierFamily.strongAmplify preserving the exact \
    witness length V.witnessLength (zero extra witness qubits), achieving soundness ≤ (8 / 9) ^ \
    r(n) * ‖ψ‖² on every witness and completeness ≥ 1 - (8 / 9) ^ r(n) on an optimal unit witness \
    of the same length, and hence (1 - 2 ^ (-q(n)), 2 ^ (-q(n))) for any polynomial q : Polynomial \
    ℕ. Scope restriction relative to MarriottWatrous2005 Theorem 3.3 and Watrous2008 Theorem 10: \
    formalized at the standard QMA gap (2 / 3, 1 / 3); strong error reduction from an arbitrary \
    inverse-polynomial gap a(n) - b(n) ≥ 1 / poly(n) is not formalized here and remains open."
