/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Arithmetic.SemanticSetMultilinear

/-! # Semantic set-multilinear normalization and IMM lower bound -/

register_result "semantic-set-multilinear-imm-lower-bound" where
  title := "LST semantic-to-syntactic normalization and set-multilinear lower bound for IMM"
  topic := "algebraic complexity"
  sources := [
    { paper := LimayeSrinivasanTavenas2021,
      theorem := "§1 Semantic set-multilinear definition and §5 Lemma 15",
      locator := "ECCC TR21-081 Revision 1 (2021-07-06, SHA-256 1ce30a3a), §1 (pp. 1–2, fn. 1) \
        and §5 Lemma 15 (pp. 11–12)" }
  ]
  theorems := [
    Cslib.Circuits.Arithmetic.SPFormula.IsSemSetMultilinear.exists_isSetMultilinear,
    Cslib.Circuits.Arithmetic.SPFormula.IsSemSetMultilinear.two_rpow_le_nodeCount_of_imm,
    Cslib.Circuits.Arithmetic.SPCircuit.IsSemSetMultilinear.two_rpow_le_of_imm
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by up-srccheck-batch-a against ECCC \
    TR21-081 Revision 1 PDF (2021-07-06, SHA-256 1ce30a3a, §1 pp. 1–2 and §5 Lemma 15 \
    pp. 11–12); paywalled FOCS 2021 pp. 804–814 unverified; not human review."
  scope := "Over any commutative semiring K, normalizes any semantically set-multilinear \
    unbounded fan-in formula SPFormula.IsSemSetMultilinear to syntactic IsSetMultilinear without \
    increasing nodeCount or productDepth (resolving the implicit normalization step in LST §4 \
    Claim 14 / §5 Claim 16). Over any field K, for 10 d ≤ k, 2 ^ k ≤ n, and 1 ≤ Δ, proves \
    2 ^ (k (d ^ (1 / (2 ^ Δ - 1)) / 20 - 1 / 2)) ≤ F.nodeCount for formulas and ≤ \
    (C.size + N + 1) ^ (2 Δ + 1) for simple circuits (product gates reading distinct wires). \
    Distinct from general constant-depth arithmetic circuits and does not claim the growing-Δ \
    asymptotic Theorem 2 regime."
