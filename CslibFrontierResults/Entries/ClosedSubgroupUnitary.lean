/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.LinearAlgebra.Matrix.ClosedSubgroup.LieAlgebra
import CslibFrontier.Foundations.LinearAlgebra.Matrix.ClosedSubgroup

/-!
# Collected results: Lie algebra closure and Cartan's closed-subgroup theorem in U(n)
-/

register_result "unitary-closed-subgroup-lie-algebra" where
  title := "The Lie algebra of a closed subgroup of U(n) is a real Lie subalgebra of u(n)"
  topic := "matrix analysis"
  sources := [
    { paper := Hall2000,
      theorem := "Chapter 3, Section 6, Proposition 3.15 and Theorem 3.16",
      locator := "arXiv:math-ph/0005032v1, Chapter 3, Section 6, printed pp. 40–41 \
        (PDF pp. 46–47)" }
  ]
  theorems := [
    Cslib.Matrix.ClosedSubgroup.conj_mem_lieAlgebra,
    Cslib.Matrix.ClosedSubgroup.commutator_mem_lieAlgebra
  ]
  corollaries := [
    Cslib.Matrix.ClosedSubgroup.lieAlgebra_le_skewHermitian,
    Cslib.Matrix.ClosedSubgroup.exp_mem_unitaryGroup_of_skewHermitian
  ]
  review := .agentReviewed
  reviewNote := "Checked 2026-12-11 at commit 0d67ba64b3 by reviewer-t1-1c-shard4 (agent review, \
    not human review) against Hall2000 primary PDF arXiv:math-ph/0005032v1 \
    (https://arxiv.org/pdf/math-ph/0005032v1, SHA-256 2be9f80e, Ch. 3 §6 Prop. 3.15 printed \
    p. 40 & Thm. 3.16 printed pp. 40–41 / PDF pp. 46–47) and Lean declarations lieAlgebra, \
    conj_mem_lieAlgebra, commutator_mem_lieAlgebra, lieAlgebra_le_skewHermitian, and \
    exp_mem_unitaryGroup_of_skewHermitian. Confirmed faithful specialization from GL(n, ℂ) to \
    U(n). Hall (2015) and von Neumann (1929) are paywalled and were not inspected directly."
  scope := "For any closed subgroup G of the finite-dimensional unitary group U(n) = \
    Matrix.unitaryGroup n ℂ, defines lieAlgebra G hG as a real submodule of skew-Hermitian \
    matrices (using Matrix.tendsto_lieTrotter for additive closure) and proves adjoint \
    invariance (conj_mem_lieAlgebra) and Lie-bracket closure (commutator_mem_lieAlgebra). \
    Also corresponds to Hall (2015, paywalled) and von Neumann (1929, paywalled), specialized \
    here from general matrix Lie groups in GL(n, ℂ) to closed subgroups of U(n)."

register_result "cartan-closed-subgroup-unitary" where
  title := "Cartan–von Neumann closed-subgroup theorem for closed subgroups of U(n)"
  topic := "matrix analysis"
  sources := [
    { paper := Hall2000,
      theorem := "Theorem 3.23",
      locator := "arXiv:math-ph/0005032v1, Chapter 3, Section 7, printed pp. 44-45" }
  ]
  theorems := [
    Cslib.Matrix.ClosedSubgroup.exp_lieAlgebra_mem_nhds_one,
    Cslib.Matrix.ClosedSubgroup.identityComponent_isOpen,
    Cslib.Matrix.ClosedSubgroup.finite_quotient_identityComponent
  ]
  corollaries := [
    Cslib.Matrix.ClosedSubgroup.exists_nhds_unitary_eq_exp_mul_exp,
    Cslib.Matrix.ClosedSubgroup.identityComponent_isClosed
  ]
  review := .recorded
  scope := "For any closed subgroup G of U(n), proves that the exponential image of its Lie \
    algebra contains a neighborhood of 1 in G (exp_lieAlgebra_mem_nhds_one), that the \
    exponential-generated subgroup G₀ = identityComponent G hG is open and closed in G \
    (identityComponent_isOpen, identityComponent_isClosed), and that \
    G / G₀ is finite (finite_quotient_identityComponent) by compactness of U(n). \
    Connectedness of G₀ (equality with connectedComponent 1) is not proved here. Also \
    corresponds to Hall (2015) and von Neumann (1929) (both paywalled), specialized to closed \
    subgroups of U(n) rather than general closed subgroups of GL(n, ℂ) or abstract Lie groups."
