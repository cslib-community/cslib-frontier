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
      theorem := "Chapter 3, Section 6 Proposition 3.14 and Section 7 Theorem 3.23 and \
        Corollary 3.26",
      locator := "arXiv:math-ph/0005032v1 (31 May 2000), printed p. 40 (PDF p. 46) and \
        printed pp. 44–46 (PDF pp. 50–52)" }
  ]
  theorems := [
    Cslib.Matrix.ClosedSubgroup.exists_openPartialHomeomorph_exp,
    Cslib.Matrix.ClosedSubgroup.exp_lieAlgebra_mem_nhds_one,
    Cslib.Matrix.ClosedSubgroup.identityComponent_eq_connectedComponent,
    Cslib.Matrix.ClosedSubgroup.identityComponent_isOpen,
    Cslib.Matrix.ClosedSubgroup.finite_quotient_identityComponent
  ]
  corollaries := [
    Cslib.Matrix.ClosedSubgroup.exists_nhds_unitary_eq_exp_mul_exp,
    Cslib.Matrix.ClosedSubgroup.identityComponent_isClosed
  ]
  review := .agentReviewed
  reviewNote := "Checked 2026-12-11 at commit eced5af688 by reviewer-t1-1c-wave2a (agent review, \
    not human review) against Hall2000 primary PDF arXiv:math-ph/0005032v1 (SHA-256 2be9f80e, \
    Ch. 3 §6 Prop. 3.14 printed p. 40 / PDF p. 46, §7 Thm. 3.23 printed pp. 44–45 / PDF \
    pp. 50–51, Cor. 3.26 printed pp. 45–46 / PDF pp. 51–52) and Lean declarations \
    exists_openPartialHomeomorph_exp, identityComponent_eq_connectedComponent, \
    identityComponent_isOpen, and finite_quotient_identityComponent; paywalled Hall (2015) and \
    von Neumann (1929) were not inspected."
  scope := "For any closed subgroup G of U(n) = Matrix.unitaryGroup ι ℂ (finite index type ι), \
    exists_openPartialHomeomorph_exp proves Hall2000 Theorem 3.23 (an OpenPartialHomeomorph from \
    an open neighborhood of 0 in lieAlgebra G hG onto an open neighborhood of 1 in G given by \
    NormedSpace.exp, with exp_lieAlgebra_mem_nhds_one as immediate neighborhood corollary). \
    identityComponent_eq_connectedComponent proves that the exponential-generated subgroup \
    G₀ = identityComponent G hG (open, closed, and normal in G) equals the topological \
    connected component connectedComponent (1 : G), yielding Hall2000 Proposition 3.14 and \
    Corollary 3.26 (G₀ = ⊤ when G is connected). finite_quotient_identityComponent deduces \
    finiteness of G ⧸ G₀ from compactness of U(n). Specialized to closed subgroups of U(n) \
    rather than general closed subgroups of GL(n, ℂ) or abstract Lie groups; smooth manifold \
    atlases are not constructed. Paywalled references: Hall (2015) and von Neumann (1929)."
