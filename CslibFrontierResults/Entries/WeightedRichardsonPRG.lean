/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Richardson

/-!
# Collected results: layered Richardson iteration
-/

register_result "richardson-layered-branching-contraction" where
  title := "Layered Richardson iteration contraction and cut-expansion for branching programs"
  topic := "matrix analysis"
  sources := [
    { paper := CohenDoronRenardSberloTaShma2021,
      theorem := "Lemma 10, Claim 11, Claim 12, and Equations (7)–(8)",
      locator := "CCC 2021 (LIPIcs 200), Section 3, pp. 22:9–22:11" },
    { paper := PyneVadhan2021,
      theorem := "Lemma 7",
      locator := "CCC 2021 (LIPIcs 200), Section 3, p. 33:7" }
  ]
  theorems := [
    Matrix.sum_abs_inv_one_sub_sub_richardson_le,
    Matrix.sum_abs_intervalProd_sub_richardson_le,
    Matrix.richardsonRight_layered_zero_last_eq_sum
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit by reviewer-t1-1c-shard5 on 2026-12-11 at \
    commit 6234d7e3c2 (not human review). Checked all three theorems and opened richardsonRight \
    and richardsonLeft against CohenDoronRenardSberloTaShma2021 CCC 2021 LIPIcs Vol. 200 (\
    https://drops.dagstuhl.de/storage/00lipics/lipics-vol200-ccc2021/LIPIcs.CCC.2021.22/LIPIcs.CCC.2021.22.pdf, \
    SHA-256 6b91852c, §3 Lemma 10, Claims 11–12, Eqs. (7)–(8), pp. 22:9–22:11) and \
    PyneVadhan2021 CCC 2021 LIPIcs Vol. 200 (\
    https://drops.dagstuhl.de/storage/00lipics/lipics-vol200-ccc2021/LIPIcs.CCC.2021.33/LIPIcs.CCC.2021.33.pdf, \
    SHA-256 3fe1ac14, §3 Lemma 7, p. 33:7)."
  scope := "Proves row-ℓ₁ contraction for right/left Richardson iteration on nilpotent-step \
    matrices (1 - N)⁻¹ and layered block-upper-triangular branching-program \
    transition matrices, plus the explicit alternating cut-tuple expansion of the (0, L) block \
    (richardsonRight_layered_zero_last_eq_sum). Pure linear-algebraic and combinatorial \
    matrix identities with no space-complexity claims."
