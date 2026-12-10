/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Richardson
import CslibFrontier.Crypto.Primitives.PRG.WeightedRichardson

/-!
# Collected results: layered Richardson iteration and algebraic Richardson–INW WPRGs
-/

register_result "richardson-layered-branching-contraction" where
  title := "Layered Richardson iteration contraction and cut-expansion for branching programs"
  topic := "matrix analysis"
  sources := [
    { paper := CohenDoronRenardSberloTaShma2021,
      theorem := "Lemma 10, Claim 11, Claim 12, and Equations (7)-(8)",
      locator := "CCC 2021 (LIPIcs 200), Section 3, pp. 22:9-22:11" },
    { paper := PyneVadhan2021,
      theorem := "Lemma 7",
      locator := "CCC 2021 (LIPIcs 200), Section 3, p. 33:7" }
  ]
  theorems := [
    Matrix.sum_abs_inv_one_sub_sub_richardson_le,
    Matrix.sum_abs_intervalProd_sub_richardson_le,
    Matrix.richardsonRight_layered_zero_last_eq_sum
  ]
  review := .recorded
  scope := "Proves row-ℓ₁ contraction for right/left Richardson iteration on nilpotent-step \
    matrices (1 - N)⁻¹ and layered block-upper-triangular branching-program \
    transition matrices, plus the explicit alternating cut-tuple expansion of the (0, L) block \
    (richardsonRight_layered_zero_last_eq_sum). Pure linear-algebraic and combinatorial \
    matrix identities with no space-complexity claims."

register_result "cdrst-richardson-inw-wprg-error-reduction" where
  title := "Algebraic step: Richardson–INW PRG-to-WPRG error reduction and Nisan–Richardson WPRG"
  topic := "pseudorandomness and derandomization"
  sources := [
    { paper := CohenDoronRenardSberloTaShma2021,
      theorem := "Algebraic/non-uniform core of Theorem 2, Lemma 13, Corollary 15, \
        and Corollary 16",
      locator := "CCC 2021 (LIPIcs 200), Section 1.5 p. 22:4 and Section 4 pp. 22:11-22:13" }
  ]
  theorems := [
    Cslib.Crypto.PRG.exists_richardsonINW_error_reduction,
    Cslib.Crypto.PRG.exists_nisanRichardson_wprg
  ]
  review := .recorded
  scope := "Algebraic / finite-function weighted pseudorandom generator (WPRG) construction \
    against read-once branching programs with explicit seed-cardinality and ℓ¹-weight bounds, \
    building on the WPRG paradigm of Braverman–Cohen–Garg (2020), Chattopadhyay–Liao (2020), \
    Pyne–Vadhan (2021), and Hoza (2021, 2022). Converts any base ROBP PRG into an ε-WPRG via \
    Richardson iteration derandomized with INW (exists_richardsonINW_error_reduction) and \
    instantiates it with Nisan's PRG (exists_nisanRichardson_wprg). No Turing-machine or \
    uniform logspace-computability bound is formalized."
