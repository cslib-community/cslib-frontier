/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.Lattice.LLL

/-!
# Result registry entries for LLL lattice reduction approximation bounds
-/

register_result "lll-lattice-reduction-approximations" where
  title := "LLL basis reduction approximation bounds for SVP, HSVP, SMP, SIVP, and orthogonality \
    defect"
  topic := "cryptography"
  sources := [
    { paper := LenstraLenstraLovasz1982, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.LLL.svp_isSolution_lll,
    Cslib.Crypto.LLL.hsvp_isSolution_lll,
    Cslib.Crypto.LLL.sivp_isSolution_lll
  ]
  corollaries := [
    Cslib.Crypto.LLL.norm_sq_le_pow_mul_gramSchmidt,
    Cslib.Crypto.LLL.prod_norm_le_two_rpow_mul_covolume,
    Cslib.Crypto.LLL.norm_zero_le_two_rpow_mul_prod_gramSchmidt_rpow,
    Cslib.Crypto.LLL.norm_le_sqrt_two_pow_mul_successiveMinimum,
    Cslib.Crypto.LLL.smp_isSolution_lll,
    Cslib.Crypto.LLL.svp_isSolution_lllWith,
    Cslib.Crypto.LLL.hsvp_isSolution_lllWith,
    Cslib.Crypto.LLL.sivp_isSolution_lllWith
  ]
  review := .recorded
  scope := "Model and algorithm: deterministic basis reduction via Algorithms.LatticeReduction.lll \
    (canonical δ = 3/4) and lllWith (arbitrary Lovász parameter δ ∈ (1/4, 1)), with no adversary \
    or randomness. Object proved: individual vector-to-Gram–Schmidt bounds \
    ‖bᵢ‖² ≤ (4 / (4δ - 1))ⁱ ‖b*ᵢ‖², orthogonality-defect bound \
    ∏ᵢ ‖bᵢ‖ ≤ 2^{n(n-1)/4} · covolume(L), Hermite-factor bound \
    ‖b₀‖ ≤ 2^{(n-1)/4} · (∏ᵢ ‖b*ᵢ‖)^{1/n}, full successive-minima bound \
    ‖b_j‖ ≤ 2^{(n-1)/2} · λ_{j+1}(L) for every j : Fin n, and direct solution certificates for \
    SVP.IsSolution, HSVP.IsSolution, SMP.IsSolution, and SIVP.IsSolution on the output of lll and \
    lllWith. Quantifiers and parameters: structural Gram–Schmidt and vector-family bounds hold \
    over arbitrary real inner product spaces with rank n (with n ≥ 1 where 0 : Fin n or 1/n \
    appears); svp_isSolution_lll and svp_isSolution_lllWith quantify over arbitrary rectangular \
    integer bases B : Vector (Vector ℤ m) (n + 1) whose rows are ℝ-linearly independent, \
    hsvp_isSolution_lll and hsvp_isSolution_lllWith quantify over full-rank square \
    (n + 1) × (n + 1) integer bases, and smp_isSolution_* and sivp_isSolution_* quantify over \
    full-rank square n × n integer bases. \
    Assumptions: no cryptographic or complexity assumptions; only ℝ-linear independence of the \
    input integer basis rows and 1/4 < δ < 1. Deviations from paper: uses real EuclideanSpace and \
    Mathlib Gram–Schmidt / ZLattice.{minimum,successiveMinimum,covolume}; polynomial-time running \
    time of lll is formalized separately in Algorithms.LatticeReduction.LLLPolyTime rather than \
    restated here; internal theorem/proposition locators are left unverified pending a full check \
    of Proposition (1.12) alongside the existing manual/sources.md inspection of §1."
