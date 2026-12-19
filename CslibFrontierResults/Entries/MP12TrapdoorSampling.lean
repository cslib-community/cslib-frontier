/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.LWE.Trapdoor.MP12

/-!
# Result registry entries for Micciancio–Peikert (`MP12`) Gram–Schmidt and trapdoor-extension bounds
-/

register_result "mp12-gadget-gram-schmidt-and-trapdoor-bounds" where
  title := "Micciancio–Peikert gadget Gram–Schmidt orthogonalization, full-basis norm bound, and \
    trapdoor extensions"
  topic := "cryptography"
  sources := [
    { paper := MicciancioPeikert2012, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.LWE.Trapdoor.norm_gramSchmidt_gadgetBasisColsRev,
    Cslib.Crypto.LWE.Trapdoor.norm_gramSchmidt_mpFullBasis_le,
    Cslib.Crypto.LWE.Trapdoor.isHTagTrapdoor_extendMatrixCols,
    Cslib.Crypto.LWE.Trapdoor.isHTagTrapdoor_frdTaggedMatrix
  ]
  corollaries := [
    Cslib.Crypto.LWE.Trapdoor.gramSchmidt_scalarBasisColsRev,
    Cslib.Crypto.LWE.Trapdoor.norm_gramSchmidt_scalarBasisCols_zero_of_two_le,
    Cslib.Crypto.LWE.Trapdoor.trapdoorSpectralNorm_eq_l2OpNorm,
    Cslib.Crypto.LWE.Trapdoor.norm_gramSchmidt_mpFullBasis_le_of_entry_bound,
    Cslib.Crypto.LWE.Trapdoor.norm_gramSchmidt_gpvMPFullBasis_le,
    Cslib.Crypto.LWE.Trapdoor.trapdoorSpectralNorm_extendTrapdoor,
    Cslib.Crypto.LWE.Trapdoor.frdTaggedMatrix_self
  ]
  review := .recorded
  scope := "Model and randomness: deterministic linear-algebraic and lattice-basis analysis over \
    ZMod (2 ^ w) and real Euclidean space (no adversary, no randomness, no cryptographic hardness \
    assumptions). Object proved: (1) exact Gram–Schmidt orthogonalization \
    gramSchmidt ℝ (scalarBasisColsRev w) k = 2 • e_{Fin.rev k} and uniform norm 2 on the \
    reverse-ordered block-diagonal gadget basis gadgetBasisColsRev n w, together with a sharpness \
    theorem showing forward column order has ‖b*₀‖ = √5 for w ≥ 2; (2) spectral-norm bridge to \
    Mathlib's Matrix.Norms.L2Operator and exact full-basis Gram–Schmidt upper bounds \
    ‖b*ᵢ‖ ≤ 2 * √(1 + s₁(R)²) and ≤ 2 * √(1 + mbar * n * w * η_R²) on mpFullBasis (and \
    ≤ √5 * √(1 + s₁(R)²) on SamplePre.lean's forward-ordered gpvMPFullBasis); (3) zero-row \
    trapdoor extension with exact spectral-norm preservation \
    trapdoorSpectralNorm (extendTrapdoor R) = trapdoorSpectralNorm R and FRD tag switching via \
    frdMatrix_sub_isUnit. Quantifiers and parameters: arbitrary natural dimensions n, mbar, w \
    with power-of-two modulus q = 2 ^ w, arbitrary integer matrices R, arbitrary invertible tags \
    H * Hinv = 1, and irreducible degree-n polynomials f over ZMod 2 for FRD tag switching. \
    Assumptions: unconditional (no LWE or SIS premise). Deviations from paper: specialized to \
    power-of-two modulus q = 2 ^ w rather than arbitrary modulus q; Section 5's idealized \
    noncomputable preimage-sampling steps (mp12SamplePreIdeal_*, gpvMPTrapdoorIdeal_*, \
    MP12TrapdoorIdeal.unified_soundness) are intentionally excluded from this cited-result entry \
    as intermediate stand-ins awaiting PPT perturbation sampling (#6861, #1213, #640); internal \
    theorem locators remain unverified because the full PDF was not inspected locally (per \
    manual/sources.md)."
