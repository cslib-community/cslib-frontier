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
# Result registry entries for Micciancio–Peikert (`MP12`) Gram–Schmidt bounds and trapdoor sampling
-/

register_result "mp12-gadget-gram-schmidt-and-trapdoor-sampling" where
  title := "Micciancio–Peikert gadget Gram–Schmidt orthogonalization, full-basis norm bound, and \
    unified trapdoor preimage sampling"
  topic := "cryptography"
  sources := [
    { paper := MicciancioPeikert2012, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.LWE.Trapdoor.norm_gramSchmidt_gadgetBasisColsRev,
    Cslib.Crypto.LWE.Trapdoor.norm_gramSchmidt_mpFullBasis_le,
    Cslib.Crypto.LWE.Trapdoor.mp12SamplePreIdeal_closeTo_cosetGaussian_of_entry_bound,
    Cslib.Crypto.LWE.Trapdoor.MP12Trapdoor.unified_soundness
  ]
  corollaries := [
    Cslib.Crypto.LWE.Trapdoor.gramSchmidt_scalarBasisColsRev,
    Cslib.Crypto.LWE.Trapdoor.norm_gramSchmidt_scalarBasisCols_zero_of_two_le,
    Cslib.Crypto.LWE.Trapdoor.norm_gramSchmidt_mpFullBasis_le_of_entry_bound,
    Cslib.Crypto.LWE.Trapdoor.norm_gramSchmidt_gpvMPFullBasis_le,
    Cslib.Crypto.LWE.Trapdoor.isHTagTrapdoor_extendMatrixCols,
    Cslib.Crypto.LWE.Trapdoor.trapdoorSpectralNorm_extendTrapdoor,
    Cslib.Crypto.LWE.Trapdoor.isHTagTrapdoor_frdTaggedMatrix,
    Cslib.Crypto.LWE.Trapdoor.mp12SamplePreIdeal_syndrome_eq,
    Cslib.Crypto.LWE.Trapdoor.gpvMPTrapdoorIdeal_publicMatrix_closeTo_uniform,
    Cslib.Crypto.LWE.Trapdoor.gpvMPTrapdoorIdeal_samplePre_closeTo_cosetGaussian_of_smoothing
  ]
  review := .recorded
  scope := "Model and randomness: information-theoretic and statistical lattice-trapdoor analysis \
    over ZMod (2 ^ w) with uniform public matrix Abar and centered-binomial trapdoor R in genTrap \
    (ProbComp/PMF); preimage closeness is stated in CloseTo and pure ℝ≥0 advantage bounds with no \
    computationally bounded adversary required. Object proved: (1) exact Gram–Schmidt \
    orthogonalization gramSchmidt ℝ (scalarBasisColsRev w) k = 2 • e_{Fin.rev k} and uniform norm \
    2 on the reverse-ordered block-diagonal gadget basis gadgetBasisColsRev n w (together with a \
    sharpness theorem showing forward column order has ‖b*₀‖ = √5 for w ≥ 2); (2) exact spectral-\
    norm and entrywise Gram–Schmidt upper bounds ‖b*ᵢ‖ ≤ 2 * √(1 + s₁(R)²) and \
    2 * √(1 + mbar * n * w * η_R²) on mpFullBasis (and ≤ √5 * √(1 + s₁(R)²) on SamplePre.lean's \
    forward-ordered gpvMPFullBasis); (3) zero-row trapdoor extension with exact spectral-norm \
    preservation and FRD tag switching via frdMatrix_sub_isUnit; (4) unified trapdoor preimage \
    sampling closeness and DualRegev.GPVTrapdoor soundness (MP12Trapdoor.unified_soundness) \
    eliminating the unproved Gram–Schmidt norm hypothesis purely in terms of \
    (n, mbar, w, η_R, bound, N, ε). Quantifiers and parameters: arbitrary natural dimensions \
    n, mbar, w with power-of-two modulus q = 2 ^ w, centered-binomial parameter 1 ≤ η_R, \
    truncation bound max 1 (n * w * η_R) ≤ bound, positive quantization precision N, smoothing \
    parameter 0 < ε < 1, and width s exceeding the explicit Lemma 5.3 factor times η_ε(ℤ). \
    Assumptions: unconditional (no LWE or SIS hardness premise); regularity and sampling \
    closeness are statistical. Deviations from paper: specialized to power-of-two modulus \
    q = 2 ^ w and centered-binomial R rather than arbitrary modulus q and general subgaussian R; \
    preimage sampling uses SamplePre.lean's idealized noncomputable SampleD and quantized table \
    rather than the MP12 convolution/perturbation PPT sampler; internal theorem locators remain \
    unverified because the full PDF was not inspected locally (per manual/sources.md)."
