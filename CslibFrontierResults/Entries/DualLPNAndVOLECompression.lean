/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.DualLPN.PrimalToDual
import CslibFrontier.Crypto.Protocols.VOLE.Compression

/-!
# Collected results: regular primal-to-dual LPN reduction and linear VOLE compression
-/

register_result "regular-primal-to-dual-lpn-reduction" where
  title := "Exact 1:1 finite-ring and uniform strict-PPT word-level primal-to-dual regular-noise \
    LPN reduction"
  topic := "cryptography"
  original := true
  sources := [
    { paper := BoyleCouteauGilboaIshaiKohlScholl2019,
      theorem := "Definitions 6 and 7, Remarks 8 and 9 (primal-to-dual regular-noise LPN \
        reduction)",
      locator := "CRYPTO 2019 full version (HAL hal-03373123v1), §3.3, pp. 15–16" }
  ]
  theorems := [
    Cslib.Crypto.advantage_dualLPN_eq_primal_pmf,
    Cslib.Crypto.advantage_dualLPN_eq_primal,
    Cslib.Crypto.advantage_dualLPNWordOfPrimal_eq,
    Cslib.Crypto.exists_indistinguishableWithin_dualLPN_of_primal,
    Cslib.Crypto.PrimalRegularCode.PrimalLPN.dualLPN
  ]
  corollaries := [
    Cslib.Crypto.isPPT_dualLPNWordOfPrimalDistinguisher,
    Cslib.Crypto.exists_withinDistinguisherControl_dualLPNWordOfPrimal
  ]
  review := .recorded
  reviewNote := "Recorded from CslibFrontier/Crypto/Computational/DualLPN/PrimalToDual.lean \
    (#18118) and manual/sources.md#boylecouteaugilboaishaikohlscholl2019 (HAL hal-03373123v1 \
    §3.3 pp. 15–16 inspected on 2026-12-09 and 2026-12-12); kept at .recorded pending an \
    independent non-author statement review of PrimalToDual.lean."
  scope := "Generic finite-ring layer: for any finite commutative ring F, matrices H : Matrix \
    (Fin m) (Fin N) F and A : Matrix (Fin N) (Fin k) F with H * A = 0 and surjective H.mulVec, \
    and any noise law eLaw (or ProbComp sampler eDist), advantage_dualLPN_eq_primal_pmf and \
    advantage_dualLPN_eq_primal prove an exact 1:1 distinguishing-advantage identity via \
    dualLPNOfPrimalDistinguisher. Word-level regular-noise layer over 𝔽₂: for any \
    PrimalRegularCode P with efficient underlying RegularCode (P.toRegularCode.IsEfficient) and \
    polynomially bounded block length 2 ^ P.blockDepth n, advantage_dualLPNWordOfPrimal_eq proves \
    exact 1:1 advantage equality for the certified uniform strict-PPT distinguisher \
    dualLPNWordOfPrimalDistinguisher (isPPT_dualLPNWordOfPrimalDistinguisher), \
    exists_indistinguishableWithin_dualLPN_of_primal gives adversary-independent finite-control \
    transfer, and PrimalRegularCode.PrimalLPN.dualLPN reduces RegularCode.DualLPN to \
    PrimalRegularCode.PrimalLPN. Deviations from Definition 6 of HAL hal-03373123v1 (§3.3, p. 15): \
    fixed public generator and parity-check code family rather than sampling A ← C, regular \
    weight-t binary noise with power-of-two block length 2 ^ blockDepth n (Remark 9, p. 16), and \
    uniform strict-PPT distinguishers without advice."

register_result "vole-linear-compression-and-slicing" where
  title := "Linear matrix compression, regular block packing, binary-subfield lifting, and \
    shared-key slicing independence for VOLE correlations"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.VOLE.VOLECorrelation.Valid.compress,
    Cslib.Crypto.Protocols.VOLE.silentVole_compress_valid,
    Cslib.Crypto.Protocols.VOLE.subfieldCompress_valid,
    Cslib.Crypto.Protocols.VOLE.voleIdealDist_slice_indep,
    Cslib.Crypto.Protocols.VOLE.subfieldVole_slice_indep
  ]
  review := .recorded
  reviewNote := "Recorded from CslibFrontier/Crypto/Protocols/VOLE/Compression.lean (#18118); \
    original algebraic and distributional building blocks motivated by \
    BoyleCouteauGilboaIshaiKohlScholl2019 (§5.1 Fig. 3, HAL hal-03373123v1 pp. 24–25; \
    manual/sources.md#boylecouteaugilboaishaikohlscholl2019) and BoyleCGIKS2019 (CCS 2019, \
    uninspected locally); kept at .recorded pending independent review."
  scope := "Original algebraic and exact-PMF correlation building blocks over arbitrary \
    commutative rings R and characteristic-2 commutative rings F (background: \
    BoyleCouteauGilboaIshaiKohlScholl2019 §5.1 Fig. 3 and BoyleCGIKS2019). \
    VOLECorrelation.Valid.compress proves that left-multiplying (u, v, w) by any public matrix \
    H : Matrix (Fin m) (Fin N) R preserves the VOLE IT-MAC invariant w = u * Δ + v; \
    silentVole_compress_valid applies this to t packed single-point VOLE tables over BitString d; \
    subfieldCompress_valid lifts a binary matrix Hbin over ZMod 2 into any [CharP F 2] ring via \
    ZMod.castHom and proves validity matches matrix compression over F. For any finite nonempty \
    commutative ring F, voleIdealDist_slice_indep and subfieldVole_slice_indep prove exact \
    conditional independence of length-n₁ and length-n₂ shared-Δ slices for full-ring ideal VOLE \
    and binary-u subfield VOLE. Covers exact algebraic validity and ideal-distribution slicing \
    only (computational PCG pseudorandomness is separate)."
