/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.HQC.RMRS.Codec
public import CslibFrontier.Crypto.Primitives.HQC.RMRS.Decoding

/-!
# HQC Concatenated RMRS Parameter Sets (`HQC-128`, `HQC-192`, `HQC-256`)

This module re-exports the concatenated RMRS codec (`RMRS.Codec`) and error-correction/QROM wiring
(`RMRS.Decoding`) and provides concrete `PKEParams` instantiations for the three HQC security levels
(`hqc128Params`, `hqc192Params`, `hqc256Params`) together with their direct (cast-free)
`DecoderCorrects`, `DeltaCorrect`, and semi-classical FO-QROM IND-CCA corollaries.

The outer Reed--Solomon and inner duplicated Reed--Muller dimensions come directly from
`HQCReedSolomonInstance` (`#18421`, [HQC2026], Table 6) and `DuplicatedReedMuller` ([HQC2026],
§3.5.3):
* `HQC-128` (`.hqc1`): `n = 17669, k = 128, ℓ = 5, codeLen = 17664, Δ = 1535, d_min ≥ 5952`.
* `HQC-192` (`.hqc3`): `n = 35851, k = 192, ℓ = 11, codeLen = 35840, Δ = 2719, d_min ≥ 10560`.
* `HQC-256` (`.hqc5`): `n = 57637, k = 256, ℓ = 37, codeLen = 57600, Δ = 4799, d_min ≥ 18880`.

The secret and encryption weights `(ω, ωᵣ, ωₑ)` match the values recorded in
`CslibFrontierTests.Crypto.HQCPKE` (`(67, 76, 76)`, `(101, 114, 114)`, `(132, 150, 150)`;
primary-source table locator not independently verified here); callers wishing to vary the
sampling weights can use the generic builder `rmrsPKEParams`.

## Main definitions

* `Cslib.Crypto.HQC.RMRS.rmrsPKEParams`: generic `PKEParams` builder for any
  `HQCReedSolomonInstance` and weight triple `(ω, ωᵣ, ωₑ)`.
* `Cslib.Crypto.HQC.RMRS.hqc128Params`, `hqc192Params`, `hqc256Params`: concrete `PKEParams`
  records for `HQC-128`, `HQC-192`, and `HQC-256`.

## Main results

* `Cslib.Crypto.HQC.RMRS.decoderCorrects_hqc128`, `.decoderCorrects_hqc192`,
  `.decoderCorrects_hqc256`: direct cast-free `DecoderCorrects` instances for
  `rmrsEncode`/`rmrsDecode`.
* `Cslib.Crypto.HQC.RMRS.hqc128_foQrom_advantage_le_semiclassical`,
  `.hqc192_foQrom_advantage_le_semiclassical`, `.hqc256_foQrom_advantage_le_semiclassical`:
  direct FO-QROM IND-CCA bridge instantiations for the three HQC parameter sets.

## References

* [HQC specification, version 5.1][HQC2026], §3.5.2–§3.5.3, §3.6, §6.2.2 (weight-table locator not
  independently verified in this module).
-/

public section

namespace Cslib.Crypto.HQC.RMRS

open BitString Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.FujisakiOkamoto Cslib.Crypto.Protocols.FujisakiOkamoto.QROM
open scoped NNReal Cslib.Crypto.HQC.FiniteInstances

/-- Generic `PKEParams` builder attaching any valid sparse weight triple `(ω, ωᵣ, ωₑ)` to the
concatenated RMRS dimensions and guaranteed decoding radius of `p : HQCReedSolomonInstance`. -/
@[expose] def rmrsPKEParams (p : HQCReedSolomonInstance) (omega omegaR omegaE : ℕ)
    (hω : omega ≤ ringLen p) (hωR : omegaR ≤ ringLen p) (hωE : omegaE ≤ ringLen p) :
    PKEParams where
  n := ringLen p
  k := messageBits p
  ell := truncationLen p
  omega := omega
  omegaR := omegaR
  omegaE := omegaE
  delta := guaranteedRadius p
  ell_le_n := (truncationLen_lt_ringLen p).le
  omega_le_n := hω
  omegaR_le_n := hωR
  omegaE_le_n := hωE

/-- Concrete `PKEParams` for `HQC-128` (`n = 17669, k = 128, ℓ = 5, codeLen = 17664, Δ = 1535`). -/
@[expose] def hqc128Params : PKEParams :=
  rmrsPKEParams .hqc1 67 76 76 (by decide) (by decide) (by decide)

/-- Concrete `PKEParams` for `HQC-192` (`n = 35851, k = 192, ℓ = 11, codeLen = 35840, Δ = 2719`). -/
@[expose] def hqc192Params : PKEParams :=
  rmrsPKEParams .hqc3 101 114 114 (by decide) (by decide) (by decide)

/-- Concrete `PKEParams` for `HQC-256` (`n = 57637, k = 256, ℓ = 37, codeLen = 57600, Δ = 4799`). -/
@[expose] def hqc256Params : PKEParams :=
  rmrsPKEParams .hqc5 132 150 150 (by decide) (by decide) (by decide)

/-- Direct cast-free `DecoderCorrects` witness for `HQC-128` with `rmrsEncode .hqc1` and
`rmrsDecode .hqc1` up to guaranteed binary weight `1535`. -/
theorem decoderCorrects_hqc128 :
    DecoderCorrects hqc128Params (rmrsEncode .hqc1) (rmrsDecode .hqc1) :=
  fun m e he => rmrsDecode_add_eq_of_weight_le .hqc1 m e he

/-- Direct cast-free `DecoderCorrects` witness for `HQC-192` with `rmrsEncode .hqc3` and
`rmrsDecode .hqc3` up to guaranteed binary weight `2719`. -/
theorem decoderCorrects_hqc192 :
    DecoderCorrects hqc192Params (rmrsEncode .hqc3) (rmrsDecode .hqc3) :=
  fun m e he => rmrsDecode_add_eq_of_weight_le .hqc3 m e he

/-- Direct cast-free `DecoderCorrects` witness for `HQC-256` with `rmrsEncode .hqc5` and
`rmrsDecode .hqc5` up to guaranteed binary weight `4799`. -/
theorem decoderCorrects_hqc256 :
    DecoderCorrects hqc256Params (rmrsEncode .hqc5) (rmrsDecode .hqc5) :=
  fun m e he => rmrsDecode_add_eq_of_weight_le .hqc5 m e he

/-- Direct `HQC-128` FO-QROM IND-CCA bridge step using the real concatenated RMRS codec. -/
theorem hqc128_foQrom_advantage_le_semiclassical {K V W : Type} [Fintype K] [Nonempty K]
    [Fintype V] [Fintype W]
    (step : FOQromResp (PKECoins hqc128Params) K →
      (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary (PKEPublicKey hqc128Params) (PKEMessage hqc128Params)
      (PKECiphertext hqc128Params) V W K) :
    (Game.advantage
      (foQromRealGame (hqcFOScheme hqc128Params (rmrsEncode .hqc1) (rmrsDecode .hqc1) K) step A)
      (foQromIdealGame (hqcFOScheme hqc128Params (rmrsEncode .hqc1) (rmrsDecode .hqc1) K) step A) :
        ℝ) ≤
      4 * (A.queryBound : ℝ) / Real.sqrt ((2 : ℝ) ^ (128 : ℕ)) +
        8 * (A.queryBound : ℝ) * Real.sqrt (pkeFullNoiseFailureProbability hqc128Params) +
        2 * Real.sqrt ((A.queryBound : ℝ) *
          foQromFindProb
            (hqcFOScheme hqc128Params (rmrsEncode .hqc1) (rmrsDecode .hqc1) K) step A) :=
  hqc_foQrom_advantage_le_semiclassical hqc128Params (rmrsEncode .hqc1) (rmrsDecode .hqc1)
    decoderCorrects_hqc128 step A

/-- Direct `HQC-192` FO-QROM IND-CCA bridge step using the real concatenated RMRS codec. -/
theorem hqc192_foQrom_advantage_le_semiclassical {K V W : Type} [Fintype K] [Nonempty K]
    [Fintype V] [Fintype W]
    (step : FOQromResp (PKECoins hqc192Params) K →
      (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary (PKEPublicKey hqc192Params) (PKEMessage hqc192Params)
      (PKECiphertext hqc192Params) V W K) :
    (Game.advantage
      (foQromRealGame (hqcFOScheme hqc192Params (rmrsEncode .hqc3) (rmrsDecode .hqc3) K) step A)
      (foQromIdealGame (hqcFOScheme hqc192Params (rmrsEncode .hqc3) (rmrsDecode .hqc3) K) step A) :
        ℝ) ≤
      4 * (A.queryBound : ℝ) / Real.sqrt ((2 : ℝ) ^ (192 : ℕ)) +
        8 * (A.queryBound : ℝ) * Real.sqrt (pkeFullNoiseFailureProbability hqc192Params) +
        2 * Real.sqrt ((A.queryBound : ℝ) *
          foQromFindProb
            (hqcFOScheme hqc192Params (rmrsEncode .hqc3) (rmrsDecode .hqc3) K) step A) :=
  hqc_foQrom_advantage_le_semiclassical hqc192Params (rmrsEncode .hqc3) (rmrsDecode .hqc3)
    decoderCorrects_hqc192 step A

/-- Direct `HQC-256` FO-QROM IND-CCA bridge step using the real concatenated RMRS codec. -/
theorem hqc256_foQrom_advantage_le_semiclassical {K V W : Type} [Fintype K] [Nonempty K]
    [Fintype V] [Fintype W]
    (step : FOQromResp (PKECoins hqc256Params) K →
      (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary (PKEPublicKey hqc256Params) (PKEMessage hqc256Params)
      (PKECiphertext hqc256Params) V W K) :
    (Game.advantage
      (foQromRealGame (hqcFOScheme hqc256Params (rmrsEncode .hqc5) (rmrsDecode .hqc5) K) step A)
      (foQromIdealGame (hqcFOScheme hqc256Params (rmrsEncode .hqc5) (rmrsDecode .hqc5) K) step A) :
        ℝ) ≤
      4 * (A.queryBound : ℝ) / Real.sqrt ((2 : ℝ) ^ (256 : ℕ)) +
        8 * (A.queryBound : ℝ) * Real.sqrt (pkeFullNoiseFailureProbability hqc256Params) +
        2 * Real.sqrt ((A.queryBound : ℝ) *
          foQromFindProb
            (hqcFOScheme hqc256Params (rmrsEncode .hqc5) (rmrsDecode .hqc5) K) step A) :=
  hqc_foQrom_advantage_le_semiclassical hqc256Params (rmrsEncode .hqc5) (rmrsDecode .hqc5)
    decoderCorrects_hqc256 step A

end Cslib.Crypto.HQC.RMRS
