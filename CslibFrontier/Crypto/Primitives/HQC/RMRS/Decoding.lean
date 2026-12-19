/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.HQC.RMRS.Codec
public import CslibFrontier.Crypto.Primitives.HQC.QROMINDCCA
import CslibFrontier.Foundations.Data.Code.Concatenation
import CslibFrontier.Foundations.Data.Code.SystematicCyclic

/-!
# Concatenated RMRS Error-Correction Radius and HQC-PKE/QROM Wiring

This module proves the exact hard-decision error-correction theorems for the concatenated HQC RMRS
codec (`CslibFrontier.Crypto.Primitives.HQC.RMRS.Codec`) and wires `rmrsEncode`/`rmrsDecode`
directly into `HQC.PKE`, `HQC.Correctness`, and `HQC.QROMINDCCA`.

## Mathematical structure

1. **Outer recovery (`outerDecode_encode_of_hammingDist_le`)**: combining
   `HQCReedSolomonInstance.bmForneyDecode_encode` with `SystematicCyclic.encode_systematic`
   recovers the exact outer byte vector `m` whenever at most `p.capacity` (`t₁`) outer bytes
   suffer errors.
2. **Block-threshold concatenated decoding (`rmrsDecode_add_eq_of_badBlocks_le`)**: an inner block
   `i` decodes to the wrong byte only when `32 * μ ≤ weight (blockSlice p e i)` (the contrapositive
   of `Code.drmDecode_add_eq_of_two_mul_weight_lt`). Therefore whenever at most `t₁` inner blocks
   reach weight `≥ 32 * μ`, `rmrsDecode p (rmrsEncode p m + e) = m`.
3. **Guaranteed binary weight radius (`rmrsDecode_add_eq_of_weight_le`)**: by double counting over
   failing blocks, every binary error vector `e` of total Hamming weight at most
   `guaranteedRadius p = (32 * μ) * (t₁ + 1) - 1` (`1535` for HQC-1, `2719` for HQC-3, `4799` for
   HQC-5) triggers at most `t₁` failing inner blocks, so `rmrsDecode p (rmrsEncode p m + e) = m`.
4. **Concatenated minimum distance (`le_minDist_range_rmrsEncode`)**: combining
   `HQCReedSolomonInstance.minDist_range`, `Code.sixtyFour_mul_le_hammingDist_drmEncode`, and
   `Code.le_minDist_image_concat` yields minimum distance at least `(2 t₁ + 1) * (64 μ)`
   (`5952`, `10560`, `18880`).
5. **HQC-PKE, `δ`-correctness, and FO-QROM IND-CCA wiring**: any `PKEParams` whose dimensions
   match `p` and whose decoding radius satisfies `P.delta ≤ guaranteedRadius p` satisfies
   `DecoderCorrects P`, `DeltaCorrect (pkeFullNoiseFailureProbability P)`, and the semi-classical
   FO-QROM IND-CCA bound `hqc_foQrom_advantage_le_semiclassical` with the real RMRS codec.

## Main results

* `Cslib.Crypto.HQC.RMRS.outerDecode_encode_of_hammingDist_le`: outer Reed--Solomon recovery.
* `Cslib.Crypto.HQC.RMRS.rmrsDecode_add_eq_of_badBlocks_le`: block-count concatenated decoding.
* `Cslib.Crypto.HQC.RMRS.rmrsDecode_add_eq_of_weight_le`: exact guaranteed binary weight radius.
* `Cslib.Crypto.HQC.RMRS.le_minDist_range_rmrsEncode`: concatenated minimum distance lower bound.
* `Cslib.Crypto.HQC.RMRS.decoderCorrects_rmrsPke`: `DecoderCorrects` for `HQC.PKE`.
* `Cslib.Crypto.HQC.RMRS.deltaCorrect_rmrsPke_fullNoiseFailureProbability`: `DeltaCorrect` bridge.
* `Cslib.Crypto.HQC.RMRS.rmrs_hqc_foQrom_advantage_le_semiclassical`: real-codec FO-QROM IND-CCA
  bridge step (uncertified query-complexity step, same scope as `HQC.QROMINDCCA`).

## References

* [HQC specification, version 5.1][HQC2026], §3.5.2–§3.5.3, §3.6, §6.2.2.
* [G. D. Forney, *Concatenated Codes*][Forney1966].
-/

public section

namespace Cslib.Crypto.HQC.RMRS

open BitString Code Finset Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.FujisakiOkamoto Cslib.Crypto.Protocols.FujisakiOkamoto.QROM
open scoped NNReal Cslib.Crypto.HQC.FiniteInstances

/-! ### Outer and concatenated decoding correctness -/

/-- Outer Berlekamp--Massey--Forney decoding followed by systematic extraction recovers every
message byte vector within Hamming distance `p.capacity` (`t₁`) of its Reed--Solomon codeword. -/
theorem outerDecode_encode_of_hammingDist_le (p : HQCReedSolomonInstance)
    (m : Fin p.messageLength → BinaryField 8)
    (rx : Fin (outerBlockLen p) → BinaryField 8)
    (h : hammingDist rx (p.encode m) ≤ p.capacity) :
    outerDecode p rx = m := by
  funext i
  unfold outerDecode
  rw [p.bmForneyDecode_encode m rx h]
  exact SystematicCyclic.encode_systematic _ m le_rfl i

/-- Inner `drmDecode` recovers the `i`-th outer byte whenever the `i`-th inner block error weight
is strictly below `innerThreshold p = 32 * μ`. -/
theorem innerDecodeBlocks_add_eq_of_weight_lt (p : HQCReedSolomonInstance)
    (m : BitString (messageBits p)) (e : BitString (codewordBits p))
    (i : Fin (outerBlockLen p)) (hi : weight (blockSlice p e i) < innerThreshold p) :
    innerDecodeBlocks p (rmrsEncode p m + e) i = p.encode (messageBitsEquiv p m) i := by
  unfold innerDecodeBlocks
  rw [blockSlice_add, blockSlice_rmrsEncode]
  have htwo : 2 * weight (blockSlice p e i) < 64 * multiplicity p := by
    unfold innerThreshold at hi
    omega
  rw [drmDecode_add_eq_of_two_mul_weight_lt (outerRMCodeword p m i) (blockSlice p e i) htwo]
  exact byteFieldEquivRMMessage.symm_apply_apply _

/-- Contrapositive of inner recovery: if the `i`-th decoded outer byte disagrees with the
transmitted Reed--Solomon byte, then the `i`-th inner block suffered at least `innerThreshold p`
bit flips. -/
theorem innerThreshold_le_weight_of_innerDecode_ne (p : HQCReedSolomonInstance)
    (m : BitString (messageBits p)) (e : BitString (codewordBits p))
    (i : Fin (outerBlockLen p))
    (hne : innerDecodeBlocks p (rmrsEncode p m + e) i ≠ p.encode (messageBitsEquiv p m) i) :
    innerThreshold p ≤ weight (blockSlice p e i) := by
  by_contra hlt
  exact hne (innerDecodeBlocks_add_eq_of_weight_lt p m e i (Nat.lt_of_not_ge hlt))

/-- **Block-level concatenated decoding theorem**: whenever at most `p.capacity` (`t₁`) inner
duplicated Reed--Muller blocks have error weight `≥ innerThreshold p`, hard-decision concatenated
RMRS decoding recovers the exact message `m`. -/
theorem rmrsDecode_add_eq_of_badBlocks_le (p : HQCReedSolomonInstance)
    (m : BitString (messageBits p)) (e : BitString (codewordBits p))
    (hbad : (Finset.univ.filter fun i : Fin (outerBlockLen p) =>
        innerThreshold p ≤ weight (blockSlice p e i)).card ≤ p.capacity) :
    rmrsDecode p (rmrsEncode p m + e) = m := by
  have hdist : hammingDist (innerDecodeBlocks p (rmrsEncode p m + e))
      (p.encode (messageBitsEquiv p m)) ≤ p.capacity := by
    refine le_trans (Finset.card_le_card ?_) hbad
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ i, innerThreshold_le_weight_of_innerDecode_ne p m e i hi.2⟩
  unfold rmrsDecode
  rw [outerDecode_encode_of_hammingDist_le p (messageBitsEquiv p m) _ hdist]
  exact (messageBitsEquiv p).symm_apply_apply m

/-- Double counting on failing inner blocks: `innerThreshold p` times the number of blocks with
error weight `≥ innerThreshold p` cannot exceed the total binary Hamming weight `weight e`. -/
theorem innerThreshold_mul_badBlocks_le_weight (p : HQCReedSolomonInstance)
    (e : BitString (codewordBits p)) :
    innerThreshold p * (Finset.univ.filter fun i : Fin (outerBlockLen p) =>
        innerThreshold p ≤ weight (blockSlice p e i)).card ≤ weight e := by
  let bad := Finset.univ.filter fun i : Fin (outerBlockLen p) =>
    innerThreshold p ≤ weight (blockSlice p e i)
  calc
    innerThreshold p * bad.card = ∑ _i ∈ bad, innerThreshold p := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ bad, weight (blockSlice p e i) :=
      Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
    _ ≤ ∑ i : Fin (outerBlockLen p), weight (blockSlice p e i) :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = weight e := (weight_eq_sum_blockSlice p e).symm

/-- **Exact guaranteed concatenated RMRS error-correction radius**: every binary error vector `e`
of Hamming weight at most `guaranteedRadius p = (32 * μ) * (t₁ + 1) - 1` (`1535` for HQC-1,
`2719` for HQC-3, `4799` for HQC-5) decodes losslessly back to `m`. -/
theorem rmrsDecode_add_eq_of_weight_le (p : HQCReedSolomonInstance)
    (m : BitString (messageBits p)) (e : BitString (codewordBits p))
    (he : weight e ≤ guaranteedRadius p) :
    rmrsDecode p (rmrsEncode p m + e) = m := by
  apply rmrsDecode_add_eq_of_badBlocks_le p m e
  have hcount := innerThreshold_mul_badBlocks_le_weight p e
  have hlt : innerThreshold p * (Finset.univ.filter fun i : Fin (outerBlockLen p) =>
      innerThreshold p ≤ weight (blockSlice p e i)).card <
      innerThreshold p * (p.capacity + 1) := by
    have hrad := guaranteedRadius_add_one p
    omega
  have hcard_lt : (Finset.univ.filter fun i : Fin (outerBlockLen p) =>
      innerThreshold p ≤ weight (blockSlice p e i)).card < p.capacity + 1 :=
    Nat.lt_of_mul_lt_mul_left hlt
  omega

/-- Noiseless left-inverse property of concatenated RMRS encoding and decoding. -/
theorem rmrsDecode_leftInverse (p : HQCReedSolomonInstance) :
    Function.LeftInverse (rmrsDecode p) (rmrsEncode p) := fun m => by
  have h0 : weight (0 : BitString (codewordBits p)) ≤ guaranteedRadius p := by
    simp only [weight_eq_hammingNorm, hammingNorm_zero, Nat.zero_le]
  simpa only [add_zero] using rmrsDecode_add_eq_of_weight_le p m 0 h0

/-- **Concatenated minimum distance lower bound** [Forney1966]: the binary RMRS code has minimum
distance at least `(2 t₁ + 1) * (64 μ)` (`5952` for HQC-1, `10560` for HQC-3, `18880` for HQC-5). -/
theorem le_minDist_range_rmrsEncode (p : HQCReedSolomonInstance) :
    ((concatenatedMinDistBound p : ℕ) : ℕ∞) ≤ minDist (Set.range (rmrsEncode p)) := by
  refine Code.le_minDist_iff.mpr ?_
  rintro _ ⟨m₁, rfl⟩ _ ⟨m₂, rfl⟩ hne
  have hmne : messageBitsEquiv p m₁ ≠ messageBitsEquiv p m₂ := fun h =>
    hne (congrArg (rmrsEncode p) ((messageBitsEquiv p).injective h))
  have houter_ne : p.encode (messageBitsEquiv p m₁) ≠ p.encode (messageBitsEquiv p m₂) := by
    intro h
    apply hmne
    funext i
    have hi := congrFun h ⟨i.val + 2 * p.capacity, by omega⟩
    unfold HQCReedSolomonInstance.encode at hi
    rwa [SystematicCyclic.encode_systematic _ _ le_rfl i,
      SystematicCyclic.encode_systematic _ _ le_rfl i] at hi
  have houter_dist : 2 * p.capacity + 1 ≤
      hammingDist (p.encode (messageBitsEquiv p m₁)) (p.encode (messageBitsEquiv p m₂)) := by
    have hmd := Code.minDist_le_hammingDist
      (Set.mem_range_self (messageBitsEquiv p m₁))
      (Set.mem_range_self (messageBitsEquiv p m₂)) houter_ne
    rw [p.minDist_range] at hmd
    exact Nat.cast_le.mp hmd
  have hrm_dist : hammingDist (outerRMCodeword p m₁) (outerRMCodeword p m₂) =
      hammingDist (p.encode (messageBitsEquiv p m₁)) (p.encode (messageBitsEquiv p m₂)) := by
    simp only [hammingDist, outerRMCodeword]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
      EmbeddingLike.apply_eq_iff_eq]
  have hconcat_le : (64 * multiplicity p) * hammingDist (outerRMCodeword p m₁)
      (outerRMCodeword p m₂) ≤ hammingDist (rmrsEncode p m₁) (rmrsEncode p m₂) := by
    have hmul := Code.mul_hammingDist_le_hammingDist_concat
      (fun a b hab => Code.sixtyFour_mul_le_hammingDist_drmEncode (multiplicity p) hab)
      (outerRMCodeword p m₁) (outerRMCodeword p m₂)
    rw [Code.hammingDist_concat] at hmul
    rw [hammingDist_eq_sum_blockSlice]
    simpa only [blockSlice_rmrsEncode] using hmul
  have hprod : concatenatedMinDistBound p ≤ hammingDist (rmrsEncode p m₁) (rmrsEncode p m₂) := by
    unfold concatenatedMinDistBound
    rw [hrm_dist] at hconcat_le
    calc
      (2 * p.capacity + 1) * (64 * multiplicity p)
          = (64 * multiplicity p) * (2 * p.capacity + 1) := Nat.mul_comm _ _
      _ ≤ (64 * multiplicity p) * hammingDist (p.encode (messageBitsEquiv p m₁))
            (p.encode (messageBitsEquiv p m₂)) := Nat.mul_le_mul_left _ houter_dist
      _ ≤ hammingDist (rmrsEncode p m₁) (rmrsEncode p m₂) := hconcat_le
  exact Nat.cast_le.mpr hprod

/-! ### Wiring RMRS into `HQC.PKE`, `HQC.Correctness`, and `HQC.QROMINDCCA` -/

/-- Transport a bit string along a provable length equality. -/
@[expose] def castBitString {m n : ℕ} (h : m = n) (w : BitString m) : BitString n :=
  w ∘ Fin.cast h.symm

@[simp, scoped grind =]
theorem castBitString_add {m n : ℕ} (h : m = n) (w₁ w₂ : BitString m) :
    castBitString h (w₁ + w₂) = castBitString h w₁ + castBitString h w₂ := rfl

@[simp, scoped grind =]
theorem castBitString_symm_cancel {m n : ℕ} (h : m = n) (w : BitString m) :
    castBitString h.symm (castBitString h w) = w := by
  subst h
  rfl

@[simp, scoped grind =]
theorem weight_castBitString {m n : ℕ} (h : m = n) (w : BitString m) :
    weight (castBitString h w) = weight w := by
  subst h
  rfl

/-- Length-adapted RMRS encoder targeting any `PKEParams` with `P.k = messageBits p` and
`P.codeLen = codewordBits p`. -/
@[expose] noncomputable def rmrsPkeEncode (p : HQCReedSolomonInstance) (P : PKEParams)
    (hk : P.k = messageBits p) (hc : P.codeLen = codewordBits p) :
    PKEMessage P → Codeword P :=
  fun m => castBitString hc.symm (rmrsEncode p (castBitString hk m))

/-- Length-adapted RMRS decoder targeting any `PKEParams` with `P.k = messageBits p` and
`P.codeLen = codewordBits p`. -/
@[expose] noncomputable def rmrsPkeDecode (p : HQCReedSolomonInstance) (P : PKEParams)
    (hk : P.k = messageBits p) (hc : P.codeLen = codewordBits p) :
    Codeword P → PKEMessage P :=
  fun w => castBitString hk.symm (rmrsDecode p (castBitString hc w))

/-- **HQC-PKE `DecoderCorrects` theorem for the concatenated RMRS codec**: any `PKEParams` matching
the RMRS message/codeword lengths with decoding radius `P.delta ≤ guaranteedRadius p` satisfies
`DecoderCorrects P`. -/
theorem decoderCorrects_rmrsPke (p : HQCReedSolomonInstance) (P : PKEParams)
    (hk : P.k = messageBits p) (hc : P.codeLen = codewordBits p)
    (hdelta : P.delta ≤ guaranteedRadius p) :
    DecoderCorrects P (rmrsPkeEncode p P hk hc) (rmrsPkeDecode p P hk hc) := by
  intro m e he
  unfold rmrsPkeDecode rmrsPkeEncode
  rw [castBitString_add, castBitString_symm_cancel]
  have hwt : weight (castBitString hc e) ≤ guaranteedRadius p := by
    rw [weight_castBitString]
    exact he.trans hdelta
  rw [rmrsDecode_add_eq_of_weight_le p (castBitString hk m) (castBitString hc e) hwt,
    castBitString_symm_cancel]

/-- **Ideal HQC-PKE `δ`-correctness wired to the real concatenated RMRS codec**: the explicit-coin
HQC-PKE scheme using `rmrsPkeEncode`/`rmrsPkeDecode` is
`pkeFullNoiseFailureProbability P`-correct. -/
theorem deltaCorrect_rmrsPke_fullNoiseFailureProbability (p : HQCReedSolomonInstance)
    (P : PKEParams) (hk : P.k = messageBits p) (hc : P.codeLen = codewordBits p)
    (hdelta : P.delta ≤ guaranteedRadius p) :
    (toExplicitCoinPKE P (rmrsPkeEncode p P hk hc) (rmrsPkeDecode p P hk hc)).DeltaCorrect
      (pkeFullNoiseFailureProbability P) :=
  pkeDeltaCorrect_fullNoiseFailureProbability P _ _ (decoderCorrects_rmrsPke p P hk hc hdelta)

/-- **FO-QROM IND-CCA bridge wired to the real concatenated RMRS codec** (concrete finite
semi-classical O2H query-complexity step, same model boundary as `HQC.QROMINDCCA`): replaces any
toy stub encoder/decoder with `rmrsPkeEncode`/`rmrsPkeDecode` for `HQC-1`, `HQC-3`, or `HQC-5`. -/
theorem rmrs_hqc_foQrom_advantage_le_semiclassical (p : HQCReedSolomonInstance)
    (P : PKEParams) (hk : P.k = messageBits p) (hc : P.codeLen = codewordBits p)
    (hdelta : P.delta ≤ guaranteedRadius p)
    {K V W : Type} [Fintype K] [Nonempty K] [Fintype V] [Fintype W]
    (step : FOQromResp (PKECoins P) K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary (PKEPublicKey P) (PKEMessage P) (PKECiphertext P) V W K) :
    (Game.advantage
      (foQromRealGame
        (hqcFOScheme P (rmrsPkeEncode p P hk hc) (rmrsPkeDecode p P hk hc) K) step A)
      (foQromIdealGame
        (hqcFOScheme P (rmrsPkeEncode p P hk hc) (rmrsPkeDecode p P hk hc) K) step A) : ℝ) ≤
      4 * (A.queryBound : ℝ) / Real.sqrt ((2 : ℝ) ^ P.k) +
        8 * (A.queryBound : ℝ) * Real.sqrt (pkeFullNoiseFailureProbability P) +
        2 * Real.sqrt ((A.queryBound : ℝ) *
          foQromFindProb
            (hqcFOScheme P (rmrsPkeEncode p P hk hc) (rmrsPkeDecode p P hk hc) K) step A) :=
  hqc_foQrom_advantage_le_semiclassical P _ _ (decoderCorrects_rmrsPke p P hk hc hdelta) step A

end Cslib.Crypto.HQC.RMRS
