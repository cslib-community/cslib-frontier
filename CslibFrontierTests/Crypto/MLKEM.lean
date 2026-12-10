/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.SIS.MLKEM.Asymptotic
import CslibFrontier.Crypto.Computational.SIS.MLKEM.CiphertextEncoding
import CslibFrontier.Crypto.Computational.SIS.MLKEM.Encoding
import CslibFrontier.Crypto.Computational.SIS.MLKEM.PRFSecurity
import CslibFrontier.Crypto.Computational.SIS.MLKEM.Security
import CslibFrontier.Crypto.Computational.SIS.MLKEM.SeedExpansion
meta import CslibFrontier.Crypto.Computational.SIS.MLKEM.CiphertextEncoding
meta import CslibFrontier.Crypto.Computational.SIS.MLKEM.Encoding
meta import CslibFrontier.Crypto.Computational.SIS.MLKEM.SeedExpansion
meta import CslibFrontier.Crypto.Computational.SIS.MLKEM.KPKE
import CslibFrontier.Probability.PMF
import CslibFrontierTests.Crypto.MLKEMFixture

/-!
# Tests for ML-KEM, K-PKE, byte encodings, and asymptotic hypothesis non-vacuity

1. FIPS 203 parameter sets and compression boundaries at `q = 3329`.
2. Toy K-PKE and ML-KEM round-trip, wrong-key failure, and implicit rejection on tampering.
3. Byte encoding/decoding, non-canonical 12-bit input rejection, seed expansion, and ciphertext
   byte packing for ML-KEM-512 and ML-KEM-1024.
4. Joint satisfiability of `indCPA_kpkeIdealCoins_of_decisionModuleLWEWith` and
   `indCPA_kpkePRF_of_decisionModuleLWEWith` at modulus `1`.
-/

set_option linter.privateModule false
set_option linter.hashCommand false

namespace CslibFrontierTests.Crypto.MLKEM

open Cslib Cslib.Crypto Cslib.Crypto.MLKEM Cslib.Crypto.Protocols
open Turing.MultiTapeTM Probability

/-! ### 1. Parameter sets and compression at `q = 3329` -/

example : mlkem512.IsStandard ∧ mlkem768.IsStandard ∧ mlkem1024.IsStandard ∧
    ¬ ({ k := 5, η₁ := 2, η₂ := 2, du := 11, dv := 5 } : Params).IsStandard := by decide

-- `Compress_1` thresholds, `Decompress_1(1) = 1665`, `d = 4` rounding bound attainment, and
-- sharp error threshold (831 succeeds, 832 and -833 fail).
example : compress 3329 1 832 = 0 ∧ compress 3329 1 833 = 1 ∧ compress 3329 1 2496 = 1 ∧
    compress 3329 1 2497 = 0 ∧ decompress 3329 1 1 = 1665 ∧
    roundDiv 3329 (2 ^ (4 + 1)) = 104 ∧
    (decompress 3329 4 (compress 3329 4 104) - 104).valMinAbs.natAbs = 104 ∧
    compress 3329 1 (decompress 3329 1 1 + 832) = 0 ∧
    compress 3329 1 (decompress 3329 1 1 - 833) = 0 := by decide

/-! ### 2. Toy K-PKE and ML-KEM round-trip, wrong key, and implicit rejection -/

example : ∀ i, decrypt toy toyS (encrypt toy toyPK toyM (toyR, toyE₁, toyE₂)) i = toyM i := by
  decide

example : ¬ ∀ i, decrypt toy (fun _ => ![0, 1]) (encrypt toy toyPK toyM (toyR, toyE₁, toyE₂)) i =
    toyM i := by
  decide

example (m : Fin toy.n → Bool) :
    kemDecaps toy toyG toyJ toyDK (encrypt toy toyPK m (toyG (m, toyH toyPK)).2) =
      (toyG (m, toyH toyPK)).1 :=
  kemDecaps_encrypt_of_noise_le toy (B := 3) (by decide) toyG toyH toyJ toyA toyS toyE
    (fun _ => true) m toyR toyE₁ toyE₂ rfl (toy_noise_le m)

example : kemDecaps toy toyG toyJ toyDK toyTampered = toyJ (toyDK.seed, toyTampered) :=
  MLKEMTransform.decapsWith_of_reencrypt_ne _ _ _ _ _ fun m' _ => toy_encrypt_ne_tampered m'

/-! ### 3. Byte encoding, non-canonical decoding, seed expansion, and ciphertext packing -/

private def coefficients10 : Coefficients width10 := fun i =>
  if i.val = 0 then ⟨1, by decide⟩
  else if i.val = 1 then ⟨2, by decide⟩
  else ⟨0, by decide⟩

#guard (byteEncode width10 coefficients10).toList.take 3 == [0x01, 0x08, 0x00]
#guard decide (byteDecode width10 (byteEncode width10 coefficients10) = coefficients10)

private def bytes10 : EncodedBytes width10 := fun i =>
  if i.val = 0 then 0xA5 else if i.val = 1 then 0x5A else 0

#guard decide (byteEncode width10 (byteDecode width10 bytes10) = bytes10)

private def upperCanonical12 : Coefficients width12 := fun i =>
  if i.val = 0 then ⟨3328, by decide⟩ else ⟨0, by decide⟩

#guard (byteEncode width12 upperCanonical12).toList.take 3 == [0x00, 0x0D, 0x00]
#guard decide (IsCanonical width12 (byteEncode width12 upperCanonical12))

private def noncanonical12 : EncodedBytes width12 := fun i =>
  if i.val = 0 then 0x01 else if i.val = 1 then 0x0D else 0

#guard rawCoefficient width12 noncanonical12 0 == 3329
#guard (byteDecode width12 noncanonical12 0).val == 0
#guard decide (¬ IsCanonical width12 noncanonical12)
#guard (byteEncode width12 (byteDecode width12 noncanonical12)).toList.take 3 == [0, 0, 0]

private def zeroSeed : Seed32 := fun _ => 0
private def indexedSeed : Seed32 := fun i => ⟨i.val, by omega⟩

#guard (matrixXofInput zeroSeed 1 2).toList.length == 34
#guard (matrixXofInput zeroSeed 1 2).toList.drop 32 == [2, 1]
#guard (matrixXofInput zeroSeed 1 2).toList != (matrixXofInput zeroSeed 2 1).toList
#guard (prfInput zeroSeed 7).toList.length == 33
#guard (prfInput indexedSeed 0xA5).toList.take 32 == indexedSeed.toList
#guard (prfInput indexedSeed 0xA5).toList.drop 32 == [0xA5]
#guard (prf eta2 zeroSeed 7).length == 128
#guard (prf eta3 zeroSeed 7).length == 192
#guard (prf eta3 zeroSeed 7).take 128 == prf eta2 zeroSeed 7
#guard sampleNTTCandidates 0x01 0x0D 0x00 == (3329, 0)
#guard sampleNTTChunk 0x01 0x0D 0x00 == [0]
#guard sampleNTTCandidates 0x00 0x21 0x01 == (256, 18)
#guard sampleNTTChunk 0x00 0x21 0x01 == [256, 18]
#guard sampleNTTPrefix [0x00, 0x21, 0x01, 0xFF] == [256, 18]

private def orderingCiphertext : Ciphertext mlkem512 :=
  (fun j i =>
      if j.val = 0 ∧ i.val = 0 then (1 : ZMod (2 ^ mlkem512.du))
      else if j.val = 0 ∧ i.val = 255 then (513 : ZMod (2 ^ mlkem512.du))
      else if j.val = 1 ∧ i.val = 0 then (2 : ZMod (2 ^ mlkem512.du))
      else 0,
    fun i => if i.val = 0 then (3 : ZMod (2 ^ mlkem512.dv)) else 0)

private def orderingByte (i : ℕ) : ℕ :=
  ((byteEncodeCiphertext (by decide) orderingCiphertext).toList.getD i 0).toNat

#guard orderingByte 0 == 1
#guard orderingByte 318 == 0x40
#guard orderingByte 319 == 0x80
#guard orderingByte 320 == 2
#guard orderingByte 639 == 0
#guard orderingByte 640 == 3
#guard decide (byteDecodeCiphertext (by decide)
  (byteEncodeCiphertext (by decide) orderingCiphertext) = orderingCiphertext)

private def lastCiphertext1024 : Ciphertext mlkem1024 :=
  (fun j i => if j.val = 3 ∧ i.val = 255 then (2047 : ZMod (2 ^ mlkem1024.du)) else 0,
    fun i => if i.val = 255 then (31 : ZMod (2 ^ mlkem1024.dv)) else 0)

private def lastByte1024 (i : ℕ) : ℕ :=
  ((byteEncodeCiphertext (by decide) lastCiphertext1024).toList.getD i 0).toNat

#guard lastByte1024 1405 == 0
#guard lastByte1024 1406 == 0xE0
#guard lastByte1024 1407 == 0xFF
#guard lastByte1024 1408 == 0
#guard lastByte1024 1567 == 0xF8
#guard decide (byteDecodeCiphertext (by decide)
  (byteEncodeCiphertext (by decide) lastCiphertext1024) = lastCiphertext1024)

example : ciphertextByteLength mlkem512 (by decide) = 768 ∧
    ciphertextByteLength mlkem768 (by decide) = 1088 ∧
    ciphertextByteLength mlkem1024 (by decide) = 1568 := by decide

/-! ### 4. Joint satisfiability of asymptotic K-PKE IND-CPA hypotheses at modulus `1` -/

private def trivialParams : Params :=
  { n := 1, q := 1, k := 1, η₁ := 1, η₂ := 1, du := 1, dv := 1 }

private instance : NeZero trivialParams.q := ⟨one_ne_zero⟩

private theorem decisionModuleLWEWith_one (m d n : ℕ → ℕ)
    (secret : (κ : ℕ) → PMF (Fin (d κ) → Fin (n κ) → ZMod 1))
    (error : (κ : ℕ) → PMF (Fin (m κ) → Fin (n κ) → ZMod 1)) :
    DecisionModuleLWEWith m d n (fun _ => 1) secret error := by
  intro D _
  refine negligible_of_le negligible_zero fun κ => le_of_eq ?_
  have hgame : ModuleLWE.realGame (secret κ) (error κ) (D κ) = ModuleLWE.randomGame (D κ) := by
    rw [ModuleLWE.realGame_eq_uniform_bind, ModuleLWE.randomGame, ModuleLWE.eval_randomExperiment]
    refine congrArg _ (funext fun A => ?_)
    simp only [Subsingleton.elim _ (0 : Fin (m κ) → Fin (n κ) → ZMod 1), PMF.bind_const]
  dsimp only
  rw [hgame, Game.advantage_self]

example : (kpke fun _ => trivialParams).INDCPA :=
  indCPA_kpkeIdealCoins_of_decisionModuleLWEWith (ComputableInPolyTime.const trivialParams)
    (decisionModuleLWEWith_one _ _ _ _ _) (decisionModuleLWEWith_one _ _ _ _ _)

example {F : List Bool → List Bool → List Bool}
    (hF : PseudorandomFunctionOver (fun _ => nonceLen trivialParams) (fun _ => prfLen trivialParams)
      F) :
    (kpkePRF (fun _ => trivialParams) F).INDCPA :=
  indCPA_kpkePRF_of_decisionModuleLWEWith (ComputableInPolyTime.const trivialParams) hF
    (decisionModuleLWEWith_one _ _ _ _ _) (decisionModuleLWEWith_one _ _ _ _ _)

end CslibFrontierTests.Crypto.MLKEM
