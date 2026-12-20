/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.PRG.KeyErasure
import CslibFrontier.Crypto.Protocols.AEAD.XAES256GCM
import CslibFrontier.Crypto.Protocols.AEAD.Chunked.C2SP
import CslibFrontier.Crypto.Primitives.BlockCipher.AES.Cipher
import CslibFrontier.Crypto.Primitives.StreamCipher.ChaCha20
import CslibFrontier.Crypto.Protocols.AEAD.Committing.Polyval

/-!
# Official C2SP test vectors (`chacha8rand`, `XAES-256-GCM`, and `age` STREAM)

Kernel-verified conformance tests (`decide` / `decide +kernel`) against the canonical
`CslibFrontier` definitions in `KeyErasure.lean`, `XAES256GCM.lean`, `Chunked/C2SP.lean`,
`AES/Cipher.lean`, `ChaCha20.lean`, and `Polyval.lean`:

* **`c2sp.org/chacha8rand`:** official sample output for seed `"ABCDEFGHIJKLMNOPQRSTUVWXYZ123456"`
  verified across Chunk 0 (words `0..7`, mid-chunk words `64..67` and `128..131`, and end-of-chunk
  words `244..247`), the exact 32-byte `next_input` key transition, and post-key-erasure Chunk 1
  (words `0..7`, `64..67`, and `244..247`) directly through `chacha8RandRefill`, `iterKeyErasure`,
  `chacha8InitState`, and `ChaCha20.iterInnerBlock 4`, linked to
  `chacha8RandSubConstants_add_initState`, `chacha8RandRefill_apply`, and
  `advantage_chacha8RandForward_le_sum`.
* **`c2sp.org/XAES-256-GCM`:** official Test Vectors 1 (`MSB₁(L) = 0`) and 2 (`MSB₁(L) = 1`)
  verifying `splitNonce`, `blockM1`, `blockM2`, `dbl`, and 256-bit `xaesSubkey` on canonical
  `AES.aes256Encrypt`, plus an end-to-end AES-256-GCM `NonceCipher` adapter built directly from
  `AES.aes256Encrypt` and `Committing.polyval` (via RFC 8452 Appendix A `bitrev128` conjugation)
  with a proved `.Correct` theorem so `xaes256GcmCipher` verifies the exact official Test Vector 1
  and 2 ciphertexts, tags, decryption acceptance, 1-bit tamper rejection, and
  `correct_xaes256GcmCipher`.
* **`c2sp.org/age` STREAM:** concrete `ageStreamNonce` byte vectors (chunk 0 non-final/final,
  chunk 1, chunk 256 big-endian carry, and `ageMaxChunks - 1` max-byte boundary),
  `ageStreamChunkValid` acceptance/rejection boundaries, and direct theorem linkage to
  `ageStreamNonce_injective`, `ageStreamConfig_framingInjective`, and
  `ageStreamConfig_validChunks_nonempty_last`.
-/

-- This test module verifies the exported C2SP AEAD and PRG APIs and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Vectors.C2SPAeadAndPrg

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.PRG
open Cslib.Crypto.Protocols.AEAD Cslib.Crypto.Protocols.AEAD.XAES256GCM
open Cslib.Crypto.Protocols.AEAD.Committing
open Cslib.Probability
open scoped NNReal

private def asciiBytes (s : String) : List Byte :=
  s.toList.map fun c => ⟨c.toNat % 256, Nat.mod_lt _ (by decide)⟩

private def ofBytes {n : ℕ} (xs : List Byte) : FixedBytes n :=
  fun i => xs.getD i.val 0

private def flipBit0Byte (b : Byte) : Byte :=
  ⟨b.val ^^^ 1, Nat.xor_lt_two_pow b.isLt (by decide)⟩

private def flipFirstByte : List Byte → List Byte
  | [] => []
  | b :: bs => flipBit0Byte b :: bs

private def flipFirstFixedByte {n : ℕ} (b : FixedBytes n) : FixedBytes n :=
  fun i => if i.val = 0 then flipBit0Byte (b i) else b i

private theorem fixedBytes_eq_ofBytes_of_toList_eq {n : ℕ} {b : FixedBytes n} {xs : List Byte}
    (h : b.toList = xs) : b = ofBytes xs := by
  funext i
  have hi := congrArg (fun l => l.getD i.val 0) h
  simp only [FixedBytes.toList, List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt,
    ↓reduceDIte, Option.getD_some] at hi
  simpa only [ofBytes, List.getD_eq_getElem?_getD] using hi

/-! ### 1. `c2sp.org/chacha8rand` official sample output and key-erasure linkage -/

private def chaCha8StateToWords (s : ChaCha20.ChaCha20State) : Fin 16 → BitVec 32 :=
  fun pos =>
    BitVec.ofNat 32 <| match pos.val with
      | 0 => s.w0 | 1 => s.w1 | 2 => s.w2 | 3 => s.w3
      | 4 => s.w4 | 5 => s.w5 | 6 => s.w6 | 7 => s.w7
      | 8 => s.w8 | 9 => s.w9 | 10 => s.w10 | 11 => s.w11
      | 12 => s.w12 | 13 => s.w13 | 14 => s.w14 | _ => s.w15

private def chacha8InitChaChaState (key : ChaCha8RandKey) (blk : Fin 16) :
    ChaCha20.ChaCha20State :=
  let init := chacha8InitState key blk
  ⟨(init 0).toNat, (init 1).toNat, (init 2).toNat, (init 3).toNat,
   (init 4).toNat, (init 5).toNat, (init 6).toNat, (init 7).toNat,
   (init 8).toNat, (init 9).toNat, (init 10).toNat, (init 11).toNat,
   (init 12).toNat, (init 13).toNat, (init 14).toNat, (init 15).toNat⟩

private def chacha8CoreWords (key : ChaCha8RandKey) (blk : Fin 16) : Fin 16 → BitVec 32 :=
  chaCha8StateToWords (ChaCha20.iterInnerBlock 4 (chacha8InitChaChaState key blk))

private def chacha8RawBlock (key : ChaCha8RandKey) (blk : Fin 16) : Fin 16 → BitVec 32 :=
  let s0 := chacha8InitChaChaState key blk
  chaCha8StateToWords (ChaCha20.addState (ChaCha20.iterInnerBlock 4 s0) s0)

private def chacha8RawStreamGen :
    Cslib.Crypto.PRG.Generator ChaCha8RandKey ChaCha8RandRawStream :=
  ⟨chacha8RawBlock⟩

/-- Official ASCII seed `"ABCDEFGHIJKLMNOPQRSTUVWXYZ123456"` as 8 little-endian 32-bit words. -/
private def chacha8Seed0 : ChaCha8RandKey := fun i =>
  match i.val with
  | 0 => 0x44434241#32 | 1 => 0x48474645#32 | 2 => 0x4c4b4a49#32 | 3 => 0x504f4e4d#32
  | 4 => 0x54535251#32 | 5 => 0x58575655#32 | 6 => 0x32315a59#32 | _ => 0x36353433#32

/-- Exact post-key-erasure 32-byte `next_input` key after Chunk 0 (words `248..255` of refill 0). -/
private def chacha8Seed1 : ChaCha8RandKey := fun i =>
  match i.val with
  | 0 => 0xac0e153e#32 | 1 => 0x4f346b48#32 | 2 => 0x52a86111#32 | 3 => 0x749a35cd#32
  | 4 => 0x4f588c72#32 | 5 => 0xdf105d9c#32 | 6 => 0x11ea31f6#32 | _ => 0xaa8a0618#32

/-- `c2sp.org/chacha8rand` Chunk 0 words `0..7` (first 32 bytes:
`a516463d06b673b7 3cbc6aa622af6011 7c288d41d999258c d65cdc7e037ee07e`) verified directly through
`iterKeyErasure`, `chacha8RandRefill`, `chacha8InitState`, and `ChaCha20.iterInnerBlock 4`. -/
theorem chacha8rand_chunk0_head :
    let res := iterKeyErasure (chacha8RandRefill chacha8RawStreamGen) 2 chacha8Seed0
    res.2 0 ⟨0, by decide⟩ = 0x3d4616a5#32 ∧
    res.2 0 ⟨1, by decide⟩ = 0xb773b606#32 ∧
    res.2 0 ⟨2, by decide⟩ = 0xa66abc3c#32 ∧
    res.2 0 ⟨3, by decide⟩ = 0x1160af22#32 ∧
    res.2 0 ⟨4, by decide⟩ = 0x418d287c#32 ∧
    res.2 0 ⟨5, by decide⟩ = 0x8c2599d9#32 ∧
    res.2 0 ⟨6, by decide⟩ = 0x7edc5cd6#32 ∧
    res.2 0 ⟨7, by decide⟩ = 0x7ee07e03#32 := by
  decide +kernel

/-- `c2sp.org/chacha8rand` Chunk 0 mid-chunk words (`64..67` from blocks `4..7`, `128..131` from
blocks `8..11`) and end-of-chunk words (`244..247` from blocks `12..15`, word 13). -/
theorem chacha8rand_chunk0_mid_and_tail :
    let res := iterKeyErasure (chacha8RandRefill chacha8RawStreamGen) 2 chacha8Seed0
    res.2 0 ⟨64, by decide⟩ = 0x190ff080#32 ∧
    res.2 0 ⟨65, by decide⟩ = 0xccf065f7#32 ∧
    res.2 0 ⟨66, by decide⟩ = 0x39673330#32 ∧
    res.2 0 ⟨67, by decide⟩ = 0xfd76d1aa#32 ∧
    res.2 0 ⟨128, by decide⟩ = 0xfb40cd68#32 ∧
    res.2 0 ⟨129, by decide⟩ = 0x3cd2f66f#32 ∧
    res.2 0 ⟨130, by decide⟩ = 0x7295857a#32 ∧
    res.2 0 ⟨131, by decide⟩ = 0xdcd051c0#32 ∧
    res.2 0 ⟨244, by decide⟩ = 0x6b2c430e#32 ∧
    res.2 0 ⟨245, by decide⟩ = 0x303fea13#32 ∧
    res.2 0 ⟨246, by decide⟩ = 0x9c06c871#32 ∧
    res.2 0 ⟨247, by decide⟩ = 0x861d6c13#32 := by
  decide +kernel

/-- `c2sp.org/chacha8rand` exact 32-byte `next_input` key transition after Chunk 0
(`3e150eac486b344f 1161a852cd359a74 728c584f9c5d10df f631ea1118068aaa`). -/
theorem chacha8rand_chunk0_nextKey :
    (chacha8RandRefill chacha8RawStreamGen chacha8Seed0).1 = chacha8Seed1 := by
  funext i
  fin_cases i <;> decide +kernel

/-- `c2sp.org/chacha8rand` post-key-erasure Chunk 1 words `0..7` (first 32 bytes:
`87045ee072df415f 1d6be21a1e7ebd25 1da462d604409fbe 46851883d458bf65`) verified directly through
`iterKeyErasure (chacha8RandRefill chacha8RawStreamGen) 2 chacha8Seed0`. -/
theorem chacha8rand_chunk1_head :
    let res := iterKeyErasure (chacha8RandRefill chacha8RawStreamGen) 2 chacha8Seed0
    res.2 1 ⟨0, by decide⟩ = 0xe05e0487#32 ∧
    res.2 1 ⟨1, by decide⟩ = 0x5f41df72#32 ∧
    res.2 1 ⟨2, by decide⟩ = 0x1ae26b1d#32 ∧
    res.2 1 ⟨3, by decide⟩ = 0x25bd7e1e#32 ∧
    res.2 1 ⟨4, by decide⟩ = 0xd662a41d#32 ∧
    res.2 1 ⟨5, by decide⟩ = 0xbe9f4004#32 ∧
    res.2 1 ⟨6, by decide⟩ = 0x83188546#32 ∧
    res.2 1 ⟨7, by decide⟩ = 0x65bf58d4#32 := by
  have h1 : (iterKeyErasure (chacha8RandRefill chacha8RawStreamGen) 2 chacha8Seed0).2 1 =
      (chacha8RandRefill chacha8RawStreamGen chacha8Seed1).2 := by
    change (iterKeyErasure (chacha8RandRefill chacha8RawStreamGen) 2 chacha8Seed0).2
      (Fin.succ 0) = _
    rw [iterKeyErasure_snd_succ_succ, iterKeyErasure_snd_succ_zero, chacha8rand_chunk0_nextKey]
  dsimp only
  rw [h1]
  decide +kernel

/-- `c2sp.org/chacha8rand` post-key-erasure Chunk 1 additional block words (`64..67` and
`244..247`) verified through `iterKeyErasure`. -/
theorem chacha8rand_chunk1_mid_and_tail :
    let res := iterKeyErasure (chacha8RandRefill chacha8RawStreamGen) 2 chacha8Seed0
    res.2 1 ⟨64, by decide⟩ = 0x39bae7a2#32 ∧
    res.2 1 ⟨65, by decide⟩ = 0x3efb70d0#32 ∧
    res.2 1 ⟨66, by decide⟩ = 0x68eca8a8#32 ∧
    res.2 1 ⟨67, by decide⟩ = 0xe2f46113#32 ∧
    res.2 1 ⟨244, by decide⟩ = 0x8b532e70#32 ∧
    res.2 1 ⟨245, by decide⟩ = 0xb175a541#32 ∧
    res.2 1 ⟨246, by decide⟩ = 0xee231ddd#32 ∧
    res.2 1 ⟨247, by decide⟩ = 0xd8b3e251#32 := by
  have h1 : (iterKeyErasure (chacha8RandRefill chacha8RawStreamGen) 2 chacha8Seed0).2 1 =
      (chacha8RandRefill chacha8RawStreamGen chacha8Seed1).2 := by
    change (iterKeyErasure (chacha8RandRefill chacha8RawStreamGen) 2 chacha8Seed0).2
      (Fin.succ 0) = _
    rw [iterKeyErasure_snd_succ_succ, iterKeyErasure_snd_succ_zero, chacha8rand_chunk0_nextKey]
  dsimp only
  rw [h1]
  decide +kernel

/-- Direct linkage of `chacha8RandSubConstants_add_initState`, `chacha8RandRefill_apply`,
`isExpanding_chacha8RandRefill`, and `advantage_chacha8RandForward_le_sum` on the canonical
2-refill `chacha8RawStreamGen` instance verified above: confirms constant-subtraction matches
key-only addition at Chunk 0 word 0 (`0x3d4616a5#32`) and bounds 2-chunk forward-security advantage
by the 2-term single-refill sum. -/
theorem chacha8rand_theorems_linkage
    (D : Cslib.Crypto.PRG.Adversary (ChaCha8RandKey × (Fin 2 → ChaCha8RandChunk))) :
    (chacha8RandSubConstantsEquiv (fun blk pos =>
      chacha8CoreWords chacha8Seed0 blk pos + chacha8InitState chacha8Seed0 blk pos) 0 0 =
        0x3d4616a5#32) ∧
    (chacha8RandRefill chacha8RawStreamGen chacha8Seed0 =
      chacha8RandPostProcessEquiv (chacha8RawStreamGen chacha8Seed0)) ∧
    (chacha8RandRefill chacha8RawStreamGen).IsExpanding ∧
    ((forwardGenerator (chacha8RandRefill chacha8RawStreamGen) 2).advantage D ≤
      ∑ i : Fin 2, chacha8RawStreamGen.advantage (fun raw =>
        (PMF.uniformOfFintype (Fin 2 → ChaCha8RandChunk)).bind fun u =>
          D (forwardStepMap (chacha8RandRefill chacha8RawStreamGen) i u
            (chacha8RandPostProcessEquiv raw)))) := by
  have hsub : chacha8RandSubConstantsEquiv (fun blk pos =>
      chacha8CoreWords chacha8Seed0 blk pos + chacha8InitState chacha8Seed0 blk pos) 0 0 =
      0x3d4616a5#32 := by
    rw [chacha8RandSubConstants_add_initState]
    decide +kernel
  exact ⟨hsub, chacha8RandRefill_apply chacha8RawStreamGen chacha8Seed0,
    isExpanding_chacha8RandRefill chacha8RawStreamGen,
    advantage_chacha8RandForward_le_sum chacha8RawStreamGen 2 D⟩

/-! ### 2. `c2sp.org/XAES-256-GCM` official Test Vectors 1 & 2 (KDF + end-to-end AES-256-GCM) -/

private def revBytes16 (b : FixedBytes 16) : FixedBytes 16 :=
  fun i => b ⟨15 - i.val, by omega⟩

private theorem revBytes16_revBytes16 (b : FixedBytes 16) : revBytes16 (revBytes16 b) = b := by
  funext i
  exact congrArg b (Fin.ext (by dsimp; omega))

private def bitVec128ToFixedBytes16 (x : BitVec 128) : FixedBytes 16 :=
  revBytes16 (natToFixedBytesLE 16 x.toNat)

private def fixedBytes16ToBitVec128 (b : FixedBytes 16) : BitVec 128 :=
  BitVec.ofNat 128 (fixedBytesToNatLE (revBytes16 b))

private theorem fixedBytes16ToBitVec128_toFixedBytes16 (x : BitVec 128) :
    fixedBytes16ToBitVec128 (bitVec128ToFixedBytes16 x) = x := by
  apply BitVec.eq_of_toNat_eq
  have hx : x.toNat < 2 ^ (8 * 16) := x.isLt
  simp only [fixedBytes16ToBitVec128, bitVec128ToFixedBytes16, revBytes16_revBytes16,
    BitVec.toNat_ofNat, fixedBytesToNatLE_natToFixedBytesLE hx]
  exact Nat.mod_eq_of_lt x.isLt

private theorem bitVec128ToFixedBytes16_ofFixedBytes16 (b : FixedBytes 16) :
    bitVec128ToFixedBytes16 (fixedBytes16ToBitVec128 b) = b := by
  have hb : fixedBytesToNatLE (revBytes16 b) < 2 ^ 128 := fixedBytesToNatLE_lt (revBytes16 b)
  simp only [bitVec128ToFixedBytes16, fixedBytes16ToBitVec128, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hb, natToFixedBytesLE_fixedBytesToNatLE, revBytes16_revBytes16]

/-- Canonical `AES.aes256Encrypt` lifted to `BitVec 256 → BitVec 128 → BitVec 128`. -/
private def aes256BitVec (k : BitVec 256) (x : BitVec 128) : BitVec 128 :=
  fixedBytes16ToBitVec128 (AES.aes256Encrypt (natToFixedBytesBE 32 k.toNat)
    (bitVec128ToFixedBytes16 x))

/-- Canonical FIPS 197 `AES.aes256Encrypt` as an explicit permutation family on `BitVec 128`. -/
private def aes256BitVecPerm (k : BitVec 256) : Equiv.Perm (BitVec 128) where
  toFun := aes256BitVec k
  invFun y := fixedBytes16ToBitVec128 (AES.aes256Decrypt (natToFixedBytesBE 32 k.toNat)
    (bitVec128ToFixedBytes16 y))
  left_inv x := by
    simp only [aes256BitVec, bitVec128ToFixedBytes16_ofFixedBytes16,
      AES.aes256Decrypt_aes256Encrypt, fixedBytes16ToBitVec128_toFixedBytes16]
  right_inv y := by
    simp only [aes256BitVec, bitVec128ToFixedBytes16_ofFixedBytes16,
      AES.aes256Encrypt_aes256Decrypt, fixedBytes16ToBitVec128_toFixedBytes16]

/-- Divide a `GF(2^128)` polynomial code modulo `X^128 + X^7 + X^2 + X + 1` by `X` to invert the
`mul_X` key shift in RFC 8452 Appendix A's `POLYVAL`–`GHASH` conjugation. -/
private def divXGf128 (h : ℕ) : ℕ :=
  if h % 2 = 1 then (h ^^^ ((1 <<< 128) ||| 0x87)) >>> 1 else h >>> 1

/-- NIST SP 800-38D `GHASH` computed directly from canonical `Committing.polyval` via RFC 8452
Appendix A `bitrev128` conjugation. -/
private def ghashViaPolyval (H : FixedBytes 16) (blocks : List (FixedBytes 16)) : FixedBytes 16 :=
  let hPoly := bitrev128Nat (fixedBytesToNatLE (revBytes16 H))
  let hPv := natToFixedBytesLE 16 (bitrev128Nat (divXGf128 hPoly))
  revBytes16 (polyval hPv (blocks.map revBytes16))

/-- NIST SP 800-38D GCM trailing length block `be64(aadLen * 8) ‖ be64(ctLen * 8)`. -/
private def gcmLengthBlock (aadLen ctLen : ℕ) : FixedBytes 16 :=
  Fin.append (natToFixedBytesBE 8 (aadLen * 8)) (natToFixedBytesBE 8 (ctLen * 8))

/-- NIST SP 800-38D GCM `GHASH` input framing reusing `Committing.padBytes16ToBlocks`. -/
private def gcmHashBlocks (aad ct : List Byte) : List (FixedBytes 16) :=
  padBytes16ToBlocks aad ++ padBytes16ToBlocks ct ++ [gcmLengthBlock aad.length ct.length]

/-- NIST SP 800-38D GCM 96-bit-nonce counter block `nonce ‖ be32(ctr)`. -/
private def gcmCtrBlock (nonce : FixedBytes 12) (ctr : ℕ) : FixedBytes 16 :=
  Fin.append nonce (natToFixedBytesBE 4 ctr)

/-- Structurally recursive AES-256-GCM GCTR encryption/decryption starting at counter `ctr`. -/
private def gcmCtrEncryptAux (key : FixedBytes 32) (nonce : FixedBytes 12) :
    ℕ → ℕ → List Byte → List Byte
  | 0, _, _ => []
  | _, _, [] => []
  | fuel + 1, ctr, x :: xs =>
    let chunk := (x :: xs).take 16
    let rest := (x :: xs).drop 16
    let ks := (AES.aes256Encrypt key (gcmCtrBlock nonce ctr)).toList
    xorBytes chunk ks ++ gcmCtrEncryptAux key nonce fuel (ctr + 1) rest

/-- AES-256-GCM GCTR encryption/decryption starting at `inc₃₂(J₀) = 2`. -/
private def gcmCtrEncrypt (key : FixedBytes 32) (nonce : FixedBytes 12) (input : List Byte) :
    List Byte :=
  gcmCtrEncryptAux key nonce input.length 2 input

private theorem length_gcmCtrEncryptAux (key : FixedBytes 32) (nonce : FixedBytes 12) :
    ∀ (fuel ctr : ℕ) (input : List Byte), input.length ≤ fuel →
      (gcmCtrEncryptAux key nonce fuel ctr input).length = input.length
  | 0, _, [], _ => rfl
  | 0, _, _ :: _, h => by simp at h
  | _ + 1, _, [], _ => rfl
  | fuel + 1, ctr, x :: xs, h => by
    simp only [gcmCtrEncryptAux, List.length_append, xorBytes_length, FixedBytes.length_toList,
      List.length_take, List.length_cons]
    have hrest : ((x :: xs).drop 16).length ≤ fuel := by
      simp only [List.length_drop, List.length_cons] at h ⊢; omega
    rw [length_gcmCtrEncryptAux key nonce fuel (ctr + 1) ((x :: xs).drop 16) hrest]
    have hle : min 16 (xs.length + 1) ≤ 16 := Nat.min_le_left _ _
    rw [Nat.min_eq_left hle, List.length_drop, List.length_cons]
    omega

private theorem gcmCtrEncryptAux_involutive (key : FixedBytes 32) (nonce : FixedBytes 12) :
    ∀ (fuel ctr : ℕ) (input : List Byte), input.length ≤ fuel →
      gcmCtrEncryptAux key nonce fuel ctr (gcmCtrEncryptAux key nonce fuel ctr input) = input
  | 0, _, [], _ => rfl
  | 0, _, _ :: _, h => by simp at h
  | _ + 1, _, [], _ => rfl
  | fuel + 1, ctr, x :: xs, h => by
    simp only [gcmCtrEncryptAux]
    set chunk := (x :: xs).take 16
    set rest := (x :: xs).drop 16
    set ks := (AES.aes256Encrypt key (gcmCtrBlock nonce ctr)).toList
    set encChunk := xorBytes chunk ks
    set encRest := gcmCtrEncryptAux key nonce fuel (ctr + 1) rest
    have hrestFuel : rest.length ≤ fuel := by
      simp only [rest, List.length_drop, List.length_cons] at h ⊢; omega
    have hlenChunk : encChunk.length = min 16 (xs.length + 1) := by
      simp only [encChunk, chunk, ks, xorBytes_length, List.length_take, List.length_cons,
        FixedBytes.length_toList]
      exact Nat.min_eq_left (Nat.min_le_left _ _)
    have hne : encChunk ++ encRest ≠ [] := by
      intro hnil
      have := congrArg List.length hnil
      simp only [List.length_append, hlenChunk, List.length_nil] at this
      omega
    cases heq : encChunk ++ encRest with
    | nil => exact absurd heq hne
    | cons y ys =>
      simp only [gcmCtrEncryptAux]
      have htake : (y :: ys).take 16 = encChunk := by
        rw [← heq]
        by_cases h16 : 16 ≤ xs.length + 1
        · have hl : encChunk.length = 16 := by rw [hlenChunk]; omega
          rw [List.take_append_of_le_length hl.ge, List.take_of_length_le hl.le]
        · have hrestNil : rest = [] := List.drop_eq_nil_of_le (by simp; omega)
          have her : encRest = [] := by
            cases fuel <;> simp [encRest, hrestNil, gcmCtrEncryptAux]
          rw [her, List.append_nil, List.take_of_length_le (by rw [hlenChunk]; omega)]
      have hdrop : (y :: ys).drop 16 = encRest := by
        rw [← heq]
        by_cases h16 : 16 ≤ xs.length + 1
        · have hl : encChunk.length = 16 := by rw [hlenChunk]; omega
          rw [List.drop_append_of_le_length hl.ge, List.drop_eq_nil_of_le hl.le, List.nil_append]
        · have hrestNil : rest = [] := List.drop_eq_nil_of_le (by simp; omega)
          have her : encRest = [] := by
            cases fuel <;> simp [encRest, hrestNil, gcmCtrEncryptAux]
          rw [her, List.append_nil, List.drop_eq_nil_of_le (by rw [hlenChunk]; omega)]
      rw [htake, hdrop, gcmCtrEncryptAux_involutive key nonce fuel (ctr + 1) rest hrestFuel]
      have hcancel : xorBytes encChunk ks = chunk := by
        simp only [encChunk]
        exact xorBytes_cancel_right (by
          simp only [chunk, ks, List.length_take, List.length_cons, FixedBytes.length_toList]
          exact Nat.min_le_left _ _)
      rw [hcancel]
      exact List.take_append_drop 16 (x :: xs)

private theorem gcmCtrEncrypt_involutive (key : FixedBytes 32) (nonce : FixedBytes 12)
    (input : List Byte) :
    gcmCtrEncrypt key nonce (gcmCtrEncrypt key nonce input) = input := by
  unfold gcmCtrEncrypt
  rw [length_gcmCtrEncryptAux key nonce input.length 2 input le_rfl]
  exact gcmCtrEncryptAux_involutive key nonce input.length 2 input le_rfl

/-- Concrete AES-256-GCM 96-bit-nonce `NonceCipher` adapter built directly on canonical
`AES.aes256Encrypt` and `Committing.polyval` (via RFC 8452 Appendix A `bitrev128` conjugation). -/
private def aes256GcmBaseCipher :
    NonceCipher (BitVec 256) (List Byte) (List Byte) (List Byte × FixedBytes 16) (BitVec 96) where
  encrypt k pt aad nonce :=
    let keyBytes := natToFixedBytesBE 32 k.toNat
    let nonceBytes := natToFixedBytesBE 12 nonce.toNat
    let hKey := AES.aes256Encrypt keyBytes (fun _ => 0)
    let j0 := gcmCtrBlock nonceBytes 1
    let ct := gcmCtrEncrypt keyBytes nonceBytes pt
    let s := ghashViaPolyval hKey (gcmHashBlocks aad ct)
    let tag := xorFixedBytes s (AES.aes256Encrypt keyBytes j0)
    (ct, tag)
  decrypt k sealed aad nonce :=
    let keyBytes := natToFixedBytesBE 32 k.toNat
    let nonceBytes := natToFixedBytesBE 12 nonce.toNat
    let hKey := AES.aes256Encrypt keyBytes (fun _ => 0)
    let j0 := gcmCtrBlock nonceBytes 1
    let s := ghashViaPolyval hKey (gcmHashBlocks aad sealed.1)
    let expectedTag := xorFixedBytes s (AES.aes256Encrypt keyBytes j0)
    if expectedTag = sealed.2 then
      some (gcmCtrEncrypt keyBytes nonceBytes sealed.1)
    else
      none

/-- Decryption correctness for the AES-256-GCM base AEAD adapter. -/
private theorem aes256GcmBaseCipher_correct : aes256GcmBaseCipher.Correct := by
  intro k pt aad nonce
  simp only [aes256GcmBaseCipher, ↓reduceIte, gcmCtrEncrypt_involutive]

private def xaesNonce : BitVec 192 :=
  0x4142434445464748494a4b4c4d4e4f505152535455565758#192

private def xaesKey1 : BitVec 256 :=
  0x0101010101010101010101010101010101010101010101010101010101010101#256

private def xaesKey2 : BitVec 256 :=
  0x0303030303030303030303030303030303030303030303030303030303030303#256

private def xaesPt : List Byte := asciiBytes "XAES-256-GCM"

private def xaesTv2Aad : List Byte := asciiBytes "c2sp.org/XAES-256-GCM"

private def xaesTv1Ct : List Byte :=
  [0xce, 0x54, 0x6e, 0xf6, 0x3c, 0x9c, 0xc6, 0x07, 0x65, 0x92, 0x36, 0x09]

private def xaesTv1Tag : List Byte :=
  [0xb3, 0x3a, 0x9a, 0x19, 0x74, 0xe9, 0x6e, 0x52,
   0xda, 0xf2, 0xfc, 0xf7, 0x07, 0x5e, 0x22, 0x71]

private def xaesTv2Ct : List Byte :=
  [0x98, 0x6e, 0xc1, 0x83, 0x25, 0x93, 0xdf, 0x54, 0x43, 0xa1, 0x79, 0x43]

private def xaesTv2Tag : List Byte :=
  [0x7f, 0xd0, 0x83, 0xbf, 0x3f, 0xdb, 0x41, 0xab,
   0xd7, 0x40, 0xa2, 0x1f, 0x71, 0xeb, 0x76, 0x9d]

/-- Official `c2sp.org/XAES-256-GCM` Test Vectors 1 & 2 KDF checks: `splitNonce`, `blockM1`,
`blockM2`, `dbl` on both `MSB₁(L) = 0` and `MSB₁(L) = 1`, and exact 256-bit `xaesSubkey` on
canonical `AES.aes256Encrypt`. -/
theorem xaes256gcm_kdf_vectors :
    splitNonce xaesNonce =
      (0x4142434445464748494a4b4c#96, 0x4d4e4f505152535455565758#96) ∧
    blockM1 (splitNonce xaesNonce).1 = 0x000158004142434445464748494a4b4c#128 ∧
    blockM2 (splitNonce xaesNonce).1 = 0x000258004142434445464748494a4b4c#128 ∧
    aes256BitVec xaesKey1 0#128 = 0x7298caa565031eadc6ce23d23ea66378#128 ∧
    dbl 0x7298caa565031eadc6ce23d23ea66378#128 = 0xe531954aca063d5b8d9c47a47d4cc6f0#128 ∧
    aes256BitVec xaesKey2 0#128 = 0x91c08762876dccf9ba204a33768fa5fe#128 ∧
    dbl 0x91c08762876dccf9ba204a33768fa5fe#128 = 0x23810ec50edb99f374409466ed1f4b7b#128 ∧
    xaesSubkey aes256BitVec xaesKey1 (splitNonce xaesNonce).1 =
      0xc8612c9ed53fe43e8e005b828a1631a0bbcb6ab2f46514ec4f439fcfd0fa969b#256 ∧
    xaesSubkey aes256BitVec xaesKey2 (splitNonce xaesNonce).1 =
      0xe9c621d4cdd9b11b00a6427ad7e559aeedd66b3857646677748f8ca796cb3fd8#256 := by
  decide +kernel

private def xaesTv1H : List Byte :=
  [0x7f, 0x4f, 0xa7, 0x60, 0x02, 0x25, 0x8f, 0xc1,
   0x42, 0x34, 0xfe, 0x2f, 0xdd, 0x2a, 0x26, 0x09]

private def xaesTv1Mask : List Byte :=
  [0x1b, 0x2b, 0x14, 0xee, 0xaf, 0x4d, 0xc5, 0x4b,
   0x72, 0xbc, 0x3b, 0xfa, 0x37, 0x0b, 0x01, 0x77]

private def xaesTv1FlipMask : List Byte :=
  [0x23, 0x0e, 0x4b, 0xde, 0x37, 0x7a, 0xa9, 0xff,
   0xa1, 0xb0, 0xb0, 0x67, 0x88, 0x64, 0x88, 0x29]

private def xaesTv2H : List Byte :=
  [0xd0, 0xcf, 0xc3, 0xf3, 0xf2, 0x0e, 0xfd, 0x2a,
   0xf8, 0x4f, 0x35, 0x3b, 0xff, 0x49, 0x12, 0xf3]

private def xaesTv2Mask : List Byte :=
  [0xf4, 0xd3, 0xb8, 0x9d, 0x54, 0x6e, 0xdb, 0xb9,
   0x0e, 0xb6, 0xa1, 0x6f, 0x58, 0x2e, 0x2a, 0xaa]

private def xaesTv2FlipMask : List Byte :=
  [0xb3, 0x20, 0x1d, 0xf8, 0x41, 0x56, 0xc5, 0xba,
   0xde, 0x53, 0xc5, 0x53, 0xd9, 0x6e, 0x8f, 0x76]

/-- Official `c2sp.org/XAES-256-GCM` Test Vector 1 (`K = 0x01^32`, `N = "ABCDEFGHIJKLMNOPQRSTUVWX"`,
`pt = "XAES-256-GCM"`, `aad = ""`): end-to-end `xaes256GcmCipher` encrypt, decrypt, and 1-bit
tamper rejection on ciphertext, tag, AAD, and nonce. -/
theorem xaes256gcm_tv1_end_to_end :
    let cipher := xaes256GcmCipher aes256BitVec aes256GcmBaseCipher
    let sealed := cipher.encrypt xaesKey1 xaesPt [] xaesNonce
    sealed.1 = xaesTv1Ct ∧
    sealed.2.toList = xaesTv1Tag ∧
    cipher.decrypt xaesKey1 (xaesTv1Ct, ofBytes xaesTv1Tag) [] xaesNonce = some xaesPt ∧
    cipher.decrypt xaesKey1 (flipFirstByte xaesTv1Ct, ofBytes xaesTv1Tag) [] xaesNonce = none ∧
    cipher.decrypt xaesKey1 (xaesTv1Ct, flipFirstFixedByte (ofBytes xaesTv1Tag)) [] xaesNonce =
      none ∧
    cipher.decrypt xaesKey1 (xaesTv1Ct, ofBytes xaesTv1Tag) [0x01] xaesNonce = none ∧
    cipher.decrypt xaesKey1 (xaesTv1Ct, ofBytes xaesTv1Tag) [] (xaesNonce ^^^ 1#192) = none := by
  let kx1 : BitVec 256 := 0xc8612c9ed53fe43e8e005b828a1631a0bbcb6ab2f46514ec4f439fcfd0fa969b#256
  have hsub1 : xaesSubkey aes256BitVec xaesKey1 (splitNonce xaesNonce).1 = kx1 :=
    xaes256gcm_kdf_vectors.2.2.2.2.2.2.2.1
  have hsplit : splitNonce (xaesNonce ^^^ 1#192) =
      ((splitNonce xaesNonce).1, (splitNonce xaesNonce).2 ^^^ 1#96) := by
    decide
  have hHList : (AES.aes256Encrypt (natToFixedBytesBE 32 kx1.toNat) (fun _ => 0)).toList =
      xaesTv1H := by
    decide +kernel
  have hH := fixedBytes_eq_ofBytes_of_toList_eq hHList
  have hMaskList : (AES.aes256Encrypt (natToFixedBytesBE 32 kx1.toNat)
      (gcmCtrBlock (natToFixedBytesBE 12 (splitNonce xaesNonce).2.toNat) 1)).toList =
      xaesTv1Mask := by
    decide +kernel
  have hMask := fixedBytes_eq_ofBytes_of_toList_eq hMaskList
  have hFMaskList : (AES.aes256Encrypt (natToFixedBytesBE 32 kx1.toNat)
      (gcmCtrBlock (natToFixedBytesBE 12 ((splitNonce xaesNonce).2 ^^^ 1#96).toNat) 1)).toList =
      xaesTv1FlipMask := by
    decide +kernel
  have hFMask := fixedBytes_eq_ofBytes_of_toList_eq hFMaskList
  have hct : gcmCtrEncrypt (natToFixedBytesBE 32 kx1.toNat)
      (natToFixedBytesBE 12 (splitNonce xaesNonce).2.toNat) xaesPt = xaesTv1Ct := by
    decide +kernel
  have hpt : gcmCtrEncrypt (natToFixedBytesBE 32 kx1.toNat)
      (natToFixedBytesBE 12 (splitNonce xaesNonce).2.toNat) xaesTv1Ct = xaesPt := by
    rw [← hct, gcmCtrEncrypt_involutive]
  dsimp only
  simp only [xaes256GcmCipher_encrypt, xaes256GcmCipher_decrypt, hsplit, hsub1,
    aes256GcmBaseCipher]
  rw [hH, hMask, hFMask, hct, hpt]
  decide +kernel

/-- Official `c2sp.org/XAES-256-GCM` Test Vector 2 (`K = 0x03^32`, `N = "ABCDEFGHIJKLMNOPQRSTUVWX"`,
`pt = "XAES-256-GCM"`, `aad = "c2sp.org/XAES-256-GCM"`): end-to-end `xaes256GcmCipher` encrypt,
decrypt, and 1-bit tamper rejection on ciphertext, tag, AAD, and nonce. -/
theorem xaes256gcm_tv2_end_to_end :
    let cipher := xaes256GcmCipher aes256BitVec aes256GcmBaseCipher
    let sealed := cipher.encrypt xaesKey2 xaesPt xaesTv2Aad xaesNonce
    sealed.1 = xaesTv2Ct ∧
    sealed.2.toList = xaesTv2Tag ∧
    cipher.decrypt xaesKey2 (xaesTv2Ct, ofBytes xaesTv2Tag) xaesTv2Aad xaesNonce = some xaesPt ∧
    cipher.decrypt xaesKey2 (flipFirstByte xaesTv2Ct, ofBytes xaesTv2Tag) xaesTv2Aad xaesNonce =
      none ∧
    cipher.decrypt xaesKey2 (xaesTv2Ct, flipFirstFixedByte (ofBytes xaesTv2Tag)) xaesTv2Aad
      xaesNonce = none ∧
    cipher.decrypt xaesKey2 (xaesTv2Ct, ofBytes xaesTv2Tag) (flipFirstByte xaesTv2Aad)
      xaesNonce = none ∧
    cipher.decrypt xaesKey2 (xaesTv2Ct, ofBytes xaesTv2Tag) xaesTv2Aad (xaesNonce ^^^ 1#192) =
      none := by
  let kx2 : BitVec 256 := 0xe9c621d4cdd9b11b00a6427ad7e559aeedd66b3857646677748f8ca796cb3fd8#256
  have hsub2 : xaesSubkey aes256BitVec xaesKey2 (splitNonce xaesNonce).1 = kx2 :=
    xaes256gcm_kdf_vectors.2.2.2.2.2.2.2.2
  have hsplit : splitNonce (xaesNonce ^^^ 1#192) =
      ((splitNonce xaesNonce).1, (splitNonce xaesNonce).2 ^^^ 1#96) := by
    decide
  have hHList : (AES.aes256Encrypt (natToFixedBytesBE 32 kx2.toNat) (fun _ => 0)).toList =
      xaesTv2H := by
    decide +kernel
  have hH := fixedBytes_eq_ofBytes_of_toList_eq hHList
  have hMaskList : (AES.aes256Encrypt (natToFixedBytesBE 32 kx2.toNat)
      (gcmCtrBlock (natToFixedBytesBE 12 (splitNonce xaesNonce).2.toNat) 1)).toList =
      xaesTv2Mask := by
    decide +kernel
  have hMask := fixedBytes_eq_ofBytes_of_toList_eq hMaskList
  have hFMaskList : (AES.aes256Encrypt (natToFixedBytesBE 32 kx2.toNat)
      (gcmCtrBlock (natToFixedBytesBE 12 ((splitNonce xaesNonce).2 ^^^ 1#96).toNat) 1)).toList =
      xaesTv2FlipMask := by
    decide +kernel
  have hFMask := fixedBytes_eq_ofBytes_of_toList_eq hFMaskList
  have hct : gcmCtrEncrypt (natToFixedBytesBE 32 kx2.toNat)
      (natToFixedBytesBE 12 (splitNonce xaesNonce).2.toNat) xaesPt = xaesTv2Ct := by
    decide +kernel
  have hpt : gcmCtrEncrypt (natToFixedBytesBE 32 kx2.toNat)
      (natToFixedBytesBE 12 (splitNonce xaesNonce).2.toNat) xaesTv2Ct = xaesPt := by
    rw [← hct, gcmCtrEncrypt_involutive]
  dsimp only
  simp only [xaes256GcmCipher_encrypt, xaes256GcmCipher_decrypt, hsplit, hsub2,
    aes256GcmBaseCipher]
  rw [hH, hMask, hFMask, hct, hpt]
  decide +kernel

/-- Direct linkage of `correct_xaes256GcmCipher` and `prfAdvantage_xaesSubkey_le` on the concrete
`AES.aes256Encrypt` + `aes256GcmBaseCipher` instantiation (with non-vacuous `q = 1` KDF switching
and zero-block collision loss `< 1`). -/
theorem xaes256gcm_correct_and_kdf_security_linkage
    {q : ℕ} {A : PRF.Adversary (BitVec 96) (BitVec 256)} (hQ : A.IsQueryBounded q) :
    (xaes256GcmCipher aes256BitVec aes256GcmBaseCipher).Correct ∧
    (PRF.advantage (xaesSubkey aes256BitVec) A ≤
      PRP.advantage aes256BitVecPerm (xaesKdfToBlockCipher A) +
        ((2 * q + 1).choose 2 : ℝ≥0) / 2 ^ 128 + (2 * q : ℝ≥0) / 2 ^ 128) ∧
    (((2 * 1 + 1).choose 2 : ℝ≥0) / 2 ^ 128 + (2 * (1 : ℕ) : ℝ≥0) / 2 ^ 128 < 1) := by
  have hc : (2 * 1 + 1).choose 2 = 3 := by decide
  have hlt : ((2 * 1 + 1).choose 2 : ℝ≥0) / 2 ^ 128 + (2 * (1 : ℕ) : ℝ≥0) / 2 ^ 128 < 1 := by
    rw [hc]
    exact_mod_cast (by norm_num : (3 : ℝ) / 2 ^ 128 + 2 * (1 : ℝ) / 2 ^ 128 < 1)
  exact ⟨correct_xaes256GcmCipher aes256GcmBaseCipher_correct,
    prfAdvantage_xaesSubkey_le aes256BitVecPerm hQ, hlt⟩

/-! ### 3. `c2sp.org/age` STREAM concrete nonce vectors, chunk boundaries, and theorem linkage -/

/-- `c2sp.org/age` STREAM `ageStreamNonce` concrete 12-byte vectors: chunk 0 non-final/final,
chunk 1, chunk 256 big-endian carry, and `ageMaxChunks - 1` (`2^88 - 1`) max-byte boundary. -/
theorem age_stream_nonce_vectors :
    (ageStreamNonce 0 false).toList = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ∧
    (ageStreamNonce 0 true).toList = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] ∧
    (ageStreamNonce 1 false).toList = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] ∧
    (ageStreamNonce 256 false).toList = [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0] ∧
    (ageStreamNonce 256 true).toList = [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] ∧
    (ageStreamNonce (ageMaxChunks - 1) false).toList =
      [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x00] ∧
    (ageStreamNonce (ageMaxChunks - 1) true).toList =
      [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x01] := by
  decide +kernel

/-- `c2sp.org/age` STREAM `ageStreamChunkValid` acceptance and rejection boundaries:
empty chunk 0 final is accepted, empty non-zero final chunk is rejected, non-final chunks require
exact `ageChunkSize` (`65536` bytes), and chunks exceeding `ageChunkSize` (`65537` bytes) are
rejected. -/
theorem age_stream_chunk_valid_boundaries :
    ageStreamChunkValid 0 true [] = true ∧
    ageStreamChunkValid 1 true [] = false ∧
    ageStreamChunkValid 0 true [0x41] = true ∧
    ageStreamChunkValid 0 false [0x41] = false ∧
    ageStreamChunkValid 0 false (List.replicate ageChunkSize 0x41) = true ∧
    ageStreamChunkValid 1 true (List.replicate ageChunkSize 0x41) = true ∧
    ageStreamChunkValid 0 true (List.replicate (ageChunkSize + 1) 0x41) = false ∧
    ageStreamChunkValid 0 false (List.replicate (ageChunkSize + 1) 0x41) = false := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · simp [ageStreamChunkValid]
  · simp [ageStreamChunkValid]
  · simp [ageStreamChunkValid]
  · simp [ageStreamChunkValid]

/-- Direct linkage of `ageStreamNonce_injective`, `ageStreamConfig_framingInjective`, and
`ageStreamConfig_validChunks_nonempty_last` at concrete STREAM chunk indices including the
`ageMaxChunks - 1` boundary. -/
theorem age_stream_injectivity_and_framing_linkage :
    ageStreamNonce 0 false ≠ ageStreamNonce 0 true ∧
    ageStreamNonce 256 true ≠ ageStreamNonce (ageMaxChunks - 1) true ∧
    ageStreamConfig.FramingInjective ∧
    (∀ tail : List Byte,
      ageStreamConfig.validChunks [List.replicate ageChunkSize 0x41, tail] = true →
      tail ≠ []) := by
  refine ⟨fun h => Bool.noConfusion (ageStreamNonce_injective (by decide) (by decide) h).2,
    fun h => absurd (ageStreamNonce_injective (by decide) (by decide) h).1 (by decide),
    ageStreamConfig_framingInjective,
    fun tail hvalid => ?_⟩
  simpa using ageStreamConfig_validChunks_nonempty_last hvalid (by simp)

end CslibFrontierTests.Vectors.C2SPAeadAndPrg
