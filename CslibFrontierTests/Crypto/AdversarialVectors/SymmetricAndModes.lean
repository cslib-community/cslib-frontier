/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.Encryption.NonceCTR
public import CslibFrontier.Crypto.Primitives.BlockCipher.AES.Canright
public import CslibFrontier.Crypto.Primitives.BlockCipher.ECB
public import CslibFrontier.Crypto.Primitives.BlockCipher.LengthPrependedCBCMAC

/-!
# Wycheproof-style adversarial edge-case vectors: AES, block-cipher modes, and CBC-MAC

Kernel-checked adversarial edge-case theorems for the AES S-box and Canright tower-field RTL,
ECB/CBC/OFB/CFB/CTR modes of operation, nonce-based CTR mode, plain CBC-MAC forgery attacks, and
length-prepended CBC-MAC defenses, covering all six Wycheproof failure categories:

1. **Non-canonical lengths & malformed encodings:** ECB unequal-length and duplicate-block
   rejection, non-canonical byte inputs `≥ 256` to `AES.sbox` / `Canright.sbox`, and CBC-MAC
   zero-padding ambiguity (`[true]` vs. `[true, false]`).
2. **Truncated & oversized inputs:** ECB block-limit rejection, dropped ciphertext blocks showing
   CBC/CFB resynchronization vs. OFB permanent desynchronization, and empty-message round trips.
3. **Empty / zero / all-ones edge cases:** `AES.inv 0 = 0`, `AES.sbox 0x00 = 0x63`, zero-output
   preimage `AES.sbox 0x52 = 0x00`, `AES.sbox 0xff = 0x16`, exhaustive absence of fixed points and
   opposite fixed points over all 256 bytes, and all-zero / all-ones IV and plaintext vectors.
4. **1-bit & 1-byte tamper / avalanche checks:** AES S-box 1-bit transitions, CTR/OFB targeted
   single-bit malleability, CBC next-block bit-flip propagation, CFB self-synchronizing corruption,
   and 1-bit message/nonce tamper in `nonceCTRCipher` and `lengthPrependedCbcMac`.
5. **Domain-separation & framing collision attacks:** ECB repeated-block leakage, OFB same-IV
   two-time-pad cancellation, unscaled nonce-CTR counter-interval overlap, all six classic CBC-MAC
   relaxation forgeries (extension, splicing, leaked intermediate tags, random IV, appended length,
   zero padding), and the concrete length-prepended CBC-MAC defense defeating extension forgery.
6. **Boundary overflows & modular wraparound:** `GF(2^8)` MSB reduction `mul 0x80 0x02 = 0x1b`,
   `AES.sbox` / `Canright.sbox` modulo-256 wraparound, `additiveModeCipher` modular cancellation,
   and `nonceCTRCounter` exact wraparound collision at block index `2 ^ (n - s)`.
-/

public section

namespace CslibFrontierTests.Crypto.AdversarialVectors.SymmetricAndModes

open Cslib Cslib.Crypto Cslib.Crypto.AES

/-! ## AES S-box & Canright RTL edge cases -/

/-- Zero, zero-preimage (`0x52`), and all-ones (`0xff`) AES S-box boundaries and their exact
inverses under Canright's tower-field RTL (`Canright.invSbox`). -/
theorem aes_sbox_zero_and_allOnes_edges :
    AES.inv 0 = 0 ∧
      AES.sbox 0x00 = 0x63 ∧
      AES.sbox 0x52 = 0x00 ∧
      AES.sbox 0xff = 0x16 ∧
      Canright.invSbox 0x63 = 0x00 ∧
      Canright.invSbox 0x00 = 0x52 ∧
      Canright.invSbox 0x16 = 0xff := by
  decide +kernel

/-- Exhaustive kernel check over all 256 byte values: the AES S-box has neither fixed points
(`sbox b = b`) nor opposite fixed points (`sbox b = b ^^^ 0xff`). -/
theorem aes_sbox_no_fixed_or_opposite_fixed_points :
    (List.range 256).all (fun b => AES.sbox b != b && AES.sbox b != (b ^^^ 0xff)) = true := by
  decide +kernel

/-- Non-canonical inputs `≥ 256` wrap silently modulo `256` in `AES.mul`, `AES.sbox`, and
`Canright.sbox`. -/
theorem aes_sbox_modular_wraparound_nonCanonical :
    AES.sbox 0x100 = AES.sbox 0x00 ∧
      AES.sbox 0x153 = AES.sbox 0x53 ∧
      Canright.sbox 0x1ff = Canright.sbox 0xff ∧
      AES.mul 0x100 0x53 = 0 := by
  decide +kernel

/-- Single-bit input flips across key byte boundaries (`0x00`/`0x01`, `0x52`/`0x53`, `0x7f`/`0x80`,
`0xfe`/`0xff`) alter the AES S-box output and agree exactly with Canright's forward and inverse
paths. -/
theorem aes_sbox_singleBit_avalanche_and_canright_agreement :
    AES.sbox 0x00 ≠ AES.sbox 0x01 ∧
      AES.sbox 0x52 ≠ AES.sbox 0x53 ∧
      AES.sbox 0x7f ≠ AES.sbox 0x80 ∧
      AES.sbox 0xfe ≠ AES.sbox 0xff ∧
      Canright.sbox 0x53 = 0xed ∧
      Canright.invSbox (Canright.sbox 0x53) = 0x53 ∧
      Canright.sbox 0x7f = 0xd2 ∧
      Canright.sbox 0x80 = 0xcd := by
  decide +kernel

/-- `GF(2^8)` boundary multiplication: MSB overflow reduces modulo `x^8 + x^4 + x^3 + x + 1`
(`0x1b`), `0x53 * 0xca = 1`, and FIPS 197 §4.2's `0x57 * 0x83 = 0xc1`. -/
theorem aes_gf256_mul_boundary_reduction :
    AES.mul 0x00 0xff = 0 ∧
      AES.mul 0x01 0xff = 0xff ∧
      AES.mul 0x80 0x02 = 0x1b ∧
      AES.mul 0x53 0xca = 1 ∧
      AES.mul 0x57 0x83 = 0xc1 := by
  decide +kernel

/-- Canright tower-field zero/all-ones and modular-wraparound edge cases in `inv4`, `inv8`, `mul4`,
and `mvm`. -/
theorem aes_canright_towerField_edges_and_wraparound :
    Canright.inv4 0 = 0 ∧
      Canright.inv8 0 = 0 ∧
      Canright.mul4 0 0xf = 0 ∧
      Canright.mvm 0x00 Canright.A2X = 0 ∧
      Canright.mvm 0x100 Canright.A2X = 0 ∧
      Canright.mvm 0x1ff Canright.A2X = Canright.mvm 0xff Canright.A2X := by
  decide +kernel

/-! ## Concrete 4-bit block permutation fixture for mode and CBC-MAC checks -/

/-- Fixed 4-bit mixing constant `1010₂`. -/
def mask4 : BitString 4 := ![true, false, true, false]

/-- Concrete 4-bit block permutation combining cyclic bit rotation with XOR by `mask4` so that
single-bit perturbations in ciphertexts diffuse across bit positions under CBC/CFB chaining. -/
def rotXorPerm4 : Equiv.Perm (BitString 4) where
  toFun x := (fun i : Fin 4 => x ⟨(i.val + 1) % 4, Nat.mod_lt _ (by decide)⟩) + mask4
  invFun y := fun i : Fin 4 => (y + mask4) ⟨(i.val + 3) % 4, Nat.mod_lt _ (by decide)⟩
  left_inv x := by
    funext i
    have hadd : ((i.val + 3) % 4 + 1) % 4 = i.val := by omega
    have hidx : (⟨((i.val + 3) % 4 + 1) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = i :=
      Fin.ext hadd
    have hbool : ∀ b : Bool, b + b = false := by decide
    have hzero : ∀ b : Bool, b + false = b := by decide
    change (x ⟨((i.val + 3) % 4 + 1) % 4, _⟩ + mask4 ⟨(i.val + 3) % 4, _⟩) +
      mask4 ⟨(i.val + 3) % 4, _⟩ = x i
    rw [add_assoc, hbool, hzero]
    exact congrArg x hidx
  right_inv y := by
    funext i
    have hadd : ((i.val + 1) % 4 + 3) % 4 = i.val := by omega
    have hbool : ∀ b : Bool, b + b = false := by decide
    have hzero : ∀ b : Bool, b + false = b := by decide
    have h : (y + mask4) ⟨((i.val + 1) % 4 + 3) % 4, Nat.mod_lt _ (by decide)⟩ = (y + mask4) i :=
      congrArg (y + mask4) (Fin.ext hadd)
    change (y + mask4) ⟨((i.val + 1) % 4 + 3) % 4, _⟩ + mask4 i = y i
    rw [h]
    change (y i + mask4 i) + mask4 i = y i
    rw [add_assoc, hbool, hzero]

/-- Concrete 4-bit block `0001₂`. -/
def blk1 : BitString 4 := ![false, false, false, true]

/-- Concrete 4-bit block `0110₂`. -/
def blk2 : BitString 4 := ![false, true, true, false]

/-- Concrete 4-bit block `1101₂`. -/
def blk3 : BitString 4 := ![true, true, false, true]

/-- Concrete 4-bit counter schedule advancing the initial counter modulo `2 ^ 4`. -/
def modCounter4 (iv : BitString 4) (j : ℕ) : BitString 4 :=
  (BitString.equivFin 4).symm
    ⟨((BitString.equivFin 4 iv).val + j) % 16, Nat.mod_lt _ (by decide)⟩

/-! ## ECB admissibility and repeated-block leakage -/

/-- ECB challenge admissibility rejects mismatched lengths and oversized messages above `ℓ = 2`,
accepts empty pairs, and `distinctAdmissible` rejects duplicate-block challenges `[0, 0]`. -/
theorem ecb_admissible_boundaries :
    ECB.admissible 2 ([] : List (BitString 4)) [] = true ∧
      ECB.admissible 2 [0] [0, 0] = false ∧
      ECB.admissible 2 [0, 0, 0] [0, 0, 0] = false ∧
      ECB.admissible 2 [0, 0] [0, blk1] = true ∧
      ECB.distinctAdmissible 2 [0, 0] [0, blk1] = false ∧
      ECB.distinctAdmissible 2 [0, blk1] [blk1, blk2] = true := by
  decide

/-- ECB repeated-block leakage: encrypting `[0, 0]` under `rotXorPerm4` yields two identical
ciphertext blocks while `[0, blk1]` yields two distinct ciphertext blocks. -/
theorem ecb_repeated_block_distinguishable :
    let c0 := [0, 0].map (⇑rotXorPerm4)
    let c1 := [0, blk1].map (⇑rotXorPerm4)
    c0[0]? = c0[1]? ∧ c1[0]? ≠ c1[1]? := by
  decide

/-! ## CBC, OFB, CFB, and CTR tamper, truncation, and IV-reuse vectors -/

/-- Empty, all-zero, and all-ones plaintexts and IVs round-trip across CBC, OFB, CFB, and CTR
under `rotXorPerm4`. -/
theorem modes_empty_zero_allOnes_roundTrip :
    cbcDecryptBlocks rotXorPerm4.symm 0 (cbcEncryptBlocks rotXorPerm4 0 []) = [] ∧
      cbcDecryptBlocks rotXorPerm4.symm 1 (cbcEncryptBlocks rotXorPerm4 1 [0, 1]) = [0, 1] ∧
      ofbDecryptBlocks rotXorPerm4 0 (ofbEncryptBlocks rotXorPerm4 0 [0, 1]) = [0, 1] ∧
      cfbDecryptBlocks rotXorPerm4 1 (cfbEncryptBlocks rotXorPerm4 1 [0, 1]) = [0, 1] ∧
      ctrDecryptBlocks rotXorPerm4 modCounter4 1
        (ctrEncryptBlocks rotXorPerm4 modCounter4 1 [0, 1]) = [0, 1] := by
  decide

/-- Unauthenticated CTR/OFB single-bit malleability: flipping bit `0` of ciphertext block `1`
flips bit `0` of decrypted plaintext block `1` while leaving every other bit and block intact under
both CTR and OFB. -/
theorem ctr_ofb_singleBit_malleability :
    let iv : BitString 4 := blk1
    let cCtr := ctrEncryptBlocks rotXorPerm4 modCounter4 iv [blk1, blk2, blk3]
    let cOfb := ofbEncryptBlocks rotXorPerm4 iv [blk1, blk2, blk3]
    let sCtr : ℕ → BitString 4 := fun j => if j = 0 then iv else cCtr.getD (j - 1) 0
    let sOfb : ℕ → BitString 4 := fun j => if j = 0 then iv else cOfb.getD (j - 1) 0
    let tCtr := flipCipherBlockBit sCtr 1 0
    let tOfb := flipCipherBlockBit sOfb 1 0
    maskBlockDecrypt (ctrBlockMask rotXorPerm4 modCounter4) iv tCtr 1 0 = !(blk1 0) ∧
      (∀ k : Fin 4, k ≠ 0 →
        maskBlockDecrypt (ctrBlockMask rotXorPerm4 modCounter4) iv tCtr 1 k = blk1 k) ∧
      maskBlockDecrypt (ctrBlockMask rotXorPerm4 modCounter4) iv tCtr 2 = blk2 ∧
      maskBlockDecrypt (ctrBlockMask rotXorPerm4 modCounter4) iv tCtr 3 = blk3 ∧
      maskBlockDecrypt (ofbBlockMask rotXorPerm4) iv tOfb 1 0 = !(blk1 0) ∧
      (∀ k : Fin 4, k ≠ 0 →
        maskBlockDecrypt (ofbBlockMask rotXorPerm4) iv tOfb 1 k = blk1 k) ∧
      maskBlockDecrypt (ofbBlockMask rotXorPerm4) iv tOfb 2 = blk2 ∧
      maskBlockDecrypt (ofbBlockMask rotXorPerm4) iv tOfb 3 = blk3 := by
  decide

/-- CBC single-bit ciphertext tamper: flipping bit `0` of ciphertext block `1` corrupts block `1`,
flips bit `0` (and no other bit) of decrypted block `2`, and leaves block `3` unchanged. -/
theorem cbc_singleBit_tamper_propagation :
    let iv : BitString 4 := blk1
    let cs := cbcEncryptBlocks rotXorPerm4 iv [blk1, blk2, blk3]
    let stream : ℕ → BitString 4 := fun j => if j = 0 then iv else cs.getD (j - 1) 0
    let tampered := flipCipherBlockBit stream 1 0
    cbcBlockDecrypt rotXorPerm4.symm tampered 1 ≠ blk1 ∧
      cbcBlockDecrypt rotXorPerm4.symm tampered 2 0 = !(blk2 0) ∧
      (∀ k : Fin 4, k ≠ 0 → cbcBlockDecrypt rotXorPerm4.symm tampered 2 k = blk2 k) ∧
      cbcBlockDecrypt rotXorPerm4.symm tampered 3 = blk3 := by
  decide

/-- CBC IV single-bit malleability: flipping bit `0` of the IV flips only bit `0` of decrypted
plaintext block `0` while leaving every other bit and subsequent plaintext blocks untouched. -/
theorem cbc_iv_singleBit_malleability :
    let iv : BitString 4 := blk1
    let iv' : BitString 4 := fun i => if i = 0 then !(iv 0) else iv i
    let cs := cbcEncryptBlocks rotXorPerm4 iv [blk1, blk2, blk3]
    let dec := cbcDecryptBlocks rotXorPerm4.symm iv' cs
    (dec.getD 0 0) 0 = !(blk1 0) ∧
      (∀ k : Fin 4, k ≠ 0 → (dec.getD 0 0) k = blk1 k) ∧
      dec.getD 1 0 = blk2 ∧
      dec.getD 2 0 = blk3 := by
  decide

/-- CFB single-bit ciphertext tamper: flipping bit `0` of ciphertext block `1` flips only bit `0`
of plaintext block `1`, corrupts plaintext block `2`, and leaves block `3` unchanged. -/
theorem cfb_singleBit_tamper_propagation :
    let iv : BitString 4 := blk1
    let cs := cfbEncryptBlocks rotXorPerm4 iv [blk1, blk2, blk3]
    let stream : ℕ → BitString 4 := fun j => if j = 0 then iv else cs.getD (j - 1) 0
    let tampered := flipCipherBlockBit stream 1 0
    cfbBlockDecrypt rotXorPerm4 tampered 1 0 = !(blk1 0) ∧
      (∀ k : Fin 4, k ≠ 0 → cfbBlockDecrypt rotXorPerm4 tampered 1 k = blk1 k) ∧
      cfbBlockDecrypt rotXorPerm4 tampered 2 ≠ blk2 ∧
      cfbBlockDecrypt rotXorPerm4 tampered 3 = blk3 := by
  decide

/-- Dropped-block truncation contrast: dropping ciphertext block `1` allows CBC and CFB to
resynchronize on block `2` (recovering original plaintext block `3`), whereas OFB permanently
desynchronizes block `2`. -/
theorem dropped_block_cbc_cfb_resync_vs_ofb_desync :
    let iv : BitString 4 := blk1
    let cCbc := cbcEncryptBlocks rotXorPerm4 iv [blk1, blk2, blk3]
    let cCfb := cfbEncryptBlocks rotXorPerm4 iv [blk1, blk2, blk3]
    let cOfb := ofbEncryptBlocks rotXorPerm4 iv [blk1, blk2, blk3]
    let sCbc : ℕ → BitString 4 := fun j => if j = 0 then iv else cCbc.getD (j - 1) 0
    let sCfb : ℕ → BitString 4 := fun j => if j = 0 then iv else cCfb.getD (j - 1) 0
    let sOfb : ℕ → BitString 4 := fun j => if j = 0 then iv else cOfb.getD (j - 1) 0
    cbcBlockDecrypt rotXorPerm4.symm (dropCipherBlock sCbc 1) 2 = blk3 ∧
      cfbBlockDecrypt rotXorPerm4 (dropCipherBlock sCfb 1) 2 = blk3 ∧
      maskBlockDecrypt (ofbBlockMask rotXorPerm4) iv (dropCipherBlock sOfb 1) 2 ≠ blk3 := by
  decide

/-- OFB same-IV reuse catastrophe: XORing two ciphertexts produced under the same IV cancels the
keystream identically and recovers the XOR of the underlying plaintexts. -/
theorem ofb_sameIV_keystream_cancellation :
    let m1 := [blk1, blk2]
    let m2 := [blk2, blk3]
    List.zipWith (· + ·) (ofbEncryptBlocks rotXorPerm4 0 m1)
      (ofbEncryptBlocks rotXorPerm4 0 m2) = List.zipWith (· + ·) m1 m2 := by
  decide

/-- Modular-addition IV attack (`additiveModeCipher` over `ZMod 16` with step `δ = 1`): the
zero-query distinguisher rejects `(0, 0)` and accepts `(0, -1)` (i.e. `(0, 15)`). -/
theorem additiveMode_modular_distinguisher :
    additiveModeDistinguisher (additiveModeCipher (id : ZMod 16 → ZMod 16) 1 5 0 0) = false ∧
      additiveModeDistinguisher (additiveModeCipher (id : ZMod 16 → ZMod 16) 1 5 0 (-1)) =
        true := by
  decide

/-! ## Nonce-CTR overlap and counter-wraparound boundaries -/

/-- Unscaled nonce-CTR counter-overlap attack: using the nonce directly as the initial counter
makes block `1` of nonce `0` collide with block `0` of nonce `1`, so XORing those ciphertext
blocks leaks `m0[1] ⊕ m1[0]` directly. -/
theorem unscaledNonceCTR_counterOverlap_collision :
    let f : List Bool → List Bool → List Bool := fun k x => List.zipWith Bool.xor k x
    let k : List Bool := [true, false, true, false]
    let n0 : List Bool := [false, false, false, false]
    let n1 : List Bool := [true, false, false, false]
    let m0 : List Bool := [false, false, false, false, true, true, false, false]
    let m1 : List Bool := [true, false, true, false, false, false, false, false]
    let c0 := (unscaledNonceCTRCipher f 4).encrypt k m0 () n0
    let c1 := (unscaledNonceCTRCipher f 4).encrypt k m1 () n1
    ctrWordCounter 4 n0 1 = ctrWordCounter 4 n1 0 ∧
      List.zipWith Bool.xor (c0.drop 4) (c1.take 4) =
        List.zipWith Bool.xor (m0.drop 4) (m1.take 4) := by
  decide

/-- Scaled nonce-CTR counter wraparound: at `n = 4, s = 2` (2-bit nonce, 2-bit block counter),
offsets `0..3` are pairwise distinct, while offset `4 = 2 ^ (n - s)` silently wraps to offset `0`
and reuses the initial counter block. -/
theorem scaledNonceCTR_blockOffset_wraparound :
    let nonce : List Bool := [true, false]
    ([0, 1, 2, 3].map (nonceCTRCounter 4 2 nonce)).Nodup ∧
      nonceCTRCounter 4 2 nonce 4 = nonceCTRCounter 4 2 nonce 0 := by
  decide

/-- Scaled `nonceCTRCipher` handles empty, zero-nonce, and all-ones-nonce inputs cleanly, and
flipping a single nonce bit alters the ciphertext. -/
theorem scaledNonceCTR_empty_and_nonceTamper :
    let f : List Bool → List Bool → List Bool := fun k x => List.zipWith Bool.xor k x
    let k : List Bool := [true, false, true, false]
    let m : List Bool := [true, true, false, false]
    (nonceCTRCipher f 4 2).decrypt k ((nonceCTRCipher f 4 2).encrypt k [] () [false, false]) ()
        [false, false] = some [] ∧
      (nonceCTRCipher f 4 2).decrypt k ((nonceCTRCipher f 4 2).encrypt k m () [true, true]) ()
        [true, true] = some m ∧
      (nonceCTRCipher f 4 2).encrypt k m () [false, false] ≠
        (nonceCTRCipher f 4 2).encrypt k m () [true, false] := by
  decide

/-! ## Plain CBC-MAC forgeries vs. length-prepended CBC-MAC defense -/

/-- Plain CBC-MAC length-extension forgery: querying `[0, 0]` to get tag `t` allows forging the
fresh 4-block message `[0, 0, t, 0]` with the exact same tag `t`. -/
theorem cbcMac_twoToFour_extension_forgery :
    (cbcTwoToFourAttack (cbcMacBlocks rotXorPerm4 0)).Valid (cbcMacBlocks rotXorPerm4 0) :=
  (cbcTwoToFourAttack_valid rotXorPerm4).2.2.2

/-- Plain CBC-MAC splicing forgery: querying `[0]` and `[0, 0]` allows forging the fresh 3-block
message `[0, t, 0]` with tag `u`. -/
theorem cbcMac_toThree_splicing_forgery :
    (cbcToThreeAttack (cbcMacBlocks rotXorPerm4 0)).Valid (cbcMacBlocks rotXorPerm4 0) :=
  (cbcToThreeAttack_valid rotXorPerm4).2.2

/-- Plain CBC-MAC leaked-intermediate-tags and random-IV relaxation forgeries both succeed
deterministically on `rotXorPerm4`. -/
theorem cbcMac_leakedTags_and_randomIV_forgeries :
    (cbcLeakedTagsAttack (cbcAllTagsTwo rotXorPerm4)).Valid (cbcAllTagsTwo rotXorPerm4) ∧
      let iv : BitString 4 := blk1
      let forged := cbcRandomIVAttack (cbcRandomIVMac rotXorPerm4 iv [0])
      forged.1 ≠ 0 ∧ cbcRandomIVMac rotXorPerm4 forged.2.1 [forged.1] = forged.2 :=
  ⟨(cbcLeakedTagsAttack_valid (by decide) rotXorPerm4).2,
    cbcRandomIVAttack_valid (by decide) rotXorPerm4 blk1 rfl⟩

/-- Plain CBC-MAC length-suffix and zero-padding forgeries: appending length after the message and
zero-padding `[true]` vs. `[true, false]` both yield deterministic valid forgeries. -/
theorem cbcMac_lengthSuffix_and_zeroPad_forgeries :
    let encLen : ℕ → List (BitString 4) := fun len =>
      [(BitString.equivFin 4).symm ⟨len % 16, Nat.mod_lt _ (by decide)⟩]
    (cbcLengthSuffixAttack encLen (lengthAppendedCBC rotXorPerm4 encLen)).Valid
        (lengthAppendedCBC rotXorPerm4 encLen) ∧
      (zeroPadAttack (zeroPadCBC rotXorPerm4 1)).Valid (zeroPadCBC rotXorPerm4 1) :=
  ⟨(cbcLengthSuffixAttack_valid_any_encoding (by decide) _ rotXorPerm4).2,
    (zeroPadAttack_valid (by decide) (by decide) rotXorPerm4).2.2.2⟩

/-- Injective 4-bit block-count encoder for variable-length messages of at most `4` blocks. -/
def lenEnc4 : Fin 5 → BitString 4 := blockCountBlock (n := 4) (L := 4) (by decide)

/-- Length-prepended CBC-MAC defeats the plain 2-block-to-4-block extension forgery: the 2-block
message `[0, 0]` and the forged 4-block extension `[0, 0, t, 0]` are prefix-free after length
prepending and evaluate to distinct tags under `rotXorPerm4`. -/
theorem lengthPrependedCbcMac_defeats_extension_forgery :
    let m2 : LengthPrependedInput 4 4 := ⟨⟨2, by decide⟩, ![0, 0]⟩
    let t := lengthPrependedCbcMac rotXorPerm4 lenEnc4 m2
    let m4 : LengthPrependedInput 4 4 := ⟨⟨4, by decide⟩, ![0, 0, t, 0]⟩
    ¬ (cbcInputBlocks (prependLength lenEnc4 m2)).IsPrefix
        (cbcInputBlocks (prependLength lenEnc4 m4)) ∧
      lengthPrependedCbcMac rotXorPerm4 lenEnc4 m4 ≠ t := by
  decide

/-- Length-prepended CBC-MAC handles the empty 0-block message, separates `[]` from `[0]`, and
changes tag under a single-bit flip in the message block. -/
theorem lengthPrependedCbcMac_empty_and_singleBit_tamper :
    let m0 : LengthPrependedInput 4 4 := ⟨⟨0, by decide⟩, Fin.elim0⟩
    let mZ : LengthPrependedInput 4 4 := ⟨⟨1, by decide⟩, ![0]⟩
    let m1 : LengthPrependedInput 4 4 := ⟨⟨1, by decide⟩, ![blk1]⟩
    lengthPrependedCbcMac rotXorPerm4 lenEnc4 m0 ≠
        lengthPrependedCbcMac rotXorPerm4 lenEnc4 mZ ∧
      lengthPrependedCbcMac rotXorPerm4 lenEnc4 mZ ≠
        lengthPrependedCbcMac rotXorPerm4 lenEnc4 m1 := by
  decide

/-- Raw `cbcMacBlocks` on the empty block list echoes the IV verbatim without invoking the block
function, explaining why `CBCInput` forbids empty inputs and length prepending is required. -/
theorem cbcMacBlocks_empty_echoes_iv :
    cbcMacBlocks rotXorPerm4 blk1 [] = blk1 ∧
      cbcMacBlocks rotXorPerm4 0 [] = 0 ∧
      cbcMacBlocks rotXorPerm4 0 [0] ≠ 0 := by
  decide

end CslibFrontierTests.Crypto.AdversarialVectors.SymmetricAndModes
