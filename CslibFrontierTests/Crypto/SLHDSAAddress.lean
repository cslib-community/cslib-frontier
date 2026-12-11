/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.SLHDSA.Address
meta import CslibFrontier.Crypto.Primitives.SLHDSA.Address
import CslibFrontier.Crypto.Primitives.SLHDSA.WOTS.Digits
import CslibFrontier.Crypto.Primitives.SLHDSA.WOTS.PublicKeyFromSignature
import CslibFrontier.Crypto.Primitives.SLHDSA.XMSS.PublicKeyFromSignature

set_option linter.privateModule false

/-!
# Checked layouts and reconstruction clients for FIPS 205 SLH-DSA

Covers the address system (`Address`), base-16 WOTS+ message/checksum digits (`WOTS.Digits`),
WOTS+ chaining and public-key reconstruction (`WOTS.PublicKeyFromSignature`), and unrolled XMSS
public-key reconstruction (`XMSS.PublicKeyFromSignature`).
-/

section

namespace SLHDSAAddressTests

open Cslib.BitString Cslib.Crypto Cslib.Crypto.SLHDSA

set_option linter.hashCommand false

def sampleWOTSHash : Address := Address.wotsHash 1 2 3 4 5

-- The canonical words are big-endian and occupy their FIPS 205 Figure 3 positions.
example : binaryValue (sampleWOTSHash.toBits.take 32) = 1 := by decide +kernel
example : binaryValue ((sampleWOTSHash.toBits.drop 32).take 96) = 2 := by decide +kernel
example : binaryValue ((sampleWOTSHash.toBits.drop 128).take 32) = 0 := by decide +kernel
example : binaryValue ((sampleWOTSHash.toBits.drop 160).take 32) = 3 := by decide +kernel
example : binaryValue ((sampleWOTSHash.toBits.drop 192).take 32) = 4 := by decide +kernel
example : binaryValue ((sampleWOTSHash.toBits.drop 224).take 32) = 5 := by decide +kernel

-- The byte APIs preserve those exact layouts and record their lengths in their result types.
#guard sampleWOTSHash.toBytes.toList ==
  [0, 0, 0, 1,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2,
    0, 0, 0, 0,
    0, 0, 0, 3, 0, 0, 0, 4, 0, 0, 0, 5]
#guard sampleWOTSHash.toCompressedBytes.toList ==
  [1, 0, 0, 0, 0, 0, 0, 0, 2, 0,
    0, 0, 0, 3, 0, 0, 0, 4, 0, 0, 0, 5]

-- A nonzero WOTS_PK padding word is rejected.
example : ¬ ({ Address.wotsPK 1 2 3 with word6 := 9 }).WellFormed := by decide +kernel

def stalePayload : Address := Address.wotsHash 1 2 7 8 9

-- Regression: changing a type cannot preserve stale type-dependent words.
example : stalePayload.setTypeAndClear .tree ≠ { stalePayload with addressType := .tree } := by
  decide +kernel

-- Outside the compressed range the format deliberately drops the high tree word.
example : sampleWOTSHash.FitsCompressed := by decide +kernel

def highTree : TreeAddress := ⟨2 ^ 64, by decide⟩

private theorem compressedOverflowBits :
    (Address.wotsHash 0 highTree 0 0 0).toCompressedBits =
      (Address.wotsHash 0 0 0 0 0).toCompressedBits := by
  decide +kernel

example :
    (Address.wotsHash 0 highTree 0 0 0).toCompressedBytes =
      (Address.wotsHash 0 0 0 0 0).toCompressedBytes := by
  exact congrArg (bitsToFixedBytesBE 22) compressedOverflowBits

example : ¬ (Address.wotsHash 0 highTree 0 0 0).FitsCompressed := by decide +kernel

end SLHDSAAddressTests

namespace SLHDSAWOTSDigitTests

open Cslib.BitString Cslib.Crypto Cslib.Crypto.SLHDSA Cslib.Crypto.SLHDSA.WOTS

example : Base2bInput [0x0f] 4 2 := by decide
example : (base2b [0x0f] 4 2 (by decide) 0).val = 0 := by decide +kernel
example : (base2b [0x0f] 4 2 (by decide) 1).val = 15 := by decide +kernel

def zeroMessage : Message .bytes16 := fun _ => 0
def maxMessage : Message .bytes16 := fun _ => 255

-- Sixteen zero bytes produce 32 zero message digits and checksum 32 * 15 = 480 = 0x1e0.
example : ∀ i, (messageDigits zeroMessage i).val = 0 := by decide +kernel
example : checksum zeroMessage = 480 := by decide +kernel
example : (checksumDigits zeroMessage ⟨0, by simp [len2]⟩).val = 1 := by decide +kernel
example : (checksumDigits zeroMessage ⟨1, by simp [len2]⟩).val = 14 := by decide +kernel
example : (checksumDigits zeroMessage ⟨2, by simp [len2]⟩).val = 0 := by decide +kernel

-- Every 0xff byte contributes two maximal digits, so its complement checksum is zero.
example : ∀ i, (messageDigits maxMessage i).val = 15 := by decide +kernel
example : checksum maxMessage = 0 := by decide +kernel
example : ∀ i, (checksumDigits maxMessage i).val = 0 := by decide +kernel

-- The public combined view has exactly len1 + len2 positions and exposes both regions.
example :
    (digits zeroMessage
      (Fin.castAdd len2 ⟨0, by simp [len1, SecurityBytes.count]⟩)).val = 0 := by decide
example :
    (digits zeroMessage
      (Fin.natAdd (len1 .bytes16) ⟨1, by simp [len2]⟩)).val = 14 := by decide

-- All standardized byte lengths use the FIPS 205 constants from Equations (5.1)--(5.4).
example : len1 .bytes16 = 32 ∧ len .bytes16 = 35 := by decide
example : len1 .bytes24 = 48 ∧ len .bytes24 = 51 := by decide
example : len1 .bytes32 = 64 ∧ len .bytes32 = 67 := by decide

end SLHDSAWOTSDigitTests

namespace SLHDSAWOTSPublicKeyTests

open Cslib.BitString Cslib.Crypto Cslib.Crypto.SLHDSA Cslib.Crypto.SLHDSA.WOTS

private def zeroBytes (p : SecurityBytes) : NBytes p := fun _ => 0
private def zeroMessage (p : SecurityBytes) : Message p := fun _ => 0
private def zeroSignature (p : SecurityBytes) : Signature p := fun _ _ => 0

private def hashAddress : Address :=
  Address.wotsHash 3 0x0102030405060708 0x11223344 0 0

example (family : HashFamily) (p : SecurityBytes) :
    chain family (zeroBytes p) 4 1 (zeroBytes p) hashAddress (by decide) =
      f family (zeroBytes p) (hashAddress.setHashAddress 4) (zeroBytes p) := by
  rw [chain_succ, chain_zero]
  rfl

example : (publicKeyAddress hashAddress).addressType = .wotsPK := rfl
example : (publicKeyAddress hashAddress).word5 = hashAddress.word5 := rfl
example : (publicKeyAddress hashAddress).word6 = 0 ∧
    (publicKeyAddress hashAddress).word7 = 0 :=
  ⟨rfl, rfl⟩

private def recompute (family : HashFamily) (p : SecurityBytes) : NBytes p :=
  tL family (len p) (zeroBytes p) (publicKeyAddress hashAddress)
    (blocksEquiv.symm fun i =>
      chain family (zeroSignature p i) (digits (zeroMessage p) i).val
        (w - 1 - (digits (zeroMessage p) i).val) (zeroBytes p)
        (hashAddress.setChainAddress ⟨i, i.isLt.trans_le ((len_le_67 p).trans (by decide))⟩) (by
          have hi := (digits (zeroMessage p) i).isLt
          omega))

example (family : HashFamily) (p : SecurityBytes) :
    wotsPkFromSig family (zeroSignature p) (zeroMessage p) (zeroBytes p) hashAddress =
      recompute family p := by
  rw [wotsPkFromSig_eq, recompute]
  congr 1
  rw [Equiv.eq_symm_apply]
  funext i j
  rw [blocksEquiv_apply, block_apply, publicKeyInput_apply, chainEndNodes_eq_chain]

end SLHDSAWOTSPublicKeyTests

namespace SLHDSAXMSSPublicKeyTests

open Cslib.Crypto Cslib.Crypto.SLHDSA Cslib.Crypto.SLHDSA.XMSS

private def inputAddress : Address :=
  Address.forsTree 0x0102030405060708 7 11 13 |>.setLayerAddress 3

private def indexFive : LeafIndex .bytes16 .fast := ⟨5, by decide⟩

private def treeAddress (height index : AddressWord) : Address :=
  Address.tree 3 0x0102030405060708 height index

/-- Algorithm 11 unrolled for leaf `5` and `h' = 3`. -/
example (family : HashFamily) (sig : Signature .bytes16 .fast) (M : WOTS.Message .bytes16)
    (publicSeed : NBytes .bytes16) :
    xmssPkFromSig family indexFive sig M publicSeed inputAddress =
      h family publicSeed (treeAddress 3 0)
        (FixedBytes.pairBlocks (sig.authentication ⟨2, by decide⟩)
          (h family publicSeed (treeAddress 2 1)
            (FixedBytes.pairBlocks
              (h family publicSeed (treeAddress 1 2)
                (FixedBytes.pairBlocks (sig.authentication ⟨0, by decide⟩)
                  (WOTS.wotsPkFromSig family sig.wots M publicSeed
                    (Address.wotsHash 3 0x0102030405060708 5 0 0))))
              (sig.authentication ⟨1, by decide⟩)))) := by
  rw [xmssPkFromSig_eq]
  change authenticationNode family indexFive sig.authentication publicSeed inputAddress _ 3
    (by decide) = _
  rw [authenticationNode_succ, authenticationNode_succ, authenticationNode_succ,
    authenticationNode_zero, authenticationAddress_eq_tree, authenticationAddress_eq_tree,
    authenticationAddress_eq_tree]
  rfl

end SLHDSAXMSSPublicKeyTests

end
