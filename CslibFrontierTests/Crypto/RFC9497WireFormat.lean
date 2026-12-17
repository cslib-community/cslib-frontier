/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.OPRF.RFC9497.WireFormat
import CslibFrontier.Init

/-!
# RFC 9497 Wire Format Concrete Boundary & Executable Tests

Concrete kernel-checked (`rfl`/`decide`) boundary and collision-rejection witnesses for
`CslibFrontier.Crypto.Protocols.OPRF.RFC9497.WireFormat`:

1. **`i2osp` / `os2ip` boundary cases:** `0`, `255`, `256`, `65535`, zero-length encoding, and
   overflow rejection (`256 → none` at 1 byte, `65536 → none` at 2 bytes).
2. **`lenPrefixed` / `parseLenPrefixed` framing:** round-trip with trailing bytes, empty payload,
   truncated-input rejection, and ambiguity prevention on split boundaries (`[1] ++ [2, 3]` vs.
   `[1, 2] ++ [3]`).
3. **`createContextString` and DSTs:** exact byte evaluation across all 5 IANA-registered RFC 9497
   ciphersuites × 3 modes (`0x00`, `0x01`, `0x02`) and pairwise distinctness.
4. **`finalizeInput`, `poprfFinalizeInput`, `seedInput`, `compositeInput`, `challengeInput`:**
   concrete byte layouts, injectivity on boundary-shifted splits, and cross-transcript collision
   rejection (`finalizeInput` vs. `poprfFinalizeInput`, `compositeInput` vs. `challengeInput`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.RFC9497WireFormat

open Cslib.Crypto.Protocols.OPRF.RFC9497.Wire

/-! ### `i2osp` / `os2ip` boundary checks -/

private example : i2osp 0 0 = some [] := rfl

private example : i2osp 0 1 = none := rfl

private example : i2osp 1 0 = some [0x00] := rfl

private example : i2osp 1 255 = some [0xff] := rfl

private example : i2osp 1 256 = none := rfl

private example : i2osp 2 0 = some [0x00, 0x00] := rfl

private example : i2osp 2 255 = some [0x00, 0xff] := rfl

private example : i2osp 2 256 = some [0x01, 0x00] := rfl

private example : i2osp 2 65535 = some [0xff, 0xff] := rfl

private example : i2osp 2 65536 = none := rfl

private example :
    os2ip [] = 0 ∧
    os2ip [0x00, 0x00] = 0 ∧
    os2ip [0x00, 0xff] = 255 ∧
    os2ip [0x01, 0x00] = 256 ∧
    os2ip [0xff, 0xff] = 65535 := by
  decide

/-! ### 2-byte length-prefixed framing checks -/

private example : lenPrefixed [] = some [0x00, 0x00] := rfl

private example : lenPrefixed [0xaa, 0xbb, 0xcc] = some [0x00, 0x03, 0xaa, 0xbb, 0xcc] := rfl

private example :
    ((lenPrefixed [0xaa, 0xbb, 0xcc]).bind fun f => parseLenPrefixed (f ++ [0xdd, 0xee])) =
      some ([0xaa, 0xbb, 0xcc], [0xdd, 0xee]) := by
  decide

private example : parseLenPrefixed [0x00] = none := rfl

private example : parseLenPrefixed [0x00, 0x03, 0xaa, 0xbb] = none := by
  decide

/-- Shifting a byte across adjacent length-prefixed payloads always changes the wire bytes. -/
private example :
    (do let a ← lenPrefixed [0x01]; let b ← lenPrefixed [0x02, 0x03]; pure (a ++ b)) ≠
    (do let a ← lenPrefixed [0x01, 0x02]; let b ← lenPrefixed [0x03]; pure (a ++ b)) := by
  decide

/-! ### `createContextString` across all 5 ciphersuites × 3 modes -/

private def allSuites : List Ciphersuite :=
  [.p256Sha256, .p384Sha384, .p521Sha512, .ristretto255Sha512, .decaf448Shake256]

private def allModes : List UInt8 := [modeOPRF, modeVOPRF, modePOPRF]

private def allContexts : List (List UInt8) :=
  allSuites.flatMap fun c => allModes.map fun m => createContextString m c.params.suiteIDBytes

private example :
    createContextString modeOPRF p256Sha256.suiteIDBytes =
      asciiBytes "OPRFV1-" ++ [0x00] ++ asciiBytes "-P256-SHA256" ∧
    createContextString modeVOPRF p384Sha384.suiteIDBytes =
      asciiBytes "OPRFV1-" ++ [0x01] ++ asciiBytes "-P384-SHA384" ∧
    createContextString modePOPRF p521Sha512.suiteIDBytes =
      asciiBytes "OPRFV1-" ++ [0x02] ++ asciiBytes "-P521-SHA512" ∧
    createContextString modeOPRF ristretto255Sha512.suiteIDBytes =
      asciiBytes "OPRFV1-" ++ [0x00] ++ asciiBytes "-ristretto255-SHA512" ∧
    createContextString modeVOPRF decaf448Shake256.suiteIDBytes =
      asciiBytes "OPRFV1-" ++ [0x01] ++ asciiBytes "-decaf448-SHAKE256" := by
  decide

/-- All 15 `(ciphersuite, mode)` context strings are pairwise distinct (`Nodup`). -/
private example : allContexts.length = 15 ∧ allContexts.Nodup := by
  decide

/-- All 6 DST tags × 3 modes × 5 ciphersuites (`90` DSTs) are pairwise distinct (`Nodup`). -/
private example :
    let tags : List DomainTag :=
      [.hashToGroup, .hashToScalar, .deriveKeyPair, .seed, .composite, .challenge]
    let dsts := tags.flatMap fun t =>
      allSuites.flatMap fun c =>
        allModes.map fun m => dst t m c.params.suiteIDBytes
    dsts.length = 90 ∧ dsts.Nodup := by
  decide

/-! ### `finalizeInput`, `poprfFinalizeInput`, and DLEQ transcript collision rejection -/

private example :
    finalizeInput [0x01, 0x02] [0x03] =
      some ([0x00, 0x02, 0x01, 0x02, 0x00, 0x01, 0x03] ++ asciiBytes "Finalize") := rfl

private example :
    poprfFinalizeInput [0x01] [0x02] [0x03] =
      some ([0x00, 0x01, 0x01, 0x00, 0x01, 0x02, 0x00, 0x01, 0x03] ++ asciiBytes "Finalize") := rfl

/-- Boundary-shifted inputs never collide under `finalizeInput`. -/
private example : finalizeInput [0x01] [0x02, 0x03] ≠ finalizeInput [0x01, 0x02] [0x03] := by
  decide

/-- Boundary-shifted `(input, info, unblinded)` triples never collide under `poprfFinalizeInput`. -/
private example :
    poprfFinalizeInput [0x01] [0x02, 0x03] [0x04] ≠
      poprfFinalizeInput [0x01, 0x02] [0x03] [0x04] := by
  decide

/-- `finalizeInput` and `poprfFinalizeInput` reject cross-mode transcript collisions even when the
3-field `POPRF` call embeds an empty `info` field. -/
private example : finalizeInput [0x01] [0x02] ≠ poprfFinalizeInput [0x01] [] [0x02] := by
  decide

/-- `compositeInput` and `challengeInput` produce distinct byte transcripts under `HashToScalar`. -/
private example :
    compositeInput [0x01] 0 [0x02] [0x03] ≠
      challengeInput [0x01] [0x02] [0x03] [0x04] [0x05] := by
  decide

/-- `seedInput` distinguishes mode bytes even on the same key and ciphersuite. -/
private example :
    seedInput [0x42] modeVOPRF ristretto255Sha512.suiteIDBytes ≠
      seedInput [0x42] modePOPRF ristretto255Sha512.suiteIDBytes := by
  decide

/-! ### Ciphersuite parameter consistency checks -/

private example :
    p256Sha256.Npk = 33 ∧ p256Sha256.Nsk = 32 ∧ p256Sha256.Nh = 32 ∧
    p256Sha256.Noe = 33 ∧ p256Sha256.Ns = 32 ∧
    p384Sha384.Npk = 49 ∧ p384Sha384.Nsk = 48 ∧ p384Sha384.Nh = 48 ∧
    p384Sha384.Noe = 49 ∧ p384Sha384.Ns = 48 ∧
    p521Sha512.Npk = 67 ∧ p521Sha512.Nsk = 66 ∧ p521Sha512.Nh = 64 ∧
    p521Sha512.Noe = 67 ∧ p521Sha512.Ns = 66 ∧
    ristretto255Sha512.Npk = 32 ∧ ristretto255Sha512.Nsk = 32 ∧ ristretto255Sha512.Nh = 64 ∧
    ristretto255Sha512.Noe = 32 ∧ ristretto255Sha512.Ns = 32 ∧
    decaf448Shake256.Npk = 56 ∧ decaf448Shake256.Nsk = 56 ∧ decaf448Shake256.Nh = 64 ∧
    decaf448Shake256.Noe = 56 ∧ decaf448Shake256.Ns = 56 := by
  decide

end CslibFrontierTests.Crypto.RFC9497WireFormat
