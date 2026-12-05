/-
Copyright (c) 2026 Samuel Schlesinger, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Crypto.Computational.MLDSA.RandomXof
import CslibFrontier.Crypto.Computational.MLDSA.SignedMatrix
meta import CslibFrontier.Crypto.Computational.MLDSA.FIPS204
meta import CslibFrontier.Crypto.Computational.MLDSA.FIPS204Signing
meta import CslibFrontier.Crypto.Computational.MLDSA.RandomXof
meta import CslibFrontier.Crypto.Computational.MLDSA.SignedMatrix

/-!
# ML-DSA signing with the NIST key-generation vector

Check the byte fingerprints, fresh and repeated digest outcomes, and the two oracle responses
that select between them on a successful signing request.
-/

set_option linter.privateModule false
set_option linter.hashCommand false

open Cslib.Crypto Cslib.Crypto.MLDSA.FIPS204

-- NIST ACVP-Server, ML-DSA-keyGen-FIPS204/internalProjection.json, tgId 1, tcId 1
-- (commit 975de31eb83d87039ec88934fdc47d8c312b892d). Compare a SHAKE256 fingerprint of
-- the complete expected public-key bytes to keep the 1312-byte fixture out of the source.
private def keyGenSeed : List Byte := [
    0x71, 0x94, 0xb1, 0x3c, 0x95, 0x23, 0x10, 0x10, 0xaf, 0xd2, 0xc9, 0x09,
    0x99, 0x2b, 0xd2, 0x00, 0x3b, 0xa6, 0xf4, 0x37, 0xc3, 0x88, 0x6b, 0xdb,
    0xe3, 0xf6, 0xb8, 0x67, 0xa1, 0x4b, 0xa1, 0x61]

private def publicKeyFingerprint : List Byte := [
    0x0d, 0xb3, 0x22, 0x35, 0x94, 0xa1, 0xfc, 0xe8, 0xdb, 0x48, 0xc8, 0xf1,
    0x79, 0x36, 0x11, 0xa1, 0x7f, 0xcc, 0x00, 0x06, 0xff, 0xea, 0x26, 0xcf,
    0x70, 0x94, 0xd8, 0x32, 0x50, 0x37, 0x28, 0x8f]

private def secretKeyFingerprint : List Byte := [
    0xb2, 0xfc, 0xe5, 0xa6, 0xc1, 0xc6, 0xa3, 0x65, 0x20, 0x6e, 0xdc, 0x65,
    0x52, 0x20, 0x41, 0x45, 0x9d, 0xbd, 0xcd, 0x23, 0xde, 0x69, 0x8d, 0x5b,
    0x8b, 0xa9, 0x61, 0x04, 0x3c, 0x1f, 0x13, 0x62]

-- Sign a message ending mid-byte at the 255-byte context limit. One more byte must fail.
private def keyAndSigningChecks : Option Bool := do
  let keys ← keyGen .mlDSA44 fun i => keyGenSeed[i.val]!
  let msg := [true, false, true]
  let ctx := List.replicate 255 11
  let σ ← sign .mlDSA44 keys.secretKey msg ctx (fun _ => 0)
  let request : SigningQuery := ⟨[], [true]⟩
  let reply ← sign .mlDSA44 keys.secretKey request.message request.context (fun _ => 0)
  let log := request.logReply (some reply) []
  let A ← Xofs.shake.expandA .mlDSA44 (keys.publicKey.take 32)
  let fresh : Forgery := ⟨ctx, msg, σ⟩
  let repeated : Forgery := ⟨request.context, request.message, reply⟩
  let wins (f : Forgery) := SignedMatrixTrial.newDigestWin ⟨Xofs.shake, A, keys.publicKey, f, log⟩
  -- The one-request controller probes these two full-length SHAKE256 words in superposition.
  -- Their first wire responses select opposite candidates on the actual signing-success branch.
  let selectsFresh (bit : Bool) : Bool :=
    let address (wire : Fin (6656 + 2)) := decide (wire.val < 2) || (bit && decide (wire.val = 2))
    Xofs.shake.queryTable 6656 1 address 0
  return Keccak.shake256 keys.publicKey 32 == publicKeyFingerprint &&
    Keccak.shake256 keys.secretKey 32 == secretKeyFingerprint &&
    wins fresh && !wins repeated && selectsFresh false && !selectsFresh true &&
    verify .mlDSA44 keys.publicKey msg [11] σ == some false &&
    (sign .mlDSA44 keys.secretKey msg (11 :: ctx) (fun _ => 0)).isNone

#guard keyAndSigningChecks == some true
