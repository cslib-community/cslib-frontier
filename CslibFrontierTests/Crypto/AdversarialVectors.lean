/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module -- shake: keep-all
-- upstream: local-only (tests)

public import CslibFrontierTests.Crypto.AdversarialVectors.ByteString
public import CslibFrontierTests.Crypto.AdversarialVectors.HashAndMAC
public import CslibFrontierTests.Crypto.AdversarialVectors.PAKEAndFraming
public import CslibFrontierTests.Crypto.AdversarialVectors.PQCAndMerkle
public import CslibFrontierTests.Crypto.AdversarialVectors.SymmetricAndModes

/-!
# Wycheproof-style adversarial edge-case test-vector suite

Root aggregator for the kernel-checked Wycheproof-style adversarial edge-case vector suite across
the repository's concrete executable cryptographic implementations. Every test theorem is verified
by Lean's kernel (`by decide`, `by decide +kernel`, or structural proof) with zero `native_decide`,
zero `sorry`, and zero `maxHeartbeats` overrides.

## Submodules

* `CslibFrontierTests.Crypto.AdversarialVectors.ByteString`: big-endian (`i2osp`/`os2ip`),
  little-endian (`natToFixedBytesLE`/`fixedBytesToNatLE`), bit-conversion, and
  `FixedBytes.pairBlocks` edge cases.
* `CslibFrontierTests.Crypto.AdversarialVectors.HashAndMAC`: SHA-256 / SHA-512 domains and padding
  boundaries, HMAC zero-padded key equivalence, MGF1 prefix consistency, Keccak-p[1600] / SHA-3 /
  SHAKE128 / SHAKE256, Sponge capacity-collision extension, and length-strengthened Merkle–Damgård
  padding and overflow truncation.
* `CslibFrontierTests.Crypto.AdversarialVectors.SymmetricAndModes`: AES S-box and Canright RTL
  fixed-point / wraparound / `GF(2^8)` checks, ECB repeated-block leakage, CBC/OFB/CFB/CTR
  tamper/drop/IV-reuse attacks, nonce-CTR counter overlap and wraparound, and six plain CBC-MAC
  forgery attacks contrasted with the length-prepended CBC-MAC defense.
* `CslibFrontierTests.Crypto.AdversarialVectors.PAKEAndFraming`: CPace LEB128/framing/transcripts
  and prime-order neutral-element aborts, IETF RFC 9497 OPRF/VOPRF/POPRF wire framing and domain
  separation, and CFRG PQ-PAKE wire codecs and `OQUAKE.Finish` implicit fallback.
* `CslibFrontierTests.Crypto.AdversarialVectors.PQCAndMerkle`: FIPS 203 ML-KEM non-canonical
  width-12 rejection and compression wraparound, FIPS 204 ML-DSA-44/65/87 `HintBitUnpack` and
  `sigDecode` malformed-input rejection, FIPS 205 SLH-DSA address well-formedness, compressed
  overflow, and WOTS+ digits, Falcon v1.2 compression boundaries, FAEST v3 grinding-suffix tamper
  rejection, and Merkle-tree second-preimage / index-wraparound / padding-ambiguity vectors.
-/
