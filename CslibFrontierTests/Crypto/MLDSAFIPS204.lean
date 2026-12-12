/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Crypto.Computational.MLDSA.DigestSigningQueries
import CslibFrontier.Crypto.Computational.MLDSA.ExpandAProgramming
import CslibFrontier.Crypto.Computational.MLDSA.FIPS204Signing
meta import CslibFrontier.Crypto.Computational.MLDSA.ExpandAProgramming
meta import CslibFrontier.Crypto.Computational.MLDSA.FIPS204Signing

/-!
# ML-DSA byte keys, signing and verification

Concrete NIST ACVP key-generation vector, Algorithm 29's signed shuffle and rejection stream,
Algorithm 21/27's canonical hint and signature decoding, Algorithm 22's public-key bit-packing,
and Algorithms 30–34's byte/nibble ordering and exhaustion boundaries.
-/

set_option linter.privateModule false
set_option linter.hashCommand false

open Cslib.Crypto Cslib.Crypto.MLDSA.FIPS204

-- At every standard level the bound counts the public-key rounding correction.
example (s : Level) : MLDSA.compressedSelfTargetRadius s.params 13 =
    match s with
    | .mlDSA44 => 350209
    | .mlDSA65 => 724481
    | .mlDSA87 => 769537 := by
  cases s <;> decide

-- Check low-before-high nibble order, the last accepted coefficient, and exhaustion with
-- 255 accepted coefficients after the final high nibble is rejected.
private def secretPrefixChecks (s : Level) : Bool :=
  let sample : Option (ZMod 8380417 × ZMod 8380417 × ZMod 8380417) :=
    (rejBoundedPoly s (16 :: List.replicate 127 0)).map fun p => (p 0, p 1, p 255)
  let eta : ZMod 8380417 := s.params.η
  sample == some (eta, eta - 1, eta) &&
    (rejBoundedPoly s (List.replicate 127 0 ++ [240])).isNone

#guard secretPrefixChecks .mlDSA44
#guard secretPrefixChecks .mlDSA65
#guard secretPrefixChecks .mlDSA87

-- Start with q itself (rejected), then accept a high-bit-set zero. The byte after the
-- last swapped triple is a sentinel. The shorter prefix contains only 255 accepted triples.
private def matrixStream (n : ℕ) : FixedBytes n := fun i =>
  match i.val with
  | 0 => 1
  | 1 => 224
  | 2 => 127
  | 5 => 128
  | 771 => 99
  | _ => 0

private def matrixStreamCheck : Bool := Id.run do
  let target : Poly := fun _ => 66051
  let (stream, saved) := exchangeRejNTT 894 (matrixStream 894, target)
  let first := (List.ofFn stream).take 9
  let (short, partialSaved) := exchangeRejNTT 768 (matrixStream 768, target)
  return first == [1, 224, 127, 3, 2, 129, 3, 2, 1] && saved 0 == 0 &&
    stream 771 == 99 && (rejNTTPoly (List.ofFn stream)).map (· 255) == some 66051 &&
    (rejNTTPoly (List.ofFn short)).isNone && partialSaved 254 == 0 && partialSaved 255 == 66051

#guard matrixStreamCheck

-- NIST ACVP-Server, ML-DSA-keyGen-FIPS204/internalProjection.json, tgId 1, tcId 1
-- (commit 975de31eb83d87039ec88934fdc47d8c312b892d). Compare a SHAKE256 fingerprint of
-- the complete expected key bytes to keep the fixtures out of the source.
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

private def keyGenVectorCheck : Option Bool := do
  let keys ← keyGen .mlDSA44 fun i => keyGenSeed[i.val]!
  return Keccak.shake256 keys.publicKey 32 == publicKeyFingerprint &&
    Keccak.shake256 keys.secretKey 32 == secretKeyFingerprint

#guard keyGenVectorCheck == some true
#guard (sign .mlDSA44 [] [] [] (fun _ => 0)).isNone

-- Fast synthetic XOF witnessing positive-path byte-level Algorithm 2/3 signing and verification
-- (exact 255-byte context acceptance vs 256-byte rejection on the same valid secret key,
-- valid-signature `some true`, mismatched-context `some false`, and 256-byte verify `none`).
private def constantStream (value : List Bool → Byte) : ExtendableOutput where
  read x n := List.replicate n (value x)
  length_read _ _ := List.length_replicate
  take_read _ _ _ h := by simp [Nat.min_eq_left h]

private def syntheticSigningXofs : Xofs where
  h128 := constantStream (fun _ => 0)
  h256 := constantStream fun x =>
    if x.length == 528 then 0x22
    else
      let h := x.foldl (fun acc b => (acc * 3 + if b then 1 else 0) % 31) 0
      Fin.ofNat 256 (0x20 + h)

private def syntheticSignVerifyCheck : Option Bool := do
  let keys ← syntheticSigningXofs.keyGen .mlDSA44 (fun _ => 0)
  let msg := [true, false, true]
  let ctx := List.replicate 255 11
  let σ ← syntheticSigningXofs.sign .mlDSA44 keys.secretKey msg ctx (fun _ => 0)
  return (syntheticSigningXofs.sign .mlDSA44 keys.secretKey msg (11 :: ctx) (fun _ => 0)).isNone &&
    syntheticSigningXofs.verify .mlDSA44 keys.publicKey msg ctx σ == some true &&
    syntheticSigningXofs.verify .mlDSA44 keys.publicKey msg [11] σ == some false &&
    (syntheticSigningXofs.verify .mlDSA44 keys.publicKey msg (11 :: ctx) σ).isNone

#guard syntheticSignVerifyCheck == some true

-- Independent SHAKE256(0^256) expansion followed by the FIPS 204 Algorithm 29 shuffle.
private def zeroDigestCheck : Option Bool := do
  let c ← sampleInBall .mlDSA44 (List.replicate 32 0)
  let support (v : ZMod 8380417) := ((List.finRange 256).filter fun i => c i == v).map Fin.val
  return support 1 ==
      [5, 17, 23, 29, 30, 34, 51, 54, 59, 67, 88, 113, 127, 141, 147, 231, 233, 236, 248] &&
    support (-1) ==
      [18, 25, 38, 48, 70, 79, 86, 87, 98, 100, 114, 116, 129, 173, 195, 213, 219, 242, 244, 253]

#guard zeroDigestCheck == some true

private def signature (digest : List Byte) (hint : List Byte) : List Byte :=
  digest ++ List.replicate 2304 0 ++ hint

private def digest44 : List Byte := (List.finRange 32).map (fun i => Fin.ofNat 256 i.val)

#guard (sigDecode .mlDSA44 (signature digest44 (List.replicate 84 0))).map (·.digest) ==
  some digest44
#guard (sigDecode .mlDSA44 (signature digest44 (List.replicate 83 0))).isNone
-- Index 7 is used twice in the first row. A nonzero unused byte is also invalid.
#guard (sigDecode .mlDSA44 (signature digest44
  ([7, 7] ++ List.replicate 78 0 ++ [2, 2, 2, 2]))).isNone
#guard (sigDecode .mlDSA44 (signature digest44 (1 :: List.replicate 83 0))).isNone

#guard verify .mlDSA44 [] [] [] [] == some false
#guard verify .mlDSA44 [] [] (List.replicate 256 0) [] == none

-- The ten-bit coefficients 0, 1, 1023 and 2 cross byte boundaries. The first two
-- distinguish the rounding tie at 4096 from its successor.
#guard ((encodePublic .mlDSA44 (List.replicate 32 0) fun _ i =>
    match i.val with
    | 0 => 4096 | 1 => 4097 | 2 => -1 | 3 => 16384 | _ => 0).drop 32).take 5 ==
  [0, 4, 240, 191, 0]

-- Algorithm 32 appends the column before the row. Adjacent addresses, bit-length variants
-- and longer reads exercise the same XOF that the verifier and an outside caller receive.
private def matrixAddressChecks : Bool := Id.run do
  let rho : List Byte := List.replicate 32 11
  let base := Xofs.mk (constantStream fun _ => 77) (constantStream fun _ => 88)
  let H := base.withMatrixPrefixes .mlDSA65 rho fun i j _ => Fin.ofNat 256 (16 * i.val + j.val)
  let input := rho ++ [2, 5]
  let x := Keccak.bytesToBitsLE input
  return (H.h128.readBytes input 896).drop 893 == [82, 77, 77] &&
    H.h128.readBytes (rho ++ [5, 2]) 1 == [77] &&
    H.h128.readBytes (rho ++ [2, 3]) 1 == [50] &&
    H.h128.read (x ++ [false]) 1 == [77] && H.h256.read x 1 == [88]

#guard matrixAddressChecks

-- External-module transparency witnesses for exposed `matrixCellAt` and `programMatrixPrefixes`:
-- `matrixCellAt` computes on concrete inputs and `programMatrixPrefixes` unfolds entrywise to
-- `exchangeRejNTT 894` (preserving unconsumed trailing bytes past the 256th accepted sample).
example (s : Level) (t : MatrixPrefixes s) (A : PublicMatrix s)
    (i : Fin s.params.k) (j : Fin s.params.ℓ) :
    programMatrixPrefixes s t A i j =
        (exchangeRejNTT 894 (t i j, fromNTTEquiv.symm (A i j))).1 ∧
      matrixCellAt .mlDSA44 [] [] = none ∧
      matrixCellAt .mlDSA44 [11]
        (matrixAddress (s := .mlDSA44) [11] (⟨0, by decide⟩, ⟨0, by decide⟩)) =
        some (⟨0, by decide⟩, ⟨0, by decide⟩) :=
  ⟨rfl, by decide, by decide⟩

#guard programMatrixPrefixes .mlDSA44 (fun _ _ => matrixStream 894) (fun _ _ _ => 66051)
    ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨771, by decide⟩ == 99

-- A single marked SHAKE256 address checks the little-endian nonce encoding `[1, 0]` in
-- both Algorithm 33 (`expandS`) and Algorithm 34 (`expandMask`).
private def markedNonce : Xofs :=
  let address := Keccak.bytesToBitsLE (List.replicate 64 0 ++ [1, 0])
  ⟨constantStream (fun _ => 0), constantStream (fun x => if x = address then 1 else 0)⟩

#guard (markedNonce.expandS .mlDSA44 (List.replicate 64 0)).map (fun p => p.1 ⟨1, by decide⟩ 0) ==
  some 1
#guard ((markedNonce.expandMask .mlDSA44 (List.replicate 64 0) 1).get ⟨0, by decide⟩).get 0 ==
  65279

-- An XOF returning 0xff on every stream makes the matrix and the Algorithm 29 sampler
-- exhaust their bounded reads. Both failures must propagate through the FIPS code.
private def allOnesXof := constantStream (fun _ => 255)

#guard ((Xofs.mk allOnesXof allOnesXof).keyGen .mlDSA44 (fun _ => 0)).isNone
#guard ((Xofs.mk allOnesXof allOnesXof).sampleInBall .mlDSA87 []).isNone

-- Different 32-byte seeds can expand to the same sparse polynomial. Preserve their
-- eight exposed sign bytes while filling each rejection tape with zero bytes.
private def collidingExpansionRows : Option Bool := do
  let a := List.replicate 32 (0 : Byte)
  let b := (1 : Byte) :: List.replicate 31 0
  let rows : Finset (List Bool) := {Keccak.bytesToBitsLE a, Keccak.bytesToBitsLE b}
  let background := constantStream (fun _ => 247)
  let H : Xofs := ⟨background, background.fill (rows := rows) (width := 221)
    (fun _ => 8) (fun _ _ => 0)⟩
  let c ← H.sampleInBall .mlDSA44 a
  let c' ← H.sampleInBall .mlDSA44 b
  return a != b && c == c' && H.h256.readBytes a 9 == List.replicate 8 247 ++ [0] &&
    H.h256.readBytes [] 9 == List.replicate 9 247

#guard collidingExpansionRows == some true

section DigestSigningQueries

open Cslib Cslib.Crypto.MLDSA

-- The digest-register signing programs unfold across the `module` boundary, and pure evaluation
-- of the retry program agrees with `firstAccepted` for every `(fuel, nonce)`, not only
-- `(814, 0)`.
example (H : Xofs) (s : Level) (sk : PrivateKey s) (A : PublicMatrix s)
    (μ : List.Vector Bool 512) (mask : ℕ → Vector (Vector (ZMod 8380417) 256) s.params.ℓ)
    (fuel nonce : ℕ) :
    H.retryDigestQueries s sk A μ mask fuel nonce =
      Option.join <$> (List.finRange fuel).findSomeM? fun i =>
        attemptQuery H s sk A μ.toList (ringVectorCoeffs (mask (nonce + i.val * s.params.ℓ))) :=
  rfl

example (H : Xofs) (s : Level) (D) (sk : PrivateKey s) (A : PublicMatrix s)
    (μ : List.Vector Bool 512) (mask : ℕ → Vector (Vector (ZMod 8380417) 256) s.params.ℓ) :
    OracleComp.evalPure D (H.retryDigestQueries s sk A μ mask 3 5) =
      firstAccepted s.params.ℓ (fun n => (H.withDigestRegister s D).attemptWithMask s sk A
        μ.toList (ringVectorCoeffs (mask n))) 3 5 :=
  H.evalPure_retryDigestQueries_eq_firstAccepted s D sk A μ mask 3 5

example (H : Xofs) (s : Level) (D) (tr : List Byte) (fmt : List Bool)
    (h : (representativeInput tr fmt).length ≠ s.commitmentInputBits) :
    (OracleComp.evalPure D (representativeQuery H s tr fmt)).toList =
      H.representativeFromTr tr fmt := by
  simp only [representativeQuery, h, ↓reduceIte]
  rfl

example (H : Xofs) (s : Level) (key : List Byte) (q : SigningQuery) (rnd : FixedBytes 32) :
    H.signDigestQueries s key q rnd = H.signDigestQueriesWithMask s key q
      (fun sk μ => H.h256.read (maskSeedInput sk.key rnd μ) 64) (H.expandMask s) :=
  rfl

example {α : Type} (H : Xofs) (s : Level) (key : List Byte) (q : SigningQuery)
    (prepare : PrivateKey s → List Bool → α)
    (expand : α → ℕ → Vector (Vector (ZMod 8380417) 256) s.params.ℓ)
    (hq : 255 < q.context.length) :
    H.signDigestQueriesWithMask s key q prepare expand = pure none := by
  simp [Xofs.signDigestQueriesWithMask, Nat.not_le.mpr hq]

example (H : Xofs) (s : Level) (pk : List Byte) (f : Forgery) (hf : 255 < f.context.length) :
    H.verifyDigestQueries s pk f = pure none := by
  simp [Xofs.verifyDigestQueries, hf]

end DigestSigningQueries
