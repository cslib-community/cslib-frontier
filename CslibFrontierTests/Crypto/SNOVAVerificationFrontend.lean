/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.SNOVA.VerificationFrontend

/-!
# Tests for the SNOVA v3.0 verification frontend

These source-level clients exercise Table 4/Algorithm 2 grouped decoding, Algorithm 12's digest
concatenation and non-square reindexing, Algorithm 20's exact signature parsing and Algorithm 21's
final equality boundary. They do not instantiate SNOVA's public map or make a security claim.
-/

-- This module checks the exported SNOVA API and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.SNOVAVerificationFrontend

open Cslib.Crypto Cslib.Crypto.SNOVA

/-- Non-square `q = 16` parameters (`v = 1, o = 2, l = 2, r = 3`) used across the tests. -/
private abbrev params : VerificationParams where
  encoding := .q16
  v := 1
  o := 2
  l := 2
  r := 3

/-- Odd-coefficient `q = 16` parameters (`n * l * r = 3`) exercising unused-nibble rejection. -/
private abbrev oddParams : VerificationParams where
  encoding := .q16
  v := 2
  o := 1
  l := 1
  r := 1

private def natToBytesLE (count value : ℕ) : List Byte :=
  (List.range count).map fun i =>
    ⟨value / 256 ^ i % 256, Nat.mod_lt _ (by decide)⟩

private def values (xs : List ℕ) : List (FieldElement params) :=
  xs.map fun x => ⟨x % 16, Nat.mod_lt _ (by decide)⟩

/-! ### Table 4 and Algorithm 2 -/

example : encodedByteCount .q13 16 = 8 := by decide
example : encodedByteCount .q16 3 = 2 := by decide

-- Within each byte, q = 16 decodes the low nibble before the high nibble.
example : (decodeCoefficients params 2 [0xBA]).map (fun x => x.val) = [10, 11] := by decide

-- The integer 11^16 has sixteen zero low base-11 digits and a nonzero unused quotient.
private def illegalQ11 : List Byte := natToBytesLE 7 (11 ^ 16)

example : (decodeCoefficients ({ params with encoding := .q11 }) 16 illegalQ11).map
    (fun x => x.val) = List.replicate 16 0 := by decide +kernel

example : (decodeExternal ({ params with encoding := .q11 }) 16 illegalQ11).isNone = true := by
  decide +kernel

-- A shortened final group (q = 13, Nq = 15, Nb = 7, count = 16 -> 8 bytes) accepts legal values
-- below 13 and rejects values >= 13 in the final byte.
private def legalPartialQ13 : List Byte := List.replicate 7 0 ++ [12]
private def illegalPartialQ13 : List Byte := List.replicate 7 0 ++ [13]

example : (decodeExternal ({ params with encoding := .q13 }) 16 legalPartialQ13).map
    (fun xs => xs.map (fun x => x.val)) = some (List.replicate 15 0 ++ [12]) := by decide +kernel

example : (decodeExternal ({ params with encoding := .q13 }) 16 illegalPartialQ13).isNone = true :=
  by decide +kernel

/-! ### Algorithm 12 -/

private def salt : FixedBytes 16 := fun _ => 0xC3

private def labelledXof : XOF := fun input outputBytes _ =>
  if outputBytes = 48 then 0xA1
  else if outputBytes = 64 then 0xB2
  else input.getD 0 0

example : verificationHashInputWithXof labelledXof [0x01] [0x02] salt =
    List.replicate 48 0xA1 ++ List.replicate 64 0xB2 ++ List.replicate 16 0xC3 := by decide

-- With o = 2, l = 2 and r = 3, this catches swapping either matrix axis or block axis.
example : (reorderVerificationHash params (values (List.range 12))).map (fun x => x.val) =
    [0, 2, 4, 1, 3, 5, 6, 8, 10, 7, 9, 11] := by decide

-- Cross-check the general reindexing theorem at a non-square coordinate `(i=1, i1=0, j1=2)`.
example :
    ((reorderVerificationHash params (values (List.range 12)))[1 * 2 * 3 + 0 * 3 + 2]'(by
      simp [VerificationParams.hashCoefficientCount])).val = 10 := by
  rw [getElem_reorderVerificationHash params (values (List.range 12))
    (by decide) (by decide) (by decide)]
  decide

/-! ### Algorithms 20 and 21 -/

private def payload : List Byte :=
  [0x10, 0x32, 0x54, 0x76, 0x98, 0xBA, 0xDC, 0xFE, 0x10]

private def signature : List Byte := payload ++ List.replicate 16 0xA5

example : params.signatureCoefficientCount = 18 := by decide
example : params.signaturePayloadBytes = 9 := by decide
example : params.signatureBytes = 25 := by decide
example : (decodeSignature params signature).isSome = true := by decide
example : (decodeSignature params signature).map (fun decoded =>
    (decoded.matrices 0 0 0).val) = some 0 := by decide
example : (decodeSignature params signature).map (fun decoded =>
    (decoded.matrices 2 1 2).val) = some 1 := by decide
example : (decodeSignature params signature).map (fun decoded => decoded.salt.toList) =
    some (List.replicate 16 0xA5) := by decide

-- Exact length is part of the Algorithm 20 boundary.
example : (decodeSignature params signature.dropLast).isNone = true := by decide

-- Three q = 16 coefficients use two bytes; the unused high nibble must be zero externally.
private def illegalOddSignature : List Byte := [0x21, 0xF3] ++ List.replicate 16 0

example : oddParams.signatureCoefficientCount = 3 := by decide
example : (decodeSignature oddParams illegalOddSignature).isNone = true := by decide

private def publicKey : List Byte := [0x31, 0x41]
private def wrongPublicKey : List Byte := [0x31]
private def message : List Byte := [0x59]

private def matchingEvaluator : PublicMapEvaluator params := fun pk _ =>
  if pk = publicKey then
    some (verificationHashWithXof params labelledXof publicKey message (fun _ => 0xA5))
  else
    none

example : verifyWithXof params labelledXof matchingEvaluator publicKey message signature = true :=
  by decide

-- The original key bytes reach the callback, which owns key-specific validation and rejection.
example :
    verifyWithXof params labelledXof matchingEvaluator wrongPublicKey message signature = false :=
  by decide

example : verifyWithXof params labelledXof (fun _ _ => some []) publicKey message signature =
    false := by decide

example : verifyWithXof params labelledXof (fun _ _ => none) publicKey message signature =
    false := by decide

example : verifyWithXof params labelledXof matchingEvaluator publicKey message
    signature.dropLast = false := by decide

end CslibFrontierTests.Crypto.SNOVAVerificationFrontend
