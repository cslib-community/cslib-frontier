/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.PAKE.CPace.Spec
public import CslibFrontier.Crypto.Protocols.PAKE.PQPAKE.Spec

/-!
# Wycheproof-style adversarial edge-case vectors: PAKE protocols, OPRF framing, and wire codecs

Kernel-checked adversarial edge-case theorems for CPace byte framing and prime-order protocol
aborts, IETF RFC 9497 OPRF/VOPRF/POPRF wire framing and domain separation, and CFRG PQ-PAKE
(`OQUAKE`, `PC`, `RegistrationMsg`) wire codecs and implicit rejection, covering all six Wycheproof
failure categories:

1. **Non-canonical lengths & malformed encodings:** overlong zero-padded LEB128 encodings rejected
   by `CPace.leb128Decode`, out-of-range group wire bytes rejected by `CPace.scalarMultVfy`,
   trailing bytes rejected by `PQPAKE.lvDecodeExact` / `decodePublicContext` / `decodeOquakeInit` /
   `decodeRegistration`, and canonical `lvEncodeOpt none = lvEncodeOpt (some [])`.
2. **Truncated & oversized inputs:** truncated LEB128 continuations, truncated 1-byte/2-byte length
   headers, payload shorter than declared length, `u16` (`65535` vs. `65536`) overflow rejection in
   RFC 9497 `lenPrefixed` and `compositeInput`, and off-by-one field lengths in PQ-PAKE messages.
3. **Empty / zero / all-ones edge cases:** empty payloads `[0x00]` / `[0x00, 0x00]`, neutral
   identity-element (`0`) injection aborting CPace `scalarMultVfy` / `respond` / `finish` /
   `finishSymmetric`, and `xorBytes` with `0x00` and `0xff`.
4. **1-bit & 1-byte tamper / avalanche checks:** 1-byte tamper in CPace shares/AD/`PRS`/`CI`/`sid`,
   RFC 9497 `deriveKeyPairInput` counter/info, PQ-PAKE `OquakeInitMsg` fields, and `OQUAKE.Finish`
   confirm tag / ciphertext triggering silent `fallbackKey` fallback.
5. **Domain-separation & framing collision attacks:** boundary-shift concatenation collisions
   defeated by `CPace.lvCat`, `RFC9497.Wire.frameFields`, `finalizeInput`, and
   `PQPAKE.encodePublicContext`; arity separation; CPace `transcriptIR` role-swap rejection vs.
   `transcriptOC` symmetry; and RFC 9497 cross-mode, cross-tag, cross-ciphersuite, and
   cross-transcript disjointness.
6. **Boundary overflows & modular wraparound:** LEB128 7-bit rollover boundaries (`127`/`128`,
   `16383`/`16384`, `2 ^ 21 - 1`/`2 ^ 21`), `CPace.zpadLen` zero saturation when `DSI`/`PRS` exceed
   `sInBytes`, and `PQPAKE.xorBytes` zip truncation on unvalidated mismatched lengths.
-/

public section

namespace CslibFrontierTests.Crypto.AdversarialVectors.PAKEAndFraming

open Cslib.Crypto
open Cslib.Crypto.Protocols.PAKE.CPace
open Cslib.Crypto.Protocols.OPRF.RFC9497.Wire
open Cslib.Crypto.Protocols.PAKE.PQPAKE

/-! ## CPace LEB128, framing, transcripts, and neutral-element aborts -/

/-- Non-canonical overlong zero-padded LEB128 encodings (`[0x80, 0x00]`, `[0x81, 0x00]`,
`[0xff, 0x00]`, `[0x80, 0x80, 0x00]`) are all rejected as `none` by `leb128Decode`. -/
theorem cpace_leb128_overlong_nonCanonical_rejected :
    leb128Decode [0x80, 0x00] = none ∧
      leb128Decode [0x81, 0x00] = none ∧
      leb128Decode [0xff, 0x00] = none ∧
      leb128Decode [0x80, 0x80, 0x00] = none := by
  decide

/-- Empty and truncated LEB128 byte sequences with dangling continuation bits are all rejected as
`none`. -/
theorem cpace_leb128_truncated_rejected :
    leb128Decode [] = none ∧
      leb128Decode [0x80] = none ∧
      leb128Decode [0xff] = none ∧
      leb128Decode [0x80, 0x80] = none ∧
      leb128Decode [0xff, 0xff, 0x80] = none := by
  decide

/-- Exact 7-bit LEB128 rollover boundaries at `0`, `127`/`128`, `16383`/`16384`, and
`2 ^ 21 - 1`/`2 ^ 21`. -/
theorem cpace_leb128_rollover_boundaries :
    leb128Encode 0 = [0x00] ∧
      leb128Encode 127 = [0x7f] ∧
      leb128Encode 128 = [0x80, 0x01] ∧
      leb128Encode 16383 = [0xff, 0x7f] ∧
      leb128Encode 16384 = [0x80, 0x80, 0x01] ∧
      (leb128Encode (2 ^ 21 - 1)).length = 3 ∧
      (leb128Encode (2 ^ 21)).length = 4 := by
  decide

/-- `parsePrependLen` accepts the empty field `[0x00]`, while rejecting empty input, truncated
payloads, and non-canonical overlong LEB128 length headers. -/
theorem cpace_parsePrependLen_truncated_and_overlong_rejected :
    parsePrependLen [0x00] = some ([], []) ∧
      parsePrependLen [] = none ∧
      parsePrependLen [0x03, 0xaa, 0xbb] = none ∧
      parsePrependLen [0x81, 0x00, 0xaa] = none := by
  decide

/-- `lvCat` defeats boundary-shift concatenation collisions (`("ab", "c")` vs. `("a", "bc")`),
empty-field reordering, and arity confusion (`[[], []]` vs. `[[]]`). -/
theorem cpace_lvCat_concat_collision_and_arity_defeated :
    lvCat [[0x61, 0x62], [0x63]] ≠ lvCat [[0x61], [0x62, 0x63]] ∧
      lvCat [[], [0x00]] ≠ lvCat [[0x00], []] ∧
      lvCat [[], []] ≠ lvCat [[]] := by
  decide

/-- CPace transcript role separation: symmetric `transcriptOC` is invariant under party swap,
whereas `transcriptIR` distinguishes swapped initiator/responder pairs and differs from
`transcriptOC`. -/
theorem cpace_transcript_roleSwap_vs_symmetry :
    let ya : List Byte := [0x01]
    let ada : List Byte := [0xaa]
    let yb : List Byte := [0x02]
    let adb : List Byte := [0xbb]
    transcriptOC ya ada yb adb = transcriptOC yb adb ya ada ∧
      transcriptIR ya ada yb adb ≠ transcriptIR yb adb ya ada ∧
      transcriptIR ya ada yb adb ≠ transcriptOC ya ada yb adb := by
  decide

/-- CPace `generatorString` saturates `zpadLen` to `0` when `DSI` and `PRS` exceed `sInBytes`,
fills exact first blocks when short, and separates 1-bit tampers in `PRS`, `CI`, or `sid`. -/
theorem cpace_generatorString_padding_saturation_and_tamper :
    let dsi : List Byte := [0x43, 0x50]
    let prs : List Byte := [0x70, 0x77]
    let ci : List Byte := [0x01]
    let sid : List Byte := [0x02]
    zpadLen dsi prs 2 = 0 ∧
      (lvCat [dsi, prs, zeroBytes (zpadLen dsi prs 16)]).length = 16 ∧
      generatorString dsi prs ci sid 16 ≠ generatorString dsi [0x70, 0x76] ci sid 16 ∧
      generatorString dsi prs ci sid 16 ≠ generatorString dsi prs [0x00] sid 16 ∧
      generatorString dsi prs ci sid 16 ≠ generatorString dsi prs ci [0x03] 16 := by
  decide

/-- Concrete prime-order CPace environment over `ZMod 7` with canonical 1-byte point encodings
`0x00 .. 0x06`, rejecting out-of-range (`≥ 7`), empty, and multi-byte wire shares. -/
def toyCPaceParams : CPaceParams 7 (ZMod 7) where
  dsi := [0x43, 0x50, 0x37]
  sInBytes := 16
  mapToGroup bs := (((bs.foldl (fun acc b => (acc + b.val) % 6) 0) + 1 : ℕ) : ZMod 7)
  encode x := [⟨x.val, lt_trans (ZMod.val_lt x) (by decide)⟩]
  encodeShared x := [⟨x.val, lt_trans (ZMod.val_lt x) (by decide)⟩]
  decode
    | [b] => if b.val < 7 then some (b.val : ZMod 7) else none
    | _ => none
  decode_encode x := by
    have hlt : x.val < 7 := ZMod.val_lt x
    simp [hlt]
  hashISK bs := bs

/-- Unit scalar `2` in `(ZMod 7)ˣ`. -/
def unit2Z7 : (ZMod 7)ˣ := ⟨2, 4, by decide, by decide⟩

/-- Unit scalar `3` in `(ZMod 7)ˣ`. -/
def unit3Z7 : (ZMod 7)ˣ := ⟨3, 5, by decide, by decide⟩

/-- Sample CPace inputs for `toyCPaceParams`. -/
def toyCPaceInputs : CPaceInputs := ⟨[0x70, 0x77], [0x63, 0x69], [0x73, 0x69, 0x64]⟩

/-- Neutral-element (`0`) injection attack: sending `encode 0 = [0x00]` forces `scalarMultVfy`,
`respond`, `finish`, and `finishSymmetric` to abort with `none`. -/
theorem cpace_neutralElement_aborts_all_steps :
    let st := initiate toyCPaceParams toyCPaceInputs [0x01] unit2Z7
    let zeroPeer : CPaceMessage := ⟨[0x00], [0x02]⟩
    scalarMultVfy toyCPaceParams unit2Z7 [0x00] = none ∧
      respond toyCPaceParams toyCPaceInputs zeroPeer [0x02] unit3Z7 = none ∧
      finish toyCPaceParams st toyCPaceInputs.sid zeroPeer = none ∧
      finishSymmetric toyCPaceParams st toyCPaceInputs.sid zeroPeer = none := by
  decide

/-- Malformed peer share encodings (empty `[]`, out-of-range `[0x07]` and `[0xff]`, and oversized
`[0x01, 0x00]`) all force CPace `scalarMultVfy`, `respond`, and `finish` to abort with `none`. -/
theorem cpace_malformed_share_encodings_rejected :
    let st := initiate toyCPaceParams toyCPaceInputs [0x01] unit2Z7
    scalarMultVfy toyCPaceParams unit2Z7 [] = none ∧
      scalarMultVfy toyCPaceParams unit2Z7 [0x07] = none ∧
      scalarMultVfy toyCPaceParams unit2Z7 [0xff] = none ∧
      scalarMultVfy toyCPaceParams unit2Z7 [0x01, 0x00] = none ∧
      respond toyCPaceParams toyCPaceInputs ⟨[0x07], []⟩ [] unit3Z7 = none ∧
      finish toyCPaceParams st toyCPaceInputs.sid ⟨[0x01, 0x00], []⟩ = none := by
  decide

/-- Honest CPace initiator and responder derive the exact same `ISK`, while a 1-byte tamper in
associated data or the responder's share alters the derived `ISK`. -/
theorem cpace_honest_agreement_and_tamper_detection :
    let st := initiate toyCPaceParams toyCPaceInputs [0xaa] unit2Z7
    let resp := respond toyCPaceParams toyCPaceInputs st.msg [0xbb] unit3Z7
    resp.isSome = true ∧
      (resp.bind fun out => finish toyCPaceParams st toyCPaceInputs.sid out.msg) =
        resp.map (·.isk) ∧
      (resp.bind fun out =>
        finish toyCPaceParams st toyCPaceInputs.sid ⟨out.msg.share, [0xbc]⟩) ≠
        resp.map (·.isk) ∧
      (resp.bind fun out =>
        finish toyCPaceParams st toyCPaceInputs.sid ⟨[0x01], out.msg.ad⟩) ≠
        resp.map (·.isk) := by
  decide

/-! ## RFC 9497 OPRF / VOPRF / POPRF wire framing and domain separation -/

/-- `parseLenPrefixed` accepts the empty field `[0x00, 0x00]` and rejects empty input, 1-byte
truncated header `[0x00]`, payload one byte shorter than declared, and `0xffff` length over a
1-byte tail. -/
theorem oprf_parseLenPrefixed_truncated_rejected :
    parseLenPrefixed [0x00, 0x00] = some ([], []) ∧
      parseLenPrefixed [] = none ∧
      parseLenPrefixed [0x00] = none ∧
      parseLenPrefixed [0x00, 0x03, 0xaa, 0xbb] = none ∧
      parseLenPrefixed [0xff, 0xff, 0x00] = none := by
  decide

/-- RFC 9497 16-bit length boundary (`65535` vs. `65536`): `lenPrefixed` and `compositeInput`
succeed at `65535` and reject `65536` with `none`. -/
theorem oprf_u16_oversized_boundaries :
    (∀ bs : List Byte, bs.length = 65535 → (lenPrefixed bs).isSome) ∧
      (∀ bs : List Byte, bs.length = 65536 → lenPrefixed bs = none) ∧
      (compositeInput [0x01] 65535 [0x02] [0x03]).isSome = true ∧
      compositeInput [0x01] 65536 [0x02] [0x03] = none := by
  refine ⟨fun bs hbs => by simp [hbs], fun bs hbs => by simp [hbs], by decide, by decide⟩

/-- RFC 9497 2-byte length framing defeats boundary-shift concatenation collisions and arity
confusion in both `frameFields` and `finalizeInput`. -/
theorem oprf_frameFields_concat_collision_and_arity_defeated :
    frameFields [[0x61, 0x62], [0x63]] ≠ frameFields [[0x61], [0x62, 0x63]] ∧
      finalizeInput [0x61, 0x62] [0x63] ≠ finalizeInput [0x61] [0x62, 0x63] ∧
      frameFields [[], []] ≠ frameFields [[]] := by
  decide

/-- RFC 9497 domain-separation tags separate modes (`OPRF`, `VOPRF`, `POPRF`), tag kinds
(`HashToGroup`, `HashToScalar`, `DeriveKeyPair`, `Seed`), and ciphersuites (`P256-SHA256`,
`ristretto255-SHA512`, `decaf448-SHAKE256`). -/
theorem oprf_dst_crossMode_crossTag_crossSuite_disjoint :
    let p256 := Ciphersuite.p256Sha256.params.suiteIDBytes
    let r255 := Ciphersuite.ristretto255Sha512.params.suiteIDBytes
    let d448 := Ciphersuite.decaf448Shake256.params.suiteIDBytes
    dst .hashToGroup modeOPRF p256 ≠ dst .hashToGroup modeVOPRF p256 ∧
      dst .hashToGroup modeVOPRF p256 ≠ dst .hashToGroup modePOPRF p256 ∧
      dst .hashToGroup modeOPRF p256 ≠ dst .hashToScalar modeOPRF p256 ∧
      dst .deriveKeyPair modeOPRF p256 ≠ dst .seed modeOPRF p256 ∧
      dst .hashToGroup modeOPRF p256 ≠ dst .hashToGroup modeOPRF r255 ∧
      dst .hashToGroup modeOPRF r255 ≠ dst .hashToGroup modeOPRF d448 := by
  decide

/-- RFC 9497 cross-transcript disjointness: `finalizeInput` vs. `poprfFinalizeInput`,
`compositeInput` vs. `challengeInput`, and `framedInfo` vs. `compositeInput` never collide on
matching payloads. -/
theorem oprf_crossTranscript_disjointness :
    finalizeInput [0x01] [0x02] ≠ poprfFinalizeInput [0x01] [] [0x02] ∧
      compositeInput [0x01] 0 [0x02] [0x03] ≠ challengeInput [0x01] [0x00] [0x02] [0x03] [] ∧
      framedInfo [0x01] ≠ compositeInput [0x01] 0 [0x02] [0x03] := by
  decide

/-- Flipping the counter (`0x00` vs. `0x01` vs. `0xff`) or `info` byte changes RFC 9497
`deriveKeyPairInput`. -/
theorem oprf_deriveKeyPairInput_tamper :
    deriveKeyPairInput [0xaa] [0x01] 0x00 ≠ deriveKeyPairInput [0xaa] [0x01] 0x01 ∧
      deriveKeyPairInput [0xaa] [0x01] 0x00 ≠ deriveKeyPairInput [0xaa] [0x01] 0xff ∧
      deriveKeyPairInput [0xaa] [0x01] 0x00 ≠ deriveKeyPairInput [0xaa] [0x02] 0x00 := by
  decide

/-! ## PQ-PAKE wire encodings, truncation/trailing rejection, and implicit fallback -/

/-- `lvDecodeExact` accepts exact empty/nonempty frames and rejects empty input, 1-byte header,
truncated payload, and a single trailing garbage byte. -/
theorem pqpake_lvDecodeExact_trailing_and_truncated_rejected :
    lvDecodeExact [0x00, 0x00] = some [] ∧
      lvDecodeExact [0x00, 0x01, 0xaa] = some [0xaa] ∧
      lvDecodeExact [] = none ∧
      lvDecodeExact [0x00] = none ∧
      lvDecodeExact [0x00, 0x02, 0xaa] = none ∧
      lvDecodeExact [0x00, 0x01, 0xaa, 0x00] = none := by
  decide

/-- Canonical absent-equals-empty rule in PQ-PAKE §3.1: `lvEncodeOpt none = lvEncodeOpt (some [])`,
distinct from any 1-byte payload including `[0x00]`. -/
theorem pqpake_lvEncodeOpt_none_vs_empty_canonical :
    lvEncodeOpt none = some [0x00, 0x00] ∧
      lvEncodeOpt none = lvEncodeOpt (some []) ∧
      lvEncodeOpt (some [0x00]) ≠ lvEncodeOpt none := by
  decide

/-- `decodePublicContext` rejects 3-field truncation, 5-field extra data, and trailing garbage
bytes, while `encodePublicContext` defeats boundary-shift concatenation collisions across fields. -/
theorem pqpake_publicContext_boundaries_and_collision_defeated :
    let c1 : PublicContext := { sid := [0x61, 0x62], clientID := [0x63] }
    let c2 : PublicContext := { sid := [0x61], clientID := [0x62, 0x63] }
    decodePublicContext [0x00, 0x00, 0x00, 0x00, 0x00, 0x00] = none ∧
      decodePublicContext [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] = none ∧
      decodePublicContext [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] = none ∧
      decodePublicContext [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] = some {} ∧
      encodePublicContext c1 ≠ encodePublicContext c2 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    decodePublicContext_eq_some_iff.mpr (by decide +kernel), by decide +kernel⟩

/-- `encodeOquakeInit` / `decodeOquakeInit` enforce exact field lengths, rejecting 1-byte short,
1-byte long, and empty wire streams, and separating 1-byte tampers in `s`, `t`, and `rho`. -/
theorem pqpake_oquakeInit_length_and_tamper :
    let valid : OquakeInitMsg := ⟨[0x01, 0x02], [0x03, 0x04, 0x05], [0x06]⟩
    let shortField : OquakeInitMsg := ⟨[0x01], [0x03, 0x04, 0x05], [0x06]⟩
    let tampered : OquakeInitMsg := ⟨[0x01, 0x02], [0x03, 0x04, 0x04], [0x06]⟩
    encodeOquakeInit 2 3 1 shortField = none ∧
      decodeOquakeInit 2 3 1 [] = none ∧
      decodeOquakeInit 2 3 1 [0x01, 0x02, 0x03, 0x04, 0x05] = none ∧
      decodeOquakeInit 2 3 1 [0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07] = none ∧
      decodeOquakeInit 2 3 1 [0x01, 0x02, 0x03, 0x04, 0x05, 0x06] = some valid ∧
      encodeOquakeInit 2 3 1 valid ≠ encodeOquakeInit 2 3 1 tampered :=
  ⟨by decide, by decide, by decide, by decide, rfl, by decide⟩

/-- `decodeOquakeResp` and `decodePCChallenge` reject truncated and trailing-byte wire encodings. -/
theorem pqpake_oquakeResp_and_pcChallenge_boundaries :
    decodeOquakeResp 2 2 [0x01, 0x02, 0x03] = none ∧
      decodeOquakeResp 2 2 [0x01, 0x02, 0x03, 0x04, 0x05] = none ∧
      decodeOquakeResp 2 2 [0x01, 0x02, 0x03, 0x04] = some ⟨[0x01, 0x02], [0x03, 0x04]⟩ ∧
      decodePCChallenge 0 1 (List.replicate 32 0) = none ∧
      decodePCChallenge 0 1 (List.replicate 34 0) = none ∧
      (decodePCChallenge 0 1 (List.replicate 33 0)).isSome = true :=
  ⟨by decide, by decide, rfl, by decide, by decide, by decide⟩

/-- `decodeRegistration` rejects truncated fixed prefixes, truncated `lv`-framed identifiers, and
trailing bytes, while round-tripping valid registration messages. -/
theorem pqpake_registration_boundaries :
    let salt := List.replicate 32 (0x11 : Byte)
    let v : List Byte := [0x22]
    let pk : List Byte := [0x33]
    let kb := List.replicate 32 (0x44 : Byte)
    let reg : RegistrationMsg := ⟨salt, v, pk, kb, [0x75], []⟩
    let wire := salt ++ v ++ pk ++ kb ++ [0x00, 0x01, 0x75, 0x00, 0x00]
    decodeRegistration 1 1 (wire.take 65) = none ∧
      decodeRegistration 1 1 (wire.take 70) = none ∧
      decodeRegistration 1 1 (wire ++ [0x00]) = none ∧
      encodeRegistration 1 1 reg = some wire ∧
      decodeRegistration 1 1 wire = some reg := by
  have henc :
      encodeRegistration 1 1
        ⟨List.replicate 32 0x11, [0x22], [0x33], List.replicate 32 0x44, [0x75], []⟩ =
        some (List.replicate 32 0x11 ++ [0x22] ++ [0x33] ++ List.replicate 32 0x44 ++
          [0x00, 0x01, 0x75, 0x00, 0x00]) := by
    decide +kernel
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, henc,
    decodeRegistration_eq_some_iff.mpr henc⟩

/-- `xorBytes` handles all-zero identity, all-`0xff` inversion, and self-cancellation, while
silently truncating mismatched lengths via `List.zipWith` (explaining why untrusted wire inputs
must pass `decode*` length validation first). -/
theorem pqpake_xorBytes_edges_and_zipTruncation :
    xorBytes [0x12, 0xab] [0x00, 0x00] = [0x12, 0xab] ∧
      xorBytes [0x12, 0xab] [0xff, 0xff] = [0xed, 0x54] ∧
      xorBytes [0x12, 0xab] [0x12, 0xab] = [0x00, 0x00] ∧
      (xorBytes [0x12, 0xab] [0xff]).length = 1 := by
  decide

/-- Minimal concrete `KDFSpec` returning deterministic length-exact byte lists for executable
`OQUAKE` tamper checks. -/
@[expose] def toyKDF : KDFSpec where
  nx := 4
  extract salt ikm :=
    let acc : ℕ := (salt ++ ikm).foldl (fun a b => (a * 31 + b.val + 1) % 256) 7
    [⟨acc % 256, Nat.mod_lt _ (by decide)⟩, ⟨(acc + 17) % 256, Nat.mod_lt _ (by decide)⟩,
      ⟨(acc + 53) % 256, Nat.mod_lt _ (by decide)⟩, ⟨(acc + 97) % 256, Nat.mod_lt _ (by decide)⟩]
  expand prk info len :=
    let seed : ℕ := (prk ++ info).foldl (fun a b => (a * 17 + b.val + 3) % 256) 11
    (List.range len).map fun i => ⟨(seed + 13 * i) % 256, Nat.mod_lt _ (by decide)⟩
  extract_length _ _ := rfl
  expand_length _ _ len := by simp

/-- Minimal concrete `BUASkemSpec` (`Npk = 4`, `Nt = 2`, `Nrho = 2`, `Nct = 2`) rejecting
ciphertexts whose first byte does not equal `sk[0] ^^^ 0x5a`. -/
@[expose] def toyBUASkem : BUASkemSpec where
  KeyGenRand := Byte
  EncRand := Byte
  nPk := 4
  nUt := 2
  nRho := 2
  nCt := 2
  nUt_add_nRho := rfl
  keyGen r := ([r], [r, r + 1, r + 2, r + 3])
  split pk := (pk.take 2, pk.drop 2)
  combine ut rho := ut ++ rho
  encaps pk r :=
    let k0 := pk.getD 0 0
    ([k0 + r, k0 + r + 1], [⟨k0.val ^^^ 0x5a, Nat.xor_lt_two_pow k0.isLt (by decide)⟩, r])
  decaps ct sk :=
    match ct, sk with
    | [c0, r], [s0] =>
      if c0.val = s0.val ^^^ 0x5a then some [s0 + r, s0 + r + 1] else none
    | _, _ => none
  keyGen_pk_length _ := rfl
  split_ut_length pk h := by simp [h]
  split_rho_length pk h := by simp [h]
  combine_length ut rho hu hr := by simp [hu, hr]
  combine_split pk _ := List.take_append_drop 2 pk
  split_combine ut rho hu _ := by simp [hu]
  encaps_ct_length _ _ _ := rfl

/-- Minimal executable `OquakeConfig` over `toyBUASkem` and `toyKDF`. -/
@[expose] def toyOquakeCfg : OquakeConfig where
  bua := toyBUASkem
  kdf := toyKDF
  dst := [0x4f, 0x51]
  nR := 2
  nKc := 2
  nKey := 2

/-- `OQUAKE` honest agreement and Wycheproof implicit-rejection check: a 1-byte tamper in the
responder's confirmation tag OR a tampered ciphertext causing `decaps = none` both silently return
`fallbackKey` rather than the honest session key. -/
theorem pqpake_oquakeFinish_tamperedConfirm_and_decapsError_fallback :
    let prs : List Byte := [0x70, 0x77]
    let pubCtx : List Byte := [0x00, 0x00]
    let r : List Byte := [0x11, 0x22]
    let fallback : List Byte := [0xde, 0xad]
    let run := (oquakeInit toyOquakeCfg prs pubCtx none (0x05 : Byte) r).bind fun (st, initMsg) =>
      (oquakeRespond toyOquakeCfg prs pubCtx none initMsg (0x09 : Byte)).map fun resp =>
        (st, resp)
    run.isSome = true ∧
      (run.bind fun (st, resp) =>
        (oquakeFinish toyOquakeCfg st resp.msg fallback).map (·.key)) =
        run.map (·.2.key) ∧
      (run.bind fun (st, resp) =>
        let badConfirm : OquakeRespMsg :=
          { resp.msg with confirm := xorBytes resp.msg.confirm [0x01, 0x00] }
        (oquakeFinish toyOquakeCfg st badConfirm fallback).map (·.key)) =
        some fallback ∧
      (run.bind fun (st, resp) =>
        let badCt : OquakeRespMsg :=
          { resp.msg with ct := xorBytes resp.msg.ct [0x01, 0x00] }
        (oquakeFinish toyOquakeCfg st badCt fallback).map (·.key)) =
        some fallback ∧
      run.map (·.2.key) ≠ some fallback := by
  decide +kernel

end CslibFrontierTests.Crypto.AdversarialVectors.PAKEAndFraming
