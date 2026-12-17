/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Primitives.ByteString.BigEndian
public import CslibFrontier.Crypto.Protocols.OPRF.RFC9497.BatchedDLEQ
public import CslibFrontier.Crypto.Protocols.OPRF.RFC9497.Spec
public import CslibFrontier.Crypto.Protocols.OPRF.RFC9497.WireFormat
public import CslibFrontier.Crypto.Protocols.OPRF.RFC9497.WordPPT
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.FiatShamirNIZK
import CslibFrontier.Crypto.Protocols.DLEQVRF
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.SuppCases

/-!
# RFC 9497 Non-Interactive DLEQ Proofs, Three-Mode Protocol, and ROM Soundness

Additive protocol, batched Fiat–Shamir proof, and random-oracle security layer atop
`CslibFrontier.Crypto.Protocols.OPRF.RFC9497.WireFormat`,
`CslibFrontier.Crypto.Protocols.OPRF.RFC9497.WordPPT`,
`CslibFrontier.Crypto.Protocols.OPRF.RFC9497.Spec`, and
`CslibFrontier.Crypto.Protocols.OPRF.RFC9497.BatchedDLEQ` (RFC 9497: Davidson, Faz-Hernandez,
Sullivan, and Wood, 2023; locator not verified):

* **Wire transcripts, codecs, and config records:** `modeWireByte` (bridging `Spec.Mode` to
  `Wire.modeOPRF`, `Wire.modeVOPRF`, and `Wire.modePOPRF`),
  `wordCheckNonzero_eq_isSome_decodeNonzero` (bridging `WordPPT.wordCheckNonzero` to
  `Spec.decodeNonzero`), `poprfInfoInput` (`"Info" || I2OSP(|info|, 2) || info`),
  `deriveKeyPairInput` (`seed || I2OSP(|info|, 2) || info`),
  `i2ospSerializeWord`, `WordDleqProof` (with `WordDleqProof.toBatchedProof`), `GroupWireConfig`
  (with canonical `GroupWireConfig.ofI2osp`, `GroupWireConfig.toDLEQHashes`, and derived
  domain-separation tags from `WireFormat`), and `HashOracles`.
* **Batched Fiat–Shamir proof (`WordDleqProof`):** `wordCompositeCoeffsLoop`,
  `wordDeriveCompositeCoeffs`, `wordComputeCompositesWithWire`, `wireChallengeTranscript`,
  `wordDleqChallenge`, `wordDleqVerifyCompositeProof`, `wordDleqVerifyProof`, and
  `wordDleqGenerateProof`, wiring `Wire.seedInput`, `Wire.compositeInput`, and
  `Wire.challengeInput` to `WordPPT.wordComputeComposites`, `wordDleqCommit`, `wordDleqRespond`,
  and `wordDleqReconstruct`, with honest completeness (`wordDleqVerifyProof_generateProof`) and
  exact agreement with `BatchedDLEQ.verifyProof` (`wordDleqVerifyProof_eq_batchedVerifyProof`).
* **Three-mode RFC 9497 protocol (`Blind`, `BlindEvaluate`, `Finalize`, `Evaluate`):**
  `wordProtocolBlind`, `wordProtocolBlindEvaluate`, `wordProtocolBlindEvaluateBatch`,
  `wordProtocolFinalize`, `wordProtocolFinalizeBatch`, and `wordProtocolEvaluate` across `OPRF`,
  `VOPRF`, and `POPRF`, with unified single-query and batch honest-run correctness matching
  `wordProtocolEvaluate`, bridge theorems to `Spec.evaluate` and `Spec.poprfEvaluate`,
  identity/zero-tweak/bad-proof rejection laws, and `2 / 2 ^ n` statistical request blindness
  (`wordProtocolBlind_receiver_blindness`).
* **Batch soundness and Fiat–Shamir ROM security:**
  * `toOuterMeasure_composite_collision_le` and `toOuterMeasure_wordComputeComposites_collision_le`:
    unconditional `1 / F.order d` random-linear-combination soundness bound when at least one pair
    `(cs i, ds i)` violates `ds i = sk • cs i`.
  * `wordDleqRomProve`, `wordDleqRomVerify`, and `wordDleqRomVerify_complete`: lazy random-oracle
    completeness over `Wire.challengeInput` transcripts.
  * `wordDleq_chaumPedersen_accepts_iff`,
    `wordDleq_composite_fiatShamir_wrongOutput_soundness_rom_le`,
    `wordDleq_batch_wrongOutput_soundness_rom_le`,
    `wordDleq_adaptive_wrongOutput_soundness_rom_le`, and `wordDleq_fiatShamir_nizk_advantage_le`:
    concrete ROM wrong-output soundness (`(Qro + 1) / q`, `(Qro + 2) / q` with uniform composite
    batching, and adaptive `Qp * (Qp + Qro) / q + (Qro + 1) / q`) and multi-theorem adaptive HVZK
    (`Qp * (Qp + Qro) / q`) via `SigmaProtocol.chaumPedersen` (`DLEQVRF`).

## Scope and model boundaries

Hash-to-group, hash-to-scalar, and finalize hashing are parameterized explicitly via `HashOracles`
or lazy programmable `ROMSignature.oracle` queries rather than instantiated with concrete
SHA/elliptic-curve hash-to-curve algorithms; UC interactive session composition remains in `UCOPRF/`
(`#17987`).
-/

public section

namespace Cslib.Crypto.Protocols.OPRF.RFC9497

open Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.OPRF
open Cslib.Crypto.Protocols.SigmaProtocol Cslib.Probability
open scoped ENNReal NNReal

/-! ### Mode wire bytes, missing wire transcripts, and codecs -/

/-- Convert a `Spec.Mode` tag (`UInt8`) to `Cslib.Crypto.Byte` (`Fin 256`). -/
@[expose] def modeWireByte (m : Mode) : Byte := m.toByte.toFin

/-- `modeWireByte` agrees with `Wire.modeOPRF`, `Wire.modeVOPRF`, and `Wire.modePOPRF`. -/
theorem modeWireByte_eq :
    modeWireByte .oprf = Wire.modeOPRF ∧
      modeWireByte .voprf = Wire.modeVOPRF ∧
      modeWireByte .poprf = Wire.modePOPRF := by
  decide

/-- `modeWireByte` is injective across `.oprf`, `.voprf`, and `.poprf`. -/
theorem modeWireByte_injective : Function.Injective modeWireByte := by
  intro a b h
  cases a <;> cases b <;> first | rfl | cases h

/-- `WordPPT.wordCheckNonzero` agrees exactly with `(Spec.decodeNonzero F d w).isSome`. -/
theorem wordCheckNonzero_eq_isSome_decodeNonzero (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (w : List Bool) :
    WordPPT.wordCheckNonzero F d w = (decodeNonzero F d w).isSome := by
  apply Bool.eq_iff_iff.mpr
  rw [WordPPT.wordCheckNonzero_eq_true_iff, Option.isSome_iff_exists]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, decodeNonzero_eq_some_iff.mpr ⟨rfl, hx⟩⟩
  · rintro ⟨x, hdec⟩
    obtain ⟨hw, hx⟩ := decodeNonzero_eq_some_iff.mp hdec
    exact ⟨x, hx, hw⟩

/-- RFC 9497 `POPRF` tweak hash input `"Info" || I2OSP(|info|, 2) || info`, returning `none` when
`65536 ≤ info.length` (Davidson, Faz-Hernandez, Sullivan, and Wood, 2023; locator not verified). -/
@[expose] def poprfInfoInput (info : List Byte) : Option (List Byte) :=
  (Wire.lenPrefixed info).map (Wire.asciiBytes "Info" ++ ·)

/-- `poprfInfoInput info` succeeds iff `info.length < 65536`. -/
theorem poprfInfoInput_isSome_iff {info : List Byte} :
    (poprfInfoInput info).isSome = true ↔ info.length < 65536 := by
  simp only [poprfInfoInput, Option.isSome_map, Wire.lenPrefixed_isSome_iff]

/-- `poprfInfoInput` is injective on successful byte inputs. -/
theorem poprfInfoInput_injective {info₁ info₂ t : List Byte}
    (h₁ : poprfInfoInput info₁ = some t) (h₂ : poprfInfoInput info₂ = some t) :
    info₁ = info₂ := by
  simp only [poprfInfoInput, Option.map_eq_some_iff] at h₁ h₂
  obtain ⟨f₁, hf₁, rfl⟩ := h₁
  obtain ⟨f₂, hf₂, heq⟩ := h₂
  have hfeq : f₂ = f₁ := (List.append_right_inj _).mp heq
  exact Wire.lenPrefixed_injective hf₁ (hfeq ▸ hf₂)

/-- RFC 9497 `DeriveKeyPair` hash input `seed || I2OSP(|info|, 2) || info`, returning `none` when
`65536 ≤ info.length` (Davidson, Faz-Hernandez, Sullivan, and Wood, 2023; locator not verified). -/
@[expose] def deriveKeyPairInput (seed info : List Byte) : Option (List Byte) :=
  (Wire.lenPrefixed info).map (seed ++ ·)

/-- `deriveKeyPairInput` is injective on equal-length seeds and valid `info` inputs. -/
theorem deriveKeyPairInput_injective_of_length_eq {seed₁ seed₂ info₁ info₂ t : List Byte}
    (hlen : seed₁.length = seed₂.length)
    (h₁ : deriveKeyPairInput seed₁ info₁ = some t)
    (h₂ : deriveKeyPairInput seed₂ info₂ = some t) :
    seed₁ = seed₂ ∧ info₁ = info₂ := by
  simp only [deriveKeyPairInput, Option.map_eq_some_iff] at h₁ h₂
  obtain ⟨f₁, hf₁, rfl⟩ := h₁
  obtain ⟨f₂, hf₂, heq⟩ := h₂
  obtain ⟨hs, hf⟩ := List.append_inj heq hlen.symm
  exact ⟨hs.symm, Wire.lenPrefixed_injective hf₁ (hf ▸ hf₂)⟩

/-- Canonical big-endian `I2OSP` serializer for natural-bit group element words `w` satisfying
`(Turing.MultiTapeTM.ofBits w).bits = w`, returning `none` when non-canonical or out of `byteLen`
byte range. -/
@[expose] def i2ospSerializeWord (byteLen : ℕ) (w : List Bool) : Option (List Byte) :=
  if (Turing.MultiTapeTM.ofBits w).bits == w then
    i2osp byteLen (Turing.MultiTapeTM.ofBits w)
  else
    none

/-- `i2ospSerializeWord byteLen` is injective on successful byte outputs. -/
theorem i2ospSerializeWord_injective {byteLen : ℕ} {w₁ w₂ : List Bool} {bs : List Byte}
    (h₁ : i2ospSerializeWord byteLen w₁ = some bs)
    (h₂ : i2ospSerializeWord byteLen w₂ = some bs) : w₁ = w₂ := by
  simp only [i2ospSerializeWord] at h₁ h₂
  by_cases hc₁ : (Turing.MultiTapeTM.ofBits w₁).bits = w₁
  · by_cases hc₂ : (Turing.MultiTapeTM.ofBits w₂).bits = w₂
    · simp only [hc₁, beq_self_eq_true, ↓reduceIte] at h₁
      simp only [hc₂, beq_self_eq_true, ↓reduceIte] at h₂
      rw [← hc₁, ← hc₂, i2osp_injective h₁ h₂]
    · simp [hc₂] at h₂
  · simp [hc₁] at h₁

/-- Non-interactive RFC 9497 batched Chaum–Pedersen DLEQ proof `(c, s)` (challenge and response
scalars; Davidson, Faz-Hernandez, Sullivan, and Wood, 2023; locator not verified). -/
structure WordDleqProof where
  /-- Fiat–Shamir challenge scalar `c`. -/
  challenge : ℕ
  /-- Prover response scalar `s`. -/
  response : ℕ
  deriving DecidableEq, Repr

/-- Project a word/scalar `WordDleqProof` onto `BatchedProof q` over `ZMod q`. -/
@[expose] def WordDleqProof.toBatchedProof (q : ℕ) (prf : WordDleqProof) : BatchedProof q :=
  ⟨prf.challenge, prf.response⟩

/-- Ciphersuite, protocol mode, and injective element serialization configuration over `(F, d)`. -/
structure GroupWireConfig (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) where
  /-- RFC 9497 protocol mode (`.oprf`, `.voprf`, or `.poprf`). -/
  mode : Mode
  /-- RFC 9497 ciphersuite providing `suiteIDBytes`, `Ne`, `Ns`, and `Nh`. -/
  suite : Wire.Ciphersuite
  /-- Byte-level element serializer (`SerializeElement`). -/
  serializeElem : List Bool → Option (List Byte)
  /-- Injectivity of `serializeElem` on valid encoded group elements (`F.isElem (d, ·) = true`). -/
  serializeElem_inj : ∀ {w₁ w₂ : List Bool} {b : List Byte},
    F.isElem (d, w₁) = true → F.isElem (d, w₂) = true →
    serializeElem w₁ = some b → serializeElem w₂ = some b → w₁ = w₂

namespace GroupWireConfig

/-- Canonical `GroupWireConfig` instantiating `serializeElem` with `i2ospSerializeWord byteLen`. -/
@[expose] def ofI2osp (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (mode : Mode) (suite : Wire.Ciphersuite) (byteLen : ℕ := suite.params.Ne) :
    GroupWireConfig F d where
  mode := mode
  suite := suite
  serializeElem := i2ospSerializeWord byteLen
  serializeElem_inj := fun _ _ h₁ h₂ => i2ospSerializeWord_injective h₁ h₂

/-- RFC 9497 `HashToGroup` DST for `cfg`. -/
@[expose] def hashToGroupDST {F : DecodablePrimeOrderGroupFamily} {d : F.Desc}
    (cfg : GroupWireConfig F d) : List Byte :=
  Wire.hashToGroupDST (modeWireByte cfg.mode) cfg.suite.params.suiteIDBytes

/-- RFC 9497 `HashToScalar` DST for `cfg`. -/
@[expose] def hashToScalarDST {F : DecodablePrimeOrderGroupFamily} {d : F.Desc}
    (cfg : GroupWireConfig F d) : List Byte :=
  Wire.hashToScalarDST (modeWireByte cfg.mode) cfg.suite.params.suiteIDBytes

end GroupWireConfig

/-- Explicit deterministic hash-oracle interface for RFC 9497 (`HashToGroup`, `HashToScalar`, and
`Hash`). -/
structure HashOracles where
  /-- Domain-separated `HashToGroup(dst, msg)` returning an encoded group element word. -/
  hashToGroup : List Byte → List Byte → List Bool
  /-- Domain-separated `HashToScalar(dst, msg)` returning a scalar natural number. -/
  hashToScalar : List Byte → List Byte → ℕ
  /-- Transcript hash `Hash(msg)` used for `ComputeComposites` `seed` and `Finalize`. -/
  hash : List Byte → List Byte

namespace GroupWireConfig

/-- Wire-derived `ComputeComposites` natural-number weight for `(pk, idx, C, D)` (returning `0` if
serialization or 2-byte framing overflows). -/
@[expose] def compositeWeightNat (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (cfg : GroupWireConfig F d) (H : HashOracles) (pk : F.Carrier d) (idx : ℕ)
    (cElem dElem : F.Carrier d) : ℕ :=
  match cfg.serializeElem (F.encode d pk), cfg.serializeElem (F.encode d cElem),
      cfg.serializeElem (F.encode d dElem) with
  | some pkB, some cB, some dB =>
    match Wire.seedInput pkB (modeWireByte cfg.mode) cfg.suite.params.suiteIDBytes with
    | some seedIn =>
      match Wire.compositeInput (H.hash seedIn) idx cB dB with
      | some compIn => H.hashToScalar cfg.hashToScalarDST compIn % F.order d
      | none => 0
    | none => 0
  | _, _, _ => 0

end GroupWireConfig

/-! ### Batched Fiat–Shamir DLEQ proof generation and verification -/

/-- Recursive `ComputeComposites` weight derivation loop over serialized pairs `(ms, zs)` starting
at index `idx`, hashing each `Wire.compositeInput seed idx mi zi` with `H.hashToScalar`. -/
@[expose] def wordCompositeCoeffsLoop (q : ℕ) (H : HashOracles) (dst seed : List Byte) :
    ℕ → List (List Byte) → List (List Byte) → Option (List ℕ)
  | _, [], [] => some []
  | idx, m :: ms, z :: zs => do
    let compIn ← Wire.compositeInput seed idx m z
    let rest ← wordCompositeCoeffsLoop q H dst seed (idx + 1) ms zs
    pure (H.hashToScalar dst compIn % q :: rest)
  | _, _, _ => none

private theorem wordCompositeCoeffsLoop_ofFn {q : ℕ} {H : HashOracles} {dst seed : List Byte}
    (hSeed : seed.length < 65536) :
    ∀ {k : ℕ} (start : ℕ), start + k ≤ 65536 →
      ∀ (mBytes zBytes : Fin k → List Byte),
        (∀ i, (mBytes i).length < 65536) → (∀ i, (zBytes i).length < 65536) →
        wordCompositeCoeffsLoop q H dst seed start (List.ofFn mBytes) (List.ofFn zBytes) =
          some (List.ofFn fun i : Fin k =>
            match Wire.compositeInput seed (start + i.val) (mBytes i) (zBytes i) with
            | some compIn => H.hashToScalar dst compIn % q
            | none => 0)
  | 0, _, _, _, _, _, _ => rfl
  | k + 1, start, hbound, mBytes, zBytes, hm, hz => by
    have hidx0 : start < 65536 := by omega
    obtain ⟨compIn, hcomp⟩ := Option.isSome_iff_exists.mp
      (Wire.compositeInput_isSome_iff.mpr ⟨hSeed, hidx0, hm 0, hz 0⟩)
    have ih := wordCompositeCoeffsLoop_ofFn (q := q) (H := H) (dst := dst) hSeed (start + 1)
      (by omega) (fun i : Fin k => mBytes i.succ) (fun i : Fin k => zBytes i.succ)
      (fun i => hm i.succ) (fun i => hz i.succ)
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ]
    simp only [wordCompositeCoeffsLoop, hcomp, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def, Fin.val_zero, Nat.add_zero]
    rw [ih]
    refine congrArg (fun rest => some (H.hashToScalar dst compIn % q :: rest)) ?_
    refine congrArg List.ofFn (funext fun i => ?_)
    simp only [Fin.val_succ, Nat.add_right_comm, Nat.add_assoc]

private theorem mapM_serialize_ofFn {F : DecodablePrimeOrderGroupFamily} {d : F.Desc}
    {cfg : GroupWireConfig F d}
    (hSer : ∀ x : F.Carrier d, ∃ b, cfg.serializeElem (F.encode d x) = some b ∧ b.length < 65536) :
    ∀ {k : ℕ} (v : Fin k → F.Carrier d),
      (List.ofFn fun i => F.encode d (v i)).mapM cfg.serializeElem =
        some (List.ofFn fun i => (cfg.serializeElem (F.encode d (v i))).getD []) ∧
      ∀ i, ((cfg.serializeElem (F.encode d (v i))).getD []).length < 65536
  | 0, _ => ⟨rfl, fun i => Fin.elim0 i⟩
  | k + 1, v => by
    obtain ⟨b0, hb0, hb0Len⟩ := hSer (v 0)
    obtain ⟨ihMap, ihLen⟩ := mapM_serialize_ofFn hSer (fun i : Fin k => v i.succ)
    refine ⟨?_, fun i => ?_⟩
    · rw [List.ofFn_succ, List.ofFn_succ, List.mapM_cons, hb0, ihMap]
      simp
    · refine Fin.cases ?_ (fun j => ?_) i
      · simpa [hb0] using hb0Len
      · exact ihLen j

/-- Derive the RFC 9497 `ComputeComposites` scalar weights `coeffs` by hashing `Wire.seedInput`
and per-element `Wire.compositeInput` transcripts through `H` (locator not verified). -/
@[expose] def wordDeriveCompositeCoeffs (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (cfg : GroupWireConfig F d) (H : HashOracles) (pkWord : List Bool)
    (cs ds : List (List Bool)) : Option (List ℕ) := do
  guard (cs.length == ds.length)
  let pkB ← cfg.serializeElem pkWord
  let seedIn ← Wire.seedInput pkB (modeWireByte cfg.mode) cfg.suite.params.suiteIDBytes
  let seed := H.hash seedIn
  let cBytes ← cs.mapM cfg.serializeElem
  let dBytes ← ds.mapM cfg.serializeElem
  wordCompositeCoeffsLoop (F.order d) H cfg.hashToScalarDST seed 0 cBytes dBytes

/-- Derive RFC 9497 `ComputeComposites` weights from `(H, cfg)` and combine `(cs, ds)` via
`WordPPT.wordComputeComposites`. -/
@[expose] def wordComputeCompositesWithWire (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (cfg : GroupWireConfig F d) (H : HashOracles) (pkWord : List Bool)
    (cs ds : List (List Bool)) : Option WordPPT.WordCompositePair := do
  let coeffs ← wordDeriveCompositeCoeffs F d cfg H pkWord cs ds
  WordPPT.wordComputeComposites F d coeffs cs ds

/-- Serialize `(pkWord, comp, comm)` via `cfg.serializeElem` and assemble the RFC 9497
`Wire.challengeInput` transcript bytes (locator not verified). -/
@[expose] def wireChallengeTranscript {F : DecodablePrimeOrderGroupFamily} {d : F.Desc}
    (cfg : GroupWireConfig F d) (pkWord : List Bool) (comp : WordPPT.WordCompositePair)
    (comm : WordPPT.WordDleqCommitment) : Option (List Byte) := do
  let pkB ← cfg.serializeElem pkWord
  let mB ← cfg.serializeElem comp.compositeBase
  let zB ← cfg.serializeElem comp.compositeEval
  let t2B ← cfg.serializeElem comm.t2
  let t3B ← cfg.serializeElem comm.t3
  Wire.challengeInput pkB mB zB t2B t3B

private theorem wireChallengeTranscript_of_encode {F : DecodablePrimeOrderGroupFamily}
    {d : F.Desc} {cfg : GroupWireConfig F d}
    (hSer : ∀ x : F.Carrier d, ∃ b, cfg.serializeElem (F.encode d x) = some b ∧ b.length < 65536)
    (pk M Z t2 t3 : F.Carrier d) :
    ∃ chIn, wireChallengeTranscript cfg (F.encode d pk) ⟨F.encode d M, F.encode d Z⟩
      ⟨F.encode d t2, F.encode d t3⟩ = some chIn := by
  obtain ⟨b1, hb1, hb1L⟩ := hSer pk
  obtain ⟨b2, hb2, hb2L⟩ := hSer M
  obtain ⟨b3, hb3, hb3L⟩ := hSer Z
  obtain ⟨b4, hb4, hb4L⟩ := hSer t2
  obtain ⟨b5, hb5, hb5L⟩ := hSer t3
  obtain ⟨chIn, hchIn⟩ := Option.isSome_iff_exists.mp
    (Wire.challengeInput_isSome_iff.mpr ⟨hb1L, hb2L, hb3L, hb4L, hb5L⟩)
  exact ⟨chIn, by simp [wireChallengeTranscript, hb1, hb2, hb3, hb4, hb5, hchIn]⟩

/-- Compute the RFC 9497 Fiat–Shamir challenge scalar `HashToScalar(challengeInput ...)` reduced
modulo `F.order d` (locator not verified). -/
@[expose] def wordDleqChallenge (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (cfg : GroupWireConfig F d) (H : HashOracles) (pkWord : List Bool)
    (comp : WordPPT.WordCompositePair) (comm : WordPPT.WordDleqCommitment) : Option ℕ :=
  (wireChallengeTranscript cfg pkWord comp comm).map fun chalIn =>
    H.hashToScalar cfg.hashToScalarDST chalIn % F.order d

/-- Group-level Fiat–Shamir challenge hash over `F.Carrier d` induced by `(cfg, H)`. -/
@[expose] def GroupWireConfig.challengeHash (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (cfg : GroupWireConfig F d) (H : HashOracles) (pk M Z t2 t3 : F.Carrier d) :
    ZMod (F.order d) :=
  match wordDleqChallenge F d cfg H (F.encode d pk) ⟨F.encode d M, F.encode d Z⟩
      ⟨F.encode d t2, F.encode d t3⟩ with
  | some c => (c : ZMod (F.order d))
  | none => 0

/-- Group-level `DLEQHashes` weight and challenge adapter induced by `(cfg, H)`. -/
@[expose] def GroupWireConfig.toDLEQHashes (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (cfg : GroupWireConfig F d) (H : HashOracles) :
    DLEQHashes (F.order d) (F.Carrier d) where
  batchWeight pk idx cElem dElem :=
    (cfg.compositeWeightNat F d H pk idx cElem dElem : ZMod (F.order d))
  challenge := cfg.challengeHash F d H

/-- Verify a non-interactive RFC 9497 DLEQ proof `prf` against precomputed composite `(M, Z)`:
check canonical scalar ranges (`challenge < q`, `response < q`), reconstruct `(t₂, t₃)` via
`WordPPT.wordDleqReconstruct`, and check `prf.challenge = wordDleqChallenge ...`. -/
@[expose] def wordDleqVerifyCompositeProof (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (cfg : GroupWireConfig F d) (H : HashOracles) (pkWord : List Bool)
    (comp : WordPPT.WordCompositePair) (prf : WordDleqProof) : Bool :=
  if prf.challenge < F.order d && prf.response < F.order d then
    match WordPPT.wordDleqReconstruct F d pkWord comp prf.challenge prf.response with
    | none => false
    | some comm =>
      match wordDleqChallenge F d cfg H pkWord comp comm with
      | none => false
      | some expectedC => prf.challenge == expectedC
  else
    false

private theorem isElem_parts_of_wordDleqReconstruct_some {F : DecodablePrimeOrderGroupFamily}
    {d : F.Desc} {pkWord : List Bool} {comp : WordPPT.WordCompositePair} {c s : ℕ}
    {comm : WordPPT.WordDleqCommitment}
    (hrec : WordPPT.wordDleqReconstruct F d pkWord comp c s = some comm) :
    ∃ pk M Z,
      pkWord = F.encode d pk ∧
      comp = ⟨F.encode d M, F.encode d Z⟩ ∧
      comm = ⟨F.encode d ((s : ZMod (F.order d)) • F.generator d +
          (c : ZMod (F.order d)) • pk),
        F.encode d ((s : ZMod (F.order d)) • M + (c : ZMod (F.order d)) • Z)⟩ := by
  have hnot : ¬ (F.isElem (d, pkWord) = false ∨ F.isElem (d, comp.compositeBase) = false ∨
      F.isElem (d, comp.compositeEval) = false) := by
    rw [← WordPPT.wordDleqReconstruct_eq_none_iff, hrec]
    exact Option.some_ne_none comm
  have he1 : F.isElem (d, pkWord) = true := by
    cases h : F.isElem (d, pkWord) <;> simp_all
  have he2 : F.isElem (d, comp.compositeBase) = true := by
    cases h : F.isElem (d, comp.compositeBase) <;> simp_all
  have he3 : F.isElem (d, comp.compositeEval) = true := by
    cases h : F.isElem (d, comp.compositeEval) <;> simp_all
  obtain ⟨pk, hpk⟩ := (F.isElem_eq_true_iff d pkWord).mp he1
  obtain ⟨M, hM⟩ := (F.isElem_eq_true_iff d comp.compositeBase).mp he2
  obtain ⟨Z, hZ⟩ := (F.isElem_eq_true_iff d comp.compositeEval).mp he3
  have hcomp : comp = ⟨F.encode d M, F.encode d Z⟩ :=
    WordPPT.WordCompositePair.ext hM.symm hZ.symm
  rw [hpk.symm, hcomp, WordPPT.wordDleqReconstruct_encode] at hrec
  injection hrec with hcomm
  exact ⟨pk, M, Z, hpk.symm, hcomp, hcomm.symm⟩

/-- Exact characterization of `wordDleqVerifyCompositeProof = true`. -/
theorem wordDleqVerifyCompositeProof_eq_true_iff (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (cfg : GroupWireConfig F d) (H : HashOracles) (pkWord : List Bool)
    (comp : WordPPT.WordCompositePair) (prf : WordDleqProof) :
    wordDleqVerifyCompositeProof F d cfg H pkWord comp prf = true ↔
      prf.challenge < F.order d ∧ prf.response < F.order d ∧
        ∃ pk M Z,
          pkWord = F.encode d pk ∧
            comp = ⟨F.encode d M, F.encode d Z⟩ ∧
            wordDleqChallenge F d cfg H pkWord comp
              ⟨F.encode d ((prf.response : ZMod (F.order d)) • F.generator d +
                  (prf.challenge : ZMod (F.order d)) • pk),
                F.encode d ((prf.response : ZMod (F.order d)) • M +
                  (prf.challenge : ZMod (F.order d)) • Z)⟩ =
              some prf.challenge := by
  unfold wordDleqVerifyCompositeProof
  by_cases hr : prf.challenge < F.order d ∧ prf.response < F.order d
  · simp only [hr, decide_true, Bool.and_self, ↓reduceIte]
    constructor
    · intro hv
      cases hrec : WordPPT.wordDleqReconstruct F d pkWord comp prf.challenge prf.response with
      | none => simp [hrec] at hv
      | some comm =>
        obtain ⟨pk, M, Z, hpk, hcomp, hcomm⟩ := isElem_parts_of_wordDleqReconstruct_some hrec
        rw [hrec] at hv
        cases hchal : wordDleqChallenge F d cfg H pkWord comp comm with
        | none => simp [hchal] at hv
        | some expC =>
          simp only [hchal, beq_iff_eq] at hv
          rw [← hv, hcomm] at hchal
          exact ⟨trivial, trivial, pk, M, Z, hpk, hcomp, hchal⟩
    · rintro ⟨_, _, pk, M, Z, rfl, rfl, hchal⟩
      simp [WordPPT.wordDleqReconstruct_encode, hchal]
  · have hbool : (prf.challenge < F.order d && prf.response < F.order d) = false := by
      simpa [Bool.and_eq_true, decide_eq_true_eq] using hr
    simp only [hbool, Bool.false_eq_true, ↓reduceIte, false_iff, not_and]
    exact fun hc hs => False.elim (hr ⟨hc, hs⟩)

/-- Any accepted `wordDleqVerifyCompositeProof` transcript yields an accepted
`WordPPT.wordDleqVerify` commitment witness matching `wordDleqChallenge`. -/
theorem wordDleqVerify_of_wordDleqVerifyCompositeProof
    {F : DecodablePrimeOrderGroupFamily} {d : F.Desc} {cfg : GroupWireConfig F d}
    {H : HashOracles} {pkWord : List Bool} {comp : WordPPT.WordCompositePair}
    {prf : WordDleqProof}
    (h : wordDleqVerifyCompositeProof F d cfg H pkWord comp prf = true) :
    prf.challenge < F.order d ∧ prf.response < F.order d ∧
      ∃ comm, wordDleqChallenge F d cfg H pkWord comp comm = some prf.challenge ∧
        WordPPT.wordDleqVerify F d pkWord comp comm prf.challenge prf.response = true := by
  obtain ⟨hc, hs, pk, M, Z, rfl, rfl, hchal⟩ :=
    (wordDleqVerifyCompositeProof_eq_true_iff F d cfg H pkWord comp prf).mp h
  exact ⟨hc, hs, _, hchal, by simp [WordPPT.wordDleqVerify_encode]⟩

/-- Full non-interactive RFC 9497 batched Chaum–Pedersen DLEQ verifier (`VerifyProof`; Davidson,
Faz-Hernandez, Sullivan, and Wood, 2023; locator not verified): derives composite weights via
`Wire.seedInput`/`Wire.compositeInput`, computes `(M, Z)`, and runs
`wordDleqVerifyCompositeProof`. -/
@[expose] def wordDleqVerifyProof (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (cfg : GroupWireConfig F d) (H : HashOracles) (pkWord : List Bool)
    (cs ds : List (List Bool)) (prf : WordDleqProof) : Bool :=
  match wordComputeCompositesWithWire F d cfg H pkWord cs ds with
  | none => false
  | some comp => wordDleqVerifyCompositeProof F d cfg H pkWord comp prf

/-- Fair-coin non-interactive RFC 9497 batched Chaum–Pedersen DLEQ prover (`GenerateProof`;
Davidson, Faz-Hernandez, Sullivan, and Wood, 2023; locator not verified). -/
@[expose] noncomputable def wordDleqGenerateProof (F : DecodablePrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (cfg : GroupWireConfig F d) (H : HashOracles) (sk : ℕ) (pkWord : List Bool)
    (cs ds : List (List Bool)) : ProbComp (Option WordDleqProof) := do
  let some comp := wordComputeCompositesWithWire F d cfg H pkWord cs ds | return none
  let some st ← WordPPT.wordDleqCommit F n d comp.compositeBase | return none
  let some c := wordDleqChallenge F d cfg H pkWord comp st.commitment | return none
  return some ⟨c, WordPPT.wordDleqRespond F.toPrimeOrderGroupFamily d sk st.nonce c⟩

private theorem wordDeriveCompositeCoeffs_ofFn_eq {F : DecodablePrimeOrderGroupFamily}
    {d : F.Desc} {cfg : GroupWireConfig F d} {H : HashOracles}
    (hSer : ∀ x : F.Carrier d, ∃ b, cfg.serializeElem (F.encode d x) = some b ∧ b.length < 65536)
    (hSeedLen : ∀ x, (H.hash x).length < 65536)
    (pk : F.Carrier d) {k : ℕ} (hk : k ≤ 65536) (cs ds : Fin k → F.Carrier d) :
    wordDeriveCompositeCoeffs F d cfg H (F.encode d pk)
        (List.ofFn fun i => F.encode d (cs i)) (List.ofFn fun i => F.encode d (ds i)) =
      some (List.ofFn fun i : Fin k => cfg.compositeWeightNat F d H pk i.val (cs i) (ds i)) := by
  obtain ⟨pkB, hpkB, hpkBLen⟩ := hSer pk
  have hSeedFit :
      (Wire.seedDST (modeWireByte cfg.mode) cfg.suite.params.suiteIDBytes).length < 65536 := by
    rw [← Wire.lenPrefixed_isSome_iff]
    exact Wire.ciphersuite_seedDST_fit_lenPrefixed cfg.suite (modeWireByte cfg.mode)
  obtain ⟨seedIn, hSeedIn⟩ := Option.isSome_iff_exists.mp
    (Wire.seedInput_isSome_iff.mpr ⟨hpkBLen, hSeedFit⟩)
  obtain ⟨hcMap, hcLen⟩ := mapM_serialize_ofFn hSer cs
  obtain ⟨hdMap, hdLen⟩ := mapM_serialize_ofFn hSer ds
  have hloop := wordCompositeCoeffsLoop_ofFn (q := F.order d) (H := H)
    (dst := cfg.hashToScalarDST) (hSeedLen seedIn) 0 (by omega)
    (fun i => (cfg.serializeElem (F.encode d (cs i))).getD [])
    (fun i => (cfg.serializeElem (F.encode d (ds i))).getD []) hcLen hdLen
  simp only [wordDeriveCompositeCoeffs, List.length_ofFn, beq_self_eq_true, guard_true, hpkB,
    hSeedIn, hcMap, hdMap, Option.bind_eq_bind, Option.bind_some]
  rw [hloop]
  refine congrArg (some ∘ List.ofFn) (funext fun i => ?_)
  obtain ⟨cB, hcB, _⟩ := hSer (cs i)
  obtain ⟨dB, hdB, _⟩ := hSer (ds i)
  simp [GroupWireConfig.compositeWeightNat, hpkB, hcB, hdB, hSeedIn]

private theorem wordDleqVerifyProof_of_commit {F : DecodablePrimeOrderGroupFamily} {d : F.Desc}
    {cfg : GroupWireConfig F d} {H : HashOracles} (sk : ℕ) (M Z : F.Carrier d)
    (hSer : ∀ x : F.Carrier d, ∃ b, cfg.serializeElem (F.encode d x) = some b ∧ b.length < 65536)
    (st : WordPPT.WordDleqCommitState)
    (hcomm : ∀ c : ℕ, WordPPT.wordDleqVerify F d
      (F.encode d ((sk : ZMod (F.order d)) • F.generator d))
      ⟨F.encode d M, F.encode d Z⟩ st.commitment c
      (WordPPT.wordDleqRespond F.toPrimeOrderGroupFamily d sk st.nonce c) = true) :
    ∃ c, c < F.order d ∧
      wordDleqChallenge F d cfg H (F.encode d ((sk : ZMod (F.order d)) • F.generator d))
        ⟨F.encode d M, F.encode d Z⟩ st.commitment = some c ∧
      wordDleqVerifyCompositeProof F d cfg H
        (F.encode d ((sk : ZMod (F.order d)) • F.generator d))
        ⟨F.encode d M, F.encode d Z⟩
        ⟨c, WordPPT.wordDleqRespond F.toPrimeOrderGroupFamily d sk st.nonce c⟩ = true := by
  let pk := (sk : ZMod (F.order d)) • F.generator d
  obtain ⟨_, _, _, t2, t3, _, _, hcomm0, _, _⟩ :=
    (WordPPT.wordDleqVerify_eq_true_iff F d _ _ _ 0 _).mp (hcomm 0)
  obtain ⟨chIn, hchIn⟩ := wireChallengeTranscript_of_encode hSer pk M Z t2 t3
  let c := H.hashToScalar cfg.hashToScalarDST chIn % F.order d
  have hchal : wordDleqChallenge F d cfg H (F.encode d pk) ⟨F.encode d M, F.encode d Z⟩
      st.commitment = some c := by
    simp [wordDleqChallenge, hcomm0, hchIn, c]
  obtain ⟨pk', M', Z', t2', t3', hpk', hcomp', hcommC, hEq2, hEq3⟩ :=
    (WordPPT.wordDleqVerify_eq_true_iff F d _ _ _ c _).mp (hcomm c)
  have hpkEq : pk' = pk := F.encode_injective d hpk'.symm
  injection hcomp' with hMe' hZe'
  have hMEq : M' = M := F.encode_injective d hMe'.symm
  have hZEq : Z' = Z := F.encode_injective d hZe'.symm
  subst pk' M' Z'
  refine ⟨c, Nat.mod_lt _ (F.prime_order d).pos, hchal, ?_⟩
  rw [wordDleqVerifyCompositeProof_eq_true_iff]
  refine ⟨Nat.mod_lt _ (F.prime_order d).pos,
    WordPPT.wordDleqRespond_lt F.toPrimeOrderGroupFamily d sk st.nonce c, pk, M, Z, rfl, rfl, ?_⟩
  rw [hEq2, hEq3, ← hcommC]
  exact hchal

/-- **Completeness of non-interactive RFC 9497 batched DLEQ proofs**: on any valid key pair
`(sk, sk • g)`, batch `∀ i, ds i = sk • cs i` of length `k ≤ 65536`, bounded serializer `hSer`, and
bounded `H.hash` seed length, every supported run of `wordDleqGenerateProof` returns `some prf`
accepted by `wordDleqVerifyProof`. -/
theorem wordDleqVerifyProof_generateProof (F : DecodablePrimeOrderGroupFamily) {n : ℕ}
    {d : F.Desc} (cfg : GroupWireConfig F d) (H : HashOracles) (sk : ℕ) {k : ℕ} (hk : k ≤ 65536)
    (cs ds : Fin k → F.Carrier d) (hrel : ∀ i, ds i = (sk : ZMod (F.order d)) • cs i)
    (hSer : ∀ x : F.Carrier d, ∃ b, cfg.serializeElem (F.encode d x) = some b ∧ b.length < 65536)
    (hSeedLen : ∀ x, (H.hash x).length < 65536) {opt : Option WordDleqProof}
    (hopt : opt ∈ (wordDleqGenerateProof F n d cfg H sk
      (F.encode d ((sk : ZMod (F.order d)) • F.generator d))
      (List.ofFn fun i => F.encode d (cs i))
      (List.ofFn fun i => F.encode d (ds i))).eval.support) :
    ∃ prf, opt = some prf ∧
      wordDleqVerifyProof F d cfg H (F.encode d ((sk : ZMod (F.order d)) • F.generator d))
        (List.ofFn fun i => F.encode d (cs i))
        (List.ofFn fun i => F.encode d (ds i)) prf = true := by
  let pk := (sk : ZMod (F.order d)) • F.generator d
  let coeffFn : Fin k → ℕ := fun i => cfg.compositeWeightNat F d H pk i.val (cs i) (ds i)
  have hcoeffs := wordDeriveCompositeCoeffs_ofFn_eq hSer hSeedLen pk hk cs ds
  obtain ⟨comp, hcomp, hcommit⟩ := WordPPT.wordDleqVerify_wordDleqRespond_wordDleqCommit F sk 0
    coeffFn cs ds hrel
  have hwire :
      wordComputeCompositesWithWire F d cfg H (F.encode d pk)
          (List.ofFn fun i => F.encode d (cs i)) (List.ofFn fun i => F.encode d (ds i)) =
        some comp := by
    simp only [coeffFn] at hcomp
    simp [wordComputeCompositesWithWire, hcoeffs, hcomp]
  dsimp only [wordDleqGenerateProof] at hopt
  rw [hwire] at hopt
  simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hopt
  obtain ⟨stOpt, hstOpt, hrem⟩ := hopt
  rw [WordPPT.wordComputeComposites_ofFn] at hcomp
  injection hcomp with hcompEq
  obtain ⟨st, rfl, _⟩ := hcommit stOpt hstOpt
  have hcommAll : ∀ c : ℕ, WordPPT.wordDleqVerify F d (F.encode d pk)
      ⟨F.encode d (∑ i, (coeffFn i : ZMod (F.order d)) • cs i),
       F.encode d (∑ i, (coeffFn i : ZMod (F.order d)) • ds i)⟩
      st.commitment c (WordPPT.wordDleqRespond F.toPrimeOrderGroupFamily d sk st.nonce c) =
      true := by
    intro c
    obtain ⟨compC, hcompC, hcommitC⟩ := WordPPT.wordDleqVerify_wordDleqRespond_wordDleqCommit F sk c
      coeffFn cs ds hrel
    rw [WordPPT.wordComputeComposites_ofFn] at hcompC
    injection hcompC with hcompCEq
    have hstOptC : (some st) ∈
        (WordPPT.wordDleqCommit F n d compC.compositeBase).eval.support := by
      simpa only [← hcompCEq, hcompEq] using hstOpt
    obtain ⟨st', hst', hverC⟩ := hcommitC (some st) hstOptC
    injection hst' with hstEq
    rw [← hstEq] at hverC
    simpa [← hcompCEq] using hverC
  obtain ⟨c, _, hchal, hcompV⟩ := wordDleqVerifyProof_of_commit (H := H) sk _ _ hSer st hcommAll
  rw [hcompEq] at hchal hcompV
  dsimp only at hrem
  rw [hchal] at hrem
  simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hrem
  refine ⟨⟨c, WordPPT.wordDleqRespond F.toPrimeOrderGroupFamily d sk st.nonce c⟩, hrem, ?_⟩
  rw [wordDleqVerifyProof, hwire]
  exact hcompV

/-- On canonical scalar ranges `prf.challenge < F.order d` and `prf.response < F.order d` with
bounded serialization `hSer`, `wordDleqVerifyCompositeProof` agrees identically with the challenge
equation against `BatchedDLEQ.reconstructCommitment`. -/
theorem wordDleqVerifyCompositeProof_eq_reconstructCommitment
    (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (cfg : GroupWireConfig F d)
    (H : HashOracles) (pk M Z : F.Carrier d) (prf : WordDleqProof)
    (hc : prf.challenge < F.order d) (hs : prf.response < F.order d)
    (hSer : ∀ x : F.Carrier d, ∃ b, cfg.serializeElem (F.encode d x) = some b ∧ b.length < 65536) :
    let comp : CompositePair (F.Carrier d) := ⟨M, Z⟩
    let comm := reconstructCommitment (F.generator d) pk comp (prf.toBatchedProof (F.order d))
    wordDleqVerifyCompositeProof F d cfg H (F.encode d pk) ⟨F.encode d M, F.encode d Z⟩ prf =
      decide ((prf.challenge : ZMod (F.order d)) =
        cfg.challengeHash F d H pk M Z comm.t2 comm.t3) := by
  intro comp comm
  obtain ⟨chIn, hchIn⟩ := wireChallengeTranscript_of_encode hSer pk M Z comm.t2 comm.t3
  let expectedC := H.hashToScalar cfg.hashToScalarDST chIn % F.order d
  have hchal : wordDleqChallenge F d cfg H (F.encode d pk) ⟨F.encode d M, F.encode d Z⟩
      ⟨F.encode d comm.t2, F.encode d comm.t3⟩ = some expectedC := by
    simp [wordDleqChallenge, hchIn, expectedC]
  have hchHash :
      cfg.challengeHash F d H pk M Z comm.t2 comm.t3 = (expectedC : ZMod (F.order d)) := by
    simp [GroupWireConfig.challengeHash, hchal]
  have hexpLt : expectedC < F.order d := Nat.mod_lt _ (F.prime_order d).pos
  let : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  apply Bool.eq_iff_iff.mpr
  rw [wordDleqVerifyCompositeProof_eq_true_iff, decide_eq_true_eq, hchHash]
  constructor
  · rintro ⟨_, _, pk', M', Z', hpk', hcomp', hchal'⟩
    have hpkEq : pk' = pk := F.encode_injective d hpk'.symm
    injection hcomp' with hMe hZe
    have hMEq : M' = M := F.encode_injective d hMe.symm
    have hZEq : Z' = Z := F.encode_injective d hZe.symm
    subst pk' M' Z'
    have hEqC : wordDleqChallenge F d cfg H (F.encode d pk) ⟨F.encode d M, F.encode d Z⟩
        ⟨F.encode d comm.t2, F.encode d comm.t3⟩ = some prf.challenge := by
      simpa [comm, reconstructCommitment, WordDleqProof.toBatchedProof] using hchal'
    have hpr : prf.challenge = expectedC := Option.some.inj (hEqC.symm.trans hchal)
    rw [hpr]
  · intro heq
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hc, ZMod.val_natCast_of_lt hexpLt] at hv
    refine ⟨hc, hs, pk, M, Z, rfl, rfl, ?_⟩
    simpa [comm, reconstructCommitment, WordDleqProof.toBatchedProof, hv] using hchal

/-- **Exact wire-to-group verifier equivalence**: on batches of length `k ≤ 65536` and canonical
proof scalars, `wordDleqVerifyProof` agrees identically with `BatchedDLEQ.verifyProof` under
`cfg.toDLEQHashes F d H`. -/
theorem wordDleqVerifyProof_eq_batchedVerifyProof (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (cfg : GroupWireConfig F d) (H : HashOracles) (pk : F.Carrier d)
    {k : ℕ} (hk : k ≤ 65536) (cs ds : Fin k → F.Carrier d) (prf : WordDleqProof)
    (hc : prf.challenge < F.order d) (hs : prf.response < F.order d)
    (hSer : ∀ x : F.Carrier d, ∃ b, cfg.serializeElem (F.encode d x) = some b ∧ b.length < 65536)
    (hSeedLen : ∀ x, (H.hash x).length < 65536) :
    let stmt : BatchedStatement (F.Carrier d) := ⟨pk, List.ofFn cs, List.ofFn ds, by simp⟩
    let hashes := cfg.toDLEQHashes F d H
    wordDleqVerifyProof F d cfg H (F.encode d pk)
        (List.ofFn fun i => F.encode d (cs i)) (List.ofFn fun i => F.encode d (ds i)) prf =
      verifyProof (F.generator d) hashes.challenge stmt (hashes.weights stmt)
        (prf.toBatchedProof (F.order d)) := by
  intro stmt hashes
  let wFn : Fin k → ℕ := fun i => cfg.compositeWeightNat F d H pk i.val (cs i) (ds i)
  have hcoeffs := wordDeriveCompositeCoeffs_ofFn_eq hSer hSeedLen pk hk cs ds
  have hcompW :
      wordComputeCompositesWithWire F d cfg H (F.encode d pk)
          (List.ofFn fun i => F.encode d (cs i)) (List.ofFn fun i => F.encode d (ds i)) =
        some ⟨F.encode d (∑ i : Fin k, (wFn i : ZMod (F.order d)) • cs i),
              F.encode d (∑ i : Fin k, (wFn i : ZMod (F.order d)) • ds i)⟩ := by
    simp [wordComputeCompositesWithWire, hcoeffs, WordPPT.wordComputeComposites_ofFn, wFn]
  let e : Fin stmt.Cs.length ≃ Fin k :=
    ⟨fun i => i.cast (by simp [stmt]), fun j => j.cast (by simp [stmt]),
     fun _ => Fin.ext rfl, fun _ => Fin.ext rfl⟩
  have hM : (computeComposites stmt (hashes.weights stmt)).M =
      ∑ i : Fin k, (wFn i : ZMod (F.order d)) • cs i := by
    simp only [computeComposites, DLEQHashes.weights, hashes, GroupWireConfig.toDLEQHashes]
    refine Fintype.sum_equiv e _ (fun j => (wFn j : ZMod (F.order d)) • cs j) fun i => ?_
    simp only [stmt, wFn, Fin.getElem_fin, List.getElem_ofFn, Fin.val_cast]
    rfl
  have hZ : (computeComposites stmt (hashes.weights stmt)).Z =
      ∑ i : Fin k, (wFn i : ZMod (F.order d)) • ds i := by
    simp only [computeComposites, DLEQHashes.weights, hashes, GroupWireConfig.toDLEQHashes]
    refine Fintype.sum_equiv e _ (fun j => (wFn j : ZMod (F.order d)) • ds j) fun i => ?_
    simp only [stmt, wFn, Fin.getElem_fin, List.getElem_ofFn, Fin.val_cast]
    rfl
  have hCompEq : computeComposites stmt (hashes.weights stmt) =
      ⟨∑ i : Fin k, (wFn i : ZMod (F.order d)) • cs i,
       ∑ i : Fin k, (wFn i : ZMod (F.order d)) • ds i⟩ :=
    CompositePair.ext hM hZ
  rw [wordDleqVerifyProof, hcompW]
  dsimp only
  rw [wordDleqVerifyCompositeProof_eq_reconstructCommitment F d cfg H pk _ _ prf hc hs hSer,
    ← hCompEq, ← hM, ← hZ]
  rfl

/-! ### Three-mode RFC 9497 protocol (`Blind`, `BlindEvaluate`, `Finalize`, `Evaluate`) -/

/-- RFC 9497 client `Blind`: hash `input` with `cfg.hashToGroupDST` and apply `WordPPT.wordBlind`
(rejecting invalid or identity elements; Davidson, Faz-Hernandez, Sullivan, and Wood, 2023;
locator not verified). -/
@[expose] noncomputable def wordProtocolBlind (F : DecodablePrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (cfg : GroupWireConfig F d) (H : HashOracles) (input : List Byte) :
    ProbComp (Option OPRF1BlindState) :=
  WordPPT.wordBlind F n d (H.hashToGroup cfg.hashToGroupDST input)

/-- RFC 9497 server `BlindEvaluate` across `.oprf`, `.voprf`, and `.poprf` (single-element;
Davidson, Faz-Hernandez, Sullivan, and Wood, 2023; locator not verified). -/
@[expose] noncomputable def wordProtocolBlindEvaluate (F : DecodablePrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (cfg : GroupWireConfig F d) (H : HashOracles) (sk : ℕ)
    (pkWord blindedWord : List Bool) (info : List Byte) :
    ProbComp (Option (List Bool × Option WordDleqProof)) :=
  match cfg.mode with
  | .oprf =>
    match WordPPT.wordBlindEvaluate F d sk blindedWord with
    | none => return none
    | some ev => return some (ev, none)
  | .voprf => do
    let some ev := WordPPT.wordBlindEvaluate F d sk blindedWord | return none
    let some prf ← wordDleqGenerateProof F n d cfg H sk pkWord [blindedWord] [ev] | return none
    return some (ev, some prf)
  | .poprf => do
    let some infoIn := poprfInfoInput info | return none
    let h3 := H.hashToScalar cfg.hashToScalarDST infoIn
    let some ev := WordPPT.wordPoprfBlindEvaluate F d sk h3 blindedWord | return none
    let tk := WordPPT.wordPoprfTweakedKey F.toPrimeOrderGroupFamily d sk h3
    let tpk := WordPPT.wordPoprfTweakedPK F.toPrimeOrderGroupFamily d pkWord h3
    let some prf ← wordDleqGenerateProof F n d cfg H tk tpk [ev] [blindedWord] | return none
    return some (ev, some prf)

/-- RFC 9497 server batched `BlindEvaluate` producing evaluated elements paired with one batched
DLEQ proof (when `cfg.mode` is `.voprf` or `.poprf`). -/
@[expose] noncomputable def wordProtocolBlindEvaluateBatch (F : DecodablePrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (cfg : GroupWireConfig F d) (H : HashOracles) (sk : ℕ)
    (pkWord : List Bool) (blindedWords : List (List Bool)) (info : List Byte) :
    ProbComp (Option (List (List Bool) × Option WordDleqProof)) :=
  match cfg.mode with
  | .oprf =>
    match blindedWords.mapM (WordPPT.wordBlindEvaluate F d sk) with
    | none => return none
    | some evs => return some (evs, none)
  | .voprf => do
    let some evs := blindedWords.mapM (WordPPT.wordBlindEvaluate F d sk) | return none
    let some prf ← wordDleqGenerateProof F n d cfg H sk pkWord blindedWords evs | return none
    return some (evs, some prf)
  | .poprf => do
    let some infoIn := poprfInfoInput info | return none
    let h3 := H.hashToScalar cfg.hashToScalarDST infoIn
    let some evs := blindedWords.mapM (WordPPT.wordPoprfBlindEvaluate F d sk h3) | return none
    let tk := WordPPT.wordPoprfTweakedKey F.toPrimeOrderGroupFamily d sk h3
    let tpk := WordPPT.wordPoprfTweakedPK F.toPrimeOrderGroupFamily d pkWord h3
    let some prf ← wordDleqGenerateProof F n d cfg H tk tpk evs blindedWords | return none
    return some (evs, some prf)

/-- RFC 9497 client `Finalize` across `.oprf`, `.voprf`, and `.poprf`: enforces nonzero
`evalWord` check, mode-appropriate proof verification, unblinding, and `finalizeInput` /
`poprfFinalizeInput` transcript hashing (locator not verified). -/
@[expose] def wordProtocolFinalize (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (cfg : GroupWireConfig F d) (H : HashOracles) (pkWord : List Bool)
    (input info : List Byte) (st : OPRF1BlindState) (evalWord : List Bool)
    (prfOpt : Option WordDleqProof) : Option (List Byte) := do
  guard (WordPPT.wordCheckNonzero F d evalWord)
  match cfg.mode with
  | .oprf => pure ()
  | .voprf =>
    let prf ← prfOpt
    guard (wordDleqVerifyProof F d cfg H pkWord [st.requestWord] [evalWord] prf)
  | .poprf =>
    let prf ← prfOpt
    let infoIn ← poprfInfoInput info
    let h3 := H.hashToScalar cfg.hashToScalarDST infoIn
    let tpk := WordPPT.wordPoprfTweakedPK F.toPrimeOrderGroupFamily d pkWord h3
    guard (WordPPT.wordCheckNonzero F d tpk)
    guard (wordDleqVerifyProof F d cfg H tpk [evalWord] [st.requestWord] prf)
  let unblindedWord ← WordPPT.wordUnblind F d st.blindExp evalWord
  let unblindedB ← cfg.serializeElem unblindedWord
  let finIn ← match cfg.mode with
    | .poprf => Wire.poprfFinalizeInput input info unblindedB
    | _ => Wire.finalizeInput input unblindedB
  pure (H.hash finIn)

/-- RFC 9497 client batched `Finalize`: verifies all nonzero evaluated words and a single batched
DLEQ proof (in `.voprf`/`.poprf` modes), unblinds each response, and hashes the finalize
transcripts. -/
@[expose] def wordProtocolFinalizeBatch (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (cfg : GroupWireConfig F d) (H : HashOracles) (pkWord : List Bool)
    (inputs : List (List Byte)) (info : List Byte) (sts : List OPRF1BlindState)
    (evalWords : List (List Bool)) (prfOpt : Option WordDleqProof) : Option (List (List Byte)) := do
  guard (sts.length == inputs.length && evalWords.length == inputs.length)
  guard (evalWords.all (WordPPT.wordCheckNonzero F d))
  let reqs := sts.map OPRF1BlindState.requestWord
  match cfg.mode with
  | .oprf => pure ()
  | .voprf =>
    let prf ← prfOpt
    guard (wordDleqVerifyProof F d cfg H pkWord reqs evalWords prf)
  | .poprf =>
    let prf ← prfOpt
    let infoIn ← poprfInfoInput info
    let h3 := H.hashToScalar cfg.hashToScalarDST infoIn
    let tpk := WordPPT.wordPoprfTweakedPK F.toPrimeOrderGroupFamily d pkWord h3
    guard (WordPPT.wordCheckNonzero F d tpk)
    guard (wordDleqVerifyProof F d cfg H tpk evalWords reqs prf)
  let triples := inputs.zip (sts.zip evalWords)
  triples.mapM fun (inp, st, evalWord) => do
    let unblindedWord ← WordPPT.wordUnblind F d st.blindExp evalWord
    let unblindedB ← cfg.serializeElem unblindedWord
    let finIn ← match cfg.mode with
      | .poprf => Wire.poprfFinalizeInput inp info unblindedB
      | _ => Wire.finalizeInput inp unblindedB
    pure (H.hash finIn)

/-- RFC 9497 direct server `Evaluate` across `.oprf`, `.voprf`, and `.poprf` (locator not
verified). -/
@[expose] def wordProtocolEvaluate (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (cfg : GroupWireConfig F d) (H : HashOracles) (sk : ℕ) (input info : List Byte) :
    Option (List Byte) := do
  let hWord := H.hashToGroup cfg.hashToGroupDST input
  guard (WordPPT.wordCheckNonzero F d hWord)
  let evalWord ← match cfg.mode with
    | .poprf =>
      let infoIn ← poprfInfoInput info
      let h3 := H.hashToScalar cfg.hashToScalarDST infoIn
      WordPPT.wordPoprfBlindEvaluate F d sk h3 hWord
    | _ => WordPPT.wordBlindEvaluate F d sk hWord
  let evalB ← cfg.serializeElem evalWord
  let finIn ← match cfg.mode with
    | .poprf => Wire.poprfFinalizeInput input info evalB
    | _ => Wire.finalizeInput input evalB
  pure (H.hash finIn)

private theorem nz_smul_of_ne_zero {F : DecodablePrimeOrderGroupFamily} {d : F.Desc}
    {a : ZMod (F.order d)} {x : F.Carrier d} (ha : a ≠ 0) (hx : x ≠ 0) :
    WordPPT.wordCheckNonzero F d (F.encode d (a • x)) = true := by
  rw [WordPPT.wordCheckNonzero_encode, decide_eq_true_eq]
  intro hzero
  exact hx (by simpa [ha] using congrArg (a⁻¹ • ·) hzero)

private theorem wordBlind_unblind_eval_base {F : DecodablePrimeOrderGroupFamily} {n : ℕ}
    {d : F.Desc} {cfg : GroupWireConfig F d} {H : HashOracles}
    {sk : ℕ} (hsk : (sk : ZMod (F.order d)) ≠ 0) {input : List Byte}
    {h : F.Carrier d} (hh : h ≠ 0)
    (hGroup : H.hashToGroup cfg.hashToGroupDST input = F.encode d h)
    {optSt : Option OPRF1BlindState}
    (hSt : optSt ∈ (wordProtocolBlind F n d cfg H input).eval.support) :
    ∃ r : ℕ, (r : ZMod (F.order d)) ≠ 0 ∧
      optSt = some ⟨r, F.encode d ((r : ZMod (F.order d)) • h)⟩ ∧
      WordPPT.wordCheckNonzero F d
        (F.encode d ((sk : ZMod (F.order d)) • ((r : ZMod (F.order d)) • h))) = true ∧
      WordPPT.wordBlindEvaluate F d sk (F.encode d ((r : ZMod (F.order d)) • h)) =
        some (F.encode d ((sk : ZMod (F.order d)) • ((r : ZMod (F.order d)) • h))) ∧
      WordPPT.wordUnblind F d r
        (F.encode d ((sk : ZMod (F.order d)) • ((r : ZMod (F.order d)) • h))) =
        some (F.encode d ((sk : ZMod (F.order d)) • h)) := by
  have hblind : optSt ∈ (WordPPT.wordBlind F n d (F.encode d h)).eval.support := by
    simpa [wordProtocolBlind, hGroup] using hSt
  obtain ⟨r, -, _, hr0, rfl⟩ := WordPPT.exists_of_mem_support_wordBlind hh hblind
  have hreq : (r : ZMod (F.order d)) • h ≠ 0 := smul_ne_zero hr0 hh
  have hev : WordPPT.wordBlindEvaluate F d sk (F.encode d ((r : ZMod (F.order d)) • h)) =
      some (F.encode d ((sk : ZMod (F.order d)) • ((r : ZMod (F.order d)) • h))) := by
    simp [WordPPT.wordBlindEvaluate_encode, hreq]
  have hunb := WordPPT.wordUnblind_wordBlindEvaluate_wordBlind F sk hh hblind
  simp only [Option.bind_eq_bind, Option.bind_some, hev] at hunb
  exact ⟨r, hr0, rfl, nz_smul_of_ne_zero hsk hreq, hev, hunb⟩

private theorem protocol_correct_oprf {F : DecodablePrimeOrderGroupFamily} {n : ℕ} {d : F.Desc}
    {cfg : GroupWireConfig F d} {H : HashOracles} (hm : cfg.mode = .oprf)
    {sk : ℕ} (hsk : (sk : ZMod (F.order d)) ≠ 0) {pkWord : List Bool}
    {input info : List Byte} {h : F.Carrier d} (hh : h ≠ 0)
    (hGroup : H.hashToGroup cfg.hashToGroupDST input = F.encode d h)
    {optSt : Option OPRF1BlindState}
    (hSt : optSt ∈ (wordProtocolBlind F n d cfg H input).eval.support)
    {optEval : Option (List Bool × Option WordDleqProof)}
    (hEval : optEval ∈
      (match optSt with
        | none => (pure none : ProbComp (Option (List Bool × Option WordDleqProof)))
        | some st => wordProtocolBlindEvaluate F n d cfg H sk pkWord
            st.requestWord info).eval.support)
    {unbB finIn : List Byte}
    (hSerOut : cfg.serializeElem (F.encode d ((sk : ZMod (F.order d)) • h)) = some unbB)
    (hFin : Wire.finalizeInput input unbB = some finIn) :
    (do
      let st ← optSt
      let (ev, prf) ← optEval
      wordProtocolFinalize F d cfg H pkWord input info st ev prf) =
      wordProtocolEvaluate F d cfg H sk input info ∧
    wordProtocolEvaluate F d cfg H sk input info = some (H.hash finIn) := by
  obtain ⟨r, -, hstEq, hnz, hev, hunb⟩ := wordBlind_unblind_eval_base hsk hh hGroup hSt
  subst hstEq
  dsimp only [wordProtocolBlindEvaluate] at hEval
  simp only [hm, hev, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hEval
  subst hEval
  have hevalDirect : wordProtocolEvaluate F d cfg H sk input info = some (H.hash finIn) := by
    have hhnz : WordPPT.wordCheckNonzero F d (F.encode d h) = true := by
      simp [WordPPT.wordCheckNonzero_encode, hh]
    simp [wordProtocolEvaluate, hGroup, hhnz, hm, WordPPT.wordBlindEvaluate_encode, hh,
      hSerOut, hFin]
  refine ⟨?_, hevalDirect⟩
  dsimp only [Option.bind_eq_bind, Option.bind_some]
  rw [hevalDirect]
  simp [wordProtocolFinalize, hm, hnz, hunb, hSerOut, hFin]

private theorem protocol_correct_voprf {F : DecodablePrimeOrderGroupFamily} {n : ℕ} {d : F.Desc}
    {cfg : GroupWireConfig F d} {H : HashOracles} (hm : cfg.mode = .voprf)
    {sk : ℕ} (hsk : (sk : ZMod (F.order d)) ≠ 0) {input info : List Byte}
    {h : F.Carrier d} (hh : h ≠ 0)
    (hGroup : H.hashToGroup cfg.hashToGroupDST input = F.encode d h)
    (hSer : ∀ x : F.Carrier d, ∃ b, cfg.serializeElem (F.encode d x) = some b ∧ b.length < 65536)
    (hSeedLen : ∀ x, (H.hash x).length < 65536)
    {optSt : Option OPRF1BlindState}
    (hSt : optSt ∈ (wordProtocolBlind F n d cfg H input).eval.support)
    {optEval : Option (List Bool × Option WordDleqProof)}
    (hEval : optEval ∈
      (match optSt with
        | none => (pure none : ProbComp (Option (List Bool × Option WordDleqProof)))
        | some st => wordProtocolBlindEvaluate F n d cfg H sk
            (F.encode d ((sk : ZMod (F.order d)) • F.generator d))
            st.requestWord info).eval.support)
    {unbB finIn : List Byte}
    (hSerOut : cfg.serializeElem (F.encode d ((sk : ZMod (F.order d)) • h)) = some unbB)
    (hFin : Wire.finalizeInput input unbB = some finIn) :
    (do
      let st ← optSt
      let (ev, prf) ← optEval
      wordProtocolFinalize F d cfg H
        (F.encode d ((sk : ZMod (F.order d)) • F.generator d)) input info st ev prf) =
      wordProtocolEvaluate F d cfg H sk input info ∧
    wordProtocolEvaluate F d cfg H sk input info = some (H.hash finIn) := by
  obtain ⟨r, -, hstEq, hnz, hev, hunb⟩ := wordBlind_unblind_eval_base hsk hh hGroup hSt
  subst hstEq
  dsimp only [wordProtocolBlindEvaluate] at hEval
  simp only [hm, hev, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hEval
  obtain ⟨prfOpt, hprfOpt, hEvalEq⟩ := hEval
  have hcs : ([F.encode d ((r : ZMod (F.order d)) • h)] : List (List Bool)) =
      List.ofFn fun _ : Fin 1 => F.encode d ((r : ZMod (F.order d)) • h) := rfl
  have hds : ([F.encode d ((sk : ZMod (F.order d)) • ((r : ZMod (F.order d)) • h))] :
      List (List Bool)) = List.ofFn fun _ : Fin 1 =>
        F.encode d ((sk : ZMod (F.order d)) • ((r : ZMod (F.order d)) • h)) := rfl
  rw [hcs, hds] at hprfOpt
  obtain ⟨prf, rfl, hver⟩ := wordDleqVerifyProof_generateProof F cfg H sk (by decide)
    (fun _ => (r : ZMod (F.order d)) • h)
    (fun _ => (sk : ZMod (F.order d)) • ((r : ZMod (F.order d)) • h))
    (fun _ => rfl) hSer hSeedLen hprfOpt
  simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hEvalEq
  subst hEvalEq
  have hevalDirect : wordProtocolEvaluate F d cfg H sk input info = some (H.hash finIn) := by
    have hhnz : WordPPT.wordCheckNonzero F d (F.encode d h) = true := by
      simp [WordPPT.wordCheckNonzero_encode, hh]
    simp [wordProtocolEvaluate, hGroup, hhnz, hm, WordPPT.wordBlindEvaluate_encode, hh,
      hSerOut, hFin]
  refine ⟨?_, hevalDirect⟩
  dsimp only [Option.bind_eq_bind, Option.bind_some]
  rw [hevalDirect]
  simp only [wordProtocolFinalize, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    hm, hnz, guard_true, hcs, hds, hver, hunb, hSerOut, hFin]

private theorem protocol_correct_poprf {F : DecodablePrimeOrderGroupFamily} {n : ℕ} {d : F.Desc}
    {cfg : GroupWireConfig F d} {H : HashOracles} (hm : cfg.mode = .poprf)
    {sk : ℕ} {input info : List Byte} {h : F.Carrier d} (hh : h ≠ 0)
    (hGroup : H.hashToGroup cfg.hashToGroupDST input = F.encode d h)
    {infoIn : List Byte} (hInfoIn : poprfInfoInput info = some infoIn)
    (htk : (sk + H.hashToScalar cfg.hashToScalarDST infoIn : ZMod (F.order d)) ≠ 0)
    (hSer : ∀ x : F.Carrier d, ∃ b, cfg.serializeElem (F.encode d x) = some b ∧ b.length < 65536)
    (hSeedLen : ∀ x, (H.hash x).length < 65536)
    {optSt : Option OPRF1BlindState}
    (hSt : optSt ∈ (wordProtocolBlind F n d cfg H input).eval.support)
    {optEval : Option (List Bool × Option WordDleqProof)}
    (hEval : optEval ∈
      (match optSt with
        | none => (pure none : ProbComp (Option (List Bool × Option WordDleqProof)))
        | some st => wordProtocolBlindEvaluate F n d cfg H sk
            (F.encode d ((sk : ZMod (F.order d)) • F.generator d))
            st.requestWord info).eval.support)
    {unbB finIn : List Byte}
    (hSerOut : cfg.serializeElem
      (F.encode d ((sk + H.hashToScalar cfg.hashToScalarDST infoIn : ZMod (F.order d))⁻¹ • h)) =
      some unbB)
    (hFin : Wire.poprfFinalizeInput input info unbB = some finIn) :
    (do
      let st ← optSt
      let (ev, prf) ← optEval
      wordProtocolFinalize F d cfg H
        (F.encode d ((sk : ZMod (F.order d)) • F.generator d)) input info st ev prf) =
      wordProtocolEvaluate F d cfg H sk input info ∧
    wordProtocolEvaluate F d cfg H sk input info = some (H.hash finIn) := by
  let h3 := H.hashToScalar cfg.hashToScalarDST infoIn
  let tk := WordPPT.wordPoprfTweakedKey F.toPrimeOrderGroupFamily d sk h3
  have htkCast : (tk : ZMod (F.order d)) = (sk + h3 : ZMod (F.order d)) :=
    WordPPT.wordPoprfTweakedKey_cast F.toPrimeOrderGroupFamily d sk h3
  have htkZ : (tk : ZMod (F.order d)) ≠ 0 := by simpa [htkCast] using htk
  have hblind : optSt ∈ (WordPPT.wordBlind F n d (F.encode d h)).eval.support := by
    simpa [wordProtocolBlind, hGroup] using hSt
  obtain ⟨r, -, _, hr0, rfl⟩ := WordPPT.exists_of_mem_support_wordBlind hh hblind
  have hreq : (r : ZMod (F.order d)) • h ≠ 0 := smul_ne_zero hr0 hh
  have hnz := nz_smul_of_ne_zero (inv_ne_zero htk) hreq
  have hev : WordPPT.wordPoprfBlindEvaluate F d sk (H.hashToScalar cfg.hashToScalarDST infoIn)
      (F.encode d ((r : ZMod (F.order d)) • h)) =
      some (F.encode d ((sk + h3 : ZMod (F.order d))⁻¹ • ((r : ZMod (F.order d)) • h))) := by
    simp [WordPPT.wordPoprfBlindEvaluate_encode, htk, hreq, h3]
  have htpk : WordPPT.wordPoprfTweakedPK F.toPrimeOrderGroupFamily d
      (F.encode d ((sk : ZMod (F.order d)) • F.generator d)) h3 =
      F.encode d ((tk : ZMod (F.order d)) • F.generator d) :=
    WordPPT.wordPoprfTweakedPK_smul_generator F.toPrimeOrderGroupFamily d sk h3
  have htpkNz := nz_smul_of_ne_zero htkZ (F.generator_ne_zero d)
  dsimp only [wordProtocolBlindEvaluate] at hEval
  simp only [hm, hInfoIn, hev] at hEval
  simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hEval
  obtain ⟨prfOpt, hprfOpt, hEvalEq⟩ := hEval
  have hcs : ([F.encode d ((sk + h3 : ZMod (F.order d))⁻¹ • ((r : ZMod (F.order d)) • h))] :
      List (List Bool)) = List.ofFn fun _ : Fin 1 =>
        F.encode d ((sk + h3 : ZMod (F.order d))⁻¹ • ((r : ZMod (F.order d)) • h)) := rfl
  have hds : ([F.encode d ((r : ZMod (F.order d)) • h)] : List (List Bool)) =
      List.ofFn fun _ : Fin 1 => F.encode d ((r : ZMod (F.order d)) • h) := rfl
  change prfOpt ∈ (wordDleqGenerateProof F n d cfg H tk
    (WordPPT.wordPoprfTweakedPK F.toPrimeOrderGroupFamily d
      (F.encode d ((sk : ZMod (F.order d)) • F.generator d)) h3)
    [F.encode d ((sk + h3 : ZMod (F.order d))⁻¹ • ((r : ZMod (F.order d)) • h))]
    [F.encode d ((r : ZMod (F.order d)) • h)]).eval.support at hprfOpt
  rw [htpk, hcs, hds] at hprfOpt
  obtain ⟨prf, rfl, hver⟩ := wordDleqVerifyProof_generateProof F cfg H tk (by decide)
    (fun _ => (sk + h3 : ZMod (F.order d))⁻¹ • ((r : ZMod (F.order d)) • h))
    (fun _ => (r : ZMod (F.order d)) • h)
    (fun _ => by rw [htkCast, smul_inv_smul₀ htk]) hSer hSeedLen hprfOpt
  dsimp only [h3] at *
  simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hEvalEq
  subst hEvalEq
  have hunb := WordPPT.wordUnblind_wordPoprfBlindEvaluate_wordBlind F htk hh hblind
  simp only [Option.bind_eq_bind, Option.bind_some, hev] at hunb
  have hhnz : WordPPT.wordCheckNonzero F d (F.encode d h) = true := by
    simp [WordPPT.wordCheckNonzero_encode, hh]
  have hevalH : WordPPT.wordPoprfBlindEvaluate F d sk
      (H.hashToScalar cfg.hashToScalarDST infoIn) (F.encode d h) =
      some (F.encode d
        ((sk + H.hashToScalar cfg.hashToScalarDST infoIn : ZMod (F.order d))⁻¹ • h)) := by
    simp [WordPPT.wordPoprfBlindEvaluate_encode, htk, hh]
  have hevalDirect : wordProtocolEvaluate F d cfg H sk input info = some (H.hash finIn) := by
    simp only [wordProtocolEvaluate, Option.bind_eq_bind, Option.bind_some, hGroup, hhnz,
      guard_true, hm, hInfoIn, hevalH, hSerOut, hFin, Option.pure_def]
  refine ⟨?_, hevalDirect⟩
  dsimp only [Option.bind_eq_bind, Option.bind_some]
  rw [hevalDirect]
  simp only [wordProtocolFinalize, Option.bind_eq_bind, Option.bind_some, Option.pure_def, hm,
    hnz, hInfoIn, htpk, htpkNz, hcs, hds, hver, guard_true, hunb, hSerOut, hFin]

/-- **End-to-end honest correctness across all three RFC 9497 modes (`.oprf`, `.voprf`, `.poprf`)**:
for any valid key `(sk, sk • g)`, nonzero hashed input `h`, nonzero effective secret key
(`sk ≠ 0 mod q` in `.oprf`/`.voprf` or `sk + h₃ ≠ 0 mod q` in `.poprf`), and valid `< 65536`-byte
transcript lengths, running `wordProtocolBlind`, `wordProtocolBlindEvaluate`, and
`wordProtocolFinalize` produces `wordProtocolEvaluate F d cfg H sk input info` with certainty. -/
theorem wordProtocolFinalize_wordProtocolBlindEvaluate_wordProtocolBlind
    (F : DecodablePrimeOrderGroupFamily) {n : ℕ} {d : F.Desc} (cfg : GroupWireConfig F d)
    (H : HashOracles) (sk : ℕ) (input info : List Byte) {h : F.Carrier d} (hh : h ≠ 0)
    (hGroup : H.hashToGroup cfg.hashToGroupDST input = F.encode d h)
    (hInputLen : input.length < 65536) (hInfoLen : info.length < 65536)
    (hKey : match cfg.mode with
      | .poprf => ∀ infoIn, poprfInfoInput info = some infoIn →
          (sk + H.hashToScalar cfg.hashToScalarDST infoIn : ZMod (F.order d)) ≠ 0
      | _ => (sk : ZMod (F.order d)) ≠ 0)
    (hSer : ∀ x : F.Carrier d, ∃ b, cfg.serializeElem (F.encode d x) = some b ∧ b.length < 65536)
    (hSeedLen : ∀ x, (H.hash x).length < 65536)
    {optSt : Option OPRF1BlindState}
    (hSt : optSt ∈ (wordProtocolBlind F n d cfg H input).eval.support)
    {optEval : Option (List Bool × Option WordDleqProof)}
    (hEval : optEval ∈
      (match optSt with
        | none => (pure none : ProbComp (Option (List Bool × Option WordDleqProof)))
        | some st => wordProtocolBlindEvaluate F n d cfg H sk
            (F.encode d ((sk : ZMod (F.order d)) • F.generator d))
            st.requestWord info).eval.support) :
    (do
      let st ← optSt
      let (ev, prf) ← optEval
      wordProtocolFinalize F d cfg H
        (F.encode d ((sk : ZMod (F.order d)) • F.generator d)) input info st ev prf) =
      wordProtocolEvaluate F d cfg H sk input info ∧
    (wordProtocolEvaluate F d cfg H sk input info).isSome = true := by
  cases hm : cfg.mode with
  | oprf =>
    have hsk : (sk : ZMod (F.order d)) ≠ 0 := by simpa [hm] using hKey
    obtain ⟨unbB, hSerOut, hunbLen⟩ := hSer ((sk : ZMod (F.order d)) • h)
    obtain ⟨finIn, hFin⟩ := Option.isSome_iff_exists.mp
      (Wire.finalizeInput_isSome_iff.mpr ⟨hInputLen, hunbLen⟩)
    obtain ⟨heq, hev⟩ := protocol_correct_oprf hm hsk hh hGroup hSt hEval hSerOut hFin
    exact ⟨heq, by simp [hev]⟩
  | voprf =>
    have hsk : (sk : ZMod (F.order d)) ≠ 0 := by simpa [hm] using hKey
    obtain ⟨unbB, hSerOut, hunbLen⟩ := hSer ((sk : ZMod (F.order d)) • h)
    obtain ⟨finIn, hFin⟩ := Option.isSome_iff_exists.mp
      (Wire.finalizeInput_isSome_iff.mpr ⟨hInputLen, hunbLen⟩)
    obtain ⟨heq, hev⟩ := protocol_correct_voprf hm hsk hh hGroup hSer hSeedLen hSt hEval
      hSerOut hFin
    exact ⟨heq, by simp [hev]⟩
  | poprf =>
    obtain ⟨infoIn, hInfoIn⟩ := Option.isSome_iff_exists.mp (poprfInfoInput_isSome_iff.mpr hInfoLen)
    rw [hm] at hKey
    have htk : (sk + H.hashToScalar cfg.hashToScalarDST infoIn : ZMod (F.order d)) ≠ 0 :=
      hKey infoIn hInfoIn
    obtain ⟨unbB, hSerOut, hunbLen⟩ :=
      hSer ((sk + H.hashToScalar cfg.hashToScalarDST infoIn : ZMod (F.order d))⁻¹ • h)
    obtain ⟨finIn, hFin⟩ := Option.isSome_iff_exists.mp
      (Wire.poprfFinalizeInput_isSome_iff.mpr ⟨hInputLen, hInfoLen, hunbLen⟩)
    obtain ⟨heq, hev⟩ := protocol_correct_poprf hm hh hGroup hInfoIn htk hSer hSeedLen hSt hEval
      hSerOut hFin
    exact ⟨heq, by simp [hev]⟩

/-- `wordProtocolBlind` aborts immediately (`pure none`) whenever `hashToGroup` produces an
invalid or identity group word (`wordCheckNonzero = false`). -/
theorem wordProtocolBlind_eq_pure_none_of_wordCheckNonzero_false
    {F : DecodablePrimeOrderGroupFamily} (n : ℕ) {d : F.Desc} {cfg : GroupWireConfig F d}
    {H : HashOracles} {input : List Byte}
    (hbad : WordPPT.wordCheckNonzero F d (H.hashToGroup cfg.hashToGroupDST input) = false) :
    wordProtocolBlind F n d cfg H input = pure none :=
  WordPPT.wordBlind_of_wordCheckNonzero_false n hbad

/-- In `.poprf` mode, `wordProtocolBlindEvaluate` rejects (`pure none`) whenever the tweaked key
`wordPoprfTweakedKey` vanishes modulo `F.order d`. -/
theorem wordProtocolBlindEvaluate_poprf_eq_none_of_zero_tweak
    {F : DecodablePrimeOrderGroupFamily} (n : ℕ) {d : F.Desc} {cfg : GroupWireConfig F d}
    (hm : cfg.mode = .poprf) {H : HashOracles} (sk : ℕ) (pkWord blindedWord : List Bool)
    {info infoIn : List Byte} (hInfo : poprfInfoInput info = some infoIn)
    (htk : WordPPT.wordPoprfTweakedKey F.toPrimeOrderGroupFamily d sk
      (H.hashToScalar cfg.hashToScalarDST infoIn) = 0) :
    wordProtocolBlindEvaluate F n d cfg H sk pkWord blindedWord info = pure none := by
  have hev : WordPPT.wordPoprfBlindEvaluate F d sk
      (H.hashToScalar cfg.hashToScalarDST infoIn) blindedWord = none :=
    (WordPPT.wordPoprfBlindEvaluate_eq_none_iff F d sk
      (H.hashToScalar cfg.hashToScalarDST infoIn) blindedWord).mpr (Or.inl htk)
  simp [wordProtocolBlindEvaluate, hm, hInfo, hev]

/-- `wordProtocolFinalize` rejects identity or non-group evaluated words
(`wordCheckNonzero = false`) in every mode. -/
theorem wordProtocolFinalize_eq_none_of_wordCheckNonzero_false
    {F : DecodablePrimeOrderGroupFamily} {d : F.Desc} (cfg : GroupWireConfig F d)
    (H : HashOracles) (pkWord : List Bool) (input info : List Byte)
    (st : OPRF1BlindState) {evalWord : List Bool} (prfOpt : Option WordDleqProof)
    (hbad : WordPPT.wordCheckNonzero F d evalWord = false) :
    wordProtocolFinalize F d cfg H pkWord input info st evalWord prfOpt = none := by
  simp [wordProtocolFinalize, hbad]

/-- In `.voprf` mode, `wordProtocolFinalize` rejects missing or non-verifying DLEQ proofs. -/
theorem wordProtocolFinalize_voprf_eq_none_of_bad_proof
    {F : DecodablePrimeOrderGroupFamily} {d : F.Desc} {cfg : GroupWireConfig F d}
    (hm : cfg.mode = .voprf) (H : HashOracles) (pkWord : List Bool) (input info : List Byte)
    (st : OPRF1BlindState) (evalWord : List Bool) (prfOpt : Option WordDleqProof)
    (hbad : ∀ prf, prfOpt = some prf →
      wordDleqVerifyProof F d cfg H pkWord [st.requestWord] [evalWord] prf = false) :
    wordProtocolFinalize F d cfg H pkWord input info st evalWord prfOpt = none := by
  rcases prfOpt with _ | prf
  · cases hnz : WordPPT.wordCheckNonzero F d evalWord
    · simp [wordProtocolFinalize, hnz]
    · simp [wordProtocolFinalize, hm, hnz]
  · cases hnz : WordPPT.wordCheckNonzero F d evalWord
    · simp [wordProtocolFinalize, hnz]
    · simp [wordProtocolFinalize, hm, hnz, hbad prf rfl]

/-- Bridge between wire-level `wordProtocolEvaluate` (in `.oprf` or `.voprf` mode) and
`Spec.evaluate` when `H.hashToGroup` encodes `H1 input`. -/
theorem wordProtocolEvaluate_eq_specEvaluate (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (cfg : GroupWireConfig F d) (hm : cfg.mode ≠ .poprf) (H : HashOracles) (sk : ℕ)
    (H1 : List Byte → F.Carrier d) (input info : List Byte)
    (hGroup : H.hashToGroup cfg.hashToGroupDST input = F.encode d (H1 input)) :
    wordProtocolEvaluate F d cfg H sk input info =
      (evaluate H1 (fun _ u => u) (sk : ZMod (F.order d)) input).bind (fun evalElem => do
        let evalB ← cfg.serializeElem (F.encode d evalElem)
        let finIn ← Wire.finalizeInput input evalB
        pure (H.hash finIn)) := by
  by_cases hx : H1 input = 0
  · simp [wordProtocolEvaluate, evaluate, hGroup, hx]
  · cases hmode : cfg.mode with
    | poprf => exact absurd hmode hm
    | oprf => simp [wordProtocolEvaluate, evaluate, hGroup, hx, hmode]
    | voprf => simp [wordProtocolEvaluate, evaluate, hGroup, hx, hmode]

/-- Bridge between wire-level `.poprf` `wordProtocolEvaluate` and `Spec.poprfEvaluate` when
`H.hashToGroup` encodes `H1 input`. -/
theorem wordProtocolEvaluate_poprf_eq_specPoprfEvaluate (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (cfg : GroupWireConfig F d) (hm : cfg.mode = .poprf) (H : HashOracles)
    (sk : ℕ) (H1 : List Byte → F.Carrier d) (input info : List Byte)
    (hGroup : H.hashToGroup cfg.hashToGroupDST input = F.encode d (H1 input)) :
    wordProtocolEvaluate F d cfg H sk input info = (do
      let infoIn ← poprfInfoInput info
      let evalElem ← @poprfEvaluate (F.order d) (F.Carrier d) _ _ _ (List Byte) (List Byte)
        (F.Carrier d) ⟨F.prime_order d⟩ H1 (fun _ _ u => u)
        (fun _ => (H.hashToScalar cfg.hashToScalarDST infoIn : ZMod (F.order d)))
        (sk : ZMod (F.order d)) input info
      let evalB ← cfg.serializeElem (F.encode d evalElem)
      let finIn ← Wire.poprfFinalizeInput input info evalB
      pure (H.hash finIn)) := by
  cases hinfo : poprfInfoInput info with
  | none => simp [wordProtocolEvaluate, hm, hinfo]
  | some infoIn =>
    by_cases hx : H1 input = 0
    · simp [wordProtocolEvaluate, poprfEvaluate, hm, hinfo, hGroup, hx]
    · by_cases htk :
          (sk : ZMod (F.order d)) + (H.hashToScalar cfg.hashToScalarDST infoIn : ZMod (F.order d)) =
            0
      · simp [wordProtocolEvaluate, poprfEvaluate, tweakedKey, hm, hinfo, hGroup, hx, htk]
      · simp [wordProtocolEvaluate, poprfEvaluate, tweakedKey, hm, hinfo, hGroup, hx, htk]

/-- **Statistical request blindness across all RFC 9497 modes**: for any two inputs hashing to
nonzero group elements `h₀, h₁ ≠ 0`, `wordProtocolBlind` produces blinded words within statistical
distance `2 / 2 ^ n` (`OPRF.oprf1_receiver_blindness`). -/
theorem wordProtocolBlind_receiver_blindness
    (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) (cfg : GroupWireConfig F d)
    (H : HashOracles) {input₀ input₁ : List Byte} {h₀ h₁ : F.Carrier d}
    (hh₀ : h₀ ≠ 0) (hh₁ : h₁ ≠ 0)
    (hG₀ : H.hashToGroup cfg.hashToGroupDST input₀ = F.encode d h₀)
    (hG₁ : H.hashToGroup cfg.hashToGroupDST input₁ = F.encode d h₁) :
    CloseTo
      (PMF.map (Option.map OPRF1BlindState.requestWord)
        (wordProtocolBlind F n d cfg H input₀).eval)
      (PMF.map (Option.map OPRF1BlindState.requestWord)
        (wordProtocolBlind F n d cfg H input₁).eval)
      (2 / 2 ^ n : ℝ≥0) := by
  have h1 := oprf1_receiver_blindness F.toPrimeOrderGroupFamily n d hh₀ hh₁
  have hmap (inp : List Byte) (h : F.Carrier d) (hh : h ≠ 0)
      (hG : H.hashToGroup cfg.hashToGroupDST inp = F.encode d h) :
      PMF.map (Option.map OPRF1BlindState.requestWord)
          (wordProtocolBlind F n d cfg H inp).eval =
        PMF.map some
          (PMF.map OPRF1BlindState.requestWord
            (oprfBlind1Word F.toPrimeOrderGroupFamily n d (F.encode d h)).eval) := by
    simp only [wordProtocolBlind, hG, WordPPT.wordBlind, WordPPT.wordCheckNonzero_encode,
      decide_eq_true hh, ↓reduceIte, ProbComp.eval_map]
    rw [PMF.map_comp]
    change PMF.map (some ∘ OPRF1BlindState.requestWord) _ = _
    exact (PMF.map_comp _ _ _).symm
  rw [hmap input₀ h₀ hh₀ hG₀, hmap input₁ h₁ hh₁ hG₁]
  exact h1.map some

/-! ### Batch soundness (`1 / q`) and Fiat–Shamir ROM security -/

/-- **Random-linear-combination composite soundness (`1 / q`)**: if at least one index `j : Fin k`
violates `ds j = sk • cs j`, then uniformly random scalars `c : Fin k → ZMod (F.order d)` satisfy
`∑ i, c i • ds i = sk • ∑ i, c i • cs i` with probability at most `(F.order d)⁻¹`. -/
theorem toOuterMeasure_composite_collision_le (F : PrimeOrderGroupFamily) (d : F.Desc)
    {k : ℕ} (sk : ZMod (F.order d)) (cs ds : Fin k → F.Carrier d)
    (hdiff : ∃ j : Fin k, ds j ≠ sk • cs j) :
    (PMF.uniformOfFintype (Fin k → ZMod (F.order d))).toOuterMeasure
        {c : Fin k → ZMod (F.order d) | ∑ i, c i • ds i = sk • ∑ i, c i • cs i} ≤
      (F.order d : ℝ≥0∞)⁻¹ := by
  classical
  obtain ⟨j, hj⟩ := hdiff
  let err : Fin k → F.Carrier d := fun i => ds i - sk • cs i
  have hinj : Function.Injective (· • err j : ZMod (F.order d) → F.Carrier d) :=
    smul_left_injective (ZMod (F.order d)) (sub_ne_zero.mpr hj)
  let S : Set (∀ _ : Fin k, ZMod (F.order d)) := {c | ∑ i, c i • ds i = sk • ∑ i, c i • cs i}
  refine (@Probability.PMF.toOuterMeasure_uniformOfFintype_pi_le_of_update (Fin k) _ _
    (fun _ => ZMod (F.order d)) _ _ j S (F.order d : ℝ≥0∞)⁻¹ ?_).trans (by simp)
  intro f
  refine (@Probability.PMF.toOuterMeasure_uniformOfFintype_le_of_subsingleton (ZMod (F.order d))
    _ _ {s : ZMod (F.order d) | Function.update f j s ∈ S} ?_).trans (by simp [ZMod.card])
  intro s₁ hs₁ s₂ hs₂
  have heq (s : ZMod (F.order d)) (hs : Function.update f j s ∈ S) :
      s • err j + ∑ i ∈ Finset.univ.erase j, f i • err i = 0 := by
    have hsub : ∑ i, Function.update f j s i • ds i -
        sk • ∑ i, Function.update f j s i • cs i = 0 := sub_eq_zero.mpr hs
    have hsum : ∑ i, Function.update f j s i • err i = 0 := by
      simpa only [err, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_comm sk] using hsub
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), Function.update_self] at hsum
    have hrest : ∑ i ∈ Finset.univ.erase j, Function.update f j s i • err i =
        ∑ i ∈ Finset.univ.erase j, f i • err i :=
      Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rwa [hrest] at hsum
  exact hinj (add_right_cancel ((heq s₁ hs₁).trans (heq s₂ hs₂).symm))

/-- Word-level random-linear-combination soundness directly for `WordPPT.wordComputeComposites`:
whenever `∃ j, ds j ≠ sk • cs j`, the encoded composite outputs `(M, Z)` satisfy `Z = sk • M` with
probability at most `(F.order d)⁻¹`. -/
theorem toOuterMeasure_wordComputeComposites_collision_le
    (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) {k : ℕ} (sk : ZMod (F.order d))
    (cs ds : Fin k → F.Carrier d) (hdiff : ∃ j : Fin k, ds j ≠ sk • cs j) :
    (PMF.uniformOfFintype (Fin k → ZMod (F.order d))).toOuterMeasure
        {c : Fin k → ZMod (F.order d) |
          ∃ comp,
            WordPPT.wordComputeComposites F d
                (List.ofFn fun i => (c i).val)
                (List.ofFn fun i => F.encode d (cs i))
                (List.ofFn fun i => F.encode d (ds i)) = some comp ∧
              comp.compositeEval = F.encode d (sk • ∑ i, c i • cs i)} ≤
      (F.order d : ℝ≥0∞)⁻¹ := by
  refine ((PMF.uniformOfFintype (Fin k → ZMod (F.order d))).toOuterMeasure.mono ?_).trans
    (toOuterMeasure_composite_collision_le F.toPrimeOrderGroupFamily d sk cs ds hdiff)
  intro c ⟨comp, hcomp, heval⟩
  rw [WordPPT.wordComputeComposites_ofFn] at hcomp
  injection hcomp with hcompEq
  rw [← hcompEq] at heval
  simpa only [ZMod.natCast_zmod_val, Set.mem_ofPred_eq] using F.encode_injective d heval

/-- Wire-level `wireChallengeTranscript` encoding of canonical statement-commitment tuples
`(pk, comp, comm)` through `cfg.serializeElem` is injective. -/
theorem wordDleq_wire_challengeInput_injective {F : DecodablePrimeOrderGroupFamily} {d : F.Desc}
    {cfg : GroupWireConfig F d}
    {pk₁ pk₂ : List Bool} {comp₁ comp₂ : WordPPT.WordCompositePair}
    {comm₁ comm₂ : WordPPT.WordDleqCommitment} {t : List Byte}
    (hpk₁ : F.isElem (d, pk₁) = true) (hpk₂ : F.isElem (d, pk₂) = true)
    (hm₁ : F.isElem (d, comp₁.compositeBase) = true)
    (hm₂ : F.isElem (d, comp₂.compositeBase) = true)
    (hz₁ : F.isElem (d, comp₁.compositeEval) = true)
    (hz₂ : F.isElem (d, comp₂.compositeEval) = true)
    (ht2₁ : F.isElem (d, comm₁.t2) = true) (ht2₂ : F.isElem (d, comm₂.t2) = true)
    (ht3₁ : F.isElem (d, comm₁.t3) = true) (ht3₂ : F.isElem (d, comm₂.t3) = true)
    (h₁ : wireChallengeTranscript cfg pk₁ comp₁ comm₁ = some t)
    (h₂ : wireChallengeTranscript cfg pk₂ comp₂ comm₂ = some t) :
    pk₁ = pk₂ ∧ comp₁ = comp₂ ∧ comm₁ = comm₂ := by
  simp only [wireChallengeTranscript, Option.bind_eq_bind, Option.bind_eq_some_iff] at h₁ h₂
  obtain ⟨pkB₁, hpkB₁, mB₁, hmB₁, zB₁, hzB₁, t2B₁, ht2B₁, t3B₁, ht3B₁, hc₁⟩ := h₁
  obtain ⟨pkB₂, hpkB₂, mB₂, hmB₂, zB₂, hzB₂, t2B₂, ht2B₂, t3B₂, ht3B₂, hc₂⟩ := h₂
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := Wire.challengeInput_injective hc₁ hc₂
  refine ⟨cfg.serializeElem_inj hpk₁ hpk₂ hpkB₁ hpkB₂,
    WordPPT.WordCompositePair.ext
      (cfg.serializeElem_inj hm₁ hm₂ hmB₁ hmB₂)
      (cfg.serializeElem_inj hz₁ hz₂ hzB₁ hzB₂),
    WordPPT.WordDleqCommitment.ext
      (cfg.serializeElem_inj ht2₁ ht2₂ ht2B₁ ht2B₂)
      (cfg.serializeElem_inj ht3₁ ht3₂ ht3B₁ ht3B₂)⟩

/-- Lazy random-oracle query specification for wire-level Fiat–Shamir challenges over
`List Byte`. -/
abbrev WireChallengeSpec (F : PrimeOrderGroupFamily) (d : F.Desc) : OracleSpec (List Byte) :=
  fun _ : List Byte => ZMod (F.order d)

/-- Non-interactive ROM Fiat–Shamir prover step querying `Wire.challengeInput` against
`WireChallengeSpec` for the challenge scalar `c`. -/
@[expose] def wordDleqRomProve (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (cfg : GroupWireConfig F d) (sk : ℕ) (pkWord : List Bool)
    (comp : WordPPT.WordCompositePair) (st : WordPPT.WordDleqCommitState) :
    OracleComp (WireChallengeSpec F.toPrimeOrderGroupFamily d) (Option WordDleqProof) :=
  match wireChallengeTranscript cfg pkWord comp st.commitment with
  | none => pure none
  | some chalIn => do
    let c ← OracleComp.query (spec := WireChallengeSpec F.toPrimeOrderGroupFamily d) chalIn
    pure (some ⟨c.val, WordPPT.wordDleqRespond F.toPrimeOrderGroupFamily d sk st.nonce c.val⟩)

/-- Non-interactive ROM Fiat–Shamir verifier step reconstructing the commitment and querying
`Wire.challengeInput` against `WireChallengeSpec`. -/
@[expose] def wordDleqRomVerify (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (cfg : GroupWireConfig F d) (pkWord : List Bool)
    (comp : WordPPT.WordCompositePair) (prf : WordDleqProof) :
    OracleComp (WireChallengeSpec F.toPrimeOrderGroupFamily d) Bool :=
  if prf.challenge < F.order d && prf.response < F.order d then
    match WordPPT.wordDleqReconstruct F d pkWord comp prf.challenge prf.response with
    | none => pure false
    | some comm =>
      match wireChallengeTranscript cfg pkWord comp comm with
      | none => pure false
      | some chalIn => do
        let c ← OracleComp.query (spec := WireChallengeSpec F.toPrimeOrderGroupFamily d) chalIn
        pure (decide (prf.challenge = c.val))
  else
    pure false

private theorem wordDleqRomVerify_of_commit_support {F : DecodablePrimeOrderGroupFamily}
    {d : F.Desc} {cfg : GroupWireConfig F d} (sk : ℕ) (M Z : F.Carrier d)
    (hSer : ∀ x : F.Carrier d, ∃ b, cfg.serializeElem (F.encode d x) = some b ∧ b.length < 65536)
    (st : WordPPT.WordDleqCommitState)
    (hcomm : ∀ c : ℕ, WordPPT.wordDleqVerify F d
      (F.encode d ((sk : ZMod (F.order d)) • F.generator d))
      ⟨F.encode d M, F.encode d Z⟩ st.commitment c
      (WordPPT.wordDleqRespond F.toPrimeOrderGroupFamily d sk st.nonce c) = true)
    (cache : List (List Byte × ZMod (F.order d))) :
    (do
      let (prfOpt, cache') ← (OracleComp.interpret (ROMSignature.oracle (ZMod (F.order d)))
        (wordDleqRomProve F d cfg sk (F.encode d ((sk : ZMod (F.order d)) • F.generator d))
          ⟨F.encode d M, F.encode d Z⟩ st)).run cache
      let some prf := prfOpt | return false
      let (acc, _) ← (OracleComp.interpret (ROMSignature.oracle (ZMod (F.order d)))
        (wordDleqRomVerify F d cfg (F.encode d ((sk : ZMod (F.order d)) • F.generator d))
          ⟨F.encode d M, F.encode d Z⟩ prf)).run cache'
      return acc) = PMF.pure true := by
  let pk := (sk : ZMod (F.order d)) • F.generator d
  let comp : WordPPT.WordCompositePair := ⟨F.encode d M, F.encode d Z⟩
  obtain ⟨_, _, _, t2, t3, _, _, hcomm0, _, _⟩ :=
    (WordPPT.wordDleqVerify_eq_true_iff F d _ _ _ 0 _).mp (hcomm 0)
  obtain ⟨chIn, hchIn⟩ := wireChallengeTranscript_of_encode hSer pk M Z t2 t3
  have htr : wireChallengeTranscript cfg (F.encode d pk) comp st.commitment = some chIn := by
    simpa [comp, hcomm0] using hchIn
  dsimp only [pk, comp] at htr ⊢
  simp only [wordDleqRomProve, htr, OracleComp.interpret_bind, OracleComp.interpret_query,
    StateT.run_bind, PMF.monad_bind_eq_bind]
  refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true)
    fun (c, cache') hc => ?_).trans (PMF.bind_const _ _)
  dsimp only [ROMSignature.oracle] at hc
  simp only [OracleComp.interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure] at hc
  supp_cases hc with ⟨⟨cScalar, cache₀⟩, hc₀, hc1, hc2⟩
  subst hc1 hc2
  dsimp only
  let : BEq (List Byte) := instBEqOfDecidableEq
  have hlookup := (Cslib.RandomOracle.mem_support_memoize_lookup
    (fun _ : List Byte => PMF.uniformOfFintype (ZMod (F.order d))) chIn hc₀).1
  obtain ⟨pk', M', Z', t2', t3', hpk', hcomp', hcommC, hEq2, hEq3⟩ :=
    (WordPPT.wordDleqVerify_eq_true_iff F d _ _ _ cScalar.val _).mp (hcomm cScalar.val)
  have hpkEq : pk' = pk := F.encode_injective d hpk'.symm
  injection hcomp' with hMe' hZe'
  have hMEq : M' = M := F.encode_injective d hMe'.symm
  have hZEq : Z' = Z := F.encode_injective d hZe'.symm
  subst pk' M' Z'
  have hrec : WordPPT.wordDleqReconstruct F d (F.encode d pk) comp cScalar.val
      (WordPPT.wordDleqRespond F.toPrimeOrderGroupFamily d sk st.nonce cScalar.val) =
      some st.commitment := by
    rw [WordPPT.wordDleqReconstruct_encode, hEq2, hEq3, ← hcommC]
  have hcLt : cScalar.val < F.order d :=
    @ZMod.val_lt (F.order d) ⟨(F.prime_order d).ne_zero⟩ cScalar
  have hsLt : WordPPT.wordDleqRespond F.toPrimeOrderGroupFamily d sk st.nonce cScalar.val <
      F.order d :=
    WordPPT.wordDleqRespond_lt F.toPrimeOrderGroupFamily d sk st.nonce cScalar.val
  dsimp only [pk, comp] at hrec
  simp only [wordDleqRomVerify, hcLt, hsLt, decide_true, Bool.and_self, ↓reduceIte, hrec, htr,
    OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.interpret_pure,
    StateT.run_bind, StateT.run_pure, ROMSignature.oracle]
  dsimp only [StateT.run]
  rw [Cslib.memoize_of_some _ _ _ _ hlookup]
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind, decide_true]

/-- **Perfect lazy-ROM completeness** of wire-framed RFC 9497 batched DLEQ: for any valid batch
`∀ i, ds i = sk • cs i` and valid serializer `hSer`, running `wordComputeComposites`,
`wordDleqCommit`, `wordDleqRomProve`, and `wordDleqRomVerify` in sequence over
`ROMSignature.oracle (ZMod (F.order d))` accepts with probability `1`. -/
theorem wordDleqRomVerify_complete (F : DecodablePrimeOrderGroupFamily) {n : ℕ} {d : F.Desc}
    (cfg : GroupWireConfig F d) (sk : ℕ) {k : ℕ} (coeffs : Fin k → ℕ)
    (cs ds : Fin k → F.Carrier d) (hrel : ∀ i, ds i = (sk : ZMod (F.order d)) • cs i)
    (hSer : ∀ x : F.Carrier d, ∃ b, cfg.serializeElem (F.encode d x) = some b ∧ b.length < 65536)
    (cache : List (List Byte × ZMod (F.order d))) :
    (do
      let some comp := WordPPT.wordComputeComposites F d (List.ofFn coeffs)
          (List.ofFn fun i => F.encode d (cs i)) (List.ofFn fun i => F.encode d (ds i))
        | return false
      let some st ← (WordPPT.wordDleqCommit F n d comp.compositeBase).eval | return false
      let (prfOpt, cache') ←
        (OracleComp.interpret (ROMSignature.oracle (ZMod (F.order d)))
          (wordDleqRomProve F d cfg sk (F.encode d ((sk : ZMod (F.order d)) • F.generator d))
            comp st)).run cache
      let some prf := prfOpt | return false
      let (acc, _) ←
        (OracleComp.interpret (ROMSignature.oracle (ZMod (F.order d)))
          (wordDleqRomVerify F d cfg (F.encode d ((sk : ZMod (F.order d)) • F.generator d))
            comp prf)).run cache'
      return acc) = PMF.pure true := by
  let pk := (sk : ZMod (F.order d)) • F.generator d
  obtain ⟨comp, hcomp, hcommit⟩ :=
    WordPPT.wordDleqVerify_wordDleqRespond_wordDleqCommit F sk 0 coeffs cs ds hrel
  have hcompEnc := hcomp
  rw [WordPPT.wordComputeComposites_ofFn] at hcompEnc
  injection hcompEnc with hcompVal
  let M := ∑ i, (coeffs i : ZMod (F.order d)) • cs i
  let Z := ∑ i, (coeffs i : ZMod (F.order d)) • ds i
  have hcompEq : comp = ⟨F.encode d M, F.encode d Z⟩ := hcompVal.symm
  rw [hcomp]
  dsimp only
  refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true)
    fun stOpt hstOpt => ?_).trans (PMF.bind_const _ _)
  obtain ⟨st, rfl, _⟩ := hcommit stOpt hstOpt
  have hcommAll : ∀ c : ℕ, WordPPT.wordDleqVerify F d (F.encode d pk)
      ⟨F.encode d M, F.encode d Z⟩ st.commitment c
      (WordPPT.wordDleqRespond F.toPrimeOrderGroupFamily d sk st.nonce c) = true := by
    intro c
    obtain ⟨compC, hcompC, hcommitC⟩ :=
      WordPPT.wordDleqVerify_wordDleqRespond_wordDleqCommit F sk c coeffs cs ds hrel
    have hcompCEq : compC = comp := by
      rw [hcomp] at hcompC
      exact Option.some.inj hcompC.symm
    have hstOptC : (some st) ∈
        (WordPPT.wordDleqCommit F n d compC.compositeBase).eval.support := by
      simpa only [hcompCEq] using hstOpt
    obtain ⟨st', hst', hverC⟩ := hcommitC (some st) hstOptC
    injection hst' with hstEq
    rw [← hstEq] at hverC
    simpa only [hcompCEq, hcompEq] using hverC
  rw [hcompEq]
  exact wordDleqRomVerify_of_commit_support (cfg := cfg) sk M Z hSer st hcommAll cache

/-- Equivalence between `WordPPT.wordDleqVerify` and `SigmaProtocol.chaumPedersen`
negated-challenge acceptance (`Equiv.neg`). -/
theorem wordDleq_chaumPedersen_accepts_iff (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (pk M Z t2 t3 : F.Carrier d) (c : ZMod (F.order d)) (s : ℕ) :
    (SigmaProtocol.chaumPedersen (Equiv.neg (ZMod (F.order d))).toEmbedding
        (F.generator d)).Accepts (M, pk, Z) (t2, t3) c (s : ZMod (F.order d)) ↔
      WordPPT.wordDleqVerify F d (F.encode d pk)
        ⟨F.encode d M, F.encode d Z⟩ ⟨F.encode d t2, F.encode d t3⟩ c.val s = true := by
  rw [WordPPT.wordDleqVerify_encode, SigmaProtocol.chaumPedersen]
  simp [SigmaProtocol.linear_accepts_iff, eq_add_neg_iff_add_eq]

/-- **Single-composite Fiat–Shamir ROM wrong-output soundness**: for any honest key
`pk = sk • g` and wrong composite output `Z ≠ sk • M`, any `Qro`-query `NIZKProver` convinces
the verifier with probability at most `(Qro + 1) / F.order d`
(`DLEQVRF.dleqVRF_honestKey_wrongOutput_soundness_rom_le`). -/
theorem wordDleq_composite_fiatShamir_wrongOutput_soundness_rom_le
    (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (sk : ZMod (F.order d))
    (M Z : F.Carrier d) (hne : Z ≠ sk • M)
    (A : NIZKProver (F.Carrier d × F.Carrier d × F.Carrier d) (F.Carrier d × F.Carrier d)
      (ZMod (F.order d)) (ZMod (F.order d)))
    {Qro : ℕ}
    (hQro : ∀ s, OracleComp.IsQueryBounded (A.prove (M, sk • F.generator d, Z) s) Qro) :
    (Game.succProbability
      ((chaumPedersen (Equiv.neg (ZMod (F.order d))).toEmbedding
          (F.generator d)).fiatShamirNIZKPokGame A (M, sk • F.generator d, Z)) : ℝ) ≤
      (Qro + 1) / F.order d := by
  simpa only [ZMod.card] using DLEQVRF.dleqVRF_honestKey_wrongOutput_soundness_rom_le
    (ι := (Equiv.neg (ZMod (F.order d))).toEmbedding) (F.generator_ne_zero d) sk M Z hne A hQro

private theorem sum_bad_coeffs_le (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) {k : ℕ}
    (sk : ZMod (F.order d)) (cs ds : Fin k → F.Carrier d)
    (hdiff : ∃ j : Fin k, ds j ≠ sk • cs j)
    (bad : Finset (Fin k → ZMod (F.order d)))
    (hbadEq : bad =
      Finset.univ.filter fun coeffs => ∑ i, coeffs i • ds i = sk • ∑ i, coeffs i • cs i) :
    ∑ c ∈ bad, ((PMF.uniformOfFintype (Fin k → ZMod (F.order d))) c).toReal ≤
      (F.order d : ℝ)⁻¹ := by
  let u := PMF.uniformOfFintype (Fin k → ZMod (F.order d))
  have houter := toOuterMeasure_composite_collision_le F.toPrimeOrderGroupFamily d sk cs ds hdiff
  have hsum : ∑ c ∈ bad, u c =
      u.toOuterMeasure {c | ∑ i, c i • ds i = sk • ∑ i, c i • cs i} := by
    rw [Probability.PMF.toOuterMeasure_uniformOfFintype]
    simp [hbadEq, u]
  have hne0 : (F.order d : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero
  have hinv : (F.order d : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hne0
  have hu : ∀ c, u c ≠ ⊤ := fun c => PMF.apply_ne_top u c
  have hle : ∑ c ∈ bad, u c ≤ (F.order d : ℝ≥0∞)⁻¹ := hsum ▸ houter
  ennreal_to_real using hle

/-- **End-to-end RFC 9497 batch Fiat–Shamir ROM wrong-output soundness (`(Qro + 2) / q`)**: given
any cheating server output `(cs, ds)` with `∃ j, ds j ≠ sk • cs j`, drawing uniform composite
weights `coeffs ← Fin k → ZMod (F.order d)` and running any `Qro`-query ROM prover `A` yields an
accepted false-composite proof with probability at most `(Qro + 2) / F.order d`. -/
theorem wordDleq_batch_wrongOutput_soundness_rom_le
    (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) {k : ℕ} (sk : ZMod (F.order d))
    (cs ds : Fin k → F.Carrier d) (hdiff : ∃ j : Fin k, ds j ≠ sk • cs j)
    (A : NIZKProver (F.Carrier d × F.Carrier d × F.Carrier d) (F.Carrier d × F.Carrier d)
      (ZMod (F.order d)) (ZMod (F.order d)))
    {Qro : ℕ}
    (hQro : ∀ M Z s, OracleComp.IsQueryBounded (A.prove (M, sk • F.generator d, Z) s) Qro) :
    (((PMF.uniformOfFintype (Fin k → ZMod (F.order d))).bind fun coeffs =>
        (chaumPedersen (Equiv.neg (ZMod (F.order d))).toEmbedding
            (F.generator d)).fiatShamirNIZKPokGame
          A (∑ i, coeffs i • cs i, sk • F.generator d, ∑ i, coeffs i • ds i)) true).toReal ≤
      (Qro + 2) / F.order d := by
  classical
  let P : (Fin k → ZMod (F.order d)) → Game := fun coeffs =>
    (chaumPedersen (Equiv.neg (ZMod (F.order d))).toEmbedding
        (F.generator d)).fiatShamirNIZKPokGame
      A (∑ i, coeffs i • cs i, sk • F.generator d, ∑ i, coeffs i • ds i)
  let bad : Finset (Fin k → ZMod (F.order d)) :=
    Finset.univ.filter fun coeffs => ∑ i, coeffs i • ds i = sk • ∑ i, coeffs i • cs i
  let u := PMF.uniformOfFintype (Fin k → ZMod (F.order d))
  have hbind : ((u.bind P) true).toReal =
      ∑ coeffs : Fin k → ZMod (F.order d), (u coeffs).toReal * (P coeffs true).toReal := by
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun x _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
    exact Finset.sum_congr rfl fun c _ => ENNReal.toReal_mul
  have hbadSum : ∑ c ∈ bad, (u c).toReal * (P c true).toReal ≤ (F.order d : ℝ)⁻¹ := by
    refine le_trans (Finset.sum_le_sum fun c _ => ?_) (sum_bad_coeffs_le F d sk cs ds hdiff bad rfl)
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg
      (by simpa using (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _)
        ENNReal.one_ne_top).mpr (PMF.coe_le_one _ _))
  have hgoodSum : ∑ c ∈ badᶜ, (u c).toReal * (P c true).toReal ≤ (Qro + 1) / F.order d := by
    have h1 : ∑ c ∈ badᶜ, (u c).toReal * (P c true).toReal ≤
        ∑ c ∈ badᶜ, (u c).toReal * ((Qro + 1 : ℝ) / F.order d) := by
      refine Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, bad] at hc
      simpa only [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal,
        PMF.apply_ne_top] using
        wordDleq_composite_fiatShamir_wrongOutput_soundness_rom_le F d sk
          (∑ i, c i • cs i) (∑ i, c i • ds i) hc A (hQro _ _)
    have hsum1 : ∑ c ∈ badᶜ, (u c).toReal ≤ 1 := by
      have htot : ∑ c : Fin k → ZMod (F.order d), (u c).toReal = 1 := by
        have hts : (∑' c, u c).toReal = (1 : ℝ≥0∞).toReal := congrArg ENNReal.toReal u.tsum_coe
        rwa [tsum_fintype, ENNReal.toReal_sum (fun c _ => PMF.apply_ne_top _ _),
          ENNReal.toReal_one] at hts
      rw [← htot]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
        ENNReal.toReal_nonneg
    calc ∑ c ∈ badᶜ, (u c).toReal * (P c true).toReal
        ≤ (∑ c ∈ badᶜ, (u c).toReal) * ((Qro + 1 : ℝ) / F.order d) := by
          simpa [Finset.sum_mul] using h1
      _ ≤ 1 * ((Qro + 1 : ℝ) / F.order d) :=
          mul_le_mul_of_nonneg_right hsum1 (by positivity)
      _ = (Qro + 1) / F.order d := one_mul _
  rw [hbind, ← Finset.sum_add_sum_compl bad]
  calc ∑ c ∈ bad, (u c).toReal * (P c true).toReal +
        ∑ c ∈ badᶜ, (u c).toReal * (P c true).toReal
      ≤ (F.order d : ℝ)⁻¹ + (Qro + 1) / F.order d := add_le_add hbadSum hgoodSum
    _ = (Qro + 2) / F.order d := by
      rw [← one_div, ← add_div]
      ring

/-- **Adaptive multi-query Fiat–Shamir ROM wrong-output soundness** for the RFC 9497 batched
Chaum–Pedersen relation (`DLEQVRF.dleqVRF_adaptive_honestKey_wrongOutput_soundness_rom_le`). -/
theorem wordDleq_adaptive_wrongOutput_soundness_rom_le
    (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (sk : ZMod (F.order d))
    {A : NIZKSimProver (ZMod (F.order d)) (F.Carrier d × F.Carrier d × F.Carrier d)
      (F.Carrier d × F.Carrier d) (ZMod (F.order d)) (ZMod (F.order d))}
    {Qp Qro : ℕ} (hA : A.CallBounded Qp Qro) :
    (Game.succProbability
      (fiatShamirNIZKRealExtGameOn
        (fun x => match x with | (M, pk, Z) => decide (pk = sk • F.generator d ∧ Z ≠ sk • M))
        (chaumPedersen (Equiv.neg (ZMod (F.order d))).toEmbedding (F.generator d))
        (fun α x => match x with | (M, pk, Z) => decide (α • F.generator d = pk ∧ α • M = Z))
        A) : ℝ) ≤
      Qp * (Qp + Qro) / F.order d + (Qro + 1) / F.order d := by
  simpa only [ZMod.card] using DLEQVRF.dleqVRF_adaptive_honestKey_wrongOutput_soundness_rom_le
    (ι := (Equiv.neg (ZMod (F.order d))).toEmbedding) (F.generator_ne_zero d) sk hA

/-- **Multi-theorem adaptive Fiat–Shamir ROM zero-knowledge** for RFC 9497's batched
Chaum–Pedersen relation (`DLEQVRF.dleqVRF_advantage_fiatShamirNIZKRealGame_simGame_le`). -/
theorem wordDleq_fiatShamir_nizk_advantage_le
    (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    {D : OracleComp
      (NIZKDistinguisherSpec (ZMod (F.order d)) (F.Carrier d × F.Carrier d × F.Carrier d)
        (F.Carrier d × F.Carrier d) (ZMod (F.order d)) (ZMod (F.order d))) Bool}
    {Qp Qro : ℕ} (hD : NIZKCallBounded D Qp Qro) :
    (Game.advantage
      (fiatShamirNIZKRealGame
        (chaumPedersen (Equiv.neg (ZMod (F.order d))).toEmbedding (F.generator d))
        (fun α x => match x with | (M, pk, Z) => decide (α • F.generator d = pk ∧ α • M = Z))
        D)
      (fiatShamirNIZKSimGame
        (linearSimulate
          (fun s : F.Carrier d × F.Carrier d × F.Carrier d =>
            (LinearMap.toSpanSingleton (ZMod (F.order d)) (F.Carrier d) (F.generator d)).prod
              (LinearMap.toSpanSingleton (ZMod (F.order d)) (F.Carrier d) s.1))
          Prod.snd (Equiv.neg (ZMod (F.order d))).toEmbedding)
        (fun α x => match x with | (M, pk, Z) => decide (α • F.generator d = pk ∧ α • M = Z))
        D) : ℝ) ≤
      Qp * (Qp + Qro) / F.order d :=
  DLEQVRF.dleqVRF_advantage_fiatShamirNIZKRealGame_simGame_le
    (F.smul_generator_injective d) hD

end Cslib.Crypto.Protocols.OPRF.RFC9497
