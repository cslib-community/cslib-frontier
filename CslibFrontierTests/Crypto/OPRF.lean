/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

public import CslibFrontier.Crypto.Protocols.OPRF.DiffieHellman
public import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Protocols.OPRF.RFC9497.Protocol

/-!
# Diffie–Hellman oblivious pseudorandom functions: checked instances and hypothesis probes

An ordinary `module` client of `CslibFrontier.Crypto.Protocols.OPRF.DiffieHellman`
([BonehShoup2023], Section 11.6.3, pp. 454–456):

* In `ZMod 3` with generator `1`, the nonzero hashed inputs `2` and `1` induce the same `OPRF1`
  message distribution (`uniformOfFintype_bind_units_smul_of_ne_zero`).
* In `ZMod 5` with generator `1`, `uniformOfFintype_bind_maskedUnblind_add_of_ne_zero` applies with
  `d v = 2`.
* `h ≠ 0` is required in `uniformOfFintype_bind_units_smul_of_ne_zero`: in `ZMod 3`, `ρ • 0` is
  always `0`, which `ρ • 1` never is.
* Primality of `q` is required in `uniformOfFintype_bind_units_smul_of_ne_zero`: in `ZMod 4` with
  generator `1`, the input `2` is nonzero yet `ρ • 2 = 2` for every unit `ρ`, whereas `ρ • 1` can
  be `1`.
* `g` generating the group is required in `uniformOfFintype_bind_maskedBlind`: in `ZMod 2` with
  `g = 0`, `maskedBlind 0 1 τ 1` is always `1`, whereas `τ • 0` is always `0`.
* `d v ≠ 0` is required in `uniformOfFintype_bind_maskedUnblind_add_of_ne_zero`: in `ZMod 3`, an
  honest sender (`d = 0`) makes the receiver compute `k • h`, which `k • h + ρ • g` never is.
* Primality of `q` is required in `uniformOfFintype_bind_maskedUnblind_add_of_ne_zero`: in
  `ZMod 4` with `g = 1`, `d _ = 2`, and `k = h = 0`, the receiver always computes `2`, whereas
  `0 • 0 + ρ • 1` is never `2`.
-/

public section

namespace CslibFrontierTests.Crypto.OPRF

open Cslib Cslib.Probability Cslib.Crypto.Protocols.OPRF

/-- The hypotheses of `uniformOfFintype_bind_units_smul_of_ne_zero` hold in `ZMod 3` with generator
`1`: the nonzero inputs `2` and `1` give the sender of `OPRF1` the same view. -/
example (f : ZMod 3 → PMF Bool) :
    ((PMF.uniformOfFintype (ZMod 3)ˣ).bind fun ρ => f (ρ • (2 : ZMod 3))) =
      (PMF.uniformOfFintype (ZMod 3)ˣ).bind fun ρ => f (ρ • (1 : ZMod 3)) :=
  uniformOfFintype_bind_units_smul_of_ne_zero (g := (1 : ZMod 3)) (h := (2 : ZMod 3))
    (fun c => ⟨c, by simp⟩) (by decide) f

/-- The hypotheses of `uniformOfFintype_bind_maskedUnblind_add_of_ne_zero` hold in `ZMod 5` with
generator `1` and deviating offset `d v = 2`. -/
example (f : ZMod 5 → ZMod 5 → PMF Bool) :
    ((PMF.uniformOfFintype (ZMod 5)ˣ).bind fun ρ => (PMF.uniformOfFintype (ZMod 5)).bind fun τ =>
        f (maskedBlind (1 : ZMod 5) ρ τ (3 : ZMod 5))
          (maskedUnblind ((2 : ZMod 5) • (1 : ZMod 5)) ρ τ
            ((2 : ZMod 5) • maskedBlind (1 : ZMod 5) ρ τ (3 : ZMod 5) + 2))) =
      (PMF.uniformOfFintype (ZMod 5)).bind fun τ => (PMF.uniformOfFintype (ZMod 5)ˣ).bind fun ρ =>
        f (τ • (1 : ZMod 5)) ((2 : ZMod 5) • (3 : ZMod 5) + ρ • (1 : ZMod 5)) := by
  have h2 : (2 : ZMod 5) ≠ 0 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact uniformOfFintype_bind_maskedUnblind_add_of_ne_zero (g := (1 : ZMod 5))
    (fun c => ⟨c, by simp⟩) 2 3 (fun _ => 2) (fun _ => h2) f

/-- `h ≠ 0` is needed in `uniformOfFintype_bind_units_smul_of_ne_zero`: the hashed input `0` is
always sent as `0`, which no nonzero input in `ZMod 3` is. -/
example :
    ((PMF.uniformOfFintype (ZMod 3)ˣ).bind fun ρ => PMF.pure (ρ • (0 : ZMod 3))) ≠
      (PMF.uniformOfFintype (ZMod 3)ˣ).bind fun ρ => PMF.pure (ρ • (1 : ZMod 3)) := by
  intro h
  have hmem : (0 : ZMod 3) ∈
      ((PMF.uniformOfFintype (ZMod 3)ˣ).bind fun ρ => PMF.pure (ρ • (0 : ZMod 3))).support := by
    simp
  rw [h] at hmem
  simp [Units.smul_def] at hmem

/-- Primality of `q` is needed in `uniformOfFintype_bind_units_smul_of_ne_zero`: in `ZMod 4` with
generator `1`, the input `2` is nonzero and is always sent as `2`, which the input `1` never is. -/
example : (2 : ZMod 4) ≠ 0 ∧ (Function.Surjective fun c : ZMod 4 => c • (1 : ZMod 4)) ∧
    ((PMF.uniformOfFintype (ZMod 4)ˣ).bind fun ρ => PMF.pure (ρ • (2 : ZMod 4))) ≠
      (PMF.uniformOfFintype (ZMod 4)ˣ).bind fun ρ => PMF.pure (ρ • (1 : ZMod 4)) := by
  refine ⟨by decide, fun c => ⟨c, by simp⟩, fun h => ?_⟩
  have key : ∀ x : ZMod 4, x * 2 ≠ 1 := by decide
  have hmem : (1 : ZMod 4) ∈
      ((PMF.uniformOfFintype (ZMod 4)ˣ).bind fun ρ => PMF.pure (ρ • (1 : ZMod 4))).support := by
    simp only [PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff]
    exact ⟨1, by simp, by simp⟩
  rw [← h] at hmem
  simp only [PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff, Units.smul_def,
    smul_eq_mul] at hmem
  obtain ⟨ρ, -, hρ⟩ := hmem
  exact key _ hρ.symm

/-- `g` must generate the group in `uniformOfFintype_bind_maskedBlind`: with `g = 0` in `ZMod 2`,
the message of `OPRF2` equals the blinded input rather than `τ • 0`. -/
example :
    ((PMF.uniformOfFintype (ZMod 2)).bind fun τ => PMF.pure (maskedBlind (0 : ZMod 2) 1 τ 1)) ≠
      (PMF.uniformOfFintype (ZMod 2)).bind fun τ => PMF.pure (τ • (0 : ZMod 2)) := by
  intro h
  have hmem : (1 : ZMod 2) ∈ ((PMF.uniformOfFintype (ZMod 2)).bind fun τ =>
      PMF.pure (maskedBlind (0 : ZMod 2) 1 τ 1)).support := by
    simp [maskedBlind]
  rw [h] at hmem
  simp at hmem

/-- `d v ≠ 0` is needed in `uniformOfFintype_bind_maskedUnblind_add_of_ne_zero`: in `ZMod 3`, an
honest sender (`d = 0`) makes the receiver compute `k • h`, which `k • h + ρ • g` never is. -/
example :
    ((PMF.uniformOfFintype (ZMod 3)ˣ).bind fun ρ => (PMF.uniformOfFintype (ZMod 3)).bind fun τ =>
        PMF.pure (maskedUnblind ((2 : ZMod 3) • (1 : ZMod 3)) ρ τ
          ((2 : ZMod 3) • maskedBlind (1 : ZMod 3) ρ τ (1 : ZMod 3) + 0))) ≠
      (PMF.uniformOfFintype (ZMod 3)).bind fun _ => (PMF.uniformOfFintype (ZMod 3)ˣ).bind fun ρ =>
        PMF.pure ((2 : ZMod 3) • (1 : ZMod 3) + ρ • (1 : ZMod 3)) := by
  intro h
  have hmem : (2 : ZMod 3) • (1 : ZMod 3) ∈
      ((PMF.uniformOfFintype (ZMod 3)ˣ).bind fun ρ => (PMF.uniformOfFintype (ZMod 3)).bind fun τ =>
        PMF.pure (maskedUnblind ((2 : ZMod 3) • (1 : ZMod 3)) ρ τ
          ((2 : ZMod 3) • maskedBlind (1 : ZMod 3) ρ τ (1 : ZMod 3) + 0))).support := by
    simp only [add_zero, maskedUnblind_smul_maskedBlind]
    simp
  rw [h] at hmem
  simp [Units.smul_def] at hmem

/-- Primality of `q` is needed in `uniformOfFintype_bind_maskedUnblind_add_of_ne_zero`: in
`ZMod 4` with generator `1`, `d _ = 2` is nonzero yet the receiver always computes `2`, which
`0 • 0 + ρ • 1` never is. -/
example :
    (Function.Surjective fun c : ZMod 4 => c • (1 : ZMod 4)) ∧
      (∀ _ : ZMod 4, (2 : ZMod 4) ≠ 0) ∧
      ((PMF.uniformOfFintype (ZMod 4)ˣ).bind fun ρ =>
          (PMF.uniformOfFintype (ZMod 4)).bind fun τ =>
            PMF.pure (maskedUnblind ((0 : ZMod 4) • (1 : ZMod 4)) ρ τ
              ((0 : ZMod 4) • maskedBlind (1 : ZMod 4) ρ τ (0 : ZMod 4) + 2))) ≠
        (PMF.uniformOfFintype (ZMod 4)).bind fun _ =>
          (PMF.uniformOfFintype (ZMod 4)ˣ).bind fun ρ =>
            PMF.pure ((0 : ZMod 4) • (0 : ZMod 4) + ρ • (1 : ZMod 4)) := by
  refine ⟨fun c => ⟨c, by simp⟩, fun _ => by decide, fun h => ?_⟩
  have hunit2 : ∀ u : (ZMod 4)ˣ, (u : ZMod 4) * 2 = 2 := by decide
  have hunitne2 : ∀ u : (ZMod 4)ˣ, (u : ZMod 4) ≠ 2 := by decide
  have hmem : (2 : ZMod 4) ∈
      ((PMF.uniformOfFintype (ZMod 4)ˣ).bind fun ρ => (PMF.uniformOfFintype (ZMod 4)).bind fun τ =>
        PMF.pure (maskedUnblind ((0 : ZMod 4) • (1 : ZMod 4)) ρ τ
          ((0 : ZMod 4) • maskedBlind (1 : ZMod 4) ρ τ (0 : ZMod 4) + 2))).support := by
    simp only [PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff, maskedUnblind,
      smul_eq_mul, zero_mul, mul_zero, zero_add, sub_zero, Units.smul_def]
    exact ⟨1, by simp, 0, by simp, (hunit2 _).symm⟩
  rw [h] at hmem
  simp only [PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff, smul_eq_mul,
    zero_mul, zero_add, Units.smul_def, mul_one] at hmem
  obtain ⟨_, -, ρ, -, hρ⟩ := hmem
  exact hunitne2 ρ hρ.symm

section RFC9497Protocol

open Cslib.Crypto Cslib.Crypto.Protocols.OPRF Cslib.Crypto.Protocols.OPRF.RFC9497
open scoped ENNReal NNReal

/-- Concrete `modeWireByte` encoding, Wire equality, injectivity (`modeWireByte_injective`),
and `wordCheckNonzero`–`Spec.decodeNonzero` equivalence. -/
example : [modeWireByte .oprf, modeWireByte .voprf, modeWireByte .poprf] = [0, 1, 2] ∧
    modeWireByte .oprf = Wire.modeOPRF ∧ modeWireByte .voprf = Wire.modeVOPRF ∧
    modeWireByte .poprf = Wire.modePOPRF :=
  ⟨rfl, modeWireByte_eq⟩

example (m₁ m₂ : Mode) (h : modeWireByte m₁ = modeWireByte m₂) : m₁ = m₂ :=
  modeWireByte_injective h

example (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (w : List Bool) :
    WordPPT.wordCheckNonzero F d w = (decodeNonzero F d w).isSome :=
  wordCheckNonzero_eq_isSome_decodeNonzero F d w

/-- `poprfInfoInput` positive encoding, exact `65536`-byte overflow rejection, and injectivity. -/
example : poprfInfoInput [1, 2] = some [0x49, 0x6e, 0x66, 0x6f, 0, 2, 1, 2] := rfl

example : poprfInfoInput (List.replicate 65536 0) = none := by
  rw [← Option.not_isSome_iff_eq_none, poprfInfoInput_isSome_iff]
  simp only [List.length_replicate, lt_self_iff_false, not_false_eq_true]

example {i₁ i₂ t : List Byte} (h₁ : poprfInfoInput i₁ = some t)
    (h₂ : poprfInfoInput i₂ = some t) : i₁ = i₂ :=
  poprfInfoInput_injective h₁ h₂

/-- `deriveKeyPairInput` positive framing, `65536`-byte rejection, and fixed-seed injectivity. -/
example : deriveKeyPairInput [7] [1, 2] = some [7, 0, 2, 1, 2] := rfl

example : deriveKeyPairInput [7] (List.replicate 65536 0) = none := by
  have hnone : Wire.lenPrefixed (List.replicate 65536 (0 : Byte)) = none := by
    rw [Wire.lenPrefixed_eq_none_iff, List.length_replicate]
  rw [deriveKeyPairInput, hnone]
  rfl

example {s₁ s₂ i₁ i₂ t : List Byte} (hl : s₁.length = s₂.length)
    (h₁ : deriveKeyPairInput s₁ i₁ = some t) (h₂ : deriveKeyPairInput s₂ i₂ = some t) :
    s₁ = s₂ ∧ i₁ = i₂ :=
  deriveKeyPairInput_injective_of_length_eq hl h₁ h₂

/-- `i2ospSerializeWord`: canonical success, non-canonical trailing zero rejection, `byteLen`
overflow rejection, and injectivity. -/
example : i2ospSerializeWord 2 [true, false, true] = some [0, 5] := rfl

example : i2ospSerializeWord 2 [true, false] = none := rfl

example : i2ospSerializeWord 1 (List.replicate 9 true) = none := rfl

example {b : ℕ} {w₁ w₂ : List Bool} {bs : List Byte}
    (h₁ : i2ospSerializeWord b w₁ = some bs) (h₂ : i2ospSerializeWord b w₂ = some bs) :
    w₁ = w₂ :=
  i2ospSerializeWord_injective h₁ h₂

/-- Concrete `d23` `GroupWireConfig.ofI2osp`, derived DSTs, `HashOracles`, `WordDleqProof`, and
batch composite weight derivation (`wordCompositeCoeffsLoop`, `wordDeriveCompositeCoeffs`,
`wireChallengeTranscript`, `wordDleqChallenge`). -/
example :
    let d23 : SchnorrGroup.Desc :=
      ⟨23, 11, 2, by decide, by decide, by decide, by decide, by decide⟩
    let cfg := GroupWireConfig.ofI2osp schnorrDecodableGroups d23 .voprf .p256Sha256 2
    let H : HashOracles := ⟨fun _ _ => [false, true], fun _ _ => 3, fun _ => [4]⟩
    let comp : WordPPT.WordCompositePair := ⟨[false, true], [false, false, true]⟩
    let comm : WordPPT.WordDleqCommitment := ⟨[false, true], [false, false, true]⟩
    let prf : WordDleqProof := ⟨3, 2⟩
    prf.challenge = 3 ∧ prf.response = 2 ∧
      cfg.mode = .voprf ∧ cfg.suite = .p256Sha256 ∧
      cfg.hashToGroupDST ≠ cfg.hashToScalarDST ∧
      H.hashToGroup cfg.hashToGroupDST [1] = [false, true] ∧
      H.hashToScalar cfg.hashToScalarDST [1] = 3 ∧
      H.hash [1] = [4] ∧
      cfg.serializeElem [false, true] = some [0, 2] ∧
      wordCompositeCoeffsLoop 11 H cfg.hashToScalarDST [4] 0 [[0, 2]] [[0, 4]] = some [3] ∧
      wordDeriveCompositeCoeffs schnorrDecodableGroups d23 cfg H [false, true]
        [[false, true]] [[false, false, true]] = some [3] ∧
      wireChallengeTranscript cfg [false, true] comp comm ≠ none ∧
      wordDleqChallenge schnorrDecodableGroups d23 cfg H [false, true] comp comm = some 3 := by
  decide

example (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (cfg : GroupWireConfig F d)
    {w₁ w₂ : List Bool} {b : List Byte}
    (hw₁ : F.isElem (d, w₁) = true) (hw₂ : F.isElem (d, w₂) = true)
    (h₁ : cfg.serializeElem w₁ = some b) (h₂ : cfg.serializeElem w₂ = some b) : w₁ = w₂ :=
  cfg.serializeElem_inj hw₁ hw₂ h₁ h₂

/-- Parametric `wordComputeCompositesWithWire`, `wordDleqVerifyCompositeProof`, and
`wordDleqVerifyProof` negative/positive boundaries (canonical scalar range & witness link). -/
example (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (cfg : GroupWireConfig F d)
    (H : HashOracles) (pkWord : List Bool) (comp : WordPPT.WordCompositePair)
    (prf : WordDleqProof)
    (h : wordDleqVerifyCompositeProof F d cfg H pkWord comp prf = true) :
    prf.challenge < F.order d ∧ prf.response < F.order d ∧
      ∃ comm, wordDleqChallenge F d cfg H pkWord comp comm = some prf.challenge ∧
        WordPPT.wordDleqVerify F d pkWord comp comm prf.challenge prf.response = true := by
  have hiff := (wordDleqVerifyCompositeProof_eq_true_iff F d cfg H pkWord comp prf).mp h
  have hwit := wordDleqVerify_of_wordDleqVerifyCompositeProof h
  exact ⟨hiff.1, hiff.2.1, hwit.2.2⟩

/-- `BatchedDLEQ` bridges: `WordDleqProof.toBatchedProof`, `GroupWireConfig.toDLEQHashes`,
`compositeWeightNat`, `challengeHash`, and exact `wordDleqVerifyProof = BatchedDLEQ.verifyProof`. -/
example (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (cfg : GroupWireConfig F d)
    (H : HashOracles) (pk M Z : F.Carrier d) {k : ℕ} (hk : k ≤ 65536)
    (cs ds : Fin k → F.Carrier d) (prf : WordDleqProof)
    (hc : prf.challenge < F.order d) (hs : prf.response < F.order d)
    (hSer : ∀ x : F.Carrier d, ∃ b, cfg.serializeElem (F.encode d x) = some b ∧ b.length < 65536)
    (hSeedLen : ∀ x, (H.hash x).length < 65536) :
    let comp : CompositePair (F.Carrier d) := ⟨M, Z⟩
    let comm := reconstructCommitment (F.generator d) pk comp (prf.toBatchedProof (F.order d))
    let stmt : BatchedStatement (F.Carrier d) := ⟨pk, List.ofFn cs, List.ofFn ds, by simp⟩
    let hashes := cfg.toDLEQHashes F d H
    (hashes.batchWeight pk 0 M Z = (cfg.compositeWeightNat F d H pk 0 M Z : ZMod (F.order d))) ∧
      (hashes.challenge pk M Z comm.t2 comm.t3 = cfg.challengeHash F d H pk M Z comm.t2 comm.t3) ∧
      (wordDleqVerifyCompositeProof F d cfg H (F.encode d pk) ⟨F.encode d M, F.encode d Z⟩ prf =
        decide ((prf.challenge : ZMod (F.order d)) =
          cfg.challengeHash F d H pk M Z comm.t2 comm.t3)) ∧
      (wordDleqVerifyProof F d cfg H (F.encode d pk) (List.ofFn fun i => F.encode d (cs i))
          (List.ofFn fun i => F.encode d (ds i)) prf =
        verifyProof (F.generator d) hashes.challenge stmt (hashes.weights stmt)
          (prf.toBatchedProof (F.order d))) :=
  ⟨rfl, rfl, wordDleqVerifyCompositeProof_eq_reconstructCommitment F d cfg H pk M Z prf hc hs hSer,
   wordDleqVerifyProof_eq_batchedVerifyProof F d cfg H pk hk cs ds prf hc hs hSer hSeedLen⟩

example (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (cfg : GroupWireConfig F d)
    (H : HashOracles) (pkWord : List Bool) (comp : WordPPT.WordCompositePair) (s : ℕ) :
    wordDleqVerifyCompositeProof F d cfg H pkWord comp ⟨F.order d, s⟩ = false := by
  simp [wordDleqVerifyCompositeProof]

example (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (cfg : GroupWireConfig F d)
    (H : HashOracles) (pkWord : List Bool) (cs ds : List (List Bool)) (prf : WordDleqProof)
    (h : wordComputeCompositesWithWire F d cfg H pkWord cs ds = none) :
    wordDleqVerifyProof F d cfg H pkWord cs ds prf = false := by
  simp [wordDleqVerifyProof, h]

/-- Completeness of `wordDleqGenerateProof` / `wordDleqVerifyProof`. -/
example (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) (cfg : GroupWireConfig F d)
    (H : HashOracles) (sk : ℕ) {k : ℕ} (hk : k ≤ 65536) (cs ds : Fin k → F.Carrier d)
    (hrel : ∀ i, ds i = (sk : ZMod (F.order d)) • cs i)
    (hSer : ∀ x : F.Carrier d, ∃ b, cfg.serializeElem (F.encode d x) = some b ∧ b.length < 65536)
    (hSeedLen : ∀ x, (H.hash x).length < 65536) {opt : Option WordDleqProof}
    (hopt : opt ∈ (wordDleqGenerateProof F n d cfg H sk
      (F.encode d ((sk : ZMod (F.order d)) • F.generator d))
      (List.ofFn fun i => F.encode d (cs i))
      (List.ofFn fun i => F.encode d (ds i))).eval.support) :
    ∃ prf, opt = some prf ∧
      wordDleqVerifyProof F d cfg H (F.encode d ((sk : ZMod (F.order d)) • F.generator d))
        (List.ofFn fun i => F.encode d (cs i)) (List.ofFn fun i => F.encode d (ds i)) prf =
        true :=
  wordDleqVerifyProof_generateProof F cfg H sk hk cs ds hrel hSer hSeedLen hopt

/-- Three-mode protocol end-to-end correctness (`wordProtocolBlind`, `wordProtocolBlindEvaluate`,
`wordProtocolFinalize`, `wordProtocolEvaluate`), batch guards (`wordProtocolBlindEvaluateBatch`,
`wordProtocolFinalizeBatch`), abort conditions, and receiver blindness. -/
example (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) (cfg : GroupWireConfig F d)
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
      wordProtocolEvaluate F d cfg H sk input info :=
  (wordProtocolFinalize_wordProtocolBlindEvaluate_wordProtocolBlind F cfg H sk input info hh
    hGroup hInputLen hInfoLen hKey hSer hSeedLen hSt hEval).1

example (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) (cfg : GroupWireConfig F d)
    (H : HashOracles) (sk : ℕ) (pkWord : List Bool) (info : List Byte)
    (hm : cfg.mode = .oprf) :
    wordProtocolBlindEvaluateBatch F n d cfg H sk pkWord [] info = pure (some ([], none)) := by
  simp [wordProtocolBlindEvaluateBatch, hm]

example (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (cfg : GroupWireConfig F d)
    (H : HashOracles) (pkWord : List Bool) (info : List Byte) (st : OPRF1BlindState) :
    wordProtocolFinalizeBatch F d cfg H pkWord [] info [st] [] none = none := by
  simp [wordProtocolFinalizeBatch]

example (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) (cfg : GroupWireConfig F d)
    (H : HashOracles) (input : List Byte)
    (hbad : WordPPT.wordCheckNonzero F d (H.hashToGroup cfg.hashToGroupDST input) = false) :
    wordProtocolBlind F n d cfg H input = pure none :=
  wordProtocolBlind_eq_pure_none_of_wordCheckNonzero_false n hbad

example (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) (cfg : GroupWireConfig F d)
    (hm : cfg.mode = .poprf) (H : HashOracles) (sk : ℕ) (pkWord blindedWord : List Bool)
    {info infoIn : List Byte} (hInfo : poprfInfoInput info = some infoIn)
    (htk : WordPPT.wordPoprfTweakedKey F.toPrimeOrderGroupFamily d sk
      (H.hashToScalar cfg.hashToScalarDST infoIn) = 0) :
    wordProtocolBlindEvaluate F n d cfg H sk pkWord blindedWord info = pure none :=
  wordProtocolBlindEvaluate_poprf_eq_none_of_zero_tweak n hm sk pkWord blindedWord hInfo htk

example (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (cfg : GroupWireConfig F d)
    (H : HashOracles) (pkWord : List Bool) (input info : List Byte)
    (st : OPRF1BlindState) {evalWord : List Bool} (prfOpt : Option WordDleqProof)
    (hbad : WordPPT.wordCheckNonzero F d evalWord = false) :
    wordProtocolFinalize F d cfg H pkWord input info st evalWord prfOpt = none :=
  wordProtocolFinalize_eq_none_of_wordCheckNonzero_false cfg H pkWord input info st prfOpt hbad

example (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (cfg : GroupWireConfig F d)
    (hm : cfg.mode = .voprf) (H : HashOracles) (pkWord : List Bool) (input info : List Byte)
    (st : OPRF1BlindState) (evalWord : List Bool) :
    wordProtocolFinalize F d cfg H pkWord input info st evalWord none = none :=
  wordProtocolFinalize_voprf_eq_none_of_bad_proof hm H pkWord input info st evalWord none
    fun _ h => by cases h

/-- `Spec` evaluation bridges: `wordProtocolEvaluate_eq_specEvaluate` and
`wordProtocolEvaluate_poprf_eq_specPoprfEvaluate`. -/
example (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (cfg : GroupWireConfig F d)
    (hm : cfg.mode ≠ .poprf) (H : HashOracles) (sk : ℕ) (H1 : List Byte → F.Carrier d)
    (input info : List Byte)
    (hGroup : H.hashToGroup cfg.hashToGroupDST input = F.encode d (H1 input)) :
    wordProtocolEvaluate F d cfg H sk input info =
      (evaluate H1 (fun _ u => u) (sk : ZMod (F.order d)) input).bind (fun evalElem => do
        let evalB ← cfg.serializeElem (F.encode d evalElem)
        let finIn ← Wire.finalizeInput input evalB
        pure (H.hash finIn)) :=
  wordProtocolEvaluate_eq_specEvaluate F d cfg hm H sk H1 input info hGroup

example (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (cfg : GroupWireConfig F d)
    (hm : cfg.mode = .poprf) (H : HashOracles) (sk : ℕ) (H1 : List Byte → F.Carrier d)
    (input info : List Byte)
    (hGroup : H.hashToGroup cfg.hashToGroupDST input = F.encode d (H1 input)) :
    wordProtocolEvaluate F d cfg H sk input info = (do
      let infoIn ← poprfInfoInput info
      let evalElem ← @poprfEvaluate (F.order d) (F.Carrier d) _ _ _ (List Byte) (List Byte)
        (F.Carrier d) ⟨F.prime_order d⟩ H1 (fun _ _ u => u)
        (fun _ => (H.hashToScalar cfg.hashToScalarDST infoIn : ZMod (F.order d)))
        (sk : ZMod (F.order d)) input info
      let evalB ← cfg.serializeElem (F.encode d evalElem)
      let finIn ← Wire.poprfFinalizeInput input info evalB
      pure (H.hash finIn)) :=
  wordProtocolEvaluate_poprf_eq_specPoprfEvaluate F d cfg hm H sk H1 input info hGroup

example (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) (cfg : GroupWireConfig F d)
    (H : HashOracles) {input₀ input₁ : List Byte} {h₀ h₁ : F.Carrier d}
    (hh₀ : h₀ ≠ 0) (hh₁ : h₁ ≠ 0)
    (hG₀ : H.hashToGroup cfg.hashToGroupDST input₀ = F.encode d h₀)
    (hG₁ : H.hashToGroup cfg.hashToGroupDST input₁ = F.encode d h₁) :
    CloseTo
      (PMF.map (Option.map OPRF1BlindState.requestWord)
        (wordProtocolBlind F n d cfg H input₀).eval)
      (PMF.map (Option.map OPRF1BlindState.requestWord)
        (wordProtocolBlind F n d cfg H input₁).eval)
      (2 / 2 ^ n : ℝ≥0) :=
  wordProtocolBlind_receiver_blindness F n d cfg H hh₀ hh₁ hG₀ hG₁

/-- Batch collision bounds, wire challenge injectivity, lazy-ROM DLEQ completeness,
Chaum–Pedersen bridge, ROM wrong-output soundness, and multi-theorem adaptive HVZK. -/
example (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) {k : ℕ}
    (sk : ZMod (F.order d)) (cs ds : Fin k → F.Carrier d)
    (hdiff : ∃ j : Fin k, ds j ≠ sk • cs j) :
    (PMF.uniformOfFintype (Fin k → ZMod (F.order d))).toOuterMeasure
        {c : Fin k → ZMod (F.order d) | ∑ i, c i • ds i = sk • ∑ i, c i • cs i} ≤
        (F.order d : ℝ≥0∞)⁻¹ ∧
      (PMF.uniformOfFintype (Fin k → ZMod (F.order d))).toOuterMeasure
        {c : Fin k → ZMod (F.order d) |
          ∃ comp, WordPPT.wordComputeComposites F d (List.ofFn fun i => (c i).val)
              (List.ofFn fun i => F.encode d (cs i))
              (List.ofFn fun i => F.encode d (ds i)) = some comp ∧
            comp.compositeEval = F.encode d (sk • ∑ i, c i • cs i)} ≤
        (F.order d : ℝ≥0∞)⁻¹ :=
  ⟨toOuterMeasure_composite_collision_le F.toPrimeOrderGroupFamily d sk cs ds hdiff,
   toOuterMeasure_wordComputeComposites_collision_le F d sk cs ds hdiff⟩

example {F : DecodablePrimeOrderGroupFamily} {d : F.Desc} {cfg : GroupWireConfig F d}
    {pk₁ pk₂ : F.Carrier d} {comp₁ comp₂ : WordPPT.WordCompositePair}
    {comm₁ comm₂ : WordPPT.WordDleqCommitment}
    (hm₁ : F.isElem (d, comp₁.compositeBase) = true)
    (hm₂ : F.isElem (d, comp₂.compositeBase) = true)
    (hz₁ : F.isElem (d, comp₁.compositeEval) = true)
    (hz₂ : F.isElem (d, comp₂.compositeEval) = true)
    (ht2₁ : F.isElem (d, comm₁.t2) = true) (ht2₂ : F.isElem (d, comm₂.t2) = true)
    (ht3₁ : F.isElem (d, comm₁.t3) = true) (ht3₂ : F.isElem (d, comm₂.t3) = true)
    {chIn : List Byte}
    (h₁ : wireChallengeTranscript cfg (F.encode d pk₁) comp₁ comm₁ = some chIn)
    (h₂ : wireChallengeTranscript cfg (F.encode d pk₂) comp₂ comm₂ = some chIn) :
    pk₁ = pk₂ ∧ comp₁ = comp₂ ∧ comm₁ = comm₂ := by
  have h := wordDleq_wire_challengeInput_injective (F.isElem_encode d pk₁)
    (F.isElem_encode d pk₂) hm₁ hm₂ hz₁ hz₂ ht2₁ ht2₂ ht3₁ ht3₂ h₁ h₂
  exact ⟨F.encode_injective d h.1, h.2⟩

example (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (cfg : GroupWireConfig F d)
    (sk : ℕ) (pkWord : List Bool) (comp : WordPPT.WordCompositePair)
    (st : WordPPT.WordDleqCommitState) (prf : WordDleqProof) :
    Cslib.OracleComp (WireChallengeSpec F.toPrimeOrderGroupFamily d) (Option WordDleqProof) ×
      Cslib.OracleComp (WireChallengeSpec F.toPrimeOrderGroupFamily d) Bool :=
  (wordDleqRomProve F d cfg sk pkWord comp st, wordDleqRomVerify F d cfg pkWord comp prf)

example (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) (cfg : GroupWireConfig F d)
    (sk : ℕ) {k : ℕ} (coeffs : Fin k → ℕ) (cs ds : Fin k → F.Carrier d)
    (hrel : ∀ i, ds i = (sk : ZMod (F.order d)) • cs i)
    (hSer : ∀ x : F.Carrier d, ∃ b, cfg.serializeElem (F.encode d x) = some b ∧ b.length < 65536)
    (cache : List (List Byte × ZMod (F.order d))) :
    (do
      let some comp := WordPPT.wordComputeComposites F d (List.ofFn coeffs)
          (List.ofFn fun i => F.encode d (cs i)) (List.ofFn fun i => F.encode d (ds i))
        | return false
      let some st ← ProbComp.eval (WordPPT.wordDleqCommit F n d comp.compositeBase) | return false
      let (prfOpt, cache') ←
        (Cslib.OracleComp.interpret (Cslib.Crypto.Protocols.ROMSignature.oracle (ZMod (F.order d)))
          (wordDleqRomProve F d cfg sk (F.encode d ((sk : ZMod (F.order d)) • F.generator d))
            comp st)).run cache
      let some prf := prfOpt | return false
      let (acc, _) ←
        (Cslib.OracleComp.interpret (Cslib.Crypto.Protocols.ROMSignature.oracle (ZMod (F.order d)))
          (wordDleqRomVerify F d cfg (F.encode d ((sk : ZMod (F.order d)) • F.generator d))
            comp prf)).run cache'
      return acc) = PMF.pure true :=
  wordDleqRomVerify_complete F cfg sk coeffs cs ds hrel hSer cache

example (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (pk M Z t2 t3 : F.Carrier d) (c : ZMod (F.order d)) (s : ℕ) :
    (Cslib.Crypto.Protocols.SigmaProtocol.chaumPedersen
        (Equiv.neg (ZMod (F.order d))).toEmbedding (F.generator d)).Accepts
      (M, pk, Z) (t2, t3) c (s : ZMod (F.order d)) ↔
      WordPPT.wordDleqVerify F d (F.encode d pk)
        ⟨F.encode d M, F.encode d Z⟩ ⟨F.encode d t2, F.encode d t3⟩ c.val s = true :=
  wordDleq_chaumPedersen_accepts_iff F d pk M Z t2 t3 c s

example (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (sk : ZMod (F.order d))
    {k : ℕ} (cs ds : Fin k → F.Carrier d) (hdiff : ∃ j : Fin k, ds j ≠ sk • cs j)
    (M Z : F.Carrier d) (hne : Z ≠ sk • M)
    (A1 : Cslib.Crypto.Protocols.SigmaProtocol.NIZKProver
      (F.Carrier d × F.Carrier d × F.Carrier d) (F.Carrier d × F.Carrier d)
      (ZMod (F.order d)) (ZMod (F.order d)))
    {Qro : ℕ}
    (hQro1 : ∀ m z s,
      Cslib.OracleComp.IsQueryBounded (A1.prove (m, sk • F.generator d, z) s) Qro)
    {A2 : Cslib.Crypto.Protocols.SigmaProtocol.NIZKSimProver (ZMod (F.order d))
      (F.Carrier d × F.Carrier d × F.Carrier d) (F.Carrier d × F.Carrier d)
      (ZMod (F.order d)) (ZMod (F.order d))}
    {Qp : ℕ} (hA2 : A2.CallBounded Qp Qro)
    {D : Cslib.OracleComp
      (Cslib.Crypto.Protocols.SigmaProtocol.NIZKDistinguisherSpec (ZMod (F.order d))
        (F.Carrier d × F.Carrier d × F.Carrier d) (F.Carrier d × F.Carrier d)
        (ZMod (F.order d)) (ZMod (F.order d))) Bool}
    (hD : Cslib.Crypto.Protocols.SigmaProtocol.NIZKCallBounded D Qp Qro) :
    (Cslib.Crypto.Game.succProbability
        ((Cslib.Crypto.Protocols.SigmaProtocol.chaumPedersen
            (Equiv.neg (ZMod (F.order d))).toEmbedding
            (F.generator d)).fiatShamirNIZKPokGame
          A1 (M, sk • F.generator d, Z)) : ℝ) ≤ (Qro + 1) / F.order d ∧
      (((PMF.uniformOfFintype (Fin k → ZMod (F.order d))).bind fun coeffs =>
          (Cslib.Crypto.Protocols.SigmaProtocol.chaumPedersen
              (Equiv.neg (ZMod (F.order d))).toEmbedding
              (F.generator d)).fiatShamirNIZKPokGame
            A1 (∑ i, coeffs i • cs i, sk • F.generator d, ∑ i, coeffs i • ds i)) true).toReal ≤
        (Qro + 2) / F.order d ∧
      (Cslib.Crypto.Game.succProbability
        (Cslib.Crypto.Protocols.SigmaProtocol.fiatShamirNIZKRealExtGameOn
          (fun x => match x with | (m, pk, z) => decide (pk = sk • F.generator d ∧ z ≠ sk • m))
          (Cslib.Crypto.Protocols.SigmaProtocol.chaumPedersen
            (Equiv.neg (ZMod (F.order d))).toEmbedding (F.generator d))
          (fun α x => match x with | (m, pk, z) => decide (α • F.generator d = pk ∧ α • m = z))
          A2) : ℝ) ≤ Qp * (Qp + Qro) / F.order d + (Qro + 1) / F.order d ∧
      (Cslib.Crypto.Game.advantage
        (Cslib.Crypto.Protocols.SigmaProtocol.fiatShamirNIZKRealGame
          (Cslib.Crypto.Protocols.SigmaProtocol.chaumPedersen
            (Equiv.neg (ZMod (F.order d))).toEmbedding (F.generator d))
          (fun α x => match x with | (m, pk, z) => decide (α • F.generator d = pk ∧ α • m = z))
          D)
        (Cslib.Crypto.Protocols.SigmaProtocol.fiatShamirNIZKSimGame
          (Cslib.Crypto.Protocols.SigmaProtocol.linearSimulate
            (fun s : F.Carrier d × F.Carrier d × F.Carrier d =>
              (LinearMap.toSpanSingleton (ZMod (F.order d)) (F.Carrier d) (F.generator d)).prod
                (LinearMap.toSpanSingleton (ZMod (F.order d)) (F.Carrier d) s.1))
            Prod.snd (Equiv.neg (ZMod (F.order d))).toEmbedding)
          (fun α x => match x with | (m, pk, z) => decide (α • F.generator d = pk ∧ α • m = z))
          D) : ℝ) ≤ Qp * (Qp + Qro) / F.order d :=
  ⟨wordDleq_composite_fiatShamir_wrongOutput_soundness_rom_le F d sk M Z hne A1 (hQro1 M Z),
   wordDleq_batch_wrongOutput_soundness_rom_le F d sk cs ds hdiff A1 hQro1,
   wordDleq_adaptive_wrongOutput_soundness_rom_le F d sk hA2,
   wordDleq_fiatShamir_nizk_advantage_le F d hD⟩

end RFC9497Protocol

end CslibFrontierTests.Crypto.OPRF
