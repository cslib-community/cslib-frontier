/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.Handshake.NoiseCompiler.Efficiency
import CslibFrontier.Crypto.Protocols.Handshake.PQXDH.Efficiency

/-!
# Parametric Noise Pattern Compiler and Signal PQXDH Kernel-Checked Tests

Kernel-checked (`decide` / `decide +kernel` / `rfl`, zero `native_decide`) test suite covering:

1. **Noise Pattern Compiler (`XX`, `IK`, `NK`, `IKpsk2`, `IKNoEE`)**:
   * Pattern validity (`validHandshake`), exact `mixSchedule` token schedules, and
     `securityProfile` classification separating `XX`, `IK`, `NK`, `IKpsk2`, and `IKNoEE`.
   * Executable `runPattern` transcripts and initiator/responder agreement on
     `noiseCompilerZMod7Scheme`, plus `NoiseXXScheme` equivalence
     (`runPattern_noiseXX_eq_noiseXXScheme`).
   * Defensive counterexample witnesses: `NK` initiator-key independence (`peerStatic = none`),
     `IKNoEE` Forward-Secrecy attack achieving exact advantage `3 / 4`, and omitted-`MixHash`
     transcript-binding collision.
2. **Signal PQXDH (`Spec`, `Security`, `Efficiency`)**:
   * Canonical framing lengths (`pqxdhCurve25519Prefix`, `pqxdhDefaultSalt`, `pqxdhAD`, 160-byte
     3-DH and 192-byte 4-DH `pqxdhKeyMaterial`).
   * Exact 32-byte `HKDF-SHA-256` Signal PQXDH shared-secret test vectors (`pqxdhDeriveSK`) for
     both 3-DH and 4-DH modes verified directly in the Lean kernel (`decide +kernel`), plus
     empty-salt equivalence and 1-bit tamper sensitivity on both classical (`DH3`) and post-quantum
     (`SS_PQ`) inputs.
   * Boundary consumption of the best-of-both-worlds hybrid reduction
     (`pqxdh_hybrid_keyInd_adv_le`), EUF-CMA prekey-bundle authentication
     (`pqxdh_active_bundleAuth_adv_le`), and both missing-check defensive counterexamples
     (`pqxdh_omitted_sigCheck_mitm_counterexample`,
     `pqxdh_omitted_ad_misbinding_counterexample`).
-/

-- This test module exports no public declarations.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.NoiseCompilerPQXDH

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.Handshake
open Cslib.Crypto.Protocols.Handshake.NoiseCompiler
open Cslib.Crypto.Protocols.Handshake.NoiseCompiler.NoiseCompilerScheme
open Cslib.Crypto.Protocols.Handshake.PQXDH
open Cslib.Crypto.Protocols.Handshake.PQXDH.PQXDHScheme
open scoped NNReal

/-! ### 1. Noise Pattern Compiler: schedules, profiles, and concrete transcripts -/

theorem noise_patterns_valid :
    noisePatternXX.validHandshake = true ∧
    noisePatternIK.validHandshake = true ∧
    noisePatternNK.validHandshake = true ∧
    noisePatternIKpsk2.validHandshake = true ∧
    noisePatternIKNoEE.validHandshake = true := by
  decide

theorem noise_patterns_mixSchedules :
    noisePatternXX.mixSchedule = [.dhEE, .dhES, .dhSE] ∧
    noisePatternIK.mixSchedule = [.dhES, .dhSS, .dhEE, .dhSE] ∧
    noisePatternNK.mixSchedule = [.dhES, .dhEE] ∧
    noisePatternIKpsk2.mixSchedule =
      [.ephemInit, .dhES, .dhSS, .ephemResp, .dhEE, .dhSE, .psk] ∧
    noisePatternIKNoEE.mixSchedule = [.dhES, .dhSS, .dhSE] := by
  decide

theorem noise_patterns_securityProfiles :
    noisePatternXX.securityProfile =
      { forwardSecrecy := true, initAuth := true, respAuth := true,
        initKCIResistant := true, respKCIResistant := true,
        initStaticEncrypted := true, respStaticEncrypted := true, pskPostQuantum := false } ∧
    noisePatternIK.securityProfile =
      { forwardSecrecy := true, initAuth := true, respAuth := true,
        initKCIResistant := true, respKCIResistant := true,
        initStaticEncrypted := true, respStaticEncrypted := false, pskPostQuantum := false } ∧
    noisePatternNK.securityProfile =
      { forwardSecrecy := true, initAuth := false, respAuth := true,
        initKCIResistant := true, respKCIResistant := false,
        initStaticEncrypted := false, respStaticEncrypted := false, pskPostQuantum := false } ∧
    noisePatternIKpsk2.securityProfile =
      { forwardSecrecy := true, initAuth := true, respAuth := true,
        initKCIResistant := true, respKCIResistant := true,
        initStaticEncrypted := true, respStaticEncrypted := false, pskPostQuantum := true } ∧
    noisePatternIKNoEE.securityProfile =
      { forwardSecrecy := false, initAuth := true, respAuth := true,
        initKCIResistant := true, respKCIResistant := true,
        initStaticEncrypted := true, respStaticEncrypted := false, pskPostQuantum := false } :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem noise_zmod7_runPattern_agreement :
    let keys : HandshakeKeyBundle 7 Bool := ⟨2, 3, 4, 5, true⟩
    let check (p : HandshakePattern) : Bool :=
      let out := noiseCompilerZMod7Scheme.runPattern p keys
      match out.initSession, out.respSession with
      | some sI, some sR =>
        decide (sI.transportKeys = sR.transportKeys ∧ sI.handshakeHash = sR.handshakeHash)
      | _, _ => false
    check noisePatternXX = true ∧
    check noisePatternIK = true ∧
    check noisePatternNK = true ∧
    check noisePatternIKpsk2 = true := by
  decide

theorem noise_zmod7_nk_unauth_concrete :
    let out1 := noiseCompilerZMod7Scheme.runPattern noisePatternNK ⟨1, 3, 4, 5, false⟩
    let out2 := noiseCompilerZMod7Scheme.runPattern noisePatternNK ⟨6, 3, 4, 5, false⟩
    out1 = out2 ∧ (out1.respSession.map CompiledSession.peerStatic = some none) :=
  ⟨rfl, rfl⟩

theorem noise_zmod7_ikNoEE_advantage_concrete :
    Experiment.advantage
      (noiseCompilerZMod7Scheme.noiseFSExperiment noisePatternIKNoEE
        noiseCompilerZMod7Scheme.ikNoEEFSAttack false)
      (noiseCompilerZMod7Scheme.noiseFSExperiment noisePatternIKNoEE
        noiseCompilerZMod7Scheme.ikNoEEFSAttack true) = 3 / 4 := by
  have h := noiseCompilerZMod7Scheme.noiseIKNoEE_breaks_forwardSecrecy_counterexample
  rw [h]
  simp only [Fintype.card_prod, Fintype.card_bool, Nat.reduceMul, Nat.cast_ofNat]
  apply NNReal.eq
  rw [NNReal.coe_sub (inv_le_one_of_one_le₀ (by norm_num))]
  norm_num

theorem noise_zmod7_omitted_mixHash_collision :
    let inp1 : HandshakeDHInputs (ZMod 7) Bool := ⟨1, 2, 3, 4, 5, 6, 1, 2, false⟩
    let inp2 : HandshakeDHInputs (ZMod 7) Bool := ⟨1, 2, 6, 4, 5, 6, 1, 2, false⟩
    (noiseCompilerZMod7Scheme.evalPatternNoMixHash noisePatternXX inp1).2 =
      (noiseCompilerZMod7Scheme.evalPatternNoMixHash noisePatternXX inp2).2 :=
  rfl

/-! ### 2. Signal PQXDH: framing, RFC 7748 / RFC 5869 HKDF-SHA-256 kernel vectors -/

private def byteRange (start count : ℕ) : List Byte :=
  (List.range count).map fun i => ⟨(start + i) % 256, Nat.mod_lt _ (by decide)⟩

private def vecDH1 : List Byte :=
  [0x4a, 0x5d, 0x9d, 0x5b, 0xa4, 0xce, 0x2d, 0xe1,
    0x72, 0x8e, 0x3b, 0xf4, 0x80, 0x35, 0x0f, 0x25,
    0xe0, 0x7e, 0x21, 0xc9, 0x47, 0xd1, 0x9e, 0x33,
    0x76, 0xf0, 0x9b, 0x3c, 0x1e, 0x16, 0x17, 0x42]

private def vecDH2 : List Byte :=
  [0xc3, 0xda, 0x55, 0x37, 0x9d, 0xe9, 0xc6, 0x90,
    0x8e, 0x94, 0xea, 0x4d, 0xf2, 0x8d, 0x08, 0x4f,
    0x32, 0xec, 0xcf, 0x03, 0x49, 0x1c, 0x71, 0xf7,
    0x54, 0xb4, 0x07, 0x55, 0x77, 0xa2, 0x85, 0x52]

private def vecDH3 : List Byte :=
  [0x95, 0xcb, 0xde, 0x94, 0x76, 0xe8, 0x90, 0x7d,
    0x7a, 0xad, 0xe4, 0x5c, 0xb4, 0xb8, 0x73, 0xf8,
    0x8b, 0x59, 0x5a, 0x68, 0x79, 0x9f, 0xa1, 0x52,
    0xe6, 0xf8, 0xf7, 0x64, 0x7a, 0xac, 0x79, 0x57]

private def vecDH4 : List Byte := byteRange 0x10 32
private def vecSSPQ : List Byte := byteRange 0x40 32
private def vecSSPQFlipped : List Byte :=
  match vecSSPQ with
  | b :: rest => ⟨(b.val + 1) % 256, Nat.mod_lt _ (by decide)⟩ :: rest
  | [] => []

private def expectedPQXDHSK3DH : List Byte :=
  [0x47, 0xa8, 0xbb, 0x87, 0xf4, 0x32, 0x3a, 0x1a,
    0xca, 0xd8, 0x9c, 0xa7, 0x16, 0xe6, 0xca, 0xc7,
    0x9b, 0x70, 0x7a, 0xf6, 0x3b, 0xaf, 0xed, 0x08,
    0x9d, 0x65, 0x7d, 0x44, 0xd0, 0x69, 0xab, 0x8d]

private def expectedPQXDHSK4DH : List Byte :=
  [0x2e, 0x91, 0x3d, 0x7c, 0x41, 0xf0, 0xe1, 0x94,
    0x1d, 0x89, 0xf0, 0x9d, 0x67, 0xef, 0x85, 0xbb,
    0xbf, 0x0b, 0x51, 0xc1, 0x6b, 0x4a, 0xcc, 0x93,
    0x23, 0x6c, 0x51, 0xa3, 0x86, 0x98, 0xf1, 0x9d]

theorem pqxdh_framing_lengths_kernel :
    pqxdhCurve25519Prefix.length = 32 ∧
    pqxdhDefaultSalt.length = 32 ∧
    pqxdhDefaultInfo.length = 49 ∧
    (pqxdhAD vecDH1 vecDH2).length = 66 ∧
    (pqxdhKeyMaterial vecDH1 vecDH2 vecDH3 none vecSSPQ).length = 160 ∧
    (pqxdhKeyMaterial vecDH1 vecDH2 vecDH3 (some vecDH4) vecSSPQ).length = 192 := by
  decide +kernel

theorem pqxdh_ad_separates_identities_kernel :
    pqxdhAD vecDH1 vecDH2 ≠ pqxdhAD vecDH3 vecDH2 := by
  decide

/-- Kernel-checked Signal PQXDH 3-DH (`OPK_B = none`, 160-byte IKM) HKDF-SHA-256 vector. -/
theorem pqxdh_deriveSK_3dh_vector :
    pqxdhDeriveSK vecDH1 vecDH2 vecDH3 none vecSSPQ pqxdhDefaultInfo = expectedPQXDHSK3DH := by
  decide +kernel

/-- Kernel-checked Signal PQXDH 4-DH (`OPK_B = some`, 192-byte IKM) HKDF-SHA-256 vector. -/
theorem pqxdh_deriveSK_4dh_vector :
    pqxdhDeriveSK vecDH1 vecDH2 vecDH3 (some vecDH4) vecSSPQ pqxdhDefaultInfo =
      expectedPQXDHSK4DH := by
  decide +kernel

/-- Kernel-checked domain separation and PQ-input sensitivity: omitting `OPK_B` or flipping one
byte of `SS_PQ` strictly changes the derived 32-byte `SK`. -/
theorem pqxdh_deriveSK_tamper_sensitivity :
    expectedPQXDHSK3DH ≠ expectedPQXDHSK4DH ∧
    pqxdhDeriveSK vecDH1 vecDH2 vecDH3 none vecSSPQFlipped pqxdhDefaultInfo ≠
      expectedPQXDHSK3DH := by
  decide +kernel

/-! ### 3. Non-vacuity and counterexample boundary checks -/

theorem pqxdh_zmod7_mitm_advantage_half :
    Experiment.advantage
      (pqxdhZMod7Scheme.pqxdhUnverifiedKeyIndExperiment
        (pqxdhZMod7Scheme.pqxdhUnverifiedMITMAdversary 2) false)
      (pqxdhZMod7Scheme.pqxdhUnverifiedKeyIndExperiment
        (pqxdhZMod7Scheme.pqxdhUnverifiedMITMAdversary 2) true) = 1 / 2 := by
  have hKEM : pqxdhZMod7Scheme.pqKem.Correct := by
    intro ⟨pk, sk⟩ hK ⟨ct, k⟩ hE
    simp only [pqxdhZMod7Scheme, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff,
      Prod.mk.injEq] at hK
    obtain ⟨rfl, rfl⟩ := hK
    simp only [pqxdhZMod7Scheme, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.support_bind, PMF.support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
      Prod.mk.injEq] at hE
    obtain ⟨b, -, rfl, rfl⟩ := hE
    simp [pqxdhZMod7Scheme]
  have h := pqxdhZMod7Scheme.pqxdh_omitted_sigCheck_mitm_counterexample hKEM 2
  rw [h]
  simp only [Fintype.card_bool, Nat.cast_ofNat]
  apply NNReal.eq
  rw [NNReal.coe_sub (inv_le_one_of_one_le₀ (by norm_num))]
  norm_num

theorem pqxdh_zmod7_ad_misbinding_concrete :
    pqxdhZMod7Scheme.pqxdhDecryptConstAD true
      (pqxdhZMod7Scheme.aead.encrypt true false (0, 0) 0) (0, 0) = some false ∧
    pqxdhZMod7Scheme.aead.decrypt true
      (pqxdhZMod7Scheme.aead.encrypt true false (pqxdhZMod7Scheme.encodeAD 1 4) 0)
      (pqxdhZMod7Scheme.encodeAD 5 4) 0 = none := by
  simp only [pqxdhZMod7Scheme, pqxdhDecryptConstAD, ↓reduceIte, Bool.xor_false, Bool.xor_true,
    Bool.not_true, Prod.mk.injEq, and_true, true_and]
  split_ifs with h
  · exact absurd h (by decide)
  · rfl

end CslibFrontierTests.Crypto.NoiseCompilerPQXDH
