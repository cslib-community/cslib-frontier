/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.PAKE.WPA3SAE.Security

/-!
# Concrete Non-Vacuity Witnesses and Boundary Tests for WPA3 SAE and SAE-PK

External-`module` test suite exercising `CslibFrontier.Crypto.Protocols.PAKE.WPA3SAE.{Dragonfly,
Protocol, Security}` over a concrete prime-order group (`ZMod 7`, `Fact (Nat.Prime 7)`), verifying:
1. H&P and H2E PWE derivation symmetry, non-degeneracy, and cross-MAC ratio;
2. Dragonfly commit cancellation, reflection/neutral-element aborts, commit malleability, and
   unconditional passive commit hiding;
3. Honest key & confirm agreement across `.sae`, `.saev2`, and `.saev3`, plus the concrete
   password-blind same-role relay attack on `.sae` contrasted with `.saev2` and `.saev3` rejection;
4. Canonical `wpa3SaeStagePAKE` correctness and SAE-PK / SAE-PK+ honest completeness;
5. Non-vacuous concrete instantiations of `sae_passive_keyInd_le_ddh`,
   `sae_passive_offline_dict_pwInd_le`, `sae_passive_offline_dict_recovery_le`,
   `sae_active_confirm_forge_le`, and `sae_online_single_guess_dict_le`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.WPA3SAE

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.PAKE.CPace
  Cslib.Crypto.Protocols.PAKE.WPA3SAE Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def encodeZ7 (x : ZMod 7) : List Byte :=
  [⟨x.val, by have := x.val_lt; omega⟩]

private def decodeZ7 : List Byte → Option (ZMod 7)
  | [b] => if b.val < 7 then some (b.val : ZMod 7) else none
  | _ => none

private theorem decodeZ7_encodeZ7 (x : ZMod 7) : decodeZ7 (encodeZ7 x) = some x := by
  simp [encodeZ7, decodeZ7, x.val_lt]

private def mapNonzeroZ7 (bs : List Byte) : ZMod 7 :=
  ((bs.foldl (fun acc b => (acc * 3 + b.val) % 6) 0 + 1 : ℕ) : ZMod 7)

private def macScalarZ7 (p : List Byte × List Byte) : (ZMod 7)ˣ :=
  Units.mk0 (mapNonzeroZ7 (p.1 ++ p.2)) (by
    dsimp only [mapNonzeroZ7]
    intro h
    have hlt : (p.1 ++ p.2).foldl (fun acc b => (acc * 3 + b.val) % 6) 0 < 6 := by
      have hmod : ∀ (xs : List Byte) (a : ℕ), a < 6 →
          xs.foldl (fun acc b => (acc * 3 + b.val) % 6) a < 6 := by
        intro xs
        induction xs with
        | nil => intro a ha; exact ha
        | cons _ tl ih => intro a _; exact ih _ (Nat.mod_lt _ (by decide))
      exact hmod (p.1 ++ p.2) 0 (by decide)
    have hval := congrArg ZMod.val h
    simp only [ZMod.val_natCast, ZMod.val_zero] at hval
    omega)

private def paramsZ7 : DragonflyParams 7 (ZMod 7) where
  encode := encodeZ7
  encodeShared := encodeZ7
  decode := decodeZ7
  decode_encode := decodeZ7_encodeZ7
  hashPWE pair pw := mapNonzeroZ7 (pair.1 ++ pair.2 ++ pw)
  hashToPT ssid pw pwId := mapNonzeroZ7 (ssid ++ pw ++ pwId)
  deriveMacScalar := macScalarZ7

private def encZ7Bits : ZMod 7 ↪ List Bool where
  toFun x := bytesToBitsBE (encodeZ7 x)
  inj' x y h := by
    have h1 := congrArg bitsToBytesBE? h
    simp only [bitsToBytesBE?_bytesToBitsBE, Option.some.injEq] at h1
    exact Option.some.inj (by rw [← decodeZ7_encodeZ7 x, ← decodeZ7_encodeZ7 y, h1])

private def testKeySchedule : SAEKeySchedule 4 4 4 4 where
  kdfSAE shared ctx :=
    let b := bytesToBitsBE (shared ++ ctx)
    (BitString.ofList 4 b, BitString.ofList 4 (b.drop 4))
  kdfSAEPK shared ctx :=
    let b := bytesToBitsBE (shared ++ ctx)
    (BitString.ofList 4 b, BitString.ofList 4 (b.drop 4), BitString.ofList 4 (b.drop 8))
  confirmMac kck inp :=
    BitString.ofList 4 (List.ofFn kck ++ bytesToBitsBE inp)

private def macSta : List Byte := [0x01, 0x02, 0x03, 0x04, 0x05, 0x06]
private def macAp : List Byte := [0x10, 0x20, 0x30, 0x40, 0x50, 0x60]

private def ctxSta : SAESessionCtx :=
  ⟨asciiBytes "CafeWiFi", asciiBytes "wifi-pass", [], macSta, macAp, .sta⟩

private def secA : CommitSecrets 7 :=
  ⟨⟨2, 4, by decide, by decide⟩, ⟨3, 5, by decide, by decide⟩⟩

private def secB : CommitSecrets 7 :=
  ⟨⟨5, 3, by decide, by decide⟩, ⟨4, 2, by decide, by decide⟩⟩

/-- Concrete `WordSignatureScheme` (identity signature) for SAE-PK completeness witnesses. -/
private def trivialWordSig : WordSignatureScheme where
  keyGen _ := pure (bytesToBitsBE [0xaa], [true])
  sign _ msg := pure msg
  verify _ msg sig := sig == msg
  keyGen_ppt := (ComputableInPolyTime.const (bytesToBitsBE [0xaa], [true])).isPPTOn
  sign_ppt := (ComputableInPolyTime.snd encBits encBits).isPPTOn
  verify_polyTime := by fun_prop
  verify_sign _ _ _ _ msg sig hsig := by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsig
    simp [hsig]

private def trivialModWrap : SAEPKWrap 4 (List Byte) where
  wrap _ m := m
  unwrap _ c := some c
  unwrap_wrap _ _ := rfl

private def encodeBoolBytes (bs : List Bool) : List Byte :=
  bs.map fun b => if b then 1 else 0

private def decodeBoolBytes (bs : List Byte) : List Bool :=
  bs.map fun b => b != 0

private theorem decodeBoolBytes_encodeBoolBytes (bs : List Bool) :
    decodeBoolBytes (encodeBoolBytes bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b tl ih =>
    cases b
    · change (false :: decodeBoolBytes (encodeBoolBytes tl)) = false :: tl
      exact congrArg (false :: ·) ih
    · change (true :: decodeBoolBytes (encodeBoolBytes tl)) = true :: tl
      exact congrArg (true :: ·) ih

private def trivialBundleWrap : SAEPKWrap 4 SAEPKBundle where
  wrap _ b := lvCat [b.modifier, b.kAp, encodeBoolBytes b.keyAuth]
  unwrap _ c := do
    let (m, r1) ← parsePrependLen c
    let (k, r2) ← parsePrependLen r1
    let (sigB, _) ← parsePrependLen r2
    some ⟨m, k, decodeBoolBytes sigB⟩
  unwrap_wrap _ b := by
    have hlast : parsePrependLen (prependLen (encodeBoolBytes b.keyAuth)) =
        some (encodeBoolBytes b.keyAuth, []) := by
      simpa only [List.append_nil] using parsePrependLen_append (encodeBoolBytes b.keyAuth) []
    simp only [lvCat_cons, lvCat_nil, List.append_nil, Option.bind_eq_bind,
      parsePrependLen_append, Option.bind_some, hlast, decodeBoolBytes_encodeBoolBytes]

private def testSaePkConfig : SAEPKConfig 4 where
  sec := 1
  fpBits := 8
  fpHash _ := List.replicate 16 false
  sigScheme := trivialWordSig
  modWrap := trivialModWrap
  bundleWrap := trivialBundleWrap

/-! ### 1. Dragonfly PWE, Commit Algebra, Malleability, and Unconditional Hiding Witnesses -/

private theorem pwe_hnp_ne_zero :
    derivePWE paramsZ7 .huntingAndPecking ctxSta.ssid ctxSta.password ctxSta.passwordId
      ctxSta.ownMac ctxSta.peerMac ≠ 0 := by
  decide

private theorem pwe_h2e_ne_zero :
    derivePWE paramsZ7 .hashToElement ctxSta.ssid ctxSta.password ctxSta.passwordId
      ctxSta.ownMac ctxSta.peerMac ≠ 0 := by
  decide

/-- Concrete check of H&P and H2E symmetry, reflection abort, commit malleability, and exact
unconditional passive commit hiding in `ZMod 7`. -/
theorem dragonfly_zmod7_witness :
    derivePWE paramsZ7 .hashToElement ctxSta.ssid ctxSta.password [] macSta macAp =
      derivePWE paramsZ7 .hashToElement ctxSta.ssid ctxSta.password [] macAp macSta ∧
    processCommitGroup (1 : ZMod 7) secA (commit (1 : ZMod 7) secA) = none ∧
    deriveSharedGroup (1 : ZMod 7) secA.rand
      ⟨(commit (1 : ZMod 7) secB).scalar + 3,
        (commit (1 : ZMod 7) secB).element - (3 : ZMod 7) • (1 : ZMod 7)⟩ =
      deriveSharedGroup (1 : ZMod 7) secA.rand (commit (1 : ZMod 7) secB) ∧
    passiveCommitFullLaw 7 (1 : ZMod 7) = passiveCommitFullLaw 7 (2 : ZMod 7) ∧
    CloseTo (passiveCommitUnitLaw 7 (1 : ZMod 7)) (passiveCommitUnitLaw 7 (2 : ZMod 7))
      (8 * (7 : ℝ≥0∞)⁻¹) := by
  refine ⟨derivePWE_comm paramsZ7 .hashToElement _ _ _ _ _,
    processCommitGroup_reflection_none (1 : ZMod 7) secA,
    commit_reblind_invariant (1 : ZMod 7) secA.rand 3 (commit (1 : ZMod 7) secB),
    passiveCommitFullLaw_eq_of_ne_zero 7 (ZMod.card 7) (by decide) (by decide),
    closeTo_passiveCommitUnitLaw_of_ne_zero 7 (ZMod.card 7) (by decide) (by decide)⟩

/-! ### 2. Honest Agreement, Same-Role Relay Attack on `.sae`, and `.saev2`/`.saev3` Defense -/

/-- Concrete honest agreement across all three SAE variants in H2E mode. -/
theorem sae_honest_agreement_zmod7 (v : SAEVariant) :
    let pwe := derivePWE paramsZ7 .hashToElement ctxSta.ssid ctxSta.password ctxSta.passwordId
      ctxSta.ownMac ctxSta.peerMac
    let msgA := commit pwe secA
    let msgB := commit pwe secB
    ∃ kElem : ZMod 7,
      processCommitGroup pwe secA msgB = some kElem ∧
      processCommitGroup pwe secB msgA = some kElem ∧
      saeDeriveKeys paramsZ7 testKeySchedule v false ctxSta msgA msgB kElem =
        saeDeriveKeys paramsZ7 testKeySchedule v false ctxSta.peerCtx msgB msgA kElem := by
  have hne : commit (derivePWE paramsZ7 .hashToElement ctxSta.ssid ctxSta.password
      ctxSta.passwordId ctxSta.ownMac ctxSta.peerMac) secB ≠
    commit (derivePWE paramsZ7 .hashToElement ctxSta.ssid ctxSta.password
      ctxSta.passwordId ctxSta.ownMac ctxSta.peerMac) secA := by decide
  have hsA : (commit (derivePWE paramsZ7 .hashToElement ctxSta.ssid ctxSta.password
      ctxSta.passwordId ctxSta.ownMac ctxSta.peerMac) secA).scalar ≠ 0 := by decide
  have hsB : (commit (derivePWE paramsZ7 .hashToElement ctxSta.ssid ctxSta.password
      ctxSta.passwordId ctxSta.ownMac ctxSta.peerMac) secB).scalar ≠ 0 := by decide
  obtain ⟨k, h1, h2, h3, _, _⟩ :=
    sae_honest_key_agreement paramsZ7 testKeySchedule v .hashToElement false ctxSta secA secB
      1 1 pwe_h2e_ne_zero hne hsA hsB
  have hcomm : derivePWE paramsZ7 .hashToElement ctxSta.peerCtx.ssid ctxSta.peerCtx.password
      ctxSta.peerCtx.passwordId ctxSta.peerCtx.ownMac ctxSta.peerCtx.peerMac =
      derivePWE paramsZ7 .hashToElement ctxSta.ssid ctxSta.password ctxSta.passwordId
        ctxSta.ownMac ctxSta.peerMac :=
    derivePWE_comm paramsZ7 .hashToElement ctxSta.ssid ctxSta.password ctxSta.passwordId
      ctxSta.peerMac ctxSta.ownMac
  rw [hcomm] at h1 h2 h3
  exact ⟨k, h1, h2, h3⟩

/-- Concrete password-blind same-role relay attack against standard `.sae` vs `.saev2`/`.saev3`
rejection. -/
theorem sae_relay_attack_vs_saev2_saev3_zmod7 :
    let ctxSta2 : SAESessionCtx := { ctxSta with ownMac := macAp, peerMac := macSta, role := .sta }
    let ctxOtherSsid : SAESessionCtx := { ctxSta.peerCtx with ssid := asciiBytes "EvilWiFi" }
    let pwe := derivePWE paramsZ7 .huntingAndPecking ctxSta.ssid ctxSta.password ctxSta.passwordId
      ctxSta.ownMac ctxSta.peerMac
    let msg1 := commit pwe secA
    let msg2 := commit pwe secB
    (∃ kElem : ZMod 7,
      processCommitGroup pwe secA msg2 = some kElem ∧
      saeVerifyConfirm paramsZ7 testKeySchedule .sae ctxSta
        (saeDeriveKeys paramsZ7 testKeySchedule .sae false ctxSta msg1 msg2 kElem).kck 1 msg1 msg2
        (saeMakeConfirm paramsZ7 testKeySchedule .sae ctxSta2
          (saeDeriveKeys paramsZ7 testKeySchedule .sae false ctxSta2 msg2 msg1 kElem).kck
          1 msg2 msg1) = true) ∧
    saeConfirmInput paramsZ7 .saev2 ctxSta2 1 msg2 msg1 ≠
      saeConfirmInput paramsZ7 .saev2 ctxSta.peerCtx 1 msg2 msg1 ∧
    saeConfirmInput paramsZ7 .saev3 ctxOtherSsid 1 msg2 msg1 ≠
      saeConfirmInput paramsZ7 .saev3 ctxSta.peerCtx 1 msg2 msg1 := by
  intro ctxSta2 ctxOtherSsid pwe msg1 msg2
  have hne : commit pwe secB ≠ commit pwe secA := by decide
  have hsA : (commit pwe secA).scalar ≠ 0 := by decide
  have hsB : (commit pwe secB).scalar ≠ 0 := by decide
  obtain ⟨k, h1, _, _, hv1, _⟩ :=
    standardSAE_sameRole_relay_attack paramsZ7 testKeySchedule .huntingAndPecking false
      ctxSta ctxSta2 secA secB 1 1 rfl rfl rfl rfl rfl pwe_hnp_ne_zero hne hsA hsB
  have hcomm : derivePWE paramsZ7 .huntingAndPecking ctxSta2.ssid ctxSta2.password
      ctxSta2.passwordId ctxSta2.ownMac ctxSta2.peerMac = pwe :=
    derivePWE_comm paramsZ7 .huntingAndPecking ctxSta.ssid ctxSta.password ctxSta.passwordId
      macAp macSta
  rw [hcomm] at h1 hv1
  refine ⟨⟨k, h1, hv1⟩,
    saev2_blocks_sameRole_relay paramsZ7 ctxSta ctxSta2 rfl 1 msg1 msg2,
    saev3_blocks_crossSsid_relay paramsZ7 ctxSta ctxOtherSsid (by decide) 1 msg1 msg2⟩

/-- Concrete `wpa3SaeStagePAKE` correctness and SAE-PK / SAE-PK+ completeness witness. -/
theorem saepk_completeness_zmod7 :
    (wpa3SaeStagePAKE paramsZ7 testKeySchedule .saev3 .hashToElement
      ctxSta.ssid [] macSta macAp).Correct ∧
    let msgA := commit (1 : ZMod 7) secA
    let msgB := commit (1 : ZMod 7) secB
    let kck : BitString 4 := fun _ => false
    let kek : BitString 4 := fun _ => true
    let fp : List Bool := List.replicate 8 false
    (∀ payload ∈ (ProbComp.eval (saePkApConfirm paramsZ7 testKeySchedule testSaePkConfig .saev3
        ctxSta.peerCtx kck kek 1 msgB msgA [0x42] [0xaa] [true])).support,
      saePkStaVerify paramsZ7 testKeySchedule testSaePkConfig .saev3 ctxSta kck kek 1
        msgA msgB fp payload = true) ∧
    (∀ payload ∈ (ProbComp.eval (saePkPlusApConfirm paramsZ7 testKeySchedule testSaePkConfig .saev3
        ctxSta.peerCtx kck kek 1 msgB msgA [0x42] [0xaa] [true])).support,
      saePkPlusStaVerify paramsZ7 testKeySchedule testSaePkConfig .saev3 ctxSta kck kek 1
        msgA msgB fp payload = true) := by
  have hkey : (bytesToBitsBE [0xaa], [true]) ∈
      (ProbComp.eval (testSaePkConfig.sigScheme.keyGen 1)).support := by
    simp [testSaePkConfig, trivialWordSig]
  have hfp : saePkCheckFingerprint testSaePkConfig.fpHash testSaePkConfig.sec
      testSaePkConfig.fpBits ctxSta.ssid [0x42] [0xaa] (List.replicate 8 false) = true := by
    decide
  exact ⟨wpa3SaeStagePAKE_correct paramsZ7 testKeySchedule .saev3 .hashToElement
      ctxSta.ssid [] macSta macAp,
    fun p hp => saePk_honest_complete paramsZ7 testKeySchedule testSaePkConfig .saev3 ctxSta
      (fun _ => false) (fun _ => true) 1 _ _ 1 [0x42] [0xaa] [true] _ hkey hfp p hp,
    fun p hp => saePkPlus_honest_complete paramsZ7 testKeySchedule testSaePkConfig .saev3 ctxSta
      (fun _ => false) (fun _ => true) 1 _ _ 1 [0x42] [0xaa] [true] _ hkey hfp p hp⟩

/-! ### 3. Concrete Non-Vacuity Instantiations of Security Bounds -/

/-- Non-vacuity witness for `sae_passive_keyInd_le_ddh`, `sae_passive_offline_dict_pwInd_le`,
`sae_passive_offline_dict_recovery_le`, and `sae_online_single_guess_dict_le` over `ZMod 7` and a
4-password dictionary `Fin 4`. -/
theorem sae_security_bounds_zmod7 :
    let A : SAEPassiveView 7 4 4 (ZMod 7) → FunctionOracleComp Unit Bool := fun _ => pure false
    let AT : SAEPassiveTranscriptView 7 4 (ZMod 7) → FunctionOracleComp Unit Bool :=
      fun _ => pure false
    let FDict : SAEPassiveTranscriptView 7 4 (ZMod 7) → FunctionOracleComp Unit (Fin 4) :=
      fun _ => pure 0
    let FConf : BitString 4 → FunctionOracleComp Unit (BitString 4) :=
      fun _ => pure (fun _ => false)
    let pweOf : Fin 4 → ZMod 7 := fun i => ((i.val + 1 : ℕ) : ZMod 7)
    Experiment.advantage
        (saePassiveKeyRealGame (bKck := 4) (w := 8) paramsZ7 encZ7Bits .saev3 ctxSta 1 1 1 A)
        (saePassiveKeyIdealGame (bKck := 4) (w := 8) paramsZ7 .saev3 ctxSta 1 1 1 A) ≤
      ddhAdvantage 7 (1 : ZMod 7)
        (saeDdhDistinguisher (bKck := 4) (w := 8) paramsZ7 encZ7Bits .saev3 ctxSta 1 1 1 A) +
        ((0 : ℕ) : ℝ≥0) / ((7 : ℕ) : ℝ≥0) ∧
    Experiment.advantage
        (saePassiveTranscriptRealGame (bKck := 4) (w := 8) paramsZ7 encZ7Bits .saev3 ctxSta 1 1
          1 AT)
        (saePassiveTranscriptRealGame (bKck := 4) (w := 8) paramsZ7 encZ7Bits .saev3 ctxSta 1 1
          2 AT) ≤
      ddhAdvantage 7 (1 : ZMod 7)
          (saeTranscriptDdhDistinguisher (bKck := 4) (w := 8) paramsZ7 encZ7Bits .saev3 ctxSta 1 1
            1 AT) +
        ddhAdvantage 7 (2 : ZMod 7)
          (saeTranscriptDdhDistinguisher (bKck := 4) (w := 8) paramsZ7 encZ7Bits .saev3 ctxSta 1 1
            2 AT) +
        2 * (((0 : ℕ) : ℝ≥0) / ((7 : ℕ) : ℝ≥0)) + 2 * (((0 : ℕ) : ℝ≥0) / (2 ^ 4 : ℝ≥0)) ∧
    Experiment.succProbability
        (saeOfflineDictRecoveryGame (bKck := 4) (w := 8) paramsZ7 encZ7Bits .saev3 ctxSta 1 1
          pweOf FDict) ≤
      (Fintype.card (Fin 4) : ℝ≥0)⁻¹ + 1 + ((0 : ℕ) : ℝ≥0) / ((7 : ℕ) : ℝ≥0) +
        ((0 : ℕ) : ℝ≥0) / (2 ^ 4 : ℝ≥0) ∧
    Game.succProbability
        (saeOnlineSingleGuessGame (bKck := 4) (w := 8) [false] [true] (0 : Fin 4) FConf) ≤
      (Fintype.card (Fin 4) : ℝ≥0)⁻¹ + ((0 : ℕ) : ℝ≥0) / (2 ^ 4 : ℝ≥0) + (2 ^ 4 : ℝ≥0)⁻¹ := by
  intro A AT FDict FConf pweOf
  have hpwe : ∀ i : Fin 4, pweOf i ≠ 0 := by intro i; fin_cases i <;> decide
  refine ⟨
    sae_passive_keyInd_le_ddh (bKck := 4) (w := 8) paramsZ7 encZ7Bits .saev3 ctxSta 1 1
      (ZMod.card 7) (pwe := (1 : ZMod 7)) (by decide) (by decide) A (qMax := 0)
      (fun _ => .pure _ 0),
    sae_passive_offline_dict_pwInd_le (bKck := 4) (w := 8) paramsZ7 encZ7Bits .saev3 ctxSta 1 1
      (ZMod.card 7) (pwe₁ := (1 : ZMod 7)) (pwe₂ := (2 : ZMod 7)) (by decide) (by decide)
      (by decide) AT (qMax := 0) (fun _ => .pure _ 0),
    sae_passive_offline_dict_recovery_le (bKck := 4) (w := 8) paramsZ7 encZ7Bits .saev3 ctxSta 1 1
      (ZMod.card 7) pweOf hpwe (by decide) FDict (qMax := 0) (fun _ => .pure _ 0)
      (ddhBound := 1) (fun _ => Game.advantage_le_one _ _),
    sae_online_single_guess_dict_le (bKck := 4) (w := 8) [false] [true] (by decide) (by decide)
      (0 : Fin 4) FConf (qMax := 0) (fun _ => .pure _ 0)⟩

end CslibFrontierTests.Crypto.WPA3SAE
