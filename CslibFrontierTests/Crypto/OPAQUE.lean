/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.PAKE.OPAQUE
import CslibFrontier.Init
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime

/-!
# RFC 9807 OPAQUE aPAKE, Security, Attack Witness, and UC `fapake` Bridge Tests

Concrete non-vacuity witnesses and checked attack tests over the prime-order group `ZMod 7`
(`g = 1`) covering every layer of `CslibFrontier.Crypto.Protocols.PAKE.OPAQUE`:

1. **Salted authenticated envelope (`Envelope.lean`):** exact round-trip recovery and tampering
   rejection on `serverPk`, `authTag`, `envelopeNonce`, `serverIdentity`, `clientIdentity`, and
   `randomizedPwd`.
2. **RFC 9497 OPRF + OPAQUE-3DH registration and login (`Protocol.lean`):** concrete honest
   registration, end-to-end session-key and export-key agreement, wrong-password explicit abort,
   forged-`clientMac` rejection in `serverFinish`, and `offlineVerifyRecord` correctness.
3. **Pre-compromise and post-compromise security (`Security.lean`):** concrete `KE1` password
   hiding, multi-user `cross_user_compromise_isolation` on `ZMod 7`, and a non-trivial
   post-compromise offline dictionary bound (`≤ 1 / 4`).
4. **Checked attack witnesses (`Attacks.lean`):** non-salted pre-computation `0`-query recovery
   (`= 1`) and distinguishing advantage (`= 1`), plus unauthenticated server-substitution MITM
   impersonation (`= 1`) contrasted with authenticated RFC 9807 rejection (`none`, advantage gap
   `= 1`).
5. **UC `fapake` bridge (`UCBridge.lean`):** concrete `oprfH1 pw = 0` registration rejection,
   real-key honest registered agreement paired with `fapake`'s matching-key output shape,
   wrong-password abort matching `fapake`, tampered-`KE2` abort (feeding the exact MITM message
   from section 4), cross-user compromise isolation, and write-once single-online-attempt
   terminalization (`opaqueUC_deliverKE2_writeOnce` and `opaqueUC_deliverKE3_writeOnce`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.OPAQUE

open Cslib
open Cslib.Crypto
open Cslib.Crypto.Protocols.OPRF
open Cslib.Crypto.Protocols.PAKE.OPAQUE
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.PAKE
open Cslib.Crypto.Protocols.UC.APAKE
open Cslib.Probability
open scoped ENNReal

private local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

private abbrev Mask7 := Fin 7 → ZMod 7
private abbrev Tag7 := Fin 5 → ZMod 7

private def unitOfZMod7 (x : ZMod 7) : (ZMod 7)ˣ :=
  if hx : x = 0 then 1 else Units.mk0 x hx

private def unit3 : (ZMod 7)ˣ := ⟨3, 5, by decide, by decide⟩
private def unit5 : (ZMod 7)ˣ := ⟨5, 3, by decide, by decide⟩
private def unit2 : (ZMod 7)ˣ := ⟨2, 4, by decide, by decide⟩
private def unit4 : (ZMod 7)ˣ := ⟨4, 2, by decide, by decide⟩
private def unit6 : (ZMod 7)ˣ := ⟨6, 6, by decide, by decide⟩

private def ep7 : EnvelopeParams 7 (ZMod 7) (ZMod 7) (ZMod 7) Tag7 (ZMod 7) where
  generator := 1
  encodePk := id
  deriveAuthKey rpwd n := rpwd + n
  deriveExportKey rpwd n := 2 * rpwd + n
  deriveMaskingKey rpwd := 3 * rpwd
  deriveClientSk rpwd _ := unitOfZMod7 rpwd
  mac ak n c := ![ak, n, c.serverPublicKey, c.serverIdentity, c.clientIdentity]

private theorem ep7_mac_injective :
    Function.Injective fun inp : EnvelopeMacInput (ZMod 7) (ZMod 7) (ZMod 7) (ZMod 7) =>
      ep7.mac inp.authKey inp.envelopeNonce inp.credentials := by
  intro a b h
  have h0 : a.authKey = b.authKey := congrFun h 0
  have h1 : a.envelopeNonce = b.envelopeNonce := congrFun h 1
  have h2 : a.credentials.serverPublicKey = b.credentials.serverPublicKey := congrFun h 2
  have h3 : a.credentials.serverIdentity = b.credentials.serverIdentity := congrFun h 3
  have h4 : a.credentials.clientIdentity = b.credentials.clientIdentity := congrFun h 4
  cases a with
  | mk ak₁ n₁ c₁ =>
    cases b with
    | mk ak₂ n₂ c₂ =>
      cases c₁
      cases c₂
      simp only at h0 h1 h2 h3 h4
      subst h0
      subst h1
      subst h2
      subst h3
      subst h4
      rfl

private theorem ep7_mac_creds_injective (ak n : ZMod 7) :
    Function.Injective (ep7.mac ak n) := by
  intro c₁ c₂ h
  have h2 : c₁.serverPublicKey = c₂.serverPublicKey := congrFun h 2
  have h3 : c₁.serverIdentity = c₂.serverIdentity := congrFun h 3
  have h4 : c₁.clientIdentity = c₂.clientIdentity := congrFun h 4
  cases c₁
  cases c₂
  simp only at h2 h3 h4
  subst h2
  subst h3
  subst h4
  rfl

private def encodeMasked7 (pk : ZMod 7) (env : Envelope (ZMod 7) Tag7) : Mask7 :=
  ![pk, env.envelopeNonce, env.authTag 0, env.authTag 1, env.authTag 2, env.authTag 3,
    env.authTag 4]

private def decodeMasked7 (m : Mask7) : Option (ZMod 7 × Envelope (ZMod 7) Tag7) :=
  some (m 0, { envelopeNonce := m 1, authTag := ![m 2, m 3, m 4, m 5, m 6] })

private theorem decodeMasked7_encodeMasked7 (pk : ZMod 7) (env : Envelope (ZMod 7) Tag7) :
    decodeMasked7 (encodeMasked7 pk env) = some (pk, env) := by
  rcases env with ⟨n, t⟩
  simp only [decodeMasked7, encodeMasked7, Option.some.injEq, Prod.mk.injEq, Envelope.mk.injEq]
  refine ⟨rfl, rfl, ?_⟩
  ext i
  fin_cases i <;> rfl

/-- Standalone RFC 9807 `OPAQUEParams` over `G = ZMod 7` with passwords in `ZMod 7`. -/
private def params7 :
    OPAQUEParams 7 (ZMod 7) (ZMod 7) (ZMod 7) (ZMod 7) Mask7 (ZMod 7) Tag7 (ZMod 7) where
  envelope := ep7
  oprfH1 := id
  oprfH2 _ u := u
  stretch := id
  extractRandomizedPwd x _ := x
  deriveOprfKey seed cid := if seed + cid = 0 then 1 else seed + cid
  deriveMaskingPad mk mn := ![mk + mn, mk + 2 * mn, mk, mn, mk - mn, 2 * mk, 2 * mn]
  encodeMasked := encodeMasked7
  decodeMasked := decodeMasked7
  decodeMasked_encodeMasked := decodeMasked7_encodeMasked7
  context := 0
  deriveKeys dh1 dh2 dh3 _ := { km2 := dh3, km3 := dh2, sessionKey := dh1 + dh2 + dh3 }
  serverMacFn k _ := ![k, 0, 0, 0, 0]
  clientMacFn k _ _ := ![k, 1, 0, 0, 0]

private def setup7 : ServerSetup 7 (ZMod 7) where
  serverPrivateKey := unit3
  oprfSeed := 2

/-! ### 1. Salted authenticated envelope round-trip and tampering witnesses -/

/-- Exact round-trip recovery of `createEnvelope` on `ZMod 7`. -/
private example :
    let out := createEnvelope ep7 (4 : ZMod 7) (3 : ZMod 7) (some 1) (some 2) (5 : ZMod 7)
    recoverEnvelope ep7 (4 : ZMod 7) (3 : ZMod 7) out.envelope (some 1) (some 2) =
      some {
        clientPrivateKey := unit4
        cleartextCredentials := createCleartextCredentials id 3 4 (some 1) (some 2)
        exportKey := (6 : ZMod 7)
      } := by
  simp only [recoverEnvelope_createEnvelope]
  have hsk : ep7.deriveClientSk (4 : ZMod 7) (5 : ZMod 7) = unit4 := by
    apply Units.ext
    decide
  simp only [Option.some.injEq, EnvelopeRecovery.mk.injEq, hsk, true_and]
  refine ⟨?_, by decide⟩
  have hpk : unit4 • ep7.generator = (4 : ZMod 7) := by decide
  rw [hpk]
  rfl

/-- Tampering with `serverPk`, `authTag`, `envelopeNonce`, `serverIdentity`, `clientIdentity`, or
`randomizedPwd` causes `recoverEnvelope` to abort with `none`. -/
private example :
    let out := createEnvelope ep7 (4 : ZMod 7) (3 : ZMod 7) (some 1) (some 2) (5 : ZMod 7)
    recoverEnvelope ep7 (4 : ZMod 7) (5 : ZMod 7) out.envelope (some 1) (some 2) = none ∧
    recoverEnvelope ep7 (4 : ZMod 7) (3 : ZMod 7)
      { out.envelope with authTag := ![0, 0, 0, 0, 0] } (some 1) (some 2) = none ∧
    recoverEnvelope ep7 (4 : ZMod 7) (3 : ZMod 7)
      { out.envelope with envelopeNonce := (6 : ZMod 7) } (some 1) (some 2) = none ∧
    recoverEnvelope ep7 (4 : ZMod 7) (3 : ZMod 7) out.envelope (some 6) (some 2) = none ∧
    recoverEnvelope ep7 (4 : ZMod 7) (3 : ZMod 7) out.envelope (some 1) (some 6) = none ∧
    recoverEnvelope ep7 (5 : ZMod 7) (3 : ZMod 7) out.envelope (some 1) (some 2) = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact recoverEnvelope_tampered_serverPk_eq_none ep7 4 3 5 (some 1) (some 2) 5
      (by decide) (ep7_mac_creds_injective _ _)
  · refine recoverEnvelope_tampered_authTag_eq_none ep7 4 3 (some 1) (some 2) 5
      (tag' := ![0, 0, 0, 0, 0]) (fun h => ?_)
    have h0 : (0 : ZMod 7) = 4 + 5 := by
      simpa [ep7, expectedEnvelopeTag, createEnvelope] using congrFun h 0
    exact absurd h0 (by decide)
  · exact recoverEnvelope_tampered_nonce_eq_none ep7 4 3 (some 1) (some 2) 5 6
      (by decide) ep7_mac_injective
  · exact recoverEnvelope_tampered_serverId_eq_none ep7 4 3 (some 1) (some 6) (some 2) 5
      (by decide) (ep7_mac_creds_injective _ _)
  · exact recoverEnvelope_tampered_clientId_eq_none ep7 4 3 (some 1) (some 2) (some 6) 5
      (by decide) (ep7_mac_creds_injective _ _)
  · exact recoverEnvelope_wrong_randomizedPwd_eq_none ep7 4 5 3 (some 1) (some 2) 5
      (by decide) ep7_mac_injective

/-! ### 2. RFC 9497 OPRF + OPAQUE-3DH registration, key agreement, and wrong-password abort -/

/-- Honest registration consumes RFC 9497 `OPRF` and matches `idealRegistrationOutput`. -/
private example :
    (do
      let req ← createRegistrationRequest params7 (2 : ZMod 7) unit5
      let resp ← createRegistrationResponse params7 req (setup7.serverPublicKey 1)
        (1 : ZMod 7) setup7.oprfSeed
      finalizeRegistrationRequest params7 (2 : ZMod 7) unit5 resp (some 1) (some 2) (4 : ZMod 7)) =
      some (idealRegistrationOutput params7 (3 : ZMod 7) (2 : ZMod 7) (3 : ZMod 7)
        (some 1) (some 2) (4 : ZMod 7)) := by
  exact finalizeRegistration_eq_some params7 2 unit5 (setup7.serverPublicKey 1) 1 setup7.oprfSeed
    (some 1) (some 2) 4 (by decide) (by decide) (by decide)

/-- End-to-end honest OPAQUE-3DH run yields matching `sessionKey` and `exportKey`, and
`serverFinish` rejects a forged `clientMac`. -/
private example :
    ∃ (regOut : RegistrationOutput (ZMod 7) (ZMod 7) (ZMod 7) Tag7)
      (ke1Res : KE1Result 7 (ZMod 7) (ZMod 7) (ZMod 7))
      (ke2Res : KE2Result (ZMod 7) (ZMod 7) Mask7 (ZMod 7) Tag7)
      (clientOut : ClientFinishOutput (ZMod 7) Tag7),
      generateKE1 params7 2 unit5 1 unit2 = some ke1Res ∧
      generateKE2 params7 (some 1) setup7.serverPrivateKey regOut.record 1 setup7.oprfSeed
        ke1Res.ke1 (some 2) 2 3 unit4 = some ke2Res ∧
      generateKE3 params7 ke1Res.state (some 2) (some 1) ke2Res.ke2 = some clientOut ∧
      serverFinish ke2Res.state clientOut.ke3 = some clientOut.sessionKey ∧
      serverFinish ke2Res.state ⟨![0, 0, 0, 0, 0]⟩ = none ∧
      clientOut.exportKey = regOut.exportKey := by
  obtain ⟨regOut, ke1Res, ke2Res, clientOut, _, hke1, hke2, hke3, hfin, hexp⟩ :=
    opaque_honest_key_agreement params7 setup7 2 1 (some 1) (some 2)
      unit5 unit5 unit2 unit4 4 2 1 3 (by decide) (by decide) (by decide)
  refine ⟨regOut, ke1Res, ke2Res, clientOut, hke1, hke2, hke3, hfin, ?_, hexp⟩
  rw [serverFinish_eq_none_iff]
  intro hmac
  simp only [generateKE2] at hke2
  split_ifs at hke2
  obtain ⟨_, _, hres⟩ := Option.map_eq_some_iff.mp hke2
  have h1 : (0 : ZMod 7) = 1 := by
    simpa [← hres, params7] using congrFun hmac 1
  exact absurd h1 (by decide)

/-- Wrong-password login (`pwClient = 3 ≠ 2`) explicitly aborts inside `generateKE3`. -/
private example :
    let regOut := idealRegistrationOutput params7 (params7.deriveOprfKey setup7.oprfSeed 1) 2
      (setup7.serverPublicKey 1) (some 1) (some 2) 4
    ∀ (ke1Res : KE1Result 7 (ZMod 7) (ZMod 7) (ZMod 7))
      (ke2Res : KE2Result (ZMod 7) (ZMod 7) Mask7 (ZMod 7) Tag7),
      generateKE1 params7 3 unit5 1 unit2 = some ke1Res →
      generateKE2 params7 (some 1) setup7.serverPrivateKey regOut.record 1 setup7.oprfSeed
        ke1Res.ke1 (some 2) 2 3 unit4 = some ke2Res →
      generateKE3 params7 ke1Res.state (some 2) (some 1) ke2Res.ke2 = none :=
  generateKE3_wrong_password_aborts params7 setup7 2 3 1 (some 1) (some 2) 4 2 1 3
    unit5 unit2 unit4
    (fun n' => by
      dsimp only [params7, ep7]
      clear n'
      decide)
    (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ h heq => h (congrFun heq 0))

/-- `offlineVerifyRecord` accepts the registered password `2` and rejects wrong password `3`. -/
private example :
    let regOut := idealRegistrationOutput params7 (3 : ZMod 7) (2 : ZMod 7) (3 : ZMod 7)
      (some 1) (some 2) (4 : ZMod 7)
    offlineVerifyRecord params7 3 3 regOut.record (some 1) (some 2) 2 = true ∧
    offlineVerifyRecord params7 3 3 regOut.record (some 1) (some 2) 3 = false := by
  refine ⟨offlineVerifyRecord_honest_eq_true params7 3 2 3 (some 1) (some 2) 4 (by decide), ?_⟩
  cases h : offlineVerifyRecord params7 3 3
      (idealRegistrationOutput params7 3 2 3 (some 1) (some 2) 4).record (some 1) (some 2) 3 with
  | false => rfl
  | true =>
    have hiff := (offlineVerifyRecord_eq_true_iff params7 3 2 3 3 (some 1) (some 2) 4 (by decide)
      ep7_mac_injective (by
        intro _ h0
        have heq : (3 : ZMod 7) = 2 ∨ (3 : ZMod 7) = 0 := by
          simpa [params7, ep7, OPAQUEParams.deriveRandomizedPwd] using h0
        exact absurd heq (by decide))).mp h
    exact absurd hiff (by decide)

/-! ### 3. Pre-compromise password hiding, cross-user isolation, and offline dictionary bound -/

/-- `KE1` distributions for distinct passwords `2` and `3` are identically distributed. -/
private example :
    ke1Law params7 (2 : ZMod 7) = ke1Law params7 (3 : ZMod 7) :=
  ke1Law_distrib_eq_of_ne_zero params7 (fun y => ⟨y, by simp [params7, ep7]⟩)
    (by decide) (by decide)

/-- Multi-user cross-user compromise isolation on `ZMod 7`: compromising `{0, 2}` leaves user
`1 ∉ {0, 2}`'s `(oprfKey, envNonce)` and derived `RegistrationRecord` independent and fresh. -/
private example :
    let S : Finset (ZMod 7) := {0, 2}
    let viewFn : ({u : ZMod 7 // u ∈ S} → UserSecrets 7 (ZMod 7)) →
        List (ZMod 7 × UserSecrets 7 (ZMod 7)) := fun g =>
      [(0, g ⟨0, by simp [S]⟩), (2, g ⟨2, by simp [S]⟩)]
    (PMF.uniformOfFintype (ZMod 7 → UserSecrets 7 (ZMod 7))).map (fun f =>
        let s₂ := f 1
        let reg₂ := idealRegistrationOutput params7 (s₂.oprfKey : ZMod 7) (2 : ZMod 7) (3 : ZMod 7)
          (some 1) (some 2) s₂.envNonce
        (viewFn (fun u => f u.val), s₂, reg₂.record)) =
      ((PMF.uniformOfFintype ({u : ZMod 7 // u ∈ S} → UserSecrets 7 (ZMod 7))).map
          viewFn).bind fun view =>
        (PMF.uniformOfFintype (UserSecrets 7 (ZMod 7))).map fun s₂ =>
          let reg₂ := idealRegistrationOutput params7 (s₂.oprfKey : ZMod 7) (2 : ZMod 7)
            (3 : ZMod 7) (some 1) (some 2) s₂.envNonce
          (view, s₂, reg₂.record) := by
  intro S viewFn
  have hnotmem : (1 : ZMod 7) ∉ S := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
    decide
  exact cross_user_compromise_isolation params7 (3 : ZMod 7) (some 1) (fun _ => some 2) (fun _ => 2)
    S hnotmem viewFn

/-- Non-trivial post-compromise offline dictionary bound on a 4-password dictionary `D`: any
1-query adaptive offline adversary hits `pw` with probability `≤ 1 / 4 < 1`. -/
private example (A : ProbOracleComp (offlineSpec (ZMod 7)) PUnit) (hQ : A.IsQueryBounded 1) :
    let D : Finset (ZMod 7) := {1, 2, 3, 4}
    have hD : D.Nonempty := ⟨1, by simp [D]⟩
    ((PMF.uniformOfFinset D hD).bind fun pw =>
      let regOut := idealRegistrationOutput params7 (3 : ZMod 7) pw (3 : ZMod 7)
        (some 1) (some 2) (4 : ZMod 7)
      (ProbOracleComp.runWith
        (offlineOracle (offlineVerifyRecord params7 3 3 regOut.record (some 1) (some 2)))
        A false).map Prod.snd) true ≤ (1 : ℝ≥0∞) / 4 := by
  intro D hD
  have hcard : (D.card : ℝ≥0∞) = 4 := by
    have hc : D.card = 4 := by decide
    simp [hc]
  have hle := opaque_postCompromise_offline_dictionary_bound params7 (3 : ZMod 7) (3 : ZMod 7)
    (some 1) (some 2) (4 : ZMod 7) D hD
    (fun pw hpw => by
      simp only [D, Finset.mem_insert, Finset.mem_singleton] at hpw
      rcases hpw with rfl | rfl | rfl | rfl <;> decide)
    ep7_mac_injective
    (fun pw _ g hne heq => by
      simp only [params7, ep7, OPAQUEParams.deriveRandomizedPwd, id_eq, smul_eq_mul] at heq
      exact hne (mul_left_cancel₀ (show (3 : ZMod 7) ≠ 0 by decide) (add_right_cancel heq)))
    A hQ
  simpa [hcard] using hle

/-! ### 4. Checked non-salted pre-computation (`= 1`) and unauthenticated MITM (`= 1`) breaks -/

/-- Non-salted pre-computation break: `0` post-compromise oracle queries, exact recovery
probability `1`, and exact distinguishing `Game.advantage = 1`. -/
private example :
    let D : Finset (ZMod 7) := {1, 2, 3, 4}
    let dict : List (ZMod 7) := [1, 2, 3, 4]
    have hD : D.Nonempty := ⟨1, by simp [D]⟩
    let table := buildPrecompTable params7 (3 : ZMod 7) (3 : ZMod 7) (some 1) (some 2) 4 [1, 2]
    let fullTable := buildPrecompTable params7 (3 : ZMod 7) (3 : ZMod 7) (some 1) (some 2) 4 dict
    (precompRecoverOracle fullTable
        (unsaltedEnvelope params7 3 3 (some 1) (some 2) 4 2)).IsQueryBounded 0 ∧
      Game.succProbability
        (unsaltedRecoveryGame params7 3 3 (some 1) (some 2) 4 D hD dict) = 1 ∧
      Game.advantage
        (unsaltedDistGame params7 3 3 (some 1) (some 2) 4 table 1 1)
        (unsaltedDistGame params7 3 3 (some 1) (some 2) 4 table 1 2) = 1 := by
  intro D dict hD table fullTable
  refine ⟨precompRecoverOracle_isQueryBounded_zero fullTable _, ?_, ?_⟩
  · refine unsalted_precomputation_recovery_eq_one params7 3 3 (some 1) (some 2) 4 D hD dict
      (fun pw hpw => by
        simp only [D, Finset.mem_insert, Finset.mem_singleton] at hpw
        rcases hpw with rfl | rfl | rfl | rfl <;> decide)
      (fun pw _ pw' _ htag => ?_)
    have h0 : (3 : ZMod 7) * pw' + 4 = (3 : ZMod 7) * pw + 4 := by
      simpa [unsaltedEnvelope, idealRegistrationOutput, params7, ep7,
        OPAQUEParams.deriveRandomizedPwd] using congrFun htag 0
    exact mul_left_cancel₀ (show (3 : ZMod 7) ≠ 0 by decide) (add_right_cancel h0)
  · refine unsalted_precomputation_distinguishing_adv_eq_one params7 3 3 (some 1) (some 2) 4
      (fun h => ?_)
    have h0 : (3 : ZMod 7) = 3 * 2 := by
      simpa [unsaltedEnvelope, idealRegistrationOutput, params7, ep7,
        OPAQUEParams.deriveRandomizedPwd] using congrFun h 0
    exact absurd h0 (by decide)

/-- Active server-substitution MITM (`advSk = 5 ≠ 3 = serverPrivateKey`): unauthenticated OPAQUE
accepts the attacker's session key with probability `1`, whereas authenticated RFC 9807 OPAQUE
rejects the exact same tampered `KE2` with `none` (`Game.advantage = 1` separation). -/
private example :
    let regOut := idealRegistrationOutput params7 (params7.deriveOprfKey setup7.oprfSeed 1) 2
      (setup7.serverPublicKey 1) (some 1) (some 2) 4
    ∀ (ke1Res : KE1Result 7 (ZMod 7) (ZMod 7) (ZMod 7))
      (ke2Res : KE2Result (ZMod 7) (ZMod 7) Mask7 (ZMod 7) Tag7),
      generateKE1 params7 2 unit5 1 unit2 = some ke1Res →
      generateKE2 params7 (some 1) setup7.serverPrivateKey regOut.record 1 setup7.oprfSeed
        ke1Res.ke1 (some 2) 2 3 unit4 = some ke2Res →
      let mitm := mitmSubstituteServerKE2 params7 (some 1) (some 2) regOut.record ke1Res.ke1
        ke2Res.ke2.credentialResponse.evaluatedMessage unit5 unit6 5 6
      Game.succProbability (unauthenticatedMITMGame params7 ke1Res.state (some 2) (some 1) mitm) =
          1 ∧
        generateKE3 params7 ke1Res.state (some 2) (some 1) mitm.tamperedKE2 = none ∧
        Game.advantage
          (unauthenticatedMITMGame params7 ke1Res.state (some 2) (some 1) mitm)
          (authenticatedMITMGame params7 ke1Res.state (some 2) (some 1) mitm) = 1 := by
  intro regOut ke1Res ke2Res h1 h2 mitm
  refine ⟨?_, ?_, ?_⟩
  · exact unauthenticated_opaque_mitm_impersonation_eq_one params7 setup7 2 1 (some 1) (some 2)
      4 2 1 3 5 6 unit5 unit2 unit4 unit5 unit6 ke1Res ke2Res h1 h2
  · exact authenticated_opaque_rejects_mitm params7 setup7 2 1 (some 1) (some 2)
      4 2 1 3 5 6 unit5 unit2 unit4 unit5 unit6 (by decide) (ep7_mac_creds_injective _ _)
      ke1Res ke2Res h1 h2
  · exact authenticated_vs_unauthenticated_mitm_gap_eq_one params7 setup7 2 1 (some 1) (some 2)
      4 2 1 3 5 6 unit5 unit2 unit4 unit5 unit6 (by decide) (ep7_mac_creds_injective _ _)
      ke1Res ke2Res h1 h2

/-! ### 5. Pull-based UC `opaqueUCProtocol` and `fapake` bridge witnesses -/

private def pwCode7 : List Bool → ZMod 7
  | [] => 0
  | [false, false] => 1
  | [false, true] => 2
  | [true, false] => 3
  | [true, true] => 4
  | _ => 5

private def paramsUC7 :
    OPAQUEParams 7 (ZMod 7) (List Bool) APAKEUserId (ZMod 7) Mask7 (ZMod 7) Tag7 (ZMod 7) where
  envelope := ep7
  oprfH1 := pwCode7
  oprfH2 _ u := u
  stretch := id
  extractRandomizedPwd x _ := x
  deriveOprfKey seed uid :=
    let c := seed + pwCode7 uid.raw
    if c = 0 then 1 else c
  deriveMaskingPad mk mn := ![mk + mn, mk + 2 * mn, mk, mn, mk - mn, 2 * mk, 2 * mn]
  encodeMasked := encodeMasked7
  decodeMasked := decodeMasked7
  decodeMasked_encodeMasked := decodeMasked7_encodeMasked7
  context := 0
  deriveKeys dh1 dh2 dh3 _ := { km2 := dh3, km3 := dh2, sessionKey := dh1 + dh2 + dh3 }
  serverMacFn k _ := ![k, 0, 0, 0, 0]
  clientMacFn k _ _ := ![k, 1, 0, 0, 0]

private def cfgUC7 : OPAQUEUCConfig 7 (ZMod 7) (ZMod 7) Mask7 (ZMod 7) Tag7 (ZMod 7) where
  params := paramsUC7
  setup := setup7
  serverId? := some 1
  clientIdOf _ := some 2
  regBlind _ := unit5
  regEnvNonce _ := 4
  loginBlind _ := unit5
  clientNonce _ := 1
  clientEphSk _ := unit2
  maskingNonce _ := 2
  serverNonce _ := 3
  serverEphSk _ := unit4

private def uidAlice : APAKEUserId := ⟨[false, false]⟩
private def uidBob : APAKEUserId := ⟨[false, true]⟩
private def sid0 : PAKESessionId := ⟨[false]⟩
private def pwGood : List Bool := [false, true]
private def pwBad : List Bool := [true, false]
private def ghostPwOf : APAKEUserId → List Bool := fun _ => pwGood

/-- Invalid registration (`oprfH1 [] = 0`) is rejected cleanly without storing a broken record. -/
private example :
    let s₀ : OPAQUEUCState 7 (ZMod 7) (ZMod 7) Mask7 (ZMod 7) Tag7 :=
      { secParam := 1, serverCorrupt := false, clientCorrupt := false }
    opaqueUCOnInput cfgUC7 0 (.storePwdFile uidAlice []) s₀ = (none, s₀) :=
  opaqueUCOnInput_storePwdFile_reject_of_oprfH1_zero cfgUC7 0 uidAlice [] _ rfl

/-- Honest `opaqueUCProtocol` registration and 3-message OPAQUE-3DH exchange delivers the actual
cryptographically derived 3DH session key on both server and client, paired with `fapake`'s
matching-key output shape for arbitrary `sampleKey`. -/
private example (sampleKey : ℕ → ProbComp (ZMod 7)) :
    let s₀ : OPAQUEUCState 7 (ZMod 7) (ZMod 7) Mask7 (ZMod 7) Tag7 :=
      { secParam := 1, serverCorrupt := false, clientCorrupt := false }
    let s₁ := (opaqueUCOnInput cfgUC7 0 (.storePwdFile uidAlice pwGood) s₀).2
    let s₂ := (opaqueUCOnInput cfgUC7 0 (.serverSession sid0 uidAlice) s₁).2
    let s₃ := (opaqueUCOnInput cfgUC7 1 (.clientSession sid0 uidAlice pwGood) s₂).2
    let s₄ := (opaqueUCOnNet cfgUC7 (.deliverKE1 sid0 none) s₃).2
    let s₅ := (opaqueUCOnNet cfgUC7 (.deliverKE2 sid0 none) s₄).2
    let s₆ := (opaqueUCOnNet cfgUC7 (.deliverKE3 sid0 none) s₅).2
    ∃ (clientOut : ClientFinishOutput (ZMod 7) Tag7),
      (opaqueUCOnInput cfgUC7 0 (.poll sid0) s₆).1 = some (.key clientOut.sessionKey) ∧
      (opaqueUCOnInput cfgUC7 1 (.poll sid0) s₆).1 = some (.key clientOut.sessionKey) ∧
      (do
        let (_, f₁) ← fapakeOnBackdoor sampleKey (.newKey sid0 0 none) (s₃.toAPAKEState ghostPwOf)
        let (_, f₂) ← fapakeOnBackdoor sampleKey (.newKey sid0 1 none) f₁
        return ((fapakeOnInput 0 (.poll sid0) f₂).1,
          (fapakeOnInput 1 (.poll sid0) f₂).1)).eval =
        (do
          let k ← sampleKey 1
          return (some (APAKEOutput.key k), some (APAKEOutput.key k))).eval := by
  obtain ⟨_, _, _, clientOut, _, _, _, _, _, _, hp0, hp1, hf⟩ :=
    opaqueUC_honest_key_agreement cfgUC7 1 uidAlice sid0 pwGood ghostPwOf rfl sampleKey none none
      (by decide) (by decide) (by decide)
  exact ⟨clientOut, hp0, hp1, hf⟩

/-- Wrong-password login (`pwBad ≠ pwGood`) in `opaqueUCProtocol` deterministically delivers
`(some .abort, some .abort)`, matching `fapake_honest_mismatch_aborts` for arbitrary `sampleKey`. -/
private example (sampleKey : ℕ → ProbComp (ZMod 7)) :
    let s₀ : OPAQUEUCState 7 (ZMod 7) (ZMod 7) Mask7 (ZMod 7) Tag7 :=
      { secParam := 1, serverCorrupt := false, clientCorrupt := false }
    let s₁ := (opaqueUCOnInput cfgUC7 0 (.storePwdFile uidAlice pwGood) s₀).2
    let s₂ := (opaqueUCOnInput cfgUC7 0 (.serverSession sid0 uidAlice) s₁).2
    let s₃ := (opaqueUCOnInput cfgUC7 1 (.clientSession sid0 uidAlice pwBad) s₂).2
    let s₄ := (opaqueUCOnNet cfgUC7 (.deliverKE1 sid0 none) s₃).2
    let s₅ := (opaqueUCOnNet cfgUC7 (.deliverKE2 sid0 none) s₄).2
    let s₆ := (opaqueUCOnNet cfgUC7 (.deliverKE3 sid0 none) s₅).2
    ((opaqueUCOnInput cfgUC7 0 (.poll sid0) s₆).1, (opaqueUCOnInput cfgUC7 1 (.poll sid0) s₆).1) =
      (some .abort, some .abort) ∧
    PMF.pure
      ((opaqueUCOnInput cfgUC7 0 (.poll sid0) s₆).1, (opaqueUCOnInput cfgUC7 1 (.poll sid0) s₆).1) =
    (do
      let (_, f₁) ← fapakeOnBackdoor sampleKey (.newKey sid0 0 none) (s₃.toAPAKEState ghostPwOf)
      let (_, f₂) ← fapakeOnBackdoor sampleKey (.newKey sid0 1 none) f₁
      return ((fapakeOnInput 0 (.poll sid0) f₂).1,
        (fapakeOnInput 1 (.poll sid0) f₂).1)).eval :=
  opaqueUC_mismatch_aborts_matches_fapake cfgUC7 1 uidAlice sid0 pwGood pwBad ghostPwOf rfl
    sampleKey none none (by decide) (by decide) (by decide) (by decide)
    (fun n' => by
      dsimp only [cfgUC7, paramsUC7, ep7]
      clear n'
      decide)
    (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ h heq => h (congrFun heq 0))

/-- Delivering the MITM server-substituted `KE2` to an honest client in `opaqueUCProtocol` causes
`poll sid0` to return `some APAKEOutput.abort`. -/
private example :
    let regOut := idealRegistrationOutput paramsUC7
      (paramsUC7.deriveOprfKey setup7.oprfSeed uidAlice)
      pwGood (setup7.serverPublicKey 1) (some 1) (some 2) 4
    ∀ (ke1Res : KE1Result 7 (ZMod 7) (List Bool) (ZMod 7))
      (ke2Res : KE2Result (ZMod 7) (ZMod 7) Mask7 (ZMod 7) Tag7),
      generateKE1 paramsUC7 pwGood unit5 1 unit2 = some ke1Res →
      generateKE2 paramsUC7 (some 1) setup7.serverPrivateKey regOut.record uidAlice setup7.oprfSeed
        ke1Res.ke1 (some 2) 2 3 unit4 = some ke2Res →
      let mitm := mitmSubstituteServerKE2 paramsUC7 (some 1) (some 2) regOut.record ke1Res.ke1
        ke2Res.ke2.credentialResponse.evaluatedMessage unit5 unit6 5 6
      let s₀ : OPAQUEUCState 7 (ZMod 7) (ZMod 7) Mask7 (ZMod 7) Tag7 :=
        { secParam := 1, serverCorrupt := false, clientCorrupt := false }
      let s₁ := (opaqueUCOnInput cfgUC7 1 (.clientSession sid0 uidAlice pwGood) s₀).2
      (opaqueUCOnInput cfgUC7 1 (.poll sid0)
        (opaqueUCOnNet cfgUC7 (.deliverKE2 sid0 (some mitm.tamperedKE2)) s₁).2).1 =
      some APAKEOutput.abort := by
  intro regOut ke1Res ke2Res h1 h2 mitm s₀ s₁
  have hfail := authenticated_opaque_rejects_mitm paramsUC7 setup7 pwGood uidAlice
    (some 1) (some 2) 4 2 1 3 5 6 unit5 unit2 unit4 unit5 unit6
    (by decide) (ep7_mac_creds_injective _ _) ke1Res ke2Res h1 h2
  have hs₀S1 : s₀.getSession 1 sid0 = none := rfl
  exact opaqueUC_tampered_ke2_aborts cfgUC7 s₁ sid0
    { uid := uidAlice, password := some pwGood,
      clientState := some ke1Res.state, ke1 := some ke1Res.ke1 }
    ke1Res.state mitm.tamperedKE2
    (by simp [s₁, opaqueUCOnInput, OPAQUEUCState.isCorrupt, hs₀S1, s₀])
    (by
      simp only [s₁, opaqueUCOnInput, OPAQUEUCState.isCorrupt, hs₀S1, s₀, cfgUC7, h1,
        Option.map_some, OPAQUEUCState.getSession_setSession, show (1 : Fin 2) ≠ 0 by decide,
        ↓reduceIte, Bool.false_eq_true, and_self])
    rfl rfl hfail

/-- Cross-user compromise isolation (`uidAlice ≠ uidBob`) bridged to `fapake` on `cfgUC7`. -/
private example (sampleKey : ℕ → ProbComp (ZMod 7))
    (prog : OPAQUEUCProg (ZMod 7) (ZMod 7) Mask7 (ZMod 7) Tag7 PUnit)
    (hprog : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) (opaqueNoCompromiseInput uidBob))
      prog)
    (fprog : APAKEProg (ZMod 7) PUnit)
    (hfprog : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) (noCompromiseInput uidBob)) fprog)
    {s₂ : OPAQUEUCState 7 (ZMod 7) (ZMod 7) Mask7 (ZMod 7) Tag7}
    {f₂ : APAKEState (ZMod 7)} :
    let s₀ : OPAQUEUCState 7 (ZMod 7) (ZMod 7) Mask7 (ZMod 7) Tag7 :=
      { secParam := 1, serverCorrupt := false, clientCorrupt := false }
    ((), s₂) ∈ (Machine.closeEval
      ((corruptRouter ∅ (opaqueUCProtocol cfgUC7 1 ∅)).runFrom prog
        (opaqueUCOnInput cfgUC7 0 (.compromiseFile uidAlice) s₀).2)).support →
    ((), f₂) ∈ (Machine.closeEval
      ((corruptRouter ∅ ((fapake sampleKey).toProtocol 1 ∅)).runFrom fprog
        ((opaqueUCOnInput cfgUC7 0 (.compromiseFile uidAlice) s₀).2.toAPAKEState
          ghostPwOf))).support →
    opaqueUCOnNet cfgUC7 (.offlineCheck uidBob pwGood) s₂ = (.checkResult false, s₂) ∧
    fapakeOnBackdoor sampleKey (.offlineTestPwd uidBob pwGood) f₂ =
      pure (.testResult false, f₂) := by
  intro s₀ hx hfx
  have hne : uidAlice ≠ uidBob := fun h => by
    have hr := congrArg APAKEUserId.raw h
    simp [uidAlice, uidBob] at hr
  have hu : (s₀.toAPAKEState ghostPwOf).IsUncompromised uidBob := fun _ hf => by
    simp [s₀, OPAQUEUCState.toAPAKEState, APAKEState.getFile] at hf
  obtain ⟨_, _, _, hoff, hfoff, _⟩ := opaqueUC_compromise_isolation_matches_fapake cfgUC7 ghostPwOf
    sampleKey 1 ∅ hne prog hprog rfl hu hx fprog hfprog hfx pwGood sid0
  exact ⟨hoff, hfoff⟩

/-- Write-once single-online-attempt terminalization on client `deliverKE2`: once a client session
processes its first `deliverKE2`, every later `deliverKE2` across arbitrary routed runs is a
state-preserving no-op and `fapake` rejects further `testPwd`. -/
private example (sampleKey : ℕ → ProbComp (ZMod 7))
    (prog : OPAQUEUCProg (ZMod 7) (ZMod 7) Mask7 (ZMod 7) Tag7 PUnit)
    (ke2?₁ ke2?₂ : Option (KE2 (ZMod 7) (ZMod 7) Mask7 Tag7))
    {s₂ : OPAQUEUCState 7 (ZMod 7) (ZMod 7) Mask7 (ZMod 7) Tag7} :
    let s₀ : OPAQUEUCState 7 (ZMod 7) (ZMod 7) Mask7 (ZMod 7) Tag7 :=
      { secParam := 1, serverCorrupt := false, clientCorrupt := false }
    let s₁ := (opaqueUCOnInput cfgUC7 1 (.clientSession sid0 uidAlice pwGood) s₀).2
    ((), s₂) ∈ (Machine.closeEval
      ((corruptRouter ∅ (opaqueUCProtocol cfgUC7 1 ∅)).runFrom prog
        (opaqueUCOnNet cfgUC7 (.deliverKE2 sid0 ke2?₁) s₁).2)).support →
    (opaqueUCOnNet cfgUC7 (.deliverKE2 sid0 ke2?₂) s₂).2 = s₂ ∧
    fapakeOnBackdoor sampleKey (.testPwd sid0 1 pwBad) (s₂.toAPAKEState ghostPwOf) =
      pure (.testResult false, s₂.toAPAKEState ghostPwOf) := by
  intro s₀ s₁ hx
  have hs₀S1 : s₀.getSession 1 sid0 = none := rfl
  have hrec : s₁.getSession 1 sid0 = some {
      uid := uidAlice, password := some pwGood,
      clientState := (generateKE1 paramsUC7 pwGood unit5 1 unit2).map KE1Result.state,
      ke1 := (generateKE1 paramsUC7 pwGood unit5 1 unit2).map KE1Result.ke1 } := by
    simp [s₁, opaqueUCOnInput, OPAQUEUCState.isCorrupt, hs₀S1, s₀, cfgUC7]
  obtain ⟨_, _, _, _, hnoop, htest, _⟩ := opaqueUC_deliverKE2_writeOnce cfgUC7 ghostPwOf sampleKey
    1 ∅ prog sid0 hrec ke2?₁ ke2?₂ hx pwBad none
  exact ⟨hnoop, htest⟩

/-- Write-once single-online-attempt terminalization on server `deliverKE3`: once a server session
processes its first `deliverKE3`, every later `deliverKE1` and `deliverKE3` across arbitrary routed
runs is a state-preserving no-op and `fapake` rejects further `testPwd`. -/
private example (sampleKey : ℕ → ProbComp (ZMod 7))
    (prog : OPAQUEUCProg (ZMod 7) (ZMod 7) Mask7 (ZMod 7) Tag7 PUnit)
    (ke3?₁ ke3?₂ : Option (KE3 Tag7)) (ke1? : Option (KE1 (ZMod 7) (ZMod 7)))
    {s₂ : OPAQUEUCState 7 (ZMod 7) (ZMod 7) Mask7 (ZMod 7) Tag7} :
    let s₀ : OPAQUEUCState 7 (ZMod 7) (ZMod 7) Mask7 (ZMod 7) Tag7 :=
      { secParam := 1, serverCorrupt := false, clientCorrupt := false }
    let s₁ := (opaqueUCOnInput cfgUC7 0 (.storePwdFile uidAlice pwGood) s₀).2
    let s₁' := (opaqueUCOnInput cfgUC7 0 (.serverSession sid0 uidAlice) s₁).2
    ((), s₂) ∈ (Machine.closeEval
      ((corruptRouter ∅ (opaqueUCProtocol cfgUC7 1 ∅)).runFrom prog
        (opaqueUCOnNet cfgUC7 (.deliverKE3 sid0 ke3?₁) s₁').2)).support →
    (opaqueUCOnNet cfgUC7 (.deliverKE3 sid0 ke3?₂) s₂).2 = s₂ ∧
    (opaqueUCOnNet cfgUC7 (.deliverKE1 sid0 ke1?) s₂).2 = s₂ ∧
    fapakeOnBackdoor sampleKey (.testPwd sid0 0 pwBad) (s₂.toAPAKEState ghostPwOf) =
      pure (.testResult false, s₂.toAPAKEState ghostPwOf) := by
  intro s₀ s₁ s₁' hx
  have hreg : runRegistration cfgUC7 uidAlice pwGood =
      some (idealRegistrationOutput paramsUC7 (paramsUC7.deriveOprfKey setup7.oprfSeed uidAlice)
        pwGood (setup7.serverPublicKey 1) (some 1) (some 2) 4) :=
    finalizeRegistration_eq_some paramsUC7 pwGood unit5 (setup7.serverPublicKey 1) uidAlice
      setup7.oprfSeed (some 1) (some 2) 4 (by decide) (by decide) (by decide)
  have hs₀F : s₀.getFile uidAlice = none := rfl
  have hs₀S0 : s₀.getSession 0 sid0 = none := rfl
  have hrec : s₁'.getSession 0 sid0 = some { uid := uidAlice, password := none } := by
    simp [s₁', s₁, opaqueUCOnInput, OPAQUEUCState.isCorrupt, hs₀F, hs₀S0, s₀, hreg]
  obtain ⟨_, _, _, _, hnoop3, hnoop1, htest, _⟩ := opaqueUC_deliverKE3_writeOnce cfgUC7 ghostPwOf
    sampleKey 1 ∅ prog sid0 hrec ke3?₁ ke3?₂ ke1? hx pwBad none
  exact ⟨hnoop3, hnoop1, htest⟩

end CslibFrontierTests.Crypto.OPAQUE
