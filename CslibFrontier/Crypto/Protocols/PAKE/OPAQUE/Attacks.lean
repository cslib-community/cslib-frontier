/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.PAKE.OPAQUE.Security

/-!
# Checked Attack Witnesses Against Non-Salted and Unauthenticated OPAQUE Variants

This module formalizes two explicit attack witnesses demonstrating why both per-user salting
(per-user secret OPRF keys) and envelope authentication (`authTag` covering `serverPublicKey` and
`CleartextCredentials`) are indispensable in RFC 9807 ([BourdrezKrawczykLewiWood2025], Sections 1,
4.1.2–4.1.3, 10.6, and 10.11–10.12; [JareckiKrawczykXu2018], locator not verified):

1. **Non-salted / shared-key pre-computation break (`advantage = 1`, `recovery = 1`):** when the
   per-user secret OPRF key and salt are omitted (replaced by public global constants `fixedKey`,
   `fixedNonce`), a single user-independent pre-computation table `buildPrecompTable` built *before*
   compromising any user recovers any dictionary password with exact probability `1`
   (`unsalted_precomputation_recovery_eq_one`) and distinguishes any two passwords with exact
   `Game.advantage = 1` (`unsalted_precomputation_distinguishing_adv_eq_one`) using **zero**
   post-compromise OPRF/offline verification queries (`precompRecoverOracle_isQueryBounded_zero`).
2. **Unauthenticated envelope active server-substitution MITM break (`success = 1`) vs.
   authenticated rejection:** when `recoverEnvelope` omits `authTag` verification
   (`unauthenticatedRecoverEnvelope`, `unauthenticatedGenerateKE3`), an active man-in-the-middle
   adversary (`mitmSubstituteServerKE2`) holding only a leaked `RegistrationRecord` (no
   `serverPrivateKey`, no `oprfSeed`, no `password`) replaces `serverPublicKey` inside `KE2` with
   its own `advPk = advSk • g` and computes a valid 3DH `serverMac`. The unauthenticated client
   accepts and outputs the attacker's chosen session key with exact probability `1`
   (`unauthenticated_opaque_mitm_impersonation_eq_one`), whereas authenticated RFC 9807
   `generateKE3` rejects the exact same tampered `KE2` with `none`
   (`authenticated_opaque_rejects_mitm`), yielding an exact `Game.advantage = 1` separation
   (`authenticated_vs_unauthenticated_mitm_gap_eq_one`).

## Main definitions

* `Cslib.Crypto.Protocols.PAKE.OPAQUE.unsaltedEnvelope`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.buildPrecompTable`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.precompRecoverAdv`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.precompDistinguisher`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.unsaltedRecoveryGame`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.unsaltedDistGame`: non-salted variant and pre-computation
  attack games.
* `Cslib.Crypto.Protocols.PAKE.OPAQUE.unauthenticatedRecoverEnvelope`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.unauthenticatedGenerateKE3`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.MITMAttackOutput`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.mitmSubstituteServerKE2`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.unauthenticatedMITMGame`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.authenticatedMITMGame`: unauthenticated envelope variant and
  active server-key substitution MITM adversary.

## Main results

* `Cslib.Crypto.Protocols.PAKE.OPAQUE.precompRecoverAdv_eq_some`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.precompRecoverOracle_isQueryBounded_zero`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.unsalted_precomputation_recovery_eq_one`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.unsalted_precomputation_distinguishing_adv_eq_one`: exact
  zero-query pre-computation break with success probability `1` and distinguishing advantage `1`.
* `Cslib.Crypto.Protocols.PAKE.OPAQUE.unauthenticated_opaque_mitm_accepts`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.unauthenticated_opaque_mitm_impersonation_eq_one`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.authenticated_opaque_rejects_mitm`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.authenticated_vs_unauthenticated_mitm_gap_eq_one`: exact
  MITM impersonation break (`= 1`) against unauthenticated OPAQUE contrasted with unconditional
  rejection by authenticated RFC 9807 OPAQUE.

## References

* [D. Bourdrez, H. Krawczyk, K. Lewi, and C. A. Wood, *The OPAQUE Augmented
  Password-Authenticated Key Exchange (aPAKE) Protocol*, IRTF RFC 9807, July 2025]
  [BourdrezKrawczykLewiWood2025], Sections 1, 4.1.2–4.1.3, 10.6, 10.11, and 10.12.
* [S. Jarecki, H. Krawczyk, and J. Xu, *OPAQUE: An Asymmetric PAKE Protocol Secure Against
  Pre-Computation Attacks*, Cryptology ePrint Archive, Paper 2018/163][JareckiKrawczykXu2018]
  (locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.PAKE.OPAQUE

open Cslib.Crypto
open Cslib.Crypto.Protocols.OPRF
open Cslib.Probability
open scoped ENNReal NNReal

section NonSaltedAttack

variable {q : ℕ} {G PW CredId Nonce Mask Key Tag Id : Type}
variable [AddCommGroup G] [Module (ZMod q) G] [AddCommGroup Mask]

/-! ### Attack 1: Non-salted / shared-key envelope pre-computation break (`advantage = 1`) -/

/-- Broken non-salted envelope variant: omits the per-user secret OPRF key and per-user nonce,
replacing them with fixed global constants `fixedKey : ZMod q` and `fixedNonce : Nonce`
independent of any user identifier `credId`. -/
@[expose] def unsaltedEnvelope
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id)
    (fixedKey : ZMod q) (serverPk : G) (serverId? clientId? : Option Id)
    (fixedNonce : Nonce) (pw : PW) : Envelope Nonce Tag :=
  (idealRegistrationOutput p fixedKey pw serverPk serverId? clientId? fixedNonce).record.envelope

/-- Single user-independent pre-computation table built *before* any server compromise, mapping
each dictionary password's deterministic unsalted `authTag` to the password itself. -/
@[expose] def buildPrecompTable
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id)
    (fixedKey : ZMod q) (serverPk : G) (serverId? clientId? : Option Id)
    (fixedNonce : Nonce) (dict : List PW) : List (Tag × PW) :=
  dict.map fun pw =>
    ((unsaltedEnvelope p fixedKey serverPk serverId? clientId? fixedNonce pw).authTag, pw)

/-- Post-compromise password-recovery adversary performing zero OPRF or offline-verifier calls:
it simply looks up `env.authTag` in the pre-computed table. -/
@[expose] def precompRecoverAdv [DecidableEq Tag] (table : List (Tag × PW))
    (env : Envelope Nonce Tag) : Option PW :=
  table.lookup env.authTag

/-- Zero-query oracle-program wrapper for `precompRecoverAdv`, certifying `0` post-compromise
offline verification queries. -/
@[expose] def precompRecoverOracle [DecidableEq Tag] (table : List (Tag × PW))
    (env : Envelope Nonce Tag) : ProbOracleComp (offlineSpec PW) (Option PW) :=
  pure (precompRecoverAdv table env)

/-- `precompRecoverOracle` makes `0` post-compromise offline verification queries. -/
theorem precompRecoverOracle_isQueryBounded_zero [DecidableEq Tag] (table : List (Tag × PW))
    (env : Envelope Nonce Tag) :
    (precompRecoverOracle table env).IsQueryBounded 0 :=
  OracleComp.IsCostBounded.pure _ 0

/-- Distinguishing adversary using the single user-independent pre-computation table to test
whether a stolen unsalted envelope corresponds to `targetPw`. -/
@[expose] def precompDistinguisher [DecidableEq Tag] [DecidableEq PW]
    (table : List (Tag × PW)) (targetPw : PW) (env : Envelope Nonce Tag) : Bool :=
  decide (precompRecoverAdv table env = some targetPw)

/-- Lookup in a mapped association list `(f x, x)` recovers `some pw` whenever `pw ∈ xs` and `f`
is injective on `xs`. -/
private theorem lookup_map_pair_of_inj {α β : Type} [DecidableEq α] (f : β → α) (xs : List β)
    {x : β} (hx : x ∈ xs) (hinj : ∀ y ∈ xs, f y = f x → y = x) :
    (xs.map fun y => (f y, y)).lookup (f x) = some x := by
  induction xs with
  | nil => cases hx
  | cons head tail ih =>
    simp only [List.map_cons, List.lookup_cons]
    by_cases hhead : f head = f x
    · have heq : head = x := hinj head List.mem_cons_self hhead
      subst heq
      simp
    · have hne : (f x == f head) = false := beq_false_of_ne (Ne.symm hhead)
      simp only [hne]
      have htail : x ∈ tail := by
        rcases List.mem_cons.mp hx with rfl | ht
        · exact absurd rfl hhead
        · exact ht
      exact ih htail fun y hy => hinj y (List.mem_cons_of_mem head hy)

/-- Deterministic recovery: for any `pw ∈ dict` whose unsalted tag does not collide with any
other password in `dict`, `precompRecoverAdv` immediately returns `some pw`. -/
theorem precompRecoverAdv_eq_some [DecidableEq Tag]
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id)
    (fixedKey : ZMod q) (serverPk : G) (serverId? clientId? : Option Id)
    (fixedNonce : Nonce) (dict : List PW) {pw : PW} (hpw : pw ∈ dict)
    (hTagInj : ∀ pw' ∈ dict,
      (unsaltedEnvelope p fixedKey serverPk serverId? clientId? fixedNonce pw').authTag =
        (unsaltedEnvelope p fixedKey serverPk serverId? clientId? fixedNonce pw).authTag →
      pw' = pw) :
    precompRecoverAdv
        (buildPrecompTable p fixedKey serverPk serverId? clientId? fixedNonce dict)
        (unsaltedEnvelope p fixedKey serverPk serverId? clientId? fixedNonce pw) =
      some pw :=
  lookup_map_pair_of_inj
    (fun w => (unsaltedEnvelope p fixedKey serverPk serverId? clientId? fixedNonce w).authTag)
    dict hpw hTagInj

/-- Password-recovery game for the non-salted variant over a nonempty finite dictionary `D`: draw
`pw ← D`, generate the unsalted registration record, execute the `0`-query oracle adversary
`precompRecoverOracle` against `offlineOracle (offlineVerifyRecord ...)` (using the single
user-independent table built from `dict`), and check whether the adversary outputs `some pw`. -/
@[expose] noncomputable def unsaltedRecoveryGame [DecidableEq G] [DecidableEq PW] [DecidableEq Tag]
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id)
    (fixedKey : ZMod q) (serverPk : G) (serverId? clientId? : Option Id)
    (fixedNonce : Nonce) (D : Finset PW) (hD : D.Nonempty) (dict : List PW) : Game :=
  let table := buildPrecompTable p fixedKey serverPk serverId? clientId? fixedNonce dict
  (PMF.uniformOfFinset D hD).bind fun pw =>
    let regOut := idealRegistrationOutput p fixedKey pw serverPk serverId? clientId? fixedNonce
    (ProbOracleComp.runWith
      (offlineOracle (offlineVerifyRecord p fixedKey serverPk regOut.record serverId? clientId?))
      (precompRecoverOracle table regOut.record.envelope) false).map fun r =>
      decide (r.1 = some pw)

/-- **Non-salted pre-computation recovery break (`success = 1`, `0` post-compromise queries):**
when `dict` covers a nonempty finite dictionary `D` without tag collisions, the `0`-query oracle
adversary `precompRecoverOracle` using the single user-independent pre-computation table recovers
the user's password with exact probability `1` (contrasting with the `Q / |D|` salted bound in
`opaque_postCompromise_offline_dictionary_bound`). -/
theorem unsalted_precomputation_recovery_eq_one [DecidableEq G] [DecidableEq PW] [DecidableEq Tag]
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id)
    (fixedKey : ZMod q) (serverPk : G) (serverId? clientId? : Option Id)
    (fixedNonce : Nonce) (D : Finset PW) (hD : D.Nonempty) (dict : List PW)
    (hcov : ∀ pw ∈ D, pw ∈ dict)
    (hTagInj : ∀ pw ∈ D, ∀ pw' ∈ dict,
      (unsaltedEnvelope p fixedKey serverPk serverId? clientId? fixedNonce pw').authTag =
        (unsaltedEnvelope p fixedKey serverPk serverId? clientId? fixedNonce pw).authTag →
      pw' = pw) :
    Game.succProbability
      (unsaltedRecoveryGame p fixedKey serverPk serverId? clientId? fixedNonce D hD dict) = 1 := by
  have hgame : unsaltedRecoveryGame p fixedKey serverPk serverId? clientId? fixedNonce D hD dict =
      PMF.pure true := by
    ext b
    simp only [unsaltedRecoveryGame, precompRecoverOracle, ProbOracleComp.runWith_pure,
      PMF.pure_map, PMF.bind_apply, PMF.pure_apply]
    trans (∑' pw, if b = true then PMF.uniformOfFinset D hD pw else (0 : ℝ≥0∞))
    · refine tsum_congr fun pw => ?_
      by_cases hpw : pw ∈ D
      · have hrec := precompRecoverAdv_eq_some p fixedKey serverPk serverId? clientId? fixedNonce
          dict (hcov pw hpw) (hTagInj pw hpw)
        by_cases hb : b = true <;> simp [hb, unsaltedEnvelope] at hrec ⊢
        · simp [hrec]
        · simp [hrec]
      · simp [PMF.uniformOfFinset_apply, hpw]
    · split_ifs
      · exact (PMF.uniformOfFinset D hD).tsum_coe
      · simp
  rw [hgame]
  simp [Game.succProbability]

/-- Two-world distinguishing game for the non-salted variant: given a stolen unsalted envelope for
password `pw` (of any user `uid`), run `precompDistinguisher` with the user-independent table. -/
@[expose] noncomputable def unsaltedDistGame [DecidableEq PW] [DecidableEq Tag]
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id)
    (fixedKey : ZMod q) (serverPk : G) (serverId? clientId? : Option Id)
    (fixedNonce : Nonce) (table : List (Tag × PW)) (targetPw pw : PW) : Game :=
  PMF.pure (precompDistinguisher table targetPw
    (unsaltedEnvelope p fixedKey serverPk serverId? clientId? fixedNonce pw))

/-- **Non-salted pre-computation distinguishing break (`Game.advantage = 1`):** for any two
passwords `pw₀, pw₁` with distinct unsalted tags, the single user-independent pre-computation
table `buildPrecompTable ... [pw₀, pw₁]` distinguishes `pw₀` from `pw₁` with exact
`Game.advantage = 1` across arbitrary users and with zero post-compromise OPRF evaluations. -/
theorem unsalted_precomputation_distinguishing_adv_eq_one [DecidableEq PW] [DecidableEq Tag]
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id)
    (fixedKey : ZMod q) (serverPk : G) (serverId? clientId? : Option Id)
    (fixedNonce : Nonce) {pw₀ pw₁ : PW}
    (htag :
      (unsaltedEnvelope p fixedKey serverPk serverId? clientId? fixedNonce pw₀).authTag ≠
      (unsaltedEnvelope p fixedKey serverPk serverId? clientId? fixedNonce pw₁).authTag) :
    let table := buildPrecompTable p fixedKey serverPk serverId? clientId? fixedNonce [pw₀, pw₁]
    Game.advantage
      (unsaltedDistGame p fixedKey serverPk serverId? clientId? fixedNonce table pw₀ pw₀)
      (unsaltedDistGame p fixedKey serverPk serverId? clientId? fixedNonce table pw₀ pw₁) = 1 := by
  intro table
  have hne : pw₀ ≠ pw₁ := fun h => htag (h ▸ rfl)
  have h0 : precompRecoverAdv table
      (unsaltedEnvelope p fixedKey serverPk serverId? clientId? fixedNonce pw₀) = some pw₀ := by
    simp [precompRecoverAdv, table, buildPrecompTable]
  have h1 : precompRecoverAdv table
      (unsaltedEnvelope p fixedKey serverPk serverId? clientId? fixedNonce pw₁) = some pw₁ := by
    simp only [precompRecoverAdv, table, buildPrecompTable, List.map_cons, List.map_nil,
      List.lookup_cons, beq_false_of_ne htag.symm, beq_self_eq_true]
  have hd0 : precompDistinguisher table pw₀
      (unsaltedEnvelope p fixedKey serverPk serverId? clientId? fixedNonce pw₀) = true := by
    simp [precompDistinguisher, h0]
  have hd1 : precompDistinguisher table pw₀
      (unsaltedEnvelope p fixedKey serverPk serverId? clientId? fixedNonce pw₁) = false := by
    simp [precompDistinguisher, h1, hne.symm]
  apply NNReal.eq
  simp [unsaltedDistGame, hd0, hd1, Game.succProbability]

end NonSaltedAttack

section UnauthenticatedMITMAttack

variable {q : ℕ} {G PW CredId Nonce Mask Key Tag Id : Type}
variable [AddCommGroup G] [Module (ZMod q) G] [AddCommGroup Mask]

/-! ### Attack 2: Unauthenticated envelope server-substitution MITM break (`success = 1`) -/

/-- Broken unauthenticated envelope recovery: omits verification of `env.authTag` on
`(env.envelopeNonce, serverPk, cleartextCredentials)`. -/
@[expose] def unauthenticatedRecoverEnvelope
    (ep : EnvelopeParams q G Nonce Key Tag Id) (randomizedPwd : Key) (serverPk : G)
    (env : Envelope Nonce Tag) (serverId? clientId? : Option Id) :
    EnvelopeRecovery q G Id Key :=
  let clientSk := ep.deriveClientSk randomizedPwd env.envelopeNonce
  let clientPk := clientSk • ep.generator
  let creds := createCleartextCredentials ep.encodePk serverPk clientPk serverId? clientId?
  { clientPrivateKey := clientSk
    cleartextCredentials := creds
    exportKey := ep.deriveExportKey randomizedPwd env.envelopeNonce }

/-- Broken unauthenticated `GenerateKE3` using `unauthenticatedRecoverEnvelope` (omitting envelope
`authTag` verification while keeping every other OPRF, unmasking, and `authClientFinalize` step of
RFC 9807 intact). -/
@[expose] def unauthenticatedGenerateKE3 [DecidableEq G] [DecidableEq Tag]
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id) (st : ClientLoginState q G PW Nonce)
    (clientId? serverId? : Option Id) (ke2 : KE2 G Nonce Mask Tag) :
    Option (ClientFinishOutput Key Tag) :=
  if ke2.authResponse.serverPublicKeyshare = 0 then
    none
  else do
    let oprfOut ← RFC9497.finalize p.oprfH2 st.password st.blind
      ke2.credentialResponse.evaluatedMessage
    let rpwd := p.deriveRandomizedPwd oprfOut
    let maskingKey := p.envelope.deriveMaskingKey rpwd
    let pad := p.deriveMaskingPad maskingKey ke2.credentialResponse.maskingNonce
    let unmasked ← p.decodeMasked (-pad + ke2.credentialResponse.maskedResponse)
    if unmasked.1 = 0 then
      none
    else
      let envRec := unauthenticatedRecoverEnvelope p.envelope rpwd unmasked.1 unmasked.2
        serverId? clientId?
      authClientFinalize p st ke2 unmasked.1 envRec

/-- Outputs of the active server-substitution MITM adversary: the forged `KE2`, the attacker's
derived `sessionKey`, and the `expectedClientMac` the tricked client will send back. -/
@[ext] structure MITMAttackOutput (G Nonce Mask Key Tag : Type) where
  /-- Tampered `KE2` substituting `advPk = advSk • g` for `serverPk` inside `maskedResponse`. -/
  tamperedKE2 : KE2 G Nonce Mask Tag
  /-- Session key computed by the active MITM attacker under `(advSk, advEphSk)`. -/
  attackerSessionKey : Key
  /-- Client key-confirmation MAC expected by the active MITM attacker. -/
  expectedClientMac : Tag
  deriving DecidableEq, Repr

/-- Explicit active MITM adversary (`mitmSubstituteServerKE2`): using only the intercepted `ke1`,
the genuine OPRF `evaluatedMessage` relayed from the honest server's `ke2`, and the client's
`RegistrationRecord` (WITHOUT knowing `serverPrivateKey`, `oprfSeed`, or `password`!), substitutes
its own static public key `advPk = advSk • g` inside `maskedResponse` and computes a valid 3DH
`serverMac` under `(advSk, advEphSk)`. -/
@[expose] def mitmSubstituteServerKE2
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id) (serverId? clientId? : Option Id)
    (record : RegistrationRecord G Nonce Key Tag) (ke1 : KE1 G Nonce) (evaluatedMessage : G)
    (advSk advEphSk : (ZMod q)ˣ) (advMaskingNonce advServerNonce : Nonce) :
    MITMAttackOutput G Nonce Mask Key Tag :=
  let advPk := advSk • p.envelope.generator
  let pad := p.deriveMaskingPad record.maskingKey advMaskingNonce
  let maskedResponse := pad + p.encodeMasked advPk record.envelope
  let credResp : CredentialResponse G Nonce Mask := {
    evaluatedMessage := evaluatedMessage
    maskingNonce := advMaskingNonce
    maskedResponse := maskedResponse
  }
  let creds := createCleartextCredentials p.envelope.encodePk advPk
    record.clientPublicKey serverId? clientId?
  let advEphPk := advEphSk • p.envelope.generator
  let transcript : AKETranscript G Nonce Mask Id := {
    context := p.context
    clientIdentity := creds.clientIdentity
    ke1 := ke1
    serverIdentity := creds.serverIdentity
    credentialResponse := credResp
    serverNonce := advServerNonce
    serverPublicKeyshare := advEphPk
  }
  let dh1 := advEphSk • ke1.authRequest.clientPublicKeyshare
  let dh2 := advSk • ke1.authRequest.clientPublicKeyshare
  let dh3 := advEphSk • record.clientPublicKey
  let keys := p.deriveKeys dh1 dh2 dh3 transcript
  let serverMac := p.serverMacFn keys.km2 transcript
  { tamperedKE2 := {
      credentialResponse := credResp
      authResponse := {
        serverNonce := advServerNonce
        serverPublicKeyshare := advEphPk
        serverMac := serverMac
      }
    }
    attackerSessionKey := keys.sessionKey
    expectedClientMac := p.clientMacFn keys.km3 transcript serverMac }

/-- Shared extraction of nonzeroness and RFC 9497 finalization from successful `generateKE1` and
`generateKE2` calls. -/
private theorem unpack_ke1_ke2_oprf [Fact q.Prime] [DecidableEq G]
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id) (setup : ServerSetup q Key)
    (pw : PW) (credId : CredId) (serverId? clientId? : Option Id)
    (envNonce maskingNonce clientNonce serverNonce : Nonce)
    (rLogin clientEphSk serverEphSk : (ZMod q)ˣ)
    {ke1Res : KE1Result q G PW Nonce} {ke2Res : KE2Result G Nonce Mask Key Tag}
    (h1 : generateKE1 p pw rLogin clientNonce clientEphSk = some ke1Res)
    (h2 :
      let regOut := idealRegistrationOutput p (p.deriveOprfKey setup.oprfSeed credId) pw
        (setup.serverPublicKey p.envelope.generator) serverId? clientId? envNonce
      generateKE2 p serverId? setup.serverPrivateKey regOut.record credId setup.oprfSeed
        ke1Res.ke1 clientId? maskingNonce serverNonce serverEphSk = some ke2Res) :
    p.envelope.generator ≠ 0 ∧
    ke1Res.state = ⟨pw, rLogin, clientEphSk, ke1Res.ke1⟩ ∧
    ke1Res.ke1.authRequest.clientPublicKeyshare = clientEphSk • p.envelope.generator ∧
    RFC9497.finalize p.oprfH2 pw rLogin ke2Res.ke2.credentialResponse.evaluatedMessage =
      some (p.oprfH2 pw (p.deriveOprfKey setup.oprfSeed credId • p.oprfH1 pw)) := by
  have hpw : p.oprfH1 pw ≠ 0 := fun h0 =>
    Option.some_ne_none ke1Res (h1.symm.trans ((generateKE1_eq_none_iff ..).mpr h0))
  have hnot2 : ¬ (p.deriveOprfKey setup.oprfSeed credId = 0 ∨ p.envelope.generator = 0 ∨
      ke1Res.ke1.authRequest.clientPublicKeyshare = 0 ∨
      (idealRegistrationOutput p (p.deriveOprfKey setup.oprfSeed credId) pw
        (setup.serverPublicKey p.envelope.generator) serverId? clientId?
        envNonce).record.clientPublicKey = 0 ∨
      ke1Res.ke1.credentialRequest.blindedMessage = 0) := fun h0 =>
    Option.some_ne_none ke2Res (h2.symm.trans ((generateKE2_eq_none_iff ..).mpr h0))
  simp only [not_or] at hnot2
  obtain ⟨hkey, hg, _, _, _⟩ := hnot2
  have hbne : rLogin • p.oprfH1 pw ≠ 0 := (smul_ne_zero_iff_ne rLogin).mpr hpw
  have hguard2 : ¬ (p.deriveOprfKey setup.oprfSeed credId = 0 ∨ p.envelope.generator = 0 ∨
      clientEphSk • p.envelope.generator = 0 ∨
      (idealRegistrationOutput p (p.deriveOprfKey setup.oprfSeed credId) pw
        (setup.serverPublicKey p.envelope.generator) serverId? clientId?
        envNonce).record.clientPublicKey = 0) :=
    not_or.mpr ⟨hkey, not_or.mpr ⟨hg, not_or.mpr ⟨(smul_ne_zero_iff_ne clientEphSk).mpr hg,
      (smul_ne_zero_iff_ne _).mpr hg⟩⟩⟩
  simp only [generateKE1, RFC9497.blind, ite_eq_right hpw, Option.map_some,
    Option.some.injEq] at h1
  subst h1
  simp only [generateKE2, ite_eq_right hguard2, RFC9497.blindEvaluate, ite_eq_right hbne,
    Option.map_some, Option.some.injEq] at h2
  subst h2
  have hoprfDo := RFC9497.finalize_blindEvaluate_eq_evaluate p.oprfH1 p.oprfH2 hkey pw rLogin
  simp only [RFC9497.blind, RFC9497.blindEvaluate, RFC9497.evaluate, ite_eq_right hpw,
    ite_eq_right hbne, Option.bind_eq_bind, Option.bind_some] at hoprfDo
  exact ⟨hg, rfl, rfl, hoprfDo⟩

/-- **Deterministic MITM acceptance by unauthenticated OPAQUE:** when `authTag` verification is
omitted, `unauthenticatedGenerateKE3` accepts `mitmSubstituteServerKE2`'s forged `KE2` and outputs
the attacker's exact `attackerSessionKey` and `expectedClientMac`. -/
theorem unauthenticated_opaque_mitm_accepts [Fact q.Prime] [DecidableEq G] [DecidableEq Tag]
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id) (setup : ServerSetup q Key)
    (pw : PW) (credId : CredId) (serverId? clientId? : Option Id)
    (envNonce maskingNonce clientNonce serverNonce advMaskingNonce advServerNonce : Nonce)
    (rLogin clientEphSk serverEphSk advSk advEphSk : (ZMod q)ˣ) :
    let regOut := idealRegistrationOutput p (p.deriveOprfKey setup.oprfSeed credId) pw
      (setup.serverPublicKey p.envelope.generator) serverId? clientId? envNonce
    ∀ (ke1Res : KE1Result q G PW Nonce) (ke2Res : KE2Result G Nonce Mask Key Tag),
      generateKE1 p pw rLogin clientNonce clientEphSk = some ke1Res →
      generateKE2 p serverId? setup.serverPrivateKey regOut.record credId setup.oprfSeed
        ke1Res.ke1 clientId? maskingNonce serverNonce serverEphSk = some ke2Res →
      let mitm := mitmSubstituteServerKE2 p serverId? clientId? regOut.record ke1Res.ke1
        ke2Res.ke2.credentialResponse.evaluatedMessage advSk advEphSk advMaskingNonce advServerNonce
      unauthenticatedGenerateKE3 p ke1Res.state clientId? serverId? mitm.tamperedKE2 =
        some ⟨⟨mitm.expectedClientMac⟩, mitm.attackerSessionKey, regOut.exportKey⟩ := by
  intro regOut ke1Res ke2Res h1 h2 mitm
  obtain ⟨hg, hst, hpkc, hoprfDo⟩ := unpack_ke1_ke2_oprf p setup pw credId serverId? clientId?
    envNonce maskingNonce clientNonce serverNonce rLogin clientEphSk serverEphSk h1 h2
  simp only [unauthenticatedGenerateKE3, authClientFinalize, mitm, mitmSubstituteServerKE2, hst,
    ite_eq_right ((smul_ne_zero_iff_ne advEphSk).mpr hg), hoprfDo, Option.bind_eq_bind,
    Option.bind_some, regOut, idealRegistrationOutput, createEnvelope_maskingKey,
    neg_add_cancel_left, p.decodeMasked_encodeMasked,
    ite_eq_right ((smul_ne_zero_iff_ne advSk).mpr hg), unauthenticatedRecoverEnvelope,
    createEnvelope_envelopeNonce, createEnvelope_clientPublicKey, createEnvelope_exportKey, hpkc,
    smul_comm clientEphSk advEphSk, smul_comm clientEphSk advSk, smul_comm _ advEphSk, ↓reduceIte]

/-- Active MITM impersonation game against unauthenticated OPAQUE: outputs `true` iff the client
accepts `mitm.tamperedKE2` and agrees on `mitm.attackerSessionKey`. -/
@[expose] noncomputable def unauthenticatedMITMGame [DecidableEq G] [DecidableEq Key]
    [DecidableEq Tag] (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id)
    (st : ClientLoginState q G PW Nonce) (clientId? serverId? : Option Id)
    (mitm : MITMAttackOutput G Nonce Mask Key Tag) : Game :=
  PMF.pure <| match unauthenticatedGenerateKE3 p st clientId? serverId? mitm.tamperedKE2 with
    | some out => decide (out.sessionKey = mitm.attackerSessionKey)
    | none => false

/-- Active MITM impersonation game against authenticated RFC 9807 OPAQUE on the exact same
`mitm.tamperedKE2`. -/
@[expose] noncomputable def authenticatedMITMGame [DecidableEq G] [DecidableEq Key]
    [DecidableEq Tag] (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id)
    (st : ClientLoginState q G PW Nonce) (clientId? serverId? : Option Id)
    (mitm : MITMAttackOutput G Nonce Mask Key Tag) : Game :=
  PMF.pure <| match generateKE3 p st clientId? serverId? mitm.tamperedKE2 with
    | some out => decide (out.sessionKey = mitm.attackerSessionKey)
    | none => false

/-- **Unauthenticated OPAQUE MITM impersonation break (`success = 1`):** omitting `authTag`
verification allows an active MITM attacker to substitute `advPk` for `serverPk` and establish its
own `attackerSessionKey` with the honest client with exact probability `1`. -/
theorem unauthenticated_opaque_mitm_impersonation_eq_one [Fact q.Prime] [DecidableEq G]
    [DecidableEq Key] [DecidableEq Tag]
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id) (setup : ServerSetup q Key)
    (pw : PW) (credId : CredId) (serverId? clientId? : Option Id)
    (envNonce maskingNonce clientNonce serverNonce advMaskingNonce advServerNonce : Nonce)
    (rLogin clientEphSk serverEphSk advSk advEphSk : (ZMod q)ˣ) :
    let regOut := idealRegistrationOutput p (p.deriveOprfKey setup.oprfSeed credId) pw
      (setup.serverPublicKey p.envelope.generator) serverId? clientId? envNonce
    ∀ (ke1Res : KE1Result q G PW Nonce) (ke2Res : KE2Result G Nonce Mask Key Tag),
      generateKE1 p pw rLogin clientNonce clientEphSk = some ke1Res →
      generateKE2 p serverId? setup.serverPrivateKey regOut.record credId setup.oprfSeed
        ke1Res.ke1 clientId? maskingNonce serverNonce serverEphSk = some ke2Res →
      let mitm := mitmSubstituteServerKE2 p serverId? clientId? regOut.record ke1Res.ke1
        ke2Res.ke2.credentialResponse.evaluatedMessage advSk advEphSk advMaskingNonce advServerNonce
      Game.succProbability (unauthenticatedMITMGame p ke1Res.state clientId? serverId? mitm) = 1 :=
  fun ke1Res ke2Res h1 h2 => by
    have hacc := unauthenticated_opaque_mitm_accepts p setup pw credId serverId? clientId?
      envNonce maskingNonce clientNonce serverNonce advMaskingNonce advServerNonce
      rLogin clientEphSk serverEphSk advSk advEphSk ke1Res ke2Res h1 h2
    simp only [unauthenticatedMITMGame, hacc, decide_true, Game.succProbability, PMF.pure_apply,
      ↓reduceIte, ENNReal.toNNReal_one]

/-- **Authenticated RFC 9807 OPAQUE rejects the exact same MITM attack (`none`):** when `advSk`
differs from `setup.serverPrivateKey` (so `advPk ≠ serverPk`) and the envelope MAC is injective on
`CleartextCredentials`, authenticated `generateKE3` unconditionally aborts with `none` on
`mitm.tamperedKE2`. -/
theorem authenticated_opaque_rejects_mitm [Fact q.Prime] [DecidableEq G] [DecidableEq Tag]
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id) (setup : ServerSetup q Key)
    (pw : PW) (credId : CredId) (serverId? clientId? : Option Id)
    (envNonce maskingNonce clientNonce serverNonce advMaskingNonce advServerNonce : Nonce)
    (rLogin clientEphSk serverEphSk advSk advEphSk : (ZMod q)ˣ)
    (hadv : advSk ≠ setup.serverPrivateKey)
    (hmac :
      let rpwd := p.deriveRandomizedPwd
        (p.oprfH2 pw (p.deriveOprfKey setup.oprfSeed credId • p.oprfH1 pw))
      Function.Injective (p.envelope.mac (p.envelope.deriveAuthKey rpwd envNonce) envNonce)) :
    let regOut := idealRegistrationOutput p (p.deriveOprfKey setup.oprfSeed credId) pw
      (setup.serverPublicKey p.envelope.generator) serverId? clientId? envNonce
    ∀ (ke1Res : KE1Result q G PW Nonce) (ke2Res : KE2Result G Nonce Mask Key Tag),
      generateKE1 p pw rLogin clientNonce clientEphSk = some ke1Res →
      generateKE2 p serverId? setup.serverPrivateKey regOut.record credId setup.oprfSeed
        ke1Res.ke1 clientId? maskingNonce serverNonce serverEphSk = some ke2Res →
      let mitm := mitmSubstituteServerKE2 p serverId? clientId? regOut.record ke1Res.ke1
        ke2Res.ke2.credentialResponse.evaluatedMessage advSk advEphSk advMaskingNonce advServerNonce
      generateKE3 p ke1Res.state clientId? serverId? mitm.tamperedKE2 = none := by
  intro regOut ke1Res ke2Res h1 h2 mitm
  obtain ⟨hg, hst, _, hoprfDo⟩ := unpack_ke1_ke2_oprf p setup pw credId serverId? clientId?
    envNonce maskingNonce clientNonce serverNonce rLogin clientEphSk serverEphSk h1 h2
  have hpkNe : advSk • p.envelope.generator ≠ setup.serverPublicKey p.envelope.generator :=
    fun heq => hadv (Units.ext (smul_left_injective (ZMod q) hg heq))
  have hrecNone := recoverEnvelope_tampered_serverPk_eq_none p.envelope
    (p.deriveRandomizedPwd (p.oprfH2 pw (p.deriveOprfKey setup.oprfSeed credId • p.oprfH1 pw)))
    (setup.serverPublicKey p.envelope.generator) (advSk • p.envelope.generator)
    serverId? clientId? envNonce hpkNe hmac
  simp only [generateKE3, mitm, mitmSubstituteServerKE2, hst,
    ite_eq_right ((smul_ne_zero_iff_ne advEphSk).mpr hg), hoprfDo, Option.bind_eq_bind,
    Option.bind_some, regOut, idealRegistrationOutput, createEnvelope_maskingKey,
    neg_add_cancel_left, p.decodeMasked_encodeMasked,
    ite_eq_right ((smul_ne_zero_iff_ne advSk).mpr hg), hrecNone, Option.bind_none]

/-- **Exact `Game.advantage = 1` separation between unauthenticated and authenticated OPAQUE under
active server-key substitution MITM.** -/
theorem authenticated_vs_unauthenticated_mitm_gap_eq_one [Fact q.Prime] [DecidableEq G]
    [DecidableEq Key] [DecidableEq Tag]
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id) (setup : ServerSetup q Key)
    (pw : PW) (credId : CredId) (serverId? clientId? : Option Id)
    (envNonce maskingNonce clientNonce serverNonce advMaskingNonce advServerNonce : Nonce)
    (rLogin clientEphSk serverEphSk advSk advEphSk : (ZMod q)ˣ)
    (hadv : advSk ≠ setup.serverPrivateKey)
    (hmac :
      let rpwd := p.deriveRandomizedPwd
        (p.oprfH2 pw (p.deriveOprfKey setup.oprfSeed credId • p.oprfH1 pw))
      Function.Injective (p.envelope.mac (p.envelope.deriveAuthKey rpwd envNonce) envNonce)) :
    let regOut := idealRegistrationOutput p (p.deriveOprfKey setup.oprfSeed credId) pw
      (setup.serverPublicKey p.envelope.generator) serverId? clientId? envNonce
    ∀ (ke1Res : KE1Result q G PW Nonce) (ke2Res : KE2Result G Nonce Mask Key Tag),
      generateKE1 p pw rLogin clientNonce clientEphSk = some ke1Res →
      generateKE2 p serverId? setup.serverPrivateKey regOut.record credId setup.oprfSeed
        ke1Res.ke1 clientId? maskingNonce serverNonce serverEphSk = some ke2Res →
      let mitm := mitmSubstituteServerKE2 p serverId? clientId? regOut.record ke1Res.ke1
        ke2Res.ke2.credentialResponse.evaluatedMessage advSk advEphSk advMaskingNonce advServerNonce
      Game.advantage
        (unauthenticatedMITMGame p ke1Res.state clientId? serverId? mitm)
        (authenticatedMITMGame p ke1Res.state clientId? serverId? mitm) = 1 := by
  intro regOut ke1Res ke2Res h1 h2 mitm
  have h1s : Game.succProbability
      (unauthenticatedMITMGame p ke1Res.state clientId? serverId? mitm) = 1 :=
    unauthenticated_opaque_mitm_impersonation_eq_one p setup pw credId serverId?
      clientId? envNonce maskingNonce clientNonce serverNonce advMaskingNonce advServerNonce
      rLogin clientEphSk serverEphSk advSk advEphSk ke1Res ke2Res h1 h2
  have h0s : generateKE3 p ke1Res.state clientId? serverId? mitm.tamperedKE2 = none :=
    authenticated_opaque_rejects_mitm p setup pw credId serverId? clientId?
      envNonce maskingNonce clientNonce serverNonce advMaskingNonce advServerNonce
      rLogin clientEphSk serverEphSk advSk advEphSk hadv hmac ke1Res ke2Res h1 h2
  have hauth0 :
      Game.succProbability (authenticatedMITMGame p ke1Res.state clientId? serverId? mitm) = 0 := by
    simp [authenticatedMITMGame, h0s, Game.succProbability]
  apply NNReal.eq
  rw [Game.coe_advantage, h1s, hauth0]
  simp

end UnauthenticatedMITMAttack

end Cslib.Crypto.Protocols.PAKE.OPAQUE
