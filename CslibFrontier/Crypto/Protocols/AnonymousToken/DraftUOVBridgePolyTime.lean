/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.DraftUOVBridge
public import CslibFrontier.Crypto.Protocols.AnonymousToken.IssuerBridgePolyTime
public import CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.Conservation
-- Reads private `romDraftBridgeHandler` and unexposed `romDraftExtractedHandler`,
-- `runROMDraftExtractedConservation`, `romDraftExtractedConservationExperiment`, and
-- `romDraftBridgeAdversary` from `DraftUOVBridge.lean` without modifying it.
import all CslibFrontier.Crypto.Protocols.AnonymousToken.DraftUOVBridge
-- Reads private `computableInPolyTime_acceptDraftIssue` and `exists_of_acceptDraftIssue_eq_some`
-- from `IssuerBridgePolyTime.lean`.
import all CslibFrontier.Crypto.Protocols.AnonymousToken.IssuerBridgePolyTime
-- Reads private `exists_wordDetScheme_sigBound`, `exists_wordSaltedScheme_sigBound`, and
-- `parseSaltedSigWord_snd_eq_decode` from `UOV/HashAndSignPolyTime/` without modifying `UOV/*`.
import all CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.Basic
import all CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.Conservation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.Combinators
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Redundant
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.OptionMatch
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.SuppCases

/-!
# Polynomial-time classical-ROM draft-issuer bridge via UOV (`DraftUOVBridgePolyTime`)

This module certifies the classical-ROM draft-issuer reduction
`Cslib.Crypto.AnonymousToken.DraftUOVBridge.romDraftBridgeAdversary`
(`CslibFrontier/Crypto/Protocols/AnonymousToken/DraftUOVBridge.lean`) in the uniform strict
oracle-PPT word calculus, closing its reduction-witness gap (part of #7068):

* `WordDraftROMExtractedAdversary` and `WordDraftROMExtractedAdversary.toTyped`: word-level
  classical-ROM draft-issuer adversary querying `DraftQuery` on channel `false` and the direct
  random oracle on channel `true`.
* `romDraftBridgeAdversaryWord` and `isOraclePPT_romDraftBridgeAdversaryWord`: uniform strict
  oracle-PPT realization of `DraftUOVBridge.romDraftBridgeAdversary` producing a
  `UOV.HashAndSign.WordROMExtractedAdversary`.
* `eval_romDraftBridgeAdversaryWord_eq` and `eval_romDraftExtractedConservationWordGame_eq`:
  exact `PMF` law equalities equating `romDraftBridgeAdversaryWord` with
  `DraftUOVBridge.romDraftBridgeAdversary` and `romDraftExtractedConservationWordGame` with
  `UOV.HashAndSign.romExtractedConservationWordGame`.
* `negligible_romDraftExtractedConservationWord_detScheme_of_wordPreimageSimulatable` and
  `negligible_romDraftExtractedConservationWord_saltedScheme_of_wordPreimageSimulatable`:
  word-level draft-issuer credit conservation for `wordDetScheme` and `wordSaltedScheme`
  under `WordPreimageResistant` and `WordPreimageSimulatable`.
-/

public section

namespace Cslib.Crypto.AnonymousToken.DraftUOVBridge

open Cslib.Crypto.AnonymousToken.IssuerBridge
open Cslib.Crypto.UOV.HashAndSign
open Cslib.Crypto.Protocols
open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Word adversary and certified bridge program -/

/-- Word-level adversary against the classical-ROM draft-issuer VOLE-ACT conservation game:
channel `false` submits encoded `DraftQuery` calls, channel `true` submits direct random-oracle
word queries, and the adversary returns the target context bit string. -/
abbrev WordDraftROMExtractedAdversary : Type :=
  ℕ → List Bool → WordOracleComp Bool (List Bool)

/-- Interpret `A : WordDraftROMExtractedAdversary` as a typed `ROMDraftExtractedAdversary` at
`(n, ck)` using `draftQueryDecoder` and `digestEncoding`. -/
@[expose] def WordDraftROMExtractedAdversary.toTyped (A : WordDraftROMExtractedAdversary)
    {Digest : Type} (digestEncoding : Digest ↪ List Bool) (n : ℕ) (ck : List Bool) :
    ROMDraftExtractedAdversary (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      (List Bool) (List Bool) Digest (List Bool) :=
  fun spk =>
    ProbOracleComp.simulate
      (fun (op, word) =>
        if op then
          ⇑digestEncoding <$> ProbOracleComp.query
            (spec := (fun q : DraftQuery (List Bool) (List Bool) (List Bool) (List Bool)
              (List Bool) (List Bool) => draftReply (List Bool) q) ⊕ₒ (fun _ : List Bool => Digest))
            (Sum.inr word)
        else
          let q := draftQueryDecoder.decode word
          encDraftReplyFor q <$> ProbOracleComp.query
            (spec := (fun q : DraftQuery (List Bool) (List Bool) (List Bool) (List Bool)
              (List Bool) (List Bool) => draftReply (List Bool) q) ⊕ₒ (fun _ : List Bool => Digest))
            (Sum.inl q))
      (A n (encWordPair (spk, ck)))

/-- Word-level classical-ROM draft-issuer VOLE-ACT credit-conservation game at `(n, ck)` with
note commitment `wordNoteCom H`, pairing tag `wordTag`, `scheme`, `policy`, and `(V4)` `bound`.
-/
@[expose] noncomputable def romDraftExtractedConservationWordGame {SK : Type} {Digest : ℕ → Type}
    [(n : ℕ) → Fintype (Digest n)] [(n : ℕ) → Nonempty (Digest n)]
    (digestEncoding : (n : ℕ) → Digest n ↪ List Bool)
    (scheme : (n : ℕ) →
      ROMSignature.Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) (Digest n))
    (H : List Bool → List Bool → List Bool)
    {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (A : WordDraftROMExtractedAdversary) (n : ℕ) : PMF Bool := do
  let ck ← (BitString.sampleList n).eval
  romDraftExtractedConservationExperiment (Conservation.wordNoteCom H n ck)
    (pairROMScheme (scheme n) Conservation.wordTag) (policy.policy n ck) (bound n)
    (A.toTyped (digestEncoding n) n ck)

private abbrev BridgeSt (PolicyState : Type) :=
  IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState

private abbrev WordReq :=
  Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)

/-- Query the external `Conservation` channel (`false`) on `creq` with `1 + sigBound n tgt.length`
reply-prefix truncation. -/
private def certifyDraftUOVQuery {PolicyState : Type}
    (sigBound : ℕ → ℕ → ℕ) (n : ℕ) (tgt : List Bool) (creq : WordReq)
    (noneReply : List Bool) (rejSt : BridgeSt PolicyState)
    (commit : List Bool → List Bool × BridgeSt PolicyState) :
    WordOracleComp Bool (List Bool × BridgeSt PolicyState) :=
  (fun raw =>
    match (Decoder.option Decoder.bits).decode raw with
    | none => (noneReply, rejSt)
    | some sig => commit sig) <$>
    (List.take (1 + sigBound n tgt.length) <$>
      ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool)
        (false, Conservation.encWordRequest creq))

private def issueDraftUOVBranchHandler {PolicyState : Type}
    (sigBound : ℕ → ℕ → ℕ)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (tag : List Bool → ℕ → List Bool) (bound : ℕ → ℕ) (n : ℕ) (ck : List Bool)
    (ireq : DraftIssueRequest (List Bool) (List Bool) (List Bool))
    (st : BridgeSt PolicyState) :
    WordOracleComp Bool (List Bool × BridgeSt PolicyState) :=
  match acceptDraftIssue (com n ck) (bound n) ireq st with
  | none => pure (encSilentOption encBits none, st)
  | some creq =>
      certifyDraftUOVQuery sigBound n (tag ireq.commitment 0) creq (encSilentOption encBits none) st
        fun sig =>
          (encSilentOption encBits (some sig),
            { st with consumed := ireq.ticket :: st.consumed, accepted := st.accepted ++ [creq] })

private def spendDraftUOVBranchHandler {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (sigBound : ℕ → ℕ → ℕ) (digestBound : ℕ → ℕ)
    (verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool)
    (verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (tag : List Bool → ℕ → List Bool)
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (n : ℕ) (spk ck : List Bool)
    (sreq : DraftSpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (st : BridgeSt PolicyState) :
    WordOracleComp Bool (List Bool × BridgeSt PolicyState) :=
  if romDraftSpendPreCond (com n ck) (bound n) sreq st.accepted then do
    let tgtCom := com n ck sreq.nullifier sreq.ctx sreq.oldCredit sreq.oldOpening
    let msg := tag tgtCom sreq.oldRefund
    let dWord ← List.take (digestBound n) <$>
      ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool)
        (true, verifyQuery n spk msg sreq.signature)
    if verifyCheck n spk msg sreq.signature dWord then do
      let res ← ProbOracleComp.sample
        (((policy.policy n ck).chooseRefund sreq.ctx sreq.nullifier sreq.debit
          sreq.changeCommitment).run st.policyState)
      let st' := { st with policyState := res.2 }
      match res.1 with
      | none => pure (encSilentOption encSpendReply none, st')
      | some refund =>
          if refund < bound n then
            let creq : WordReq := .spend (sreq.toSpendRequest refund)
            certifyDraftUOVQuery sigBound n (tag sreq.changeCommitment refund) creq
              (encSilentOption encSpendReply none) st' fun sig =>
                (encSilentOption encSpendReply (some ⟨refund, sig⟩),
                  { st' with accepted := st'.accepted ++ [creq] })
          else
            pure (encSilentOption encSpendReply none, st')
    else
      pure (encSilentOption encSpendReply none, st)
  else
    pure (encSilentOption encSpendReply none, st)

/-- Stateful handler for `romDraftBridgeAdversaryWord`: simulates `agreeIssue`, `chooseRefund`,
`(V4)` `< bound n`, and RO-backed `(V1)` signature verification via `(verifyQuery, verifyCheck)`,
forwarding accepted requests to `WordROMExtractedAdversary` channel `false` and direct RO calls
to channel `true`. -/
def romDraftBridgeHandlerWord {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (sigBound : ℕ → ℕ → ℕ) (digestBound : ℕ → ℕ)
    (verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool)
    (verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (tag : List Bool → ℕ → List Bool)
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (n : ℕ) (keys : List Bool) (req : Bool × List Bool)
    (st : IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState) :
    WordOracleComp Bool
      (List Bool ×
        IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState) :=
  if req.1 then
    (·, st) <$> (List.take (digestBound n) <$>
      ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (true, req.2))
  else
    let (spk, ck) := wordPairDecoder.decode keys
    match draftQueryDecoder.decode req.2 with
    | .agreeIssue ctx hint =>
        (fun res =>
          match res.1 with
          | none => (encSilentOption encIssueAgreement none, { st with policyState := res.2 })
          | some amt =>
              (encSilentOption encIssueAgreement (some ⟨st.pending.length, amt⟩),
                { st with policyState := res.2, pending := st.pending ++ [⟨ctx, amt⟩] }))
          <$> ProbOracleComp.sample (((policy.policy n ck).agreeIssue ctx hint).run st.policyState)
    | .issue ireq => issueDraftUOVBranchHandler sigBound com tag bound n ck ireq st
    | .spend sreq =>
        spendDraftUOVBranchHandler sigBound digestBound verifyQuery verifyCheck com tag policy bound
          n spk ck sreq st

/-- Uniform strict-PPT word realization of `DraftUOVBridge.romDraftBridgeAdversary`. -/
def romDraftBridgeAdversaryWord {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (sigBound : ℕ → ℕ → ℕ) (digestBound : ℕ → ℕ)
    (verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool)
    (verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (tag : List Bool → ℕ → List Bool)
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (A : WordDraftROMExtractedAdversary) : WordROMExtractedAdversary := fun n keys => do
  let ck := (wordPairDecoder.decode keys).2
  let pst₀ ← ProbOracleComp.sample (policy.policy n ck).init
  let st₀ : BridgeSt PolicyState := ⟨pst₀, [], [], []⟩
  let result ← (OracleComp.interpret
    (OracleComp.sumHandler
      (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
      (romDraftBridgeHandlerWord sigBound digestBound verifyQuery verifyCheck com tag policy bound
        n keys))
    (A n keys)).run st₀
  return result.1

/-! ### Polynomial-time and uniform strict oracle-PPT certificates -/

private abbrev DraftUOVCaller (PolicyState : Type) := (ℕ × List Bool) × PolicyState

private abbrev DraftUOVSpendCall (PolicyState : Type) :=
  (((ℕ × List Bool) × List Bool) × BridgeSt PolicyState) ×
    DraftSpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)

private abbrev DraftUOVHandlerCall (PolicyState : Type) :=
  (ℕ × List Bool) × (Bool × List Bool) × BridgeSt PolicyState

private theorem isOraclePPTOn_draftUOVQueryCases {Caller β : Type}
    {encIn : Caller ↪ List Bool} {encOut : β ↪ List Bool}
    {q : Caller →
      DraftQuery (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    (hq : ComputableInPolyTime q encIn encDraftQuery)
    {onAgree : Caller → List Bool → List Bool → WordOracleComp Bool β}
    {onIssue : Caller → DraftIssueRequest (List Bool) (List Bool) (List Bool) →
      WordOracleComp Bool β}
    {onSpend : Caller →
      DraftSpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) →
      WordOracleComp Bool β}
    (hAgree : IsOraclePPTOn (encProd encIn (encProd encBits encBits)) encOut
      (fun p => onAgree p.1 p.2.1 p.2.2))
    (hIssue : IsOraclePPTOn (encProd encIn encDraftIssueRequest) encOut (fun p => onIssue p.1 p.2))
    (hSpend : IsOraclePPTOn (encProd encIn encDraftSpendRequest) encOut
      (fun p => onSpend p.1 p.2)) :
    IsOraclePPTOn encIn encOut fun a => match q a with
      | .agreeIssue ctx hint => onAgree a ctx hint
      | .issue req => onIssue a req
      | .spend req => onSpend a req := by
  have hsum : ComputableInPolyTime (fun a => draftQueryEquiv (q a)) encIn
      (encSum (encProd encBits encBits) (encSum encDraftIssueRequest encDraftSpendRequest)) :=
    (ComputableInPolyTime.of_eq (f := draftQueryEquiv)
      (encOut := encSum (encProd encBits encBits)
        (encSum encDraftIssueRequest encDraftSpendRequest)) fun _ => rfl).comp hq
  exact (IsOraclePPTOn.sumElim hsum hAgree (IsOraclePPTOn.sumElimSnd hIssue hSpend)).of_eq
    fun a => by cases q a <;> rfl

section HandlerPPT

variable {PolicyState : Type} {encP : PolicyState ↪ List Bool}
  (sigBound : ℕ → ℕ → ℕ) (digestBound : ℕ → ℕ)
  (verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool)
  (verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool)
  (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
  (tag : List Bool → ℕ → List Bool)
  (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)

private theorem computableInPolyTime_romDraftSpendPreCond
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × Conservation.ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      Conservation.encComArgs encBits)
    (hbound : ComputableInPolyTime bound encUnary encNat) :
    ComputableInPolyTime
      (fun p : DraftUOVSpendCall PolicyState =>
        romDraftSpendPreCond (com p.1.1.1.1 p.1.1.1.2) (bound p.1.1.1.1) p.2 p.1.2.accepted)
      (encProd (encProd (encProd encParamInput encBits) (encIssuerState encP))
        encDraftSpendRequest)
      encBool := by
  let EIn : DraftUOVSpendCall PolicyState ↪ List Bool :=
    encProd (encProd (encProd encParamInput encBits) (encIssuerState encP)) encDraftSpendRequest
  have hwithin : ComputableInPolyTime
      (fun p : DraftUOVSpendCall PolicyState => p.2.withinRange (bound p.1.1.1.1)) EIn encBool := by
    dsimp only [EIn, DraftUOVSpendCall, DraftSpendRequest.withinRange]; fun_prop
  have hcomEq : ComputableInPolyTime (fun p : DraftUOVSpendCall PolicyState =>
      decide (com p.1.1.1.1 p.1.1.1.2 p.2.newNullifier p.2.ctx p.2.newCredit p.2.newOpening =
        p.2.changeCommitment)) EIn encBool := by
    dsimp only [EIn, DraftUOVSpendCall]
    refine ComputableInPolyTime.decide_eq' ?_ (by fun_prop)
    have hc : ComputableInPolyTime (fun p : DraftUOVSpendCall PolicyState =>
        (p.1.1.1, Conservation.ComInput.mk p.2.newNullifier p.2.ctx p.2.newCredit p.2.newOpening))
        (encProd (encProd (encProd encParamInput encBits) (encIssuerState encP))
          encDraftSpendRequest)
        Conservation.encComArgs := by
      dsimp only [DraftUOVSpendCall]; fun_prop
    exact hcom.comp hc
  have hbalEq : ComputableInPolyTime (fun p : DraftUOVSpendCall PolicyState =>
      decide (p.2.oldCredit + p.2.oldRefund = p.2.newCredit + p.2.debit)) EIn encBool := by
    dsimp only [EIn, DraftUOVSpendCall]
    exact ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.binary_add' (by fun_prop) (by fun_prop))
      (ComputableInPolyTime.binary_add' (by fun_prop) (by fun_prop))
  have hnf : ComputableInPolyTime
      (fun p : DraftUOVSpendCall PolicyState =>
        Conservation.hasSpentNullifier p.1.2.accepted p.2.ctx p.2.nullifier) EIn encBool := by
    dsimp only [EIn, DraftUOVSpendCall]
    exact Conservation.computableInPolyTime_hasSpentNullifier.comp
      (g := fun p : DraftUOVSpendCall PolicyState => (p.1.2.accepted, (p.2.ctx, p.2.nullifier)))
      (by dsimp only [DraftUOVSpendCall]; fun_prop)
  dsimp only [romDraftSpendPreCond, EIn, DraftUOVSpendCall] at hwithin hcomEq hbalEq hnf ⊢
  fun_prop

private theorem isOraclePPTOn_issueDraftUOVBranchHandler
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) encNatPair encUnary)
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × Conservation.ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      Conservation.encComArgs encBits)
    (htag : ComputableInPolyTime (fun p : List Bool × ℕ => tag p.1 p.2)
      Conservation.encTagPair encBits)
    (hbound : ComputableInPolyTime bound encUnary encNat) :
    IsOraclePPTOn
      (encProd (encProd encParamInput (encIssuerState encP)) encDraftIssueRequest)
      (encProd encBits (encIssuerState encP))
      (fun ⟨⟨⟨n, ck⟩, st⟩, ireq⟩ =>
        issueDraftUOVBranchHandler sigBound com tag bound n ck ireq st) := by
  have hacc := computableInPolyTime_acceptDraftIssue (encP := encP) com bound hcom hbound
  dsimp only [issueDraftUOVBranchHandler, certifyDraftUOVQuery]
  option_match_to_elim
  fun_prop

private theorem isOraclePPTOn_spendDraftUOVCommitThen
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) encNatPair encUnary)
    (htag : ComputableInPolyTime (fun p : List Bool × ℕ => tag p.1 p.2)
      Conservation.encTagPair encBits) :
    IsOraclePPTOn
      (encProd (encProd (encProd (encProd (encProd (encProd encParamInput encBits)
        (encIssuerState encP)) encDraftSpendRequest) encBits) (encProd (encOption encNat) encP))
        encNat)
      (encProd encBits (encIssuerState encP))
      (fun p : ((DraftUOVSpendCall PolicyState × List Bool) × (Option ℕ × PolicyState)) × ℕ =>
        (fun raw => match (Decoder.option Decoder.bits).decode raw with
          | none =>
              (encSilentOption encSpendReply none, { p.1.1.1.1.2 with policyState := p.1.2.2 })
          | some sig =>
              (encSilentOption encSpendReply (some ⟨p.2, sig⟩),
                { p.1.1.1.1.2 with
                  policyState := p.1.2.2,
                  accepted :=
                    p.1.1.1.1.2.accepted ++ [.spend (p.1.1.1.2.toSpendRequest p.2)] })) <$>
          (List.take (1 + sigBound p.1.1.1.1.1.1.1 (tag p.1.1.1.2.changeCommitment p.2).length) <$>
            ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool)
              (false, Conservation.encWordRequest (.spend (p.1.1.1.2.toSpendRequest p.2))))) := by
  let ES := encProd (encProd (encProd (encProd (encProd encParamInput encBits)
    (encIssuerState encP)) encDraftSpendRequest) encBits) (encProd (encOption encNat) encP)
  have ht : ComputableInPolyTime (fun p :
      ((DraftUOVSpendCall PolicyState × List Bool) × (Option ℕ × PolicyState)) × ℕ =>
      tag p.1.1.1.2.changeCommitment p.2) (encProd ES encNat) encBits :=
    htag.comp (ComputableInPolyTime.prod
      (by dsimp only [ES, DraftUOVSpendCall]; fun_prop)
      (by dsimp only [ES, DraftUOVSpendCall]; fun_prop))
  have hcap : ComputableInPolyTime (fun p :
      ((DraftUOVSpendCall PolicyState × List Bool) × (Option ℕ × PolicyState)) × ℕ =>
      1 + sigBound p.1.1.1.1.1.1.1 (tag p.1.1.1.2.changeCommitment p.2).length)
      (encProd ES encNat) encUnary := by
    dsimp only [ES, DraftUOVSpendCall] at ht ⊢
    exact ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1)
      (hsigBound.comp
        (g := fun p : ((DraftUOVSpendCall PolicyState × List Bool) × (Option ℕ × PolicyState)) ×
            ℕ =>
          (p.1.1.1.1.1.1.1, (tag p.1.1.1.2.changeCommitment p.2).length))
        (ComputableInPolyTime.prod (by dsimp only [ES, DraftUOVSpendCall]; fun_prop)
          ((ComputableInPolyTime.length encBool).comp ht)))
  have hcreq : ComputableInPolyTime (fun p :
      ((DraftUOVSpendCall PolicyState × List Bool) × (Option ℕ × PolicyState)) × ℕ =>
      Conservation.encWordRequest (.spend (p.1.1.1.2.toSpendRequest p.2)))
      (encProd ES encNat) encBits := by
    have hs : ComputableInPolyTime (fun p :
        ((DraftUOVSpendCall PolicyState × List Bool) × (Option ℕ × PolicyState)) × ℕ =>
        p.1.1.1.2.toSpendRequest p.2) (encProd ES encNat) Conservation.encSpendRequest := by
      dsimp only [ES, DraftUOVSpendCall]; polytime [DraftSpendRequest.toSpendRequest]
    have hreq := (ComputableInPolyTime.of_eq (f := Conservation.requestEquiv.symm)
      (encOut := Conservation.encWordRequest) fun s => by cases s <;> rfl).comp (.sumInr _ _)
    exact ComputableInPolyTime.encoding_comp (hreq.comp hs)
  have hpost : ComputableInPolyTime (fun pair :
      (((DraftUOVSpendCall PolicyState × List Bool) × (Option ℕ × PolicyState)) × ℕ) ×
        List Bool =>
      match (Decoder.option Decoder.bits).decode pair.2 with
      | none =>
          (encSilentOption encSpendReply none,
            { pair.1.1.1.1.1.2 with policyState := pair.1.1.2.2 })
      | some sig =>
          (encSilentOption encSpendReply (some ⟨pair.1.2, sig⟩),
            { pair.1.1.1.1.1.2 with
              policyState := pair.1.1.2.2,
              accepted :=
                pair.1.1.1.1.1.2.accepted ++ [.spend (pair.1.1.1.1.2.toSpendRequest pair.1.2)] }))
      (encProd (encProd ES encNat) encBits) (encProd encBits (encIssuerState encP)) := by
    let ET := encProd (encProd (encProd ES encNat) encBits) encBits
    have hSpendReq : ComputableInPolyTime (fun p :
        ((((DraftUOVSpendCall PolicyState × List Bool) × (Option ℕ × PolicyState)) × ℕ) ×
          List Bool) × List Bool =>
        Conservation.Request.spend (p.1.1.1.1.1.2.toSpendRequest p.1.1.2))
        ET Conservation.encWordRequest := by
      have hs : ComputableInPolyTime (fun p :
          ((((DraftUOVSpendCall PolicyState × List Bool) × (Option ℕ × PolicyState)) × ℕ) ×
            List Bool) × List Bool =>
          p.1.1.1.1.1.2.toSpendRequest p.1.1.2) ET Conservation.encSpendRequest := by
        dsimp only [ET, ES, DraftUOVSpendCall]; polytime [DraftSpendRequest.toSpendRequest]
      exact ((ComputableInPolyTime.of_eq (f := Conservation.requestEquiv.symm)
        (encOut := Conservation.encWordRequest) fun s => by cases s <;> rfl).comp
        (.sumInr _ _)).comp hs
    have hAcc : ComputableInPolyTime (fun p :
        ((((DraftUOVSpendCall PolicyState × List Bool) × (Option ℕ × PolicyState)) × ℕ) ×
          List Bool) × List Bool =>
        p.1.1.1.1.1.1.2.accepted ++ [Conservation.Request.spend (p.1.1.1.1.1.2.toSpendRequest
          p.1.1.2)]) ET (encList Conservation.encWordRequest) := by
      have hOld : ComputableInPolyTime (fun p :
          ((((DraftUOVSpendCall PolicyState × List Bool) × (Option ℕ × PolicyState)) × ℕ) ×
            List Bool) × List Bool =>
          p.1.1.1.1.1.1.2.accepted) ET (encList Conservation.encWordRequest) := by
        dsimp only [ET, ES, DraftUOVSpendCall]; fun_prop
      exact ComputableInPolyTime.listAppend' hOld
        (ComputableInPolyTime.cons' hSpendReq (ComputableInPolyTime.const []))
    dsimp only [ES, DraftUOVSpendCall] at hAcc ⊢
    option_match_to_elim
    refine ComputableInPolyTime.optionElimWithInput (by fun_prop) (by fun_prop) ?_
    exact (ComputableInPolyTime.encoding_comp (by fun_prop)).prod
      (encIssuerState_mk_polyTime encP (by fun_prop) (by fun_prop) (by fun_prop) hAcc)
  exact (IsOraclePPTOn.query_take false hcreq hcap).map_with hpost

private theorem isOraclePPTOn_spendDraftUOVCommit
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) encNatPair encUnary)
    (htag : ComputableInPolyTime (fun p : List Bool × ℕ => tag p.1 p.2)
      Conservation.encTagPair encBits)
    (hbound : ComputableInPolyTime bound encUnary encNat) :
    IsOraclePPTOn
      (encProd (encProd (encProd (encProd (encProd encParamInput encBits) (encIssuerState encP))
        encDraftSpendRequest) encBits) (encProd (encOption encNat) encP))
      (encProd encBits (encIssuerState encP))
      (fun p : ((DraftUOVSpendCall PolicyState × List Bool) × (Option ℕ × PolicyState)) =>
        p.2.1.elim
          (pure (encSilentOption encSpendReply none, { p.1.1.1.2 with policyState := p.2.2 }))
          (fun refund =>
            if refund < bound p.1.1.1.1.1.1 then
              certifyDraftUOVQuery sigBound p.1.1.1.1.1.1 (tag p.1.1.2.changeCommitment refund)
                (.spend (p.1.1.2.toSpendRequest refund)) (encSilentOption encSpendReply none)
                { p.1.1.1.2 with policyState := p.2.2 } fun sig =>
                  (encSilentOption encSpendReply (some ⟨refund, sig⟩),
                    { p.1.1.1.2 with
                      policyState := p.2.2,
                      accepted := p.1.1.1.2.accepted ++ [.spend (p.1.1.2.toSpendRequest refund)] })
            else
              pure (encSilentOption encSpendReply none,
                { p.1.1.1.2 with policyState := p.2.2 }))) := by
  dsimp only [certifyDraftUOVQuery]
  let ES := encProd (encProd (encProd (encProd (encProd encParamInput encBits)
    (encIssuerState encP)) encDraftSpendRequest) encBits) (encProd (encOption encNat) encP)
  have hcond : ComputableInPolyTime (fun p :
      ((DraftUOVSpendCall PolicyState × List Bool) × (Option ℕ × PolicyState)) × ℕ =>
      decide (p.2 < bound p.1.1.1.1.1.1.1)) (encProd ES encNat) encBool :=
    ComputableInPolyTime.binary_lt' (.snd ES encNat)
      (hbound.comp (by dsimp only [ES, DraftUOVSpendCall]; fun_prop))
  exact IsOraclePPTOn.optionElim (by dsimp only [ES, DraftUOVSpendCall]; fun_prop)
    (by dsimp only [ES, DraftUOVSpendCall]; fun_prop)
    (IsOraclePPTOn.ite hcond (isOraclePPTOn_spendDraftUOVCommitThen sigBound tag hsigBound htag)
      (by dsimp only [ES, DraftUOVSpendCall]; fun_prop))

private theorem isOraclePPTOn_spendDraftUOVBranchHandler
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) encNatPair encUnary)
    (hdigestBound : ComputableInPolyTime digestBound encUnary encUnary)
    (hvq : ComputableInPolyTime (fun p => verifyQuery p.1.1 p.1.2 p.2.1 p.2.2)
      encVerifyQueryInput encBits)
    (hvc : ComputableInPolyTime (fun p => verifyCheck p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      encVerifyCheckInput encBool)
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × Conservation.ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      Conservation.encComArgs encBits)
    (htag : ComputableInPolyTime (fun p : List Bool × ℕ => tag p.1 p.2)
      Conservation.encTagPair encBits)
    {policyGrowth : ℕ → List Bool → ℕ} (hpolicy : policy.IsPPT policyGrowth)
    (hbound : ComputableInPolyTime bound encUnary encNat) :
    IsOraclePPTOn
      (encProd (encProd (encProd encParamInput encBits) (encIssuerState encP))
        encDraftSpendRequest)
      (encProd encBits (encIssuerState encP))
      (fun ⟨⟨⟨⟨n, ck⟩, spk⟩, st⟩, sreq⟩ =>
        spendDraftUOVBranchHandler sigBound digestBound verifyQuery verifyCheck com tag policy bound
          n spk ck sreq st) := by
  let EIn : DraftUOVSpendCall PolicyState ↪ List Bool :=
    encProd (encProd (encProd encParamInput encBits) (encIssuerState encP)) encDraftSpendRequest
  have hpre := computableInPolyTime_romDraftSpendPreCond (encP := encP) com bound hcom hbound
  have hmsg : ComputableInPolyTime (fun p : DraftUOVSpendCall PolicyState =>
      tag (com p.1.1.1.1 p.1.1.1.2 p.2.nullifier p.2.ctx p.2.oldCredit p.2.oldOpening)
        p.2.oldRefund) EIn encBits := by
    have hcom' : ComputableInPolyTime (fun p : DraftUOVSpendCall PolicyState =>
        com p.1.1.1.1 p.1.1.1.2 p.2.nullifier p.2.ctx p.2.oldCredit p.2.oldOpening)
        EIn encBits := by
      dsimp only [EIn, DraftUOVSpendCall]
      have hc : ComputableInPolyTime (fun p : DraftUOVSpendCall PolicyState =>
          (p.1.1.1, Conservation.ComInput.mk p.2.nullifier p.2.ctx p.2.oldCredit p.2.oldOpening))
          (encProd (encProd (encProd encParamInput encBits) (encIssuerState encP))
            encDraftSpendRequest)
          Conservation.encComArgs := by
        dsimp only [DraftUOVSpendCall]; fun_prop
      exact hcom.comp hc
    exact htag.comp (ComputableInPolyTime.prod hcom'
      (by dsimp only [EIn, DraftUOVSpendCall]; fun_prop))
  have hvqApp : ComputableInPolyTime (fun p : DraftUOVSpendCall PolicyState =>
      verifyQuery p.1.1.1.1 p.1.1.2
        (tag (com p.1.1.1.1 p.1.1.1.2 p.2.nullifier p.2.ctx p.2.oldCredit p.2.oldOpening)
          p.2.oldRefund) p.2.signature) EIn encBits := by
    have h1 : ComputableInPolyTime (fun p : DraftUOVSpendCall PolicyState => (p.1.1.1.1, p.1.1.2))
        EIn (encProd encUnary encBits) := by dsimp only [EIn, DraftUOVSpendCall]; fun_prop
    have h2 : ComputableInPolyTime (fun p : DraftUOVSpendCall PolicyState => p.2.signature)
        EIn encBits := by dsimp only [EIn, DraftUOVSpendCall]; fun_prop
    exact hvq.comp (h1.prod (hmsg.prod h2))
  have hvcApp : ComputableInPolyTime (fun p : DraftUOVSpendCall PolicyState × List Bool =>
      verifyCheck p.1.1.1.1.1 p.1.1.1.2
        (tag (com p.1.1.1.1.1 p.1.1.1.1.2 p.1.2.nullifier p.1.2.ctx p.1.2.oldCredit
          p.1.2.oldOpening) p.1.2.oldRefund) p.1.2.signature p.2)
      (encProd EIn encBits) encBool := by
    have h1 : ComputableInPolyTime (fun p : DraftUOVSpendCall PolicyState × List Bool =>
        (p.1.1.1.1.1, p.1.1.1.2)) (encProd EIn encBits) (encProd encUnary encBits) := by
      dsimp only [EIn, DraftUOVSpendCall]; fun_prop
    have h2 := hmsg.comp (.fst EIn encBits)
    have h3 : ComputableInPolyTime (fun p : DraftUOVSpendCall PolicyState × List Bool =>
        p.1.2.signature) (encProd EIn encBits) encBits := by
      dsimp only [EIn, DraftUOVSpendCall]; fun_prop
    exact hvc.comp ((h1.prod (h2.prod h3)).prod (.snd EIn encBits))
  have hqro : IsOraclePPTOn EIn encBits (fun p =>
      List.take (digestBound p.1.1.1.1) <$>
        ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool)
          (true, verifyQuery p.1.1.1.1 p.1.1.2
            (tag (com p.1.1.1.1 p.1.1.1.2 p.2.nullifier p.2.ctx p.2.oldCredit p.2.oldOpening)
              p.2.oldRefund) p.2.signature)) :=
    IsOraclePPTOn.query_take true hvqApp
      (hdigestBound.comp (g := fun p : DraftUOVSpendCall PolicyState => p.1.1.1.1)
        (by dsimp only [EIn, DraftUOVSpendCall]; fun_prop))
  have hchoose := (IsPPTOn.isOraclePPTOn (Operation := Bool) hpolicy.chooseRefund).preprocess
    (input := encProd EIn encBits) (prepare := fun p : DraftUOVSpendCall PolicyState × List Bool =>
      ((p.1.1.1.1.1, p.1.1.1.1.2), (p.1.2.ctx, p.1.2.nullifier, p.1.2.debit,
        p.1.2.changeCommitment), p.1.1.2.policyState))
    (by dsimp only [EIn, DraftUOVSpendCall]; fun_prop)
  dsimp only [spendDraftUOVBranchHandler]
  option_match_to_elim
  refine IsOraclePPTOn.cond hpre (IsOraclePPTOn.bind_with hqro ?_) (by fun_prop)
  refine IsOraclePPTOn.cond hvcApp (IsOraclePPTOn.bind_with hchoose ?_) (by fun_prop)
  exact isOraclePPTOn_spendDraftUOVCommit (encP := encP) sigBound tag bound hsigBound htag hbound

private theorem isOraclePPTOn_agreeDraftUOVBranchHandler
    {policyGrowth : ℕ → List Bool → ℕ} (hpolicy : policy.IsPPT policyGrowth) :
    IsOraclePPTOn (Operation := Bool)
      (encProd (encProd encParamInput (encIssuerState encP)) encWordPair)
      (encProd encBits (encIssuerState encP))
      (fun x : ((ℕ × List Bool) × BridgeSt PolicyState) × (List Bool × List Bool) =>
        (fun res => match res.1 with
          | none => (encSilentOption encIssueAgreement none, { x.1.2 with policyState := res.2 })
          | some amt =>
              (encSilentOption encIssueAgreement (some ⟨x.1.2.pending.length, amt⟩),
                { x.1.2 with
                  policyState := res.2, pending := x.1.2.pending ++ [⟨x.2.1, amt⟩] })) <$>
          ProbOracleComp.sample
            (((policy.policy x.1.1.1 x.1.1.2).agreeIssue x.2.1 x.2.2).run x.1.2.policyState)) := by
  have hsamp := (IsPPTOn.isOraclePPTOn (Operation := Bool) hpolicy.agreeIssue).preprocess
    (input := encProd (encProd encParamInput (encIssuerState encP)) encWordPair)
    (prepare := fun x : ((ℕ × List Bool) × BridgeSt PolicyState) × (List Bool × List Bool) =>
      (x.1.1, x.2, x.1.2.policyState))
    (by fun_prop)
  option_match_to_elim
  exact hsamp.map_with (by fun_prop)

private theorem isOraclePPTOn_romDraftBridgeHandlerWord
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) encNatPair encUnary)
    (hdigestBound : ComputableInPolyTime digestBound encUnary encUnary)
    (hvq : ComputableInPolyTime (fun p => verifyQuery p.1.1 p.1.2 p.2.1 p.2.2)
      encVerifyQueryInput encBits)
    (hvc : ComputableInPolyTime (fun p => verifyCheck p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      encVerifyCheckInput encBool)
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × Conservation.ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      Conservation.encComArgs encBits)
    (htag : ComputableInPolyTime (fun p : List Bool × ℕ => tag p.1 p.2)
      Conservation.encTagPair encBits)
    {policyGrowth : ℕ → List Bool → ℕ} (hpolicy : policy.IsPPT policyGrowth)
    (hbound : ComputableInPolyTime bound encUnary encNat) :
    IsOraclePPTOn
      (encHandlerCall encParamInput (encFinEnum Bool) (encIssuerState encP))
      (encProd encBits (encIssuerState encP))
      (fun ⟨caller, req, st⟩ =>
        romDraftBridgeHandlerWord sigBound digestBound verifyQuery verifyCheck com tag policy bound
          caller.1 caller.2 req st) := by
  let EC : DraftUOVHandlerCall PolicyState ↪ List Bool :=
    encProd encParamInput (encProd (encProd (encFinEnum Bool) encBits) (encIssuerState encP))
  have hp2 : ComputableInPolyTime (fun p : DraftUOVHandlerCall PolicyState => p.2.1)
      EC (encProd (encFinEnum Bool) encBits) :=
    (ComputableInPolyTime.fst (encProd (encFinEnum Bool) encBits) (encIssuerState encP)).comp
      (ComputableInPolyTime.snd encParamInput _)
  have hreqBit : ComputableInPolyTime (fun p : DraftUOVHandlerCall PolicyState => p.2.1.1)
      EC encBool :=
    (show ComputableInPolyTime id (encFinEnum Bool) encBool from
      ComputableInPolyTime.of_finite id).comp
      ((ComputableInPolyTime.fst (encFinEnum Bool) encBits).comp hp2)
  have hqReq : ComputableInPolyTime (fun p : DraftUOVHandlerCall PolicyState => p.2.1.2)
      EC encBits := (ComputableInPolyTime.snd (encFinEnum Bool) encBits).comp hp2
  have hp1 : ComputableInPolyTime (fun p : DraftUOVHandlerCall PolicyState => p.1)
      EC encParamInput := ComputableInPolyTime.fst encParamInput _
  have hst : ComputableInPolyTime (fun p : DraftUOVHandlerCall PolicyState => p.2.2)
      EC (encIssuerState encP) :=
    (ComputableInPolyTime.snd (encProd (encFinEnum Bool) encBits) (encIssuerState encP)).comp
      (ComputableInPolyTime.snd encParamInput _)
  have hqLim : ComputableInPolyTime (fun p : DraftUOVHandlerCall PolicyState =>
      digestBound p.1.1) EC encUnary :=
    hdigestBound.comp ((ComputableInPolyTime.fst encUnary encBits).comp hp1)
  have hro : IsOraclePPTOn EC (encProd encBits (encIssuerState encP)) (fun ⟨caller, req, st⟩ =>
      (·, st) <$> (List.take (digestBound caller.1) <$>
        ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (true, req.2))) :=
    (IsOraclePPTOn.query_take true hqReq hqLim).map_with
      ((ComputableInPolyTime.snd EC encBits).prod (hst.comp (.fst EC encBits)))
  dsimp only [romDraftBridgeHandlerWord, encHandlerCall]
  refine IsOraclePPTOn.cond hreqBit hro ?_
  have hqDec : ComputableInPolyTime
      (fun p : DraftUOVHandlerCall PolicyState => draftQueryDecoder.decode p.2.1.2)
      EC encDraftQuery :=
    draftQueryDecoder.computableInPolyTime.comp hqReq
  have hpkck : ComputableInPolyTime
      (fun p : DraftUOVHandlerCall PolicyState => wordPairDecoder.decode p.1.2) EC encWordPair :=
    wordPairDecoder.computableInPolyTime.comp ((ComputableInPolyTime.snd encUnary encBits).comp hp1)
  have hpar : ComputableInPolyTime (fun p : DraftUOVHandlerCall PolicyState =>
      (p.1.1, (wordPairDecoder.decode p.1.2).2)) EC encParamInput :=
    ((ComputableInPolyTime.fst encUnary encBits).comp hp1).prod
      ((ComputableInPolyTime.snd encBits encBits).comp hpkck)
  refine isOraclePPTOn_draftUOVQueryCases hqDec ?_ ?_ ?_
  · exact (isOraclePPTOn_agreeDraftUOVBranchHandler (encP := encP) policy hpolicy).preprocess
      ((hpar.comp (.fst EC encWordPair)).prod (hst.comp (.fst EC encWordPair)) |>.prod
        (.snd EC encWordPair))
  · exact (isOraclePPTOn_issueDraftUOVBranchHandler (encP := encP) sigBound com tag bound
      hsigBound hcom htag hbound).preprocess
      ((hpar.comp (.fst EC encDraftIssueRequest)).prod
        (hst.comp (.fst EC encDraftIssueRequest)) |>.prod (.snd EC encDraftIssueRequest))
  · exact (isOraclePPTOn_spendDraftUOVBranchHandler sigBound digestBound verifyQuery verifyCheck
      com tag policy bound hsigBound hdigestBound hvq hvc hcom htag hpolicy hbound).preprocess
      (((hpar.comp (.fst EC encDraftSpendRequest)).prod
          ((ComputableInPolyTime.fst encBits encBits).comp (hpkck.comp
            (.fst EC encDraftSpendRequest))) |>.prod
        (hst.comp (.fst EC encDraftSpendRequest))).prod (.snd EC encDraftSpendRequest))

end HandlerPPT

private theorem mem_support_certifyDraftUOVQuery {PolicyState : Type}
    {sigBound : ℕ → ℕ → ℕ} {n : ℕ} {tgt : List Bool} {creq : WordReq}
    {noneReply : List Bool} {rejSt : BridgeSt PolicyState}
    {commit : List Bool → List Bool × BridgeSt PolicyState}
    {res : List Bool × BridgeSt PolicyState}
    (h : res ∈ OracleComp.support
      (certifyDraftUOVQuery sigBound n tgt creq noneReply rejSt commit)) :
    res = (noneReply, rejSt) ∨ ∃ sig, res = commit sig := by
  supp_cases h [certifyDraftUOVQuery, OracleComp.support] with ⟨raw, -, rfl⟩
  cases (Decoder.option Decoder.bits).decode raw with
  | none => exact .inl rfl
  | some sig => exact .inr ⟨sig, rfl⟩

private theorem agreeIssue_step_inv {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    {policy : WordIssuerPolicy PolicyState encP} {policyGrowth : ℕ → List Bool → ℕ}
    (hpolicy : policy.IsPPT policyGrowth)
    {aC aD gC gD qDecBound pDecBound maxPst pStep polIn ticketMax maxOut rMax k : ℕ}
    {a : DraftUOVCaller PolicyState} {st : BridgeSt PolicyState}
    (hckLen : (wordPairDecoder.decode a.1.2).2.length ≤ pDecBound)
    (hpstLen : (encP st.policyState).length ≤ (encP a.2).length + k * pStep)
    (hpstMax : (encP st.policyState).length ≤ maxPst)
    (hpendMem : ∀ t ∈ st.pending, (encAgreedTicket t).length ≤ ticketMax)
    (hpStep : pStep = gC * (2 * (encProd encParamInput encP a).length + 2 * qDecBound + 2) ^ gD)
    (hpolIn : polIn =
      2 * (encProd encParamInput encP a).length + 2 * pDecBound + 2 * qDecBound + 2 * maxPst + 10)
    (hticket : ticketMax = 2 * qDecBound + 2 * (aC * polIn ^ aD + rMax) + 2)
    (hpgBound : ∀ p : ℕ × List Bool,
      policyGrowth p.1 p.2 ≤ gC * ((encParamInput p).length + 1) ^ gD)
    (hagreeLen : ∀ p : (ℕ × List Bool) × (List Bool × List Bool) × PolicyState,
      ∀ y ∈ (ProbComp.eval (((policy.policy p.1.1 p.1.2).agreeIssue p.2.1.1 p.2.1.2).run
        p.2.2)).support,
      (encProd (encSilentOption encNat) encP y).length ≤
        aC * ((encProd encParamInput (encProd (encProd encBits encBits) encP) p).length + 1) ^ aD)
    (ctx hint : List Bool) (hqdec : (encProd encBits encBits (ctx, hint)).length + 1 ≤ qDecBound)
    {res : List Bool × BridgeSt PolicyState}
    (hres : res ∈ OracleComp.support (
      (fun res : Option ℕ × PolicyState => match res.1 with
        | none => (encSilentOption encIssueAgreement none, { st with policyState := res.2 })
        | some amt =>
            (encSilentOption encIssueAgreement (some ⟨st.pending.length, amt⟩),
              { st with policyState := res.2, pending := st.pending ++ [⟨ctx, amt⟩] })) <$>
      ProbOracleComp.sample (spec := fun _ : Bool × List Bool => List Bool)
        (((policy.policy a.1.1 (wordPairDecoder.decode a.1.2).2).agreeIssue ctx hint).run
          st.policyState)))
    (hmaxOut : maxOut =
      2 * pStep + 8 * ticketMax + 8 * qDecBound + 4 * (aC * polIn ^ aD + rMax) + 40) :
    ((encP res.2.policyState).length ≤ (encP a.2).length + (k + 1) * pStep ∧
      ∀ t ∈ res.2.pending, (encAgreedTicket t).length ≤ ticketMax) ∧
    (encIssuerState encP res.2).length ≤ (encIssuerState encP st).length + maxOut := by
  supp_cases hres [OracleComp.support] with ⟨polRes, hpolS, rfl⟩
  have hpol := (ProbOracleComp.support_sample _).subset hpolS
  rcases polRes with ⟨_ | amt, pst'⟩
  · have hg : policyGrowth a.1.1 (encProd encBits encBits (ctx, hint)) ≤ pStep :=
      (hpgBound (a.1.1, encProd encBits encBits (ctx, hint))).trans (by
        subst hpStep; gcongr gC * ?_ ^ gD; enc_len at hqdec ⊢)
    have hgr := hpolicy.agreeIssue_state_le _ _ ctx hint _ (none, pst') hpol
    dsimp only at hgr
    exact ⟨⟨by dsimp only; rw [Nat.succ_mul]; omega, hpendMem⟩,
      by subst hmaxOut; enc_len [encIssuerState_apply]⟩
  · have hg : policyGrowth a.1.1 (encProd encBits encBits (ctx, hint)) ≤ pStep :=
      (hpgBound (a.1.1, encProd encBits encBits (ctx, hint))).trans (by
        subst hpStep; gcongr gC * ?_ ^ gD; enc_len at hqdec ⊢)
    have hgr := hpolicy.agreeIssue_state_le _ _ ctx hint _ (some amt, pst') hpol
    have harg : (encProd encParamInput (encProd (encProd encBits encBits) encP)
        ((a.1.1, (wordPairDecoder.decode a.1.2).2), (ctx, hint), st.policyState)).length + 1 ≤
        polIn := by
      subst hpolIn; enc_len at hqdec hckLen hpstMax ⊢
    have hout := (hagreeLen ((a.1.1, (wordPairDecoder.decode a.1.2).2), (ctx, hint), st.policyState)
      (some amt, pst') hpol).trans (Nat.mul_le_mul_left aC (Nat.pow_le_pow_left harg aD))
    dsimp only at hgr hout
    have htick : (encAgreedTicket ⟨ctx, amt⟩).length ≤ ticketMax := by
      subst hticket; enc_len [encAgreedTicket_apply] at hqdec hout ⊢
    have := length_encList_append_singleton encAgreedTicket st.pending ⟨ctx, amt⟩
    exact ⟨⟨by dsimp only; rw [Nat.succ_mul]; omega, fun t ht =>
      (List.mem_append.1 ht).elim (hpendMem t) fun h => List.mem_singleton.1 h ▸ htick⟩,
      by subst hmaxOut; enc_len [encIssuerState_apply]⟩

private theorem spend_step_inv {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    {sigBound : ℕ → ℕ → ℕ} {digestBound : ℕ → ℕ}
    {verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool}
    {verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool}
    {com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool}
    {tag : List Bool → ℕ → List Bool}
    {policy : WordIssuerPolicy PolicyState encP} {bound : ℕ → ℕ}
    {policyGrowth : ℕ → List Bool → ℕ} (hpolicy : policy.IsPPT policyGrowth)
    {rC rD gC gD qDecBound pDecBound maxPst pStep polIn ticketMax maxOut aMax k : ℕ}
    {a : DraftUOVCaller PolicyState} {st : BridgeSt PolicyState}
    (hckLen : (wordPairDecoder.decode a.1.2).2.length ≤ pDecBound)
    (hpstLen : (encP st.policyState).length ≤ (encP a.2).length + k * pStep)
    (hpstMax : (encP st.policyState).length ≤ maxPst)
    (hpendMem : ∀ t ∈ st.pending, (encAgreedTicket t).length ≤ ticketMax)
    (hpStep : pStep = gC * (2 * (encProd encParamInput encP a).length + 2 * qDecBound + 2) ^ gD)
    (hpolIn : polIn =
      2 * (encProd encParamInput encP a).length + 2 * pDecBound +
        2 * qDecBound + 2 * maxPst + 10)
    (hpgBound : ∀ p : ℕ × List Bool,
      policyGrowth p.1 p.2 ≤ gC * ((encParamInput p).length + 1) ^ gD)
    (hrefundLen : ∀ p : (ℕ × List Bool) × (List Bool × List Bool × ℕ × List Bool) × PolicyState,
      ∀ y ∈ (ProbComp.eval (((policy.policy p.1.1 p.1.2).chooseRefund
        p.2.1.1 p.2.1.2.1 p.2.1.2.2.1 p.2.1.2.2.2).run p.2.2)).support,
      (encProd (encSilentOption encNat) encP y).length ≤
        rC * ((encProd encParamInput (encProd (encProd encBits (encProd encBits
          (encProd encNat encBits))) encP) p).length + 1) ^ rD)
    (sreq : DraftSpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (hqdec : (encDraftSpendRequest sreq).length + 1 ≤ qDecBound)
    {res : List Bool × BridgeSt PolicyState}
    (hres : res ∈ OracleComp.support (spendDraftUOVBranchHandler sigBound digestBound verifyQuery
      verifyCheck com tag policy bound a.1.1 (wordPairDecoder.decode a.1.2).1
      (wordPairDecoder.decode a.1.2).2 sreq st))
    (hmaxOut : maxOut =
      2 * pStep + 8 * ticketMax + 8 * qDecBound + 4 * (aMax + rC * polIn ^ rD) + 40) :
    ((encP res.2.policyState).length ≤ (encP a.2).length + (k + 1) * pStep ∧
      ∀ t ∈ res.2.pending, (encAgreedTicket t).length ≤ ticketMax) ∧
    (encIssuerState encP res.2).length ≤ (encIssuerState encP st).length + maxOut := by
  by_cases hpre : romDraftSpendPreCond (com a.1.1 (wordPairDecoder.decode a.1.2).2) (bound a.1.1)
      sreq st.accepted = true
  · simp only [spendDraftUOVBranchHandler, hpre, ↓reduceIte] at hres
    supp_cases hres [OracleComp.support] with ⟨d, _, hres⟩
    rcases hres with ⟨hok, polRes, hpolS, hres⟩ | ⟨hnok, rfl⟩
    · have hpol := (ProbOracleComp.support_sample _).subset hpolS
      rcases polRes with ⟨_ | refund, pst'⟩
      · have hargG : (encParamInput (a.1.1, encProd encBits
            (encProd encBits (encProd encNat encBits))
            (sreq.ctx, sreq.nullifier, sreq.debit, sreq.changeCommitment))).length + 1 ≤
            2 * (encProd encParamInput encP a).length + 2 * qDecBound + 2 := by
          enc_len [encDraftSpendRequest_apply] at hqdec ⊢
        have hg : policyGrowth a.1.1 (encProd encBits (encProd encBits (encProd encNat encBits))
            (sreq.ctx, sreq.nullifier, sreq.debit, sreq.changeCommitment)) ≤ pStep :=
          (hpgBound (a.1.1, encProd encBits (encProd encBits (encProd encNat encBits))
            (sreq.ctx, sreq.nullifier, sreq.debit, sreq.changeCommitment))).trans (by
            subst hpStep
            exact Nat.mul_le_mul_left gC (Nat.pow_le_pow_left hargG gD))
        have hgr := hpolicy.chooseRefund_state_le _ _ _ _ _ _ _ (none, pst') hpol
        dsimp only at hgr
        obtain rfl : res = (encSilentOption encSpendReply none, { st with policyState := pst' }) :=
          by supp_cases hres [OracleComp.support]; rfl
        exact ⟨⟨by dsimp only; rw [Nat.succ_mul]; omega, hpendMem⟩,
          by subst hmaxOut; enc_len [encIssuerState_apply]⟩
      · have hargG : (encParamInput (a.1.1, encProd encBits
            (encProd encBits (encProd encNat encBits))
            (sreq.ctx, sreq.nullifier, sreq.debit, sreq.changeCommitment))).length + 1 ≤
            2 * (encProd encParamInput encP a).length + 2 * qDecBound + 2 := by
          enc_len [encDraftSpendRequest_apply] at hqdec ⊢
        have hg : policyGrowth a.1.1 (encProd encBits (encProd encBits (encProd encNat encBits))
            (sreq.ctx, sreq.nullifier, sreq.debit, sreq.changeCommitment)) ≤ pStep :=
          (hpgBound (a.1.1, encProd encBits (encProd encBits (encProd encNat encBits))
            (sreq.ctx, sreq.nullifier, sreq.debit, sreq.changeCommitment))).trans (by
            subst hpStep
            exact Nat.mul_le_mul_left gC (Nat.pow_le_pow_left hargG gD))
        have hgr := hpolicy.chooseRefund_state_le _ _ _ _ _ _ _ (some refund, pst') hpol
        have harg : (encProd encParamInput
            (encProd (encProd encBits (encProd encBits (encProd encNat encBits))) encP)
            ((a.1.1, (wordPairDecoder.decode a.1.2).2),
              (sreq.ctx, sreq.nullifier, sreq.debit, sreq.changeCommitment),
              st.policyState)).length + 1 ≤ polIn := by
          subst hpolIn; enc_len [encDraftSpendRequest_apply] at hqdec hckLen hpstMax ⊢
        have hout := (hrefundLen ((a.1.1, (wordPairDecoder.decode a.1.2).2),
          (sreq.ctx, sreq.nullifier, sreq.debit, sreq.changeCommitment), st.policyState)
          (some refund, pst') hpol).trans (Nat.mul_le_mul_left rC (Nat.pow_le_pow_left harg rD))
        dsimp only at hgr hout hres
        split_ifs at hres with hlt
        · rcases mem_support_certifyDraftUOVQuery hres with rfl | ⟨sig, rfl⟩
          · exact ⟨⟨by dsimp only; rw [Nat.succ_mul]; omega, hpendMem⟩,
              by subst hmaxOut; enc_len [encIssuerState_apply]⟩
          · have := length_encList_append_singleton Conservation.encWordRequest st.accepted
              (.spend (sreq.toSpendRequest refund))
            exact ⟨⟨by dsimp only; rw [Nat.succ_mul]; omega, hpendMem⟩, by
              subst hmaxOut
              enc_len [encIssuerState_apply, Conservation.encRequestLog,
                Conservation.encWordRequest, Conservation.encRequestSum, Conservation.requestEquiv,
                Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk,
                Conservation.encSpendRequest_apply, DraftSpendRequest.toSpendRequest,
                encDraftSpendRequest_apply] at hqdec hout this ⊢⟩
        · obtain rfl : res =
              (encSilentOption encSpendReply none, { st with policyState := pst' }) := by
            supp_cases hres [OracleComp.support]; rfl
          exact ⟨⟨by dsimp only; rw [Nat.succ_mul]; omega, hpendMem⟩,
            by subst hmaxOut; enc_len [encIssuerState_apply]⟩
    · exact ⟨⟨by dsimp only; rw [Nat.succ_mul]; omega, hpendMem⟩, Nat.le_add_right _ _⟩
  · simp only [spendDraftUOVBranchHandler, hpre, Bool.false_eq_true, ↓reduceIte] at hres
    obtain rfl : res = (encSilentOption encSpendReply none, st) := by
      supp_cases hres [OracleComp.support]; rfl
    exact ⟨⟨by dsimp only; rw [Nat.succ_mul]; omega, hpendMem⟩, Nat.le_add_right _ _⟩

private theorem issue_step_inv {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    {sigBound : ℕ → ℕ → ℕ}
    {com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool}
    {tag : List Bool → ℕ → List Bool} {bound : ℕ → ℕ}
    {qDecBound pStep ticketMax maxOut polMax k : ℕ}
    {a : DraftUOVCaller PolicyState} {st : BridgeSt PolicyState}
    (hpstLen : (encP st.policyState).length ≤ (encP a.2).length + k * pStep)
    (hpendMem : ∀ t ∈ st.pending, (encAgreedTicket t).length ≤ ticketMax)
    (ireq : DraftIssueRequest (List Bool) (List Bool) (List Bool))
    (hqdec : (encDraftIssueRequest ireq).length + 1 ≤ qDecBound)
    {res : List Bool × BridgeSt PolicyState}
    (hres : res ∈ OracleComp.support (issueDraftUOVBranchHandler sigBound com tag bound a.1.1
      (wordPairDecoder.decode a.1.2).2 ireq st))
    (hmaxOut : maxOut = 2 * pStep + 8 * ticketMax + 8 * qDecBound + 4 * polMax + 40) :
    ((encP res.2.policyState).length ≤ (encP a.2).length + (k + 1) * pStep ∧
      ∀ t ∈ res.2.pending, (encAgreedTicket t).length ≤ ticketMax) ∧
    (encIssuerState encP res.2).length ≤ (encIssuerState encP st).length + maxOut := by
  have hkeep : ((encP st.policyState).length ≤ (encP a.2).length + (k + 1) * pStep ∧
      ∀ t ∈ st.pending, (encAgreedTicket t).length ≤ ticketMax) ∧
      (encIssuerState encP st).length ≤ (encIssuerState encP st).length + maxOut :=
    ⟨⟨by rw [Nat.succ_mul]; omega, hpendMem⟩, Nat.le_add_right _ _⟩
  cases hacc : acceptDraftIssue (com a.1.1 (wordPairDecoder.decode a.1.2).2) (bound a.1.1) ireq
      st with
  | none => supp_cases hres [issueDraftUOVBranchHandler, hacc, OracleComp.support]; exact hkeep
  | some creq =>
    simp only [issueDraftUOVBranchHandler, hacc] at hres
    rcases mem_support_certifyDraftUOVQuery hres with rfl | ⟨sig, rfl⟩
    · exact hkeep
    · obtain ⟨agreed, hagMem, rfl⟩ := exists_of_acceptDraftIssue_eq_some hacc
      have htickA := hpendMem agreed hagMem
      have := length_encList_append_singleton Conservation.encWordRequest st.accepted
        (.issue ⟨agreed.ctx, agreed.amount, ireq.commitment, ireq.nullifier, ireq.opening⟩)
      exact ⟨hkeep.1, by
        subst hmaxOut
        enc_len [encIssuerState_apply, Conservation.encRequestLog, Conservation.encWordRequest,
          Conservation.encRequestSum, Conservation.requestEquiv, Function.Embedding.trans_apply,
          Equiv.coe_toEmbedding, Equiv.coe_fn_mk, Conservation.encIssueRequest_apply,
          encAgreedTicket_apply, encDraftIssueRequest_apply] at htickA hqdec this ⊢⟩

/-- `romDraftBridgeAdversaryWord` is uniform strict oracle PPT whenever `sigBound`, `digestBound`,
`verifyQuery`, `verifyCheck`, `com`, `tag`, `policy`, `bound`, and `A` are efficient. -/
theorem isOraclePPT_romDraftBridgeAdversaryWord {PolicyState : Type}
    {encP : PolicyState ↪ List Bool}
    {sigBound : ℕ → ℕ → ℕ}
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      encNatPair encUnary)
    {digestBound : ℕ → ℕ}
    (hdigestBound : ComputableInPolyTime digestBound encUnary encUnary)
    {verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool}
    (hvq : ComputableInPolyTime (fun p => verifyQuery p.1.1 p.1.2 p.2.1 p.2.2)
      encVerifyQueryInput encBits)
    {verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool}
    (hvc : ComputableInPolyTime (fun p => verifyCheck p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      encVerifyCheckInput encBool)
    {com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool}
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × Conservation.ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      Conservation.encComArgs encBits)
    {tag : List Bool → ℕ → List Bool}
    (htag : ComputableInPolyTime (fun p : List Bool × ℕ => tag p.1 p.2)
      Conservation.encTagPair encBits)
    {policy : WordIssuerPolicy PolicyState encP} {policyGrowth : ℕ → List Bool → ℕ}
    (hpolicy : policy.IsPPT policyGrowth)
    {bound : ℕ → ℕ} (hbound : ComputableInPolyTime bound encUnary encNat)
    {A : WordDraftROMExtractedAdversary} (hA : IsOraclePPT encBits A) :
    IsOraclePPT encBits
      (romDraftBridgeAdversaryWord sigBound digestBound verifyQuery verifyCheck com tag policy
        bound A) := by
  let encCaller : DraftUOVCaller PolicyState ↪ List Bool := encProd encParamInput encP
  let encSt : BridgeSt PolicyState ↪ List Bool := encIssuerState encP
  obtain ⟨qC, qD, hqb⟩ := hA.query_bounds
  obtain ⟨pc, pd, hkeysBound⟩ := wordPairDecoder.computableInPolyTime.polyBounded_length.exists_le
  obtain ⟨dc, dd, hdecBound⟩ := draftQueryDecoder.computableInPolyTime.polyBounded_length.exists_le
  obtain ⟨gC, gD, hpgBound⟩ := hpolicy.policyGrowth_polyBounded.exists_le
  obtain ⟨aC, aD, hagreeLen⟩ := hpolicy.agreeIssue.length_le
  obtain ⟨rC, rD, hrefundLen⟩ := hpolicy.chooseRefund.length_le
  let Q (a : DraftUOVCaller PolicyState) : ℕ := qC * (a.1.1 + a.1.2.length + 2) ^ qD
  let qDecBound (a : DraftUOVCaller PolicyState) : ℕ := dc * (Q a + 1) ^ dd
  let pDecBound (a : DraftUOVCaller PolicyState) : ℕ := pc * ((encCaller a).length + 1) ^ pd
  let pStep (a : DraftUOVCaller PolicyState) : ℕ :=
    gC * (2 * (encCaller a).length + 2 * qDecBound a + 2) ^ gD
  let maxPst (a : DraftUOVCaller PolicyState) : ℕ := (encCaller a).length + Q a * pStep a
  let polIn (a : DraftUOVCaller PolicyState) : ℕ :=
    2 * (encCaller a).length + 2 * pDecBound a + 2 * qDecBound a + 2 * maxPst a + 10
  let polMax (a : DraftUOVCaller PolicyState) : ℕ := aC * polIn a ^ aD + rC * polIn a ^ rD
  let ticketMax (a : DraftUOVCaller PolicyState) : ℕ := 2 * qDecBound a + 2 * polMax a + 2
  let maxOut (a : DraftUOVCaller PolicyState) : ℕ :=
    2 * pStep a + 8 * ticketMax a + 8 * qDecBound a + 4 * polMax a + 40
  let inv (a : DraftUOVCaller PolicyState) (k : ℕ) (st : BridgeSt PolicyState) : Prop :=
    (encP st.policyState).length ≤ (encP a.2).length + k * pStep a ∧
    ∀ t ∈ st.pending, (encAgreedTicket t).length ≤ ticketMax a
  rw [IsOraclePPT]; dsimp only [romDraftBridgeAdversaryWord]; simp only [bind_pure_comp]
  refine ((IsPPTOn.isOraclePPTOn hpolicy.init).preprocess
    (prepare := fun p : ℕ × List Bool => (p.1, (wordPairDecoder.decode p.2).2))
    (by fun_prop)).bind_with
      ((hA.on.run_interpret_preprocess_open_of_budget (input := encCaller)
        (operationEncoding := encFinEnum Bool) (stateEncoding := encSt)
        (handler := fun a =>
          romDraftBridgeHandlerWord sigBound digestBound verifyQuery verifyCheck com tag policy
            bound a.1.1 a.1.2)
        (prepare := fun a => a.1) (initial := fun a => ⟨a.2, [], [], []⟩) (budget := Q)
        (growth := maxOut) (.fst _ _)
        ((isOraclePPTOn_romDraftBridgeHandlerWord sigBound digestBound verifyQuery verifyCheck com
          tag policy bound hsigBound hdigestBound hvq hvc hcom htag hpolicy hbound).preprocess
          (prepare := fun p : DraftUOVCaller PolicyState ×
            (Bool × List Bool) × BridgeSt PolicyState => (p.1.1, p.2.1, p.2.2))
          (by dsimp only [encHandlerCall]; fun_prop))
        (encIssuerState_mk_polyTime encP (.snd _ _) (.const []) (.const []) (.const []))
        (by dsimp only [Q, encCaller, encParamInput]; fun_prop)
        (fun a => (hqb a.1.1 a.1.2).1) (fun a => (hqb a.1.1 a.1.2).2) inv
        (fun a => ⟨by simp, fun _ h => by cases h⟩) (by growth_poly) ?_).map
        (ComputableInPolyTime.fst encBits encSt))
  intro a k req st hk hreq ⟨hpstLen, hpendMem⟩ res hres
  have hcaller : (encCaller a).length = 2 * (2 * a.1.1 + 1 + a.1.2.length) + 1 +
      (encP a.2).length := by dsimp only [encCaller, encParamInput]; enc_len
  have hckLen : (wordPairDecoder.decode a.1.2).2.length ≤ pDecBound a :=
    le_trans (by dsimp only [encWordPair]; enc_len) ((hkeysBound a.1.2).trans
      (by dsimp only [pDecBound]; gcongr pc * ?_ ^ pd; simp only [encBits_apply]; omega))
  cases hrop : req.1
  · have hqdec : (encDraftQuery (draftQueryDecoder.decode req.2)).length ≤ qDecBound a :=
      (hdecBound req.2).trans (by
        dsimp only [qDecBound]; gcongr dc * ?_ ^ dd; simp only [encBits_apply]; omega)
    have hpstMax : (encP st.policyState).length ≤ maxPst a :=
      hpstLen.trans (by have := Nat.mul_le_mul_right (pStep a) hk.le; dsimp only [maxPst]; omega)
    cases hq : draftQueryDecoder.decode req.2 <;>
      simp only [hq, encDraftQuery, draftQueryEquiv, Function.Embedding.trans_apply,
        Equiv.coe_toEmbedding, Equiv.coe_fn_mk, encSum_inl, encSum_inr,
        List.length_cons] at hqdec <;>
      simp only [romDraftBridgeHandlerWord, hrop, Bool.false_eq_true, ↓reduceIte, hq] at hres
    · exact agreeIssue_step_inv hpolicy hckLen hpstLen hpstMax hpendMem rfl rfl rfl
        hpgBound hagreeLen _ _ hqdec hres rfl
    · exact issue_step_inv hpstLen hpendMem _ (by omega) hres rfl
    · exact spend_step_inv hpolicy hckLen hpstLen hpstMax hpendMem rfl rfl
        hpgBound hrefundLen _ (by omega) hres rfl
  · supp_cases hres [romDraftBridgeHandlerWord, hrop, OracleComp.support] with ⟨_, -, rfl⟩
    exact ⟨⟨by dsimp only; rw [Nat.succ_mul]; omega, hpendMem⟩,
      Nat.le_add_right _ _⟩

/-! ### Exact PMF law equalities and asymptotic word-level conservation theorems -/

private theorem eval_verify_of_hverify {SK : Type} {Digest : Type}
    [Fintype Digest] [Nonempty Digest]
    (digestEncoding : Digest ↪ List Bool)
    (scheme : ROMSignature.Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) Digest)
    (verifyQuery : List Bool → List Bool → List Bool → List Bool)
    (verifyCheck : List Bool → List Bool → List Bool → List Bool → Bool)
    (hverify : ∀ pk m sig,
      scheme.verify pk m sig = (do
        let d ← OracleComp.query (verifyQuery pk m sig)
        pure (verifyCheck pk m sig (digestEncoding d))))
    (pk m sig : List Bool) (cache : List (List Bool × Digest)) :
    ((OracleComp.interpret (ROMSignature.oracle Digest) (scheme.verify pk m sig)).run cache) =
      ((ROMSignature.oracle Digest (verifyQuery pk m sig)).run cache).map
        (fun (d, cache') => (verifyCheck pk m sig (digestEncoding d), cache')) := by
  rw [hverify pk m sig]
  simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
    OracleComp.interpret_pure, StateT.run_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.map, Function.comp_def]

private theorem certifyDraftUOVQuery_eq {SK : Type} {Digest : Type}
    [Fintype Digest] [Nonempty Digest]
    {PolicyState : Type}
    (digestEncoding : Digest ↪ List Bool)
    (sigBound : ℕ → ℕ → ℕ)
    (com : List Bool → List Bool → ℕ → List Bool → List Bool)
    (tag : List Bool → ℕ → List Bool)
    (scheme : ROMSignature.Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) Digest)
    (n : ℕ) (keys : List Bool × SK)
    (hsigBound : ∀ msg coins, coins ∈ (scheme.signCoins keys.2 msg).support →
      ∀ cache sig cache',
        (sig, cache') ∈ ((OracleComp.interpret (ROMSignature.oracle Digest)
          (scheme.sign keys.2 msg coins)).run cache).support →
        sig.length ≤ sigBound n msg.length)
    (noneReply : List Bool) (creq : WordReq) (rejSt : BridgeSt PolicyState)
    (commit : List Bool → List Bool × BridgeSt PolicyState)
    (cache : List (List Bool × Digest)) (acc : List WordReq)
    (hreq : acc = rejSt.accepted)
    (hpre : match creq with
      | .issue ir => decide (com ir.nullifier ir.ctx ir.amount ir.opening = ir.commitment) = true
      | .spend sr =>
          (decide (com sr.newNullifier sr.ctx sr.newCredit sr.newOpening = sr.changeCommitment) &&
            decide (sr.oldCredit + sr.oldRefund = sr.newCredit + sr.debit) &&
            !Conservation.hasSpentNullifier acc sr.ctx sr.nullifier) = true)
    (hverifySpend : match creq with
      | .issue _ => True
      | .spend sr =>
          ((OracleComp.interpret (ROMSignature.oracle Digest)
            (scheme.verify keys.1 (tag (com sr.nullifier sr.ctx sr.oldCredit sr.oldOpening)
              sr.oldRefund) sr.signature)).run cache) = PMF.pure (true, cache))
    (hacc : ∀ σ, (commit σ).2.accepted = rejSt.accepted ++ [creq]) :
    (ProbOracleComp.runWith
      (fun (req : Bool × List Bool) (s : List (List Bool × Digest) × List WordReq) =>
        if req.1 then
          ProbOracleComp.runWith
            (romExtractedIssuerHandler com (pairROMScheme scheme tag) keys)
            (⇑digestEncoding <$> ProbOracleComp.query (Sum.inr req.2)) s
        else
          ProbOracleComp.runWith
            (romExtractedIssuerHandler com (pairROMScheme scheme tag) keys)
            (⇑(encSilentOption encBits) <$>
              ProbOracleComp.query (Sum.inl (Conservation.wordRequestDecoder.decode req.2))) s)
      (certifyDraftUOVQuery sigBound n (tag (creq.signedMessage Prod.mk).1
        (creq.signedMessage Prod.mk).2) creq noneReply rejSt commit) (cache, acc)).map
        (fun ((a, st'), (c', a')) => (a, (c', st'), a')) =
    (do
      let coins ← scheme.signCoins keys.2 (tag (creq.signedMessage Prod.mk).1
        (creq.signedMessage Prod.mk).2)
      let (sig, cache') ← (OracleComp.interpret (ROMSignature.oracle Digest)
        (scheme.sign keys.2 (tag (creq.signedMessage Prod.mk).1
          (creq.signedMessage Prod.mk).2) coins)).run cache
      pure ((commit sig).1, (cache', (commit sig).2), (commit sig).2.accepted)) := by
  subst hreq
  simp only [certifyDraftUOVQuery, Bool.false_eq_true, ite_false, runWith_norm, pmf_norm]
  rw [Conservation.wordRequestDecoder.decode_enc]
  cases creq with
  | issue ir =>
    simp only [romExtractedIssuerHandler, hpre, ↓reduceIte, pairROMScheme,
      Conservation.Request.signedMessage, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, PMF.map, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun coins hcoins =>
      PMF.bind_congr_on_support _ _ _ fun ⟨sig, cache'⟩ hsig => ?_
    have hlen := hsigBound _ coins hcoins cache sig cache' hsig
    rw [encSilentOption_some, Nat.add_comm 1, List.take_succ_cons,
      List.take_of_length_le (by simpa [encBits_apply] using hlen),
      ← encSilentOption_some, (Decoder.option Decoder.bits).decode_enc]
    simp only [hacc]
  | spend sr =>
    have hpre' :
        (decide (com sr.newNullifier sr.ctx sr.newCredit sr.newOpening = sr.changeCommitment) &&
          (decide (sr.oldCredit + sr.oldRefund = sr.newCredit + sr.debit) &&
            !Conservation.hasSpentNullifier rejSt.accepted sr.ctx sr.nullifier)) =
          true := by
      dsimp only at hpre
      rw [Bool.and_assoc] at hpre
      exact hpre
    simp only [romExtractedIssuerHandler, pairROMScheme, Conservation.SpendRequest.inputNote,
      Credit.target, Conservation.Request.signedMessage, Bool.and_assoc]
    simp only [hpre', ↓reduceIte, hverifySpend, PMF.pure_bind, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.map, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun coins hcoins =>
      PMF.bind_congr_on_support _ _ _ fun ⟨sig, cache'⟩ hsig => ?_
    have hlen := hsigBound _ coins hcoins cache sig cache' hsig
    rw [encSilentOption_some, Nat.add_comm 1, List.take_succ_cons,
      List.take_of_length_le (by simpa [encBits_apply] using hlen),
      ← encSilentOption_some, (Decoder.option Decoder.bits).decode_enc]
    simp only [hacc]

private theorem run_stateTLift {σ : Type} {m : Type → Type} [Monad m] {α : Type}
    (x : m α) (s : σ) :
    (StateT.lift x : StateT σ m α).run s = x >>= fun a => pure (a, s) := rfl

private theorem spendDraftUOVBranch_sim {SK : Type} {Digest : ℕ → Type}
    [(n : ℕ) → Fintype (Digest n)] [(n : ℕ) → Nonempty (Digest n)]
    {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (digestEncoding : (n : ℕ) → Digest n ↪ List Bool)
    (sigBound : ℕ → ℕ → ℕ) (digestBound : ℕ → ℕ)
    (verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool)
    (verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (tag : List Bool → ℕ → List Bool)
    (scheme : (n : ℕ) →
      ROMSignature.Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) (Digest n))
    (hsigBound : ∀ n keys, keys ∈ (scheme n).keyGen.support →
      ∀ msg coins, coins ∈ ((scheme n).signCoins keys.2 msg).support →
        ∀ cache sig cache',
          (sig, cache') ∈ ((OracleComp.interpret (ROMSignature.oracle (Digest n))
            ((scheme n).sign keys.2 msg coins)).run cache).support →
          sig.length ≤ sigBound n msg.length)
    (hdigestLen : ∀ n (d : Digest n), (digestEncoding n d).length ≤ digestBound n)
    (hverify : ∀ n pk m sig,
      (scheme n).verify pk m sig = (do
        let d ← OracleComp.query (verifyQuery n pk m sig)
        pure (verifyCheck n pk m sig (digestEncoding n d))))
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (n : ℕ) (keys : List Bool × SK) (hkeys : keys ∈ (scheme n).keyGen.support)
    (ck : List Bool)
    (sreq : DraftSpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (st : BridgeSt PolicyState) (cache : List (List Bool × Digest n)) :
    (ProbOracleComp.runWith
      (fun (req : Bool × List Bool) (s : List (List Bool × Digest n) × List WordReq) =>
        if req.1 then
          ProbOracleComp.runWith
            (romExtractedIssuerHandler (com n ck) (pairROMScheme (scheme n) tag) keys)
            (⇑(digestEncoding n) <$> ProbOracleComp.query (Sum.inr req.2)) s
        else
          ProbOracleComp.runWith
            (romExtractedIssuerHandler (com n ck) (pairROMScheme (scheme n) tag) keys)
            (⇑(encSilentOption encBits) <$>
              ProbOracleComp.query (Sum.inl (Conservation.wordRequestDecoder.decode req.2))) s)
      (spendDraftUOVBranchHandler (encP := encP) sigBound digestBound verifyQuery verifyCheck
        com tag policy bound n keys.1 ck sreq st)
        (cache, st.accepted)).map
        (fun ((a, b), (c, acc)) => (a, (c, b), acc)) =
      PMF.map
        (fun x => (encDraftReplyFor (.spend sreq) x.1, (x.2.1, x.2.2), x.2.2.accepted))
        (romDraftExtractedHandler (com n ck) (pairROMScheme (scheme n) tag)
          (policy.policy n ck) (bound n) keys (.inl (.spend sreq)) (cache, st)) := by
  simp only [spendDraftUOVBranchHandler, romDraftExtractedHandler, romDraftStep, draftReply]
  by_cases hpre : romDraftSpendPreCond (com n ck) (bound n) sreq st.accepted = true
  · simp only [hpre, ↓reduceIte]
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
    dsimp only
    have hqVerify :
        (if (true : Bool) = true then
          ProbOracleComp.runWith
            (romExtractedIssuerHandler (com n ck) (pairROMScheme (scheme n) tag) keys)
            (⇑(digestEncoding n) <$> ProbOracleComp.query (Sum.inr (verifyQuery n keys.1
              (tag (com n ck sreq.nullifier sreq.ctx sreq.oldCredit sreq.oldOpening) sreq.oldRefund)
              sreq.signature)))
            (cache, st.accepted)
        else
          ProbOracleComp.runWith
            (romExtractedIssuerHandler (com n ck) (pairROMScheme (scheme n) tag) keys)
            (⇑(encSilentOption encBits) <$> ProbOracleComp.query (Sum.inl
              (Conservation.wordRequestDecoder.decode (verifyQuery n keys.1 (tag (com n ck
                sreq.nullifier sreq.ctx sreq.oldCredit sreq.oldOpening) sreq.oldRefund)
                sreq.signature))))
            (cache, st.accepted)) =
          ((ROMSignature.oracle (Digest n) (verifyQuery n keys.1
              (tag (com n ck sreq.nullifier sreq.ctx sreq.oldCredit sreq.oldOpening) sreq.oldRefund)
              sreq.signature)).run cache).map
            fun (d, cache') => (digestEncoding n d, cache', st.accepted) := by
      simp only [↓reduceIte, romExtractedIssuerHandler, runWith_norm, pmf_norm, PMF.map,
        PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    rw [hqVerify, StateT.run_bind]
    conv_rhs => simp only [pairROMScheme, Credit.target]
    rw [eval_verify_of_hverify (digestEncoding n) (scheme n) (verifyQuery n)
      (verifyCheck n) (hverify n)]
    simp only [PMF.monad_bind_eq_bind, PMF.map, PMF.bind_bind, Function.comp_def, PMF.pure_bind,
      Prod.map, id_eq]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨d, cache₁⟩ hd => ?_
    rw [List.take_of_length_le (hdigestLen n d)]
    by_cases hok : verifyCheck n keys.1
        (tag (com n ck sreq.nullifier sreq.ctx sreq.oldCredit sreq.oldOpening) sreq.oldRefund)
        sreq.signature (digestEncoding n d) = true
    · simp only [hok, ↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
        StateT.run_bind, run_stateTLift, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
        PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
      refine congrArg (PMF.bind _) (funext fun (x : Option ℕ × PolicyState) => ?_)
      rcases x with ⟨_ | refund, pst'⟩
      · simp [acceptedSpendRefund, encDraftReplyFor, ProbOracleComp.runWith_pure, StateT.run_pure,
          pmf_norm]
      · dsimp only [acceptedSpendRefund]
        by_cases hlt : refund < bound n
        · simp only [hlt, ↓reduceIte]
          have hpreS :
              (decide (com n ck sreq.newNullifier sreq.ctx sreq.newCredit sreq.newOpening =
                  sreq.changeCommitment) &&
                decide (sreq.oldCredit + sreq.oldRefund = sreq.newCredit + sreq.debit) &&
                (!Conservation.hasSpentNullifier st.accepted sreq.ctx sreq.nullifier)) = true := by
            simp only [romDraftSpendPreCond, Bool.and_eq_true] at hpre
            simp [hpre]
          have hrep :
              ((OracleComp.interpret (ROMSignature.oracle (Digest n))
                ((scheme n).verify keys.1 (tag (com n ck sreq.nullifier sreq.ctx sreq.oldCredit
                  sreq.oldOpening) sreq.oldRefund) sreq.signature)).run cache₁) =
                PMF.pure (true, cache₁) := by
            have hlu := ROMSignature.lookup_of_mem_support_oracle hd
            rw [eval_verify_of_hverify (digestEncoding n) (scheme n) (verifyQuery n)
              (verifyCheck n) (hverify n), ROMSignature.run_oracle_of_lookup_eq_some hlu]
            simp [hok, PMF.map]
          let st₁ : BridgeSt PolicyState := { st with policyState := pst' }
          simpa only [st₁, encDraftReplyFor, commitDraftSpend, Conservation.Request.signedMessage,
            DraftSpendRequest.toSpendRequest, StateT.run_bind, StateT.run_pure, run_stateTLift,
            PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind,
            PMF.map, Function.comp_def, Prod.map, id_eq] using
            certifyDraftUOVQuery_eq (digestEncoding n) sigBound (com n ck) tag (scheme n) n keys
              (hsigBound n keys hkeys) (encSilentOption encSpendReply none)
              (.spend (sreq.toSpendRequest refund)) st₁
              (fun sig => (encSilentOption encSpendReply (some ⟨refund, sig⟩),
                { st₁ with accepted := st.accepted ++ [.spend (sreq.toSpendRequest refund)] }))
              cache₁ st.accepted rfl hpreS hrep (fun _ => rfl)
        · simp [hlt, encDraftReplyFor, ProbOracleComp.runWith_pure, StateT.run_pure, pmf_norm]
    · simp only [Bool.eq_false_of_ne_true hok, Bool.false_eq_true, ite_false, encDraftReplyFor,
        ProbOracleComp.runWith_pure, StateT.run_pure, pmf_norm]
  · simp [Bool.eq_false_of_ne_true hpre, encDraftReplyFor, runWith_norm, pmf_norm, PMF.map]

private theorem agreeIssueDraftUOVBranch_sim {SK : Type} {Digest : ℕ → Type}
    [(n : ℕ) → Fintype (Digest n)] [(n : ℕ) → Nonempty (Digest n)]
    {PolicyState : Type}
    (digestEncoding : (n : ℕ) → Digest n ↪ List Bool)
    (com : List Bool → List Bool → ℕ → List Bool → List Bool)
    (tag : List Bool → ℕ → List Bool)
    (scheme : (n : ℕ) →
      ROMSignature.Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) (Digest n))
    (policy : IssuerPolicy PolicyState (List Bool) (List Bool) (List Bool) (List Bool))
    (bound : ℕ → ℕ) (n : ℕ) (keys : List Bool × SK) (ctx hint : List Bool)
    (st : BridgeSt PolicyState) (cache : List (List Bool × Digest n)) :
    (ProbOracleComp.runWith
      (fun (req : Bool × List Bool) (s : List (List Bool × Digest n) × List WordReq) =>
        if req.1 then
          ProbOracleComp.runWith
            (romExtractedIssuerHandler com (pairROMScheme (scheme n) tag) keys)
            (⇑(digestEncoding n) <$> ProbOracleComp.query (Sum.inr req.2)) s
        else
          ProbOracleComp.runWith
            (romExtractedIssuerHandler com (pairROMScheme (scheme n) tag) keys)
            (⇑(encSilentOption encBits) <$>
              ProbOracleComp.query (Sum.inl (Conservation.wordRequestDecoder.decode req.2))) s)
      ((fun res => match res.1 with
        | none => (encSilentOption encIssueAgreement none, { st with policyState := res.2 })
        | some amt =>
            (encSilentOption encIssueAgreement (some ⟨st.pending.length, amt⟩),
              { st with policyState := res.2, pending := st.pending ++ [⟨ctx, amt⟩] })) <$>
        ProbOracleComp.sample ((policy.agreeIssue ctx hint).run st.policyState))
      (cache, st.accepted)).map (fun ((a, b), (c, acc)) => (a, (c, b), acc)) =
      PMF.map
        (fun x => (encDraftReplyFor (.agreeIssue ctx hint) x.1, (x.2.1, x.2.2), x.2.2.accepted))
        (romDraftExtractedHandler com (pairROMScheme (scheme n) tag) policy (bound n) keys
          (.inl (.agreeIssue ctx hint)) (cache, st)) := by
  simp only [romDraftExtractedHandler, romDraftStep, draftReply, StateT.run_bind, StateT.run_pure,
    run_stateTLift, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, runWith_norm, pmf_norm,
    PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, Prod.map, id_eq]
  refine congrArg (PMF.bind (ProbComp.eval ((policy.agreeIssue ctx hint).run st.policyState)))
    (funext fun ⟨amt?, pst'⟩ => ?_)
  cases amt? <;>
    simp [agreeIssueTransition, encDraftReplyFor, runWith_norm, pmf_norm]

private theorem issueDraftUOVBranch_sim {SK : Type} {Digest : ℕ → Type}
    [(n : ℕ) → Fintype (Digest n)] [(n : ℕ) → Nonempty (Digest n)]
    {PolicyState : Type}
    (digestEncoding : (n : ℕ) → Digest n ↪ List Bool) (sigBound : ℕ → ℕ → ℕ)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (tag : List Bool → ℕ → List Bool)
    (scheme : (n : ℕ) →
      ROMSignature.Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) (Digest n))
    (hsigBound : ∀ n keys, keys ∈ (scheme n).keyGen.support →
      ∀ msg coins, coins ∈ ((scheme n).signCoins keys.2 msg).support →
        ∀ cache sig cache',
          (sig, cache') ∈ ((OracleComp.interpret (ROMSignature.oracle (Digest n))
            ((scheme n).sign keys.2 msg coins)).run cache).support →
          sig.length ≤ sigBound n msg.length)
    (policy : IssuerPolicy PolicyState (List Bool) (List Bool) (List Bool) (List Bool))
    (bound : ℕ → ℕ) (n : ℕ) (keys : List Bool × SK) (hkeys : keys ∈ (scheme n).keyGen.support)
    (ck : List Bool)
    (ireq : DraftIssueRequest (List Bool) (List Bool) (List Bool))
    (st : BridgeSt PolicyState) (cache : List (List Bool × Digest n)) :
    (ProbOracleComp.runWith
      (fun (req : Bool × List Bool) (s : List (List Bool × Digest n) × List WordReq) =>
        if req.1 then
          ProbOracleComp.runWith
            (romExtractedIssuerHandler (com n ck) (pairROMScheme (scheme n) tag) keys)
            (⇑(digestEncoding n) <$> ProbOracleComp.query (Sum.inr req.2)) s
        else
          ProbOracleComp.runWith
            (romExtractedIssuerHandler (com n ck) (pairROMScheme (scheme n) tag) keys)
            (⇑(encSilentOption encBits) <$>
              ProbOracleComp.query (Sum.inl (Conservation.wordRequestDecoder.decode req.2))) s)
      (issueDraftUOVBranchHandler sigBound com tag bound n ck ireq st)
      (cache, st.accepted)).map (fun ((a, b), (c, acc)) => (a, (c, b), acc)) =
      PMF.map
        (fun x => (encDraftReplyFor (.issue ireq) x.1, (x.2.1, x.2.2), x.2.2.accepted))
        (romDraftExtractedHandler (com n ck) (pairROMScheme (scheme n) tag) policy (bound n) keys
          (.inl (.issue ireq)) (cache, st)) := by
  simp only [issueDraftUOVBranchHandler, romDraftExtractedHandler, romDraftStep, draftReply]
  cases hacc : acceptDraftIssue (com n ck) (bound n) ireq st with
  | none =>
    simp [encDraftReplyFor, runWith_norm, pmf_norm, PMF.map, PMF.monad_pure_eq_pure,
      StateT.run_pure]
  | some creq =>
    obtain ⟨ir, hEqIr, hir⟩ := acceptDraftIssue_valid (com n ck) (bound n) ireq st hacc
    obtain ⟨agreed, -, hcreq⟩ := exists_of_acceptDraftIssue_eq_some hacc
    rw [hcreq] at hEqIr
    cases hEqIr
    subst hcreq
    simpa only [encDraftReplyFor, commitDraftIssue, pairROMScheme, Credit.target,
      Conservation.Request.signedMessage, StateT.run_bind, StateT.run_pure, run_stateTLift,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, PMF.map,
      Function.comp_def, Prod.map, id_eq] using
      certifyDraftUOVQuery_eq (digestEncoding n) sigBound (com n ck) tag (scheme n) n keys
        (hsigBound n keys hkeys) (encSilentOption encBits none)
        (.issue ⟨agreed.ctx, agreed.amount, ireq.commitment, ireq.nullifier, ireq.opening⟩)
        st (fun sig =>
          (encSilentOption encBits (some sig),
            ⟨st.policyState, st.pending, ireq.ticket :: st.consumed,
              st.accepted ++ [.issue
                ⟨agreed.ctx, agreed.amount, ireq.commitment, ireq.nullifier, ireq.opening⟩]⟩))
        cache st.accepted rfl (decide_eq_true hir) trivial (fun _ => rfl)

private theorem runWith_if_ext {ι α σ : Type} {sp : ι → Type}
    (h : (q : ι) → StateT σ PMF (sp q)) (P : Prop) [Decidable P]
    (x y : ProbOracleComp sp α) :
    ProbOracleComp.runWith h (if P then x else y) =
      fun s => if P then ProbOracleComp.runWith h x s else ProbOracleComp.runWith h y s := by
  funext s; split_ifs <;> rfl

private theorem directRODraftUOVBranch_sim {SK : Type} {Digest : ℕ → Type}
    [(n : ℕ) → Fintype (Digest n)] [(n : ℕ) → Nonempty (Digest n)]
    {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (digestEncoding : (n : ℕ) → Digest n ↪ List Bool)
    (sigBound : ℕ → ℕ → ℕ) (digestBound : ℕ → ℕ)
    (verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool)
    (verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (tag : List Bool → ℕ → List Bool)
    (scheme : (n : ℕ) →
      ROMSignature.Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) (Digest n))
    (hdigestLen : ∀ n (d : Digest n), (digestEncoding n d).length ≤ digestBound n)
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (n : ℕ) (keys : List Bool × SK) (ck : List Bool)
    (q : Bool × List Bool) (hq : q.1 = true)
    (st : BridgeSt PolicyState) (cache : List (List Bool × Digest n)) :
    (ProbOracleComp.runWith
      (fun (req : Bool × List Bool) (s : List (List Bool × Digest n) × List WordReq) =>
        if req.1 then
          ProbOracleComp.runWith
            (romExtractedIssuerHandler (com n ck) (pairROMScheme (scheme n) tag) keys)
            (⇑(digestEncoding n) <$> ProbOracleComp.query (Sum.inr req.2)) s
        else
          ProbOracleComp.runWith
            (romExtractedIssuerHandler (com n ck) (pairROMScheme (scheme n) tag) keys)
            (⇑(encSilentOption encBits) <$>
              ProbOracleComp.query (Sum.inl (Conservation.wordRequestDecoder.decode req.2))) s)
      (romDraftBridgeHandlerWord sigBound digestBound verifyQuery verifyCheck com
        tag policy bound n (encWordPair (keys.1, ck)) q st)
      (cache, st.accepted)).map (fun ((a, b), (c, acc)) => (a, (c, b), acc)) =
      PMF.map
        (fun x => (digestEncoding n x.1, (x.2.1, x.2.2), x.2.2.accepted))
        (romDraftExtractedHandler (com n ck) (pairROMScheme (scheme n) tag) (policy.policy n ck)
          (bound n) keys (.inr q.2) (cache, st)) := by
  simp only [romDraftBridgeHandlerWord, hq, ↓reduceIte, runWith_norm, pmf_norm,
    romExtractedIssuerHandler, romDraftExtractedHandler, romDraftStep, StateT.run_bind,
    StateT.run_pure, PMF.map, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.bind_bind, PMF.pure_bind, Function.comp_def, Prod.map, id_eq]
  refine PMF.bind_congr_on_support (ROMSignature.oracle (Digest n) q.2 cache) _ _
    fun ⟨d, cache'⟩ _ => ?_
  simp only [List.take_of_length_le (hdigestLen n d)]

/-- Exact simulation equality at bit-string word instances: running `UOV.HashAndSign`'s extracted
ROM conservation experiment on `(romDraftBridgeAdversaryWord ... A).toTyped` produces the exact same
Boolean `PMF` law as running it on `DraftUOVBridge.romDraftBridgeAdversary` over
`A.toTyped`. Covers the certified word program's single unforgeability/binding world under
`hsigBound`, `hdigestLen`, and `hverify`. -/
theorem eval_romDraftBridgeAdversaryWord_eq {SK : Type} {Digest : ℕ → Type}
    [(n : ℕ) → Fintype (Digest n)] [(n : ℕ) → Nonempty (Digest n)]
    (digestEncoding : (n : ℕ) → Digest n ↪ List Bool)
    (sigBound : ℕ → ℕ → ℕ) (digestBound : ℕ → ℕ)
    (verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool)
    (verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (tag : List Bool → ℕ → List Bool)
    (scheme : (n : ℕ) →
      ROMSignature.Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) (Digest n))
    (hsigBound : ∀ n keys, keys ∈ (scheme n).keyGen.support →
      ∀ msg coins, coins ∈ ((scheme n).signCoins keys.2 msg).support →
        ∀ cache sig cache',
          (sig, cache') ∈ ((OracleComp.interpret (ROMSignature.oracle (Digest n))
            ((scheme n).sign keys.2 msg coins)).run cache).support →
          sig.length ≤ sigBound n msg.length)
    (hdigestLen : ∀ n (d : Digest n), (digestEncoding n d).length ≤ digestBound n)
    (hverify : ∀ n pk m sig,
      (scheme n).verify pk m sig = (do
        let d ← OracleComp.query (verifyQuery n pk m sig)
        pure (verifyCheck n pk m sig (digestEncoding n d))))
    {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (A : WordDraftROMExtractedAdversary) (n : ℕ) (ck : List Bool) :
    UOV.HashAndSign.romExtractedConservationExperiment (com n ck)
        (pairROMScheme (scheme n) tag)
        ((romDraftBridgeAdversaryWord sigBound digestBound verifyQuery verifyCheck com tag policy
          bound A).toTyped (digestEncoding n) n ck) =
      UOV.HashAndSign.romExtractedConservationExperiment (com n ck)
        (pairROMScheme (scheme n) tag)
        (DraftUOVBridge.romDraftBridgeAdversary (com n ck) (pairROMScheme (scheme n) tag)
          (policy.policy n ck) (bound n) (A.toTyped (digestEncoding n) n ck)) := by
  rw [← eval_romDraftExtractedConservationExperiment_eq (com n ck) (pairROMScheme (scheme n) tag)
    (policy.policy n ck) (bound n) (A.toTyped (digestEncoding n) n ck)]
  dsimp only [UOV.HashAndSign.romExtractedConservationExperiment,
    UOV.HashAndSign.runROMExtractedConservation, romDraftExtractedConservationExperiment,
    runROMDraftExtractedConservation, WordROMExtractedAdversary.toTyped,
    WordDraftROMExtractedAdversary.toTyped, romDraftBridgeAdversaryWord,
    Conservation.extractedConservationAccept]
  simp only [wordPairDecoder.decode_enc, PMF.monad_bind_eq_bind,
    PMF.map_bind, PMF.bind_map, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_pure,
    ProbOracleComp.runWith_run_interpret, runWith_if_ext]
  refine PMF.bind_congr_on_support _ _ _ fun keys hkeys =>
    PMF.bind_congr_on_support _ _ _ fun pst₀ _ => ?_
  let wordExtOracle (req : Bool × List Bool)
      (s : List (List Bool × Digest n) × List WordReq) :
      PMF (List Bool × (List (List Bool × Digest n) × List WordReq)) :=
    if req.1 then
      ProbOracleComp.runWith
        (romExtractedIssuerHandler (com n ck) (pairROMScheme (scheme n) tag) keys)
        (⇑(digestEncoding n) <$> ProbOracleComp.query (Sum.inr req.2)) s
    else
      ProbOracleComp.runWith
        (romExtractedIssuerHandler (com n ck) (pairROMScheme (scheme n) tag) keys)
        (⇑(encSilentOption encBits) <$>
          ProbOracleComp.query (Sum.inl (Conservation.wordRequestDecoder.decode req.2))) s
  let joint : Bool × List Bool →
      StateT (BridgeSt PolicyState × (List (List Bool × Digest n) × List WordReq)) PMF
        (List Bool) := fun q s =>
    (ProbOracleComp.runWith wordExtOracle
      (romDraftBridgeHandlerWord sigBound digestBound verifyQuery verifyCheck com tag policy bound n
        (encWordPair (keys.1, ck)) q s.1) s.2).map fun ((a, b), c) => (a, b, c)
  let draftOracle : Bool × List Bool →
      StateT (List (List Bool × Digest n) × BridgeSt PolicyState) PMF (List Bool) := fun req s =>
    if req.1 then
      (romDraftExtractedHandler (com n ck) (pairROMScheme (scheme n) tag) (policy.policy n ck)
        (bound n) keys (.inr req.2) s).map (Prod.map (digestEncoding n) id)
    else
      let q := draftQueryDecoder.decode req.2
      (romDraftExtractedHandler (com n ck) (pairROMScheme (scheme n) tag) (policy.policy n ck)
        (bound n) keys (.inl q) s).map (Prod.map (encDraftReplyFor q) id)
  have hsim := ProbOracleComp.runWith_map_state_extra_of_redundant joint draftOracle
    (fun s => (s.2.1, s.1)) (fun s => s.2.2) (fun t => t.2.accepted)
    (fun q ⟨st, cache, acc⟩ hstate => ?_) (A n (encWordPair (keys.1, ck)))
    (⟨pst₀, [], [], []⟩, ([], [])) rfl
  · have hfin := congrArg (PMF.map fun p =>
      decide (Conservation.issuedAmount p.2.2 p.1 +
        Conservation.grantedRefund p.2.2 p.1 < Conservation.spentDebit p.2.2 p.1)) hsim
    simpa only [wordExtOracle, joint, draftOracle, StateT.run, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, PMF.map, PMF.bind_bind, PMF.pure_bind,
      Function.comp_def, Prod.map, id_eq] using hfin
  · dsimp only [joint, draftOracle] at hstate ⊢
    obtain rfl : acc = st.accepted := hstate
    by_cases hch : q.1 = true
    · simpa only [wordExtOracle, hch, ↓reduceIte, PMF.map_comp, Function.comp_def, Prod.map,
        id_eq] using directRODraftUOVBranch_sim digestEncoding sigBound digestBound verifyQuery
        verifyCheck com tag scheme hdigestLen policy bound n keys ck q hch st cache
    · simp only [romDraftBridgeHandlerWord, Bool.eq_false_of_ne_true hch, Bool.false_eq_true,
        ↓reduceIte, wordPairDecoder.decode_enc]
      rcases hq : draftQueryDecoder.decode q.2 with ⟨ctx, hint⟩ | ireq | sreq
      · simpa only [wordExtOracle, PMF.map_comp, Function.comp_def, Prod.map, id_eq, hq] using
          agreeIssueDraftUOVBranch_sim digestEncoding (com n ck) tag scheme
            (policy.policy n ck) bound n keys ctx hint st cache
      · simpa only [wordExtOracle, PMF.map_comp, Function.comp_def, Prod.map, id_eq, hq] using
          issueDraftUOVBranch_sim digestEncoding sigBound com tag scheme hsigBound
            (policy.policy n ck) bound n keys hkeys ck ireq st cache
      · simpa only [wordExtOracle, PMF.map_comp, Function.comp_def, Prod.map, id_eq, hq] using
          spendDraftUOVBranch_sim (encP := encP) digestEncoding sigBound digestBound verifyQuery
            verifyCheck com tag scheme hsigBound hdigestLen hverify policy bound n keys hkeys ck
            sreq st cache

/-- Exact `PMF` law equality at bit-string word instances equating
`romDraftExtractedConservationWordGame` with `UOV.HashAndSign.romExtractedConservationWordGame`
running `romDraftBridgeAdversaryWord`. -/
theorem eval_romDraftExtractedConservationWordGame_eq {SK : Type} {Digest : ℕ → Type}
    [(n : ℕ) → Fintype (Digest n)] [(n : ℕ) → Nonempty (Digest n)]
    (digestEncoding : (n : ℕ) → Digest n ↪ List Bool)
    (sigBound : ℕ → ℕ → ℕ) (digestBound : ℕ → ℕ)
    (verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool)
    (verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool)
    (scheme : (n : ℕ) →
      ROMSignature.Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) (Digest n))
    (hsigBound : ∀ n keys, keys ∈ (scheme n).keyGen.support →
      ∀ msg coins, coins ∈ ((scheme n).signCoins keys.2 msg).support →
        ∀ cache sig cache',
          (sig, cache') ∈ ((OracleComp.interpret (ROMSignature.oracle (Digest n))
            ((scheme n).sign keys.2 msg coins)).run cache).support →
          sig.length ≤ sigBound n msg.length)
    (hdigestLen : ∀ n (d : Digest n), (digestEncoding n d).length ≤ digestBound n)
    (hverify : ∀ n pk m sig,
      (scheme n).verify pk m sig = (do
        let d ← OracleComp.query (verifyQuery n pk m sig)
        pure (verifyCheck n pk m sig (digestEncoding n d))))
    (H : List Bool → List Bool → List Bool)
    {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (A : WordDraftROMExtractedAdversary) (n : ℕ) :
    romDraftExtractedConservationWordGame digestEncoding scheme H policy bound A n =
      UOV.HashAndSign.romExtractedConservationWordGame digestEncoding scheme H
        (romDraftBridgeAdversaryWord sigBound digestBound verifyQuery verifyCheck
          (Conservation.wordNoteCom H) Conservation.wordTag policy bound A) n := by
  simp only [romDraftExtractedConservationWordGame, romExtractedConservationWordGame]
  refine PMF.bind_congr_on_support _ _ _ fun ck _ => ?_
  rw [eval_romDraftExtractedConservationExperiment_eq]
  exact (eval_romDraftBridgeAdversaryWord_eq digestEncoding sigBound digestBound verifyQuery
    verifyCheck (Conservation.wordNoteCom H) Conservation.wordTag scheme hsigBound hdigestLen
    hverify policy bound A n ck).symm

/-- Word-level classical-ROM draft-issuer VOLE-ACT credit conservation for deterministic unsalted
hash-and-sign trapdoor signatures (`wordDetScheme`): reduces directly to
`UOV.HashAndSign.negligible_romExtractedConservationWord_detScheme_of_wordPreimageSimulatable` via
`romDraftBridgeAdversaryWord` under `WordPreimageResistant`, `WordPreimageSimulatable`, and
`CollisionResistant H`. -/
theorem negligible_romDraftExtractedConservationWord_detScheme_of_wordPreimageSimulatable
    (sys : WordTrapdoorPreimageSystem)
    (hPR : WordPreimageResistant sys) (hPS : WordPreimageSimulatable sys)
    (H : List Bool → List Bool → List Bool)
    (hHPoly : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hCR : CollisionResistant H)
    {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (policy : WordIssuerPolicy PolicyState encP) {policyGrowth : ℕ → List Bool → ℕ}
    (hpolicy : policy.IsPPT policyGrowth)
    (bound : ℕ → ℕ) (hbound : ComputableInPolyTime bound encUnary encNat)
    (A : WordDraftROMExtractedAdversary) (hA : IsOraclePPT encBits A) :
    Negligible (fun n => Game.succProbability
      (romDraftExtractedConservationWordGame
        (fun n => encBitString (sys.targetLen n)) (wordDetScheme sys) H policy bound A n)) := by
  obtain ⟨sigBound, hsigPoly, hsigLen⟩ := exists_wordDetScheme_sigBound sys
  have hcert := isOraclePPT_romDraftBridgeAdversaryWord hsigPoly sys.targetLen_poly
    computableInPolyTime_detVerifyQuery (computableInPolyTime_detVerifyCheck sys)
    (Conservation.computableInPolyTime_wordNoteCom hHPoly)
    Conservation.computableInPolyTime_wordTag hpolicy hbound hA
  simpa only [Game.succProbability,
    eval_romDraftExtractedConservationWordGame_eq (fun n => encBitString (sys.targetLen n))
      sigBound sys.targetLen detVerifyQuery (detVerifyCheck sys) (wordDetScheme sys)
      (fun n ⟨pk, sk⟩ h => hsigLen n pk sk h)
      (fun n d => by simp [encBitString_apply]) (fun _ _ _ _ => rfl) H policy bound A] using
    negligible_romExtractedConservationWord_detScheme_of_wordPreimageSimulatable sys hPR hPS H
      hHPoly hCR _ hcert

/-- Word-level classical-ROM draft-issuer VOLE-ACT credit conservation for salted hash-and-sign
trapdoor signatures (`wordSaltedScheme`): reduces via `romDraftBridgeAdversaryWord` to
`UOV.HashAndSign.negligible_romExtractedConservationWord_saltedScheme_of_wordPreimageSimulatable`
under `WordPreimageResistant`, `WordPreimageSimulatable`, and `CollisionResistant H`. -/
theorem negligible_romDraftExtractedConservationWord_saltedScheme_of_wordPreimageSimulatable
    (sys : WordTrapdoorPreimageSystem) (saltLen : ℕ → ℕ)
    (hsaltLen : ComputableInPolyTime saltLen encUnary encUnary)
    (hsaltNeg : Negligible (fun n => (2⁻¹ : ℝ≥0) ^ saltLen n))
    (hPR : WordPreimageResistant sys) (hPS : WordPreimageSimulatable sys)
    (H : List Bool → List Bool → List Bool)
    (hHPoly : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hCR : CollisionResistant H)
    {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (policy : WordIssuerPolicy PolicyState encP) {policyGrowth : ℕ → List Bool → ℕ}
    (hpolicy : policy.IsPPT policyGrowth)
    (bound : ℕ → ℕ) (hbound : ComputableInPolyTime bound encUnary encNat)
    (A : WordDraftROMExtractedAdversary) (hA : IsOraclePPT encBits A) :
    Negligible (fun n => Game.succProbability
      (romDraftExtractedConservationWordGame
        (fun n => encBitString (sys.targetLen n)) (wordSaltedScheme sys saltLen) H policy bound A
        n)) := by
  obtain ⟨sigBound, hsigPoly, hsigLen⟩ := exists_wordSaltedScheme_sigBound sys hsaltLen
  have hcert := isOraclePPT_romDraftBridgeAdversaryWord hsigPoly sys.targetLen_poly
    (computableInPolyTime_saltedVerifyQuery hsaltLen)
    (computableInPolyTime_saltedVerifyCheck sys hsaltLen)
    (Conservation.computableInPolyTime_wordNoteCom hHPoly)
    Conservation.computableInPolyTime_wordTag hpolicy hbound hA
  have hverify : ∀ n pk m sig,
      (wordSaltedScheme sys saltLen n).verify pk m sig = (do
        let d ← OracleComp.query (saltedVerifyQuery saltLen n pk m sig)
        pure (saltedVerifyCheck sys saltLen n pk m sig (encBitString (sys.targetLen n) d))) := by
    intro n pk m sig
    dsimp only [wordSaltedScheme, saltedVerifyQuery, saltedVerifyCheck]
    have hsalt := encBitString_decodeSaltedSig_fst (saltLen n) sig
    have hsnd : (decodeSaltedSig (saltLen n) sig).2 = (parseSaltedSigWord (saltLen n) sig).2 :=
      (parseSaltedSigWord_snd_eq_decode (saltLen n) sig).symm
    simp only [hsalt, hsnd]
  simpa only [Game.succProbability,
    eval_romDraftExtractedConservationWordGame_eq (fun n => encBitString (sys.targetLen n))
      sigBound sys.targetLen (saltedVerifyQuery saltLen) (saltedVerifyCheck sys saltLen)
      (wordSaltedScheme sys saltLen) (fun n ⟨pk, sk⟩ h => hsigLen n pk sk h)
      (fun n d => by simp [encBitString_apply]) hverify H policy bound A] using
    negligible_romExtractedConservationWord_saltedScheme_of_wordPreimageSimulatable sys saltLen
      hsaltLen hsaltNeg hPR hPS H hHPoly hCR _ hcert

end Cslib.Crypto.AnonymousToken.DraftUOVBridge
