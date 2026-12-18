/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.DraftUOVBridge
public import CslibFrontier.Crypto.Protocols.AnonymousToken.IssuerBridgePolyTime.Core
public import CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.Conservation
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Redundant
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Polynomial-time classical-ROM draft-issuer UOV bridge witnesses

Certifies the classical-ROM draft-issuer simulation reduction
`Cslib.Crypto.AnonymousToken.DraftUOVBridge.romDraftBridgeAdversary`
(`CslibFrontier/Crypto/Protocols/AnonymousToken/DraftUOVBridge.lean`) in the uniform strict
oracle-PPT word calculus, closing its reduction-witness gap (#7068):

* `WordROMDraftExtractedAdversary` and `WordROMDraftExtractedAdversary.toTyped`: word-level
  adversary querying encoded `DraftQuery` words (channel `false`) and direct random-oracle words
  (channel `true`), lifted to `ROMDraftExtractedAdversary`.
* `romDraftBridgeHandlerWord`, `romDraftBridgeAdversaryWord`, and
  `isOraclePPT_romDraftBridgeAdversaryWord`: uniform strict oracle-PPT realization of
  `romDraftBridgeAdversary` into `UOV.HashAndSign.WordROMExtractedAdversary`, parameterized by
  signature and digest length bounds (`sigBound`, `digestBound`) and the single-query ROM verifier
  decomposition `(verifyQuery, verifyCheck)`.
* `eval_romDraftBridgeAdversaryWord_eq` and `eval_romDraftExtractedConservationWordGame_eq`:
  exact `PMF` law equalities linking `romDraftBridgeAdversaryWord` to `romDraftBridgeAdversary`
  and `romDraftExtractedConservationWordGame` to `UOV.HashAndSign.romExtractedConservationWordGame`.
* `negligible_romDraftExtractedConservationWord_detScheme_of_wordPreimageSimulatable` and
  `negligible_romDraftExtractedConservationWord_saltedScheme_of_wordPreimageSimulatable`:
  word-level classical-ROM draft-issuer credit conservation for deterministic unsalted and salted
  hash-and-sign trapdoor signatures (`wordDetScheme`, `wordSaltedScheme`).
-/

public section

namespace Cslib.Crypto.AnonymousToken.DraftUOVBridge

open Cslib Cslib.Probability Cslib.OracleComp Cslib.Crypto Cslib.Crypto.Protocols
open Cslib.Crypto.AnonymousToken Cslib.Crypto.AnonymousToken.IssuerBridge
open Turing.MultiTapeTM
open scoped ENNReal NNReal

private abbrev DraftBridgeState (PolicyState : Type) :=
  IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState

private abbrev DraftWordReq :=
  Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)

private abbrev DraftBridgeCaller (PolicyState : Type) := (ℕ × List Bool) × PolicyState

/-! ### Word adversary, word-level bridge handler, and reduction program -/

/-- Word-level adversary against the classical-ROM draft-issuer VOLE-ACT conservation game:
channel `false` submits encoded `DraftQuery` words, channel `true` submits direct random-oracle
word queries, and the adversary outputs a target context bit string. -/
abbrev WordROMDraftExtractedAdversary : Type :=
  ℕ → List Bool → FunctionOracleComp Bool (List Bool)

/-- Lift a `WordROMDraftExtractedAdversary` at security parameter `n` and commitment key `ck` to
a typed `ROMDraftExtractedAdversary` over bit-string tokens and RO queries with digest type
`Digest`. -/
@[expose] def WordROMDraftExtractedAdversary.toTyped (A : WordROMDraftExtractedAdversary)
    {Digest : Type} (digestEncoding : Digest ↪ List Bool) (n : ℕ) (ck : List Bool) :
    ROMDraftExtractedAdversary (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      (List Bool) (List Bool) Digest (List Bool) :=
  fun spk =>
    ProbOracleComp.simulate
      (fun (op, word) =>
        if op then
          ⇑digestEncoding <$> ProbOracleComp.query
            (spec := (fun q : DraftQuery (List Bool) (List Bool) (List Bool) (List Bool)
              (List Bool) (List Bool) => draftReply (List Bool) q) ⊕ₒ
              (fun _ : List Bool => Digest))
            (.inr word)
        else
          let q := draftQueryDecoder.decode word
          encDraftReplyFor q <$> ProbOracleComp.query
            (spec := (fun q : DraftQuery (List Bool) (List Bool) (List Bool) (List Bool)
              (List Bool) (List Bool) => draftReply (List Bool) q) ⊕ₒ
              (fun _ : List Bool => Digest))
            (.inl q))
      (A n (encWordPair (spk, ck)))

/-- Query channel `false` of the external `UOV.HashAndSign.WordROMExtractedAdversary` oracle on
`creq` with `1 + sigBound n tgt.length` reply-prefix truncation, returning `(noneReply, rejSt)` on
`none` and `commit sig` on `some sig`. -/
@[expose] def certifyWordQueryROM {PolicyState : Type}
    (sigBound : ℕ → ℕ → ℕ) (n : ℕ) (tgt : List Bool)
    (creq : Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (noneReply : List Bool)
    (rejSt :
      IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState)
    (commit : List Bool → List Bool ×
      IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState) :
    FunctionOracleComp Bool (List Bool ×
      IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState) :=
  (fun raw =>
    match (Decoder.option Decoder.bits).decode raw with
    | none => (noneReply, rejSt)
    | some sig => commit sig) <$>
    (List.take (1 + sigBound n tgt.length) <$>
      ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool)
        (false, Conservation.encWordRequest creq))

/-- Issue branch of `romDraftBridgeHandlerWord`: validate `ireq` via `acceptDraftIssue` and
forward accepted requests through `certifyWordQueryROM`. -/
@[expose] def romDraftIssueBranchWord {PolicyState : Type}
    (sigBound : ℕ → ℕ → ℕ)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (bound : ℕ → ℕ) (n : ℕ) (ck : List Bool)
    (ireq : DraftIssueRequest (List Bool) (List Bool) (List Bool))
    (st :
      IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState) :
    FunctionOracleComp Bool (List Bool ×
      IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState) :=
  match acceptDraftIssue (com n ck) (bound n) ireq st with
  | none => pure (encSilentOption encBits none, st)
  | some creq =>
      certifyWordQueryROM sigBound n (Conservation.wordTag ireq.commitment 0) creq
        (encSilentOption encBits none) st fun sig =>
        (encSilentOption encBits (some sig),
          { st with consumed := ireq.ticket :: st.consumed, accepted := st.accepted ++ [creq] })

/-- Spend branch of `romDraftBridgeHandlerWord`: check `romDraftSpendPreCond`, pre-verify via the
shared RO channel `true` using `(verifyQuery, verifyCheck)`, sample `policy.chooseRefund`, enforce
`refund < bound n`, and forward accepted spends through `certifyWordQueryROM`. -/
@[expose] def romDraftSpendBranchWord {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (sigBound : ℕ → ℕ → ℕ) (digestBound : ℕ → ℕ)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool)
    (verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool)
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (n : ℕ) (spk ck : List Bool)
    (sreq : DraftSpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (st :
      IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState) :
    FunctionOracleComp Bool (List Bool ×
      IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState) :=
  if romDraftSpendPreCond (com n ck) (bound n) sreq st.accepted then do
    let tgtCom := com n ck sreq.nullifier sreq.ctx sreq.oldCredit sreq.oldOpening
    let m₁ := Conservation.wordTag tgtCom sreq.oldRefund
    let qWord := verifyQuery n spk m₁ sreq.signature
    let yWord ← List.take (digestBound n) <$>
      ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (true, qWord)
    if verifyCheck n spk m₁ sreq.signature yWord then do
      let res ← ProbOracleComp.sample
        (((policy.policy n ck).chooseRefund sreq.ctx sreq.nullifier sreq.debit
          sreq.changeCommitment).run st.policyState)
      let st' := { st with policyState := res.2 }
      match res.1 with
      | none => pure (encSilentOption encSpendReply none, st')
      | some refund =>
          if refund < bound n then
            let creq := Conservation.Request.spend (sreq.toSpendRequest refund)
            certifyWordQueryROM sigBound n (Conservation.wordTag sreq.changeCommitment refund) creq
              (encSilentOption encSpendReply none) st' fun sig =>
                (encSilentOption encSpendReply (some ⟨refund, sig⟩),
                  { st' with accepted := st'.accepted ++ [creq] })
          else
            pure (encSilentOption encSpendReply none, st')
    else
      pure (encSilentOption encSpendReply none, st)
  else
    pure (encSilentOption encSpendReply none, st)

/-- Stateful handler for `romDraftBridgeAdversaryWord`: forwards direct RO queries on channel
`true` with `digestBound n` truncation, simulates `policy`, tickets, `(V4)` range checks, and
pre-refund RO verification on channel `false`, and forwards accepted `Conservation.Request` calls
with `1 + sigBound n tgt.length` truncation. -/
@[expose] def romDraftBridgeHandlerWord {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (sigBound : ℕ → ℕ → ℕ) (digestBound : ℕ → ℕ)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool)
    (verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool)
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (n : ℕ) (keys : List Bool) (req : Bool × List Bool)
    (st :
      IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState) :
    FunctionOracleComp Bool (List Bool ×
      IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState) :=
  if req.1 then do
    let yWord ← List.take (digestBound n) <$>
      ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (true, req.2)
    pure (yWord, st)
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
    | .issue ireq => romDraftIssueBranchWord sigBound com bound n ck ireq st
    | .spend sreq =>
        romDraftSpendBranchWord sigBound digestBound com verifyQuery verifyCheck policy bound
          n spk ck sreq st

/-- Uniform word realization of `DraftUOVBridge.romDraftBridgeAdversary`. -/
@[expose] def romDraftBridgeAdversaryWord {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (sigBound : ℕ → ℕ → ℕ) (digestBound : ℕ → ℕ)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool)
    (verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool)
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (A : WordROMDraftExtractedAdversary) : UOV.HashAndSign.WordROMExtractedAdversary :=
  fun n keys => do
    let ck := (wordPairDecoder.decode keys).2
    let pst₀ ← ProbOracleComp.sample (policy.policy n ck).init
    let st₀ :
        IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState :=
      ⟨pst₀, [], [], []⟩
    let result ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (romDraftBridgeHandlerWord sigBound digestBound com verifyQuery verifyCheck policy bound
          n keys))
      (A n keys)).run st₀
    return result.1

/-! ### Uniform strict oracle-PPT certificate -/

section PPTProof

private theorem computableInPolyTime_toSpendRequest :
    ComputableInPolyTime
      (fun p : DraftSpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) × ℕ =>
        p.1.toSpendRequest p.2)
      (encProd encDraftSpendRequest encNat) Conservation.encSpendRequest := by
  realize_ppt [DraftSpendRequest.toSpendRequest]

private theorem computableInPolyTime_requestSpend :
    ComputableInPolyTime (Conservation.Request.spend (Nullifier := List Bool)
      (Context := List Bool) (Opening := List Bool) (Commitment := List Bool) (Sig := List Bool))
      Conservation.encSpendRequest Conservation.encWordRequest :=
  (ComputableInPolyTime.of_eq (f := Conservation.requestEquiv.symm)
    (encOut := Conservation.encWordRequest) fun s => by cases s <;> rfl).comp (.sumInr _ _)

attribute [local fun_prop] computableInPolyTime_toSpendRequest computableInPolyTime_requestSpend

private theorem computableInPolyTime_romDraftSpendPreCond {PolicyState : Type}
    {encP : PolicyState ↪ List Bool}
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (bound : ℕ → ℕ)
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × Conservation.ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      Conservation.encComArgs encBits)
    (hbound : ComputableInPolyTime bound encUnary encNat) :
    ComputableInPolyTime
      (fun p : (((ℕ × List Bool) × List Bool) × DraftBridgeState PolicyState) ×
          DraftSpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) =>
        romDraftSpendPreCond (com p.1.1.1.1 p.1.1.1.2) (bound p.1.1.1.1) p.2 p.1.2.accepted)
      (encProd (encProd (encProd encParamInput encBits) (encIssuerState encP)) encDraftSpendRequest)
      encBool := by
  have hcom' := UOV.HashAndSign.computableInPolyTime_com_prod hcom
  have hspent := Conservation.computableInPolyTime_hasSpentNullifier
  dsimp only [romDraftSpendPreCond, DraftSpendRequest.withinRange]
  realize_ppt

private theorem isOraclePPTOn_romDraftIssueBranchWord {PolicyState : Type}
    {encP : PolicyState ↪ List Bool}
    {sigBound : ℕ → ℕ → ℕ}
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) encNatPair encUnary)
    {com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool}
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × Conservation.ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      Conservation.encComArgs encBits)
    {bound : ℕ → ℕ} (hbound : ComputableInPolyTime bound encUnary encNat) :
    IsOraclePPTOn
      (encProd (encProd encParamInput (encIssuerState encP)) encDraftIssueRequest)
      (encProd encBits (encIssuerState encP))
      (fun ⟨⟨⟨n, ck⟩, st⟩, ireq⟩ => romDraftIssueBranchWord sigBound com bound n ck ireq st) := by
  have _ := computableInPolyTime_acceptDraftIssue (encP := encP) com bound hcom hbound
  have _ := Conservation.computableInPolyTime_wordTag
  realize_ppt [romDraftIssueBranchWord, certifyWordQueryROM]

private theorem isOraclePPTOn_romDraftSpendBranchWord {PolicyState : Type}
    {encP : PolicyState ↪ List Bool}
    {sigBound : ℕ → ℕ → ℕ} {digestBound : ℕ → ℕ}
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) encNatPair encUnary)
    (hdigestBound : ComputableInPolyTime digestBound encUnary encUnary)
    {com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool}
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × Conservation.ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      Conservation.encComArgs encBits)
    {verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool}
    (hvq : ComputableInPolyTime (fun p => verifyQuery p.1.1 p.1.2 p.2.1 p.2.2)
      UOV.HashAndSign.encVerifyQueryInput encBits)
    {verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool}
    (hvc : ComputableInPolyTime (fun p => verifyCheck p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      UOV.HashAndSign.encVerifyCheckInput encBool)
    {policy : WordIssuerPolicy PolicyState encP} {policyGrowth : ℕ → List Bool → ℕ}
    (hpolicy : policy.IsPPT policyGrowth)
    {bound : ℕ → ℕ} (hbound : ComputableInPolyTime bound encUnary encNat) :
    IsOraclePPTOn
      (encProd (encProd (encProd encParamInput encBits) (encIssuerState encP)) encDraftSpendRequest)
      (encProd encBits (encIssuerState encP))
      (fun ⟨⟨⟨⟨n, ck⟩, spk⟩, st⟩, sreq⟩ =>
        romDraftSpendBranchWord sigBound digestBound com verifyQuery verifyCheck policy bound
          n spk ck sreq st) := by
  have _ := computableInPolyTime_romDraftSpendPreCond (encP := encP) com bound hcom hbound
  have _ := UOV.HashAndSign.computableInPolyTime_com_prod hcom
  have _ := Conservation.computableInPolyTime_wordTag
  have _ := hpolicy.chooseRefund
  dsimp only [UOV.HashAndSign.encVerifyQueryInput, UOV.HashAndSign.encVerifyCheckInput] at hvq hvc
  realize_ppt [romDraftSpendBranchWord, certifyWordQueryROM]

private theorem isOraclePPTOn_romDraftBridgeHandlerWord {PolicyState : Type}
    {encP : PolicyState ↪ List Bool}
    {sigBound : ℕ → ℕ → ℕ} {digestBound : ℕ → ℕ}
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) encNatPair encUnary)
    (hdigestBound : ComputableInPolyTime digestBound encUnary encUnary)
    {com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool}
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × Conservation.ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      Conservation.encComArgs encBits)
    {verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool}
    (hvq : ComputableInPolyTime (fun p => verifyQuery p.1.1 p.1.2 p.2.1 p.2.2)
      UOV.HashAndSign.encVerifyQueryInput encBits)
    {verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool}
    (hvc : ComputableInPolyTime (fun p => verifyCheck p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      UOV.HashAndSign.encVerifyCheckInput encBool)
    {policy : WordIssuerPolicy PolicyState encP} {policyGrowth : ℕ → List Bool → ℕ}
    (hpolicy : policy.IsPPT policyGrowth)
    {bound : ℕ → ℕ} (hbound : ComputableInPolyTime bound encUnary encNat) :
    IsOraclePPTOn
      (encHandlerCall encParamInput encBool (encIssuerState encP))
      (encProd encBits (encIssuerState encP))
      (fun ⟨caller, req, st⟩ =>
        romDraftBridgeHandlerWord sigBound digestBound com verifyQuery verifyCheck policy bound
          caller.1 caller.2 req st) := by
  dsimp only [romDraftBridgeHandlerWord, encHandlerCall]
  refine IsOraclePPTOn.cond (by realize_ppt) (by realize_ppt) ?_
  refine isOraclePPTOn_draftQueryCases
    (q := fun p : (ℕ × List Bool) × (Bool × List Bool) × DraftBridgeState PolicyState =>
      draftQueryDecoder.decode p.2.1.2) ?_ ?_ ?_ ?_
  · fun_prop
  · have _ := hpolicy.agreeIssue
    realize_ppt
  · have _ := isOraclePPTOn_romDraftIssueBranchWord (encP := encP) hsigBound hcom hbound
    realize_ppt
  · have _ := isOraclePPTOn_romDraftSpendBranchWord (encP := encP) hsigBound hdigestBound hcom
      hvq hvc hpolicy hbound
    realize_ppt

private theorem exists_of_acceptDraftIssue_eq_some {PolicyState : Type}
    {com : List Bool → List Bool → ℕ → List Bool → List Bool} {bound : ℕ}
    {ireq : DraftIssueRequest (List Bool) (List Bool) (List Bool)}
    {st : DraftBridgeState PolicyState} {creq : DraftWordReq}
    (hacc : acceptDraftIssue com bound ireq st = some creq) :
    ∃ agreed ∈ st.pending,
      com ireq.nullifier agreed.ctx agreed.amount ireq.opening = ireq.commitment ∧
      creq = .issue ⟨agreed.ctx, agreed.amount, ireq.commitment, ireq.nullifier, ireq.opening⟩ := by
  simp only [acceptDraftIssue] at hacc
  rcases hlkp : st.pending[ireq.ticket]? with _ | agreed <;> simp only [hlkp] at hacc
  · nomatch hacc
  · split_ifs at hacc with hcond
    exact ⟨agreed, List.mem_of_getElem? hlkp, hcond.2.2.2, (Option.some.inj hacc).symm⟩

private theorem mem_support_certifyWordQueryROM {PolicyState : Type}
    {sigBound : ℕ → ℕ → ℕ} {n : ℕ} {tgt : List Bool} {creq : DraftWordReq}
    {noneReply : List Bool} {rejSt : DraftBridgeState PolicyState}
    {commit : List Bool → List Bool × DraftBridgeState PolicyState}
    {res : List Bool × DraftBridgeState PolicyState}
    (h : res ∈ OracleComp.support
      (certifyWordQueryROM sigBound n tgt creq noneReply rejSt commit)) :
    res = (noneReply, rejSt) ∨ ∃ sig, res = commit sig := by
  supp_cases h [certifyWordQueryROM, OracleComp.support] with ⟨raw, -, rfl⟩
  cases (Decoder.option Decoder.bits).decode raw with
  | none => exact .inl rfl
  | some sig => exact .inr ⟨sig, rfl⟩

private structure DraftROMPolyConsts where
  (qC qD pc pd dc dd gC gD aC aD rC rD : ℕ)

private abbrev DraftROMPolyConsts.Q {PolicyState : Type} (B : DraftROMPolyConsts)
    (a : DraftBridgeCaller PolicyState) : ℕ :=
  B.qC * (a.1.1 + a.1.2.length + 2) ^ B.qD

private abbrev DraftROMPolyConsts.qDecBound {PolicyState : Type} (B : DraftROMPolyConsts)
    (a : DraftBridgeCaller PolicyState) : ℕ :=
  B.dc * (B.Q a + 1) ^ B.dd

private abbrev DraftROMPolyConsts.pDecBound {PolicyState : Type} (B : DraftROMPolyConsts)
    (encP : PolicyState ↪ List Bool) (a : DraftBridgeCaller PolicyState) : ℕ :=
  B.pc * ((encProd encParamInput encP a).length + 1) ^ B.pd

private abbrev DraftROMPolyConsts.pStep {PolicyState : Type} (B : DraftROMPolyConsts)
    (encP : PolicyState ↪ List Bool) (a : DraftBridgeCaller PolicyState) : ℕ :=
  B.gC * (2 * (encProd encParamInput encP a).length + 2 * B.qDecBound a + 2) ^ B.gD

private abbrev DraftROMPolyConsts.maxPst {PolicyState : Type} (B : DraftROMPolyConsts)
    (encP : PolicyState ↪ List Bool) (a : DraftBridgeCaller PolicyState) : ℕ :=
  (encProd encParamInput encP a).length + B.Q a * B.pStep encP a

private abbrev DraftROMPolyConsts.polIn {PolicyState : Type} (B : DraftROMPolyConsts)
    (encP : PolicyState ↪ List Bool) (a : DraftBridgeCaller PolicyState) : ℕ :=
  2 * (encProd encParamInput encP a).length + 2 * B.pDecBound encP a +
    2 * B.qDecBound a + 2 * B.maxPst encP a + 10

private abbrev DraftROMPolyConsts.polMax {PolicyState : Type} (B : DraftROMPolyConsts)
    (encP : PolicyState ↪ List Bool) (a : DraftBridgeCaller PolicyState) : ℕ :=
  B.aC * B.polIn encP a ^ B.aD + B.rC * B.polIn encP a ^ B.rD

private abbrev DraftROMPolyConsts.ticketMax {PolicyState : Type} (B : DraftROMPolyConsts)
    (encP : PolicyState ↪ List Bool) (a : DraftBridgeCaller PolicyState) : ℕ :=
  2 * B.qDecBound a + 2 * B.polMax encP a + 2

private abbrev DraftROMPolyConsts.maxOut {PolicyState : Type} (B : DraftROMPolyConsts)
    (encP : PolicyState ↪ List Bool) (a : DraftBridgeCaller PolicyState) : ℕ :=
  2 * B.pStep encP a + 8 * B.ticketMax encP a + 8 * B.qDecBound a + 4 * B.polMax encP a + 40

private abbrev DraftROMPolyConsts.inv {PolicyState : Type} (B : DraftROMPolyConsts)
    (encP : PolicyState ↪ List Bool) (a : DraftBridgeCaller PolicyState) (k : ℕ)
    (st : DraftBridgeState PolicyState) : Prop :=
  (encP st.policyState).length ≤ (encP a.2).length + k * B.pStep encP a ∧
    ∀ t ∈ st.pending, (encAgreedTicket t).length ≤ B.ticketMax encP a

private theorem draftROM_policyStep {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (B : DraftROMPolyConsts) {policyGrowth : ℕ → List Bool → ℕ}
    (hpgBound : ∀ x, policyGrowth x.1 x.2 ≤ B.gC * ((encProd encUnary encBits x).length + 1) ^ B.gD)
    (a : DraftBridgeCaller PolicyState) (k : ℕ) (hk : k < B.Q a)
    (st : DraftBridgeState PolicyState)
    (hpstLen : (encP st.policyState).length ≤ (encP a.2).length + k * B.pStep encP a)
    (hpendMem : ∀ t ∈ st.pending, (encAgreedTicket t).length ≤ B.ticketMax encP a)
    (hckLen : (wordPairDecoder.decode a.1.2).2.length ≤ B.pDecBound encP a)
    {X : Type} (encX : X ↪ List Bool) (x : X) (polRes : Option ℕ × PolicyState)
    {C D : ℕ} (hx : (encX x).length ≤ B.qDecBound a)
    (hgrow : (encP polRes.2).length ≤ (encP st.policyState).length + policyGrowth a.1.1 (encX x))
    (hout : (encProd (encSilentOption encNat) encP polRes).length ≤
      C * ((encProd encParamInput (encProd encX encP)
        ((a.1.1, (wordPairDecoder.decode a.1.2).2), x, st.policyState)).length + 1) ^ D) :
    (encP polRes.2).length ≤ (encP st.policyState).length + B.pStep encP a ∧
    (encProd (encSilentOption encNat) encP polRes).length ≤ C * B.polIn encP a ^ D ∧
    (B.inv encP a (k + 1) { st with policyState := polRes.2 } ∧
      (encIssuerState encP { st with policyState := polRes.2 }).length ≤
        (encIssuerState encP st).length + B.maxOut encP a) := by
  have hpstMax : (encP st.policyState).length ≤ B.maxPst encP a := by
    have hm := Nat.mul_le_mul_right (B.pStep encP a) hk.le
    dsimp only [DraftROMPolyConsts.maxPst]
    enc_len [encParamInput]
  have hg : policyGrowth a.1.1 (encX x) ≤ B.pStep encP a := by
    refine (hpgBound (a.1.1, encX x)).trans ?_
    dsimp only [DraftROMPolyConsts.pStep]
    gcongr B.gC * ?_ ^ B.gD
    enc_len [encParamInput]
  refine ⟨by omega, hout.trans ?_, ⟨?_, hpendMem⟩, ?_⟩
  · dsimp only [DraftROMPolyConsts.polIn]
    gcongr C * ?_ ^ D
    enc_len [encParamInput]
  · dsimp only
    rw [Nat.succ_mul]
    omega
  · dsimp only [DraftROMPolyConsts.maxOut]
    enc_len [encIssuerState_apply]

private theorem draftROM_certifyAcceptedStep {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (B : DraftROMPolyConsts) (a : DraftBridgeCaller PolicyState) (k : ℕ)
    {sigBound : ℕ → ℕ → ℕ} {n : ℕ} {tgt : List Bool} {creq : DraftWordReq}
    {noneReply : List Bool} {st rejSt : DraftBridgeState PolicyState}
    {reply : List Bool → List Bool} {cons : List ℕ}
    {res : List Bool × DraftBridgeState PolicyState}
    (hres : res ∈ OracleComp.support
      (certifyWordQueryROM sigBound n tgt creq noneReply rejSt fun sig =>
        (reply sig, { rejSt with consumed := cons, accepted := rejSt.accepted ++ [creq] })))
    (hrej : B.inv encP a (k + 1) rejSt ∧
      (encIssuerState encP rejSt).length ≤ (encIssuerState encP st).length + B.maxOut encP a)
    (hpst : (encP rejSt.policyState).length ≤ (encP st.policyState).length + B.pStep encP a)
    (hpend : rejSt.pending = st.pending) (hcons0 : rejSt.consumed = st.consumed)
    (hacc0 : rejSt.accepted = st.accepted)
    (hbound : 2 * (encList encNat cons).length + 2 * (Conservation.encWordRequest creq).length ≤
      2 * (encList encNat rejSt.consumed).length + 4 * B.ticketMax encP a +
        4 * B.qDecBound a + 2 * B.polMax encP a + 16) :
    B.inv encP a (k + 1) res.2 ∧
      (encIssuerState encP res.2).length ≤ (encIssuerState encP st).length + B.maxOut encP a := by
  rcases mem_support_certifyWordQueryROM hres with rfl | ⟨sig, rfl⟩
  · exact hrej
  · have hacc := length_encList_append_singleton Conservation.encWordRequest rejSt.accepted creq
    refine ⟨hrej.1, ?_⟩
    dsimp only [DraftROMPolyConsts.maxOut]
    rw [hcons0] at hbound
    rw [hacc0] at hacc
    rw [hpend, hacc0]
    enc_len [encIssuerState_apply, Conservation.encRequestLog]

/-- `romDraftBridgeAdversaryWord` is uniform strict oracle PPT whenever `sigBound`, `digestBound`,
`com`, `verifyQuery`, `verifyCheck`, `policy`, `bound`, and `A` are efficient. -/
theorem isOraclePPT_romDraftBridgeAdversaryWord {PolicyState : Type}
    {encP : PolicyState ↪ List Bool}
    {sigBound : ℕ → ℕ → ℕ} {digestBound : ℕ → ℕ}
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) encNatPair encUnary)
    (hdigestBound : ComputableInPolyTime digestBound encUnary encUnary)
    {com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool}
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × Conservation.ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      Conservation.encComArgs encBits)
    {verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool}
    (hvq : ComputableInPolyTime (fun p => verifyQuery p.1.1 p.1.2 p.2.1 p.2.2)
      UOV.HashAndSign.encVerifyQueryInput encBits)
    {verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool}
    (hvc : ComputableInPolyTime (fun p => verifyCheck p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      UOV.HashAndSign.encVerifyCheckInput encBool)
    {policy : WordIssuerPolicy PolicyState encP} {policyGrowth : ℕ → List Bool → ℕ}
    (hpolicy : policy.IsPPT policyGrowth)
    {bound : ℕ → ℕ} (hbound : ComputableInPolyTime bound encUnary encNat)
    {A : WordROMDraftExtractedAdversary} (hA : IsOraclePPT encBits A) :
    IsOraclePPT encBits
      (romDraftBridgeAdversaryWord sigBound digestBound com verifyQuery verifyCheck policy
        bound A) := by
  let encCaller : DraftBridgeCaller PolicyState ↪ List Bool := encProd encParamInput encP
  let encSt : DraftBridgeState PolicyState ↪ List Bool := encIssuerState encP
  obtain ⟨qC, qD, hqb⟩ := hA.query_bounds
  obtain ⟨pc, pd, hkeysBound⟩ := wordPairDecoder.computableInPolyTime.polyBounded_length.exists_le
  obtain ⟨dc, dd, hdecBound⟩ := draftQueryDecoder.computableInPolyTime.polyBounded_length.exists_le
  obtain ⟨gC, gD, hpgBound⟩ := hpolicy.policyGrowth_polyBounded.exists_le
  obtain ⟨aC, aD, hagreeLen⟩ := hpolicy.agreeIssue.length_le
  obtain ⟨rC, rD, hrefundLen⟩ := hpolicy.chooseRefund.length_le
  let B : DraftROMPolyConsts := ⟨qC, qD, pc, pd, dc, dd, gC, gD, aC, aD, rC, rD⟩
  suffices hrun : IsOraclePPTOn encCaller (encProd encBits encSt)
      (fun a => (OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (romDraftBridgeHandlerWord sigBound digestBound com verifyQuery verifyCheck policy bound
            a.1.1 a.1.2))
        (A a.1.1 a.1.2)).run ⟨a.2, [], [], []⟩) by
    have _ := hpolicy.init
    rw [IsOraclePPT]
    realize_ppt [romDraftBridgeAdversaryWord]
  refine hA.on.run_interpret_preprocess_open_of_budget (input := encCaller)
    (operationEncoding := encBool) (stateEncoding := encSt)
    (handler := fun a => romDraftBridgeHandlerWord sigBound digestBound com verifyQuery verifyCheck
      policy bound a.1.1 a.1.2)
    (prepare := fun a => a.1) (initial := fun a => ⟨a.2, [], [], []⟩) (budget := B.Q)
    (growth := B.maxOut encP) (.fst _ _)
    (by
      have _ := isOraclePPTOn_romDraftBridgeHandlerWord (encP := encP) hsigBound hdigestBound hcom
        hvq hvc hpolicy hbound
      realize_ppt)
    (by realize_ppt)
    (by
      dsimp only [encCaller, encParamInput]
      fun_prop)
    (fun a => (hqb a.1.1 a.1.2).1) (fun a => (hqb a.1.1 a.1.2).2) (B.inv encP)
    (fun a => ⟨by simp, fun _ h => by cases h⟩) (by growth_poly) ?_
  intro a k req st hk _ ⟨hpstLen, hpendMem⟩ res hres
  have hkeep : B.inv encP a (k + 1) st ∧ (encSt st).length ≤ (encSt st).length + B.maxOut encP a :=
    ⟨⟨(hpstLen.trans (Nat.add_le_add_left (Nat.le_add_right _ _) _)).trans_eq
      (congrArg ((encP a.2).length + ·) (Nat.add_one_mul k (B.pStep encP a)).symm), hpendMem⟩,
      Nat.le_add_right _ _⟩
  cases hOp : req.1
  · have hckLen : (wordPairDecoder.decode a.1.2).2.length ≤ B.pDecBound encP a := by
      refine le_trans ?_ ((hkeysBound a.1.2).trans ?_)
      · dsimp only [encWordPair]
        enc_len
      · dsimp only [DraftROMPolyConsts.pDecBound, encCaller, encParamInput]
        gcongr B.pc * ?_ ^ B.pd
        enc_len [encBits_apply]
    have hqdec : (encDraftQuery (draftQueryDecoder.decode req.2)).length ≤ B.qDecBound a :=
      (hdecBound req.2).trans (by
        dsimp only [DraftROMPolyConsts.qDecBound]
        gcongr B.dc * ?_ ^ B.dd
        enc_len [encBits_apply])
    cases hq : draftQueryDecoder.decode req.2 <;>
      simp only [hq, encDraftQuery, draftQueryEquiv, Function.Embedding.trans_apply,
        Equiv.coe_toEmbedding, Equiv.coe_fn_mk, encSum_inl, encSum_inr, List.length_cons] at hqdec
    case agreeIssue ctx hint =>
      simp only [romDraftBridgeHandlerWord, hOp, Bool.false_eq_true, ↓reduceIte, hq] at hres
      supp_cases hres [OracleComp.support] with ⟨polRes, hpolS, rfl⟩
      have hpol := (ProbOracleComp.support_sample _).subset hpolS
      obtain ⟨hgrow, hout, hkeep'⟩ := draftROM_policyStep B hpgBound a k hk st hpstLen hpendMem
        hckLen _ (ctx, hint) polRes (by omega)
        (hpolicy.agreeIssue_state_le _ _ ctx hint _ polRes hpol) (hagreeLen _ polRes hpol)
      rcases polRes with ⟨_ | amt, pst'⟩
      · exact hkeep'
      · dsimp only at hgrow
        have htick : (encAgreedTicket ⟨ctx, amt⟩).length ≤ B.ticketMax encP a := by
          dsimp only [DraftROMPolyConsts.ticketMax, DraftROMPolyConsts.polMax, B] at hqdec hout ⊢
          enc_len [encAgreedTicket_apply] at hqdec hout ⊢
        have := length_encList_append_singleton encAgreedTicket st.pending ⟨ctx, amt⟩
        refine ⟨⟨hkeep'.1.1, fun t ht => (List.mem_append.1 ht).elim (hpendMem t)
          fun h => List.mem_singleton.1 h ▸ htick⟩, ?_⟩
        dsimp only [encSt, DraftROMPolyConsts.maxOut]
        enc_len [encIssuerState_apply]
    case issue ireq =>
      cases hacc : acceptDraftIssue (com a.1.1 (wordPairDecoder.decode a.1.2).2)
          (bound a.1.1) ireq st with
      | none =>
        supp_cases hres [romDraftBridgeHandlerWord, hOp, hq, romDraftIssueBranchWord, hacc,
          OracleComp.support]
        exact hkeep
      | some creq =>
        simp only [romDraftBridgeHandlerWord, hOp, Bool.false_eq_true, ↓reduceIte, hq,
          romDraftIssueBranchWord, hacc] at hres
        obtain ⟨agreed, hagMem, -, rfl⟩ := exists_of_acceptDraftIssue_eq_some hacc
        have htickA := hpendMem agreed hagMem
        refine draftROM_certifyAcceptedStep B a k hres hkeep (Nat.le_add_right _ _) rfl rfl rfl ?_
        enc_len [Conservation.encWordRequest, Conservation.encRequestSum, Conservation.requestEquiv,
          Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk,
          Conservation.encIssueRequest_apply, encAgreedTicket_apply, encDraftIssueRequest_apply]
          at htickA hqdec ⊢
    case spend sreq =>
      simp only [romDraftBridgeHandlerWord, hOp, Bool.false_eq_true, ↓reduceIte, hq,
        romDraftSpendBranchWord] at hres
      split_ifs at hres with hpre
      · rw [OracleComp.support, OracleComp.mem_supportWith_bind_iff] at hres
        rcases hres with ⟨yWord, -, hres⟩
        split_ifs at hres with hvcOk
        · rw [OracleComp.mem_supportWith_bind_iff] at hres
          rcases hres with ⟨polRes, hpolS, hres⟩
          have hpol := (ProbOracleComp.support_sample _).subset hpolS
          obtain ⟨hgrow, hout, hkeep'⟩ := draftROM_policyStep B hpgBound a k hk st hpstLen
            hpendMem hckLen _ _ polRes (by enc_len [encDraftSpendRequest_apply] at hqdec ⊢)
            (hpolicy.chooseRefund_state_le _ _ _ _ _ _ _ polRes hpol) (hrefundLen _ polRes hpol)
          rcases polRes with ⟨_ | refund, pst'⟩
          · supp_cases hres [OracleComp.support]
            exact hkeep'
          · dsimp only at hres
            split_ifs at hres with hlt
            · refine draftROM_certifyAcceptedStep B a k hres hkeep' hgrow rfl rfl rfl ?_
              dsimp only [DraftROMPolyConsts.polMax, B] at hqdec hout ⊢
              enc_len [Conservation.encWordRequest, Conservation.encRequestSum,
                Conservation.requestEquiv, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
                Equiv.coe_fn_mk, Conservation.encSpendRequest_apply,
                DraftSpendRequest.toSpendRequest, encDraftSpendRequest_apply] at hqdec hout ⊢
            · supp_cases hres [OracleComp.support]
              exact hkeep'
        · supp_cases hres [OracleComp.support]
          exact hkeep
      · supp_cases hres [OracleComp.support]
        exact hkeep
  · simp only [romDraftBridgeHandlerWord, hOp, ↓reduceIte] at hres
    supp_cases hres [OracleComp.support]
    exact hkeep

end PPTProof

/-! ### Exact PMF law equalities and asymptotic classical-ROM draft-issuer conservation -/

section LawEqualities

private noncomputable def wordRomExtractedOuter {SK Digest : Type}
    [Fintype Digest] [Nonempty Digest] (digestEncoding : Digest ↪ List Bool)
    (scheme : ROMSignature.Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) Digest)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (n : ℕ) (ck : List Bool) (keys : List Bool × SK) :
    Bool × List Bool →
      StateT (List (List Bool × Digest) × List DraftWordReq) PMF (List Bool) :=
  fun (op, word) st =>
    if op then
      (UOV.HashAndSign.romExtractedIssuerHandler (com n ck)
        (UOV.HashAndSign.pairROMScheme scheme Conservation.wordTag) keys (.inr word) st).map
        (Prod.map digestEncoding id)
    else
      (UOV.HashAndSign.romExtractedIssuerHandler (com n ck)
        (UOV.HashAndSign.pairROMScheme scheme Conservation.wordTag) keys
        (.inl (Conservation.wordRequestDecoder.decode word)) st).map
        (Prod.map (encSilentOption encBits) id)

private noncomputable def romDraftBridgeWordJoint {SK Digest PolicyState : Type}
    [Fintype Digest] [Nonempty Digest] {encP : PolicyState ↪ List Bool}
    (digestEncoding : Digest ↪ List Bool)
    (scheme : ROMSignature.Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) Digest)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool)
    (verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool)
    (sigBound : ℕ → ℕ → ℕ) (digestBound : ℕ → ℕ)
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (n : ℕ) (ck : List Bool) (keys : List Bool × SK) :
    Bool × List Bool →
      StateT (DraftBridgeState PolicyState × (List (List Bool × Digest) × List DraftWordReq))
        PMF (List Bool) :=
  fun q state =>
    (ProbOracleComp.runWith (wordRomExtractedOuter digestEncoding scheme com n ck keys)
      (romDraftBridgeHandlerWord sigBound digestBound com verifyQuery verifyCheck policy bound
        n (encWordPair (keys.1, ck)) q state.1)
      state.2).map fun ((a, b), c) => (a, b, c)

private noncomputable def romDraftWordExtractedOracle {SK Digest PolicyState : Type}
    [Fintype Digest] [Nonempty Digest] {encP : PolicyState ↪ List Bool}
    (digestEncoding : Digest ↪ List Bool)
    (scheme : ROMSignature.Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) Digest)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (n : ℕ) (ck : List Bool) (keys : List Bool × SK) :
    Bool × List Bool →
      StateT (List (List Bool × Digest) × DraftBridgeState PolicyState) PMF (List Bool) :=
  fun (op, word) st =>
    if op then
      (romDraftExtractedHandler (com n ck)
        (UOV.HashAndSign.pairROMScheme scheme Conservation.wordTag)
        (policy.policy n ck) (bound n) keys (.inr word) st).map (Prod.map digestEncoding id)
    else
      let q := draftQueryDecoder.decode word
      (romDraftExtractedHandler (com n ck)
        (UOV.HashAndSign.pairROMScheme scheme Conservation.wordTag)
        (policy.policy n ck) (bound n) keys (.inl q) st).map (Prod.map (encDraftReplyFor q) id)

private theorem runWith_certifyWordQueryROM_issue {SK Digest PolicyState : Type}
    [Fintype Digest] [Nonempty Digest] (digestEncoding : Digest ↪ List Bool)
    (scheme : ROMSignature.Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) Digest)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (sigBound : ℕ → ℕ → ℕ) (n : ℕ) (ck : List Bool) (keys : List Bool × SK)
    (hsigLen : ∀ msg coins, coins ∈ (scheme.signCoins keys.2 msg).support →
      ∀ (dCache : List (List Bool × Digest)) sig dCache',
        (sig, dCache') ∈ ((OracleComp.interpret (ROMSignature.oracle Digest)
          (scheme.sign keys.2 msg coins)).run dCache).support →
        sig.length ≤ sigBound n msg.length)
    (ir : Conservation.IssueRequest (List Bool) (List Bool) (List Bool) (List Bool))
    (hir : com n ck ir.nullifier ir.ctx ir.amount ir.opening = ir.commitment)
    (noneReply : List Bool) (rejSt : DraftBridgeState PolicyState)
    (commit : List Bool → List Bool × DraftBridgeState PolicyState)
    (cache : List (List Bool × Digest))
    (hacc : ∀ σ, (commit σ).2.accepted = rejSt.accepted ++ [.issue ir]) :
    (ProbOracleComp.runWith (wordRomExtractedOuter digestEncoding scheme com n ck keys)
      (certifyWordQueryROM sigBound n (Conservation.wordTag ir.commitment 0) (.issue ir)
        noneReply rejSt commit) (cache, rejSt.accepted)).map
        (fun ((a, st'), cache', acc') => (a, (cache', st'), acc')) =
      ((scheme.signCoins keys.2 (Conservation.wordTag ir.commitment 0)).bind fun coins =>
        ((OracleComp.interpret (ROMSignature.oracle Digest)
          (scheme.sign keys.2 (Conservation.wordTag ir.commitment 0) coins)).run cache).map
          fun (sig, cache') =>
            ((commit sig).1, (cache', (commit sig).2), (commit sig).2.accepted)) := by
  simp only [certifyWordQueryROM, wordRomExtractedOuter, Bool.false_eq_true, ↓reduceIte,
    runWith_norm, pmf_norm, PMF.map]
  rw [Conservation.wordRequestDecoder.decode_enc]
  simp only [UOV.HashAndSign.romExtractedIssuerHandler, UOV.HashAndSign.pairROMScheme, hir,
    decide_true, ↓reduceIte, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun coins hcoins =>
    PMF.bind_congr_on_support _ _ _ fun ⟨sig, cache'⟩ hsig => ?_
  have hlen := hsigLen (Conservation.wordTag ir.commitment 0) coins hcoins cache sig cache' hsig
  rw [encSilentOption_some, Nat.add_comm 1, List.take_succ_cons,
    List.take_of_length_le (by simpa [encBits_apply] using hlen),
    ← encSilentOption_some, (Decoder.option Decoder.bits).decode_enc, hacc]

private theorem runWith_certifyWordQueryROM_spend {SK Digest PolicyState : Type}
    [Fintype Digest] [Nonempty Digest] (digestEncoding : Digest ↪ List Bool)
    (scheme : ROMSignature.Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) Digest)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (sigBound : ℕ → ℕ → ℕ) (n : ℕ) (ck : List Bool) (keys : List Bool × SK)
    (hsigLen : ∀ msg coins, coins ∈ (scheme.signCoins keys.2 msg).support →
      ∀ (dCache : List (List Bool × Digest)) sig dCache',
        (sig, dCache') ∈ ((OracleComp.interpret (ROMSignature.oracle Digest)
          (scheme.sign keys.2 msg coins)).run dCache).support →
        sig.length ≤ sigBound n msg.length)
    (sr : Conservation.SpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (noneReply : List Bool) (rejSt : DraftBridgeState PolicyState)
    (hcom : com n ck sr.newNullifier sr.ctx sr.newCredit sr.newOpening = sr.changeCommitment)
    (hbal : sr.oldCredit + sr.oldRefund = sr.newCredit + sr.debit)
    (hfresh : Conservation.hasSpentNullifier rejSt.accepted sr.ctx sr.nullifier = false)
    (cache : List (List Bool × Digest))
    (hreplay : (OracleComp.interpret (ROMSignature.oracle Digest)
        (scheme.verify keys.1
          (Conservation.wordTag
            (com n ck sr.inputNote.nullifier sr.inputNote.context sr.inputNote.credit sr.oldOpening)
            sr.inputNote.refund)
          sr.signature)).run cache = PMF.pure (true, cache))
    (commit : List Bool → List Bool × DraftBridgeState PolicyState)
    (hacc : ∀ σ, (commit σ).2.accepted = rejSt.accepted ++ [.spend sr]) :
    (ProbOracleComp.runWith (wordRomExtractedOuter digestEncoding scheme com n ck keys)
      (certifyWordQueryROM sigBound n (Conservation.wordTag sr.changeCommitment sr.refund)
        (.spend sr) noneReply rejSt commit) (cache, rejSt.accepted)).map
        (fun ((a, st'), cache', acc') => (a, (cache', st'), acc')) =
      ((scheme.signCoins keys.2 (Conservation.wordTag sr.changeCommitment sr.refund)).bind
        fun coins =>
        ((OracleComp.interpret (ROMSignature.oracle Digest)
          (scheme.sign keys.2 (Conservation.wordTag sr.changeCommitment sr.refund) coins)).run
          cache).map
          fun (sig, cache') =>
            ((commit sig).1, (cache', (commit sig).2), (commit sig).2.accepted)) := by
  simp only [certifyWordQueryROM, wordRomExtractedOuter, Bool.false_eq_true, ↓reduceIte,
    runWith_norm, pmf_norm, PMF.map]
  rw [Conservation.wordRequestDecoder.decode_enc]
  simp only [UOV.HashAndSign.romExtractedIssuerHandler, UOV.HashAndSign.pairROMScheme,
    Credit.target, hcom, hbal, hfresh, hreplay, decide_true, Bool.not_false, Bool.and_true,
    ↓reduceIte, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun coins hcoins =>
    PMF.bind_congr_on_support _ _ _ fun ⟨sig, cache'⟩ hsig => ?_
  have hlen := hsigLen (Conservation.wordTag sr.changeCommitment sr.refund) coins hcoins cache sig
    cache' hsig
  rw [encSilentOption_some, Nat.add_comm 1, List.take_succ_cons,
    List.take_of_length_le (by simpa [encBits_apply] using hlen),
    ← encSilentOption_some, (Decoder.option Decoder.bits).decode_enc, hacc]

/-- Exact simulation equality at bit-string word instances: running
`UOV.HashAndSign.romExtractedConservationExperiment` on
`(romDraftBridgeAdversaryWord ... A).toTyped digestEncoding n ck` has the exact same `PMF` law as
running it on `DraftUOVBridge.romDraftBridgeAdversary ... (A.toTyped digestEncoding n ck)`,
whenever `scheme.verify` decomposes via `(verifyQuery, verifyCheck)` and `sigBound`/`digestBound`
upper-bound supported signature and digest word lengths. -/
theorem eval_romDraftBridgeAdversaryWord_eq {SK Digest PolicyState : Type}
    [Fintype Digest] [Nonempty Digest] {encP : PolicyState ↪ List Bool}
    (digestEncoding : Digest ↪ List Bool)
    (scheme : ROMSignature.Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) Digest)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool)
    (verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool)
    (sigBound : ℕ → ℕ → ℕ) (digestBound : ℕ → ℕ)
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (n : ℕ) (ck : List Bool)
    (hverify : ∀ pk m sig,
      scheme.verify pk m sig = (do
        let d ← OracleComp.query (verifyQuery n pk m sig)
        pure (verifyCheck n pk m sig (digestEncoding d))))
    (hsigLen : ∀ pk sk, (pk, sk) ∈ scheme.keyGen.support →
      ∀ msg coins, coins ∈ (scheme.signCoins sk msg).support →
        ∀ (dCache : List (List Bool × Digest)) sig dCache',
          (sig, dCache') ∈ ((OracleComp.interpret (ROMSignature.oracle Digest)
            (scheme.sign sk msg coins)).run dCache).support →
          sig.length ≤ sigBound n msg.length)
    (hdigestLen : ∀ d : Digest, (digestEncoding d).length ≤ digestBound n)
    (A : WordROMDraftExtractedAdversary) :
    UOV.HashAndSign.romExtractedConservationExperiment (com n ck)
        (UOV.HashAndSign.pairROMScheme scheme Conservation.wordTag)
        ((romDraftBridgeAdversaryWord sigBound digestBound com verifyQuery verifyCheck policy
          bound A).toTyped digestEncoding n ck) =
      UOV.HashAndSign.romExtractedConservationExperiment (com n ck)
        (UOV.HashAndSign.pairROMScheme scheme Conservation.wordTag)
        (romDraftBridgeAdversary (com n ck)
          (UOV.HashAndSign.pairROMScheme scheme Conservation.wordTag)
          (policy.policy n ck) (bound n) (A.toTyped digestEncoding n ck)) := by
  rw [← eval_romDraftExtractedConservationExperiment_eq (com n ck)
    (UOV.HashAndSign.pairROMScheme scheme Conservation.wordTag)
    (policy.policy n ck) (bound n) (A.toTyped digestEncoding n ck)]
  have htrace :
      (UOV.HashAndSign.runROMExtractedConservation (com n ck)
          (UOV.HashAndSign.pairROMScheme scheme Conservation.wordTag)
          ((romDraftBridgeAdversaryWord sigBound digestBound com verifyQuery verifyCheck policy
            bound A).toTyped digestEncoding n ck)).map (fun (ctx, _, acc) => (ctx, acc)) =
        (runROMDraftExtractedConservation (com n ck)
          (UOV.HashAndSign.pairROMScheme scheme Conservation.wordTag)
          (policy.policy n ck) (bound n) (A.toTyped digestEncoding n ck)).map
          (fun (ctx, _, ist) => (ctx, ist.accepted)) := by
    simp only [UOV.HashAndSign.runROMExtractedConservation, runROMDraftExtractedConservation,
      UOV.HashAndSign.WordROMExtractedAdversary.toTyped, WordROMDraftExtractedAdversary.toTyped,
      romDraftBridgeAdversaryWord, wordPairDecoder.decode_enc, PMF.map_bind, pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
    rw [ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_sample]
    simp only [PMF.map_bind, pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun pst₀ _ => ?_
    let ist₀ : DraftBridgeState PolicyState := ⟨pst₀, [], [], []⟩
    rw [ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_run_interpret]
    have hsim := ProbOracleComp.runWith_map_state_extra_of_redundant
      (romDraftBridgeWordJoint digestEncoding scheme com verifyQuery verifyCheck sigBound
        digestBound policy bound n ck keys)
      (romDraftWordExtractedOracle digestEncoding scheme com policy bound n ck keys)
      (fun (ist, cache, _) => (cache, ist))
      (fun (_, _, acc) => acc)
      (fun t => t.2.accepted)
      (fun q ⟨ist, cache, acc⟩ hstate => ?_)
      (A n (encWordPair (keys.1, ck))) (ist₀, ([], [])) rfl
    · have hOuterL :
          (fun q : Bool × List Bool => ProbOracleComp.runWith
              (UOV.HashAndSign.romExtractedIssuerHandler (com n ck)
                (UOV.HashAndSign.pairROMScheme scheme Conservation.wordTag) keys)
              (if q.1 = true then ⇑digestEncoding <$> ProbOracleComp.query (Sum.inr q.2)
               else ⇑(encSilentOption encBits) <$>
                 ProbOracleComp.query (Sum.inl (Conservation.wordRequestDecoder.decode q.2)))) =
            wordRomExtractedOuter digestEncoding scheme com n ck keys := by
        funext ⟨op, word⟩ st
        cases op <;> simp [wordRomExtractedOuter, runWith_norm, pmf_norm, PMF.map]
      have hOuterR :
          (fun q : Bool × List Bool => ProbOracleComp.runWith
              (romDraftExtractedHandler (com n ck)
                (UOV.HashAndSign.pairROMScheme scheme Conservation.wordTag)
                (policy.policy n ck) (bound n) keys)
              (if q.1 = true then ⇑digestEncoding <$> ProbOracleComp.query (Sum.inr q.2)
               else encDraftReplyFor (draftQueryDecoder.decode q.2) <$>
                 ProbOracleComp.query (Sum.inl (draftQueryDecoder.decode q.2)))) =
            romDraftWordExtractedOracle digestEncoding scheme com policy bound n ck keys := by
        funext ⟨op, word⟩ st
        cases op <;> simp [romDraftWordExtractedOracle, runWith_norm, pmf_norm, PMF.map]
      have hsim' := congrArg (PMF.map fun (ctx, _, acc) => (ctx, acc)) hsim
      unfold romDraftBridgeWordJoint at hsim'
      rw [← hOuterL, ← hOuterR] at hsim'
      simpa only [StateT.run, runWith_norm, pmf_norm, PMF.map, Function.comp_def] using hsim'
    · dsimp only at hstate
      subst hstate
      rcases q with ⟨isHash, word⟩
      cases isHash
      · dsimp only [romDraftBridgeWordJoint, romDraftWordExtractedOracle]
        simp only [romDraftBridgeHandlerWord, romDraftExtractedHandler, romDraftStep,
          Bool.false_eq_true, ↓reduceIte, wordPairDecoder.decode_enc, PMF.map_comp,
          Function.comp_def, Prod.map, id_eq]
        cases hq : draftQueryDecoder.decode word with
        | agreeIssue ctx hint =>
          dsimp only [draftReply]
          simp only [encDraftReplyFor, runWith_norm, pmf_norm, StateT.run_bind, StateT.run_lift,
            PMF.map]
          refine congrArg (PMF.bind _) (funext fun ⟨amt?, pst'⟩ => ?_)
          cases amt? <;> simp [agreeIssueTransition, runWith_norm, pmf_norm]
        | issue ireq =>
          dsimp only [draftReply, romDraftIssueBranchWord]
          cases hacc : acceptDraftIssue (com n ck) (bound n) ireq ist with
          | none => simp [encDraftReplyFor, runWith_norm, pmf_norm]
          | some creq =>
            obtain ⟨agreed, -, hcomEq, rfl⟩ := exists_of_acceptDraftIssue_eq_some hacc
            simpa only [encDraftReplyFor, UOV.HashAndSign.pairROMScheme,
              Conservation.Request.signedMessage, commitDraftIssue, runWith_norm, pmf_norm,
              StateT.run_bind, StateT.run_pure, StateT.run_lift, PMF.map,
              Function.comp_def] using
              runWith_certifyWordQueryROM_issue digestEncoding scheme com sigBound n ck keys
                (hsigLen keys.1 keys.2 hkeys)
                ⟨agreed.ctx, agreed.amount, ireq.commitment, ireq.nullifier, ireq.opening⟩
                hcomEq (encSilentOption encBits none) ist
                (fun sig => (encSilentOption encBits (some sig),
                  { ist with
                    consumed := ireq.ticket :: ist.consumed
                    accepted := ist.accepted ++
                      [.issue ⟨agreed.ctx, agreed.amount, ireq.commitment, ireq.nullifier,
                        ireq.opening⟩] }))
                cache (fun _ => rfl)
        | spend sreq =>
          dsimp only [draftReply, romDraftSpendBranchWord]
          split_ifs with hpre
          swap
          · simp [encDraftReplyFor, runWith_norm, pmf_norm]
          simp only [UOV.HashAndSign.pairROMScheme, Credit.target, hverify,
            OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.interpret_pure,
            StateT.run_bind, StateT.run_pure, wordRomExtractedOuter, ↓reduceIte,
            UOV.HashAndSign.romExtractedIssuerHandler, runWith_norm, pmf_norm, PMF.map]
          refine PMF.bind_congr_on_support _ _ _ fun ⟨d, cache₁⟩ hd => ?_
          rw [List.take_of_length_le (hdigestLen d)]
          cases hok : verifyCheck n keys.1
              (Conservation.wordTag
                (com n ck sreq.nullifier sreq.ctx sreq.oldCredit sreq.oldOpening)
                sreq.oldRefund)
              sreq.signature (digestEncoding d)
          · simp [encDraftReplyFor, runWith_norm, pmf_norm]
          · simp only [↓reduceIte, runWith_norm, pmf_norm, StateT.run_bind, StateT.run_lift]
            refine congrArg (PMF.bind _) (funext fun ⟨refund?, pst'⟩ => ?_)
            rcases refund? with _ | refund
            · simp [acceptedSpendRefund, encDraftReplyFor, runWith_norm, pmf_norm]
            · dsimp only [acceptedSpendRefund]
              split_ifs with href
              swap
              · simp [encDraftReplyFor, runWith_norm, pmf_norm]
              have hlk :=
                (@RandomOracle.mem_support_memoize_lookup (List Bool) Digest
                  instBEqOfDecidableEq _
                  (fun _ => PMF.uniformOfFintype Digest) _ _ _ _ hd).1
              have hreplay' :
                  (OracleComp.interpret (ROMSignature.oracle Digest)
                    (scheme.verify keys.1
                      (Conservation.wordTag
                        (com n ck sreq.nullifier sreq.ctx sreq.oldCredit sreq.oldOpening)
                        sreq.oldRefund)
                      sreq.signature)).run cache₁ = PMF.pure (true, cache₁) := by
                simp only [hverify, OracleComp.interpret_bind, OracleComp.interpret_query,
                  OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure, ROMSignature.oracle]
                dsimp only [StateT.run]
                rw [@Cslib.memoize_of_some _ _ _ _ instBEqOfDecidableEq _ _ cache₁ d hlk]
                simp [hok, PMF.pure_bind]
              simp only [romDraftSpendPreCond, Bool.and_eq_true, decide_eq_true_eq,
                Bool.not_eq_true'] at hpre
              simpa only [encDraftReplyFor, UOV.HashAndSign.pairROMScheme,
                Conservation.Request.signedMessage, DraftSpendRequest.toSpendRequest,
                Conservation.SpendRequest.inputNote, commitDraftSpend, runWith_norm, pmf_norm,
                StateT.run_bind, StateT.run_pure, StateT.run_lift, PMF.map,
                Function.comp_def] using
                runWith_certifyWordQueryROM_spend digestEncoding scheme com sigBound n ck keys
                  (hsigLen keys.1 keys.2 hkeys)
                  (sreq.toSpendRequest refund) (encSilentOption encSpendReply none)
                  { ist with policyState := pst' } hpre.1.1.2 hpre.1.2 hpre.2 cache₁ hreplay'
                  (fun sig => (encSilentOption encSpendReply (some ⟨refund, sig⟩),
                    { ist with
                      policyState := pst'
                      accepted := ist.accepted ++ [.spend (sreq.toSpendRequest refund)] }))
                  (fun _ => rfl)
      · dsimp only [romDraftBridgeWordJoint, romDraftWordExtractedOracle]
        simp only [romDraftBridgeHandlerWord, romDraftExtractedHandler, romDraftStep,
          wordRomExtractedOuter, UOV.HashAndSign.romExtractedIssuerHandler, ↓reduceIte,
          StateT.run_bind, StateT.run_pure, runWith_norm, pmf_norm, PMF.map, Function.comp_def]
        refine PMF.bind_congr_on_support _ _ _ fun ⟨d, cache'⟩ _ => ?_
        rw [List.take_of_length_le (hdigestLen d)]
  have hmap := congrArg (PMF.map fun (targetCtx, accepted) =>
    decide (Conservation.issuedAmount accepted targetCtx +
      Conservation.grantedRefund accepted targetCtx <
      Conservation.spentDebit accepted targetCtx)) htrace
  simpa only [UOV.HashAndSign.romExtractedConservationExperiment,
    romDraftExtractedConservationExperiment, PMF.map_comp, Function.comp_def] using hmap

/-- Word-level classical-ROM draft-issuer VOLE-ACT credit-conservation game: samples commitment
key `ck ← BitString.sampleList n` and runs `romDraftExtractedConservationExperiment` under
`Conservation.wordNoteCom H n ck`, `UOV.HashAndSign.pairROMScheme (scheme n) wordTag`,
`policy.policy n ck`, `bound n`, and `A.toTyped (digestEncoding n) n ck`. -/
@[expose] noncomputable def romDraftExtractedConservationWordGame {SK PolicyState : Type}
    {Digest : ℕ → Type} [(n : ℕ) → Fintype (Digest n)] [(n : ℕ) → Nonempty (Digest n)]
    {encP : PolicyState ↪ List Bool}
    (digestEncoding : (n : ℕ) → Digest n ↪ List Bool)
    (scheme : (n : ℕ) →
      ROMSignature.Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) (Digest n))
    (H : List Bool → List Bool → List Bool)
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (A : WordROMDraftExtractedAdversary) (n : ℕ) : PMF Bool := do
  let ck ← (BitString.sampleList n).eval
  romDraftExtractedConservationExperiment (Conservation.wordNoteCom H n ck)
    (UOV.HashAndSign.pairROMScheme (scheme n) Conservation.wordTag)
    (policy.policy n ck) (bound n) (A.toTyped (digestEncoding n) n ck)

/-- Exact `PMF` law equality equating `romDraftExtractedConservationWordGame` with
`UOV.HashAndSign.romExtractedConservationWordGame` running `romDraftBridgeAdversaryWord`. -/
theorem eval_romDraftExtractedConservationWordGame_eq {SK PolicyState : Type}
    {Digest : ℕ → Type} [(n : ℕ) → Fintype (Digest n)] [(n : ℕ) → Nonempty (Digest n)]
    {encP : PolicyState ↪ List Bool}
    (digestEncoding : (n : ℕ) → Digest n ↪ List Bool)
    (scheme : (n : ℕ) →
      ROMSignature.Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) (Digest n))
    (H : List Bool → List Bool → List Bool)
    (verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool)
    (verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool)
    (sigBound : ℕ → ℕ → ℕ) (digestBound : ℕ → ℕ)
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (n : ℕ)
    (hverify : ∀ pk m sig,
      (scheme n).verify pk m sig = (do
        let d ← OracleComp.query (verifyQuery n pk m sig)
        pure (verifyCheck n pk m sig (digestEncoding n d))))
    (hsigLen : ∀ pk sk, (pk, sk) ∈ (scheme n).keyGen.support →
      ∀ msg coins, coins ∈ ((scheme n).signCoins sk msg).support →
        ∀ (dCache : List (List Bool × Digest n)) sig dCache',
          (sig, dCache') ∈ ((OracleComp.interpret (ROMSignature.oracle (Digest n))
            ((scheme n).sign sk msg coins)).run dCache).support →
          sig.length ≤ sigBound n msg.length)
    (hdigestLen : ∀ d : Digest n, (digestEncoding n d).length ≤ digestBound n)
    (A : WordROMDraftExtractedAdversary) :
    romDraftExtractedConservationWordGame digestEncoding scheme H policy bound A n =
      UOV.HashAndSign.romExtractedConservationWordGame digestEncoding scheme H
        (romDraftBridgeAdversaryWord sigBound digestBound (Conservation.wordNoteCom H)
          verifyQuery verifyCheck policy bound A) n := by
  simp only [romDraftExtractedConservationWordGame,
    UOV.HashAndSign.romExtractedConservationWordGame, PMF.monad_bind_eq_bind]
  refine PMF.bind_congr_on_support _ _ _ fun ck _ => ?_
  rw [eval_romDraftExtractedConservationExperiment_eq]
  exact (eval_romDraftBridgeAdversaryWord_eq (digestEncoding n) (scheme n)
    (Conservation.wordNoteCom H) verifyQuery verifyCheck sigBound digestBound policy bound n ck
    hverify hsigLen hdigestLen A).symm

/-- Word-level classical-ROM draft-issuer credit conservation for deterministic unsalted
hash-and-sign trapdoor signatures (`UOV.HashAndSign.wordDetScheme sys`): combines
`isOraclePPT_romDraftBridgeAdversaryWord`, `eval_romDraftExtractedConservationWordGame_eq`, and
`UOV.HashAndSign.negligible_romExtractedConservationWord_detScheme_of_wordPreimageSimulatable`. -/
theorem negligible_romDraftExtractedConservationWord_detScheme_of_wordPreimageSimulatable
    (sys : UOV.HashAndSign.WordTrapdoorPreimageSystem)
    (hPR : UOV.HashAndSign.WordPreimageResistant sys)
    (hPS : UOV.HashAndSign.WordPreimageSimulatable sys)
    (H : List Bool → List Bool → List Bool)
    (hHPoly : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hCR : CollisionResistant H)
    {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (policy : WordIssuerPolicy PolicyState encP) {policyGrowth : ℕ → List Bool → ℕ}
    (hpolicy : policy.IsPPT policyGrowth)
    (bound : ℕ → ℕ) (hbound : ComputableInPolyTime bound encUnary encNat)
    (A : WordROMDraftExtractedAdversary) (hA : IsOraclePPT encBits A) :
    Negligible (fun n => Game.succProbability
      (romDraftExtractedConservationWordGame (fun n => encBitString (sys.targetLen n))
        (UOV.HashAndSign.wordDetScheme sys) H policy bound A n)) := by
  obtain ⟨sigBound, hsigPoly, hsigLen⟩ := UOV.HashAndSign.exists_wordDetScheme_sigBound sys
  have hcert := isOraclePPT_romDraftBridgeAdversaryWord hsigPoly sys.targetLen_poly
    (Conservation.computableInPolyTime_wordNoteCom hHPoly)
    UOV.HashAndSign.computableInPolyTime_detVerifyQuery
    (UOV.HashAndSign.computableInPolyTime_detVerifyCheck sys)
    hpolicy hbound hA
  have hEq : ∀ n,
      romDraftExtractedConservationWordGame (fun n => encBitString (sys.targetLen n))
        (UOV.HashAndSign.wordDetScheme sys) H policy bound A n =
      UOV.HashAndSign.romExtractedConservationWordGame (fun n => encBitString (sys.targetLen n))
        (UOV.HashAndSign.wordDetScheme sys) H
        (romDraftBridgeAdversaryWord sigBound sys.targetLen (Conservation.wordNoteCom H)
          UOV.HashAndSign.detVerifyQuery (UOV.HashAndSign.detVerifyCheck sys) policy bound A) n :=
    fun n => eval_romDraftExtractedConservationWordGame_eq
      (fun n => encBitString (sys.targetLen n)) (UOV.HashAndSign.wordDetScheme sys) H
      UOV.HashAndSign.detVerifyQuery (UOV.HashAndSign.detVerifyCheck sys) sigBound sys.targetLen
      policy bound n (fun _ _ _ => rfl) (hsigLen n) (fun d => by simp [encBitString_apply]) A
  simpa only [hEq] using
    UOV.HashAndSign.negligible_romExtractedConservationWord_detScheme_of_wordPreimageSimulatable
      sys hPR hPS H hHPoly hCR _ hcert

/-- Word-level classical-ROM draft-issuer credit conservation for salted hash-and-sign trapdoor
signatures (`UOV.HashAndSign.wordSaltedScheme sys saltLen`): combines
`isOraclePPT_romDraftBridgeAdversaryWord`, `eval_romDraftExtractedConservationWordGame_eq`, and
`UOV.HashAndSign.negligible_romExtractedConservationWord_saltedScheme_of_wordPreimageSimulatable`.
-/
theorem negligible_romDraftExtractedConservationWord_saltedScheme_of_wordPreimageSimulatable
    (sys : UOV.HashAndSign.WordTrapdoorPreimageSystem) (saltLen : ℕ → ℕ)
    (hsaltLen : ComputableInPolyTime saltLen encUnary encUnary)
    (hsaltNeg : Negligible (fun n => (2⁻¹ : ℝ≥0) ^ saltLen n))
    (hPR : UOV.HashAndSign.WordPreimageResistant sys)
    (hPS : UOV.HashAndSign.WordPreimageSimulatable sys)
    (H : List Bool → List Bool → List Bool)
    (hHPoly : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hCR : CollisionResistant H)
    {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (policy : WordIssuerPolicy PolicyState encP) {policyGrowth : ℕ → List Bool → ℕ}
    (hpolicy : policy.IsPPT policyGrowth)
    (bound : ℕ → ℕ) (hbound : ComputableInPolyTime bound encUnary encNat)
    (A : WordROMDraftExtractedAdversary) (hA : IsOraclePPT encBits A) :
    Negligible (fun n => Game.succProbability
      (romDraftExtractedConservationWordGame (fun n => encBitString (sys.targetLen n))
        (UOV.HashAndSign.wordSaltedScheme sys saltLen) H policy bound A n)) := by
  obtain ⟨sigBound, hsigPoly, hsigLen⟩ :=
    UOV.HashAndSign.exists_wordSaltedScheme_sigBound sys hsaltLen
  have hcert := isOraclePPT_romDraftBridgeAdversaryWord hsigPoly sys.targetLen_poly
    (Conservation.computableInPolyTime_wordNoteCom hHPoly)
    (UOV.HashAndSign.computableInPolyTime_saltedVerifyQuery hsaltLen)
    (UOV.HashAndSign.computableInPolyTime_saltedVerifyCheck sys hsaltLen)
    hpolicy hbound hA
  have hEq : ∀ n,
      romDraftExtractedConservationWordGame (fun n => encBitString (sys.targetLen n))
        (UOV.HashAndSign.wordSaltedScheme sys saltLen) H policy bound A n =
      UOV.HashAndSign.romExtractedConservationWordGame (fun n => encBitString (sys.targetLen n))
        (UOV.HashAndSign.wordSaltedScheme sys saltLen) H
        (romDraftBridgeAdversaryWord sigBound sys.targetLen (Conservation.wordNoteCom H)
          (UOV.HashAndSign.saltedVerifyQuery saltLen)
          (UOV.HashAndSign.saltedVerifyCheck sys saltLen) policy bound A) n :=
    fun n => eval_romDraftExtractedConservationWordGame_eq
      (fun n => encBitString (sys.targetLen n)) (UOV.HashAndSign.wordSaltedScheme sys saltLen) H
      (UOV.HashAndSign.saltedVerifyQuery saltLen)
      (UOV.HashAndSign.saltedVerifyCheck sys saltLen) sigBound sys.targetLen
      policy bound n
      (fun pk m sig => by
        dsimp only [UOV.HashAndSign.wordSaltedScheme, UOV.HashAndSign.saltedVerifyQuery,
          UOV.HashAndSign.saltedVerifyCheck, UOV.HashAndSign.decodeSaltedSig]
        rw [encBitString_apply,
          BitString.ofFn_ofList (UOV.HashAndSign.parseSaltedSigWord_length (saltLen n) sig)])
      (hsigLen n) (fun d => by simp [encBitString_apply]) A
  simpa only [hEq] using
    UOV.HashAndSign.negligible_romExtractedConservationWord_saltedScheme_of_wordPreimageSimulatable
      sys saltLen hsaltLen hsaltNeg hPR hPS H hHPoly hCR _ hcert

end LawEqualities

end Cslib.Crypto.AnonymousToken.DraftUOVBridge
