/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.IssuerBridge
public import CslibFrontier.Crypto.Protocols.AnonymousToken.ROBridge
public import CslibFrontier.Crypto.Protocols.VOLE.ROExtractor
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Redundant
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map

/-!
# Unextracted ROM draft-issuer bridge to `IssuerBridge`

This module models the unextracted random-oracle draft anonymous-token issuer
(`romUnextractedDraftConservationExperiment`) and reduces it straight-line to
`IssuerBridge.extractedDraftConservationExperiment`.

The unextracted ROM issuer exposes three draft queries: out-of-band issuance balance negotiation
(`.agreeIssue`), ticket-redeeming issuance with a `leaf_hash::shake` VOLEitH proof (`.issue`),
and pre-refund spend submission with a VOLEitH proof (`.spend`), where the issuer checks `(V4)`
bounds (`< bound`) and spent-nullifier freshness before choosing a refund via `policy.chooseRefund`
and issuing a blind/fresh credential signature. Via `extractedDraftAdversaryOfROM` and the
stateful verify-gated handler transfer `VOLE.toOuterMeasure_runWith_verifyGatedHandler_le`,
overspending in the unextracted ROM game reduces cleanly to
`IssuerBridge.extractedDraftConservationExperiment` and to EUF-CMA + commitment binding +
`voleithKSBound`.

## Scope and model boundaries

* **Concrete query-bounded ROM reductions**: all security bounds in this module are concrete
  query-bounded `ProbComp`/`ProbOracleComp` reductions toward #7068 (#4987), not asymptotic
  PPT/`TimeM` certificates or QROM proofs.
* **Single repetition over a flat `2^d`-leaf commitment (`VOLE.ROExtractor` model)**: inherits
  `VOLE.ROExtractor`'s single-repetition flat `2^d`-leaf commitment model (`VOLEITHSoundnessError`)
  rather than `τ`-fold parallel repetitions.
* **Stateful verify-gated reduction**: instantiates `VOLE.statefulVerifyGatedHandlerProg` and
  `VOLE.toOuterMeasure_runWith_verifyGatedHandler_le` with `romDraftGate`, `romDraftBypass`,
  `romDraftReject`, and `romDraftAcceptReal`, bypassing VOLEitH verification on `.agreeIssue` and
  on rejected `.issue`/`.spend` preconditions while charging `romDraftVerifyCost` (`0` on
  `.agreeIssue`, `1` on `.issue`/`.spend`).
* **Sharp verification-query accounting**: `romDraftVerifyCost` charges `0` to `.agreeIssue` and
  `1` to `.issue`/`.spend` (`m_proof := q_I + q_S`).
  `extractedDraftAdversaryOfROM_verifyCostBounded` preserves `m_proof` exactly under
  `IssuerBridge.draftVerifyCost`, while `extractedDraftAdversaryOfROM_isQueryBounded` preserves
  total `DraftQuery` budgets (`m_all`).

## Main definitions

* `ROMDraftSpendStatement`, `ROMDraftQueryStmt`, `ROMDraftStmt`, `ROMDraftIssueRequest`,
  `ROMDraftSpendRequest`, `ROMDraftQuery`, `romDraftReply`, `ROMDraftConservationSpec`: draft
  unextracted ROM query and statement types.
* `romDraftVerifyCost`, `romDraftAllQueryCost`: verification-only (`q_I + q_S`) and total query
  cost weights on `ROMDraftQuery`.
* `romDraftConservationRel`: unextracted ROM draft-issuer witness relation enforcing commitment
  openings on `.issue` and `(V1)`–`(V4)` (`< bound`) plus balance conservation on `.spend`.
* `ROMDraftServerState`, `romDraftGate`, `romDraftBypass`, `romDraftReject`, `romDraftAcceptReal`,
  `romDraftOracleProg`: stateful verify-gated ROM draft-issuer handler components instantiating
  `VOLE.statefulVerifyGatedHandlerProg`.
* `runROMUnextractedDraftConservation`, `romUnextractedDraftConservationExperiment`: unextracted ROM
  draft-issuer execution and conservation game.
* `extractedDraftAdversaryOfROM`: straight-line extractor producing an
  `IssuerBridge.DraftAdversary`.

## Main results

* `extractedDraftAdversaryOfROM_verifyCostBounded`: preserves `m_proof` (`q_I + q_S`) under
  `IssuerBridge.draftVerifyCost`.
* `extractedDraftAdversaryOfROM_isQueryBounded`: preserves total `DraftQuery` budgets `m_all`.
* `unextractedDraftConservationExperiment_succProbability_le_extracted`: transfers
  `romUnextractedDraftConservationExperiment` to `IssuerBridge.extractedDraftConservationExperiment`
  with additive knowledge-soundness loss `voleithKSBound`.
* `unextractedDraftConservationExperiment_succProbability_le_prod_mk`: composes the transfer with
  `IssuerBridge.extractedDraftConservationExperiment_succProbability_le_prod_mk` to bound
  overspending by EUF-CMA against `targetForger`, commitment binding, and `voleithKSBound`.

## References

* [C. Baum et al., *Publicly Verifiable Zero-Knowledge and Post-Quantum Signatures from
  VOLE-in-the-Head* (full version, ePrint 2023/996)][BaumBMRS2023Eprint], Section 4 (Lemma 4,
  pp. 19–20).
* [T. Zhang, C. Patton, S. Schlesinger, *VOLE-ACT*][VOLEACT2026], Protocol Specification.
-/

public section

namespace Cslib.Crypto.AnonymousToken

open Cslib Cslib.Probability Cslib.OracleComp Cslib.Crypto.Protocols.VOLE IssuerBridge
open scoped ENNReal NNReal

/-- Public draft-style spend statement proved in zero knowledge (unlike `ROMSpendStatement`, the
refund `x'` is chosen later by `policy.chooseRefund` and is not bound into the client proof). -/
structure ROMDraftSpendStatement (Nullifier Context Commitment : Type) where
  /-- Issuer context bound into both input note and change commitment. -/
  ctx : Context
  /-- Spent input nullifier revealed publicly to prevent double-spending. -/
  nullifier : Nullifier
  /-- Publicly debited credit amount. -/
  debit : ℕ
  /-- Commitment to the fresh change note `(newNullifier, ctx, newCredit, newOpening)`. -/
  changeCommitment : Commitment
  deriving DecidableEq

/-- Public statement variant (agreed issuance or pre-refund spend) proved in zero knowledge in
the unextracted ROM draft-issuer game. -/
inductive ROMDraftQueryStmt (Nullifier Context Commitment : Type) where
  /-- Agreed issuance commitment opening statement. -/
  | issue (stmt : ROMIssueStatement Context Commitment)
  /-- Pre-refund spend validity statement (`(V1)`–`(V4)`). -/
  | spend (stmt : ROMDraftSpendStatement Nullifier Context Commitment)
  deriving DecidableEq

/-- Public VOLEitH statement binding `publicKey` and `query` in the draft-issuer ROM game. -/
structure ROMDraftStmt (PK Nullifier Context Commitment : Type) where
  /-- Issuer public verification key bound into Fiat–Shamir challenges. -/
  publicKey : PK
  /-- Agreed issuance or pre-refund spend statement proven in zero knowledge. -/
  query : ROMDraftQueryStmt Nullifier Context Commitment
  deriving DecidableEq

/-- Client issuance submission in the unextracted ROM draft-issuer game: pairs an agreed ticket
index and commitment with its VOLEitH proof (without redundant client-supplied `(ctx, amount)`). -/
structure ROMDraftIssueRequest (Commitment : Type) (d comLen rowLen : ℕ)
    (Seed IV PreMsg : Type) where
  /-- Sequential index of the out-of-band agreement ticket. -/
  ticket : ℕ
  /-- Commitment to `(nullifier, agreed.ctx, agreed.amount, opening)`. -/
  commitment : Commitment
  /-- VOLEitH proof for `⟨pk, .issue ⟨agreed.ctx, agreed.amount, commitment⟩⟩`. -/
  proof : VOLEITHProof d comLen rowLen Seed IV PreMsg
  deriving DecidableEq

/-- Client spend submission in the unextracted ROM draft-issuer game, pairing public spend fields
with a zero-knowledge VOLEitH proof of `(V1)`–`(V4)` (without `refund`). -/
structure ROMDraftSpendRequest (Nullifier Context Commitment : Type) (d comLen rowLen : ℕ)
    (Seed IV PreMsg : Type) where
  /-- Issuer context bound into input and change notes. -/
  ctx : Context
  /-- Spent input nullifier revealed to prevent double-spending. -/
  nullifier : Nullifier
  /-- Publicly debited credit amount. -/
  debit : ℕ
  /-- Fresh change commitment. -/
  changeCommitment : Commitment
  /-- VOLEitH proof for `⟨pk, .spend ⟨ctx, nullifier, debit, changeCommitment⟩⟩`. -/
  proof : VOLEITHProof d comLen rowLen Seed IV PreMsg
  deriving DecidableEq

/-- Queries admitted by the unextracted ROM draft-style issuer oracle. -/
inductive ROMDraftQuery (Nullifier Context Commitment : Type) (d comLen rowLen : ℕ)
    (Seed IV PreMsg IssueHint : Type) where
  /-- Out-of-band issuance balance negotiation under `ctx` with policy hint `hint`. -/
  | agreeIssue (ctx : Context) (hint : IssueHint)
  /-- Agreed-ticket issuance submission with VOLEitH proof. -/
  | issue (req : ROMDraftIssueRequest Commitment d comLen rowLen Seed IV PreMsg)
  /-- Pre-refund spend submission with VOLEitH proof; the issuer chooses any refund `x'`. -/
  | spend (req : ROMDraftSpendRequest Nullifier Context Commitment d comLen rowLen Seed IV PreMsg)
  deriving DecidableEq

/-- Reply type of each `ROMDraftQuery`: `Option IssueAgreement` for `.agreeIssue`, `Option Sig`
for `.issue`, and `Option (SpendReply Sig)` for `.spend`. -/
abbrev romDraftReply {Nullifier Context Commitment : Type} {d comLen rowLen : ℕ}
    {Seed IV PreMsg IssueHint : Type} (Sig : Type) :
    ROMDraftQuery Nullifier Context Commitment d comLen rowLen Seed IV PreMsg IssueHint → Type
  | .agreeIssue _ _ => Option IssueAgreement
  | .issue _ => Option Sig
  | .spend _ => Option (SpendReply Sig)

/-- Combined oracle specification exposed to an unextracted ROM draft-issuer adversary. -/
abbrev ROMDraftConservationSpec (Nullifier Context Commitment : Type) (d sdLen comLen rowLen : ℕ)
    (PK Seed IV PreMsg Chal Sig IssueHint : Type) :=
  romDraftReply (Nullifier := Nullifier) (Context := Context) (Commitment := Commitment)
      (d := d) (comLen := comLen) (rowLen := rowLen) (Seed := Seed) (IV := IV) (PreMsg := PreMsg)
      (IssueHint := IssueHint) Sig ⊕ₒ
    VOLEITHROSpec d sdLen comLen rowLen
      (ROMDraftStmt PK Nullifier Context Commitment) Seed IV PreMsg Chal

/-- Verification cost charging `0` to `.agreeIssue` and `1` to each proof-carrying `.issue` or
`.spend` call (`q_I + q_S`). -/
@[expose] def romDraftVerifyCost {Nullifier Context Commitment : Type} {d comLen rowLen : ℕ}
    {Seed IV PreMsg IssueHint : Type} :
    ROMDraftQuery Nullifier Context Commitment d comLen rowLen Seed IV PreMsg IssueHint → ℕ
  | .agreeIssue _ _ => 0
  | .issue _ => 1
  | .spend _ => 1

/-- Total draft-issuer query cost (`1` per `.agreeIssue`, `.issue`, or `.spend`). -/
@[expose] def romDraftAllQueryCost {Nullifier Context Commitment : Type} {d comLen rowLen : ℕ}
    {Seed IV PreMsg IssueHint : Type} :
    ROMDraftQuery Nullifier Context Commitment d comLen rowLen Seed IV PreMsg IssueHint → ℕ
  | .agreeIssue _ _ => 1
  | .issue _ => 1
  | .spend _ => 1

/-- Unextracted ROM draft-issuer witness relation, checking commitment opening on `.issue` and
`(V1)`–`(V4)` (`< bound` on `debit, oldCredit, oldRefund, newCredit`) plus balance conservation on
`.spend`. -/
@[expose] def romDraftConservationRel
    {PK SK Nullifier Context Opening Commitment Target Sig : Type}
    [DecidableEq Commitment]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (tag : Commitment → ℕ → Target)
    (S : Signature.Scheme PK SK Target Sig) (bound : ℕ)
    (stmt : ROMDraftStmt PK Nullifier Context Commitment) :
    ROMConservationWitness Nullifier Opening Sig → Bool
  | wit =>
    match stmt.query, wit with
    | .issue q, .issue w => decide (com w.nullifier q.ctx q.amount w.opening = q.commitment)
    | .spend q, .spend w =>
      decide (q.debit < bound ∧ w.oldCredit < bound ∧ w.oldRefund < bound ∧ w.newCredit < bound) &&
        S.verify stmt.publicKey
          (Credit.target com tag ⟨q.nullifier, q.ctx, w.oldCredit, w.oldRefund⟩ w.oldOpening)
          w.signature &&
        decide (com w.newNullifier q.ctx w.newCredit w.newOpening = q.changeCommitment) &&
        decide (w.oldCredit + w.oldRefund = w.newCredit + q.debit)
    | _, _ => false

/-- Private server state of the unextracted ROM draft-style issuer: policy state, issued agreement
tickets, consumed ticket indices, and public accepted request log. -/
structure ROMDraftServerState
    (Nullifier Context Commitment PolicyState : Type) where
  /-- Current private state of the issuer policy. -/
  policyState : PolicyState
  /-- Agreed issuance tickets indexed by allocation order. -/
  pending : List (AgreedTicket Context)
  /-- Ticket indices already redeemed by an accepted `.issue` call. -/
  consumed : List ℕ
  /-- Accepted public queries recorded in order. -/
  accepted : List (ROMConservationQuery Nullifier Context Commitment)

private structure ROMDraftShadowState (Nullifier Context Commitment : Type) where
  pending : List (AgreedTicket Context)
  consumed : List ℕ
  accepted : List (ROMConservationQuery Nullifier Context Commitment)

/-- Stateful verification gate for the draft ROM issuer: `.agreeIssue` and precondition-failing
`.issue`/`.spend` queries return `none` (bypassing VOLEitH verification), while admitted `.issue`
and `.spend` queries return their public `(stmt, proof)` pair. -/
@[expose] def romDraftGate {d comLen rowLen : ℕ}
    {PK Nullifier Context Commitment Seed IV PreMsg PolicyState IssueHint : Type}
    [DecidableEq Nullifier] [DecidableEq Context]
    (bound : ℕ) (pk : PK) :
    ROMDraftQuery Nullifier Context Commitment d comLen rowLen Seed IV PreMsg IssueHint →
      ROMDraftServerState Nullifier Context Commitment PolicyState →
      Option (ROMDraftStmt PK Nullifier Context Commitment ×
        VOLEITHProof d comLen rowLen Seed IV PreMsg)
  | .agreeIssue _ _, _ => none
  | .issue req, srv =>
      match srv.pending[req.ticket]? with
      | some agreed =>
          if req.ticket ∉ srv.consumed ∧ 1 ≤ agreed.amount ∧ agreed.amount < bound then
            some (⟨pk, .issue ⟨agreed.ctx, agreed.amount, req.commitment⟩⟩, req.proof)
          else
            none
      | none => none
  | .spend req, srv =>
      if req.debit < bound && !romHasSpentNullifier srv.accepted req.ctx req.nullifier then
        some (⟨pk, .spend ⟨req.ctx, req.nullifier, req.debit, req.changeCommitment⟩⟩, req.proof)
      else
        none

/-- Non-verified bypass handler for `romDraftOracleProg`: handles `.agreeIssue` via
`policy.agreeIssue` and returns `none` with unchanged state on rejected `.issue`/`.spend`
preconditions. -/
@[expose] noncomputable def romDraftBypass {d comLen rowLen : ℕ}
    {Nullifier Context Commitment Seed IV PreMsg Sig PolicyState IssueHint : Type}
    (policy : IssuerPolicy PolicyState Context Nullifier Commitment IssueHint) :
    (q : ROMDraftQuery Nullifier Context Commitment d comLen rowLen Seed IV PreMsg IssueHint) →
      ROMDraftServerState Nullifier Context Commitment PolicyState →
      ProbComp (romDraftReply Sig q ×
        ROMDraftServerState Nullifier Context Commitment PolicyState)
  | .agreeIssue ctx hint, srv => do
      let (amt?, pst') ← (policy.agreeIssue ctx hint).run srv.policyState
      match amt? with
      | none => pure (none, { srv with policyState := pst' })
      | some amt =>
          pure (some ⟨srv.pending.length, amt⟩,
            { srv with
              policyState := pst'
              pending := srv.pending ++ [⟨ctx, amt⟩] })
  | .issue _, srv => pure (none, srv)
  | .spend _, srv => pure (none, srv)

/-- Rejection reply (`none`) for every `ROMDraftQuery` variant. -/
@[expose] def romDraftReject {d comLen rowLen : ℕ}
    {Nullifier Context Commitment Seed IV PreMsg Sig IssueHint : Type} :
    (q : ROMDraftQuery Nullifier Context Commitment d comLen rowLen Seed IV PreMsg IssueHint) →
      romDraftReply Sig q
  | .agreeIssue _ _ => none
  | .issue _ => none
  | .spend _ => none

/-- Post-verification acceptance continuation for the real unextracted ROM draft issuer. -/
@[expose] noncomputable def romDraftAcceptReal {d comLen rowLen : ℕ}
    {PK SK Nullifier Context Commitment Target Seed IV PreMsg Sig PolicyState IssueHint : Type}
    (tag : Commitment → ℕ → Target) (S : Signature.Scheme PK SK Target Sig)
    (policy : IssuerPolicy PolicyState Context Nullifier Commitment IssueHint)
    (bound : ℕ) (keys : PK × SK) :
    (q : ROMDraftQuery Nullifier Context Commitment d comLen rowLen Seed IV PreMsg IssueHint) →
      ROMDraftServerState Nullifier Context Commitment PolicyState →
      ProbComp (romDraftReply Sig q ×
        ROMDraftServerState Nullifier Context Commitment PolicyState)
  | .agreeIssue _ _, srv => pure (none, srv)
  | .issue req, srv =>
      match srv.pending[req.ticket]? with
      | none => pure (none, srv)
      | some agreed =>
          (S.sign keys.2 (tag req.commitment 0)).map fun σ =>
            (some σ, { srv with
              consumed := req.ticket :: srv.consumed
              accepted := srv.accepted ++
                [.issue ⟨agreed.ctx, agreed.amount, req.commitment⟩] })
  | .spend req, srv => do
      let (refund?, pst') ← (policy.chooseRefund req.ctx req.nullifier req.debit
        req.changeCommitment).run srv.policyState
      let srv₁ := { srv with policyState := pst' }
      match refund? with
      | none => pure (none, srv₁)
      | some refund =>
          if refund < bound then
            (S.sign keys.2 (tag req.changeCommitment refund)).map fun σ =>
              (some ⟨refund, σ⟩, { srv₁ with
                accepted := srv₁.accepted ++
                  [.spend ⟨req.ctx, req.nullifier, req.debit, refund,
                    req.changeCommitment⟩] })
          else
            pure (none, srv₁)

/-- `ProbComp` oracle handler implementing the unextracted ROM draft-style issuer and lazy
two-channel RO via `VOLE.statefulVerifyGatedHandlerProg`. -/
@[expose] noncomputable def romDraftOracleProg {d sdLen comLen rowLen : ℕ}
    {PK SK Nullifier Context Commitment Target Seed IV PreMsg Chal Sig PolicyState IssueHint : Type}
    [DecidableEq Nullifier] [DecidableEq Context]
    [BEq (LeafQuery d Seed IV)]
    [BEq (FSQuery d comLen rowLen (ROMDraftStmt PK Nullifier Context Commitment) IV PreMsg)]
    [Fintype Chal] [Nonempty Chal]
    (expand : BitString sdLen → BitString rowLen) (chalToIdx : Chal → Fin (2 ^ d))
    (tag : Commitment → ℕ → Target)
    (S : Signature.Scheme PK SK Target Sig)
    (policy : IssuerPolicy PolicyState Context Nullifier Commitment IssueHint)
    (checkRel : ROMDraftStmt PK Nullifier Context Commitment →
      (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
    (bound : ℕ) (keys : PK × SK) :
    (q : ROMDraftQuery Nullifier Context Commitment d comLen rowLen Seed IV PreMsg IssueHint ⊕
      (LeafQuery d Seed IV ⊕
        FSQuery d comLen rowLen (ROMDraftStmt PK Nullifier Context Commitment) IV PreMsg)) →
      StateT (VOLEITHTraceState d sdLen comLen rowLen
          (ROMDraftStmt PK Nullifier Context Commitment) Seed IV PreMsg Chal ×
          ROMDraftServerState Nullifier Context Commitment PolicyState) ProbComp
        (ROMDraftConservationSpec Nullifier Context Commitment d sdLen comLen rowLen
          PK Seed IV PreMsg Chal Sig IssueHint q) :=
  statefulVerifyGatedHandlerProg (comLen := comLen) (Seed := Seed) (IV := IV)
    expand chalToIdx (romDraftGate bound keys.1) checkRel
    (romDraftBypass policy) romDraftReject (romDraftAcceptReal tag S policy bound keys)

/-- Execute an unextracted ROM draft-style credit-conservation adversary against out-of-band
`policy.agreeIssue`, issuer-chosen `policy.chooseRefund`, `1 ≤ T < bound` / `< bound` `(V4)`
checks, VOLEitH verification (`voleithVerifyROM`), and the two-channel ROM. -/
@[expose] noncomputable def runROMUnextractedDraftConservation {d sdLen comLen rowLen : ℕ}
    {PK SK Nullifier Context Commitment Target Seed IV PreMsg Chal Sig PolicyState IssueHint : Type}
    [DecidableEq Nullifier] [DecidableEq Context]
    [BEq (LeafQuery d Seed IV)]
    [BEq (FSQuery d comLen rowLen (ROMDraftStmt PK Nullifier Context Commitment) IV PreMsg)]
    [Fintype Chal] [Nonempty Chal]
    (expand : BitString sdLen → BitString rowLen) (chalToIdx : Chal → Fin (2 ^ d))
    (tag : Commitment → ℕ → Target)
    (checkRel : ROMDraftStmt PK Nullifier Context Commitment →
      (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
    (S : Signature.Scheme PK SK Target Sig)
    (policy : IssuerPolicy PolicyState Context Nullifier Commitment IssueHint) (bound : ℕ)
    (A : PK → ProbOracleComp (ROMDraftConservationSpec Nullifier Context Commitment
      d sdLen comLen rowLen PK Seed IV PreMsg Chal Sig IssueHint) Context) :
    ProbComp (ROMConservationExecution PK Nullifier Context Commitment) := do
  let keys ← S.keyGen
  let pst₀ ← policy.init
  let s₀ : VOLEITHTraceState d sdLen comLen rowLen
      (ROMDraftStmt PK Nullifier Context Commitment) Seed IV PreMsg Chal ×
      ROMDraftServerState Nullifier Context Commitment PolicyState :=
    (([], []), ⟨pst₀, [], [], []⟩)
  let ⟨targetCtx, _, finalSrv⟩ ← ((A keys.1).runState
    (romDraftOracleProg expand chalToIdx tag S policy checkRel bound keys)).run s₀
  pure { publicKey := keys.1, targetCtx := targetCtx, acceptedQueries := finalSrv.accepted }

/-- Unextracted ROM draft-style VOLE-ACT credit-conservation experiment ([VOLEACT2026], Protocol
Specification), composing out-of-band `agreeIssue`, `chooseRefund`, `(V4)` range checks, and
straight-line extractable `leaf_hash::shake` VOLEitH proof verification. Wins if accepted spends in
`run.targetCtx` exceed accepted issuances plus granted refunds. -/
@[expose] noncomputable def romUnextractedDraftConservationExperiment {d sdLen comLen rowLen : ℕ}
    {PK SK Nullifier Context Commitment Target Seed IV PreMsg Chal Sig PolicyState IssueHint : Type}
    [DecidableEq Nullifier] [DecidableEq Context]
    [BEq (LeafQuery d Seed IV)]
    [BEq (FSQuery d comLen rowLen (ROMDraftStmt PK Nullifier Context Commitment) IV PreMsg)]
    [Fintype Chal] [Nonempty Chal]
    (expand : BitString sdLen → BitString rowLen) (chalToIdx : Chal → Fin (2 ^ d))
    (tag : Commitment → ℕ → Target)
    (checkRel : ROMDraftStmt PK Nullifier Context Commitment →
      (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
    (S : Signature.Scheme PK SK Target Sig)
    (policy : IssuerPolicy PolicyState Context Nullifier Commitment IssueHint) (bound : ℕ)
    (A : PK → ProbOracleComp (ROMDraftConservationSpec Nullifier Context Commitment
      d sdLen comLen rowLen PK Seed IV PreMsg Chal Sig IssueHint) Context) : Experiment :=
  romConservationAccept <$>
    runROMUnextractedDraftConservation expand chalToIdx tag checkRel S policy bound A

private noncomputable def consDraftToExtractedInner {d sdLen comLen rowLen : ℕ}
    {PK Nullifier Context Opening Commitment Seed IV PreMsg Chal Sig IssueHint : Type}
    [DecidableEq Nullifier] [DecidableEq Context]
    [BEq (LeafQuery d Seed IV)]
    [BEq (FSQuery d comLen rowLen (ROMDraftStmt PK Nullifier Context Commitment) IV PreMsg)]
    [DecidableEq IV] [Fintype Chal] [Nonempty Chal]
    (expand : BitString sdLen → BitString rowLen)
    (decWit : BitString rowLen → ROMConservationWitness Nullifier Opening Sig)
    (chalToIdx : Chal → Fin (2 ^ d))
    (checkRel : ROMDraftStmt PK Nullifier Context Commitment →
      (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
    (bound : ℕ) (pk : PK) :
    (q : ROMDraftQuery Nullifier Context Commitment d comLen rowLen Seed IV PreMsg IssueHint ⊕
      (LeafQuery d Seed IV ⊕
        FSQuery d comLen rowLen (ROMDraftStmt PK Nullifier Context Commitment) IV PreMsg)) →
      StateT
        (VOLEITHTraceState d sdLen comLen rowLen
          (ROMDraftStmt PK Nullifier Context Commitment) Seed IV PreMsg Chal ×
          ROMDraftShadowState Nullifier Context Commitment)
        (ProbOracleComp (draftReply (Nullifier := Nullifier) (Context := Context)
          (Opening := Opening) (Commitment := Commitment) (IssueHint := IssueHint) Sig))
        (ROMDraftConservationSpec Nullifier Context Commitment d sdLen comLen rowLen
          PK Seed IV PreMsg Chal Sig IssueHint q)
  | .inl (.agreeIssue ctx hint), (roSt, sh) => do
      let ans ← ProbOracleComp.query (spec := draftReply Sig) (.agreeIssue ctx hint)
      let sh' := match ans with
        | none => sh
        | some ag => { sh with pending := sh.pending ++ [⟨ctx, ag.amount⟩] }
      pure (ans, (roSt, sh'))
  | .inl (.issue req), (roSt, sh) =>
      match sh.pending[req.ticket]? with
      | none => pure ((none : Option Sig), (roSt, sh))
      | some agreed =>
          if req.ticket ∉ sh.consumed ∧ 1 ≤ agreed.amount ∧ agreed.amount < bound then do
            let (ok, roSt') ← ProbOracleComp.sample ((ProbOracleComp.runState
              (voleithVerifyROM (Chal := Chal) expand chalToIdx checkRel
                ⟨pk, .issue ⟨agreed.ctx, agreed.amount, req.commitment⟩⟩ req.proof)
              voleithMemoizeProg).run roSt)
            if ok then
              match extractWitnessFromTrace expand decWit roSt.1 req.proof with
              | .spend _ => pure ((none : Option Sig), (roSt', sh))
              | .issue w => do
                  let sig? ← ProbOracleComp.query (spec := draftReply Sig)
                    (.issue ⟨req.ticket, req.commitment, w.nullifier, w.opening⟩)
                  match sig? with
                  | none => pure ((none : Option Sig), (roSt', sh))
                  | some σ =>
                      pure ((some σ : Option Sig), (roSt', { sh with
                        consumed := req.ticket :: sh.consumed
                        accepted := sh.accepted ++
                          [.issue ⟨agreed.ctx, agreed.amount, req.commitment⟩] }))
            else pure ((none : Option Sig), (roSt', sh))
          else pure ((none : Option Sig), (roSt, sh))
  | .inl (.spend req), (roSt, sh) =>
      if req.debit < bound && !romHasSpentNullifier sh.accepted req.ctx req.nullifier then do
        let (ok, roSt') ← ProbOracleComp.sample ((ProbOracleComp.runState
          (voleithVerifyROM (Chal := Chal) expand chalToIdx checkRel
            ⟨pk, .spend ⟨req.ctx, req.nullifier, req.debit, req.changeCommitment⟩⟩ req.proof)
          voleithMemoizeProg).run roSt)
        if ok then
          match extractWitnessFromTrace expand decWit roSt.1 req.proof with
          | .issue _ => pure ((none : Option (SpendReply Sig)), (roSt', sh))
          | .spend w => do
              let rep? ← ProbOracleComp.query (spec := draftReply Sig)
                (.spend ⟨req.ctx, req.nullifier, req.debit, req.changeCommitment,
                  w.oldCredit, w.oldOpening, w.oldRefund, w.signature,
                  w.newNullifier, w.newCredit, w.newOpening⟩)
              match rep? with
              | none => pure ((none : Option (SpendReply Sig)), (roSt', sh))
              | some rep =>
                  pure ((some rep : Option (SpendReply Sig)), (roSt', { sh with
                    accepted := sh.accepted ++
                      [.spend ⟨req.ctx, req.nullifier, req.debit, rep.refund,
                        req.changeCommitment⟩] }))
        else pure ((none : Option (SpendReply Sig)), (roSt', sh))
      else pure ((none : Option (SpendReply Sig)), (roSt, sh))
  | .inr qRO, (roSt, sh) => do
      let (ans, roSt') ← ProbOracleComp.sample ((voleithMemoizeProg qRO).run roSt)
      pure (ans, (roSt', sh))

/-- Straight-line extracted-model `IssuerBridge.DraftAdversary` built from an unextracted ROM
draft-issuer adversary `A`: simulates `VOLEITHROSpec` locally, tracks agreed tickets/consumed
indices/spent nullifiers in sync with `draftIssuerOracle`, and on valid VOLEitH verification
extracts the witness without rewinding and forwards the reconstructed draft query. -/
noncomputable def extractedDraftAdversaryOfROM {d sdLen comLen rowLen : ℕ}
    {PK Nullifier Context Opening Commitment Seed IV PreMsg Chal Sig IssueHint : Type}
    [DecidableEq Nullifier] [DecidableEq Context]
    [BEq (LeafQuery d Seed IV)]
    [BEq (FSQuery d comLen rowLen (ROMDraftStmt PK Nullifier Context Commitment) IV PreMsg)]
    [DecidableEq IV] [Fintype Chal] [Nonempty Chal]
    (expand : BitString sdLen → BitString rowLen)
    (decWit : BitString rowLen → ROMConservationWitness Nullifier Opening Sig)
    (chalToIdx : Chal → Fin (2 ^ d))
    (checkRel : ROMDraftStmt PK Nullifier Context Commitment →
      (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
    (bound : ℕ)
    (A : PK → ProbOracleComp (ROMDraftConservationSpec Nullifier Context Commitment
      d sdLen comLen rowLen PK Seed IV PreMsg Chal Sig IssueHint) Context) :
    DraftAdversary Nullifier Context Opening Commitment PK Sig IssueHint := fun pk =>
  Prod.fst <$> (OracleComp.interpret
    (OracleComp.sumHandler
      (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
      (consDraftToExtractedInner expand decWit chalToIdx checkRel bound pk))
    (A pk)).run (([], []), ⟨[], [], []⟩)

private theorem extractedDraftAdversaryOfROM_costBounded_general {d sdLen comLen rowLen : ℕ}
    {PK Nullifier Context Opening Commitment Seed IV PreMsg Chal Sig IssueHint : Type}
    [DecidableEq Nullifier] [DecidableEq Context]
    [BEq (LeafQuery d Seed IV)]
    [BEq (FSQuery d comLen rowLen (ROMDraftStmt PK Nullifier Context Commitment) IV PreMsg)]
    [DecidableEq IV] [Fintype Chal] [Nonempty Chal]
    (expand : BitString sdLen → BitString rowLen)
    (decWit : BitString rowLen → ROMConservationWitness Nullifier Opening Sig)
    (chalToIdx : Chal → Fin (2 ^ d))
    (checkRel : ROMDraftStmt PK Nullifier Context Commitment →
      (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
    (bound : ℕ)
    (A : PK → ProbOracleComp (ROMDraftConservationSpec Nullifier Context Commitment
      d sdLen comLen rowLen PK Seed IV PreMsg Chal Sig IssueHint) Context)
    (inCost : ROMDraftQuery Nullifier Context Commitment d comLen rowLen Seed IV PreMsg
      IssueHint → ℕ)
    (outCost : DraftQuery Nullifier Context Opening Commitment Sig IssueHint → ℕ)
    (hAgree : ∀ ctx hint, outCost (.agreeIssue ctx hint) ≤ inCost (.agreeIssue ctx hint))
    (hIssueOne : ∀ req, 1 ≤ inCost (.issue req))
    (hSpendOne : ∀ req, 1 ≤ inCost (.spend req))
    (hOutLe : ∀ q, outCost q ≤ 1)
    {m : ℕ}
    (hm : ∀ pk, IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim inCost (fun _ => 0)))
      (A pk) m) :
    ∀ pk, IsCostBounded (Sum.elim (fun _ => 0) outCost)
      (extractedDraftAdversaryOfROM expand decWit chalToIdx checkRel bound A pk) m := by
  intro pk
  refine ProbOracleComp.IsCostBounded.run_interpret_map_fst (fun q ⟨roSt, sh⟩ => ?_) (hm pk) _
  rcases q with (⟨ctx, hint⟩ | req | req) | qRO <;>
    simp only [consDraftToExtractedInner, StateT.run, Sum.elim_inl, Sum.elim_inr]
  · exact ((ProbOracleComp.isCostBounded_query outCost (.agreeIssue ctx hint)).mono
      (hAgree ctx hint)).bind_pure
  · refine IsCostBounded.mono ?_ (hIssueOne req)
    rcases sh.pending[req.ticket]? with _ | agreed
    · exact OracleComp.IsCostBounded.pure _ 1
    · dsimp only
      split_ifs
      · refine ProbOracleComp.isCostBounded_sample_bind fun x => ?_
        cases x.1
        · exact OracleComp.IsCostBounded.pure _ 1
        · cases extractWitnessFromTrace expand decWit roSt.1 req.proof with
          | spend _ => exact OracleComp.IsCostBounded.pure _ 1
          | issue w =>
            exact ((ProbOracleComp.isCostBounded_query outCost
                (.issue ⟨req.ticket, req.commitment, w.nullifier, w.opening⟩)).mono
              (hOutLe _)).bind_zero_right fun ans => by
              cases ans <;> exact OracleComp.IsCostBounded.pure _ 0
      · exact OracleComp.IsCostBounded.pure _ 1
  · refine IsCostBounded.mono ?_ (hSpendOne req)
    split_ifs
    · refine ProbOracleComp.isCostBounded_sample_bind fun x => ?_
      cases x.1
      · exact OracleComp.IsCostBounded.pure _ 1
      · cases extractWitnessFromTrace expand decWit roSt.1 req.proof with
        | issue _ => exact OracleComp.IsCostBounded.pure _ 1
        | spend w =>
          exact ((ProbOracleComp.isCostBounded_query outCost
              (.spend ⟨req.ctx, req.nullifier, req.debit, req.changeCommitment,
                w.oldCredit, w.oldOpening, w.oldRefund, w.signature,
                w.newNullifier, w.newCredit, w.newOpening⟩)).mono
            (hOutLe _)).bind_zero_right fun ans => by
            cases ans <;> exact OracleComp.IsCostBounded.pure _ 0
    · exact OracleComp.IsCostBounded.pure _ 1
  · exact ProbOracleComp.isCostBounded_sample_bind fun _ => OracleComp.IsCostBounded.pure _ 0

/-- `extractedDraftAdversaryOfROM` preserves sharp verification query budgets `m_proof`
(`q_I + q_S`, charging `0` to `.agreeIssue` calls) under `IssuerBridge.draftVerifyCost`. -/
theorem extractedDraftAdversaryOfROM_verifyCostBounded {d sdLen comLen rowLen : ℕ}
    {PK Nullifier Context Opening Commitment Seed IV PreMsg Chal Sig IssueHint : Type}
    [DecidableEq Nullifier] [DecidableEq Context]
    [BEq (LeafQuery d Seed IV)]
    [BEq (FSQuery d comLen rowLen (ROMDraftStmt PK Nullifier Context Commitment) IV PreMsg)]
    [DecidableEq IV] [Fintype Chal] [Nonempty Chal]
    (expand : BitString sdLen → BitString rowLen)
    (decWit : BitString rowLen → ROMConservationWitness Nullifier Opening Sig)
    (chalToIdx : Chal → Fin (2 ^ d))
    (checkRel : ROMDraftStmt PK Nullifier Context Commitment →
      (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
    (bound : ℕ)
    (A : PK → ProbOracleComp (ROMDraftConservationSpec Nullifier Context Commitment
      d sdLen comLen rowLen PK Seed IV PreMsg Chal Sig IssueHint) Context)
    {m_proof : ℕ}
    (hm : ∀ pk, IsCostBounded (Sum.elim (fun _ => 0)
      (Sum.elim romDraftVerifyCost (fun _ => 0))) (A pk) m_proof) :
    ∀ pk, IsCostBounded (Sum.elim (fun _ => 0) draftVerifyCost)
      (extractedDraftAdversaryOfROM expand decWit chalToIdx checkRel bound A pk) m_proof :=
  extractedDraftAdversaryOfROM_costBounded_general expand decWit chalToIdx checkRel bound A
    romDraftVerifyCost draftVerifyCost
    (fun _ _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl)
    (fun q => by cases q <;> simp [draftVerifyCost]) hm

/-- `extractedDraftAdversaryOfROM` preserves total draft-issuer query budgets: every
`VOLEITHROSpec` call costs `0` extracted `DraftQuery` calls, and each `ROMDraftQuery` calls
`DraftQuery` at most once. -/
theorem extractedDraftAdversaryOfROM_isQueryBounded {d sdLen comLen rowLen : ℕ}
    {PK Nullifier Context Opening Commitment Seed IV PreMsg Chal Sig IssueHint : Type}
    [DecidableEq Nullifier] [DecidableEq Context]
    [BEq (LeafQuery d Seed IV)]
    [BEq (FSQuery d comLen rowLen (ROMDraftStmt PK Nullifier Context Commitment) IV PreMsg)]
    [DecidableEq IV] [Fintype Chal] [Nonempty Chal]
    (expand : BitString sdLen → BitString rowLen)
    (decWit : BitString rowLen → ROMConservationWitness Nullifier Opening Sig)
    (chalToIdx : Chal → Fin (2 ^ d))
    (checkRel : ROMDraftStmt PK Nullifier Context Commitment →
      (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
    (bound : ℕ)
    (A : PK → ProbOracleComp (ROMDraftConservationSpec Nullifier Context Commitment
      d sdLen comLen rowLen PK Seed IV PreMsg Chal Sig IssueHint) Context)
    {m : ℕ}
    (hm : ∀ pk, IsCostBounded (Sum.elim (fun _ => 0)
      (Sum.elim romDraftAllQueryCost (fun _ => 0))) (A pk) m) :
    ∀ pk, (extractedDraftAdversaryOfROM expand decWit chalToIdx checkRel bound A
        pk).IsQueryBounded m :=
  extractedDraftAdversaryOfROM_costBounded_general expand decWit chalToIdx checkRel bound A
    romDraftAllQueryCost (fun _ => 1)
    (fun _ _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) hm

private noncomputable def romDraftAcceptExt {d sdLen comLen rowLen : ℕ}
    {PK SK Nullifier Context Opening Commitment Target Seed IV PreMsg Sig PolicyState
      IssueHint : Type}
    [DecidableEq Commitment] [DecidableEq IV]
    (expand : BitString sdLen → BitString rowLen)
    (decWit : BitString rowLen → ROMConservationWitness Nullifier Opening Sig)
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (tag : Commitment → ℕ → Target) (S : Signature.Scheme PK SK Target Sig)
    (policy : IssuerPolicy PolicyState Context Nullifier Commitment IssueHint)
    (bound : ℕ) (keys : PK × SK)
    (tr₁ : LeafTrace d sdLen comLen Seed IV)
    (q : ROMDraftQuery Nullifier Context Commitment d comLen rowLen Seed IV PreMsg IssueHint)
    (stmt : ROMDraftStmt PK Nullifier Context Commitment)
    (prf : VOLEITHProof d comLen rowLen Seed IV PreMsg)
    (srv : ROMDraftServerState Nullifier Context Commitment PolicyState) :
    ProbComp (romDraftReply Sig q × ROMDraftServerState Nullifier Context Commitment PolicyState) :=
  if romDraftConservationRel com tag S bound stmt (extractWitnessFromTrace expand decWit tr₁ prf)
  then romDraftAcceptReal tag S policy bound keys q srv
  else pure (romDraftReject q, srv)

private def romDraftAcceptPred {d sdLen comLen rowLen : ℕ}
    {PK Nullifier Context Commitment Seed IV PreMsg Chal PolicyState : Type}
    [DecidableEq Context] :
    Context × (VOLEITHTraceState d sdLen comLen rowLen
      (ROMDraftStmt PK Nullifier Context Commitment) Seed IV PreMsg Chal ×
      ROMDraftServerState Nullifier Context Commitment PolicyState) → Bool :=
  fun (ctx, (_, srv)) =>
    decide (romIssuedAmount srv.accepted ctx + romGrantedRefund srv.accepted ctx <
      romSpentDebit srv.accepted ctx)

private noncomputable def romDraftKeyPolDist
    {PK SK Target Sig PolicyState Context Nullifier Commitment IssueHint : Type}
    (S : Signature.Scheme PK SK Target Sig)
    (policy : IssuerPolicy PolicyState Context Nullifier Commitment IssueHint) :
    PMF ((PK × SK) × PolicyState) :=
  (ProbComp.eval S.keyGen).bind fun keys =>
    (ProbComp.eval policy.init).map fun pst₀ => (keys, pst₀)

private theorem romDraftVerifyCost_pos_of_gate {d comLen rowLen : ℕ}
    {PK Nullifier Context Commitment Seed IV PreMsg PolicyState IssueHint : Type}
    [DecidableEq Nullifier] [DecidableEq Context]
    (bound : ℕ) (pk : PK)
    (q : ROMDraftQuery Nullifier Context Commitment d comLen rowLen Seed IV PreMsg IssueHint)
    (srv : ROMDraftServerState Nullifier Context Commitment PolicyState)
    (sp : ROMDraftStmt PK Nullifier Context Commitment ×
      VOLEITHProof d comLen rowLen Seed IV PreMsg)
    (h : romDraftGate bound pk q srv = some sp) :
    1 ≤ romDraftVerifyCost q := by
  cases q <;> simp [romDraftGate, romDraftVerifyCost] at h ⊢

private theorem acceptDraftSpendPre_eq_and_romDraftConservationRel {d comLen rowLen : ℕ}
    {PK SK Nullifier Context Opening Commitment Target Seed IV PreMsg Sig PolicyState : Type}
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (tag : Commitment → ℕ → Target) (S : Signature.Scheme PK SK Target Sig)
    (bound : ℕ) (pk : PK)
    (ist : IssuerState Nullifier Context Opening Commitment Sig PolicyState)
    (req : ROMDraftSpendRequest Nullifier Context Commitment d comLen rowLen Seed IV PreMsg)
    (w : ROMSpendWitness Nullifier Opening Sig) :
    acceptDraftSpendPre com tag S bound pk ist
        ⟨req.ctx, req.nullifier, req.debit, req.changeCommitment,
          w.oldCredit, w.oldOpening, w.oldRefund, w.signature,
          w.newNullifier, w.newCredit, w.newOpening⟩ =
      ((req.debit < bound && !romHasSpentNullifier
          (ist.accepted.map romConservationToPublicQuery) req.ctx req.nullifier) &&
        romDraftConservationRel com tag S bound
          ⟨pk, .spend ⟨req.ctx, req.nullifier, req.debit, req.changeCommitment⟩⟩ (.spend w)) := by
  refine Bool.eq_iff_iff.2 ?_
  simp only [acceptDraftSpendPre, DraftSpendRequest.withinRange, Conservation.acceptRequest,
    Conservation.acceptLocal, Conservation.SpendRequest.inputNote, romDraftConservationRel,
    ← romHasSpentNullifier_map]
  dsimp only [DraftSpendRequest.toSpendRequest]
  simp only [Bool.and_eq_true, Bool.not_eq_true']
  repeat erw [decide_eq_true_eq]
  tauto

section DraftExtEval

variable {d sdLen comLen rowLen : ℕ}
  {PK SK Nullifier Context Opening Commitment Target Seed IV PreMsg Chal Sig PolicyState
    IssueHint : Type}
  [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
  [BEq (LeafQuery d Seed IV)]
  [BEq (FSQuery d comLen rowLen (ROMDraftStmt PK Nullifier Context Commitment) IV PreMsg)]
  [DecidableEq IV] [Fintype Chal] [Nonempty Chal]
  (expand : BitString sdLen → BitString rowLen)
  (decWit : BitString rowLen → ROMConservationWitness Nullifier Opening Sig)
  (chalToIdx : Chal → Fin (2 ^ d))
  (com : Nullifier → Context → ℕ → Opening → Commitment)
  (tag : Commitment → ℕ → Target) (S : Signature.Scheme PK SK Target Sig)
  (policy : IssuerPolicy PolicyState Context Nullifier Commitment IssueHint)
  (checkRel : ROMDraftStmt PK Nullifier Context Commitment →
    (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
  (bound : ℕ) (keys : PK × SK)

private def romDraftDropState
    (s : (VOLEITHTraceState d sdLen comLen rowLen
        (ROMDraftStmt PK Nullifier Context Commitment) Seed IV PreMsg Chal ×
        ROMDraftShadowState Nullifier Context Commitment) ×
      IssuerState Nullifier Context Opening Commitment Sig PolicyState) :
    VOLEITHTraceState d sdLen comLen rowLen
      (ROMDraftStmt PK Nullifier Context Commitment) Seed IV PreMsg Chal ×
      ROMDraftServerState Nullifier Context Commitment PolicyState :=
  (s.1.1, ⟨s.2.policyState, s.2.pending, s.2.consumed,
    s.2.accepted.map romConservationToPublicQuery⟩)

private def romDraftShadowOf
    (srv : ROMDraftServerState Nullifier Context Commitment PolicyState) :
    ROMDraftShadowState Nullifier Context Commitment :=
  ⟨srv.pending, srv.consumed, srv.accepted⟩

private noncomputable def romDraftJointH
    (q : ROMDraftQuery Nullifier Context Commitment d comLen rowLen Seed IV PreMsg IssueHint ⊕
      (LeafQuery d Seed IV ⊕
        FSQuery d comLen rowLen (ROMDraftStmt PK Nullifier Context Commitment) IV PreMsg))
    (st : (VOLEITHTraceState d sdLen comLen rowLen
        (ROMDraftStmt PK Nullifier Context Commitment) Seed IV PreMsg Chal ×
        ROMDraftShadowState Nullifier Context Commitment) ×
      IssuerState Nullifier Context Opening Commitment Sig PolicyState) :
    PMF (ROMDraftConservationSpec Nullifier Context Commitment d sdLen comLen rowLen
        PK Seed IV PreMsg Chal Sig IssueHint q ×
      ((VOLEITHTraceState d sdLen comLen rowLen
          (ROMDraftStmt PK Nullifier Context Commitment) Seed IV PreMsg Chal ×
          ROMDraftShadowState Nullifier Context Commitment) ×
        IssuerState Nullifier Context Opening Commitment Sig PolicyState)) :=
  PMF.map (fun ⟨⟨a, rsh'⟩, ist'⟩ => (a, rsh', ist'))
    (ProbOracleComp.runWith
      (fun dq i => ProbComp.eval ((draftIssuerOracle com tag S policy bound keys dq).run i))
      (consDraftToExtractedInner expand decWit chalToIdx checkRel bound keys.1 q st.1) st.2)

private theorem romDraft_extStep_issue
    (req : ROMDraftIssueRequest Commitment d comLen rowLen Seed IV PreMsg)
    (roSt : VOLEITHTraceState d sdLen comLen rowLen
      (ROMDraftStmt PK Nullifier Context Commitment) Seed IV PreMsg Chal)
    (ist : IssuerState Nullifier Context Opening Commitment Sig PolicyState) :
    let sh : ROMDraftShadowState Nullifier Context Commitment :=
      ⟨ist.pending, ist.consumed, ist.accepted.map romConservationToPublicQuery⟩
    ((romDraftJointH expand decWit chalToIdx com tag S policy checkRel bound keys
        (.inl (.issue req)) ((roSt, sh), ist)).map fun (a, s') =>
          (a, romDraftDropState s', s'.1.2)) =
      (verifyGatedHandler (comLen := comLen) (Seed := Seed) (IV := IV)
        (Resp := romDraftReply Sig) expand chalToIdx (romDraftGate bound keys.1) checkRel
        (romDraftBypass policy) romDraftReject
        (romDraftAcceptExt expand decWit com tag S policy bound keys)
        (.inl (.issue req)) (romDraftDropState ((roSt, sh), ist))).map
        fun (a, t) => (a, t, romDraftShadowOf t.2) := by
  intro sh
  simp only [romDraftJointH, consDraftToExtractedInner, verifyGatedHandler, romDraftGate,
    romDraftDropState, romDraftShadowOf, sh, pmf_norm]
  rcases hpen : ist.pending[req.ticket]? with _ | agreed
  · simp [romDraftBypass, runWith_norm, pmf_norm]
  dsimp only
  by_cases hcond : req.ticket ∉ ist.consumed ∧ 1 ≤ agreed.amount ∧ agreed.amount < bound
  · simp only [eq_true hcond, ↓reduceIte, runWith_norm, pmf_norm, ProbOracleComp.eval_runState,
      eval_voleithMemoizeProg]
    congr 1 with ⟨ok, roSt'⟩ : 1
    cases ok
    · simp [romDraftReject, runWith_norm, pmf_norm]
    dsimp only [romDraftAcceptExt]
    cases hwit : extractWitnessFromTrace expand decWit roSt.1 req.proof with
    | spend _ => simp [romDraftConservationRel, romDraftReject, runWith_norm, pmf_norm]
    | issue w =>
      simp only [ite_true, runWith_norm, pmf_norm]
      erw [run_draftIssuerOracle_issue]
      by_cases hcom : com w.nullifier agreed.ctx agreed.amount w.opening = req.commitment <;>
        simp [acceptDraftIssue, hpen, hcond, hcom, romDraftConservationRel, romDraftAcceptReal,
          romDraftReject, Conservation.Request.signedMessage, romConservationToPublicQuery,
          runWith_norm, pmf_norm, PMF.map, Function.comp_def]
  · simp only [eq_false hcond, ↓reduceIte, romDraftBypass, runWith_norm, pmf_norm]

private theorem romDraft_extStep_spend
    (req : ROMDraftSpendRequest Nullifier Context Commitment d comLen rowLen Seed IV PreMsg)
    (roSt : VOLEITHTraceState d sdLen comLen rowLen
      (ROMDraftStmt PK Nullifier Context Commitment) Seed IV PreMsg Chal)
    (ist : IssuerState Nullifier Context Opening Commitment Sig PolicyState) :
    let sh : ROMDraftShadowState Nullifier Context Commitment :=
      ⟨ist.pending, ist.consumed, ist.accepted.map romConservationToPublicQuery⟩
    ((romDraftJointH expand decWit chalToIdx com tag S policy checkRel bound keys
        (.inl (.spend req)) ((roSt, sh), ist)).map fun (a, s') =>
          (a, romDraftDropState s', s'.1.2)) =
      (verifyGatedHandler (comLen := comLen) (Seed := Seed) (IV := IV)
        (Resp := romDraftReply Sig) expand chalToIdx (romDraftGate bound keys.1) checkRel
        (romDraftBypass policy) romDraftReject
        (romDraftAcceptExt expand decWit com tag S policy bound keys)
        (.inl (.spend req)) (romDraftDropState ((roSt, sh), ist))).map
        fun (a, t) => (a, t, romDraftShadowOf t.2) := by
  intro sh
  simp only [romDraftJointH, consDraftToExtractedInner, verifyGatedHandler, romDraftGate,
    romDraftDropState, romDraftShadowOf, sh, pmf_norm]
  by_cases hcond : (decide (req.debit < bound) &&
      !romHasSpentNullifier (ist.accepted.map romConservationToPublicQuery) req.ctx
        req.nullifier) = true
  · simp only [hcond, ite_true, runWith_norm, pmf_norm, ProbOracleComp.eval_runState,
      eval_voleithMemoizeProg]
    congr 1 with ⟨ok, roSt'⟩ : 1
    cases ok
    · simp [romDraftReject, runWith_norm, pmf_norm]
    dsimp only [romDraftAcceptExt]
    cases hwit : extractWitnessFromTrace expand decWit roSt.1 req.proof with
    | issue _ => simp [romDraftConservationRel, romDraftReject, runWith_norm, pmf_norm]
    | spend w =>
      simp only [ite_true, runWith_norm, pmf_norm]
      erw [run_draftIssuerOracle_spend]
      rw [acceptDraftSpendPre_eq_and_romDraftConservationRel, hcond, Bool.true_and]
      cases hrel : romDraftConservationRel com tag S bound
          ⟨keys.1, .spend ⟨req.ctx, req.nullifier, req.debit, req.changeCommitment⟩⟩ (.spend w)
      · erw [ProbComp.eval_pure, PMF.pure_bind]
        simp [romDraftReject, runWith_norm, pmf_norm]
      · simp only [↓reduceIte, romDraftAcceptReal]
        erw [ProbComp.eval_bind]
        simp only [pmf_norm]
        congr 1 with ⟨_ | refund, pst'⟩ : 1
        · erw [ProbComp.eval_pure, PMF.pure_bind]
          simp [runWith_norm, pmf_norm]
        · dsimp only
          split_ifs
          · erw [ProbComp.eval_bind]
            simp only [Conservation.Request.signedMessage, DraftSpendRequest.toSpendRequest,
              ProbComp.eval_freeMMap, pmf_norm, PMF.map, Function.comp_def]
            refine congrArg (PMF.bind _) (funext fun σ => ?_)
            erw [ProbComp.eval_pure, PMF.pure_bind]
            simp [romConservationToPublicQuery, runWith_norm, pmf_norm]
          · erw [ProbComp.eval_pure, PMF.pure_bind]
            simp [runWith_norm, pmf_norm]
  · simp only [eq_false hcond, ↓reduceIte, romDraftBypass, runWith_norm, pmf_norm]

private theorem romDraft_eval_ext
    (A : PK → ProbOracleComp (ROMDraftConservationSpec Nullifier Context Commitment
      d sdLen comLen rowLen PK Seed IV PreMsg Chal Sig IssueHint) Context) :
    ProbComp.eval (extractedDraftConservationExperiment com tag S policy bound
        (extractedDraftAdversaryOfROM expand decWit chalToIdx checkRel bound A)) =
      (romDraftKeyPolDist S policy).bind fun (keys, pst₀) =>
        (ProbOracleComp.runWith
          (verifyGatedHandler (comLen := comLen) (Seed := Seed) (IV := IV)
            (Resp := romDraftReply Sig) expand chalToIdx (romDraftGate bound keys.1) checkRel
            (romDraftBypass policy) romDraftReject
            (romDraftAcceptExt expand decWit com tag S policy bound keys))
          (A keys.1) (([], []), ⟨pst₀, [], [], []⟩)).map romDraftAcceptPred := by
  simp only [extractedDraftConservationExperiment, runExtractedDraftConservation,
    extractedDraftAdversaryOfROM, romDraftKeyPolDist, ProbOracleComp.eval_runState, pmf_norm]
  congr 1 with keys : 1
  congr 1 with pst₀ : 1
  let ist₀ : IssuerState Nullifier Context Opening Commitment Sig PolicyState := ⟨pst₀, [], [], []⟩
  let sh₀ : ROMDraftShadowState Nullifier Context Commitment := ⟨[], [], []⟩
  have hstep : ∀ q s, s.1.2 = romDraftShadowOf (romDraftDropState s).2 →
      (romDraftJointH expand decWit chalToIdx com tag S policy checkRel bound keys q s).map
          (fun (a, s') => (a, romDraftDropState s', s'.1.2)) =
        (verifyGatedHandler (comLen := comLen) (Seed := Seed) (IV := IV)
          (Resp := romDraftReply Sig) expand chalToIdx (romDraftGate bound keys.1) checkRel
          (romDraftBypass policy) romDraftReject
          (romDraftAcceptExt expand decWit com tag S policy bound keys) q
          (romDraftDropState s)).map fun (a, t) => (a, t, romDraftShadowOf t.2) := by
    intro q ⟨⟨roSt, sh⟩, ist⟩ hs
    obtain rfl : sh = ⟨ist.pending, ist.consumed, ist.accepted.map romConservationToPublicQuery⟩ :=
      hs
    rcases q with (⟨ctx, hint⟩ | req | req) | qRO
    · simp only [romDraftJointH, romDraftDropState, romDraftShadowOf, consDraftToExtractedInner,
        verifyGatedHandler, romDraftGate, romDraftBypass, runWith_norm, pmf_norm]
      erw [run_draftIssuerOracle_agreeIssue]
      simp only [pmf_norm]
      congr 1 with ⟨_ | amt, pst'⟩ : 1 <;> simp [runWith_norm, pmf_norm]
    · exact romDraft_extStep_issue expand decWit chalToIdx com tag S policy checkRel bound keys
        req roSt ist
    · exact romDraft_extStep_spend expand decWit chalToIdx com tag S policy checkRel bound keys
        req roSt ist
    · simp only [romDraftJointH, romDraftDropState, romDraftShadowOf, consDraftToExtractedInner,
        verifyGatedHandler, runWith_norm, pmf_norm, PMF.map, Function.comp_def]
      erw [eval_voleithMemoizeProg]
  have hmap_ext := ProbOracleComp.runWith_map_state_of_redundant
    (romDraftJointH expand decWit chalToIdx com tag S policy checkRel bound keys) _
    romDraftDropState (fun s => s.1.2) (fun t => romDraftShadowOf t.2) hstep
    (A keys.1) ((([], []), sh₀), ist₀) rfl
  simp only [romDraftDropState, ist₀, List.map_nil] at hmap_ext
  have hrun' :
      ProbOracleComp.runWith
          (fun dq i => ProbComp.eval ((draftIssuerOracle com tag S policy bound keys dq).run i))
          (Prod.fst <$> (OracleComp.interpret (OracleComp.sumHandler
            (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
            (consDraftToExtractedInner expand decWit chalToIdx checkRel bound keys.1))
            (A keys.1)).run (([], []), sh₀)) ist₀ =
        (ProbOracleComp.runWith
          (romDraftJointH expand decWit chalToIdx com tag S policy checkRel bound keys)
          (A keys.1) ((([], []), sh₀), ist₀)).map fun (ctx, s) => (ctx, s.2) := by
    rw [ProbOracleComp.runWith_map]
    erw [ProbOracleComp.runWith_run_interpret
      (consDraftToExtractedInner expand decWit chalToIdx checkRel bound keys.1) _
      (A keys.1) (([], []), sh₀) ist₀]
    simp only [StateT.run, pmf_norm, Prod.map, id_eq]
    rfl
  erw [hrun']
  rw [PMF.bind_map, ← hmap_ext]
  simp only [pmf_norm, PMF.map, Function.comp_def, extractedDraftConservationAccept,
    Conservation.extractedConservationAccept, romDraftAcceptPred,
    ← romIssuedAmount_map, ← romGrantedRefund_map, ← romSpentDebit_map, List.map_map]
  rfl

end DraftExtEval

/-- Concrete query-bounded reduction (not an asymptotic PPT certificate; #7068): winning
`romUnextractedDraftConservationExperiment` transfers straight-line via
`extractedDraftAdversaryOfROM` to `IssuerBridge.extractedDraftConservationExperiment` with loss at
most `voleithKSBound d comLen (Q_leaf + m_proof * (2 ^ d - 1)) (Q_FS + m_proof) ε_rel`, where
`m_proof` counts `.issue` and `.spend` queries (`romDraftVerifyCost`, charging `0` to
`.agreeIssue`). -/
theorem unextractedDraftConservationExperiment_succProbability_le_extracted
    {d sdLen comLen rowLen : ℕ}
    {PK SK Nullifier Context Opening Commitment Target Seed IV PreMsg Chal Sig PolicyState
      IssueHint : Type}
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [BEq (LeafQuery d Seed IV)] [LawfulBEq (LeafQuery d Seed IV)]
    [BEq (FSQuery d comLen rowLen (ROMDraftStmt PK Nullifier Context Commitment) IV PreMsg)]
    [LawfulBEq (FSQuery d comLen rowLen
      (ROMDraftStmt PK Nullifier Context Commitment) IV PreMsg)]
    [DecidableEq IV] [Fintype Chal] [Nonempty Chal]
    (expand : BitString sdLen → BitString rowLen)
    (decWit : BitString rowLen → ROMConservationWitness Nullifier Opening Sig)
    (chalToIdx : Chal → Fin (2 ^ d))
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (tag : Commitment → ℕ → Target)
    (S : Signature.Scheme PK SK Target Sig)
    (policy : IssuerPolicy PolicyState Context Nullifier Commitment IssueHint)
    (checkRel : ROMDraftStmt PK Nullifier Context Commitment →
      (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
    {bound : ℕ} {ε_rel : ℝ≥0}
    (hSound : VOLEITHSoundnessError decWit chalToIdx
      (romDraftConservationRel com tag S bound) checkRel ε_rel)
    (A : PK → ProbOracleComp (ROMDraftConservationSpec Nullifier Context Commitment
      d sdLen comLen rowLen PK Seed IV PreMsg Chal Sig IssueHint) Context)
    {m_proof Q_leaf Q_FS : ℕ}
    (hm : ∀ pk, IsCostBounded (Sum.elim (fun _ => 0)
      (Sum.elim romDraftVerifyCost (fun _ => 0))) (A pk) m_proof)
    (hleaf : ∀ pk, IsCostBounded (Sum.elim (fun _ => 0)
      (Sum.elim (fun _ => 0) voleithLeafCost)) (A pk) Q_leaf)
    (hfs : ∀ pk, IsCostBounded (Sum.elim (fun _ => 0)
      (Sum.elim (fun _ => 0) voleithFSCost)) (A pk) Q_FS) :
    (romUnextractedDraftConservationExperiment expand chalToIdx tag checkRel S policy bound
        A).succProbability ≤
      (extractedDraftConservationExperiment com tag S policy bound
        (extractedDraftAdversaryOfROM expand decWit chalToIdx checkRel bound A)).succProbability +
        voleithKSBound d comLen (Q_leaf + m_proof * (2 ^ d - 1)) (Q_FS + m_proof) ε_rel := by
  let romH := fun keys : PK × SK =>
    verifyGatedHandler (comLen := comLen) (Seed := Seed) (IV := IV)
      (Resp := romDraftReply Sig) expand chalToIdx (romDraftGate bound keys.1) checkRel
      (romDraftBypass policy) romDraftReject
      (fun _ req _ _ => romDraftAcceptReal tag S policy bound keys req)
  let extH := fun keys : PK × SK =>
    verifyGatedHandler (comLen := comLen) (Seed := Seed) (IV := IV)
      (Resp := romDraftReply Sig) expand chalToIdx (romDraftGate bound keys.1) checkRel
      (romDraftBypass policy) romDraftReject
      (romDraftAcceptExt expand decWit com tag S policy bound keys)
  exact bind_tsum_add_voleithKSBound_toNNReal _ _ (romDraftKeyPolDist S policy)
    (fun kp => (ProbOracleComp.runWith (romH kp.1) (A kp.1.1)
      (([], []), ⟨kp.2, [], [], []⟩)).map romDraftAcceptPred)
    (fun kp => (ProbOracleComp.runWith (extH kp.1) (A kp.1.1)
      (([], []), ⟨kp.2, [], [], []⟩)).map romDraftAcceptPred)
    _
    (fun kp => toOuterMeasure_runWith_verifyGatedHandler_le expand decWit chalToIdx
      (romDraftConservationRel com tag S bound) (romDraftGate bound kp.1.1) checkRel hSound
      (romDraftBypass policy) romDraftReject (romDraftAcceptReal tag S policy bound kp.1)
      (romDraftAcceptExt expand decWit com tag S policy bound kp.1)
      (fun _ _ _ _ _ _ hrel => by simp [romDraftAcceptExt, hrel])
      ⟨kp.2, [], [], []⟩ (A kp.1.1) romDraftVerifyCost
      (romDraftVerifyCost_pos_of_gate bound kp.1.1)
      (hm kp.1.1) (hleaf kp.1.1) (hfs kp.1.1) romDraftAcceptPred)
    (by
      simp only [romUnextractedDraftConservationExperiment, runROMUnextractedDraftConservation,
        romDraftOracleProg, romDraftKeyPolDist, ProbOracleComp.eval_runState,
        statefulVerifyGatedHandlerProg_eval, romConservationAccept, romDraftAcceptPred,
        romH, pmf_norm, PMF.map, Function.comp_def])
    (romDraft_eval_ext expand decWit chalToIdx com tag S policy checkRel bound A)

/-- Concrete query-bounded unextracted ROM draft-issuer credit conservation at `tag = Prod.mk`:
composes `unextractedDraftConservationExperiment_succProbability_le_extracted` with
`IssuerBridge.extractedDraftConservationExperiment_succProbability_le_prod_mk` to bound
overspending by EUF-CMA against `targetForger`, commitment binding for `CS`, and `voleithKSBound`
(charging `m_proof` only on `.issue`/`.spend`). -/
theorem unextractedDraftConservationExperiment_succProbability_le_prod_mk
    {d sdLen comLen rowLen : ℕ}
    {K PK SK Nullifier Context Opening Commitment Seed IV PreMsg Chal Sig PolicyState
      IssueHint : Type}
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [Inhabited Nullifier] [Inhabited Context] [Inhabited Opening] [Inhabited Sig]
    [BEq (LeafQuery d Seed IV)] [LawfulBEq (LeafQuery d Seed IV)]
    [BEq (FSQuery d comLen rowLen (ROMDraftStmt PK Nullifier Context Commitment) IV PreMsg)]
    [LawfulBEq (FSQuery d comLen rowLen
      (ROMDraftStmt PK Nullifier Context Commitment) IV PreMsg)]
    [DecidableEq IV] [Fintype Chal] [Nonempty Chal]
    (expand : BitString sdLen → BitString rowLen)
    (decWit : BitString rowLen → ROMConservationWitness Nullifier Opening Sig)
    (chalToIdx : Chal → Fin (2 ^ d))
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (CS : Crypto.Commitment.Scheme K (Nullifier × Context × ℕ) Commitment Opening)
    (hverify : ∀ k nf ctx t c o, CS.verify k (nf, ctx, t) c o = decide (com nf ctx t o = c))
    (S : Signature.Scheme PK SK (Commitment × ℕ) Sig)
    (policy : IssuerPolicy PolicyState Context Nullifier Commitment IssueHint)
    (checkRel : ROMDraftStmt PK Nullifier Context Commitment →
      (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
    {bound : ℕ} {ε_rel : ℝ≥0}
    (hSound : VOLEITHSoundnessError decWit chalToIdx
      (romDraftConservationRel com Prod.mk S bound) checkRel ε_rel)
    (A : PK → ProbOracleComp (ROMDraftConservationSpec Nullifier Context Commitment
      d sdLen comLen rowLen PK Seed IV PreMsg Chal Sig IssueHint) Context)
    {m_proof Q_leaf Q_FS : ℕ}
    (hm : ∀ pk, IsCostBounded (Sum.elim (fun _ => 0)
      (Sum.elim romDraftVerifyCost (fun _ => 0))) (A pk) m_proof)
    (hleaf : ∀ pk, IsCostBounded (Sum.elim (fun _ => 0)
      (Sum.elim (fun _ => 0) voleithLeafCost)) (A pk) Q_leaf)
    (hfs : ∀ pk, IsCostBounded (Sum.elim (fun _ => 0)
      (Sum.elim (fun _ => 0) voleithFSCost)) (A pk) Q_FS) :
    (romUnextractedDraftConservationExperiment expand chalToIdx Prod.mk checkRel S policy bound
        A).succProbability ≤
      (S.eufCmaExperiment
          (targetForger (Credit.target com Prod.mk)
            (Conservation.noteForger com Prod.mk S
              (bridgeAdversary com Prod.mk S policy bound
                (extractedDraftAdversaryOfROM expand decWit chalToIdx checkRel bound A))))
          ).succProbability +
        (CS.bindingExperiment
          (Conservation.commitmentBindingReduction com S
            (bridgeAdversary com Prod.mk S policy bound
              (extractedDraftAdversaryOfROM expand decWit chalToIdx checkRel bound A)))
          ).succProbability +
        voleithKSBound d comLen (Q_leaf + m_proof * (2 ^ d - 1)) (Q_FS + m_proof) ε_rel := by
  refine (unextractedDraftConservationExperiment_succProbability_le_extracted expand decWit
    chalToIdx com Prod.mk S policy checkRel hSound A hm hleaf hfs).trans ?_
  exact add_le_add_left
    (extractedDraftConservationExperiment_succProbability_le_prod_mk com CS hverify S policy bound
      _) _

end Cslib.Crypto.AnonymousToken
