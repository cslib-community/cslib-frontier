/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Sum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Protocols.AnonymousToken.IssuerBridge
public import CslibFrontier.Crypto.Protocols.AnonymousToken.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.Combinators
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Redundant
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Polynomial-time draft-issuer bridge reduction witnesses for VOLE-ACT

This module certifies the stateful draft-issuer simulation reduction
`Cslib.Crypto.AnonymousToken.IssuerBridge.bridgeAdversary`
(`CslibFrontier/Crypto/Protocols/AnonymousToken/IssuerBridge.lean`) in the uniform strict
oracle-PPT word calculus, closing the reduction-witness gap of `bridgeAdversary` (part of #7068)
without introducing any new hardness assumptions:

* `Cslib.Crypto.AnonymousToken.IssuerBridge.issueAgreementDecoder` and
  `Cslib.Crypto.AnonymousToken.IssuerBridge.spendReplyDecoder`: total decoders for
  `IssueAgreement` and `SpendReply`.
* `Cslib.Crypto.AnonymousToken.IssuerBridge.certifyWordQuery`, `.agreeIssueBranchHandler`,
  `.issueBranchHandler`, and `.spendRefundTailHandler`: channel-parameterized branch handlers shared
  across word-level draft-issuer bridges.
* `Cslib.Crypto.AnonymousToken.IssuerBridge.WordDraftAdversary`,
  `Cslib.Crypto.AnonymousToken.IssuerBridge.WordIssuerPolicy`, and
  `Cslib.Crypto.AnonymousToken.IssuerBridge.WordIssuerPolicy.IsPPT`: word-level draft-style
  extracted adversaries and stateful probabilistic policies with additive per-call state-growth
  bounds.
* `Cslib.Crypto.AnonymousToken.IssuerBridge.isOraclePPT_runDraftBridgeHandler`,
  `Cslib.Crypto.AnonymousToken.IssuerBridge.bridgeAdversaryWord`, and
  `Cslib.Crypto.AnonymousToken.IssuerBridge.isOraclePPT_bridgeAdversaryWord`: uniform strict
  oracle-PPT realization of `IssuerBridge.bridgeAdversary`, using binary `(V4)` range checks
  (`bound` under `encNat`), external reply prefix truncation at `1 + sigBound n tgt.length`, and
  a query-capped state invariant derived from `A.query_bounds` (bounding agreed context lengths
  across subsequent `.issue` calls without capping `bridgeAdversaryWord` itself).
* `Cslib.Crypto.AnonymousToken.IssuerBridge.eval_bridgeAdversaryWord_eq` and
  `Cslib.Crypto.AnonymousToken.IssuerBridge.eval_extractedDraftConservationWordGame_eq`: exact
  `PMF` law equalities linking `bridgeAdversaryWord` to `IssuerBridge.bridgeAdversary` and
  `extractedDraftConservationWordGame` to `Conservation.extractedConservationWordGame`.
* `Cslib.Crypto.AnonymousToken.IssuerBridge.negligible_extractedDraftConservationWordGame`:
  word-level draft-issuer credit conservation derived directly from `S.EUFCMA` and
  `CollisionResistant H` via `Conservation.negligible_extractedConservationWordGame`.
-/

public section

namespace Cslib.Crypto.AnonymousToken.IssuerBridge

open Probability Turing.MultiTapeTM

/-! ### Word encodings and total decoders -/

section Encodings

/-- Binary-amount encoding of `DraftIssueRequest` over bit-string words. -/
enc_structure encDraftIssueRequest :
    DraftIssueRequest (List Bool) (List Bool) (List Bool) where
  ticket : encNat, commitment : encBits, nullifier : encBits, opening : encBits

attribute [fun_prop] encDraftIssueRequest_ticket_polyTime encDraftIssueRequest_commitment_polyTime
  encDraftIssueRequest_nullifier_polyTime encDraftIssueRequest_opening_polyTime
  encDraftIssueRequest_mk_polyTime

/-- Binary-amount encoding of `DraftSpendRequest` over bit-string words. -/
enc_structure encDraftSpendRequest :
    DraftSpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) where
  ctx : encBits, nullifier : encBits, debit : encNat, changeCommitment : encBits,
  oldCredit : encNat, oldOpening : encBits, oldRefund : encNat, signature : encBits,
  newNullifier : encBits, newCredit : encNat, newOpening : encBits

attribute [fun_prop] encDraftSpendRequest_ctx_polyTime encDraftSpendRequest_nullifier_polyTime
  encDraftSpendRequest_debit_polyTime encDraftSpendRequest_changeCommitment_polyTime
  encDraftSpendRequest_oldCredit_polyTime encDraftSpendRequest_oldOpening_polyTime
  encDraftSpendRequest_oldRefund_polyTime encDraftSpendRequest_signature_polyTime
  encDraftSpendRequest_newNullifier_polyTime encDraftSpendRequest_newCredit_polyTime
  encDraftSpendRequest_newOpening_polyTime encDraftSpendRequest_mk_polyTime

/-- Binary encoding of `IssueAgreement` (`ticket` and `amount` in `encNat`). -/
enc_structure encIssueAgreement : IssueAgreement where
  ticket : encNat, amount : encNat

attribute [fun_prop] encIssueAgreement_ticket_polyTime encIssueAgreement_amount_polyTime
  encIssueAgreement_mk_polyTime

/-- Binary-refund encoding of `SpendReply` over bit-string signatures. -/
enc_structure encSpendReply : SpendReply (List Bool) where
  refund : encNat, signature : encBits

attribute [fun_prop] encSpendReply_refund_polyTime encSpendReply_signature_polyTime
  encSpendReply_mk_polyTime

/-- Binary-amount encoding of server-side `AgreedTicket` over bit-string contexts. -/
enc_structure encAgreedTicket : AgreedTicket (List Bool) where
  ctx : encBits, amount : encNat

attribute [fun_prop] encAgreedTicket_ctx_polyTime encAgreedTicket_amount_polyTime
  encAgreedTicket_mk_polyTime

variable {PolicyState : Type}

/-- Encoding of `IssuerState` parameterized by a policy-state encoding `encP`. -/
enc_structure encIssuerState (encP : PolicyState ↪ List Bool) :
    IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState where
  policyState : encP, pending : (encList encAgreedTicket), consumed : (encList encNat),
  accepted : Conservation.encRequestLog

attribute [fun_prop] encIssuerState_policyState_polyTime encIssuerState_pending_polyTime
  encIssuerState_consumed_polyTime encIssuerState_accepted_polyTime encIssuerState_mk_polyTime

end Encodings

/-- Equivalence between `DraftQuery` and a nested sum for encoding and total decoding. -/
@[expose] def draftQueryEquiv :
    DraftQuery (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) ≃
      (List Bool × List Bool) ⊕
        (DraftIssueRequest (List Bool) (List Bool) (List Bool) ⊕
          DraftSpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) where
  toFun
    | .agreeIssue ctx hint => .inl (ctx, hint)
    | .issue req => .inr (.inl req)
    | .spend req => .inr (.inr req)
  invFun
    | .inl p => .agreeIssue p.1 p.2
    | .inr (.inl req) => .issue req
    | .inr (.inr req) => .spend req
  left_inv q := by cases q <;> rfl
  right_inv s := by rcases s with p | req | req <;> rfl

/-- Sum encoding of `DraftQuery` over bit-string words. -/
abbrev encDraftQuery :
    DraftQuery (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) ↪
      List Bool :=
  draftQueryEquiv.toEmbedding.trans
    (encSum (encProd encBits encBits) (encSum encDraftIssueRequest encDraftSpendRequest))

/-- Total decoder for `encDraftIssueRequest`. -/
@[expose] def draftIssueRequestDecoder : Decoder encDraftIssueRequest :=
  (Decoder.pair Decoder.nat
      (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits Decoder.bits))).map
    (fun (t, c, nf, op) => ⟨t, c, nf, op⟩)
    (fun r => (r.ticket, r.commitment, r.nullifier, r.opening))
    (fun _ => rfl)
    (fun (t, c, nf, op) => (encDraftIssueRequest_apply ⟨t, c, nf, op⟩).symm)

/-- Total decoder for `encDraftSpendRequest`. -/
@[expose] def draftSpendRequestDecoder : Decoder encDraftSpendRequest :=
  (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits (Decoder.pair Decoder.nat
      (Decoder.pair Decoder.bits (Decoder.pair Decoder.nat (Decoder.pair Decoder.bits
        (Decoder.pair Decoder.nat (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits
          (Decoder.pair Decoder.nat Decoder.bits)))))))))).map
    (fun (ctx, nf, deb, cc, oc, oo, oref, sig, nnf, nc, no) =>
      ⟨ctx, nf, deb, cc, oc, oo, oref, sig, nnf, nc, no⟩)
    (fun s => (s.ctx, s.nullifier, s.debit, s.changeCommitment, s.oldCredit,
      s.oldOpening, s.oldRefund, s.signature, s.newNullifier, s.newCredit, s.newOpening))
    (fun _ => rfl)
    (fun (ctx, nf, deb, cc, oc, oo, oref, sig, nnf, nc, no) =>
      (encDraftSpendRequest_apply ⟨ctx, nf, deb, cc, oc, oo, oref, sig, nnf, nc, no⟩).symm)

/-- Total decoder for `encDraftQuery`. -/
@[expose] def draftQueryDecoder : Decoder encDraftQuery :=
  (Decoder.sum (Decoder.pair Decoder.bits Decoder.bits)
      (Decoder.sum draftIssueRequestDecoder draftSpendRequestDecoder)).map
    draftQueryEquiv.symm draftQueryEquiv draftQueryEquiv.left_inv
    (fun s => by rcases s with p | req | req <;> rfl)

/-- Total decoder for `encIssueAgreement`. -/
@[expose] def issueAgreementDecoder : Decoder encIssueAgreement :=
  (Decoder.pair Decoder.nat Decoder.nat).map
    (fun (t, a) => ⟨t, a⟩)
    (fun r => (r.ticket, r.amount))
    (fun _ => rfl)
    (fun (t, a) => (encIssueAgreement_apply ⟨t, a⟩).symm)

/-- Total decoder for `encSpendReply`. -/
@[expose] def spendReplyDecoder : Decoder encSpendReply :=
  (Decoder.pair Decoder.nat Decoder.bits).map
    (fun (r, sig) => ⟨r, sig⟩)
    (fun s => (s.refund, s.signature))
    (fun _ => rfl)
    (fun (r, sig) => (encSpendReply_apply ⟨r, sig⟩).symm)

/-- Encode each dependent `draftReply` variant as an encoded option word. -/
@[expose] def encDraftReplyFor :
    (q : DraftQuery (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) →
      draftReply (List Bool) q → List Bool
  | .agreeIssue _ _, r => encSilentOption encIssueAgreement r
  | .issue _, r => encSilentOption encBits r
  | .spend _, r => encSilentOption encSpendReply r

/-! ### Word adversary, word issuer policy, and certified reduction program -/

/-- A word-level extracted draft-style VOLE-ACT adversary querying encoded `DraftQuery` words
and returning a target context bit string. -/
abbrev WordDraftAdversary := ℕ → List Bool → WordOracleComp Unit (List Bool)

/-- Interpret `A : WordDraftAdversary` as a typed `DraftAdversary` at `(n, ck)` using the total
decoder `draftQueryDecoder`. -/
@[expose] def WordDraftAdversary.toTyped (A : WordDraftAdversary) (n : ℕ) (ck : List Bool) :
    DraftAdversary (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      (List Bool) :=
  fun spk =>
    ProbOracleComp.simulate
      (fun req : Unit × List Bool =>
        let q := draftQueryDecoder.decode req.2
        encDraftReplyFor q <$> ProbOracleComp.query q)
      (A n (encWordPair (spk, ck)))

/-- Parameterized family of stateful draft issuer policies over bit-string words. -/
structure WordIssuerPolicy (PolicyState : Type) (encP : PolicyState ↪ List Bool) where
  /-- Policy at security parameter `n` and commitment key `ck`. -/
  policy : ℕ → List Bool →
    IssuerPolicy PolicyState (List Bool) (List Bool) (List Bool) (List Bool)

/-- Combined encoding of a policy reply (`Option ℕ`) paired with the updated `PolicyState`. -/
abbrev encPolicyReply {PolicyState : Type} (encP : PolicyState ↪ List Bool) :
    Option ℕ × PolicyState ↪ List Bool :=
  encProd (encSilentOption encNat) encP

/-- Uniform strict PPT certificate for a `WordIssuerPolicy`, bundling additive per-call encoded
`PolicyState` growth bounded by `policyGrowth`. Because `policyGrowth n w` does not depend on
`ck` and the state-growth bounds quantify universally over `ck`, policies whose per-call state
growth depends on `ck` (such as copying `ck` into `PolicyState`) are excluded even if efficient.
-/
structure WordIssuerPolicy.IsPPT {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (W : WordIssuerPolicy PolicyState encP) (policyGrowth : ℕ → List Bool → ℕ) : Prop where
  /-- Initial policy state sampler is uniform strict PPT. -/
  init : IsPPTOn encParamInput encP (fun p => (W.policy p.1 p.2).init)
  /-- Initial-balance agreement is uniform strict PPT in `(n, ck, ctx, hint, pst)`. -/
  agreeIssue : IsPPTOn
    (encProd encParamInput (encProd (encProd encBits encBits) encP))
    (encPolicyReply encP)
    (fun ⟨⟨n, ck⟩, ⟨ctx, hint⟩, pst⟩ => ((W.policy n ck).agreeIssue ctx hint).run pst)
  /-- Spend-refund choice is uniform strict PPT in `(n, ck, ctx, nf, debit, cc, pst)`. -/
  chooseRefund : IsPPTOn
    (encProd encParamInput
      (encProd (encProd encBits (encProd encBits (encProd encNat encBits))) encP))
    (encPolicyReply encP)
    (fun ⟨⟨n, ck⟩, ⟨ctx, nf, debit, cc⟩, pst⟩ =>
      ((W.policy n ck).chooseRefund ctx nf debit cc).run pst)
  /-- Per-call encoded `PolicyState` growth allowance is polynomially bounded. -/
  policyGrowth_polyBounded :
    PolyBounded (fun p : ℕ × List Bool => (encParamInput p).length)
      (fun p => policyGrowth p.1 p.2)
  /-- Every `.agreeIssue` outcome grows `encP pst` by at most `policyGrowth n (ctx, hint)`. -/
  agreeIssue_state_le : ∀ n ck ctx hint pst res,
    res ∈ (ProbComp.eval (((W.policy n ck).agreeIssue ctx hint).run pst)).support →
      (encP res.2).length ≤ (encP pst).length +
        policyGrowth n (encProd encBits encBits (ctx, hint))
  /-- Every `.chooseRefund` outcome grows `encP pst` by at most
  `policyGrowth n (ctx, nf, debit, cc)`. -/
  chooseRefund_state_le : ∀ n ck ctx nf debit cc pst res,
    res ∈ (ProbComp.eval (((W.policy n ck).chooseRefund ctx nf debit cc).run pst)).support →
      (encP res.2).length ≤ (encP pst).length +
        policyGrowth n
          (encProd encBits (encProd encBits (encProd encNat encBits)) (ctx, nf, debit, cc))

/-- Word-level draft issuer state parameterized by `PolicyState`. -/
abbrev BridgeState (PolicyState : Type) :=
  IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState

/-- Word-level extracted conservation oracle request. -/
abbrev WordReq :=
  Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)

/-- Query the external `Conservation` word oracle on channel `op` for `creq` with
`1 + sigBound n tgt.length` reply-prefix truncation, returning `(noneReply, rejSt)` on `none` and
`commit sig` on `some sig`. -/
@[expose] def certifyWordQuery {Operation PolicyState : Type} (op : Operation)
    (sigBound : ℕ → ℕ → ℕ) (n : ℕ) (tgt : List Bool) (creq : WordReq)
    (noneReply : List Bool) (rejSt : BridgeState PolicyState)
    (commit : List Bool → List Bool × BridgeState PolicyState) :
    WordOracleComp Operation (List Bool × BridgeState PolicyState) :=
  (fun raw =>
    match (Decoder.option Decoder.bits).decode raw with
    | none => (noneReply, rejSt)
    | some sig => commit sig) <$>
    (List.take (1 + sigBound n tgt.length) <$>
      ProbOracleComp.query (op, Conservation.encWordRequest creq))

/-- Shared `.agreeIssue` branch handler for draft-issuer bridge reductions: samples
`policy.agreeIssue`, appending `(ctx, amt)` to `st.pending` on `some amt`. -/
@[expose] def agreeIssueBranchHandler {Operation PolicyState : Type}
    {encP : PolicyState ↪ List Bool}
    (policy : WordIssuerPolicy PolicyState encP) (n : ℕ) (ck ctx hint : List Bool)
    (st : BridgeState PolicyState) :
    WordOracleComp Operation (List Bool × BridgeState PolicyState) :=
  (fun res =>
    match res.1 with
    | none => (encSilentOption encIssueAgreement none, { st with policyState := res.2 })
    | some amt =>
        (encSilentOption encIssueAgreement (some ⟨st.pending.length, amt⟩),
          { st with policyState := res.2, pending := st.pending ++ [⟨ctx, amt⟩] }))
    <$> ProbOracleComp.sample (((policy.policy n ck).agreeIssue ctx hint).run st.policyState)

/-- Shared `.issue` branch handler for draft-issuer bridge reductions over oracle channel `op`:
validates `ireq` against `st.pending` and forwards accepted requests via `certifyWordQuery op`. -/
@[expose] def issueBranchHandler {Operation PolicyState : Type} (op : Operation)
    (sigBound : ℕ → ℕ → ℕ)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (tag : List Bool → ℕ → List Bool)
    (bound : ℕ → ℕ) (n : ℕ) (ck : List Bool)
    (ireq : DraftIssueRequest (List Bool) (List Bool) (List Bool))
    (st : BridgeState PolicyState) :
    WordOracleComp Operation (List Bool × BridgeState PolicyState) :=
  match acceptDraftIssue (com n ck) (bound n) ireq st with
  | none => pure (encSilentOption encBits none, st)
  | some creq =>
      certifyWordQuery op sigBound n (tag ireq.commitment 0) creq
        (encSilentOption encBits none) st fun sig =>
        (encSilentOption encBits (some sig),
          { st with consumed := ireq.ticket :: st.consumed, accepted := st.accepted ++ [creq] })

/-- Shared post-validation `.spend` tail handler for draft-issuer bridge reductions over oracle
channel `op`: samples `policy.chooseRefund`, checks `< bound n`, and forwards accepted requests via
`certifyWordQuery op`. -/
@[expose] def spendRefundTailHandler {Operation PolicyState : Type}
    {encP : PolicyState ↪ List Bool} (op : Operation)
    (sigBound : ℕ → ℕ → ℕ)
    (tag : List Bool → ℕ → List Bool)
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (n : ℕ) (ck : List Bool)
    (sreq : DraftSpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (st : BridgeState PolicyState) :
    WordOracleComp Operation (List Bool × BridgeState PolicyState) := do
  let res ← ProbOracleComp.sample
    (((policy.policy n ck).chooseRefund sreq.ctx sreq.nullifier sreq.debit
      sreq.changeCommitment).run st.policyState)
  let st' := { st with policyState := res.2 }
  match res.1 with
  | none => pure (encSilentOption encSpendReply none, st')
  | some refund =>
      if refund < bound n then
        let creq : WordReq := .spend (sreq.toSpendRequest refund)
        certifyWordQuery op sigBound n (tag sreq.changeCommitment refund) creq
          (encSilentOption encSpendReply none) st' fun sig =>
            (encSilentOption encSpendReply (some ⟨refund, sig⟩),
              { st' with accepted := st'.accepted ++ [creq] })
      else
        pure (encSilentOption encSpendReply none, st')

private def spendBranchHandler {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (sigBound : ℕ → ℕ → ℕ)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (tag : List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (n : ℕ) (spk ck : List Bool)
    (sreq : DraftSpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (st : BridgeState PolicyState) :
    WordOracleComp Unit (List Bool × BridgeState PolicyState) :=
  if acceptDraftSpendPre (com n ck) Prod.mk (Conservation.pairScheme S tag n) (bound n) spk st sreq
  then spendRefundTailHandler () sigBound tag policy bound n ck sreq st
  else pure (encSilentOption encSpendReply none, st)

/-- Stateful handler for `bridgeAdversaryWord`: executes policy state, ticket checks, `(V4)`
`< bound n` checks, and forwards accepted `.issue` / `.spend` requests to the external
`Conservation` word oracle with `1 + sigBound n tgt.length` prefix truncation. -/
def bridgeHandlerWord {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (sigBound : ℕ → ℕ → ℕ)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (tag : List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (n : ℕ) (keys : List Bool) (req : Unit × List Bool)
    (st : BridgeState PolicyState) :
    WordOracleComp Unit (List Bool × BridgeState PolicyState) :=
  let (spk, ck) := wordPairDecoder.decode keys
  match draftQueryDecoder.decode req.2 with
  | .agreeIssue ctx hint => agreeIssueBranchHandler policy n ck ctx hint st
  | .issue ireq => issueBranchHandler () sigBound com tag bound n ck ireq st
  | .spend sreq => spendBranchHandler sigBound com tag S policy bound n spk ck sreq st

/-- Uniform word realization of `IssuerBridge.bridgeAdversary`. -/
def bridgeAdversaryWord {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (sigBound : ℕ → ℕ → ℕ)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (tag : List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (A : WordDraftAdversary) : Conservation.WordExtractedAdversary := fun n keys => do
  let ck := (wordPairDecoder.decode keys).2
  let pst₀ ← ProbOracleComp.sample (policy.policy n ck).init
  let st₀ : IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState :=
    ⟨pst₀, [], [], []⟩
  let result ← (OracleComp.interpret
    (OracleComp.sumHandler
      (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
      (bridgeHandlerWord sigBound com tag S policy bound n keys))
    (A n keys)).run st₀
  return result.1

/-! ### Polynomial-time and oracle-PPT certificates -/

/-- Caller arguments `((n, keys), pst₀)` for draft-issuer bridge reductions. -/
abbrev BridgeCaller (PolicyState : Type) := (ℕ × List Bool) × PolicyState

private abbrev IssueCall (PolicyState : Type) :=
  ((ℕ × List Bool) × BridgeState PolicyState) ×
    DraftIssueRequest (List Bool) (List Bool) (List Bool)

private abbrev SpendCall (PolicyState : Type) :=
  (((ℕ × List Bool) × List Bool) × BridgeState PolicyState) ×
    DraftSpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)

private abbrev HandlerCall (PolicyState : Type) :=
  (ℕ × List Bool) × (Unit × List Bool) × BridgeState PolicyState

/-- `DraftSpendRequest.toSpendRequest` is computable in polynomial time. -/
theorem computableInPolyTime_toSpendRequest :
    ComputableInPolyTime
      (fun p : DraftSpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) × ℕ =>
        p.1.toSpendRequest p.2)
      (encProd encDraftSpendRequest encNat) Conservation.encSpendRequest := by
  realize_ppt [DraftSpendRequest.toSpendRequest]

/-- Wrapping an issue request in `Conservation.Request.issue` is computable in polynomial time. -/
theorem computableInPolyTime_requestIssue :
    ComputableInPolyTime (Conservation.Request.issue (Nullifier := List Bool)
      (Context := List Bool) (Opening := List Bool) (Commitment := List Bool) (Sig := List Bool))
      Conservation.encIssueRequest Conservation.encWordRequest :=
  (ComputableInPolyTime.of_eq (f := Conservation.requestEquiv.symm)
    (encOut := Conservation.encWordRequest) fun s => by cases s <;> rfl).comp (.sumInl _ _)

/-- Wrapping a spend request in `Conservation.Request.spend` is computable in polynomial time. -/
theorem computableInPolyTime_requestSpend :
    ComputableInPolyTime (Conservation.Request.spend (Nullifier := List Bool)
      (Context := List Bool) (Opening := List Bool) (Commitment := List Bool) (Sig := List Bool))
      Conservation.encSpendRequest Conservation.encWordRequest :=
  (ComputableInPolyTime.of_eq (f := Conservation.requestEquiv.symm)
    (encOut := Conservation.encWordRequest) fun s => by cases s <;> rfl).comp (.sumInr _ _)

attribute [local fun_prop] computableInPolyTime_toSpendRequest computableInPolyTime_requestIssue
  computableInPolyTime_requestSpend

/-- Dispatch a uniform strict oracle PPT program on the three constructors of `DraftQuery` over any
oracle operation type `Operation`. -/
theorem isOraclePPTOn_draftQueryCases {Operation Caller β : Type} [DecidableEq Operation]
    {encIn : Caller ↪ List Bool} {encOut : β ↪ List Bool}
    {q : Caller →
      DraftQuery (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    (hq : ComputableInPolyTime q encIn encDraftQuery)
    {onAgree : Caller → List Bool → List Bool → WordOracleComp Operation β}
    {onIssue : Caller → DraftIssueRequest (List Bool) (List Bool) (List Bool) →
      WordOracleComp Operation β}
    {onSpend : Caller →
      DraftSpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) →
      WordOracleComp Operation β}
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

/-- `acceptDraftIssue` is computable in polynomial time whenever `com` and `bound` are. -/
theorem computableInPolyTime_acceptDraftIssue {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (bound : ℕ → ℕ)
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × Conservation.ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      Conservation.encComArgs encBits)
    (hbound : ComputableInPolyTime bound encUnary encNat) :
    ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × BridgeState PolicyState) ×
          DraftIssueRequest (List Bool) (List Bool) (List Bool) =>
        acceptDraftIssue (com p.1.1.1 p.1.1.2) (bound p.1.1.1) p.2 p.1.2)
      (encProd (encProd encParamInput (encIssuerState encP)) encDraftIssueRequest)
      (encSilentOption Conservation.encWordRequest) := by
  let EIn := encProd (encProd encParamInput (encIssuerState encP)) encDraftIssueRequest
  have hlkp : ComputableInPolyTime (fun p : IssueCall PolicyState => p.1.2.pending[p.2.ticket]?)
      EIn (encSilentOption encAgreedTicket) :=
    (ComputableInPolyTime.listGetD_binary none (encIn := EIn)
      (l := fun p : IssueCall PolicyState => p.1.2.pending.map some) (i := fun p => p.2.ticket)
      (.mapWith ((ComputableInPolyTime.optionSome encAgreedTicket).comp
        (.snd encBool encAgreedTicket)) (.const true) (by fun_prop))
      (by fun_prop)).of_enc_eq fun p => by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases p.1.2.pending[p.2.ticket]? <;> rfl
  have hcomEq := ComputableInPolyTime.decide_eq'
    (hcom.comp (encIn := encProd EIn encAgreedTicket)
      (g := fun q : IssueCall PolicyState × AgreedTicket (List Bool) =>
        (q.1.1.1, ⟨q.1.2.nullifier, q.2.ctx, q.2.amount, q.1.2.opening⟩)) (by fun_prop))
    (right := fun q => q.1.2.commitment) (by fun_prop)
  realize_ppt [acceptDraftIssue]

/-- `acceptDraftSpendPre` is computable in polynomial time whenever `com`, `tag`, and `bound`
are. -/
theorem computableInPolyTime_acceptDraftSpendPre {PolicyState : Type}
    {encP : PolicyState ↪ List Bool}
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (tag : List Bool → ℕ → List Bool) (S : WordSignatureScheme) (bound : ℕ → ℕ)
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × Conservation.ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      Conservation.encComArgs encBits)
    (htag : ComputableInPolyTime (fun p : List Bool × ℕ => tag p.1 p.2)
      Conservation.encTagPair encBits)
    (hbound : ComputableInPolyTime bound encUnary encNat) :
    ComputableInPolyTime
      (fun p : (((ℕ × List Bool) × List Bool) × BridgeState PolicyState) ×
          DraftSpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) =>
        acceptDraftSpendPre (com p.1.1.1.1 p.1.1.1.2) Prod.mk
          (Conservation.pairScheme S tag p.1.1.1.1) (bound p.1.1.1.1) p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd encParamInput encBits) (encIssuerState encP))
        encDraftSpendRequest)
      encBool := by
  have hacc := (Conservation.computableInPolyTime_acceptRequest com hcom tag htag S).comp
    (encIn := encProd (encProd (encProd encParamInput encBits) (encIssuerState encP))
      encDraftSpendRequest) (g := fun p : SpendCall PolicyState =>
      ((p.1.1.1, p.1.1.2), p.1.2.accepted, .spend (p.2.toSpendRequest 0))) (by fun_prop)
  dsimp only [acceptDraftSpendPre, DraftSpendRequest.withinRange]
  fun_prop

/-- `agreeIssueBranchHandler` is uniform strict oracle PPT over any `Operation`. -/
theorem isOraclePPTOn_agreeIssueBranchHandler {Operation PolicyState : Type}
    {encP : PolicyState ↪ List Bool} [DecidableEq Operation] [Finite Operation]
    (policy : WordIssuerPolicy PolicyState encP) {policyGrowth : ℕ → List Bool → ℕ}
    (hpolicy : policy.IsPPT policyGrowth) :
    IsOraclePPTOn
      (encProd (encProd encParamInput (encIssuerState encP)) (encProd encBits encBits))
      (encProd encBits (encIssuerState encP))
      (fun ⟨⟨⟨n, ck⟩, st⟩, ctx, hint⟩ =>
        agreeIssueBranchHandler (Operation := Operation) policy n ck ctx hint st) := by
  have _ := hpolicy.agreeIssue
  realize_ppt [agreeIssueBranchHandler]

/-- `issueBranchHandler op` is uniform strict oracle PPT for any finite channel type
`Operation`. -/
theorem isOraclePPTOn_issueBranchHandler {Operation PolicyState : Type}
    {encP : PolicyState ↪ List Bool} [DecidableEq Operation] [Finite Operation] (op : Operation)
    (sigBound : ℕ → ℕ → ℕ)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (tag : List Bool → ℕ → List Bool) (bound : ℕ → ℕ)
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
      (fun ⟨⟨⟨n, ck⟩, st⟩, ireq⟩ => issueBranchHandler op sigBound com tag bound n ck ireq st) := by
  have _ := computableInPolyTime_acceptDraftIssue (encP := encP) com bound hcom hbound
  realize_ppt [issueBranchHandler, certifyWordQuery]

/-- `spendRefundTailHandler op` is uniform strict oracle PPT for any finite channel type
`Operation`. -/
theorem isOraclePPTOn_spendRefundTailHandler {Operation PolicyState : Type}
    {encP : PolicyState ↪ List Bool} [DecidableEq Operation] [Finite Operation] (op : Operation)
    (sigBound : ℕ → ℕ → ℕ) (tag : List Bool → ℕ → List Bool)
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) encNatPair encUnary)
    (htag : ComputableInPolyTime (fun p : List Bool × ℕ => tag p.1 p.2)
      Conservation.encTagPair encBits)
    {policyGrowth : ℕ → List Bool → ℕ} (hpolicy : policy.IsPPT policyGrowth)
    (hbound : ComputableInPolyTime bound encUnary encNat) :
    IsOraclePPTOn
      (encProd (encProd encParamInput (encIssuerState encP)) encDraftSpendRequest)
      (encProd encBits (encIssuerState encP))
      (fun ⟨⟨⟨n, ck⟩, st⟩, sreq⟩ =>
        spendRefundTailHandler op sigBound tag policy bound n ck sreq st) := by
  have _ := hpolicy.chooseRefund
  realize_ppt [spendRefundTailHandler, certifyWordQuery]

private theorem isOraclePPTOn_spendBranchHandler {PolicyState : Type}
    {encP : PolicyState ↪ List Bool}
    (sigBound : ℕ → ℕ → ℕ)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (tag : List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) encNatPair encUnary)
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
        spendBranchHandler sigBound com tag S policy bound n spk ck sreq st) := by
  have _ := computableInPolyTime_acceptDraftSpendPre (encP := encP) com tag S bound
    hcom htag hbound
  have _ := isOraclePPTOn_spendRefundTailHandler () sigBound tag policy bound hsigBound htag
    hpolicy hbound
  realize_ppt [spendBranchHandler]

private theorem isOraclePPTOn_bridgeHandlerWord {PolicyState : Type}
    {encP : PolicyState ↪ List Bool}
    (sigBound : ℕ → ℕ → ℕ)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (tag : List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) encNatPair encUnary)
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × Conservation.ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      Conservation.encComArgs encBits)
    (htag : ComputableInPolyTime (fun p : List Bool × ℕ => tag p.1 p.2)
      Conservation.encTagPair encBits)
    {policyGrowth : ℕ → List Bool → ℕ} (hpolicy : policy.IsPPT policyGrowth)
    (hbound : ComputableInPolyTime bound encUnary encNat) :
    IsOraclePPTOn
      (encHandlerCall encParamInput (encFinEnum Unit) (encIssuerState encP))
      (encProd encBits (encIssuerState encP))
      (fun ⟨caller, req, st⟩ =>
        bridgeHandlerWord sigBound com tag S policy bound caller.1 caller.2 req st) := by
  dsimp only [bridgeHandlerWord, encHandlerCall]
  refine isOraclePPTOn_draftQueryCases
    (q := fun p : HandlerCall PolicyState => draftQueryDecoder.decode p.2.1.2) ?_ ?_ ?_ ?_
  · fun_prop
  · have _ := isOraclePPTOn_agreeIssueBranchHandler (Operation := Unit) policy hpolicy
    realize_ppt
  · have _ := isOraclePPTOn_issueBranchHandler (encP := encP) () sigBound com tag bound
      hsigBound hcom htag hbound
    realize_ppt
  · have _ := isOraclePPTOn_spendBranchHandler sigBound com tag S policy bound
      hsigBound hcom htag hpolicy hbound
    realize_ppt

end HandlerPPT

/-- An accepted draft issue request forwards an agreed pending ticket together with the request's
commitment, nullifier and opening. -/
theorem exists_of_acceptDraftIssue_eq_some {PolicyState : Type}
    {com : List Bool → List Bool → ℕ → List Bool → List Bool} {bound : ℕ}
    {ireq : DraftIssueRequest (List Bool) (List Bool) (List Bool)} {st : BridgeState PolicyState}
    {creq : WordReq}
    (hacc : acceptDraftIssue com bound ireq st = some creq) :
    ∃ agreed ∈ st.pending, creq =
      .issue ⟨agreed.ctx, agreed.amount, ireq.commitment, ireq.nullifier, ireq.opening⟩ := by
  simp only [acceptDraftIssue] at hacc
  rcases hlkp : st.pending[ireq.ticket]? with _ | agreed <;> simp only [hlkp] at hacc
  · nomatch hacc
  · split_ifs at hacc
    exact ⟨agreed, List.mem_of_getElem? hlkp, (Option.some.inj hacc).symm⟩

/-- Every outcome of `certifyWordQuery` is either `(noneReply, rejSt)` or `commit sig` for some word
`sig`. -/
theorem mem_support_certifyWordQuery {Operation PolicyState : Type} {op : Operation}
    {sigBound : ℕ → ℕ → ℕ} {n : ℕ} {tgt : List Bool} {creq : WordReq}
    {noneReply : List Bool} {rejSt : BridgeState PolicyState}
    {commit : List Bool → List Bool × BridgeState PolicyState}
    {res : List Bool × BridgeState PolicyState}
    (h : res ∈ OracleComp.support
      (certifyWordQuery op sigBound n tgt creq noneReply rejSt commit)) :
    res = (noneReply, rejSt) ∨ ∃ sig, res = commit sig := by
  supp_cases h [certifyWordQuery, OracleComp.support] with ⟨raw, -, rfl⟩
  cases (Decoder.option Decoder.bits).decode raw with
  | none => exact .inl rfl
  | some sig => exact .inr ⟨sig, rfl⟩

/-- State invariant maintained across query-bounded draft-issuer bridge execution: after `k` queries
from `pst₀`, `encP st.policyState` grew by at most `k * pStep` bits and every pending ticket
encoding has length at most `ticketMax`. -/
@[expose] def DraftBridgeInv {PolicyState : Type} (encP : PolicyState ↪ List Bool)
    (pStep ticketMax : ℕ) (pst₀ : PolicyState) (k : ℕ) (st : BridgeState PolicyState) :
    Prop :=
  (encP st.policyState).length ≤ (encP pst₀).length + k * pStep ∧
  ∀ t ∈ st.pending, (encAgreedTicket t).length ≤ ticketMax

/-- Any query step leaving the bridge state `st` unchanged trivially advances `DraftBridgeInv`
with zero state growth. -/
theorem DraftBridgeInv.keep {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    {pStep ticketMax maxOut : ℕ} {pst₀ : PolicyState} {k : ℕ} {st : BridgeState PolicyState}
    (hinv : DraftBridgeInv encP pStep ticketMax pst₀ k st) :
    DraftBridgeInv encP pStep ticketMax pst₀ (k + 1) st ∧
      (encIssuerState encP st).length ≤ (encIssuerState encP st).length + maxOut :=
  ⟨⟨hinv.1.trans (by rw [Nat.succ_mul]; omega), hinv.2⟩, Nat.le_add_right _ _⟩

/-- `agreeIssueBranchHandler` preserves `DraftBridgeInv` and adds at most `maxOut` encoded bits
when query inputs, policy outcomes, and `ticketMax` fit within the step bounds. -/
theorem agreeIssueBranchHandler_step_inv {Operation PolicyState : Type}
    {encP : PolicyState ↪ List Bool}
    {policy : WordIssuerPolicy PolicyState encP} {n : ℕ} {ck ctx hint : List Bool}
    {pst₀ : PolicyState} {k : ℕ} {st : BridgeState PolicyState}
    {qBound pStep polMax ticketMax maxOut : ℕ} {res : List Bool × BridgeState PolicyState}
    (hx : (encProd encBits encBits (ctx, hint)).length ≤ qBound)
    (hpol : ∀ polRes ∈ (ProbComp.eval (((policy.policy n ck).agreeIssue ctx hint).run
        st.policyState)).support,
      (encP polRes.2).length ≤ (encP st.policyState).length + pStep ∧
        (encPolicyReply encP polRes).length ≤ polMax)
    (htick : 2 * qBound + 2 * polMax + 2 ≤ ticketMax)
    (hmax : 2 * pStep + 8 * ticketMax + 40 ≤ maxOut)
    (hinv : DraftBridgeInv encP pStep ticketMax pst₀ k st)
    (hres : res ∈ OracleComp.support
      (agreeIssueBranchHandler (Operation := Operation) policy n ck ctx hint st)) :
    DraftBridgeInv encP pStep ticketMax pst₀ (k + 1) res.2 ∧
      (encIssuerState encP res.2).length ≤ (encIssuerState encP st).length + maxOut := by
  supp_cases hres [agreeIssueBranchHandler, OracleComp.support] with ⟨polRes, hpolS, rfl⟩
  obtain ⟨hgrow, hout⟩ := hpol polRes ((ProbOracleComp.support_sample _).subset hpolS)
  rcases polRes with ⟨_ | amt, pst'⟩
  · refine ⟨⟨by dsimp only at hgrow ⊢; rw [Nat.succ_mul]; have := hinv.1; omega, hinv.2⟩, by
      dsimp only at hgrow ⊢; enc_len [encIssuerState_apply]⟩
  · dsimp only at hgrow hout
    have htick' : (encAgreedTicket ⟨ctx, amt⟩).length ≤ ticketMax := by
      enc_len [encAgreedTicket_apply, encPolicyReply] at hx hout htick ⊢
    have := length_encList_append_singleton encAgreedTicket st.pending ⟨ctx, amt⟩
    exact ⟨⟨by dsimp only; rw [Nat.succ_mul]; have := hinv.1; omega,
      fun t ht => (List.mem_append.1 ht).elim (hinv.2 t)
        fun h => List.mem_singleton.1 h ▸ htick'⟩,
      by dsimp only; enc_len [encIssuerState_apply]⟩

/-- `issueBranchHandler` preserves `DraftBridgeInv` and adds at most `maxOut` encoded bits when
the issue request and pending tickets satisfy the step bounds. -/
theorem issueBranchHandler_step_inv {Operation PolicyState : Type}
    {encP : PolicyState ↪ List Bool} {op : Operation} {sigBound : ℕ → ℕ → ℕ}
    {com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool}
    {tag : List Bool → ℕ → List Bool} {bound : ℕ → ℕ} {n : ℕ} {ck : List Bool}
    {ireq : DraftIssueRequest (List Bool) (List Bool) (List Bool)}
    {pst₀ : PolicyState} {k : ℕ} {st : BridgeState PolicyState}
    {qBound pStep ticketMax maxOut : ℕ} {res : List Bool × BridgeState PolicyState}
    (hx : (encDraftIssueRequest ireq).length ≤ qBound)
    (hmax : 8 * ticketMax + 8 * qBound + 40 ≤ maxOut)
    (hinv : DraftBridgeInv encP pStep ticketMax pst₀ k st)
    (hres : res ∈ OracleComp.support
      (issueBranchHandler op sigBound com tag bound n ck ireq st)) :
    DraftBridgeInv encP pStep ticketMax pst₀ (k + 1) res.2 ∧
      (encIssuerState encP res.2).length ≤ (encIssuerState encP st).length + maxOut := by
  cases hacc : acceptDraftIssue (com n ck) (bound n) ireq st with
  | none =>
    supp_cases hres [issueBranchHandler, hacc, OracleComp.support]
    exact hinv.keep
  | some creq =>
    simp only [issueBranchHandler, hacc] at hres
    rcases mem_support_certifyWordQuery hres with rfl | ⟨sig, rfl⟩
    · exact hinv.keep
    · obtain ⟨agreed, hagMem, rfl⟩ := exists_of_acceptDraftIssue_eq_some hacc
      have htickA := hinv.2 agreed hagMem
      have := length_encList_append_singleton Conservation.encWordRequest st.accepted
        (.issue ⟨agreed.ctx, agreed.amount, ireq.commitment, ireq.nullifier, ireq.opening⟩)
      exact ⟨⟨hinv.1.trans (by rw [Nat.succ_mul]; omega), hinv.2⟩, by
        dsimp only
        enc_len [encIssuerState_apply, Conservation.encRequestLog, Conservation.encWordRequest,
          Conservation.encRequestSum, Conservation.requestEquiv, Function.Embedding.trans_apply,
          Equiv.coe_toEmbedding, Equiv.coe_fn_mk, Conservation.encIssueRequest_apply,
          encAgreedTicket_apply, encDraftIssueRequest_apply] at htickA hx this ⊢⟩

/-- `spendRefundTailHandler` preserves `DraftBridgeInv` and adds at most `maxOut` encoded bits
when query inputs and `chooseRefund` outcomes fit within the step bounds. -/
theorem spendRefundTailHandler_step_inv {Operation PolicyState : Type}
    {encP : PolicyState ↪ List Bool} {op : Operation} {sigBound : ℕ → ℕ → ℕ}
    {tag : List Bool → ℕ → List Bool} {policy : WordIssuerPolicy PolicyState encP}
    {bound : ℕ → ℕ} {n : ℕ} {ck : List Bool}
    {sreq : DraftSpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {pst₀ : PolicyState} {k : ℕ} {st : BridgeState PolicyState}
    {qBound pStep polMax ticketMax maxOut : ℕ} {res : List Bool × BridgeState PolicyState}
    (hx : (encDraftSpendRequest sreq).length ≤ qBound)
    (hpol : ∀ polRes ∈ (ProbComp.eval (((policy.policy n ck).chooseRefund sreq.ctx sreq.nullifier
        sreq.debit sreq.changeCommitment).run st.policyState)).support,
      (encP polRes.2).length ≤ (encP st.policyState).length + pStep ∧
        (encPolicyReply encP polRes).length ≤ polMax)
    (hmax : 2 * pStep + 8 * qBound + 4 * polMax + 40 ≤ maxOut)
    (hinv : DraftBridgeInv encP pStep ticketMax pst₀ k st)
    (hres : res ∈ OracleComp.support
      (spendRefundTailHandler op sigBound tag policy bound n ck sreq st)) :
    DraftBridgeInv encP pStep ticketMax pst₀ (k + 1) res.2 ∧
      (encIssuerState encP res.2).length ≤ (encIssuerState encP st).length + maxOut := by
  supp_cases hres [spendRefundTailHandler, OracleComp.support] with ⟨polRes, hpolS, hres⟩
  obtain ⟨hgrow, hout⟩ := hpol polRes ((ProbOracleComp.support_sample _).subset hpolS)
  rcases polRes with ⟨_ | refund, pst'⟩
  · supp_cases hres [OracleComp.support]
    exact ⟨⟨by dsimp only at hgrow ⊢; rw [Nat.succ_mul]; have := hinv.1; omega, hinv.2⟩, by
      dsimp only at hgrow ⊢; enc_len [encIssuerState_apply]⟩
  · dsimp only at hgrow hout hres
    have hkeep' : DraftBridgeInv encP pStep ticketMax pst₀ (k + 1)
          { st with policyState := pst' } ∧
        (encIssuerState encP { st with policyState := pst' }).length ≤
          (encIssuerState encP st).length + maxOut :=
      ⟨⟨by dsimp only; rw [Nat.succ_mul]; have := hinv.1; omega, hinv.2⟩, by
        enc_len [encIssuerState_apply]⟩
    split_ifs at hres with hlt
    · rcases mem_support_certifyWordQuery hres with rfl | ⟨sig, rfl⟩
      · exact hkeep'
      · have := length_encList_append_singleton Conservation.encWordRequest st.accepted
          (.spend (sreq.toSpendRequest refund))
        exact ⟨hkeep'.1, by
          dsimp only
          enc_len [encIssuerState_apply, encPolicyReply, Conservation.encRequestLog,
            Conservation.encWordRequest, Conservation.encRequestSum, Conservation.requestEquiv,
            Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk,
            Conservation.encSpendRequest_apply, DraftSpendRequest.toSpendRequest,
            encDraftSpendRequest_apply] at hx hout this ⊢⟩
    · supp_cases hres [OracleComp.support]
      exact hkeep'

private theorem policyCall_step_bounds {PolicyState X : Type}
    {encP : PolicyState ↪ List Bool} {policyGrowth : ℕ → List Bool → ℕ}
    {gC gD C D n : ℕ} {ck : List Bool} {x : X} (encX : X ↪ List Bool)
    {stPst : PolicyState} {polRes : Option ℕ × PolicyState}
    {callerLen ckBound qBound pstBound : ℕ}
    (hcaller : 2 * n + 1 ≤ callerLen) (hck : ck.length ≤ ckBound)
    (hx : (encX x).length ≤ qBound) (hpst : (encP stPst).length ≤ pstBound)
    (hpg : ∀ p, policyGrowth p.1 p.2 ≤ gC * ((encParamInput p).length + 1) ^ gD)
    (hgrow : (encP polRes.2).length ≤ (encP stPst).length + policyGrowth n (encX x))
    (hout : (encPolicyReply encP polRes).length ≤ C * ((encProd encParamInput
      (encProd encX encP) ((n, ck), x, stPst)).length + 1) ^ D) :
    (encP polRes.2).length ≤ (encP stPst).length +
        gC * (2 * callerLen + 2 * qBound + 2) ^ gD ∧
      (encPolicyReply encP polRes).length ≤
        C * (2 * callerLen + 2 * ckBound + 2 * qBound + 2 * pstBound + 10) ^ D := by
  refine ⟨hgrow.trans (Nat.add_le_add_left ((hpg (n, encX x)).trans ?_) _), hout.trans ?_⟩
  · gcongr gC * ?_ ^ gD
    enc_len
  · gcongr C * ?_ ^ D
    enc_len

/-- Shared query-bounded PPT interpreter theorem for draft-issuer bridge handlers over arbitrary
finite input oracle operations `Operation` and output oracle operations `External`. Computes the
query budget, policy growth, and reply bounds once from `hA` and `hpolicy`, reducing concrete
bridge certificates to one per-branch invariant check. -/
theorem isOraclePPT_runDraftBridgeHandler {Operation External PolicyState : Type}
    [DecidableEq Operation] [DecidableEq External] [FinEnum Operation]
    {encP : PolicyState ↪ List Bool}
    {policy : WordIssuerPolicy PolicyState encP} {policyGrowth : ℕ → List Bool → ℕ}
    (hpolicy : policy.IsPPT policyGrowth)
    {A : ℕ → List Bool → WordOracleComp Operation (List Bool)} (hA : IsOraclePPT encBits A)
    (handler : ℕ → List Bool → Operation × List Bool → BridgeState PolicyState →
      WordOracleComp External (List Bool × BridgeState PolicyState))
    (hhandler : IsOraclePPTOn
      (encHandlerCall encParamInput (encFinEnum Operation) (encIssuerState encP))
      (encProd encBits (encIssuerState encP))
      (fun ⟨caller, req, st⟩ => handler caller.1 caller.2 req st))
    (hstep : ∀ (n : ℕ) (keys : List Bool) (pst₀ : PolicyState) (k : ℕ)
        (req : Operation × List Bool) (st : BridgeState PolicyState)
        {qBound pStep polMax ticketMax maxOut : ℕ}
        {res : List Bool × BridgeState PolicyState},
      (encDraftQuery (draftQueryDecoder.decode req.2)).length ≤ qBound →
      (∀ ctx hint polRes, (encProd encBits encBits (ctx, hint)).length ≤ qBound →
        polRes ∈ (ProbComp.eval (((policy.policy n
          (wordPairDecoder.decode keys).2).agreeIssue ctx hint).run st.policyState)).support →
        (encP polRes.2).length ≤ (encP st.policyState).length + pStep ∧
          (encPolicyReply encP polRes).length ≤ polMax) →
      (∀ sreq polRes, (encDraftSpendRequest sreq).length ≤ qBound →
        polRes ∈ (ProbComp.eval (((policy.policy n
          (wordPairDecoder.decode keys).2).chooseRefund sreq.ctx sreq.nullifier sreq.debit
            sreq.changeCommitment).run st.policyState)).support →
        (encP polRes.2).length ≤ (encP st.policyState).length + pStep ∧
          (encPolicyReply encP polRes).length ≤ polMax) →
      2 * qBound + 2 * polMax + 2 ≤ ticketMax →
      2 * pStep + 8 * ticketMax + 8 * qBound + 4 * polMax + 40 ≤ maxOut →
      DraftBridgeInv encP pStep ticketMax pst₀ k st →
      res ∈ OracleComp.support (handler n keys req st) →
      DraftBridgeInv encP pStep ticketMax pst₀ (k + 1) res.2 ∧
        (encIssuerState encP res.2).length ≤ (encIssuerState encP st).length + maxOut) :
    IsOraclePPTOn (encProd encParamInput encP) (encProd encBits (encIssuerState encP))
      (fun ⟨⟨n, keys⟩, pst₀⟩ => (OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (handler n keys))
        (A n keys)).run ⟨pst₀, [], [], []⟩) := by
  let encCaller : BridgeCaller PolicyState ↪ List Bool := encProd encParamInput encP
  obtain ⟨qC, qD, hqb⟩ := hA.query_bounds
  obtain ⟨pc, pd, hkeysBound⟩ := wordPairDecoder.computableInPolyTime.polyBounded_length.exists_le
  obtain ⟨dc, dd, hdecBound⟩ := draftQueryDecoder.computableInPolyTime.polyBounded_length.exists_le
  obtain ⟨gC, gD, hpgBound⟩ := hpolicy.policyGrowth_polyBounded.exists_le
  obtain ⟨aC, aD, hagreeLen⟩ := hpolicy.agreeIssue.length_le
  obtain ⟨rC, rD, hrefundLen⟩ := hpolicy.chooseRefund.length_le
  let Q (a : BridgeCaller PolicyState) : ℕ := qC * (a.1.1 + a.1.2.length + 2) ^ qD
  let qDecBound (a : BridgeCaller PolicyState) : ℕ := dc * (Q a + 1) ^ dd
  let pStep (a : BridgeCaller PolicyState) : ℕ :=
    gC * (2 * (encCaller a).length + 2 * qDecBound a + 2) ^ gD
  let polIn (a : BridgeCaller PolicyState) : ℕ :=
    2 * (encCaller a).length + 2 * (pc * ((encCaller a).length + 1) ^ pd) +
      2 * qDecBound a + 2 * ((encCaller a).length + Q a * pStep a) + 10
  let polMax (a : BridgeCaller PolicyState) : ℕ := aC * polIn a ^ aD + rC * polIn a ^ rD
  let ticketMax (a : BridgeCaller PolicyState) : ℕ := 2 * qDecBound a + 2 * polMax a + 2
  let maxOut (a : BridgeCaller PolicyState) : ℕ :=
    2 * pStep a + 8 * ticketMax a + 8 * qDecBound a + 4 * polMax a + 40
  refine IsOraclePPTOn.of_eq (hA.on.run_interpret_preprocess_open_of_budget (input := encCaller)
    (operationEncoding := encFinEnum Operation) (stateEncoding := encIssuerState encP)
    (handler := fun a => handler a.1.1 a.1.2)
    (prepare := fun a => a.1) (initial := fun a => ⟨a.2, [], [], []⟩) (budget := Q)
    (growth := maxOut) (.fst _ _) (by have _ := hhandler; realize_ppt) (by realize_ppt)
    (by dsimp only [Q, encCaller, encParamInput]; fun_prop)
    (fun a => (hqb a.1.1 a.1.2).1) (fun a => (hqb a.1.1 a.1.2).2)
    (fun a k st => DraftBridgeInv encP (pStep a) (ticketMax a) a.2 k st)
    (fun a => ⟨by simp, fun _ h => by cases h⟩) (by growth_poly) ?_)
    fun ⟨⟨n, keys⟩, pst₀⟩ => rfl
  intro a k req st hk hreq hinv res hres
  have hcaller : (encCaller a).length =
      2 * (2 * a.1.1 + 1 + a.1.2.length) + 1 + (encP a.2).length := by
    dsimp only [encCaller, encParamInput]
    enc_len
  have hckLen : (wordPairDecoder.decode a.1.2).2.length ≤ pc * ((encCaller a).length + 1) ^ pd :=
    le_trans (by dsimp only [encWordPair]; enc_len)
      ((hkeysBound a.1.2).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (by simp only [encBits_apply]; omega) _)))
  have hqdec : (encDraftQuery (draftQueryDecoder.decode req.2)).length ≤ qDecBound a :=
    (hdecBound req.2).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by simp only [encBits_apply]; omega) _))
  have hpstMax : (encP st.policyState).length ≤ (encCaller a).length + Q a * pStep a :=
    hinv.1.trans (Nat.add_le_add
      (by omega) (Nat.mul_le_mul_right (pStep a) hk.le))
  refine hstep a.1.1 a.1.2 a.2 k req st hqdec
    (fun ctx hint polRes hctx hpol =>
      have hs := policyCall_step_bounds _ (by omega) hckLen hctx hpstMax hpgBound
        (hpolicy.agreeIssue_state_le _ _ ctx hint _ polRes hpol) (hagreeLen _ polRes hpol)
      ⟨hs.1, hs.2.trans (Nat.le_add_right _ _)⟩)
    (fun sreq polRes hsreq hpol =>
      have hs := policyCall_step_bounds _ (by omega) hckLen
        (by enc_len [encDraftSpendRequest_apply] at hsreq ⊢) hpstMax hpgBound
        (hpolicy.chooseRefund_state_le _ _ _ _ _ _ _ polRes hpol) (hrefundLen _ polRes hpol)
      ⟨hs.1, hs.2.trans (Nat.le_add_left _ _)⟩)
    (by dsimp only [ticketMax, polMax, polIn]; omega) le_rfl hinv hres

/-- `bridgeAdversaryWord` is uniform strict oracle PPT whenever `sigBound`, `com`, `tag`,
`policy`, `bound`, and `A` are efficient. -/
theorem isOraclePPT_bridgeAdversaryWord {PolicyState : Type}
    {encP : PolicyState ↪ List Bool}
    {sigBound : ℕ → ℕ → ℕ}
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      encNatPair encUnary)
    {com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool}
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × Conservation.ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      Conservation.encComArgs encBits)
    {tag : List Bool → ℕ → List Bool}
    (htag : ComputableInPolyTime (fun p : List Bool × ℕ => tag p.1 p.2)
      Conservation.encTagPair encBits)
    (S : WordSignatureScheme)
    {policy : WordIssuerPolicy PolicyState encP} {policyGrowth : ℕ → List Bool → ℕ}
    (hpolicy : policy.IsPPT policyGrowth)
    {bound : ℕ → ℕ} (hbound : ComputableInPolyTime bound encUnary encNat)
    {A : WordDraftAdversary} (hA : IsOraclePPT encBits A) :
    IsOraclePPT encBits (bridgeAdversaryWord sigBound com tag S policy bound A) := by
  suffices hrun : IsOraclePPTOn (encProd encParamInput encP) (encProd encBits (encIssuerState encP))
      (fun ⟨⟨n, keys⟩, pst₀⟩ => (OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (bridgeHandlerWord sigBound com tag S policy bound n keys))
        (A n keys)).run ⟨pst₀, [], [], []⟩) by
    have _ := hpolicy.init
    rw [IsOraclePPT]
    realize_ppt [bridgeAdversaryWord]
  refine isOraclePPT_runDraftBridgeHandler hpolicy hA
    (bridgeHandlerWord sigBound com tag S policy bound)
    (isOraclePPTOn_bridgeHandlerWord sigBound com tag S policy bound hsigBound hcom htag
      hpolicy hbound)
    fun n keys pst₀ k req st {qBound pStep polMax ticketMax maxOut res}
      hqdec hagree hrefund htick hmax hinv hres => ?_
  dsimp only [bridgeHandlerWord] at hres
  cases hq : draftQueryDecoder.decode req.2 <;>
    simp only [hq, encDraftQuery, draftQueryEquiv, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding, Equiv.coe_fn_mk, encSum_inl, encSum_inr, List.length_cons] at hqdec
  case agreeIssue ctx hint =>
    simp only [hq] at hres
    exact agreeIssueBranchHandler_step_inv (qBound := qBound) (by omega)
      (hagree _ _ · (by omega)) htick (by omega) hinv hres
  case issue ireq =>
    simp only [hq] at hres
    exact issueBranchHandler_step_inv (qBound := qBound) (by omega) (by omega) hinv hres
  case spend sreq =>
    simp only [hq, spendBranchHandler] at hres
    have hs : (encDraftSpendRequest sreq).length ≤ qBound := by omega
    split_ifs at hres with hpre
    · exact spendRefundTailHandler_step_inv (qBound := qBound) hs (hrefund _ · hs)
        (by omega) hinv hres
    · supp_cases hres [OracleComp.support]
      exact hinv.keep

/-! ### Exact PMF law equalities and asymptotic word-level conservation theorem -/

/-- Exact simulation equality at bit-string word instances: running `Conservation`'s extracted
conservation experiment on `(bridgeAdversaryWord ... A).toTyped n ck` produces the exact same
Boolean law as running it on `IssuerBridge.bridgeAdversary ... (A.toTyped n ck)`, covering the
certified word program's single unforgeability/binding world whenever `sigBound` bounds `S.sign`
outputs. -/
theorem eval_bridgeAdversaryWord_eq
    (sigBound : ℕ → ℕ → ℕ)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (tag : List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (hsigBound : ∀ n keys, keys ∈ (ProbComp.eval (S.keyGen n)).support →
      ∀ msg sig, sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support →
        sig.length ≤ sigBound n msg.length)
    {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (A : WordDraftAdversary) (n : ℕ) (ck : List Bool) :
    ProbComp.eval (Conservation.extractedConservationExperiment (com n ck) Prod.mk
      (Conservation.pairScheme S tag n)
      ((bridgeAdversaryWord sigBound com tag S policy bound A).toTyped n ck)) =
      ProbComp.eval (Conservation.extractedConservationExperiment (com n ck) Prod.mk
        (Conservation.pairScheme S tag n)
        (bridgeAdversary (com n ck) Prod.mk (Conservation.pairScheme S tag n)
          (policy.policy n ck) (bound n) (A.toTyped n ck))) := by
  rw [← eval_extractedDraftConservationExperiment_eq (com n ck) Prod.mk
    (Conservation.pairScheme S tag n) (policy.policy n ck) (bound n) (A.toTyped n ck)]
  simp only [Conservation.extractedConservationExperiment, Conservation.runExtractedConservation,
    extractedDraftConservationExperiment, runExtractedDraftConservation,
    Conservation.WordExtractedAdversary.toTyped, WordDraftAdversary.toTyped, bridgeAdversaryWord,
    ProbOracleComp.runLogWith, ProbOracleComp.eval_runState, wordPairDecoder.decode_enc,
    runWith_norm, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys =>
    PMF.bind_congr_on_support _ _ _ fun pst₀ _ => ?_
  let St := BridgeState PolicyState
  let Log := List (WordReq × Option (List Bool))
  let wordExtLogOracle (req : Unit × List Bool) (log : Log) : PMF (List Bool × Log) :=
    (ProbComp.eval (ProbOracleComp.logOracle
      (Conservation.extractedIssuerOracle (com n ck) Prod.mk (Conservation.pairScheme S tag n)
        (pk, sk)) (Conservation.wordRequestDecoder.decode req.2) log)).map
      (Prod.map (encSilentOption encBits) id)
  let joint : Unit × List Bool → StateT (St × Log) PMF (List Bool) := fun q state =>
    (ProbOracleComp.runWith wordExtLogOracle
      (bridgeHandlerWord sigBound com tag S policy bound n (encWordPair (pk, ck)) q state.1)
      state.2).map fun ((a, b), c) => (a, b, c)
  let draftOracle : Unit × List Bool → StateT St PMF (List Bool) := fun req st =>
    let q := draftQueryDecoder.decode req.2
    (ProbComp.eval ((draftIssuerOracle (com n ck) Prod.mk (Conservation.pairScheme S tag n)
      (policy.policy n ck) (bound n) (pk, sk) q).run st)).map (Prod.map (encDraftReplyFor q) id)
  have hcertify {noneReply : List Bool} (creq : WordReq) (rejSt : St)
      (commit : List Bool → List Bool × St) (log : Log)
      (hreq : Conservation.acceptRequest (com n ck) Prod.mk (Conservation.pairScheme S tag n) pk
        (log.map Prod.fst) creq = true)
      (hrej : log.map Prod.fst = rejSt.accepted)
      (hacc : ∀ σ, (commit σ).2.accepted = rejSt.accepted ++ [creq]) :
      (ProbOracleComp.runWith wordExtLogOracle
        (certifyWordQuery () sigBound n (tag (creq.signedMessage Prod.mk).1
          (creq.signedMessage Prod.mk).2) creq noneReply rejSt commit) log).map
          (fun ((a, st'), log') => (a, st', log'.map Prod.fst)) =
      (ProbComp.eval (S.sign sk (tag (creq.signedMessage Prod.mk).1
          (creq.signedMessage Prod.mk).2))).map fun sig =>
        ((commit sig).1, (commit sig).2, (commit sig).2.accepted) := by
    simp only [certifyWordQuery, wordExtLogOracle, ProbOracleComp.logOracle,
      Conservation.extractedIssuerOracle, runWith_norm, pmf_norm]
    rw [Conservation.wordRequestDecoder.decode_enc, hreq]
    simp only [↓reduceIte, Conservation.pairScheme, pmf_norm, PMF.map]
    refine PMF.bind_congr_on_support _ _ _ fun sig hsig => ?_
    rw [Nat.add_comm 1, list_take_succ_encSilentOption (fun x h => by
      obtain rfl := Option.some.inj h
      simpa [encBits_apply] using hsigBound n (pk, sk) hkeys _ sig hsig),
      (Decoder.option Decoder.bits).decode_enc]
    simp only [hacc, hrej, List.map_append, List.map_cons, List.map_nil]
  have hsim := ProbOracleComp.runWith_map_state_extra_of_redundant joint draftOracle Prod.fst
    (fun p => p.2.map Prod.fst) IssuerState.accepted (fun q ⟨st, log⟩ hstate => ?_)
    (A n (encWordPair (pk, ck))) (⟨pst₀, [], [], []⟩, []) rfl
  · simpa only [joint, draftOracle, wordExtLogOracle, StateT.run,
      Conservation.extractedConservationAccept, extractedDraftConservationAccept, PMF.map,
      PMF.bind_bind, PMF.pure_bind, List.map_map, Function.comp_def] using
      congrArg (PMF.map fun p =>
        Conservation.extractedConservationAccept ⟨pk, p.1, p.2.2.map (·, none)⟩) hsim
  · dsimp only [joint, draftOracle] at hstate ⊢
    simp only [PMF.map_comp, Function.comp_def, Prod.map, id_eq, bridgeHandlerWord,
      wordPairDecoder.decode_enc]
    cases draftQueryDecoder.decode q.2 with
    | agreeIssue ctx hint =>
      dsimp only [agreeIssueBranchHandler]
      rw [run_draftIssuerOracle_agreeIssue]
      simp only [encDraftReplyFor, runWith_norm, pmf_norm, PMF.map]
      congr 1 with ⟨_ | amt, pst'⟩ : 1 <;> simp [hstate]
    | issue ireq =>
      dsimp only [issueBranchHandler]
      rw [run_draftIssuerOracle_issue]
      cases hacc : acceptDraftIssue (com n ck) (bound n) ireq st with
      | none => simp only [encDraftReplyFor, runWith_norm, pmf_norm, hstate]
      | some creq =>
        obtain ⟨agreed, -, rfl⟩ := exists_of_acceptDraftIssue_eq_some hacc
        simpa only [encDraftReplyFor, Conservation.pairScheme, Conservation.Request.signedMessage,
          runWith_norm, pmf_norm, PMF.map] using hcertify _ st _ log
            (hstate.symm ▸ acceptRequest_of_acceptDraftIssue hacc) hstate fun _ => rfl
    | spend sreq =>
      dsimp only [spendBranchHandler, spendRefundTailHandler]
      rw [run_draftIssuerOracle_spend]
      dsimp only [draftReply]
      split_ifs with hpre
      · simp only [runWith_norm, pmf_norm]
        congr 1 with ⟨_ | refund, pst'⟩ : 1
        · simp only [encDraftReplyFor, runWith_norm, pmf_norm, hstate]
        · dsimp only
          split_ifs with hlt
          · simpa only [encDraftReplyFor, Conservation.pairScheme,
              Conservation.Request.signedMessage, DraftSpendRequest.toSpendRequest,
              runWith_norm, pmf_norm, PMF.map] using
              hcertify (.spend (sreq.toSpendRequest refund)) { st with policyState := pst' } _ log
                (hstate.symm ▸ acceptRequest_of_acceptDraftSpendPre hpre refund) hstate fun _ => rfl
          · simp only [encDraftReplyFor, runWith_norm, pmf_norm, hstate]
      · simp only [encDraftReplyFor, runWith_norm, pmf_norm, hstate]

/-- Word-level extracted draft-style VOLE-ACT credit-conservation game: sample `ck ← sampleList n`
and execute `extractedDraftConservationExperiment` with `wordNoteCom H n ck`,
`pairScheme S wordTag n`, `policy.policy n ck`, `bound n`, and `A.toTyped n ck`. -/
@[expose] noncomputable def extractedDraftConservationWordGame (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool)
    {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (A : WordDraftAdversary) (n : ℕ) : ProbComp Bool := do
  let ck ← BitString.sampleList n
  extractedDraftConservationExperiment (Conservation.wordNoteCom H n ck) Prod.mk
    (Conservation.pairScheme S Conservation.wordTag n) (policy.policy n ck) (bound n)
    (A.toTyped n ck)

/-- Exact `PMF` law equality equating `extractedDraftConservationWordGame` with
`Conservation.extractedConservationWordGame` running `bridgeAdversaryWord`. -/
theorem eval_extractedDraftConservationWordGame_eq
    (sigBound : ℕ → ℕ → ℕ) (S : WordSignatureScheme)
    (hsigBound : ∀ n keys, keys ∈ (ProbComp.eval (S.keyGen n)).support →
      ∀ msg sig, sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support →
        sig.length ≤ sigBound n msg.length)
    (H : List Bool → List Bool → List Bool)
    {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (A : WordDraftAdversary) (n : ℕ) :
    ProbComp.eval (extractedDraftConservationWordGame S H policy bound A n) =
      ProbComp.eval (Conservation.extractedConservationWordGame S H
        (bridgeAdversaryWord sigBound (Conservation.wordNoteCom H) Conservation.wordTag S policy
          bound A) n) := by
  simp only [extractedDraftConservationWordGame, Conservation.extractedConservationWordGame,
    ProbComp.eval_bind]
  refine PMF.bind_congr_on_support _ _ _ fun ck _ => ?_
  rw [eval_extractedDraftConservationExperiment_eq]
  exact (eval_bridgeAdversaryWord_eq sigBound (Conservation.wordNoteCom H) Conservation.wordTag S
    hsigBound policy bound A n ck).symm

/-- Word-level draft-issuer credit conservation in `extractedDraftConservationWordGame`, proved
directly from `S.EUFCMA`, `CollisionResistant H`, and the uniform strict PPT certificates for
`H`, `policy`, `bound`, and `A`, introducing no new hardness assumptions. -/
theorem negligible_extractedDraftConservationWordGame
    (S : WordSignatureScheme) (hS : S.EUFCMA)
    (H : List Bool → List Bool → List Bool)
    (hHPoly : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hH : CollisionResistant H)
    {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (policy : WordIssuerPolicy PolicyState encP) {policyGrowth : ℕ → List Bool → ℕ}
    (hpolicy : policy.IsPPT policyGrowth)
    (bound : ℕ → ℕ) (hbound : ComputableInPolyTime bound encUnary encNat)
    (A : WordDraftAdversary) (hA : IsOraclePPT encBits A) :
    Negligible (fun n => Game.succProbability
      (ProbComp.eval (extractedDraftConservationWordGame S H policy bound A n))) := by
  obtain ⟨sigBound, hsigPoly, hsigBound⟩ := S.toSignatureScheme.exists_sign_length_bound
  simp only [WordSignatureScheme.toSignatureScheme_keyGen,
    WordSignatureScheme.toSignatureScheme_sign] at hsigBound
  have hcert := isOraclePPT_bridgeAdversaryWord (hsigBound := hsigPoly)
    (hcom := Conservation.computableInPolyTime_wordNoteCom hHPoly)
    (htag := Conservation.computableInPolyTime_wordTag) S hpolicy hbound hA
  simpa only [Game.succProbability,
    eval_extractedDraftConservationWordGame_eq sigBound S hsigBound H policy bound A] using
    Conservation.negligible_extractedConservationWordGame S hS H hHPoly hH
      (bridgeAdversaryWord sigBound (Conservation.wordNoteCom H) Conservation.wordTag S policy
        bound A) hcert

end Cslib.Crypto.AnonymousToken.IssuerBridge
