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
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Redundant
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.OptionMatch
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.SuppCases

/-!
# Polynomial-time draft-issuer bridge reduction witnesses for VOLE-ACT

This module certifies the stateful draft-issuer simulation reduction
`Cslib.Crypto.AnonymousToken.IssuerBridge.bridgeAdversary`
(`CslibFrontier/Crypto/Protocols/AnonymousToken/IssuerBridge.lean`) in the uniform strict
oracle-PPT word calculus, closing the reduction-witness gap of `bridgeAdversary` (part of #7068)
without introducing any new hardness assumptions:

* `Cslib.Crypto.AnonymousToken.IssuerBridge.WordDraftAdversary`,
  `Cslib.Crypto.AnonymousToken.IssuerBridge.WordIssuerPolicy`, and
  `Cslib.Crypto.AnonymousToken.IssuerBridge.WordIssuerPolicy.IsPPT`: word-level draft-style
  extracted adversaries and stateful probabilistic policies with additive per-call state-growth
  bounds.
* `Cslib.Crypto.AnonymousToken.IssuerBridge.bridgeAdversaryWord` and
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

/-- Encode each dependent `draftReply` variant as an encoded option word. -/
@[expose] def encDraftReplyFor :
    (q : DraftQuery (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) →
      draftReply (List Bool) q → List Bool
  | .agreeIssue _ _, r => encOption encIssueAgreement r
  | .issue _, r => encOption encBits r
  | .spend _, r => encOption encSpendReply r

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
    (encProd (encOption encNat) encP)
    (fun ⟨⟨n, ck⟩, ⟨ctx, hint⟩, pst⟩ => ((W.policy n ck).agreeIssue ctx hint).run pst)
  /-- Spend-refund choice is uniform strict PPT in `(n, ck, ctx, nf, debit, cc, pst)`. -/
  chooseRefund : IsPPTOn
    (encProd encParamInput
      (encProd (encProd encBits (encProd encBits (encProd encNat encBits))) encP))
    (encProd (encOption encNat) encP)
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

private abbrev BridgeState (PolicyState : Type) :=
  IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState

private abbrev WordReq :=
  Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)

/-- Query the external `Conservation` word oracle on `creq` with `1 + sigBound n tgt.length`
reply-prefix truncation, returning `(noneReply, rejSt)` on `none` and `commit sig` on `some sig`.
-/
private def certifyWordQuery {PolicyState : Type}
    (sigBound : ℕ → ℕ → ℕ) (n : ℕ) (tgt : List Bool) (creq : WordReq)
    (noneReply : List Bool) (rejSt : BridgeState PolicyState)
    (commit : List Bool → List Bool × BridgeState PolicyState) :
    WordOracleComp Unit (List Bool × BridgeState PolicyState) :=
  (fun raw =>
    match (Decoder.option Decoder.bits).decode raw with
    | none => (noneReply, rejSt)
    | some sig => commit sig) <$>
    (List.take (1 + sigBound n tgt.length) <$>
      ProbOracleComp.query ((), Conservation.encWordRequest creq))

private def issueBranchHandler {PolicyState : Type}
    (sigBound : ℕ → ℕ → ℕ)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (tag : List Bool → ℕ → List Bool)
    (bound : ℕ → ℕ) (n : ℕ) (ck : List Bool)
    (ireq : DraftIssueRequest (List Bool) (List Bool) (List Bool))
    (st : BridgeState PolicyState) :
    WordOracleComp Unit (List Bool × BridgeState PolicyState) :=
  match acceptDraftIssue (com n ck) (bound n) ireq st with
  | none => pure (encOption encBits none, st)
  | some creq =>
      certifyWordQuery sigBound n (tag ireq.commitment 0) creq (encOption encBits none) st
        fun sig =>
        (encOption encBits (some sig),
          { st with consumed := ireq.ticket :: st.consumed, accepted := st.accepted ++ [creq] })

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
  then do
    let res ← ProbOracleComp.sample
      (((policy.policy n ck).chooseRefund sreq.ctx sreq.nullifier sreq.debit
        sreq.changeCommitment).run st.policyState)
    let st' := { st with policyState := res.2 }
    match res.1 with
    | none => pure (encOption encSpendReply none, st')
    | some refund =>
        if refund < bound n then
          let creq : WordReq := .spend (sreq.toSpendRequest refund)
          certifyWordQuery sigBound n (tag sreq.changeCommitment refund) creq
            (encOption encSpendReply none) st' fun sig =>
              (encOption encSpendReply (some ⟨refund, sig⟩),
                { st' with accepted := st'.accepted ++ [creq] })
        else
          pure (encOption encSpendReply none, st')
  else
    pure (encOption encSpendReply none, st)

/-- Stateful handler for `bridgeAdversaryWord`: executes policy state, ticket checks, `(V4)`
`< bound n` checks, and forwards accepted `.issue` / `.spend` requests to the external
`Conservation` word oracle with `1 + sigBound n tgt.length` prefix truncation. -/
def bridgeHandlerWord {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (sigBound : ℕ → ℕ → ℕ)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (tag : List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (n : ℕ) (keys : List Bool) (req : Unit × List Bool)
    (st : IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState) :
    WordOracleComp Unit
      (List Bool ×
        IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState) :=
  let (spk, ck) := wordPairDecoder.decode keys
  match draftQueryDecoder.decode req.2 with
  | .agreeIssue ctx hint =>
      (fun res =>
        match res.1 with
        | none => (encOption encIssueAgreement none, { st with policyState := res.2 })
        | some amt =>
            (encOption encIssueAgreement (some ⟨st.pending.length, amt⟩),
              { st with policyState := res.2, pending := st.pending ++ [⟨ctx, amt⟩] }))
        <$> ProbOracleComp.sample (((policy.policy n ck).agreeIssue ctx hint).run st.policyState)
  | .issue ireq => issueBranchHandler sigBound com tag bound n ck ireq st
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

private abbrev BridgeCaller (PolicyState : Type) := (ℕ × List Bool) × PolicyState

/-- Arguments `(((n, ck), st), ireq)` of the `.issue` branch. -/
private abbrev IssueCall (PolicyState : Type) :=
  ((ℕ × List Bool) × BridgeState PolicyState) ×
    DraftIssueRequest (List Bool) (List Bool) (List Bool)

/-- Arguments `((((n, ck), spk), st), sreq)` of the `.spend` branch. -/
private abbrev SpendCall (PolicyState : Type) :=
  (((ℕ × List Bool) × List Bool) × BridgeState PolicyState) ×
    DraftSpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)

/-- Arguments `((n, keys), req, st)` of `bridgeHandlerWord`. -/
private abbrev HandlerCall (PolicyState : Type) :=
  (ℕ × List Bool) × (Unit × List Bool) × BridgeState PolicyState

private theorem computableInPolyTime_toSpendRequest :
    ComputableInPolyTime
      (fun p : DraftSpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) × ℕ =>
        p.1.toSpendRequest p.2)
      (encProd encDraftSpendRequest encNat) Conservation.encSpendRequest := by
  polytime [DraftSpendRequest.toSpendRequest]

private theorem computableInPolyTime_requestIssue :
    ComputableInPolyTime (Conservation.Request.issue (Nullifier := List Bool)
      (Context := List Bool) (Opening := List Bool) (Commitment := List Bool) (Sig := List Bool))
      Conservation.encIssueRequest Conservation.encWordRequest :=
  (ComputableInPolyTime.of_eq (f := Conservation.requestEquiv.symm)
    (encOut := Conservation.encWordRequest) fun s => by cases s <;> rfl).comp (.sumInl _ _)

private theorem computableInPolyTime_requestSpend :
    ComputableInPolyTime (Conservation.Request.spend (Nullifier := List Bool)
      (Context := List Bool) (Opening := List Bool) (Commitment := List Bool) (Sig := List Bool))
      Conservation.encSpendRequest Conservation.encWordRequest :=
  (ComputableInPolyTime.of_eq (f := Conservation.requestEquiv.symm)
    (encOut := Conservation.encWordRequest) fun s => by cases s <;> rfl).comp (.sumInr _ _)

attribute [local fun_prop] computableInPolyTime_toSpendRequest computableInPolyTime_requestIssue
  computableInPolyTime_requestSpend

/-- Branching on a computed option runs only the selected certified continuation. -/
private theorem isOraclePPTOn_optionElim {Caller α β Operation : Type} [DecidableEq Operation]
    {encIn : Caller ↪ List Bool} {encA : α ↪ List Bool} {encOut : β ↪ List Bool}
    {opt : Caller → Option α} {onNone : Caller → WordOracleComp Operation β}
    {onSome : Caller → α → WordOracleComp Operation β}
    (hopt : ComputableInPolyTime opt encIn (encOption encA))
    (hNone : IsOraclePPTOn encIn encOut onNone)
    (hSome : IsOraclePPTOn (encProd encIn encA) encOut (fun p => onSome p.1 p.2)) :
    IsOraclePPTOn encIn encOut fun a => (opt a).elim (onNone a) (onSome a) := by
  rcases isEmpty_or_nonempty α with hα | hα
  · exact hNone.congr fun a _ _ _ => by
      cases opt a with | none => rfl | some x => exact isEmptyElim x
  obtain ⟨dflt⟩ := hα
  have hgetD : ComputableInPolyTime (fun a => (opt a).getD dflt) encIn encA :=
    (ComputableInPolyTime.optionElimWithInput hopt (.const dflt) (.snd encIn encA)).of_enc_eq
      fun a => by cases opt a <;> rfl
  exact (IsOraclePPTOn.cond (condition := fun a => (opt a).isSome) (by fun_prop)
    (hSome.preprocess (ComputableInPolyTime.id'.prod hgetD)) hNone).congr fun a _ _ _ => by
      cases opt a <;> rfl

attribute [local fun_prop] isOraclePPTOn_optionElim

private theorem isOraclePPTOn_draftQueryCases {Caller β : Type}
    {encIn : Caller ↪ List Bool} {encOut : β ↪ List Bool}
    {q : Caller →
      DraftQuery (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    (hq : ComputableInPolyTime q encIn encDraftQuery)
    {onAgree : Caller → List Bool → List Bool → WordOracleComp Unit β}
    {onIssue : Caller → DraftIssueRequest (List Bool) (List Bool) (List Bool) →
      WordOracleComp Unit β}
    {onSpend : Caller →
      DraftSpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) →
      WordOracleComp Unit β}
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
  exact (isOraclePPTOn_optionElim (opt := fun a => (draftQueryEquiv (q a)).getLeft?)
    (onSome := fun a x => onAgree a x.1 x.2) (by fun_prop)
    (isOraclePPTOn_optionElim
      (opt := fun a => ((draftQueryEquiv (q a)).getRight?.getD (.inl ⟨0, [], [], []⟩)).getLeft?)
      (onSome := onIssue) (by fun_prop)
      (hSpend.preprocess (prepare := fun a => (a, (((draftQueryEquiv (q a)).getRight?.getD
        (.inl ⟨0, [], [], []⟩)).getRight?).getD ⟨[], [], 0, [], 0, [], 0, [], [], 0, []⟩))
        (by fun_prop))
      hIssue)
    hAgree).congr fun a _ _ _ => by cases q a <;> rfl

section HandlerPPT

variable {PolicyState : Type} {encP : PolicyState ↪ List Bool}
  (sigBound : ℕ → ℕ → ℕ)
  (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
  (tag : List Bool → ℕ → List Bool) (S : WordSignatureScheme)
  (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)

private theorem computableInPolyTime_acceptDraftIssue
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × Conservation.ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      Conservation.encComArgs encBits)
    (hbound : ComputableInPolyTime bound encUnary encNat) :
    ComputableInPolyTime
      (fun p : IssueCall PolicyState =>
        acceptDraftIssue (com p.1.1.1 p.1.1.2) (bound p.1.1.1) p.2 p.1.2)
      (encProd (encProd encParamInput (encIssuerState encP)) encDraftIssueRequest)
      (encOption Conservation.encWordRequest) := by
  let EIn := encProd (encProd encParamInput (encIssuerState encP)) encDraftIssueRequest
  have hlkp : ComputableInPolyTime (fun p : IssueCall PolicyState => p.1.2.pending[p.2.ticket]?)
      EIn (encOption encAgreedTicket) :=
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
  dsimp only [acceptDraftIssue]
  option_match_to_elim
  fun_prop

private theorem computableInPolyTime_acceptDraftSpendPre
    (hcom : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × Conservation.ComInput =>
        com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      Conservation.encComArgs encBits)
    (htag : ComputableInPolyTime (fun p : List Bool × ℕ => tag p.1 p.2)
      Conservation.encTagPair encBits)
    (hbound : ComputableInPolyTime bound encUnary encNat) :
    ComputableInPolyTime
      (fun p : SpendCall PolicyState =>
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

private theorem isOraclePPTOn_issueBranchHandler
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
      (fun ⟨⟨⟨n, ck⟩, st⟩, ireq⟩ => issueBranchHandler sigBound com tag bound n ck ireq st) := by
  have hacc := computableInPolyTime_acceptDraftIssue (encP := encP) com bound hcom hbound
  dsimp only [issueBranchHandler, certifyWordQuery]
  option_match_to_elim
  fun_prop

private theorem isOraclePPTOn_spendBranchHandler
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
  have hpre := computableInPolyTime_acceptDraftSpendPre (encP := encP) com tag S bound
    hcom htag hbound
  have hchoose := (IsPPTOn.isOraclePPTOn (Operation := Unit) hpolicy.chooseRefund).preprocess
    (input := encProd (encProd (encProd encParamInput encBits) (encIssuerState encP))
      encDraftSpendRequest)
    (prepare := fun p : SpendCall PolicyState =>
      ((p.1.1.1.1, p.1.1.1.2), (p.2.ctx, p.2.nullifier, p.2.debit, p.2.changeCommitment),
        p.1.2.policyState)) (by fun_prop)
  dsimp only [spendBranchHandler, certifyWordQuery]
  option_match_to_elim
  refine IsOraclePPTOn.cond hpre (IsOraclePPTOn.bind_with hchoose ?_) (by fun_prop)
  refine isOraclePPTOn_optionElim (by fun_prop) (by fun_prop) ?_
  exact IsOraclePPTOn.ite (.binary_lt' (.snd _ _) (by fun_prop)) (by fun_prop) (by fun_prop)

private theorem isOraclePPTOn_bridgeHandlerWord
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
  · have hsamp := (IsPPTOn.isOraclePPTOn (Operation := Unit) hpolicy.agreeIssue).preprocess
      (input := encProd (encHandlerCall encParamInput (encFinEnum Unit) (encIssuerState encP))
        (encProd encBits encBits))
      (prepare := fun x : HandlerCall PolicyState × (List Bool × List Bool) =>
        ((x.1.1.1, (wordPairDecoder.decode x.1.1.2).2), x.2, x.1.2.2.policyState))
      (by dsimp only [encHandlerCall]; fun_prop)
    option_match_to_elim
    fun_prop
  · exact (isOraclePPTOn_issueBranchHandler (encP := encP) sigBound com tag bound
      hsigBound hcom htag hbound).preprocess (prepare := fun x : HandlerCall PolicyState ×
        DraftIssueRequest (List Bool) (List Bool) (List Bool) =>
          (((x.1.1.1, (wordPairDecoder.decode x.1.1.2).2), x.1.2.2), x.2)) (by fun_prop)
  · exact (isOraclePPTOn_spendBranchHandler sigBound com tag S policy bound
      hsigBound hcom htag hpolicy hbound).preprocess (prepare := fun x : HandlerCall PolicyState ×
        DraftSpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) =>
          ((((x.1.1.1, (wordPairDecoder.decode x.1.1.2).2), (wordPairDecoder.decode x.1.1.2).1),
            x.1.2.2), x.2)) (by fun_prop)

end HandlerPPT

/-- An accepted draft issue request forwards an agreed pending ticket together with the request's
commitment, nullifier and opening. -/
private theorem exists_of_acceptDraftIssue_eq_some {PolicyState : Type}
    {com : List Bool → List Bool → ℕ → List Bool → List Bool} {bound : ℕ}
    {ireq : DraftIssueRequest (List Bool) (List Bool) (List Bool)} {st : BridgeState PolicyState}
    {creq : Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    (hacc : acceptDraftIssue com bound ireq st = some creq) :
    ∃ agreed ∈ st.pending, creq =
      .issue ⟨agreed.ctx, agreed.amount, ireq.commitment, ireq.nullifier, ireq.opening⟩ := by
  simp only [acceptDraftIssue] at hacc
  rcases hlkp : st.pending[ireq.ticket]? with _ | agreed <;> simp only [hlkp] at hacc
  · nomatch hacc
  · split_ifs at hacc
    exact ⟨agreed, List.mem_of_getElem? hlkp, (Option.some.inj hacc).symm⟩

private theorem mem_support_certifyWordQuery {PolicyState : Type}
    {sigBound : ℕ → ℕ → ℕ} {n : ℕ} {tgt : List Bool} {creq : WordReq}
    {noneReply : List Bool} {rejSt : BridgeState PolicyState}
    {commit : List Bool → List Bool × BridgeState PolicyState}
    {res : List Bool × BridgeState PolicyState}
    (h : res ∈ OracleComp.support
      (certifyWordQuery sigBound n tgt creq noneReply rejSt commit)) :
    res = (noneReply, rejSt) ∨ ∃ sig, res = commit sig := by
  supp_cases h [certifyWordQuery, OracleComp.support] with ⟨raw, -, rfl⟩
  cases (Decoder.option Decoder.bits).decode raw with
  | none => exact .inl rfl
  | some sig => exact .inr ⟨sig, rfl⟩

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
  let encCaller : BridgeCaller PolicyState ↪ List Bool := encProd encParamInput encP
  let encSt : BridgeState PolicyState ↪ List Bool := encIssuerState encP
  obtain ⟨qC, qD, hqb⟩ := hA.query_bounds
  obtain ⟨pc, pd, hkeysBound⟩ := wordPairDecoder.computableInPolyTime.polyBounded_length.exists_le
  obtain ⟨dc, dd, hdecBound⟩ := draftQueryDecoder.computableInPolyTime.polyBounded_length.exists_le
  obtain ⟨gC, gD, hpgBound⟩ := hpolicy.policyGrowth_polyBounded.exists_le
  obtain ⟨aC, aD, hagreeLen⟩ := hpolicy.agreeIssue.length_le
  obtain ⟨rC, rD, hrefundLen⟩ := hpolicy.chooseRefund.length_le
  -- The query budget of `A`, and bounds on a decoded query, the decoded commitment key, the
  -- policy-state growth of one call, the policy state after `Q a` calls and a policy reply.
  let Q (a : BridgeCaller PolicyState) : ℕ := qC * (a.1.1 + a.1.2.length + 2) ^ qD
  let qDecBound (a : BridgeCaller PolicyState) : ℕ := dc * (Q a + 1) ^ dd
  let pDecBound (a : BridgeCaller PolicyState) : ℕ := pc * ((encCaller a).length + 1) ^ pd
  let pStep (a : BridgeCaller PolicyState) : ℕ :=
    gC * (2 * (encCaller a).length + 2 * qDecBound a + 2) ^ gD
  let maxPst (a : BridgeCaller PolicyState) : ℕ := (encCaller a).length + Q a * pStep a
  let polIn (a : BridgeCaller PolicyState) : ℕ :=
    2 * (encCaller a).length + 2 * pDecBound a + 2 * qDecBound a + 2 * maxPst a + 10
  let polMax (a : BridgeCaller PolicyState) : ℕ := aC * polIn a ^ aD + rC * polIn a ^ rD
  let ticketMax (a : BridgeCaller PolicyState) : ℕ := 2 * qDecBound a + 2 * polMax a + 2
  let maxOut (a : BridgeCaller PolicyState) : ℕ :=
    2 * pStep a + 8 * ticketMax a + 8 * qDecBound a + 4 * polMax a + 40
  -- After `k` calls the policy state has grown by at most `k * pStep a`, and every pending ticket
  -- is bounded by `ticketMax a`.
  let inv (a : BridgeCaller PolicyState) (k : ℕ) (st : BridgeState PolicyState) : Prop :=
    (encP st.policyState).length ≤ (encP a.2).length + k * pStep a ∧
    ∀ t ∈ st.pending, (encAgreedTicket t).length ≤ ticketMax a
  rw [IsOraclePPT]
  dsimp only [bridgeAdversaryWord]
  simp only [bind_pure_comp]
  refine ((IsPPTOn.isOraclePPTOn hpolicy.init).preprocess
    (prepare := fun p : ℕ × List Bool => (p.1, (wordPairDecoder.decode p.2).2))
    (by fun_prop)).bind_with
      ((hA.on.run_interpret_preprocess_open_of_budget (input := encCaller)
        (operationEncoding := encFinEnum Unit) (stateEncoding := encSt)
        (handler := fun a => bridgeHandlerWord sigBound com tag S policy bound a.1.1 a.1.2)
        (prepare := fun a => a.1) (initial := fun a => ⟨a.2, [], [], []⟩) (budget := Q)
        (growth := maxOut) (.fst _ _)
        ((isOraclePPTOn_bridgeHandlerWord sigBound com tag S policy bound hsigBound hcom htag
          hpolicy hbound).preprocess (prepare := fun p : BridgeCaller PolicyState ×
            (Unit × List Bool) × BridgeState PolicyState => (p.1.1, p.2.1, p.2.2))
          (by dsimp only [encHandlerCall]; fun_prop))
        (encIssuerState_mk_polyTime encP (.snd _ _) (.const []) (.const []) (.const []))
        (by dsimp only [Q, encCaller, encParamInput]; fun_prop)
        (fun a => (hqb a.1.1 a.1.2).1) (fun a => (hqb a.1.1 a.1.2).2) inv
        (fun a => ⟨by simp, fun _ h => by cases h⟩) (by growth_poly) ?_).map
        (ComputableInPolyTime.fst encBits encSt))
  intro a k req st hk hreq ⟨hpstLen, hpendMem⟩ res hres
  have hcaller : (encCaller a).length = 2 * (2 * a.1.1 + 1 + a.1.2.length) + 1 +
      (encP a.2).length := by
    dsimp only [encCaller, encParamInput]; enc_len
  have hckLen : (wordPairDecoder.decode a.1.2).2.length ≤ pDecBound a := by
    refine le_trans ?_ ((hkeysBound a.1.2).trans ?_)
    · dsimp only [encWordPair]; enc_len
    · dsimp only [pDecBound]; gcongr pc * ?_ ^ pd; simp only [encBits_apply]; omega
  have hqdec : (encDraftQuery (draftQueryDecoder.decode req.2)).length ≤ qDecBound a :=
    (hdecBound req.2).trans (by
      dsimp only [qDecBound]; gcongr dc * ?_ ^ dd; simp only [encBits_apply]; omega)
  have hpstMax : (encP st.policyState).length ≤ maxPst a :=
    hpstLen.trans (by have := Nat.mul_le_mul_right (pStep a) hk.le; dsimp only [maxPst]; omega)
  have hkeep : inv a (k + 1) st ∧ (encSt st).length ≤ (encSt st).length + maxOut a :=
    ⟨⟨by rw [Nat.succ_mul]; omega, hpendMem⟩, Nat.le_add_right _ _⟩
  -- One policy call on arguments `x` bounded by the decoded query grows the policy state by at
  -- most `pStep a`, replies within `C * polIn a ^ D`, and preserves `inv` + growth on `st'`.
  have hpolicyStep {X : Type} (encX : X ↪ List Bool) (x : X) (polRes : Option ℕ × PolicyState)
      {C D : ℕ} (hx : (encX x).length ≤ qDecBound a)
      (hgrow : (encP polRes.2).length ≤ (encP st.policyState).length + policyGrowth a.1.1 (encX x))
      (hout : (encProd (encOption encNat) encP polRes).length ≤ C * ((encProd encParamInput
        (encProd encX encP) ((a.1.1, (wordPairDecoder.decode a.1.2).2), x,
          st.policyState)).length + 1) ^ D) :
      (encP polRes.2).length ≤ (encP st.policyState).length + pStep a ∧
      (encProd (encOption encNat) encP polRes).length ≤ C * polIn a ^ D ∧
      (inv a (k + 1) { st with policyState := polRes.2 } ∧
        (encSt { st with policyState := polRes.2 }).length ≤ (encSt st).length + maxOut a) := by
    have hg : policyGrowth a.1.1 (encX x) ≤ pStep a :=
      (hpgBound (a.1.1, encX x)).trans (by dsimp only [pStep]; gcongr gC * ?_ ^ gD; enc_len)
    refine ⟨by omega, hout.trans (by dsimp only [polIn]; gcongr C * ?_ ^ D; enc_len),
      ⟨by dsimp only; rw [Nat.succ_mul]; omega, hpendMem⟩,
      by dsimp only [encSt, maxOut]; enc_len [encIssuerState_apply]⟩
  cases hq : draftQueryDecoder.decode req.2 <;>
    simp only [hq, encDraftQuery, draftQueryEquiv, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding, Equiv.coe_fn_mk, encSum_inl, encSum_inr, List.length_cons] at hqdec
  case agreeIssue ctx hint =>
    supp_cases hres [bridgeHandlerWord, hq, OracleComp.support] with ⟨polRes, hpolS, rfl⟩
    have hpol := (ProbOracleComp.support_sample _).subset hpolS
    obtain ⟨hgrow, hout, hkeep'⟩ := hpolicyStep _ (ctx, hint) polRes (by omega)
      (hpolicy.agreeIssue_state_le _ _ ctx hint _ polRes hpol) (hagreeLen _ polRes hpol)
    rcases polRes with ⟨_ | amt, pst'⟩
    · exact hkeep'
    · dsimp only at hgrow
      have htick : (encAgreedTicket ⟨ctx, amt⟩).length ≤ ticketMax a := by
        dsimp only [ticketMax, polMax]; enc_len [encAgreedTicket_apply] at hqdec hout ⊢
      have := length_encList_append_singleton encAgreedTicket st.pending ⟨ctx, amt⟩
      exact ⟨⟨hkeep'.1.1, fun t ht => (List.mem_append.1 ht).elim (hpendMem t)
        fun h => List.mem_singleton.1 h ▸ htick⟩,
        by dsimp only [encSt, maxOut]; enc_len [encIssuerState_apply]⟩
  case issue ireq =>
    cases hacc : acceptDraftIssue (com a.1.1 (wordPairDecoder.decode a.1.2).2)
        (bound a.1.1) ireq st with
    | none =>
      supp_cases hres [bridgeHandlerWord, hq, issueBranchHandler, hacc, OracleComp.support]
      exact hkeep
    | some creq =>
      simp only [bridgeHandlerWord, hq, issueBranchHandler, hacc] at hres
      rcases mem_support_certifyWordQuery hres with rfl | ⟨sig, rfl⟩
      · exact hkeep
      · obtain ⟨agreed, hagMem, rfl⟩ := exists_of_acceptDraftIssue_eq_some hacc
        have htickA := hpendMem agreed hagMem
        have := length_encList_append_singleton Conservation.encWordRequest st.accepted
          (.issue ⟨agreed.ctx, agreed.amount, ireq.commitment, ireq.nullifier, ireq.opening⟩)
        exact ⟨hkeep.1, by
          dsimp only [encSt, maxOut]
          enc_len [encIssuerState_apply, Conservation.encRequestLog, Conservation.encWordRequest,
            Conservation.encRequestSum, Conservation.requestEquiv, Function.Embedding.trans_apply,
            Equiv.coe_toEmbedding, Equiv.coe_fn_mk, Conservation.encIssueRequest_apply,
            encAgreedTicket_apply, encDraftIssueRequest_apply] at htickA hqdec this ⊢⟩
  case spend sreq =>
    supp_cases hres [bridgeHandlerWord, hq, spendBranchHandler, OracleComp.support] with
      ⟨_, polRes, hpolS, hres⟩ | ⟨_, rfl⟩
    · have hpol := (ProbOracleComp.support_sample _).subset hpolS
      obtain ⟨hgrow, hout, hkeep'⟩ := hpolicyStep _ _ polRes
        (by enc_len [encDraftSpendRequest_apply] at hqdec ⊢)
        (hpolicy.chooseRefund_state_le _ _ _ _ _ _ _ polRes hpol) (hrefundLen _ polRes hpol)
      rcases polRes with ⟨_ | refund, pst'⟩
      · supp_cases hres [OracleComp.support]; exact hkeep'
      · dsimp only at hres
        split_ifs at hres with hlt
        · rcases mem_support_certifyWordQuery hres with rfl | ⟨sig, rfl⟩
          · exact hkeep'
          · have := length_encList_append_singleton Conservation.encWordRequest st.accepted
              (.spend (sreq.toSpendRequest refund))
            exact ⟨hkeep'.1, by
              dsimp only [encSt, maxOut, polMax]
              enc_len [encIssuerState_apply, Conservation.encRequestLog,
                Conservation.encWordRequest, Conservation.encRequestSum, Conservation.requestEquiv,
                Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk,
                Conservation.encSpendRequest_apply, DraftSpendRequest.toSpendRequest,
                encDraftSpendRequest_apply] at hqdec hout this ⊢⟩
        · supp_cases hres [OracleComp.support]; exact hkeep'
    · exact hkeep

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
      (Prod.map (encOption encBits) id)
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
        (certifyWordQuery sigBound n (tag (creq.signedMessage Prod.mk).1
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
    rw [encOption_some, Nat.add_comm 1, List.take_succ_cons,
      List.take_of_length_le (by simpa [encBits_apply] using hsigBound n (pk, sk) hkeys _ sig hsig),
      ← encOption_some, (Decoder.option Decoder.bits).decode_enc]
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
      dsimp only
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
      dsimp only [spendBranchHandler]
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
