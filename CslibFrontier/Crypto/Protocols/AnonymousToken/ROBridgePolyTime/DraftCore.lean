/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.DraftROBridge
public import CslibFrontier.Crypto.Protocols.AnonymousToken.IssuerBridgePolyTime
public import CslibFrontier.Crypto.Protocols.AnonymousToken.ROBridgePolyTime.Conservation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Core Encodings, Extractor, and PPT Certificate for `AnonymousToken.DraftROBridge`

Defines the bit-string encodings, total decoders, typed lift, sharp proof-query cost
(`romDraftWordVerifyCost`), straight-line word-level extractor (`extractedDraftAdversaryWordOfROM`),
and uniform strict oracle-PPT certificate (`isOraclePPT_extractedDraftAdversaryWordOfROM`) for the
unextracted ROM draft-issuer bridge (`AnonymousToken.DraftROBridge`).
-/

namespace Cslib.Crypto.AnonymousToken

open Cslib.Crypto.Protocols.VOLE IssuerBridge
open Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

@[expose] public section

/-! ### 1. Encodings, decoders, and typed lift for draft ROM queries -/

section DraftEncodings

/-- Binary encoding and total decoder for `ROMDraftSpendStatement` over bit-string words. -/
dec_structure encROMDraftSpendStatement romDraftSpendStatementDecoder :
    ROMDraftSpendStatement (List Bool) (List Bool) (List Bool) where
  ctx : Decoder.bits, nullifier : Decoder.bits, debit : Decoder.nat,
  changeCommitment : Decoder.bits

attribute [fun_prop] encROMDraftSpendStatement_ctx_polyTime
  encROMDraftSpendStatement_nullifier_polyTime encROMDraftSpendStatement_debit_polyTime
  encROMDraftSpendStatement_changeCommitment_polyTime encROMDraftSpendStatement_mk_polyTime

/-- Equivalence between `ROMDraftQueryStmt` and the tagged sum of issue/spend statements. -/
def romDraftQueryStmtEquiv :
    ROMDraftQueryStmt (List Bool) (List Bool) (List Bool) ≃
      ROMIssueStatement (List Bool) (List Bool) ⊕
        ROMDraftSpendStatement (List Bool) (List Bool) (List Bool) where
  toFun
    | .issue q => .inl q
    | .spend q => .inr q
  invFun
    | .inl q => .issue q
    | .inr q => .spend q
  left_inv q := by cases q <;> rfl
  right_inv s := by cases s <;> rfl

/-- Tagged sum encoding of `ROMDraftQueryStmt` over bit-string words. -/
abbrev encWordROMDraftQueryStmt :
    ROMDraftQueryStmt (List Bool) (List Bool) (List Bool) ↪ List Bool :=
  romDraftQueryStmtEquiv.toEmbedding.trans
    (encSum encROMIssueStatement encROMDraftSpendStatement)

/-- Total decoder for `encWordROMDraftQueryStmt`. -/
def wordROMDraftQueryStmtDecoder : Decoder encWordROMDraftQueryStmt :=
  (Decoder.sum romIssueStatementDecoder romDraftSpendStatementDecoder).map
    romDraftQueryStmtEquiv.symm romDraftQueryStmtEquiv romDraftQueryStmtEquiv.left_inv
    (fun s => by cases s <;> rfl)

/-- Binary encoding and total decoder for `ROMDraftStmt` over bit-string words. -/
dec_structure encWordROMDraftStmt wordROMDraftStmtDecoder :
    ROMDraftStmt (List Bool) (List Bool) (List Bool) (List Bool) where
  publicKey : Decoder.bits, query : wordROMDraftQueryStmtDecoder

attribute [fun_prop] encWordROMDraftStmt_publicKey_polyTime
  encWordROMDraftStmt_query_polyTime encWordROMDraftStmt_mk_polyTime

/-- Word-encoded agreed-ticket issuance request for the unextracted ROM draft-issuer game. -/
structure WordROMDraftIssueRequest where
  /-- Sequential index of the out-of-band agreement ticket. -/
  ticket : ℕ
  /-- Commitment to `(nullifier, agreed.ctx, agreed.amount, opening)`. -/
  commitment : List Bool
  /-- Word-level VOLEitH proof for the agreed issuance statement. -/
  proof : WordVOLEITHProof
  deriving DecidableEq

/-- Binary encoding and total decoder for `WordROMDraftIssueRequest`. -/
dec_structure encWordROMDraftIssueRequest wordROMDraftIssueRequestDecoder :
    WordROMDraftIssueRequest where
  ticket : Decoder.nat, commitment : Decoder.bits, proof : wordVOLEITHProofDecoder

attribute [fun_prop] encWordROMDraftIssueRequest_ticket_polyTime
  encWordROMDraftIssueRequest_commitment_polyTime encWordROMDraftIssueRequest_proof_polyTime
  encWordROMDraftIssueRequest_mk_polyTime

/-- Word-encoded pre-refund spend request for the unextracted ROM draft-issuer game. -/
structure WordROMDraftSpendRequest where
  /-- Issuer context bound into input and change notes. -/
  ctx : List Bool
  /-- Spent input nullifier revealed publicly to prevent double-spending. -/
  nullifier : List Bool
  /-- Publicly debited credit amount. -/
  debit : ℕ
  /-- Fresh change commitment. -/
  changeCommitment : List Bool
  /-- Word-level VOLEitH proof for the pre-refund spend statement. -/
  proof : WordVOLEITHProof
  deriving DecidableEq

/-- Binary encoding and total decoder for `WordROMDraftSpendRequest`. -/
dec_structure encWordROMDraftSpendRequest wordROMDraftSpendRequestDecoder :
    WordROMDraftSpendRequest where
  ctx : Decoder.bits, nullifier : Decoder.bits, debit : Decoder.nat,
  changeCommitment : Decoder.bits, proof : wordVOLEITHProofDecoder

attribute [fun_prop] encWordROMDraftSpendRequest_ctx_polyTime
  encWordROMDraftSpendRequest_nullifier_polyTime encWordROMDraftSpendRequest_debit_polyTime
  encWordROMDraftSpendRequest_changeCommitment_polyTime
  encWordROMDraftSpendRequest_proof_polyTime encWordROMDraftSpendRequest_mk_polyTime

/-- Word-encoded query submitted on the `.sign` channel of the unextracted ROM draft-issuer game.
-/
inductive WordROMDraftQuery where
  /-- Out-of-band issuance balance negotiation under `ctx` with policy hint `hint`. -/
  | agreeIssue (ctx hint : List Bool)
  /-- Agreed-ticket issuance submission with VOLEitH proof. -/
  | issue (req : WordROMDraftIssueRequest)
  /-- Pre-refund spend submission with VOLEitH proof. -/
  | spend (req : WordROMDraftSpendRequest)
  deriving DecidableEq

/-- Equivalence between `WordROMDraftQuery` and a nested sum for encoding and total decoding. -/
def wordROMDraftQueryEquiv :
    WordROMDraftQuery ≃
      (List Bool × List Bool) ⊕ (WordROMDraftIssueRequest ⊕ WordROMDraftSpendRequest) where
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

/-- Sum encoding of `WordROMDraftQuery` over bit-string words. -/
abbrev encWordROMDraftQuery : WordROMDraftQuery ↪ List Bool :=
  wordROMDraftQueryEquiv.toEmbedding.trans
    (encSum (encProd encBits encBits)
      (encSum encWordROMDraftIssueRequest encWordROMDraftSpendRequest))

/-- Total decoder for `encWordROMDraftQuery`. -/
def wordROMDraftQueryDecoder : Decoder encWordROMDraftQuery :=
  (Decoder.sum (Decoder.pair Decoder.bits Decoder.bits)
      (Decoder.sum wordROMDraftIssueRequestDecoder wordROMDraftSpendRequestDecoder)).map
    wordROMDraftQueryEquiv.symm wordROMDraftQueryEquiv wordROMDraftQueryEquiv.left_inv
    (fun s => by rcases s with p | req | req <;> rfl)

/-- Binary encoding of `ROMDraftShadowState` over bit-string words. -/
enc_structure encWordROMDraftShadowState :
    ROMDraftShadowState (List Bool) (List Bool) (List Bool) where
  pending : (encList encAgreedTicket), consumed : (encList encNat),
  accepted : (encList encWordROMConservationQuery)

attribute [fun_prop] encWordROMDraftShadowState_pending_polyTime
  encWordROMDraftShadowState_consumed_polyTime encWordROMDraftShadowState_accepted_polyTime
  encWordROMDraftShadowState_mk_polyTime

/-- Lift a `WordROMDraftQuery` into a typed `ROMDraftQuery`. -/
def wordROMDraftQueryToTyped (d comLen rowLen : ℕ) :
    WordROMDraftQuery →
      ROMDraftQuery (List Bool) (List Bool) (List Bool) d comLen rowLen
        (List Bool) (List Bool) (List Bool) (List Bool)
  | .agreeIssue ctx hint => .agreeIssue ctx hint
  | .issue req => .issue ⟨req.ticket, req.commitment, wordProofToTyped d comLen rowLen req.proof⟩
  | .spend req =>
      .spend ⟨req.ctx, req.nullifier, req.debit, req.changeCommitment,
        wordProofToTyped d comLen rowLen req.proof⟩

/-- Encode each dependent `romDraftReply` variant as an encoded option word. -/
def encROMDraftReplyFor {d comLen rowLen : ℕ} :
    (q : ROMDraftQuery (List Bool) (List Bool) (List Bool) d comLen rowLen
      (List Bool) (List Bool) (List Bool) (List Bool)) →
      romDraftReply (List Bool) q → List Bool
  | .agreeIssue _ _, r => encSilentOption encIssueAgreement r
  | .issue _, r => encSilentOption encBits r
  | .spend _, r => encSilentOption encSpendReply r

/-- Canonical encoded `ROMDraftStmt` associated with issuer public key `pk` and query statement `q`.
-/
def wordDraftStmt (pk : List Bool)
    (q : ROMDraftQueryStmt (List Bool) (List Bool) (List Bool)) : List Bool :=
  encWordROMDraftStmt ⟨pk, q⟩

/-- Canonical bit-string normalizer for `ROMDraftStmt`: decode via `wordROMDraftStmtDecoder` and
re-encode. -/
def normDraftStmt (w : List Bool) : List Bool :=
  encWordROMDraftStmt (wordROMDraftStmtDecoder.decode w)

/-- Uniform word-level unextracted ROM draft-issuer credit-conservation adversary. -/
abbrev WordROMDraftConservationAdversary :=
  ℕ → List Bool → FunctionOracleComp ROMWordOp (List Bool)

/-- Fix the commitment-key component `ck` of a word-level draft-issuer ROM adversary. -/
def WordROMDraftConservationAdversary.atKey (A : WordROMDraftConservationAdversary)
    (ck : List Bool) : ℕ → List Bool → FunctionOracleComp ROMWordOp (List Bool) :=
  fun n pk => A n (encWordPair (pk, ck))

/-- Sharp verification query cost on `ROMWordOp × List Bool` for draft-issuer ROM adversaries:
charges `0` to `.agreeIssue`, `.leaf`, and `.fs`, and `1` to proof-carrying `.issue`/`.spend`. -/
def romDraftWordVerifyCost (q : ROMWordOp × List Bool) : ℕ :=
  match q.1 with
  | .sign =>
    match wordROMDraftQueryDecoder.decode q.2 with
    | .agreeIssue _ _ => 0
    | .issue _ => 1
    | .spend _ => 1
  | .leaf => 0
  | .fs => 0

/-- Translate a typed `ROMDraftConservationSpec` oracle into the word-level
`ROMWordOp × List Bool` interface. -/
noncomputable def romDraftWordToTypedHandler
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ) (n : ℕ)
    (q : ROMWordOp × List Bool) :
    ProbOracleComp
      (ROMDraftConservationSpec (List Bool) (List Bool) (List Bool) d (sdLen n) (comLen n)
        (rowLen n) (List Bool) (List Bool) (List Bool) (List Bool) (BitString (chalLen n))
        (List Bool) (List Bool))
      (List Bool) :=
  match q.1 with
  | .sign =>
    let qTyped := wordROMDraftQueryToTyped d (comLen n) (rowLen n)
      (wordROMDraftQueryDecoder.decode q.2)
    encROMDraftReplyFor qTyped <$> ProbOracleComp.query (Sum.inl qTyped)
  | .leaf =>
    let ql := (wordLeafQueryDecoder d).decode q.2
    (fun out : Protocols.VOLE.LeafOutput (sdLen n) (comLen n) =>
      encProd encBits encBits
        (encBitString (sdLen n) out.seedOut, encBitString (comLen n) out.com)) <$>
      ProbOracleComp.query (Sum.inr (Sum.inl ql))
  | .fs =>
    let qfs := wordFSQueryDecoder.decode q.2
    let qTyped := wordFSQueryToTyped d (comLen n) (rowLen n) wordROMDraftStmtDecoder.decode qfs
    encBitString (chalLen n) <$> ProbOracleComp.query (Sum.inr (Sum.inr qTyped))

/-- Simulate a `WordROMDraftConservationAdversary` against a typed `ROMDraftConservationSpec`. -/
noncomputable def romDraftAdversaryToTyped
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (A : WordROMDraftConservationAdversary) (n : ℕ) (ck pk : List Bool) :
    ProbOracleComp
      (ROMDraftConservationSpec (List Bool) (List Bool) (List Bool) d (sdLen n) (comLen n)
        (rowLen n) (List Bool) (List Bool) (List Bool) (List Bool) (BitString (chalLen n))
        (List Bool) (List Bool))
      (List Bool) :=
  ProbOracleComp.simulate (romDraftWordToTypedHandler d sdLen comLen rowLen chalLen n)
    (A.atKey ck n pk)

/-- Length-gated wrapper around `romDraftAdversaryToTyped` returning `[]` (making zero queries)
when `pk.length > pkBound n`, giving uniform query bounds across all public keys `pk`. -/
noncomputable def romDraftAdversaryToTypedBounded
    (d : ℕ) (sdLen comLen rowLen chalLen pkBound : ℕ → ℕ)
    (A : WordROMDraftConservationAdversary) (n : ℕ) (ck pk : List Bool) :
    ProbOracleComp
      (ROMDraftConservationSpec (List Bool) (List Bool) (List Bool) d (sdLen n) (comLen n)
        (rowLen n) (List Bool) (List Bool) (List Bool) (List Bool) (BitString (chalLen n))
        (List Bool) (List Bool))
      (List Bool) :=
  if pk.length ≤ pkBound n then
    romDraftAdversaryToTyped d sdLen comLen rowLen chalLen A n ck pk
  else
    pure []

/-- Standalone verification subcomputation for `draftIssueBranchWord` and `draftSpendBranchWord`. -/
noncomputable def draftVerifyStep (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (n : ℕ) (ck stmt : List Bool) (prf : WordVOLEITHProof) (roSt : WordVOLETraceState d) :
    ProbComp (Bool × WordVOLETraceState d) :=
  voleithVerifyWord d sdLen comLen rowLen chalLen expand chalToIdx normDraftStmt checkRel
    n ck stmt prf roSt

/-- `.agreeIssue` branch of `extractedDraftAdversaryWordOfROM`: forwards to the external
`DraftQuery` oracle with `replyBound n` truncation and appends accepted agreements to `sh.pending`.
-/
noncomputable def draftAgreeBranchWord (d : ℕ) (replyBound : ℕ → ℕ)
    (n : ℕ) (ctx hint : List Bool)
    (st : WordVOLETraceState d × ROMDraftShadowState (List Bool) (List Bool) (List Bool)) :
    FunctionOracleComp Unit
      (List Bool ×
        (WordVOLETraceState d × ROMDraftShadowState (List Bool) (List Bool) (List Bool))) := do
  let resp ← List.take (replyBound n) <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
      ((), encDraftQuery (.agreeIssue ctx hint))
  let sh' := match (Decoder.option issueAgreementDecoder).decode resp with
    | none => st.2
    | some ag => { st.2 with pending := st.2.pending ++ [⟨ctx, ag.amount⟩] }
  pure (resp, (st.1, sh'))

/-- Post-verification witness extraction and oracle forwarding for `draftIssueBranchWord`. -/
noncomputable def draftIssueExtractWord (d : ℕ) (sdLen comLen rowLen : ℕ → ℕ)
    (expand decWit : ℕ → List Bool → List Bool) (replyBound : ℕ → ℕ)
    (n : ℕ) (req : WordROMDraftIssueRequest) (agreed : AgreedTicket (List Bool))
    (tr₁ : WordLeafTrace d) (roSt' : WordVOLETraceState d)
    (sh : ROMDraftShadowState (List Bool) (List Bool) (List Bool)) :
    FunctionOracleComp Unit
      (List Bool ×
        (WordVOLETraceState d × ROMDraftShadowState (List Bool) (List Bool) (List Bool))) :=
  let witBits := extractWitnessBitsFromTrace d sdLen comLen rowLen expand decWit n tr₁ req.proof
  match wordROMConservationWitnessDecoder.decode witBits with
  | .issue w => do
      let resp ← List.take (replyBound n) <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), encDraftQuery (.issue ⟨req.ticket, req.commitment, w.nullifier, w.opening⟩))
      match (Decoder.option Decoder.bits).decode resp with
      | none => pure (encSilentOption encBits none, (roSt', sh))
      | some _ =>
          pure (resp, (roSt', { sh with
            consumed := req.ticket :: sh.consumed
            accepted := sh.accepted ++
              [.issue ⟨agreed.ctx, agreed.amount, req.commitment⟩] }))
  | .spend _ => pure (encSilentOption encBits none, (roSt', sh))

/-- `.issue` branch of `extractedDraftAdversaryWordOfROM`: checks `sh.pending`, `sh.consumed`, and
`1 ≤ agreed.amount < bound n`, runs `draftVerifyStep`, extracts the witness straight-line, and
forwards valid `.issue` requests with `replyBound n` truncation. -/
noncomputable def draftIssueBranchWord (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand decWit : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (bound replyBound : ℕ → ℕ)
    (n : ℕ) (pk ck : List Bool) (req : WordROMDraftIssueRequest)
    (st : WordVOLETraceState d × ROMDraftShadowState (List Bool) (List Bool) (List Bool)) :
    FunctionOracleComp Unit
      (List Bool ×
        (WordVOLETraceState d × ROMDraftShadowState (List Bool) (List Bool) (List Bool))) :=
  let (roSt, sh) := st
  match sh.pending[req.ticket]? with
  | none => pure (encSilentOption encBits none, (roSt, sh))
  | some agreed =>
      if req.ticket ∉ sh.consumed ∧ 1 ≤ agreed.amount ∧ agreed.amount < bound n then do
        let vRes ← ProbOracleComp.sample
          (draftVerifyStep d sdLen comLen rowLen chalLen expand chalToIdx checkRel
            n ck (wordDraftStmt pk (.issue ⟨agreed.ctx, agreed.amount, req.commitment⟩))
            req.proof roSt)
        if vRes.1 = true then
          draftIssueExtractWord d sdLen comLen rowLen expand decWit replyBound n req agreed
            roSt.1 vRes.2 sh
        else
          pure (encSilentOption encBits none, (vRes.2, sh))
      else
        pure (encSilentOption encBits none, (roSt, sh))

/-- Post-verification witness extraction and oracle forwarding for `draftSpendBranchWord`. -/
noncomputable def draftSpendExtractWord (d : ℕ) (sdLen comLen rowLen : ℕ → ℕ)
    (expand decWit : ℕ → List Bool → List Bool) (replyBound : ℕ → ℕ)
    (n : ℕ) (req : WordROMDraftSpendRequest)
    (tr₁ : WordLeafTrace d) (roSt' : WordVOLETraceState d)
    (sh : ROMDraftShadowState (List Bool) (List Bool) (List Bool)) :
    FunctionOracleComp Unit
      (List Bool ×
        (WordVOLETraceState d × ROMDraftShadowState (List Bool) (List Bool) (List Bool))) :=
  let witBits := extractWitnessBitsFromTrace d sdLen comLen rowLen expand decWit n tr₁ req.proof
  match wordROMConservationWitnessDecoder.decode witBits with
  | .issue _ => pure (encSilentOption encSpendReply none, (roSt', sh))
  | .spend w => do
      let resp ← List.take (replyBound n) <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), encDraftQuery (.spend ⟨req.ctx, req.nullifier, req.debit, req.changeCommitment,
            w.oldCredit, w.oldOpening, w.oldRefund, w.signature,
            w.newNullifier, w.newCredit, w.newOpening⟩))
      match (Decoder.option spendReplyDecoder).decode resp with
      | none => pure (encSilentOption encSpendReply none, (roSt', sh))
      | some rep =>
          pure (resp, (roSt', { sh with
            accepted := sh.accepted ++
              [.spend ⟨req.ctx, req.nullifier, req.debit, rep.refund,
                req.changeCommitment⟩] }))

/-- `.spend` branch of `extractedDraftAdversaryWordOfROM`: checks `req.debit < bound n` and
nullifier freshness against `sh.accepted`, runs `draftVerifyStep`, extracts the witness
straight-line, and forwards valid `.spend` requests with `replyBound n` truncation. -/
noncomputable def draftSpendBranchWord (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand decWit : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (bound replyBound : ℕ → ℕ)
    (n : ℕ) (pk ck : List Bool) (req : WordROMDraftSpendRequest)
    (st : WordVOLETraceState d × ROMDraftShadowState (List Bool) (List Bool) (List Bool)) :
    FunctionOracleComp Unit
      (List Bool ×
        (WordVOLETraceState d × ROMDraftShadowState (List Bool) (List Bool) (List Bool))) :=
  let (roSt, sh) := st
  if req.debit < bound n && !romHasSpentNullifier sh.accepted req.ctx req.nullifier then do
    let vRes ← ProbOracleComp.sample
      (draftVerifyStep d sdLen comLen rowLen chalLen expand chalToIdx checkRel
        n ck (wordDraftStmt pk (.spend ⟨req.ctx, req.nullifier, req.debit, req.changeCommitment⟩))
        req.proof roSt)
    if vRes.1 = true then
      draftSpendExtractWord d sdLen comLen rowLen expand decWit replyBound n req roSt.1 vRes.2 sh
    else
      pure (encSilentOption encSpendReply none, (vRes.2, sh))
  else
    pure (encSilentOption encSpendReply none, (roSt, sh))

/-- `.sign` channel dispatcher for `romDraftVOLEHandlerWord`. -/
noncomputable def draftSignBranchWord (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand decWit : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (bound replyBound : ℕ → ℕ)
    (caller : ℕ × List Bool) (arg : List Bool)
    (st : WordVOLETraceState d × ROMDraftShadowState (List Bool) (List Bool) (List Bool)) :
    FunctionOracleComp Unit
      (List Bool ×
        (WordVOLETraceState d × ROMDraftShadowState (List Bool) (List Bool) (List Bool))) :=
  let keys := wordPairDecoder.decode caller.2
  match wordROMDraftQueryDecoder.decode arg with
  | .agreeIssue ctx hint => draftAgreeBranchWord d replyBound caller.1 ctx hint st
  | .issue req =>
      draftIssueBranchWord d sdLen comLen rowLen chalLen expand decWit chalToIdx checkRel
        bound replyBound caller.1 keys.1 keys.2 req st
  | .spend req =>
      draftSpendBranchWord d sdLen comLen rowLen chalLen expand decWit chalToIdx checkRel
        bound replyBound caller.1 keys.1 keys.2 req st

/-- Word-level stateful oracle handler for `extractedDraftAdversaryWordOfROM`, simulating
`H_leaf` and `H_FS` locally and handling `.sign` via `draftSignBranchWord`. -/
noncomputable def romDraftVOLEHandlerWord (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand decWit : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (bound replyBound : ℕ → ℕ)
    (caller : ℕ × List Bool) (req : ROMWordOp × List Bool)
    (st : WordVOLETraceState d × ROMDraftShadowState (List Bool) (List Bool) (List Bool)) :
    FunctionOracleComp Unit
      (List Bool ×
        (WordVOLETraceState d × ROMDraftShadowState (List Bool) (List Bool) (List Bool))) :=
  let (roSt, sh) := st
  let (leafTr, fsTr) := roSt
  match req.1 with
  | .sign =>
      draftSignBranchWord d sdLen comLen rowLen chalLen expand decWit chalToIdx checkRel
        bound replyBound caller req.2 (roSt, sh)
  | .leaf => do
      let outSt ← ProbOracleComp.sample
        (memoizeLeafWord d sdLen comLen caller.1 ((wordLeafQueryDecoder d).decode req.2) leafTr)
      pure (encProd encBits encBits outSt.1, ((outSt.2, fsTr), sh))
  | .fs => do
      let outSt ← ProbOracleComp.sample
        (memoizeFSWord d comLen rowLen chalLen normDraftStmt caller.1
          (wordFSQueryDecoder.decode req.2) fsTr)
      pure (outSt.1, ((leafTr, outSt.2), sh))

/-- Word-level straight-line extracted `IssuerBridge.WordDraftAdversary` compiled from a
`WordROMDraftConservationAdversary` using reply-length cap `replyBound`. -/
noncomputable def extractedDraftAdversaryWordOfROM
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand decWit : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (bound replyBound : ℕ → ℕ)
    (A : WordROMDraftConservationAdversary) : WordDraftAdversary :=
  fun n keysWord =>
    Prod.fst <$>
      (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (romDraftVOLEHandlerWord d sdLen comLen rowLen chalLen expand decWit chalToIdx checkRel
            bound replyBound (n, keysWord)))
        (A n keysWord)).run (([], []), ⟨[], [], []⟩)

end DraftEncodings

end

public section

/-- `normDraftStmt` is idempotent. -/
theorem normDraftStmt_idem (w : List Bool) :
    normDraftStmt (normDraftStmt w) = normDraftStmt w := by
  dsimp only [normDraftStmt]
  rw [wordROMDraftStmtDecoder.decode_enc]

/-- Sharp query-budget transfer from `WordROMDraftConservationAdversary` to
`romDraftAdversaryToTypedBounded` across proof-carrying, leaf, and Fiat–Shamir channels. -/
theorem isCostBounded_romDraftAdversaryToTypedBounded
    (d : ℕ) (sdLen comLen rowLen chalLen pkBound : ℕ → ℕ)
    {A : WordROMDraftConservationAdversary} {m_proof Q_leaf Q_FS : ℕ → ℕ}
    (hm : ∀ n pk ck, OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) romDraftWordVerifyCost) (A n (encWordPair (pk, ck))) (m_proof n))
    (hleaf : ∀ n pk ck, OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (romWordOpCost .leaf)) (A n (encWordPair (pk, ck))) (Q_leaf n))
    (hfs : ∀ n pk ck, OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (romWordOpCost .fs)) (A n (encWordPair (pk, ck))) (Q_FS n))
    (n : ℕ) (ck pk : List Bool) :
    OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (Sum.elim romDraftVerifyCost (fun _ => 0)))
        (romDraftAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A n ck pk)
        (m_proof n) ∧
      OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) Protocols.VOLE.voleithLeafCost))
        (romDraftAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A n ck pk)
        (Q_leaf n) ∧
      OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) Protocols.VOLE.voleithFSCost))
        (romDraftAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A n ck pk)
        (Q_FS n) := by
  by_cases hlen : pk.length ≤ pkBound n
  · dsimp only [romDraftAdversaryToTypedBounded]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlen)]
    have hsim (costIn : ROMWordOp × List Bool → ℕ) (costOut : _ → ℕ)
        (hstep : ∀ q, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) costOut)
          (romDraftWordToTypedHandler d sdLen comLen rowLen chalLen n q) (costIn q))
        {b : ℕ}
        (hA : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) costIn)
          (A.atKey ck n pk) b) :
        OracleComp.IsCostBounded (Sum.elim (fun _ => 0) costOut)
          (romDraftAdversaryToTyped d sdLen comLen rowLen chalLen A n ck pk) b := by
      dsimp only [romDraftAdversaryToTyped]
      exact ProbOracleComp.isCostBounded_simulate hstep hA
    refine ⟨hsim _ _ (fun q => ?_) (hm n pk ck),
        hsim _ _ (fun q => ?_) (hleaf n pk ck),
        hsim _ _ (fun q => ?_) (hfs n pk ck)⟩
    · rcases q with ⟨op, arg⟩
      cases op with
      | sign =>
        dsimp only [romDraftWordToTypedHandler, romDraftWordVerifyCost]
        cases hq : wordROMDraftQueryDecoder.decode arg <;>
          simpa [wordROMDraftQueryToTyped, romDraftVerifyCost, OracleComp.isCostBounded_map_iff]
            using (ProbOracleComp.isCostBounded_query _ _).mono (by simp [romDraftVerifyCost])
      | leaf =>
        simpa [romDraftWordToTypedHandler, romDraftWordVerifyCost,
          OracleComp.isCostBounded_map_iff] using
          (ProbOracleComp.isCostBounded_query _ _).mono (by simp)
      | fs =>
        simpa [romDraftWordToTypedHandler, romDraftWordVerifyCost,
          OracleComp.isCostBounded_map_iff] using
          (ProbOracleComp.isCostBounded_query _ _).mono (by simp)
    · rcases q with ⟨op, arg⟩
      cases op <;>
        simpa [romDraftWordToTypedHandler, romWordOpCost, OracleComp.isCostBounded_map_iff,
          Protocols.VOLE.voleithLeafCost] using
          (ProbOracleComp.isCostBounded_query _ _).mono
            (by simp [Protocols.VOLE.voleithLeafCost])
    · rcases q with ⟨op, arg⟩
      cases op <;>
        simpa [romDraftWordToTypedHandler, romWordOpCost, OracleComp.isCostBounded_map_iff,
          Protocols.VOLE.voleithFSCost] using
          (ProbOracleComp.isCostBounded_query _ _).mono
            (by simp [Protocols.VOLE.voleithFSCost])
  · have hfalse : (pk.length ≤ pkBound n) = False := eq_false hlen
    dsimp only [romDraftAdversaryToTypedBounded]
    simp only [hfalse, ite_false]
    exact ⟨OracleComp.IsCostBounded.pure _ _,
      OracleComp.IsCostBounded.pure _ _,
      OracleComp.IsCostBounded.pure _ _⟩

/-! ### 2. Polynomial-time and oracle-PPT proofs for `extractedDraftAdversaryWordOfROM` -/

private theorem computableInPolyTime_normDraftStmt :
    ComputableInPolyTime normDraftStmt encBits encBits :=
  ComputableInPolyTime.encoding_comp wordROMDraftStmtDecoder.computableInPolyTime

private theorem computableInPolyTime_wordDraftStmt {α : Type} {encIn : α ↪ List Bool}
    {pk : α → List Bool} {q : α → ROMDraftQueryStmt (List Bool) (List Bool) (List Bool)}
    (hpk : ComputableInPolyTime pk encIn encBits)
    (hq : ComputableInPolyTime q encIn encWordROMDraftQueryStmt) :
    ComputableInPolyTime (fun a => wordDraftStmt (pk a) (q a)) encIn encBits :=
  ComputableInPolyTime.encoding_comp (encWordROMDraftStmt_mk_polyTime hpk hq)

private theorem computableInPolyTime_romDraftQueryStmt_issue {α : Type} {encIn : α ↪ List Bool}
    {q : α → ROMIssueStatement (List Bool) (List Bool)}
    (hq : ComputableInPolyTime q encIn encROMIssueStatement) :
    ComputableInPolyTime (fun a => ROMDraftQueryStmt.issue (q a))
      encIn encWordROMDraftQueryStmt := by
  have hsymm : ComputableInPolyTime romDraftQueryStmtEquiv.symm
      (encSum encROMIssueStatement encROMDraftSpendStatement) encWordROMDraftQueryStmt :=
    ComputableInPolyTime.of_eq fun s => by cases s <;> rfl
  exact hsymm.comp ((ComputableInPolyTime.sumInl _ _).comp hq)

private theorem computableInPolyTime_romDraftQueryStmt_spend {α : Type} {encIn : α ↪ List Bool}
    {q : α → ROMDraftSpendStatement (List Bool) (List Bool) (List Bool)}
    (hq : ComputableInPolyTime q encIn encROMDraftSpendStatement) :
    ComputableInPolyTime (fun a => ROMDraftQueryStmt.spend (q a))
      encIn encWordROMDraftQueryStmt := by
  have hsymm : ComputableInPolyTime romDraftQueryStmtEquiv.symm
      (encSum encROMIssueStatement encROMDraftSpendStatement) encWordROMDraftQueryStmt :=
    ComputableInPolyTime.of_eq fun s => by cases s <;> rfl
  exact hsymm.comp ((ComputableInPolyTime.sumInr _ _).comp hq)

private theorem computableInPolyTime_romConsQuery_issue {α : Type} {encIn : α ↪ List Bool}
    {q : α → ROMIssueStatement (List Bool) (List Bool)}
    (hq : ComputableInPolyTime q encIn encROMIssueStatement) :
    ComputableInPolyTime (fun a => ROMConservationQuery.issue (q a))
      encIn encWordROMConservationQuery := by
  have hsymm : ComputableInPolyTime romConservationQueryEquiv.symm
      (encSum encROMIssueStatement encROMSpendStatement) encWordROMConservationQuery :=
    ComputableInPolyTime.of_eq fun s => by cases s <;> rfl
  exact hsymm.comp ((ComputableInPolyTime.sumInl _ _).comp hq)

private theorem computableInPolyTime_romConsQuery_spend {α : Type} {encIn : α ↪ List Bool}
    {q : α → ROMSpendStatement (List Bool) (List Bool) (List Bool)}
    (hq : ComputableInPolyTime q encIn encROMSpendStatement) :
    ComputableInPolyTime (fun a => ROMConservationQuery.spend (q a))
      encIn encWordROMConservationQuery := by
  have hsymm : ComputableInPolyTime romConservationQueryEquiv.symm
      (encSum encROMIssueStatement encROMSpendStatement) encWordROMConservationQuery :=
    ComputableInPolyTime.of_eq fun s => by cases s <;> rfl
  exact hsymm.comp ((ComputableInPolyTime.sumInr _ _).comp hq)

private theorem computableInPolyTime_draftQuery_agreeIssue {α : Type} {encIn : α ↪ List Bool}
    {ctx hint : α → List Bool}
    (hctx : ComputableInPolyTime ctx encIn encBits)
    (hhint : ComputableInPolyTime hint encIn encBits) :
    ComputableInPolyTime
      (fun a => (DraftQuery.agreeIssue (ctx a) (hint a) :
        DraftQuery (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)))
      encIn encDraftQuery := by
  have hsymm : ComputableInPolyTime draftQueryEquiv.symm
      (encSum (encProd encBits encBits) (encSum encDraftIssueRequest encDraftSpendRequest))
      encDraftQuery :=
    ComputableInPolyTime.of_eq fun s => by rcases s with _ | _ | _ <;> rfl
  exact hsymm.comp ((ComputableInPolyTime.sumInl _ _).comp (hctx.prod hhint))

private theorem computableInPolyTime_draftQuery_issue {α : Type} {encIn : α ↪ List Bool}
    {req : α → DraftIssueRequest (List Bool) (List Bool) (List Bool)}
    (hreq : ComputableInPolyTime req encIn encDraftIssueRequest) :
    ComputableInPolyTime
      (fun a => (DraftQuery.issue (req a) :
        DraftQuery (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)))
      encIn encDraftQuery := by
  have hsymm : ComputableInPolyTime draftQueryEquiv.symm
      (encSum (encProd encBits encBits) (encSum encDraftIssueRequest encDraftSpendRequest))
      encDraftQuery :=
    ComputableInPolyTime.of_eq fun s => by rcases s with _ | _ | _ <;> rfl
  exact hsymm.comp ((ComputableInPolyTime.sumInr _ _).comp
    ((ComputableInPolyTime.sumInl _ _).comp hreq))

private theorem computableInPolyTime_draftQuery_spend {α : Type} {encIn : α ↪ List Bool}
    {req : α → DraftSpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    (hreq : ComputableInPolyTime req encIn encDraftSpendRequest) :
    ComputableInPolyTime
      (fun a => (DraftQuery.spend (req a) :
        DraftQuery (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)))
      encIn encDraftQuery := by
  have hsymm : ComputableInPolyTime draftQueryEquiv.symm
      (encSum (encProd encBits encBits) (encSum encDraftIssueRequest encDraftSpendRequest))
      encDraftQuery :=
    ComputableInPolyTime.of_eq fun s => by rcases s with _ | _ | _ <;> rfl
  exact hsymm.comp ((ComputableInPolyTime.sumInr _ _).comp
    ((ComputableInPolyTime.sumInr _ _).comp hreq))

private theorem computableInPolyTime_romHasSpentNullifier :
    ComputableInPolyTime
      (fun p : List (ROMConservationQuery (List Bool) (List Bool) (List Bool)) ×
          List Bool × List Bool =>
        romHasSpentNullifier p.1 p.2.1 p.2.2)
      (encProd (encList encWordROMConservationQuery) (encProd encBits encBits)) encBool := by
  let ETy := List (ROMConservationQuery (List Bool) (List Bool) (List Bool)) ×
    List Bool × List Bool
  let encETy : ETy ↪ List Bool :=
    encProd (encList encWordROMConservationQuery) (encProd encBits encBits)
  let testNull : ETy → ROMConservationQuery (List Bool) (List Bool) (List Bool) → Bool :=
    fun q r => match r with
      | .issue _ => false
      | .spend s => decide (s.ctx = q.2.1 ∧ s.nullifier = q.2.2)
  have hsum : ComputableInPolyTime
      (fun p : ETy × ROMConservationQuery (List Bool) (List Bool) (List Bool) =>
        romConservationQueryEquiv p.2)
      (encProd encETy encWordROMConservationQuery)
      (encSum encROMIssueStatement encROMSpendStatement) :=
    (ComputableInPolyTime.of_eq (f := romConservationQueryEquiv)
      (encOut := encSum encROMIssueStatement encROMSpendStatement) fun _ => rfl).comp (.snd _ _)
  have hspend : ComputableInPolyTime
      (fun x : (ETy × ROMConservationQuery (List Bool) (List Bool) (List Bool)) ×
          ROMSpendStatement (List Bool) (List Bool) (List Bool) =>
        decide (x.2.ctx = x.1.1.2.1 ∧ x.2.nullifier = x.1.1.2.2))
      (encProd (encProd encETy encWordROMConservationQuery) encROMSpendStatement) encBool := by
    let encSp := encProd (encProd encETy encWordROMConservationQuery) encROMSpendStatement
    have h1 := ComputableInPolyTime.decide_eq'
      (by realize_ppt : ComputableInPolyTime
        (fun x : (ETy × ROMConservationQuery (List Bool) (List Bool) (List Bool)) ×
            ROMSpendStatement (List Bool) (List Bool) (List Bool) => x.2.ctx) encSp encBits)
      (by realize_ppt : ComputableInPolyTime
        (fun x : (ETy × ROMConservationQuery (List Bool) (List Bool) (List Bool)) ×
            ROMSpendStatement (List Bool) (List Bool) (List Bool) => x.1.1.2.1) encSp encBits)
    have h2 := ComputableInPolyTime.decide_eq'
      (by realize_ppt : ComputableInPolyTime
        (fun x : (ETy × ROMConservationQuery (List Bool) (List Bool) (List Bool)) ×
            ROMSpendStatement (List Bool) (List Bool) (List Bool) => x.2.nullifier) encSp encBits)
      (by realize_ppt : ComputableInPolyTime
        (fun x : (ETy × ROMConservationQuery (List Bool) (List Bool) (List Bool)) ×
            ROMSpendStatement (List Bool) (List Bool) (List Bool) => x.1.1.2.2) encSp encBits)
    refine (ComputableInPolyTime.bool_and.comp (h1.prod h2)).of_enc_eq fun x => ?_
    simp [Bool.decide_and]
  have htest : ComputableInPolyTime (fun p : ETy × _ => testNull p.1 p.2)
      (encProd encETy encWordROMConservationQuery) encBool :=
    (ComputableInPolyTime.sumElimWithInput hsum (ComputableInPolyTime.const false)
      hspend).of_enc_eq fun x => by cases x.2 <;> rfl
  exact (ComputableInPolyTime.anyWithInput (encA := encWordROMConservationQuery)
    (.fst _ _) htest).of_enc_eq
    fun ⟨reqs, _⟩ => congrArg (fun f => encBool (reqs.any f)) (funext fun r => by cases r <;> rfl)

attribute [local fun_prop] computableInPolyTime_normDraftStmt computableInPolyTime_wordDraftStmt
  computableInPolyTime_romDraftQueryStmt_issue computableInPolyTime_romDraftQueryStmt_spend
  computableInPolyTime_romConsQuery_issue computableInPolyTime_romConsQuery_spend
  computableInPolyTime_draftQuery_agreeIssue computableInPolyTime_draftQuery_issue
  computableInPolyTime_draftQuery_spend computableInPolyTime_romHasSpentNullifier
  computableInPolyTime_canonicalizeFSQuery

private theorem isPPTOn_draftVerifyStep
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (hsdLen : ComputableInPolyTime sdLen encUnary encUnary)
    (hcomLen : ComputableInPolyTime comLen encUnary encUnary)
    (hrowLen : ComputableInPolyTime rowLen encUnary encUnary)
    (hchalLen : ComputableInPolyTime chalLen encUnary encUnary)
    (expand : ℕ → List Bool → List Bool)
    (hexpand : ComputableInPolyTime (fun p : ℕ × List Bool => expand p.1 p.2)
      encParamInput encBits)
    (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (hchalToIdx : ComputableInPolyTime (fun p : ℕ × List Bool => chalToIdx p.1 p.2)
      encParamInput (encFinEnum (Fin (2 ^ d))))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (hcheckRel : ComputableInPolyTime
      (fun ⟨⟨n, ck⟩, stmt, cols, uVec, preMsg, chal⟩ =>
        checkRel n ck stmt cols uVec preMsg chal)
      (encProd encParamInput (encProd encBits (encProd (encWordCols d)
        encVOLECheckTail))) encBool) :
    IsPPTOn
      (encProd encParamInput (encProd encBits (encProd encWordVOLEITHProof
        (encWordVOLETraceState d))))
      (encProd encBool (encWordVOLETraceState d))
      (fun p =>
        draftVerifyStep d sdLen comLen rowLen chalLen expand chalToIdx checkRel
          p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2) := by
  have hcheckRel' : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool × (Fin d → List Bool) ×
          List Bool × List Bool × List Bool =>
        checkRel p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      (encProd encParamInput (encProd encBits (encProd (encWordCols d)
        encVOLECheckTail))) encBool :=
    hcheckRel.of_enc_eq fun ⟨⟨_, _⟩, _, _, _, _, _⟩ => rfl
  have _ := isPPTOn_voleithVerifyWord d hsdLen hcomLen hrowLen hchalLen hexpand hchalToIdx
    computableInPolyTime_normDraftStmt hcheckRel'
  realize_ppt [draftVerifyStep]

private theorem isOraclePPTOn_romDraftWitnessCases {α β : Type}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {w : α → ROMConservationWitness (List Bool) (List Bool) (List Bool)}
    {fIssue : α → ROMIssueWitness (List Bool) (List Bool) → FunctionOracleComp Unit β}
    {fSpend : α → ROMSpendWitness (List Bool) (List Bool) (List Bool) → FunctionOracleComp Unit β}
    (hw : ComputableInPolyTime w encIn encWordROMConservationWitness)
    (hi : IsOraclePPTOn (encProd encIn encROMIssueWitness) encOut fun p => fIssue p.1 p.2)
    (hs : IsOraclePPTOn (encProd encIn encROMSpendWitness) encOut fun p => fSpend p.1 p.2) :
    IsOraclePPTOn encIn encOut (fun a => match w a with
      | .issue wi => fIssue a wi
      | .spend ws => fSpend a ws) := by
  have hsum : ComputableInPolyTime (fun a => romConservationWitnessEquiv (w a)) encIn
      (encSum encROMIssueWitness encROMSpendWitness) :=
    (ComputableInPolyTime.of_eq (f := romConservationWitnessEquiv)
      (encOut := encSum encROMIssueWitness encROMSpendWitness) fun _ => rfl).comp hw
  exact (IsOraclePPTOn.sumElim hsum hi hs).of_eq fun a => by cases w a <;> rfl

private theorem isOraclePPTOn_draftAgreeBranchWord (d : ℕ) (replyBound : ℕ → ℕ)
    (hreplyBound : ComputableInPolyTime replyBound encUnary encUnary) :
    IsOraclePPTOn (Operation := Unit)
      (encProd encParamInput (encProd (encProd encBits encBits)
        (encProd (encWordVOLETraceState d) encWordROMDraftShadowState)))
      (encProd encBits (encProd (encWordVOLETraceState d) encWordROMDraftShadowState))
      (fun p => draftAgreeBranchWord d replyBound p.1.1 p.2.1.1 p.2.1.2 p.2.2) := by
  have _ := (Decoder.option issueAgreementDecoder).computableInPolyTime
  realize_ppt [draftAgreeBranchWord]

private theorem isOraclePPTOn_draftIssueBranchWord (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (hsdLen : ComputableInPolyTime sdLen encUnary encUnary)
    (hcomLen : ComputableInPolyTime comLen encUnary encUnary)
    (hrowLen : ComputableInPolyTime rowLen encUnary encUnary)
    (hchalLen : ComputableInPolyTime chalLen encUnary encUnary)
    (expand decWit : ℕ → List Bool → List Bool)
    (hexpand : ComputableInPolyTime (fun p : ℕ × List Bool => expand p.1 p.2)
      encParamInput encBits)
    (hdecWit : ComputableInPolyTime (fun p : ℕ × List Bool => decWit p.1 p.2)
      encParamInput encBits)
    (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (hchalToIdx : ComputableInPolyTime (fun p : ℕ × List Bool => chalToIdx p.1 p.2)
      encParamInput (encFinEnum (Fin (2 ^ d))))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (hcheckRel : ComputableInPolyTime
      (fun ⟨⟨n, ck⟩, stmt, cols, uVec, preMsg, chal⟩ =>
        checkRel n ck stmt cols uVec preMsg chal)
      (encProd encParamInput (encProd encBits (encProd (encWordCols d)
        encVOLECheckTail))) encBool)
    (bound : ℕ → ℕ) (hbound : ComputableInPolyTime bound encUnary encNat)
    (replyBound : ℕ → ℕ) (hreplyBound : ComputableInPolyTime replyBound encUnary encUnary) :
    IsOraclePPTOn (Operation := Unit)
      (encProd encParamInput (encProd encWordROMDraftIssueRequest
        (encProd (encWordVOLETraceState d) encWordROMDraftShadowState)))
      (encProd encBits (encProd (encWordVOLETraceState d) encWordROMDraftShadowState))
      (fun p =>
        let keys := wordPairDecoder.decode p.1.2
        draftIssueBranchWord d sdLen comLen rowLen chalLen expand decWit chalToIdx checkRel
          bound replyBound p.1.1 keys.1 keys.2 p.2.1 p.2.2) := by
  let encA := encProd encParamInput (encProd encWordROMDraftIssueRequest
    (encProd (encWordVOLETraceState d) encWordROMDraftShadowState))
  let encOut := encProd encBits (encProd (encWordVOLETraceState d) encWordROMDraftShadowState)
  have _ := isPPTOn_draftVerifyStep d sdLen comLen rowLen chalLen hsdLen hcomLen hrowLen
    hchalLen expand hexpand chalToIdx hchalToIdx checkRel hcheckRel
  have _ := computableInPolyTime_extractWitnessBitsFromTrace d hsdLen hcomLen hrowLen
    hexpand hdecWit
  have hlkp : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × WordROMDraftIssueRequest ×
          (WordVOLETraceState d × ROMDraftShadowState (List Bool) (List Bool) (List Bool)) =>
        p.2.2.2.pending[p.2.1.ticket]?)
      encA (encSilentOption encAgreedTicket) :=
    (ComputableInPolyTime.listGetD_binary none (encIn := encA)
      (l := fun p : (ℕ × List Bool) × WordROMDraftIssueRequest ×
          (WordVOLETraceState d × ROMDraftShadowState (List Bool) (List Bool) (List Bool)) =>
        p.2.2.2.pending.map some)
      (i := fun p => p.2.1.ticket)
      (.mapWith ((ComputableInPolyTime.optionSome encAgreedTicket).comp
        (.snd encBool encAgreedTicket)) (.const true) (by fun_prop))
      (by fun_prop)).of_enc_eq fun p => by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases p.2.2.2.pending[p.2.1.ticket]? <;> rfl
  let encB := encProd encA encAgreedTicket
  let R := (((ℕ × List Bool) × WordROMDraftIssueRequest ×
      (WordVOLETraceState d × ROMDraftShadowState (List Bool) (List Bool) (List Bool))) ×
    AgreedTicket (List Bool)) × Bool × WordVOLETraceState d
  have _ : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × WordROMDraftIssueRequest ×
            (WordVOLETraceState d × ROMDraftShadowState (List Bool) (List Bool) (List Bool))) ×
          AgreedTicket (List Bool) =>
        decide (1 ≤ q.2.amount))
      encB encBool :=
    (ComputableInPolyTime.binary_lt' (input := encB)
      (left := fun _ => 0) (right := fun q => q.2.amount)
      (ComputableInPolyTime.const 0) (by realize_ppt)).of_enc_eq
      fun q => by cases q.2.amount <;> simp
  have _ : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × WordROMDraftIssueRequest ×
            (WordVOLETraceState d × ROMDraftShadowState (List Bool) (List Bool) (List Bool))) ×
          AgreedTicket (List Bool) =>
        decide (q.2.amount < bound q.1.1.1))
      encB encBool :=
    ComputableInPolyTime.binary_lt' (input := encB)
      (left := fun q => q.2.amount) (right := fun q => bound q.1.1.1)
      (by realize_ppt) (by realize_ppt)
  have hInner : IsOraclePPTOn (Operation := Unit)
      (encProd encUnary (encProd encWordROMDraftIssueRequest (encProd encAgreedTicket
        (encProd (encWordLeafTrace d) (encProd (encWordVOLETraceState d)
          encWordROMDraftShadowState))))) encOut
      (fun r => draftIssueExtractWord d sdLen comLen rowLen expand decWit replyBound
        r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2) :=
    isOraclePPTOn_romDraftWitnessCases
      (encIn := encProd encUnary (encProd encWordROMDraftIssueRequest (encProd encAgreedTicket
        (encProd (encWordLeafTrace d) (encProd (encWordVOLETraceState d)
          encWordROMDraftShadowState)))))
      (encOut := encOut)
      (w := fun r : ℕ × WordROMDraftIssueRequest × AgreedTicket (List Bool) ×
          WordLeafTrace d × WordVOLETraceState d ×
          ROMDraftShadowState (List Bool) (List Bool) (List Bool) =>
        wordROMConservationWitnessDecoder.decode
          (extractWitnessBitsFromTrace d sdLen comLen rowLen expand decWit
            r.1 r.2.2.2.1 r.2.1.proof))
      (fIssue := fun r w => do
        let resp ← List.take (replyBound r.1) <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
            ((), encDraftQuery (.issue ⟨r.2.1.ticket, r.2.1.commitment,
              w.nullifier, w.opening⟩))
        match (Decoder.option Decoder.bits).decode resp with
        | none => pure (encSilentOption encBits none, (r.2.2.2.2.1, r.2.2.2.2.2))
        | some _ =>
            pure (resp, (r.2.2.2.2.1, { r.2.2.2.2.2 with
              consumed := r.2.1.ticket :: r.2.2.2.2.2.consumed
              accepted := r.2.2.2.2.2.accepted ++
                [.issue ⟨r.2.2.1.ctx, r.2.2.1.amount, r.2.1.commitment⟩] })))
      (fSpend := fun r _ => pure (encSilentOption encBits none, (r.2.2.2.2.1, r.2.2.2.2.2)))
      (by realize_ppt) (by realize_ppt) (by realize_ppt)
  realize_ppt [draftIssueBranchWord]

private theorem isOraclePPTOn_draftSpendBranchWord (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (hsdLen : ComputableInPolyTime sdLen encUnary encUnary)
    (hcomLen : ComputableInPolyTime comLen encUnary encUnary)
    (hrowLen : ComputableInPolyTime rowLen encUnary encUnary)
    (hchalLen : ComputableInPolyTime chalLen encUnary encUnary)
    (expand decWit : ℕ → List Bool → List Bool)
    (hexpand : ComputableInPolyTime (fun p : ℕ × List Bool => expand p.1 p.2)
      encParamInput encBits)
    (hdecWit : ComputableInPolyTime (fun p : ℕ × List Bool => decWit p.1 p.2)
      encParamInput encBits)
    (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (hchalToIdx : ComputableInPolyTime (fun p : ℕ × List Bool => chalToIdx p.1 p.2)
      encParamInput (encFinEnum (Fin (2 ^ d))))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (hcheckRel : ComputableInPolyTime
      (fun ⟨⟨n, ck⟩, stmt, cols, uVec, preMsg, chal⟩ =>
        checkRel n ck stmt cols uVec preMsg chal)
      (encProd encParamInput (encProd encBits (encProd (encWordCols d)
        encVOLECheckTail))) encBool)
    (bound : ℕ → ℕ) (hbound : ComputableInPolyTime bound encUnary encNat)
    (replyBound : ℕ → ℕ) (hreplyBound : ComputableInPolyTime replyBound encUnary encUnary) :
    IsOraclePPTOn (Operation := Unit)
      (encProd encParamInput (encProd encWordROMDraftSpendRequest
        (encProd (encWordVOLETraceState d) encWordROMDraftShadowState)))
      (encProd encBits (encProd (encWordVOLETraceState d) encWordROMDraftShadowState))
      (fun p =>
        let keys := wordPairDecoder.decode p.1.2
        draftSpendBranchWord d sdLen comLen rowLen chalLen expand decWit chalToIdx checkRel
          bound replyBound p.1.1 keys.1 keys.2 p.2.1 p.2.2) := by
  let encA := encProd encParamInput (encProd encWordROMDraftSpendRequest
    (encProd (encWordVOLETraceState d) encWordROMDraftShadowState))
  let encOut := encProd encBits (encProd (encWordVOLETraceState d) encWordROMDraftShadowState)
  have _ := isPPTOn_draftVerifyStep d sdLen comLen rowLen chalLen hsdLen hcomLen hrowLen
    hchalLen expand hexpand chalToIdx hchalToIdx checkRel hcheckRel
  have _ := computableInPolyTime_extractWitnessBitsFromTrace d hsdLen hcomLen hrowLen
    hexpand hdecWit
  have _ := (Decoder.option spendReplyDecoder).computableInPolyTime
  let R := ((ℕ × List Bool) × WordROMDraftSpendRequest ×
      (WordVOLETraceState d × ROMDraftShadowState (List Bool) (List Bool) (List Bool))) ×
    Bool × WordVOLETraceState d
  have _ : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × WordROMDraftSpendRequest ×
          (WordVOLETraceState d × ROMDraftShadowState (List Bool) (List Bool) (List Bool)) =>
        decide (p.2.1.debit < bound p.1.1))
      encA encBool :=
    ComputableInPolyTime.binary_lt' (input := encA)
      (left := fun p => p.2.1.debit) (right := fun p => bound p.1.1)
      (by realize_ppt) (by realize_ppt)
  have hInner : IsOraclePPTOn (Operation := Unit)
      (encProd encUnary (encProd encWordROMDraftSpendRequest
        (encProd (encWordLeafTrace d) (encProd (encWordVOLETraceState d)
          encWordROMDraftShadowState)))) encOut
      (fun r => draftSpendExtractWord d sdLen comLen rowLen expand decWit replyBound
        r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2) :=
    isOraclePPTOn_romDraftWitnessCases
      (encIn := encProd encUnary (encProd encWordROMDraftSpendRequest
        (encProd (encWordLeafTrace d) (encProd (encWordVOLETraceState d)
          encWordROMDraftShadowState))))
      (encOut := encOut)
      (w := fun r : ℕ × WordROMDraftSpendRequest × WordLeafTrace d × WordVOLETraceState d ×
          ROMDraftShadowState (List Bool) (List Bool) (List Bool) =>
        wordROMConservationWitnessDecoder.decode
          (extractWitnessBitsFromTrace d sdLen comLen rowLen expand decWit
            r.1 r.2.2.1 r.2.1.proof))
      (fIssue := fun r _ => pure (encSilentOption encSpendReply none, (r.2.2.2.1, r.2.2.2.2)))
      (fSpend := fun r w => do
        let resp ← List.take (replyBound r.1) <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
            ((), encDraftQuery (.spend ⟨r.2.1.ctx, r.2.1.nullifier, r.2.1.debit,
              r.2.1.changeCommitment, w.oldCredit, w.oldOpening, w.oldRefund, w.signature,
              w.newNullifier, w.newCredit, w.newOpening⟩))
        match (Decoder.option spendReplyDecoder).decode resp with
        | none => pure (encSilentOption encSpendReply none, (r.2.2.2.1, r.2.2.2.2))
        | some rep =>
            pure (resp, (r.2.2.2.1, { r.2.2.2.2 with
              accepted := r.2.2.2.2.accepted ++
                [.spend ⟨r.2.1.ctx, r.2.1.nullifier, r.2.1.debit, rep.refund,
                  r.2.1.changeCommitment⟩] })))
      (by realize_ppt) (by realize_ppt) (by realize_ppt)
  realize_ppt [draftSpendBranchWord]

private theorem isOraclePPTOn_draftSignBranchWord (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (hsdLen : ComputableInPolyTime sdLen encUnary encUnary)
    (hcomLen : ComputableInPolyTime comLen encUnary encUnary)
    (hrowLen : ComputableInPolyTime rowLen encUnary encUnary)
    (hchalLen : ComputableInPolyTime chalLen encUnary encUnary)
    (expand decWit : ℕ → List Bool → List Bool)
    (hexpand : ComputableInPolyTime (fun p : ℕ × List Bool => expand p.1 p.2)
      encParamInput encBits)
    (hdecWit : ComputableInPolyTime (fun p : ℕ × List Bool => decWit p.1 p.2)
      encParamInput encBits)
    (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (hchalToIdx : ComputableInPolyTime (fun p : ℕ × List Bool => chalToIdx p.1 p.2)
      encParamInput (encFinEnum (Fin (2 ^ d))))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (hcheckRel : ComputableInPolyTime
      (fun ⟨⟨n, ck⟩, stmt, cols, uVec, preMsg, chal⟩ =>
        checkRel n ck stmt cols uVec preMsg chal)
      (encProd encParamInput (encProd encBits (encProd (encWordCols d)
        encVOLECheckTail))) encBool)
    (bound : ℕ → ℕ) (hbound : ComputableInPolyTime bound encUnary encNat)
    (replyBound : ℕ → ℕ) (hreplyBound : ComputableInPolyTime replyBound encUnary encUnary) :
    IsOraclePPTOn (Operation := Unit)
      (encProd encParamInput (encProd encBits
        (encProd (encWordVOLETraceState d) encWordROMDraftShadowState)))
      (encProd encBits (encProd (encWordVOLETraceState d) encWordROMDraftShadowState))
      (fun p => draftSignBranchWord d sdLen comLen rowLen chalLen expand decWit chalToIdx checkRel
        bound replyBound p.1 p.2.1 p.2.2) := by
  let encSt := encProd (encWordVOLETraceState d) encWordROMDraftShadowState
  let encIn := encProd encParamInput (encProd encBits encSt)
  let encOut := encProd encBits encSt
  have hsum : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool ×
          (WordVOLETraceState d × ROMDraftShadowState (List Bool) (List Bool) (List Bool)) =>
        wordROMDraftQueryEquiv (wordROMDraftQueryDecoder.decode p.2.1))
      encIn
      (encSum (encProd encBits encBits)
        (encSum encWordROMDraftIssueRequest encWordROMDraftSpendRequest)) :=
    (ComputableInPolyTime.of_eq (f := wordROMDraftQueryEquiv)
      (encOut := encSum (encProd encBits encBits)
        (encSum encWordROMDraftIssueRequest encWordROMDraftSpendRequest))
      fun _ => rfl).comp (wordROMDraftQueryDecoder.computableInPolyTime.comp (by realize_ppt))
  have hagree := isOraclePPTOn_draftAgreeBranchWord d replyBound hreplyBound
  have hissue := isOraclePPTOn_draftIssueBranchWord d sdLen comLen rowLen chalLen hsdLen hcomLen
    hrowLen hchalLen expand decWit hexpand hdecWit chalToIdx hchalToIdx checkRel hcheckRel bound
    hbound replyBound hreplyBound
  have hspend := isOraclePPTOn_draftSpendBranchWord d sdLen comLen rowLen chalLen hsdLen hcomLen
    hrowLen hchalLen expand decWit hexpand hdecWit chalToIdx hchalToIdx checkRel hcheckRel bound
    hbound replyBound hreplyBound
  have hAg : IsOraclePPTOn (Operation := Unit)
      (encProd encIn (encProd encBits encBits)) encOut
      (fun p => draftAgreeBranchWord d replyBound p.1.1.1 p.2.1 p.2.2 p.1.2.2) :=
    hagree.preprocess (by realize_ppt : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool ×
            (WordVOLETraceState d × ROMDraftShadowState (List Bool) (List Bool) (List Bool))) ×
          (List Bool × List Bool) => (p.1.1, p.2, p.1.2.2))
      (encProd encIn (encProd encBits encBits))
      (encProd encParamInput (encProd (encProd encBits encBits) encSt)))
  have hIs : IsOraclePPTOn (Operation := Unit)
      (encProd encIn encWordROMDraftIssueRequest) encOut
      (fun p =>
        let keys := wordPairDecoder.decode p.1.1.2
        draftIssueBranchWord d sdLen comLen rowLen chalLen expand decWit chalToIdx checkRel
          bound replyBound p.1.1.1 keys.1 keys.2 p.2 p.1.2.2) :=
    hissue.preprocess (by realize_ppt : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool ×
            (WordVOLETraceState d × ROMDraftShadowState (List Bool) (List Bool) (List Bool))) ×
          WordROMDraftIssueRequest => (p.1.1, p.2, p.1.2.2))
      (encProd encIn encWordROMDraftIssueRequest)
      (encProd encParamInput (encProd encWordROMDraftIssueRequest encSt)))
  have hSp : IsOraclePPTOn (Operation := Unit)
      (encProd encIn encWordROMDraftSpendRequest) encOut
      (fun p =>
        let keys := wordPairDecoder.decode p.1.1.2
        draftSpendBranchWord d sdLen comLen rowLen chalLen expand decWit chalToIdx checkRel
          bound replyBound p.1.1.1 keys.1 keys.2 p.2 p.1.2.2) :=
    hspend.preprocess (by realize_ppt : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool ×
            (WordVOLETraceState d × ROMDraftShadowState (List Bool) (List Bool) (List Bool))) ×
          WordROMDraftSpendRequest => (p.1.1, p.2, p.1.2.2))
      (encProd encIn encWordROMDraftSpendRequest)
      (encProd encParamInput (encProd encWordROMDraftSpendRequest encSt)))
  exact (IsOraclePPTOn.sumElim hsum hAg (IsOraclePPTOn.sumElimSnd hIs hSp)).of_eq fun p => by
    dsimp only [draftSignBranchWord]
    cases wordROMDraftQueryDecoder.decode p.2.1 <;> rfl

private theorem isOraclePPTOn_romDraftVOLEHandlerWord
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (hsdLen : ComputableInPolyTime sdLen encUnary encUnary)
    (hcomLen : ComputableInPolyTime comLen encUnary encUnary)
    (hrowLen : ComputableInPolyTime rowLen encUnary encUnary)
    (hchalLen : ComputableInPolyTime chalLen encUnary encUnary)
    (expand decWit : ℕ → List Bool → List Bool)
    (hexpand : ComputableInPolyTime (fun p : ℕ × List Bool => expand p.1 p.2)
      encParamInput encBits)
    (hdecWit : ComputableInPolyTime (fun p : ℕ × List Bool => decWit p.1 p.2)
      encParamInput encBits)
    (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (hchalToIdx : ComputableInPolyTime (fun p : ℕ × List Bool => chalToIdx p.1 p.2)
      encParamInput (encFinEnum (Fin (2 ^ d))))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (hcheckRel : ComputableInPolyTime
      (fun ⟨⟨n, ck⟩, stmt, cols, uVec, preMsg, chal⟩ =>
        checkRel n ck stmt cols uVec preMsg chal)
      (encProd encParamInput (encProd encBits (encProd (encWordCols d)
        encVOLECheckTail))) encBool)
    (bound : ℕ → ℕ) (hbound : ComputableInPolyTime bound encUnary encNat)
    (replyBound : ℕ → ℕ) (hreplyBound : ComputableInPolyTime replyBound encUnary encUnary) :
    IsOraclePPTOn (Operation := Unit)
      (Probability.encHandlerCall encParamInput encROMWordOp
        (encProd (encWordVOLETraceState d) encWordROMDraftShadowState))
      (encProd encBits (encProd (encWordVOLETraceState d) encWordROMDraftShadowState))
      (fun x => romDraftVOLEHandlerWord d sdLen comLen rowLen chalLen expand decWit chalToIdx
        checkRel bound replyBound x.1 x.2.1 x.2.2) := by
  have _ := isOraclePPTOn_draftSignBranchWord d sdLen comLen rowLen chalLen hsdLen hcomLen hrowLen
    hchalLen expand decWit hexpand hdecWit chalToIdx hchalToIdx checkRel hcheckRel bound hbound
    replyBound hreplyBound
  have _ := isPPTOn_memoizeLeafWord d hsdLen hcomLen
  have _ := isPPTOn_memoizeFSWord d hcomLen hrowLen hchalLen computableInPolyTime_normDraftStmt
  refine (IsOraclePPTOn.finite_cases (tagEncoding := encROMWordOp)
    (tag := fun x : (ℕ × List Bool) × (ROMWordOp × List Bool) ×
        (WordVOLETraceState d × ROMDraftShadowState (List Bool) (List Bool) (List Bool)) =>
      x.2.1.1)
    (by realize_ppt)
    (branch := fun choice x => match choice with
      | .sign => draftSignBranchWord d sdLen comLen rowLen chalLen expand decWit chalToIdx checkRel
          bound replyBound x.1 x.2.1.2 x.2.2
      | .leaf => do
          let outSt ← ProbOracleComp.sample
            (memoizeLeafWord d sdLen comLen x.1.1 ((wordLeafQueryDecoder d).decode x.2.1.2)
              x.2.2.1.1)
          pure (encProd encBits encBits outSt.1, ((outSt.2, x.2.2.1.2), x.2.2.2))
      | .fs => do
          let outSt ← ProbOracleComp.sample
            (memoizeFSWord d comLen rowLen chalLen normDraftStmt x.1.1
              (wordFSQueryDecoder.decode x.2.1.2) x.2.2.1.2)
          pure (outSt.1, ((x.2.2.1.1, outSt.2), x.2.2.2)))
    fun choice => by cases choice <;> dsimp only <;> realize_ppt).congr fun x _ _ _ => by
      rcases x with ⟨c, ⟨op, arg⟩, st⟩
      cases op <;> rfl

/-- Polynomial constants controlling per-step state growth in
`isOraclePPT_extractedDraftAdversaryWordOfROM`. -/
private structure DraftROPolyConsts where
  qC : ℕ
  qD : ℕ
  pc : ℕ
  pd : ℕ
  dc : ℕ
  dd : ℕ
  rC : ℕ
  rD : ℕ
  agC : ℕ
  agD : ℕ
  spC : ℕ
  spD : ℕ
  sdC : ℕ
  sdD : ℕ
  comC : ℕ
  comD : ℕ
  chC : ℕ
  chD : ℕ
  lfC : ℕ
  lfD : ℕ
  fsC : ℕ
  fsD : ℕ
  fsqC : ℕ
  fsqD : ℕ

private def DraftROPolyConsts.Q (B : DraftROPolyConsts) (a : ℕ × List Bool) : ℕ :=
  B.qC * (a.1 + a.2.length + 2) ^ B.qD

private def DraftROPolyConsts.pDecMax (B : DraftROPolyConsts) (a : ℕ × List Bool) : ℕ :=
  B.pc * ((encParamInput a).length + 1) ^ B.pd

private def DraftROPolyConsts.qDecMax (B : DraftROPolyConsts) (a : ℕ × List Bool) : ℕ :=
  B.dc * (B.Q a + 1) ^ B.dd

private def DraftROPolyConsts.rbMax (B : DraftROPolyConsts) (a : ℕ × List Bool) : ℕ :=
  B.rC * ((encParamInput a).length + 1) ^ B.rD

private def DraftROPolyConsts.agMax (B : DraftROPolyConsts) (a : ℕ × List Bool) : ℕ :=
  B.agC * (B.rbMax a + 1) ^ B.agD

private def DraftROPolyConsts.spMax (B : DraftROPolyConsts) (a : ℕ × List Bool) : ℕ :=
  B.spC * (B.rbMax a + 1) ^ B.spD

private def DraftROPolyConsts.ticketMax (B : DraftROPolyConsts) (a : ℕ × List Bool) : ℕ :=
  2 * B.qDecMax a + 2 * B.agMax a + 4

private def DraftROPolyConsts.stmtMax (B : DraftROPolyConsts) (a : ℕ × List Bool) : ℕ :=
  2 * B.pDecMax a + 4 * B.ticketMax a + 4 * B.qDecMax a + 24

private def DraftROPolyConsts.sdMax (B : DraftROPolyConsts) (a : ℕ × List Bool) : ℕ :=
  B.sdC * ((encParamInput a).length + 1) ^ B.sdD

private def DraftROPolyConsts.comMax (B : DraftROPolyConsts) (a : ℕ × List Bool) : ℕ :=
  B.comC * ((encParamInput a).length + 1) ^ B.comD

private def DraftROPolyConsts.chMax (B : DraftROPolyConsts) (a : ℕ × List Bool) : ℕ :=
  B.chC * ((encParamInput a).length + 1) ^ B.chD

private def DraftROPolyConsts.lfMax (B : DraftROPolyConsts) (a : ℕ × List Bool) : ℕ :=
  B.lfC * (B.Q a + 1) ^ B.lfD

private def DraftROPolyConsts.fsqMax (B : DraftROPolyConsts) (a : ℕ × List Bool) : ℕ :=
  B.fsqC * (B.Q a + 1) ^ B.fsqD

private def DraftROPolyConsts.fsInMax (B : DraftROPolyConsts) (a : ℕ × List Bool) : ℕ :=
  2 * (encParamInput a).length + 16 * (B.stmtMax a + B.qDecMax a + B.fsqMax a) + 64

private def DraftROPolyConsts.fsOutMax (B : DraftROPolyConsts) (a : ℕ × List Bool) : ℕ :=
  B.fsC * (B.fsInMax a + 1) ^ B.fsD

private def DraftROPolyConsts.verMax (B : DraftROPolyConsts) (d : ℕ) (a : ℕ × List Bool) : ℕ :=
  2 ^ d * (2 * (2 * (2 * B.qDecMax a + 2 * B.qDecMax a + 4 * 2 ^ d + 12) +
    2 * (2 * B.sdMax a + 2 * B.comMax a + 2) + 2) + 1) * 2 +
  (2 * (2 * B.fsOutMax a + 2 * B.chMax a + 2) + 1) * 2

private def DraftROPolyConsts.leafStepMax (B : DraftROPolyConsts) (a : ℕ × List Bool) : ℕ :=
  2 * (2 * (2 * B.lfMax a + 2 * (2 * B.sdMax a + 2 * B.comMax a + 2) + 2) + 1)

private def DraftROPolyConsts.fsStepMax (B : DraftROPolyConsts) (a : ℕ × List Bool) : ℕ :=
  2 * (2 * B.fsOutMax a + 2 * B.chMax a + 2) + 1

private def DraftROPolyConsts.shStepMax (B : DraftROPolyConsts) (a : ℕ × List Bool) : ℕ :=
  8 * (B.ticketMax a + B.qDecMax a + B.spMax a + 16)

private def DraftROPolyConsts.maxOut (B : DraftROPolyConsts) (d : ℕ) (a : ℕ × List Bool) : ℕ :=
  2 * (B.verMax d a + B.leafStepMax a + B.fsStepMax a) + 2 * B.shStepMax a + 16

private theorem draftRO_verifyGrowth_le (B : DraftROPolyConsts) (d : ℕ)
    {sdLen comLen rowLen chalLen : ℕ → ℕ}
    (hsd : ∀ n, sdLen n ≤ B.sdC * (n + 1) ^ B.sdD)
    (hcom : ∀ n, comLen n ≤ B.comC * (n + 1) ^ B.comD)
    (hch : ∀ n, chalLen n ≤ B.chC * (n + 1) ^ B.chD)
    (hfs : ∀ p : ℕ × WordFSQuery,
      (encWordFSQuery (canonicalizeFSQuery d (comLen p.1) (rowLen p.1) normDraftStmt p.2)).length
        ≤ B.fsC * ((encProd encUnary encWordFSQuery p).length + 1) ^ B.fsD)
    (a : ℕ × List Bool) {stmt : List Bool} {prf : WordVOLEITHProof}
    (hstmt : stmt.length ≤ B.stmtMax a)
    (hprf : (encWordVOLEITHProof prf).length ≤ B.qDecMax a) :
    voleithVerifyWordGrowth d sdLen comLen rowLen chalLen normDraftStmt a.1 stmt prf ≤
      B.verMax d a := by
  have haLen : a.1 ≤ (encParamInput a).length := by
    dsimp only [encParamInput]
    enc_len [encUnary_apply]
  have hsdA : sdLen a.1 ≤ B.sdMax a := (hsd a.1).trans (by
    dsimp only [DraftROPolyConsts.sdMax]
    gcongr)
  have hcomA : comLen a.1 ≤ B.comMax a := (hcom a.1).trans (by
    dsimp only [DraftROPolyConsts.comMax]
    gcongr)
  have hchA : chalLen a.1 ≤ B.chMax a := (hch a.1).trans (by
    dsimp only [DraftROPolyConsts.chMax]
    gcongr)
  have hfsA : (encWordFSQuery (canonicalizeFSQuery d (comLen a.1) (rowLen a.1) normDraftStmt
      ⟨stmt, prf.iv, prf.coms, prf.dCorr, prf.preMsg⟩)).length ≤ B.fsOutMax a := by
    refine (hfs (a.1, ⟨stmt, prf.iv, prf.coms, prf.dCorr, prf.preMsg⟩)).trans ?_
    dsimp only [DraftROPolyConsts.fsOutMax]
    gcongr B.fsC * ?_ ^ B.fsD
    dsimp only [DraftROPolyConsts.fsInMax]
    enc_len [encWordFSQuery_apply, encWordVOLEITHProof_apply, encUnary_apply] at hprf ⊢
  have hopen : (encList encBits prf.openKeys).length ≤ B.qDecMax a := by
    enc_len [encWordVOLEITHProof_apply] at hprf ⊢
  have hiv : prf.iv.length ≤ B.qDecMax a := by
    enc_len [encWordVOLEITHProof_apply] at hprf ⊢
  dsimp only [voleithVerifyWordGrowth, DraftROPolyConsts.verMax]
  gcongr

/-- Straight-line extraction of any efficient `WordROMDraftConservationAdversary` preserves
`IsOraclePPT` into `IssuerBridge.WordDraftAdversary`. -/
theorem isOraclePPT_extractedDraftAdversaryWordOfROM
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (hsdLen : ComputableInPolyTime sdLen encUnary encUnary)
    (hcomLen : ComputableInPolyTime comLen encUnary encUnary)
    (hrowLen : ComputableInPolyTime rowLen encUnary encUnary)
    (hchalLen : ComputableInPolyTime chalLen encUnary encUnary)
    (expand decWit : ℕ → List Bool → List Bool)
    (hexpand : ComputableInPolyTime (fun p : ℕ × List Bool => expand p.1 p.2)
      encParamInput encBits)
    (hdecWit : ComputableInPolyTime (fun p : ℕ × List Bool => decWit p.1 p.2)
      encParamInput encBits)
    (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (hchalToIdx : ComputableInPolyTime (fun p : ℕ × List Bool => chalToIdx p.1 p.2)
      encParamInput (encFinEnum (Fin (2 ^ d))))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (hcheckRel : ComputableInPolyTime
      (fun ⟨⟨n, ck⟩, stmt, cols, uVec, preMsg, chal⟩ =>
        checkRel n ck stmt cols uVec preMsg chal)
      (encProd encParamInput (encProd encBits (encProd (encWordCols d)
        encVOLECheckTail))) encBool)
    (bound : ℕ → ℕ) (hbound : ComputableInPolyTime bound encUnary encNat)
    (replyBound : ℕ → ℕ) (hreplyBound : ComputableInPolyTime replyBound encUnary encUnary)
    (A : WordROMDraftConservationAdversary) (hA : IsOraclePPT encBits A) :
    IsOraclePPT encBits
      (extractedDraftAdversaryWordOfROM d sdLen comLen rowLen chalLen expand decWit chalToIdx
        checkRel bound replyBound A) := by
  let encSt := encProd (encWordVOLETraceState d) encWordROMDraftShadowState
  obtain ⟨qC, qD, hqb⟩ := hA.query_bounds
  obtain ⟨pc, pd, hkeysBound⟩ := wordPairDecoder.computableInPolyTime.polyBounded_length.exists_le
  obtain ⟨dc, dd, hdecBound⟩ :=
    wordROMDraftQueryDecoder.computableInPolyTime.polyBounded_length.exists_le
  obtain ⟨rC, rD, hrbBound⟩ := hreplyBound.polyBounded_length.exists_le
  obtain ⟨agC, agD, hagBound⟩ :=
    (Decoder.option issueAgreementDecoder).computableInPolyTime.polyBounded_length.exists_le
  obtain ⟨spC, spD, hspBound⟩ :=
    (Decoder.option spendReplyDecoder).computableInPolyTime.polyBounded_length.exists_le
  obtain ⟨sdC, sdD, hsdBound⟩ := hsdLen.polyBounded_length.exists_le
  obtain ⟨comC, comD, hcomBound⟩ := hcomLen.polyBounded_length.exists_le
  obtain ⟨chC, chD, hchBound⟩ := hchalLen.polyBounded_length.exists_le
  obtain ⟨lfC, lfD, hlfBound⟩ :=
    (wordLeafQueryDecoder d).computableInPolyTime.polyBounded_length.exists_le
  obtain ⟨fsqC, fsqD, hfsqBound⟩ :=
    wordFSQueryDecoder.computableInPolyTime.polyBounded_length.exists_le
  have hcanonFS : ComputableInPolyTime
      (fun p : ℕ × WordFSQuery =>
        canonicalizeFSQuery d (comLen p.1) (rowLen p.1) normDraftStmt p.2)
      (encProd encUnary encWordFSQuery) encWordFSQuery :=
    computableInPolyTime_canonicalizeFSQuery (d := d) (by realize_ppt) (by realize_ppt)
      computableInPolyTime_normDraftStmt (by realize_ppt)
  obtain ⟨fsC, fsD, hfsBound⟩ := hcanonFS.polyBounded_length.exists_le
  let B : DraftROPolyConsts :=
    ⟨qC, qD, pc, pd, dc, dd, rC, rD, agC, agD, spC, spD, sdC, sdD, comC, comD, chC, chD,
      lfC, lfD, fsC, fsD, fsqC, fsqD⟩
  have hsdN : ∀ n, sdLen n ≤ B.sdC * (n + 1) ^ B.sdD := fun n => by
    simpa [encUnary_apply] using hsdBound n
  have hcomN : ∀ n, comLen n ≤ B.comC * (n + 1) ^ B.comD := fun n => by
    simpa [encUnary_apply] using hcomBound n
  have hchN : ∀ n, chalLen n ≤ B.chC * (n + 1) ^ B.chD := fun n => by
    simpa [encUnary_apply] using hchBound n
  have hrbN : ∀ n, replyBound n ≤ B.rC * (n + 1) ^ B.rD := fun n => by
    simpa [encUnary_apply] using hrbBound n
  have hHandler := isOraclePPTOn_romDraftVOLEHandlerWord d sdLen comLen rowLen chalLen hsdLen
    hcomLen hrowLen hchalLen expand decWit hexpand hdecWit chalToIdx hchalToIdx checkRel hcheckRel
    bound hbound replyBound hreplyBound
  let inv : (ℕ × List Bool) → ℕ →
      WordVOLETraceState d × ROMDraftShadowState (List Bool) (List Bool) (List Bool) → Prop :=
    fun a _ st =>
      WordTraceLenInv d sdLen comLen rowLen chalLen normDraftStmt a.1 st.1 ∧
        ∀ t ∈ st.2.pending, (encAgreedTicket t).length ≤ B.ticketMax a
  let initSt : WordVOLETraceState d ×
      ROMDraftShadowState (List Bool) (List Bool) (List Bool) :=
    (([], []), ⟨[], [], []⟩)
  have hrun := hA.on.run_interpret_preprocess_open_of_budget (input := encParamInput)
    (operationEncoding := encROMWordOp) (stateEncoding := encSt)
    (handler := romDraftVOLEHandlerWord d sdLen comLen rowLen chalLen expand decWit chalToIdx
      checkRel bound replyBound)
    (prepare := id) (initial := fun _ => initSt)
    (budget := fun a => B.Q a) (growth := fun a => B.maxOut d a) ComputableInPolyTime.id' hHandler
    (ComputableInPolyTime.const initSt)
    (by
      dsimp only [DraftROPolyConsts.Q, encParamInput]
      fun_prop)
    (fun a => (hqb a.1 a.2).1) (fun a => (hqb a.1 a.2).2) inv
    (fun _ => ⟨by simp [initSt, WordTraceLenInv], fun _ h => by cases h⟩)
    (by
      dsimp only [DraftROPolyConsts.maxOut, DraftROPolyConsts.verMax,
        DraftROPolyConsts.leafStepMax, DraftROPolyConsts.fsStepMax, DraftROPolyConsts.shStepMax,
        DraftROPolyConsts.fsOutMax, DraftROPolyConsts.fsInMax, DraftROPolyConsts.fsqMax,
        DraftROPolyConsts.lfMax, DraftROPolyConsts.chMax, DraftROPolyConsts.comMax,
        DraftROPolyConsts.sdMax, DraftROPolyConsts.stmtMax, DraftROPolyConsts.ticketMax,
        DraftROPolyConsts.spMax, DraftROPolyConsts.agMax, DraftROPolyConsts.rbMax,
        DraftROPolyConsts.qDecMax, DraftROPolyConsts.pDecMax, DraftROPolyConsts.Q]
      growth_poly)
    ?_
  · rw [IsOraclePPT]
    realize_ppt [extractedDraftAdversaryWordOfROM]
  · intro a k req st _ hreqLen ⟨hroInv, hpendMem⟩ res hres
    rcases st with ⟨roSt, sh⟩
    dsimp only at hroInv hpendMem ⊢
    have haLen : a.1 ≤ (encParamInput a).length := by
      dsimp only [encParamInput]
      enc_len [encUnary_apply]
    have hrbA : replyBound a.1 ≤ B.rbMax a := (hrbN a.1).trans (by
      dsimp only [DraftROPolyConsts.rbMax]
      gcongr)
    have hpkLen : (wordPairDecoder.decode a.2).1.length ≤ B.pDecMax a := by
      refine le_trans ?_ ((hkeysBound a.2).trans ?_)
      · dsimp only [encWordPair]
        enc_len
      · dsimp only [DraftROPolyConsts.pDecMax, encParamInput]
        gcongr B.pc * ?_ ^ B.pd
        enc_len [encBits_apply]
    rcases req with ⟨op, arg⟩
    dsimp only at hreqLen
    cases op with
    | sign =>
      have hqdec : (encWordROMDraftQuery (wordROMDraftQueryDecoder.decode arg)).length ≤
          B.qDecMax a :=
        (hdecBound arg).trans (by
          dsimp only [DraftROPolyConsts.qDecMax]
          gcongr B.dc * ?_ ^ B.dd
          enc_len [encBits_apply])
      cases hq : wordROMDraftQueryDecoder.decode arg with
      | agreeIssue ctx hint =>
        simp only [hq, encWordROMDraftQuery, wordROMDraftQueryEquiv,
          Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk,
          encSum_inl, List.length_cons] at hqdec
        supp_cases hres [romDraftVOLEHandlerWord, draftSignBranchWord, hq, draftAgreeBranchWord,
          OracleComp.support] with ⟨resp, hresp, rfl⟩
        rcases hresp with ⟨raw, _, rfl⟩
        cases hdec : (Decoder.option issueAgreementDecoder).decode (raw.take (replyBound a.1)) with
        | none =>
          exact ⟨⟨hroInv, hpendMem⟩, Nat.le_add_right _ _⟩
        | some ag =>
          have hagLen : (encSilentOption encIssueAgreement (some ag)).length ≤ B.agMax a := by
            rw [← hdec]
            refine (hagBound (raw.take (replyBound a.1))).trans ?_
            dsimp only [DraftROPolyConsts.agMax]
            gcongr B.agC * ?_ ^ B.agD
            have htake : (raw.take (replyBound a.1)).length ≤ replyBound a.1 :=
              List.length_take_le _ _
            enc_len [encBits_apply]
          have htick : (encAgreedTicket ⟨ctx, ag.amount⟩).length ≤ B.ticketMax a := by
            dsimp only [DraftROPolyConsts.ticketMax]
            enc_len [encAgreedTicket_apply, encIssueAgreement_apply] at hqdec hagLen ⊢
          have happ := length_encList_append_singleton encAgreedTicket sh.pending ⟨ctx, ag.amount⟩
          refine ⟨⟨hroInv, fun t ht => (List.mem_append.1 ht).elim (hpendMem t)
            fun h => List.mem_singleton.1 h ▸ htick⟩, ?_⟩
          dsimp only [encSt, DraftROPolyConsts.maxOut, DraftROPolyConsts.shStepMax]
          enc_len [encWordROMDraftShadowState_apply]
      | issue ireq =>
        simp only [hq, encWordROMDraftQuery, wordROMDraftQueryEquiv,
          Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk,
          encSum_inr, encSum_inl, List.length_cons] at hqdec
        dsimp only [romDraftVOLEHandlerWord, draftSignBranchWord] at hres
        rw [hq] at hres
        dsimp only [draftIssueBranchWord] at hres
        cases hpen : sh.pending[ireq.ticket]? with
        | none =>
          rw [hpen] at hres
          supp_cases hres [OracleComp.support]
          exact ⟨⟨hroInv, hpendMem⟩, Nat.le_add_right _ _⟩
        | some agreed =>
          rw [hpen] at hres
          have htickA : (encAgreedTicket agreed).length ≤ B.ticketMax a :=
            hpendMem agreed (List.mem_of_getElem? hpen)
          dsimp only at hres
          split_ifs at hres with hcond
          · supp_cases hres [OracleComp.support, ProbOracleComp.support_sample, draftVerifyStep]
              with ⟨vRes, hvMem, hcont⟩
            have hstmtLen : (wordDraftStmt (wordPairDecoder.decode a.2).1
                (.issue ⟨agreed.ctx, agreed.amount, ireq.commitment⟩)).length ≤ B.stmtMax a := by
              dsimp only [wordDraftStmt, DraftROPolyConsts.stmtMax]
              enc_len [encWordROMDraftStmt_apply, encWordROMDraftQueryStmt,
                romDraftQueryStmtEquiv, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
                Equiv.coe_fn_mk, encSum_inl, encROMIssueStatement_apply, encAgreedTicket_apply,
                encWordROMDraftIssueRequest_apply] at htickA hqdec ⊢
            have hprfLen : (encWordVOLEITHProof ireq.proof).length ≤ B.qDecMax a := by
              enc_len [encWordROMDraftIssueRequest_apply] at hqdec ⊢
            obtain ⟨hroInv', hroLen'⟩ := voleithVerifyWord_support_growth d sdLen comLen rowLen
              chalLen expand chalToIdx normDraftStmt normDraftStmt_idem checkRel a.1
              (wordPairDecoder.decode a.2).2
              (wordDraftStmt (wordPairDecoder.decode a.2).1
                (.issue ⟨agreed.ctx, agreed.amount, ireq.commitment⟩))
              ireq.proof roSt hroInv hvMem
            have hvg : voleithVerifyWordGrowth d sdLen comLen rowLen chalLen normDraftStmt a.1
                (wordDraftStmt (wordPairDecoder.decode a.2).1
                  (.issue ⟨agreed.ctx, agreed.amount, ireq.commitment⟩))
                ireq.proof ≤ B.verMax d a :=
              draftRO_verifyGrowth_le B d hsdN hcomN hchN hfsBound a hstmtLen hprfLen
            have hkeep : inv a (k + 1) (vRes.2, sh) ∧
                (encSt (vRes.2, sh)).length ≤ (encSt (roSt, sh)).length + B.maxOut d a := by
              refine ⟨⟨hroInv', hpendMem⟩, ?_⟩
              dsimp only [encSt, DraftROPolyConsts.maxOut]
              rw [length_encProd (enc₁ := encWordVOLETraceState d),
                length_encProd (enc₁ := encWordVOLETraceState d)]
              dsimp only
              omega
            rcases hcont with ⟨_, hcont⟩ | ⟨_, rfl⟩
            · dsimp only [draftIssueExtractWord] at hcont
              cases hw : wordROMConservationWitnessDecoder.decode
                  (extractWitnessBitsFromTrace d sdLen comLen rowLen expand decWit
                    a.1 roSt.1 ireq.proof) with
              | spend ws =>
                rw [hw] at hcont
                supp_cases hcont [OracleComp.support]
                exact hkeep
              | issue wi =>
                rw [hw] at hcont
                supp_cases hcont [OracleComp.support] with ⟨resp, hresp, hfin⟩
                rcases hresp with ⟨raw, _, rfl⟩
                cases hdec : (Decoder.option Decoder.bits).decode (raw.take (replyBound a.1)) with
                | none =>
                  rw [hdec] at hfin
                  supp_cases hfin [OracleComp.support]
                  exact hkeep
                | some _ =>
                  rw [hdec] at hfin
                  supp_cases hfin [OracleComp.support]
                  have happ := length_encList_append_singleton encWordROMConservationQuery
                    sh.accepted (.issue ⟨agreed.ctx, agreed.amount, ireq.commitment⟩)
                  refine ⟨⟨hroInv', hpendMem⟩, ?_⟩
                  dsimp only [encSt, DraftROPolyConsts.maxOut, DraftROPolyConsts.shStepMax]
                  enc_len [encWordROMDraftShadowState_apply, encWordROMConservationQuery,
                    romConservationQueryEquiv, Function.Embedding.trans_apply,
                    Equiv.coe_toEmbedding, Equiv.coe_fn_mk, encSum_inl,
                    encROMIssueStatement_apply, encAgreedTicket_apply,
                    encWordROMDraftIssueRequest_apply] at htickA hqdec happ hroLen' hvg ⊢
            · exact hkeep
          · supp_cases hres [OracleComp.support]
            exact ⟨⟨hroInv, hpendMem⟩, Nat.le_add_right _ _⟩
      | spend sreq =>
        simp only [hq, encWordROMDraftQuery, wordROMDraftQueryEquiv,
          Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk,
          encSum_inr, List.length_cons] at hqdec
        dsimp only [romDraftVOLEHandlerWord, draftSignBranchWord] at hres
        rw [hq] at hres
        dsimp only [draftSpendBranchWord] at hres
        split_ifs at hres with hcond
        · supp_cases hres [OracleComp.support, ProbOracleComp.support_sample, draftVerifyStep]
            with ⟨vRes, hvMem, hcont⟩
          have hstmtLen : (wordDraftStmt (wordPairDecoder.decode a.2).1
              (.spend ⟨sreq.ctx, sreq.nullifier, sreq.debit, sreq.changeCommitment⟩)).length ≤
              B.stmtMax a := by
            dsimp only [wordDraftStmt, DraftROPolyConsts.stmtMax]
            enc_len [encWordROMDraftStmt_apply, encWordROMDraftQueryStmt,
              romDraftQueryStmtEquiv, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
              Equiv.coe_fn_mk, encSum_inr, encROMDraftSpendStatement_apply,
              encWordROMDraftSpendRequest_apply] at hqdec ⊢
          have hprfLen : (encWordVOLEITHProof sreq.proof).length ≤ B.qDecMax a := by
            enc_len [encWordROMDraftSpendRequest_apply] at hqdec ⊢
          obtain ⟨hroInv', hroLen'⟩ := voleithVerifyWord_support_growth d sdLen comLen rowLen
            chalLen expand chalToIdx normDraftStmt normDraftStmt_idem checkRel a.1
            (wordPairDecoder.decode a.2).2
            (wordDraftStmt (wordPairDecoder.decode a.2).1
              (.spend ⟨sreq.ctx, sreq.nullifier, sreq.debit, sreq.changeCommitment⟩))
            sreq.proof roSt hroInv hvMem
          have hvg : voleithVerifyWordGrowth d sdLen comLen rowLen chalLen normDraftStmt a.1
              (wordDraftStmt (wordPairDecoder.decode a.2).1
                (.spend ⟨sreq.ctx, sreq.nullifier, sreq.debit, sreq.changeCommitment⟩))
              sreq.proof ≤ B.verMax d a :=
            draftRO_verifyGrowth_le B d hsdN hcomN hchN hfsBound a hstmtLen hprfLen
          have hkeep : inv a (k + 1) (vRes.2, sh) ∧
              (encSt (vRes.2, sh)).length ≤ (encSt (roSt, sh)).length + B.maxOut d a := by
            refine ⟨⟨hroInv', hpendMem⟩, ?_⟩
            dsimp only [encSt, DraftROPolyConsts.maxOut]
            rw [length_encProd (enc₁ := encWordVOLETraceState d),
              length_encProd (enc₁ := encWordVOLETraceState d)]
            dsimp only
            omega
          rcases hcont with ⟨_, hcont⟩ | ⟨_, rfl⟩
          · dsimp only [draftSpendExtractWord] at hcont
            cases hw : wordROMConservationWitnessDecoder.decode
                (extractWitnessBitsFromTrace d sdLen comLen rowLen expand decWit
                  a.1 roSt.1 sreq.proof) with
            | issue wi =>
              rw [hw] at hcont
              supp_cases hcont [OracleComp.support]
              exact hkeep
            | spend ws =>
              rw [hw] at hcont
              supp_cases hcont [OracleComp.support] with ⟨resp, hresp, hfin⟩
              rcases hresp with ⟨raw, _, rfl⟩
              cases hdec : (Decoder.option spendReplyDecoder).decode
                  (raw.take (replyBound a.1)) with
              | none =>
                rw [hdec] at hfin
                supp_cases hfin [OracleComp.support]
                exact hkeep
              | some rep =>
                rw [hdec] at hfin
                supp_cases hfin [OracleComp.support]
                have hspLen : (encSilentOption encSpendReply (some rep)).length ≤ B.spMax a := by
                  rw [← hdec]
                  refine (hspBound (raw.take (replyBound a.1))).trans ?_
                  dsimp only [DraftROPolyConsts.spMax]
                  gcongr B.spC * ?_ ^ B.spD
                  have htake : (raw.take (replyBound a.1)).length ≤ replyBound a.1 :=
                    List.length_take_le _ _
                  enc_len [encBits_apply]
                have happ := length_encList_append_singleton encWordROMConservationQuery
                  sh.accepted (.spend ⟨sreq.ctx, sreq.nullifier, sreq.debit, rep.refund,
                    sreq.changeCommitment⟩)
                refine ⟨⟨hroInv', hpendMem⟩, ?_⟩
                dsimp only [encSt, DraftROPolyConsts.maxOut, DraftROPolyConsts.shStepMax]
                enc_len [encWordROMDraftShadowState_apply, encWordROMConservationQuery,
                  romConservationQueryEquiv, Function.Embedding.trans_apply,
                  Equiv.coe_toEmbedding, Equiv.coe_fn_mk, encSum_inr,
                  encROMSpendStatement_apply, encSpendReply_apply,
                  encWordROMDraftSpendRequest_apply] at hqdec hspLen happ hroLen' hvg ⊢
          · exact hkeep
        · supp_cases hres [OracleComp.support]
          exact ⟨⟨hroInv, hpendMem⟩, Nat.le_add_right _ _⟩
    | leaf =>
      supp_cases hres [romDraftVOLEHandlerWord, OracleComp.support, ProbOracleComp.support_sample]
        with ⟨outSt, houtSt, rfl⟩
      obtain ⟨hLeafInv', _, _, hLeafLen⟩ := memoizeLeafWord_support d sdLen comLen a.1
        ((wordLeafQueryDecoder d).decode arg) roSt.1 hroInv.1 houtSt
      have hlfA : (encWordLeafQuery d ((wordLeafQueryDecoder d).decode arg)).length ≤
          B.lfMax a := (hlfBound arg).trans (by
        dsimp only [DraftROPolyConsts.lfMax]
        gcongr B.lfC * ?_ ^ B.lfD
        enc_len [encBits_apply])
      have hsdA : sdLen a.1 ≤ B.sdMax a := (hsdN a.1).trans (by
        dsimp only [DraftROPolyConsts.sdMax]
        gcongr)
      have hcomA : comLen a.1 ≤ B.comMax a := (hcomN a.1).trans (by
        dsimp only [DraftROPolyConsts.comMax]
        gcongr)
      refine ⟨⟨⟨hLeafInv', hroInv.2⟩, hpendMem⟩, ?_⟩
      dsimp only [encSt, encWordVOLETraceState, DraftROPolyConsts.maxOut,
        DraftROPolyConsts.leafStepMax]
      enc_len [length_encProd]
    | fs =>
      supp_cases hres [romDraftVOLEHandlerWord, OracleComp.support, ProbOracleComp.support_sample]
        with ⟨outSt, houtSt, rfl⟩
      obtain ⟨hFSInv', _, hFSLen⟩ := memoizeFSWord_support d comLen rowLen chalLen normDraftStmt
        normDraftStmt_idem a.1 (wordFSQueryDecoder.decode arg) roSt.2 hroInv.2 houtSt
      have hfsqA : (encWordFSQuery (wordFSQueryDecoder.decode arg)).length ≤ B.fsqMax a :=
        (hfsqBound arg).trans (by
          dsimp only [DraftROPolyConsts.fsqMax]
          gcongr B.fsqC * ?_ ^ B.fsqD
          enc_len [encBits_apply])
      have hfsA : (encWordFSQuery (canonicalizeFSQuery d (comLen a.1) (rowLen a.1) normDraftStmt
          (wordFSQueryDecoder.decode arg))).length ≤ B.fsOutMax a := by
        refine (hfsBound (a.1, wordFSQueryDecoder.decode arg)).trans ?_
        dsimp only [DraftROPolyConsts.fsOutMax]
        gcongr B.fsC * ?_ ^ B.fsD
        dsimp only [DraftROPolyConsts.fsInMax]
        enc_len [encUnary_apply]
      have hchA : chalLen a.1 ≤ B.chMax a := (hchN a.1).trans (by
        dsimp only [DraftROPolyConsts.chMax]
        gcongr)
      refine ⟨⟨⟨hroInv.1, hFSInv'⟩, hpendMem⟩, ?_⟩
      dsimp only [encSt, encWordVOLETraceState, DraftROPolyConsts.maxOut,
        DraftROPolyConsts.fsStepMax]
      enc_len [length_encProd]

end

end Cslib.Crypto.AnonymousToken
