/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.DraftROBridge
public import CslibFrontier.Crypto.Protocols.AnonymousToken.IssuerBridgePolyTime
public import CslibFrontier.Crypto.Protocols.AnonymousToken.ROBridgePolyTime.Conservation
public import CslibFrontier.Crypto.Protocols.AnonymousToken.ROBridgePolyTime.Core
-- `import all Core`: reads private `memoizeLeafWord_support`, `memoizeFSWord_support`,
--   `eval_voleithVerifyWord_eq`, `eval_memoizeLeafWord_eq`, `eval_memoizeFSWord_eq`,
--   `extractWitnessBitsFromTrace_eq`, and `eval_runState_simulate`, plus unexposed
--   `repWordLeafTrace`, `repWordFSTrace`, `repWordVOLETraceState`, `wordProofToTyped`,
--   `extractWitnessBitsFromTrace`, and `wordFSQueryToTyped`.
-- `import all Conservation`: reads private word witness/request helpers.
-- `import all DraftROBridge`: reads private `ROMDraftShadowState`, `consDraftToExtractedInner`,
--   `romDraftStepAux`, `romDraftUnflaggedStep`, `romDraft_perKey_conservation_le`,
--   `romDraftStepAux_eval_rom`, and `romDraftStepAux_eval_ext`, plus unexposed
--   `extractedDraftAdversaryOfROM`, `runROMUnextractedDraftConservation`, and
--   `romUnextractedDraftConservationExperiment`.
-- `import all IssuerBridgePolyTime`: reads private `computableInPolyTime_requestIssue`,
--   `computableInPolyTime_requestSpend`, `BridgeState`, and `WordReq`.
import all CslibFrontier.Crypto.Protocols.AnonymousToken.ROBridgePolyTime.Core
import all CslibFrontier.Crypto.Protocols.AnonymousToken.ROBridgePolyTime.Conservation
import all CslibFrontier.Crypto.Protocols.AnonymousToken.DraftROBridge
import all CslibFrontier.Crypto.Protocols.AnonymousToken.IssuerBridgePolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.Substitution
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.QueryCount
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.OptionMatch
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.SuppCases

/-!
# Strict-PPT ROM Bridge for `AnonymousToken.DraftROBridge`

Realizes `Cslib.Crypto.AnonymousToken.extractedDraftAdversaryOfROM`
(`CslibFrontier/Crypto/Protocols/AnonymousToken/DraftROBridge.lean`) in the uniform strict
oracle-PPT word calculus (`extractedDraftAdversaryWordOfROM`,
`isOraclePPT_extractedDraftAdversaryWordOfROM`),
proves exact `PMF` law equivalences with `DraftROBridge.extractedDraftAdversaryOfROM` and
`DraftROBridge.runROMUnextractedDraftConservation`, and derives the conditional single-repetition
soundness transfer theorem
`romUnextractedDraftConservationWordGame_succProbability_le_negligible_add_of_soundnessError`
(charging `m_proof` only to `.issue`/`.spend` proof calls, not `.agreeIssue`; multi-repetition
soundness remains open under #7068).
-/

namespace Cslib.Crypto.AnonymousToken

open Cslib.Crypto.Protocols.VOLE
open IssuerBridge
open Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

public section

@[expose] section

/-! ## Section 1: Draft ROM encodings, total decoders, and statement normalizer -/

section DraftROMEncodings

/-- Binary encoding of a public pre-refund ROM spend statement. -/
enc_structure encROMDraftSpendStatement :
    ROMDraftSpendStatement (List Bool) (List Bool) (List Bool) where
  ctx : encBits, nullifier : encBits, debit : encNat, changeCommitment : encBits

end DraftROMEncodings

attribute [fun_prop] encROMDraftSpendStatement_ctx_polyTime
  encROMDraftSpendStatement_nullifier_polyTime encROMDraftSpendStatement_debit_polyTime
  encROMDraftSpendStatement_changeCommitment_polyTime encROMDraftSpendStatement_mk_polyTime

section DraftROMEncodings2

/-- Total decoder for `encROMDraftSpendStatement`. -/
def romDraftSpendStatementDecoder : Decoder encROMDraftSpendStatement :=
  (Decoder.pair Decoder.bits
      (Decoder.pair Decoder.bits (Decoder.pair Decoder.nat Decoder.bits))).map
    (fun (ctx, nf, deb, cc) => ⟨ctx, nf, deb, cc⟩)
    (fun r => (r.ctx, r.nullifier, r.debit, r.changeCommitment))
    (fun _ => rfl)
    (fun (ctx, nf, deb, cc) => (encROMDraftSpendStatement_apply ⟨ctx, nf, deb, cc⟩).symm)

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
  right_inv q := by cases q <;> rfl

/-- Tagged sum encoding of `ROMDraftQueryStmt` on bit strings. -/
abbrev encWordROMDraftQueryStmt :
    ROMDraftQueryStmt (List Bool) (List Bool) (List Bool) ↪ List Bool :=
  romDraftQueryStmtEquiv.toEmbedding.trans
    (encSum encROMIssueStatement encROMDraftSpendStatement)

/-- Total decoder for `encWordROMDraftQueryStmt`. -/
def wordROMDraftQueryStmtDecoder : Decoder encWordROMDraftQueryStmt :=
  (Decoder.sum romIssueStatementDecoder romDraftSpendStatementDecoder).map
    romDraftQueryStmtEquiv.symm romDraftQueryStmtEquiv romDraftQueryStmtEquiv.left_inv
    (fun s => by cases s <;> rfl)

/-- Binary encoding of `ROMDraftStmt` pairing a public key and a draft query statement. -/
enc_structure encWordROMDraftStmt :
    ROMDraftStmt (List Bool) (List Bool) (List Bool) (List Bool) where
  publicKey : encBits, query : encWordROMDraftQueryStmt

end DraftROMEncodings2

attribute [fun_prop] encWordROMDraftStmt_publicKey_polyTime encWordROMDraftStmt_query_polyTime
  encWordROMDraftStmt_mk_polyTime

/-- Total decoder for `encWordROMDraftStmt`. -/
def wordROMDraftStmtDecoder : Decoder encWordROMDraftStmt :=
  (Decoder.pair Decoder.bits wordROMDraftQueryStmtDecoder).map
    (fun (pk, q) => ⟨pk, q⟩)
    (fun s => (s.publicKey, s.query))
    (fun _ => rfl)
    (fun (pk, q) => (encWordROMDraftStmt_apply ⟨pk, q⟩).symm)

section WordDraftQueryTypes

/-- Word-encoded draft issue request pairing ticket, commitment, and a `WordVOLEITHProof`. -/
structure WordROMDraftIssueRequest where
  /-- Agreement ticket index allocated by `.agreeIssue`. -/
  ticket : ℕ
  /-- Note commitment word. -/
  commitment : List Bool
  /-- Arbitrary-length word-level VOLEitH proof. -/
  proof : WordVOLEITHProof
  deriving DecidableEq

/-- Binary encoding of `WordROMDraftIssueRequest`. -/
enc_structure encWordROMDraftIssueRequest : WordROMDraftIssueRequest where
  ticket : encNat, commitment : encBits, proof : encWordVOLEITHProof

/-- Word-encoded draft spend request pairing pre-refund public fields and a `WordVOLEITHProof`. -/
structure WordROMDraftSpendRequest where
  /-- Issuer context word. -/
  ctx : List Bool
  /-- Spent input nullifier word. -/
  nullifier : List Bool
  /-- Debited amount. -/
  debit : ℕ
  /-- Change commitment word. -/
  changeCommitment : List Bool
  /-- Arbitrary-length word-level VOLEitH proof. -/
  proof : WordVOLEITHProof
  deriving DecidableEq

/-- Binary encoding of `WordROMDraftSpendRequest`. -/
enc_structure encWordROMDraftSpendRequest : WordROMDraftSpendRequest where
  ctx : encBits, nullifier : encBits, debit : encNat, changeCommitment : encBits,
  proof : encWordVOLEITHProof

end WordDraftQueryTypes

attribute [fun_prop] encWordROMDraftIssueRequest_ticket_polyTime
  encWordROMDraftIssueRequest_commitment_polyTime encWordROMDraftIssueRequest_proof_polyTime
  encWordROMDraftIssueRequest_mk_polyTime
attribute [fun_prop] encWordROMDraftSpendRequest_ctx_polyTime
  encWordROMDraftSpendRequest_nullifier_polyTime encWordROMDraftSpendRequest_debit_polyTime
  encWordROMDraftSpendRequest_changeCommitment_polyTime
  encWordROMDraftSpendRequest_proof_polyTime encWordROMDraftSpendRequest_mk_polyTime

/-- Total decoder for `encWordROMDraftIssueRequest`. -/
def wordROMDraftIssueRequestDecoder : Decoder encWordROMDraftIssueRequest :=
  (Decoder.pair Decoder.nat (Decoder.pair Decoder.bits wordVOLEITHProofDecoder)).map
    (fun (t, com, prf) => ⟨t, com, prf⟩)
    (fun r => (r.ticket, r.commitment, r.proof))
    (fun _ => rfl)
    (fun (t, com, prf) => (encWordROMDraftIssueRequest_apply ⟨t, com, prf⟩).symm)

/-- Total decoder for `encWordROMDraftSpendRequest`. -/
def wordROMDraftSpendRequestDecoder : Decoder encWordROMDraftSpendRequest :=
  (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits (Decoder.pair Decoder.nat
      (Decoder.pair Decoder.bits wordVOLEITHProofDecoder)))).map
    (fun (ctx, nf, deb, cc, prf) => ⟨ctx, nf, deb, cc, prf⟩)
    (fun r => (r.ctx, r.nullifier, r.debit, r.changeCommitment, r.proof))
    (fun _ => rfl)
    (fun (ctx, nf, deb, cc, prf) =>
      (encWordROMDraftSpendRequest_apply ⟨ctx, nf, deb, cc, prf⟩).symm)

/-- Word-level client query for the unextracted ROM draft-issuer conservation game. -/
inductive WordROMDraftQuery where
  /-- Out-of-band issuance balance negotiation `(ctx, hint)`. -/
  | agreeIssue (ctx hint : List Bool)
  /-- Agreed-ticket issuance submission with a word-level VOLEitH proof. -/
  | issue (req : WordROMDraftIssueRequest)
  /-- Pre-refund spend submission with a word-level VOLEitH proof. -/
  | spend (req : WordROMDraftSpendRequest)
  deriving DecidableEq

/-- Equivalence between `WordROMDraftQuery` and a nested sum for encoding and total decoding. -/
def wordROMDraftQueryEquiv :
    WordROMDraftQuery ≃
      (List Bool × List Bool) ⊕ (WordROMDraftIssueRequest ⊕ WordROMDraftSpendRequest) where
  toFun
    | .agreeIssue ctx hint => .inl (ctx, hint)
    | .issue r => .inr (.inl r)
    | .spend r => .inr (.inr r)
  invFun
    | .inl p => .agreeIssue p.1 p.2
    | .inr (.inl r) => .issue r
    | .inr (.inr r) => .spend r
  left_inv q := by cases q <;> rfl
  right_inv s := by rcases s with p | r | r <;> rfl

/-- Sum encoding of `WordROMDraftQuery` on bit strings. -/
abbrev encWordROMDraftQuery : WordROMDraftQuery ↪ List Bool :=
  wordROMDraftQueryEquiv.toEmbedding.trans
    (encSum (encProd encBits encBits)
      (encSum encWordROMDraftIssueRequest encWordROMDraftSpendRequest))

/-- Total decoder for `encWordROMDraftQuery`. -/
def wordROMDraftQueryDecoder : Decoder encWordROMDraftQuery :=
  (Decoder.sum (Decoder.pair Decoder.bits Decoder.bits)
      (Decoder.sum wordROMDraftIssueRequestDecoder wordROMDraftSpendRequestDecoder)).map
    wordROMDraftQueryEquiv.symm wordROMDraftQueryEquiv wordROMDraftQueryEquiv.left_inv
    (fun s => by rcases s with p | r | r <;> rfl)

/-- Lift a `WordROMDraftQuery` into a typed `ROMDraftQuery`. -/
def wordROMDraftQueryToTyped (d comLen rowLen : ℕ) :
    WordROMDraftQuery →
      ROMDraftQuery (List Bool) (List Bool) (List Bool) d comLen rowLen
        (List Bool) (List Bool) (List Bool) (List Bool)
  | .agreeIssue ctx hint => .agreeIssue ctx hint
  | .issue r => .issue ⟨r.ticket, r.commitment, wordProofToTyped d comLen rowLen r.proof⟩
  | .spend r => .spend
      ⟨r.ctx, r.nullifier, r.debit, r.changeCommitment, wordProofToTyped d comLen rowLen r.proof⟩

/-- Encode a dependent `romDraftReply` value as an encoded option word. -/
def encROMDraftReplyFor {d comLen rowLen : ℕ} :
    (q : ROMDraftQuery (List Bool) (List Bool) (List Bool) d comLen rowLen
      (List Bool) (List Bool) (List Bool) (List Bool)) →
      romDraftReply (List Bool) q → List Bool
  | .agreeIssue _ _, r => encSilentOption encIssueAgreement r
  | .issue _, r => encSilentOption encBits r
  | .spend _, r => encSilentOption encSpendReply r

/-- Uniform word-level unextracted ROM draft-issuer credit-conservation adversary. -/
abbrev WordROMDraftConservationAdversary :=
  ℕ → List Bool → WordOracleComp ROMWordOp (List Bool)

/-- Fix the commitment-key component `ck` of a word-level draft-conservation adversary. -/
def WordROMDraftConservationAdversary.atKey (A : WordROMDraftConservationAdversary)
    (ck : List Bool) : ℕ → List Bool → WordOracleComp ROMWordOp (List Bool) :=
  fun n pk => A n (encWordPair (pk, ck))

/-- Per-call verification cost on `(ROMWordOp, List Bool)`, charging `1` only to `.sign` calls
that decode to `.issue` or `.spend` (`0` to `.agreeIssue`, `.leaf`, and `.fs`). -/
def romWordDraftVerifyCost (q : ROMWordOp × List Bool) : ℕ :=
  match q.1 with
  | .sign =>
      match wordROMDraftQueryDecoder.decode q.2 with
      | .agreeIssue _ _ => 0
      | .issue _ => 1
      | .spend _ => 1
  | .leaf => 0
  | .fs => 0

/-- Per-call total draft-request cost on `(ROMWordOp, List Bool)`, charging `1` to every `.sign`
call and `0` to `.leaf` / `.fs`. -/
abbrev romWordDraftAllCost (q : ROMWordOp × List Bool) : ℕ :=
  romWordOpCost .sign q

/-- Total decoder for `encIssueAgreement`. -/
def issueAgreementDecoder : Decoder encIssueAgreement :=
  (Decoder.pair Decoder.nat Decoder.nat).map
    (fun (t, a) => ⟨t, a⟩)
    (fun r => (r.ticket, r.amount))
    (fun _ => rfl)
    (fun (t, a) => (encIssueAgreement_apply ⟨t, a⟩).symm)

/-- Total decoder for `encSpendReply`. -/
def spendReplyDecoder : Decoder encSpendReply :=
  (Decoder.pair Decoder.nat Decoder.bits).map
    (fun (r, s) => ⟨r, s⟩)
    (fun x => (x.refund, x.signature))
    (fun _ => rfl)
    (fun (r, s) => (encSpendReply_apply ⟨r, s⟩).symm)

/-- Canonical `ROMDraftStmt` bit-string constructor. -/
def wordDraftStmt (pk : List Bool)
    (q : ROMDraftQueryStmt (List Bool) (List Bool) (List Bool)) : List Bool :=
  encWordROMDraftStmt ⟨pk, q⟩

/-- Canonical bit-string normalizer for `ROMDraftStmt`: decode via `wordROMDraftStmtDecoder` and
re-encode. -/
private def normDraftConsStmt : List Bool → List Bool :=
  fun w => encWordROMDraftStmt (wordROMDraftStmtDecoder.decode w)

private theorem normDraftConsStmt_idem (w : List Bool) :
    normDraftConsStmt (normDraftConsStmt w) = normDraftConsStmt w := by
  dsimp only [normDraftConsStmt]
  rw [wordROMDraftStmtDecoder.decode_enc]

private theorem computableInPolyTime_normDraftConsStmt :
    ComputableInPolyTime normDraftConsStmt encBits encBits :=
  ComputableInPolyTime.encoding_comp wordROMDraftStmtDecoder.computableInPolyTime

private theorem computableInPolyTime_wordDraftStmt {α : Type} {encIn : α ↪ List Bool}
    {pk : α → List Bool} {q : α → ROMDraftQueryStmt (List Bool) (List Bool) (List Bool)}
    (hpk : ComputableInPolyTime pk encIn encBits)
    (hq : ComputableInPolyTime q encIn encWordROMDraftQueryStmt) :
    ComputableInPolyTime (fun a => wordDraftStmt (pk a) (q a)) encIn encBits :=
  ComputableInPolyTime.encoding_comp (encWordROMDraftStmt_mk_polyTime hpk hq)

attribute [local fun_prop] computableInPolyTime_normDraftConsStmt computableInPolyTime_wordDraftStmt
  computableInPolyTime_canonicalizeFSQuery

section ShadowStateEncoding

/-- Word-level shadow state mirroring `DraftROBridge.ROMDraftShadowState`. -/
structure WordROMDraftShadowState where
  /-- Pending ticket agreements (`(ctx, amount)` pairs). -/
  pending : List (AgreedTicket (List Bool))
  /-- Consumed ticket indices. -/
  consumed : List ℕ
  /-- Accepted issuance and spend transcripts. -/
  accepted : List (ROMConservationQuery (List Bool) (List Bool) (List Bool))
  deriving DecidableEq

/-- Binary encoding of `WordROMDraftShadowState` over bit strings. -/
enc_structure encWordROMDraftShadowState : WordROMDraftShadowState where
  pending : (encList encAgreedTicket), consumed : (encList encNat),
  accepted : (encList encWordROMConservationQuery)

end ShadowStateEncoding

attribute [fun_prop] encWordROMDraftShadowState_pending_polyTime
  encWordROMDraftShadowState_consumed_polyTime encWordROMDraftShadowState_accepted_polyTime
  encWordROMDraftShadowState_mk_polyTime

private theorem computableInPolyTime_romHasSpentNullifier :
    ComputableInPolyTime
      (fun p : List (ROMConservationQuery (List Bool) (List Bool) (List Bool)) ×
          List Bool × List Bool =>
        romHasSpentNullifier p.1 p.2.1 p.2.2)
      (encProd (encList encWordROMConservationQuery) encWordPair) encBool := by
  let test :
      (List (ROMConservationQuery (List Bool) (List Bool) (List Bool)) × List Bool × List Bool) →
        ROMConservationQuery (List Bool) (List Bool) (List Bool) → Bool := fun p q =>
    match q with
    | .issue _ => false
    | .spend s => decide (s.ctx = p.2.1 ∧ s.nullifier = p.2.2)
  have htest :
      ComputableInPolyTime (fun x :
          (List (ROMConservationQuery (List Bool) (List Bool) (List Bool)) ×
            List Bool × List Bool) ×
          ROMConservationQuery (List Bool) (List Bool) (List Bool) => test x.1 x.2)
        (encProd (encProd (encList encWordROMConservationQuery) encWordPair)
          encWordROMConservationQuery) encBool := by
    refine (computableInPolyTime_romConsQueryElim
      (γ := (List (ROMConservationQuery (List Bool) (List Bool) (List Bool)) ×
          List Bool × List Bool) ×
        ROMConservationQuery (List Bool) (List Bool) (List Bool))
      Prod.snd
      (fun _ _ => false)
      (fun p qs => decide (qs.ctx = p.1.2.1 ∧ qs.nullifier = p.1.2.2))
      (.snd (encProd (encList encWordROMConservationQuery) encWordPair)
        encWordROMConservationQuery)
      (ComputableInPolyTime.const false) ?_).of_enc_eq fun ⟨p, q⟩ => by
        cases q <;> rfl
    fun_prop
  have hfind := ComputableInPolyTime.findWithInput (test := test)
    (list := fun p => p.1) (.fst _ _) htest
  exact (ComputableInPolyTime.optionIsSome hfind).of_enc_eq fun ⟨qs, ctx, nf⟩ => by
    dsimp only
    suffices h : romHasSpentNullifier qs ctx nf =
        (List.find? (test (qs, ctx, nf)) qs).isSome from congrArg encBool h
    dsimp only [romHasSpentNullifier]
    induction qs with
    | nil => rfl
    | cons q l ih =>
      cases q with
      | issue _ => simpa only [List.any_cons, List.find?_cons, test, Bool.false_or] using ih
      | spend s =>
        by_cases hc : s.ctx = ctx <;> by_cases hn : s.nullifier = nf
        · simp only [List.any_cons, List.find?_cons, test, hc, hn, and_self, decide_true,
            Bool.true_or, Option.isSome_some]
        · simp only [List.any_cons, List.find?_cons, test, hc, hn, decide_false, and_false,
            Bool.false_or]
          exact ih
        · simp only [List.any_cons, List.find?_cons, test, hc, hn, decide_false, false_and,
            Bool.false_or]
          exact ih
        · simp only [List.any_cons, List.find?_cons, test, hc, hn, decide_false, and_self,
            Bool.false_or]
          exact ih

end

end

public section

attribute [local fun_prop] computableInPolyTime_normDraftConsStmt computableInPolyTime_wordDraftStmt
  computableInPolyTime_canonicalizeFSQuery computableInPolyTime_romHasSpentNullifier

private theorem computableInPolyTime_listAppend_funProp {α γ : Type}
    {encA : α ↪ List Bool} {encIn : γ ↪ List Bool} {xs ys : γ → List α}
    (hxs : ComputableInPolyTime xs encIn (encList encA))
    (hys : ComputableInPolyTime ys encIn (encList encA)) :
    ComputableInPolyTime (fun p => xs p ++ ys p) encIn (encList encA) :=
  (ComputableInPolyTime.listAppend encA).comp (hxs.prod hys)

private theorem computableInPolyTime_encDraftAgreeQuery :
    ComputableInPolyTime
      (fun p : List Bool × List Bool => encDraftQuery (.agreeIssue p.1 p.2))
      (encProd encBits encBits) encBits :=
  ((ComputableInPolyTime.const (encOut := encBits) [false]).bitsAppend
    (ComputableInPolyTime.encoding_comp
      (@ComputableInPolyTime.id' _ (encProd encBits encBits)))).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_encDraftIssueQuery :
    ComputableInPolyTime
      (fun r : DraftIssueRequest (List Bool) (List Bool) (List Bool) => encDraftQuery (.issue r))
      encDraftIssueRequest encBits :=
  ((ComputableInPolyTime.const (encOut := encBits) [true, false]).bitsAppend
    (ComputableInPolyTime.encoding_comp
      (@ComputableInPolyTime.id' _ encDraftIssueRequest))).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_encDraftSpendQuery :
    ComputableInPolyTime
      (fun r : DraftSpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) =>
        encDraftQuery (.spend r))
      encDraftSpendRequest encBits :=
  ((ComputableInPolyTime.const (encOut := encBits) [true, true]).bitsAppend
    (ComputableInPolyTime.encoding_comp
      (@ComputableInPolyTime.id' _ encDraftSpendRequest))).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_romDraftQueryStmt_issue :
    ComputableInPolyTime
      (fun r : ROMIssueStatement (List Bool) (List Bool) =>
        ROMDraftQueryStmt.issue (Nullifier := List Bool) (Commitment := List Bool) r)
      encROMIssueStatement encWordROMDraftQueryStmt :=
  (wordROMDraftQueryStmtDecoder.computableInPolyTime.comp
    ((ComputableInPolyTime.const (encOut := encBits) [false]).bitsAppend
      (ComputableInPolyTime.encoding_comp
        (@ComputableInPolyTime.id' _ encROMIssueStatement)))).of_enc_eq fun r =>
    (congrArg encWordROMDraftQueryStmt (wordROMDraftQueryStmtDecoder.decode_enc (.issue r))).symm

private theorem computableInPolyTime_romDraftQueryStmt_spend :
    ComputableInPolyTime
      (fun r : ROMDraftSpendStatement (List Bool) (List Bool) (List Bool) =>
        ROMDraftQueryStmt.spend (Nullifier := List Bool) (Commitment := List Bool) r)
      encROMDraftSpendStatement encWordROMDraftQueryStmt :=
  (wordROMDraftQueryStmtDecoder.computableInPolyTime.comp
    ((ComputableInPolyTime.const (encOut := encBits) [true]).bitsAppend
      (ComputableInPolyTime.encoding_comp
        (@ComputableInPolyTime.id' _ encROMDraftSpendStatement)))).of_enc_eq fun r =>
    (congrArg encWordROMDraftQueryStmt (wordROMDraftQueryStmtDecoder.decode_enc (.spend r))).symm

private theorem computableInPolyTime_romConsQuery_issue :
    ComputableInPolyTime
      (fun r : ROMIssueStatement (List Bool) (List Bool) =>
        ROMConservationQuery.issue (Nullifier := List Bool) (Commitment := List Bool) r)
      encROMIssueStatement encWordROMConservationQuery :=
  (wordROMConservationQueryDecoder.computableInPolyTime.comp
    ((ComputableInPolyTime.const (encOut := encBits) [false]).bitsAppend
      (ComputableInPolyTime.encoding_comp
        (@ComputableInPolyTime.id' _ encROMIssueStatement)))).of_enc_eq fun r =>
    (congrArg encWordROMConservationQuery
      (wordROMConservationQueryDecoder.decode_enc (.issue r))).symm

private theorem computableInPolyTime_romConsQuery_spend :
    ComputableInPolyTime
      (fun r : ROMSpendStatement (List Bool) (List Bool) (List Bool) =>
        ROMConservationQuery.spend (Nullifier := List Bool) (Commitment := List Bool) r)
      encROMSpendStatement encWordROMConservationQuery :=
  (wordROMConservationQueryDecoder.computableInPolyTime.comp
    ((ComputableInPolyTime.const (encOut := encBits) [true]).bitsAppend
      (ComputableInPolyTime.encoding_comp
        (@ComputableInPolyTime.id' _ encROMSpendStatement)))).of_enc_eq fun r =>
    (congrArg encWordROMConservationQuery
      (wordROMConservationQueryDecoder.decode_enc (.spend r))).symm

attribute [local fun_prop] computableInPolyTime_listAppend_funProp
  computableInPolyTime_encDraftAgreeQuery computableInPolyTime_encDraftIssueQuery
  computableInPolyTime_encDraftSpendQuery computableInPolyTime_romDraftQueryStmt_issue
  computableInPolyTime_romDraftQueryStmt_spend computableInPolyTime_romConsQuery_issue
  computableInPolyTime_romConsQuery_spend

/-! ## Section 2: Straight-line word extractor and strict oracle-PPT certificate -/

private noncomputable def draftConsVerifyStep (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (n : ℕ) (keysWord : List Bool)
    (stmt : ROMDraftQueryStmt (List Bool) (List Bool) (List Bool))
    (prf : WordVOLEITHProof) (roSt : WordVOLETraceState d) :
    ProbComp (Bool × WordVOLETraceState d) :=
  voleithVerifyWord d sdLen comLen rowLen chalLen expand chalToIdx normDraftConsStmt checkRel
    n ((Decoder.bits.pair Decoder.bits).decode keysWord).2
    (wordDraftStmt ((Decoder.bits.pair Decoder.bits).decode keysWord).1 stmt)
    prf roSt

private theorem isOraclePPTOn_draftConsVerifyStep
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
      (encProd encParamInput (encProd encBits (encProd (encWordCols d) encVOLECheckTail)))
      encBool) :
    IsOraclePPTOn (Operation := Unit)
      (encProd encParamInput (encProd (encProd encWordROMDraftQueryStmt encWordVOLEITHProof)
        (encWordVOLETraceState d)))
      (encProd encBool (encWordVOLETraceState d))
      (fun p => ProbOracleComp.sample
        (draftConsVerifyStep d sdLen comLen rowLen chalLen expand chalToIdx checkRel
          p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2)) := by
  have hcheckRel' : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool × (Fin d → List Bool) ×
          List Bool × List Bool × List Bool =>
        checkRel p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      (encProd encParamInput (encProd encBits (encProd (encWordCols d) encVOLECheckTail)))
      encBool :=
    hcheckRel.of_enc_eq fun ⟨⟨_, _⟩, _, _, _, _, _⟩ => rfl
  have hraw := (isPPTOn_voleithVerifyWord d hsdLen hcomLen hrowLen hchalLen hexpand hchalToIdx
    computableInPolyTime_normDraftConsStmt hcheckRel').isOraclePPTOn (Operation := Unit)
  ppt [draftConsVerifyStep]

private abbrev WordROMDraftState (d : ℕ) :=
  WordVOLETraceState d × WordROMDraftShadowState

private def draftAgreeBranchWord (d : ℕ) (agreeCap : ℕ → ℕ → ℕ → ℕ)
    (caller : ℕ × List Bool) (ctx hint : List Bool) (st : WordROMDraftState d) :
    WordOracleComp Unit (List Bool × WordROMDraftState d) := do
  let cap := agreeCap caller.1 ctx.length hint.length
  let resp ← List.take (cap + 1) <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
      ((), encDraftQuery (.agreeIssue ctx hint))
  let sh' := match (Decoder.option issueAgreementDecoder).decode resp with
    | none => st.2
    | some ag => { st.2 with pending := st.2.pending ++ [⟨ctx, ag.amount⟩] }
  pure (resp, (st.1, sh'))

private theorem isOraclePPTOn_draftAgreeBranchWord (d : ℕ)
    (agreeCap : ℕ → ℕ → ℕ → ℕ)
    (hagreeCap : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => agreeCap p.1.1 p.1.2 p.2)
      (encProd encNatPair encUnary) encUnary) :
    IsOraclePPTOn (Operation := Unit)
      (encProd encParamInput (encProd (encProd encBits encBits) (encProd (encWordVOLETraceState d)
        encWordROMDraftShadowState)))
      (encProd encBits (encProd (encWordVOLETraceState d) encWordROMDraftShadowState))
      (fun p => draftAgreeBranchWord d agreeCap p.1 p.2.1.1 p.2.1.2 p.2.2) := by
  have hcapArg : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (List Bool × List Bool) × WordROMDraftState d =>
        ((p.1.1, p.2.1.1.length), p.2.1.2.length))
      (encProd encParamInput (encProd (encProd encBits encBits) (encProd (encWordVOLETraceState d)
        encWordROMDraftShadowState)))
      (encProd encNatPair encUnary) := by fun_prop
  have hcapF : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (List Bool × List Bool) × WordROMDraftState d =>
        agreeCap p.1.1 p.2.1.1.length p.2.1.2.length + 1)
      (encProd encParamInput (encProd (encProd encBits encBits) (encProd (encWordVOLETraceState d)
        encWordROMDraftShadowState)))
      encUnary :=
    ComputableInPolyTime.unary_add.comp
      ((hagreeCap.comp hcapArg).prod (.const (encOut := encUnary) 1))
  dsimp only [draftAgreeBranchWord]
  option_match_to_elim
  refine IsOraclePPTOn.bind_with
    (IsOraclePPTOn.query_take () (computableInPolyTime_encDraftAgreeQuery.comp (by fun_prop))
      hcapF) ?_
  ppt

private def draftIssueForwardWord (d : ℕ) (sigBound : ℕ → ℕ → ℕ)
    (caller : ℕ × List Bool) (req : WordROMDraftIssueRequest)
    (agreed : AgreedTicket (List Bool)) (wit : ROMIssueWitness (List Bool) (List Bool))
    (roSt' : WordVOLETraceState d) (sh : WordROMDraftShadowState) :
    WordOracleComp Unit (List Bool × WordROMDraftState d) := do
  let cap := sigBound caller.1 (Conservation.wordTag req.commitment 0).length
  let resp ← List.take (cap + 1) <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
      ((), encDraftQuery (.issue ⟨req.ticket, req.commitment, wit.nullifier, wit.opening⟩))
  let sh' := match (Decoder.option Decoder.bits).decode resp with
    | none => sh
    | some _ =>
        { sh with
          consumed := req.ticket :: sh.consumed
          accepted := sh.accepted ++ [.issue ⟨agreed.ctx, agreed.amount, req.commitment⟩] }
  pure (resp, (roSt', sh'))

private theorem isOraclePPTOn_draftIssueForwardWord (d : ℕ) (sigBound : ℕ → ℕ → ℕ)
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) encNatPair encUnary) :
    IsOraclePPTOn (Operation := Unit)
      (encProd encParamInput (encProd encWordROMDraftIssueRequest
        (encProd encAgreedTicket (encProd encROMIssueWitness
          (encProd (encWordVOLETraceState d) encWordROMDraftShadowState)))))
      (encProd encBits (encProd (encWordVOLETraceState d) encWordROMDraftShadowState))
      (fun p => draftIssueForwardWord d sigBound p.1 p.2.1 p.2.2.1 p.2.2.2.1
        p.2.2.2.2.1 p.2.2.2.2.2) := by
  have htag := Conservation.computableInPolyTime_wordTag
  have hcapArg : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × WordROMDraftIssueRequest × AgreedTicket (List Bool) ×
          ROMIssueWitness (List Bool) (List Bool) × WordROMDraftState d =>
        (p.1.1, (Conservation.wordTag p.2.1.commitment 0).length))
      (encProd encParamInput (encProd encWordROMDraftIssueRequest
        (encProd encAgreedTicket (encProd encROMIssueWitness
          (encProd (encWordVOLETraceState d) encWordROMDraftShadowState)))))
      encNatPair := by fun_prop
  have hcapF : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × WordROMDraftIssueRequest × AgreedTicket (List Bool) ×
          ROMIssueWitness (List Bool) (List Bool) × WordROMDraftState d =>
        sigBound p.1.1 (Conservation.wordTag p.2.1.commitment 0).length + 1)
      (encProd encParamInput (encProd encWordROMDraftIssueRequest
        (encProd encAgreedTicket (encProd encROMIssueWitness
          (encProd (encWordVOLETraceState d) encWordROMDraftShadowState)))))
      encUnary :=
    ComputableInPolyTime.unary_add.comp
      ((hsigBound.comp hcapArg).prod (.const (encOut := encUnary) 1))
  dsimp only [draftIssueForwardWord]
  option_match_to_elim
  refine IsOraclePPTOn.bind_with
    (IsOraclePPTOn.query_take () (computableInPolyTime_encDraftIssueQuery.comp (by fun_prop))
      hcapF) ?_
  ppt

private theorem isOraclePPTOn_witCases {Caller β : Type}
    {encIn : Caller ↪ List Bool} {encOut : β ↪ List Bool}
    {w : Caller → ROMConservationWitness (List Bool) (List Bool) (List Bool)}
    (hw : ComputableInPolyTime w encIn encWordROMConservationWitness)
    {onIssue : Caller → ROMIssueWitness (List Bool) (List Bool) → WordOracleComp Unit β}
    {onSpend : Caller → ROMSpendWitness (List Bool) (List Bool) (List Bool) →
      WordOracleComp Unit β}
    (hIssue : IsOraclePPTOn (encProd encIn encROMIssueWitness) encOut (fun p => onIssue p.1 p.2))
    (hSpend : IsOraclePPTOn (encProd encIn encROMSpendWitness) encOut
      (fun p => onSpend p.1 p.2)) :
    IsOraclePPTOn encIn encOut fun a => match w a with
      | .issue wi => onIssue a wi
      | .spend ws => onSpend a ws := by
  have hsum : ComputableInPolyTime (fun a => romConservationWitnessEquiv (w a)) encIn
      (encSum encROMIssueWitness encROMSpendWitness) :=
    (ComputableInPolyTime.of_eq (f := romConservationWitnessEquiv)
      (encOut := encSum encROMIssueWitness encROMSpendWitness) fun _ => rfl).comp hw
  exact (IsOraclePPTOn.sumElim hsum hIssue hSpend).of_eq fun a => by cases w a <;> rfl

private def draftIssueDispatchWord (d : ℕ) (sigBound : ℕ → ℕ → ℕ)
    (caller : ℕ × List Bool) (req : WordROMDraftIssueRequest)
    (agreed : AgreedTicket (List Bool)) (sh : WordROMDraftShadowState)
    (witBits : List Bool) (vRes : Bool × WordVOLETraceState d) :
    WordOracleComp Unit (List Bool × WordROMDraftState d) :=
  if vRes.1 = true then
    match wordROMConservationWitnessDecoder.decode witBits with
    | .issue w => draftIssueForwardWord d sigBound caller req agreed w vRes.2 sh
    | .spend _ => pure (encSilentOption encBits none, (vRes.2, sh))
  else
    pure (encSilentOption encBits none, (vRes.2, sh))

private theorem isOraclePPTOn_draftIssueDispatchWord (d : ℕ) (sigBound : ℕ → ℕ → ℕ)
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) encNatPair encUnary) :
    IsOraclePPTOn (Operation := Unit)
      (encProd (encProd encParamInput (encProd encWordROMDraftIssueRequest
        (encProd encAgreedTicket encWordROMDraftShadowState)))
        (encProd encBits (encProd encBool (encWordVOLETraceState d))))
      (encProd encBits (encProd (encWordVOLETraceState d) encWordROMDraftShadowState))
      (fun x => draftIssueDispatchWord d sigBound x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2
        x.2.1 x.2.2) := by
  have hfwd := isOraclePPTOn_draftIssueForwardWord d sigBound hsigBound
  have hw : ComputableInPolyTime
      (fun x : ((ℕ × List Bool) × WordROMDraftIssueRequest × AgreedTicket (List Bool) ×
          WordROMDraftShadowState) × (List Bool × Bool × WordVOLETraceState d) =>
        wordROMConservationWitnessDecoder.decode x.2.1)
      (encProd (encProd encParamInput (encProd encWordROMDraftIssueRequest
        (encProd encAgreedTicket encWordROMDraftShadowState)))
        (encProd encBits (encProd encBool (encWordVOLETraceState d))))
      encWordROMConservationWitness := by fun_prop
  dsimp only [draftIssueDispatchWord]
  refine IsOraclePPTOn.cond (by fun_prop)
    (isOraclePPTOn_witCases hw ?_ ?_)
    ((by fun_prop : ComputableInPolyTime _ _ _).isOraclePPTOn)
  · exact hfwd.preprocess
      (prepare := fun p : (((ℕ × List Bool) × WordROMDraftIssueRequest ×
          AgreedTicket (List Bool) × WordROMDraftShadowState) ×
          (List Bool × Bool × WordVOLETraceState d)) ×
          ROMIssueWitness (List Bool) (List Bool) =>
        (p.1.1.1, p.1.1.2.1, p.1.1.2.2.1, p.2, p.1.2.2.2, p.1.1.2.2.2))
      (by fun_prop)
  · exact (by fun_prop : ComputableInPolyTime _ _ _).isOraclePPTOn

private noncomputable def draftIssueVerifiedStep (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand decWit : ℕ → List Bool → List Bool)
    (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (sigBound : ℕ → ℕ → ℕ)
    (caller : ℕ × List Bool) (req : WordROMDraftIssueRequest)
    (agreed : AgreedTicket (List Bool)) (st : WordROMDraftState d) :
    WordOracleComp Unit (List Bool × WordROMDraftState d) := do
  let vRes ← ProbOracleComp.sample
    (draftConsVerifyStep d sdLen comLen rowLen chalLen expand chalToIdx checkRel
      caller.1 caller.2 (.issue ⟨agreed.ctx, agreed.amount, req.commitment⟩) req.proof st.1)
  draftIssueDispatchWord d sigBound caller req agreed st.2
    (extractWitnessBitsFromTrace d sdLen comLen rowLen expand decWit caller.1 st.1.1 req.proof)
    vRes

private theorem isOraclePPTOn_draftIssueVerifiedStep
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
      (encProd encParamInput (encProd encBits (encProd (encWordCols d) encVOLECheckTail)))
      encBool)
    (sigBound : ℕ → ℕ → ℕ)
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) encNatPair encUnary) :
    IsOraclePPTOn (Operation := Unit)
      (encProd (encProd encParamInput (encProd encWordROMDraftIssueRequest
        (encProd (encWordVOLETraceState d) encWordROMDraftShadowState))) encAgreedTicket)
      (encProd encBits (encProd (encWordVOLETraceState d) encWordROMDraftShadowState))
      (fun p => draftIssueVerifiedStep d sdLen comLen rowLen chalLen expand decWit chalToIdx
        checkRel sigBound p.1.1 p.1.2.1 p.2 p.1.2.2) := by
  have hver := isOraclePPTOn_draftConsVerifyStep d sdLen comLen rowLen chalLen
    hsdLen hcomLen hrowLen hchalLen expand hexpand chalToIdx hchalToIdx checkRel hcheckRel
  have hwit := computableInPolyTime_extractWitnessBitsFromTrace d hsdLen hcomLen hrowLen
    hexpand hdecWit
  have hdisp := isOraclePPTOn_draftIssueDispatchWord d sigBound hsigBound
  ppt [draftIssueVerifiedStep]

private noncomputable def draftIssueBranchWord (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand decWit : ℕ → List Bool → List Bool)
    (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (bound : ℕ → ℕ) (sigBound : ℕ → ℕ → ℕ)
    (caller : ℕ × List Bool) (req : WordROMDraftIssueRequest) (st : WordROMDraftState d) :
    WordOracleComp Unit (List Bool × WordROMDraftState d) :=
  match st.2.pending[req.ticket]? with
  | none => pure (encSilentOption encBits none, st)
  | some agreed =>
      if decide (req.ticket ∉ st.2.consumed ∧ 1 ≤ agreed.amount ∧ agreed.amount < bound caller.1)
      then draftIssueVerifiedStep d sdLen comLen rowLen chalLen expand decWit chalToIdx checkRel
        sigBound caller req agreed st
      else pure (encSilentOption encBits none, st)

private theorem computableInPolyTime_pendingLookup (d : ℕ) :
    ComputableInPolyTime
      (fun p : (ℕ × List Bool) × WordROMDraftIssueRequest × WordROMDraftState d =>
        p.2.2.2.pending[p.2.1.ticket]?)
      (encProd encParamInput (encProd encWordROMDraftIssueRequest
        (encProd (encWordVOLETraceState d) encWordROMDraftShadowState)))
      (encSilentOption encAgreedTicket) :=
  (ComputableInPolyTime.listGetD_binary none
    (l := fun p : (ℕ × List Bool) × WordROMDraftIssueRequest × WordROMDraftState d =>
      p.2.2.2.pending.map some)
    (i := fun p => p.2.1.ticket)
    (.mapWith ((ComputableInPolyTime.optionSome encAgreedTicket).comp
      (.snd encBool encAgreedTicket)) (.const true) (by polytime))
    (by polytime)).of_enc_eq fun p => by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases p.2.2.2.pending[p.2.1.ticket]? <;> rfl

private theorem isOraclePPTOn_draftIssueBranchWord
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
      (encProd encParamInput (encProd encBits (encProd (encWordCols d) encVOLECheckTail)))
      encBool)
    (bound : ℕ → ℕ) (hbound : ComputableInPolyTime bound encUnary encNat)
    (sigBound : ℕ → ℕ → ℕ)
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) encNatPair encUnary) :
    IsOraclePPTOn (Operation := Unit)
      (encProd encParamInput (encProd encWordROMDraftIssueRequest
        (encProd (encWordVOLETraceState d) encWordROMDraftShadowState)))
      (encProd encBits (encProd (encWordVOLETraceState d) encWordROMDraftShadowState))
      (fun p => draftIssueBranchWord d sdLen comLen rowLen chalLen expand decWit chalToIdx
        checkRel bound sigBound p.1 p.2.1 p.2.2) := by
  have hstep := isOraclePPTOn_draftIssueVerifiedStep d sdLen comLen rowLen chalLen
    hsdLen hcomLen hrowLen hchalLen expand decWit hexpand hdecWit chalToIdx hchalToIdx checkRel
    hcheckRel sigBound hsigBound
  dsimp only [draftIssueBranchWord]
  option_match_to_elim
  refine IsOraclePPTOn.optionElim (computableInPolyTime_pendingLookup d)
    ((by fun_prop : ComputableInPolyTime _ _ _).isOraclePPTOn) ?_
  exact IsOraclePPTOn.cond (by fun_prop) hstep
    ((by fun_prop : ComputableInPolyTime _ _ _).isOraclePPTOn)

private def draftSpendForwardWord (d : ℕ) (spendCap : ℕ → ℕ → ℕ)
    (caller : ℕ × List Bool) (req : WordROMDraftSpendRequest)
    (wit : ROMSpendWitness (List Bool) (List Bool) (List Bool))
    (roSt' : WordVOLETraceState d) (sh : WordROMDraftShadowState) :
    WordOracleComp Unit (List Bool × WordROMDraftState d) := do
  let cap := spendCap caller.1 req.changeCommitment.length
  let resp ← List.take (cap + 1) <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
      ((), encDraftQuery (.spend
        ⟨req.ctx, req.nullifier, req.debit, req.changeCommitment,
          wit.oldCredit, wit.oldOpening, wit.oldRefund, wit.signature,
          wit.newNullifier, wit.newCredit, wit.newOpening⟩))
  let sh' := match (Decoder.option spendReplyDecoder).decode resp with
    | none => sh
    | some rep =>
        { sh with
          accepted := sh.accepted ++
            [.spend ⟨req.ctx, req.nullifier, req.debit, rep.refund, req.changeCommitment⟩] }
  pure (resp, (roSt', sh'))

private theorem isOraclePPTOn_draftSpendForwardWord (d : ℕ) (spendCap : ℕ → ℕ → ℕ)
    (hspendCap : ComputableInPolyTime (fun p : ℕ × ℕ => spendCap p.1 p.2) encNatPair encUnary) :
    IsOraclePPTOn (Operation := Unit)
      (encProd encParamInput (encProd encWordROMDraftSpendRequest
        (encProd encROMSpendWitness (encProd (encWordVOLETraceState d)
          encWordROMDraftShadowState))))
      (encProd encBits (encProd (encWordVOLETraceState d) encWordROMDraftShadowState))
      (fun p => draftSpendForwardWord d spendCap p.1 p.2.1 p.2.2.1
        p.2.2.2.1 p.2.2.2.2) := by
  have hcapArg : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × WordROMDraftSpendRequest ×
          ROMSpendWitness (List Bool) (List Bool) (List Bool) × WordROMDraftState d =>
        (p.1.1, p.2.1.changeCommitment.length))
      (encProd encParamInput (encProd encWordROMDraftSpendRequest
        (encProd encROMSpendWitness (encProd (encWordVOLETraceState d)
          encWordROMDraftShadowState))))
      encNatPair := by fun_prop
  have hcapF : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × WordROMDraftSpendRequest ×
          ROMSpendWitness (List Bool) (List Bool) (List Bool) × WordROMDraftState d =>
        spendCap p.1.1 p.2.1.changeCommitment.length + 1)
      (encProd encParamInput (encProd encWordROMDraftSpendRequest
        (encProd encROMSpendWitness (encProd (encWordVOLETraceState d)
          encWordROMDraftShadowState))))
      encUnary :=
    ComputableInPolyTime.unary_add.comp
      ((hspendCap.comp hcapArg).prod (.const (encOut := encUnary) 1))
  dsimp only [draftSpendForwardWord]
  option_match_to_elim
  refine IsOraclePPTOn.bind_with
    (IsOraclePPTOn.query_take () (computableInPolyTime_encDraftSpendQuery.comp (by fun_prop))
      hcapF) ?_
  ppt

private def draftSpendDispatchWord (d : ℕ) (spendCap : ℕ → ℕ → ℕ)
    (caller : ℕ × List Bool) (req : WordROMDraftSpendRequest) (sh : WordROMDraftShadowState)
    (witBits : List Bool) (vRes : Bool × WordVOLETraceState d) :
    WordOracleComp Unit (List Bool × WordROMDraftState d) :=
  if vRes.1 = true then
    match wordROMConservationWitnessDecoder.decode witBits with
    | .issue _ => pure (encSilentOption encSpendReply none, (vRes.2, sh))
    | .spend w => draftSpendForwardWord d spendCap caller req w vRes.2 sh
  else
    pure (encSilentOption encSpendReply none, (vRes.2, sh))

private theorem isOraclePPTOn_draftSpendDispatchWord (d : ℕ) (spendCap : ℕ → ℕ → ℕ)
    (hspendCap : ComputableInPolyTime (fun p : ℕ × ℕ => spendCap p.1 p.2) encNatPair encUnary) :
    IsOraclePPTOn (Operation := Unit)
      (encProd (encProd encParamInput (encProd encWordROMDraftSpendRequest
        encWordROMDraftShadowState)) (encProd encBits (encProd encBool (encWordVOLETraceState d))))
      (encProd encBits (encProd (encWordVOLETraceState d) encWordROMDraftShadowState))
      (fun x => draftSpendDispatchWord d spendCap x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) := by
  have hfwd := isOraclePPTOn_draftSpendForwardWord d spendCap hspendCap
  have hw : ComputableInPolyTime
      (fun x : ((ℕ × List Bool) × WordROMDraftSpendRequest × WordROMDraftShadowState) ×
          (List Bool × Bool × WordVOLETraceState d) =>
        wordROMConservationWitnessDecoder.decode x.2.1)
      (encProd (encProd encParamInput (encProd encWordROMDraftSpendRequest
        encWordROMDraftShadowState)) (encProd encBits (encProd encBool (encWordVOLETraceState d))))
      encWordROMConservationWitness := by fun_prop
  dsimp only [draftSpendDispatchWord]
  refine IsOraclePPTOn.cond (by fun_prop)
    (isOraclePPTOn_witCases hw ?_ ?_)
    ((by fun_prop : ComputableInPolyTime _ _ _).isOraclePPTOn)
  · exact (by fun_prop : ComputableInPolyTime _ _ _).isOraclePPTOn
  · exact hfwd.preprocess
      (prepare := fun p : (((ℕ × List Bool) × WordROMDraftSpendRequest ×
          WordROMDraftShadowState) × (List Bool × Bool × WordVOLETraceState d)) ×
          ROMSpendWitness (List Bool) (List Bool) (List Bool) =>
        (p.1.1.1, p.1.1.2.1, p.2, p.1.2.2.2, p.1.1.2.2))
      (by fun_prop)

private noncomputable def draftSpendVerifiedStep (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand decWit : ℕ → List Bool → List Bool)
    (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (spendCap : ℕ → ℕ → ℕ)
    (caller : ℕ × List Bool) (req : WordROMDraftSpendRequest) (st : WordROMDraftState d) :
    WordOracleComp Unit (List Bool × WordROMDraftState d) := do
  let vRes ← ProbOracleComp.sample
    (draftConsVerifyStep d sdLen comLen rowLen chalLen expand chalToIdx checkRel
      caller.1 caller.2
      (.spend ⟨req.ctx, req.nullifier, req.debit, req.changeCommitment⟩) req.proof st.1)
  draftSpendDispatchWord d spendCap caller req st.2
    (extractWitnessBitsFromTrace d sdLen comLen rowLen expand decWit caller.1 st.1.1 req.proof)
    vRes

private theorem isOraclePPTOn_draftSpendVerifiedStep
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
      (encProd encParamInput (encProd encBits (encProd (encWordCols d) encVOLECheckTail)))
      encBool)
    (spendCap : ℕ → ℕ → ℕ)
    (hspendCap : ComputableInPolyTime (fun p : ℕ × ℕ => spendCap p.1 p.2) encNatPair encUnary) :
    IsOraclePPTOn (Operation := Unit)
      (encProd encParamInput (encProd encWordROMDraftSpendRequest
        (encProd (encWordVOLETraceState d) encWordROMDraftShadowState)))
      (encProd encBits (encProd (encWordVOLETraceState d) encWordROMDraftShadowState))
      (fun p => draftSpendVerifiedStep d sdLen comLen rowLen chalLen expand decWit chalToIdx
        checkRel spendCap p.1 p.2.1 p.2.2) := by
  have hver := isOraclePPTOn_draftConsVerifyStep d sdLen comLen rowLen chalLen
    hsdLen hcomLen hrowLen hchalLen expand hexpand chalToIdx hchalToIdx checkRel hcheckRel
  have hwit := computableInPolyTime_extractWitnessBitsFromTrace d hsdLen hcomLen hrowLen
    hexpand hdecWit
  have hdisp := isOraclePPTOn_draftSpendDispatchWord d spendCap hspendCap
  ppt [draftSpendVerifiedStep]

private noncomputable def draftSpendBranchWord (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand decWit : ℕ → List Bool → List Bool)
    (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (bound : ℕ → ℕ) (spendCap : ℕ → ℕ → ℕ)
    (caller : ℕ × List Bool) (req : WordROMDraftSpendRequest) (st : WordROMDraftState d) :
    WordOracleComp Unit (List Bool × WordROMDraftState d) :=
  if decide (req.debit < bound caller.1) &&
      !romHasSpentNullifier st.2.accepted req.ctx req.nullifier then
    draftSpendVerifiedStep d sdLen comLen rowLen chalLen expand decWit chalToIdx checkRel
      spendCap caller req st
  else
    pure (encSilentOption encSpendReply none, st)

private theorem isOraclePPTOn_draftSpendBranchWord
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
      (encProd encParamInput (encProd encBits (encProd (encWordCols d) encVOLECheckTail)))
      encBool)
    (bound : ℕ → ℕ) (hbound : ComputableInPolyTime bound encUnary encNat)
    (spendCap : ℕ → ℕ → ℕ)
    (hspendCap : ComputableInPolyTime (fun p : ℕ × ℕ => spendCap p.1 p.2) encNatPair encUnary) :
    IsOraclePPTOn (Operation := Unit)
      (encProd encParamInput (encProd encWordROMDraftSpendRequest
        (encProd (encWordVOLETraceState d) encWordROMDraftShadowState)))
      (encProd encBits (encProd (encWordVOLETraceState d) encWordROMDraftShadowState))
      (fun p => draftSpendBranchWord d sdLen comLen rowLen chalLen expand decWit chalToIdx
        checkRel bound spendCap p.1 p.2.1 p.2.2) := by
  have hstep := isOraclePPTOn_draftSpendVerifiedStep d sdLen comLen rowLen chalLen
    hsdLen hcomLen hrowLen hchalLen expand decWit hexpand hdecWit chalToIdx hchalToIdx checkRel
    hcheckRel spendCap hspendCap
  dsimp only [draftSpendBranchWord]
  exact IsOraclePPTOn.cond (by fun_prop) hstep
    ((by fun_prop : ComputableInPolyTime _ _ _).isOraclePPTOn)

private noncomputable def draftSignBranchWord (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand decWit : ℕ → List Bool → List Bool)
    (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (bound : ℕ → ℕ) (agreeCap : ℕ → ℕ → ℕ → ℕ) (sigBound spendCap : ℕ → ℕ → ℕ)
    (caller : ℕ × List Bool) (arg : List Bool) (st : WordROMDraftState d) :
    WordOracleComp Unit (List Bool × WordROMDraftState d) :=
  match wordROMDraftQueryDecoder.decode arg with
  | .agreeIssue ctx hint => draftAgreeBranchWord d agreeCap caller ctx hint st
  | .issue req =>
      draftIssueBranchWord d sdLen comLen rowLen chalLen expand decWit chalToIdx checkRel
        bound sigBound caller req st
  | .spend req =>
      draftSpendBranchWord d sdLen comLen rowLen chalLen expand decWit chalToIdx checkRel
        bound spendCap caller req st

private theorem isOraclePPTOn_draftSignBranchWord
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
      (encProd encParamInput (encProd encBits (encProd (encWordCols d) encVOLECheckTail)))
      encBool)
    (bound : ℕ → ℕ) (hbound : ComputableInPolyTime bound encUnary encNat)
    (agreeCap : ℕ → ℕ → ℕ → ℕ)
    (hagreeCap : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => agreeCap p.1.1 p.1.2 p.2)
      (encProd encNatPair encUnary) encUnary)
    (sigBound : ℕ → ℕ → ℕ)
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) encNatPair encUnary)
    (spendCap : ℕ → ℕ → ℕ)
    (hspendCap : ComputableInPolyTime (fun p : ℕ × ℕ => spendCap p.1 p.2) encNatPair encUnary) :
    IsOraclePPTOn (Operation := Unit)
      (encProd encParamInput (encProd encBits (encProd (encWordVOLETraceState d)
        encWordROMDraftShadowState)))
      (encProd encBits (encProd (encWordVOLETraceState d) encWordROMDraftShadowState))
      (fun p => draftSignBranchWord d sdLen comLen rowLen chalLen expand decWit chalToIdx
        checkRel bound agreeCap sigBound spendCap p.1 p.2.1 p.2.2) := by
  have hag := isOraclePPTOn_draftAgreeBranchWord d agreeCap hagreeCap
  have his := isOraclePPTOn_draftIssueBranchWord d sdLen comLen rowLen chalLen hsdLen hcomLen
    hrowLen hchalLen expand decWit hexpand hdecWit chalToIdx hchalToIdx checkRel hcheckRel bound
    hbound sigBound hsigBound
  have hsp := isOraclePPTOn_draftSpendBranchWord d sdLen comLen rowLen chalLen hsdLen hcomLen
    hrowLen hchalLen expand decWit hexpand hdecWit chalToIdx hchalToIdx checkRel hcheckRel bound
    hbound spendCap hspendCap
  have hsum : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool × WordROMDraftState d =>
        wordROMDraftQueryEquiv (wordROMDraftQueryDecoder.decode p.2.1))
      (encProd encParamInput (encProd encBits (encProd (encWordVOLETraceState d)
        encWordROMDraftShadowState)))
      (encSum (encProd encBits encBits)
        (encSum encWordROMDraftIssueRequest encWordROMDraftSpendRequest)) :=
    (ComputableInPolyTime.of_eq (f := wordROMDraftQueryEquiv)
      (encOut := encSum (encProd encBits encBits)
        (encSum encWordROMDraftIssueRequest encWordROMDraftSpendRequest))
      fun _ => rfl).comp (by fun_prop)
  have hag' : IsOraclePPTOn
      (encProd (encProd encParamInput (encProd encBits (encProd (encWordVOLETraceState d)
        encWordROMDraftShadowState))) (encProd encBits encBits))
      (encProd encBits (encProd (encWordVOLETraceState d) encWordROMDraftShadowState))
      (fun x => draftAgreeBranchWord d agreeCap x.1.1 x.2.1 x.2.2 x.1.2.2) :=
    hag.preprocess
      (prepare := fun x : ((ℕ × List Bool) × List Bool × WordROMDraftState d) ×
          (List Bool × List Bool) => (x.1.1, (x.2, x.1.2.2))) (by fun_prop)
  have his' : IsOraclePPTOn
      (encProd (encProd encParamInput (encProd encBits (encProd (encWordVOLETraceState d)
        encWordROMDraftShadowState))) encWordROMDraftIssueRequest)
      (encProd encBits (encProd (encWordVOLETraceState d) encWordROMDraftShadowState))
      (fun x => draftIssueBranchWord d sdLen comLen rowLen chalLen expand decWit chalToIdx
        checkRel bound sigBound x.1.1 x.2 x.1.2.2) :=
    his.preprocess
      (prepare := fun x : ((ℕ × List Bool) × List Bool × WordROMDraftState d) ×
          WordROMDraftIssueRequest => (x.1.1, (x.2, x.1.2.2))) (by fun_prop)
  have hsp' : IsOraclePPTOn
      (encProd (encProd encParamInput (encProd encBits (encProd (encWordVOLETraceState d)
        encWordROMDraftShadowState))) encWordROMDraftSpendRequest)
      (encProd encBits (encProd (encWordVOLETraceState d) encWordROMDraftShadowState))
      (fun x => draftSpendBranchWord d sdLen comLen rowLen chalLen expand decWit chalToIdx
        checkRel bound spendCap x.1.1 x.2 x.1.2.2) :=
    hsp.preprocess
      (prepare := fun x : ((ℕ × List Bool) × List Bool × WordROMDraftState d) ×
          WordROMDraftSpendRequest => (x.1.1, (x.2, x.1.2.2))) (by fun_prop)
  exact (IsOraclePPTOn.sumElim hsum hag' (IsOraclePPTOn.sumElimSnd his' hsp')).of_eq fun p => by
    dsimp only [draftSignBranchWord]
    cases wordROMDraftQueryDecoder.decode p.2.1 <;> rfl

private noncomputable def draftConservationHandlerWord (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand decWit : ℕ → List Bool → List Bool)
    (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (bound : ℕ → ℕ) (agreeCap : ℕ → ℕ → ℕ → ℕ) (sigBound spendCap : ℕ → ℕ → ℕ)
    (caller : ℕ × List Bool) (req : ROMWordOp × List Bool) (st : WordROMDraftState d) :
    WordOracleComp Unit (List Bool × WordROMDraftState d) :=
  match req.1 with
  | .sign =>
      draftSignBranchWord d sdLen comLen rowLen chalLen expand decWit chalToIdx checkRel
        bound agreeCap sigBound spendCap caller req.2 st
  | .leaf => do
      let outSt ← ProbOracleComp.sample
        (memoizeLeafWord d sdLen comLen caller.1 ((wordLeafQueryDecoder d).decode req.2) st.1.1)
      pure (encProd encBits encBits outSt.1, ((outSt.2, st.1.2), st.2))
  | .fs => do
      let outSt ← ProbOracleComp.sample
        (memoizeFSWord d comLen rowLen chalLen normDraftConsStmt caller.1
          (wordFSQueryDecoder.decode req.2) st.1.2)
      pure (outSt.1, ((st.1.1, outSt.2), st.2))

private theorem isOraclePPTOn_draftConservationHandlerWord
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
      (encProd encParamInput (encProd encBits (encProd (encWordCols d) encVOLECheckTail)))
      encBool)
    (bound : ℕ → ℕ) (hbound : ComputableInPolyTime bound encUnary encNat)
    (agreeCap : ℕ → ℕ → ℕ → ℕ)
    (hagreeCap : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => agreeCap p.1.1 p.1.2 p.2)
      (encProd encNatPair encUnary) encUnary)
    (sigBound : ℕ → ℕ → ℕ)
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) encNatPair encUnary)
    (spendCap : ℕ → ℕ → ℕ)
    (hspendCap : ComputableInPolyTime (fun p : ℕ × ℕ => spendCap p.1 p.2) encNatPair encUnary) :
    IsOraclePPTOn (Operation := Unit)
      (Probability.encHandlerCall encParamInput encROMWordOp
        (encProd (encWordVOLETraceState d) encWordROMDraftShadowState))
      (encProd encBits (encProd (encWordVOLETraceState d) encWordROMDraftShadowState))
      (fun x => draftConservationHandlerWord d sdLen comLen rowLen chalLen expand decWit
        chalToIdx checkRel bound agreeCap sigBound spendCap x.1 x.2.1 x.2.2) := by
  have hfin : IsOraclePPTOn (Operation := Unit)
      (Probability.encHandlerCall encParamInput encROMWordOp
        (encProd (encWordVOLETraceState d) encWordROMDraftShadowState))
      (encProd encBits (encProd (encWordVOLETraceState d) encWordROMDraftShadowState))
      (fun x => match x.2.1.1 with
        | .sign => draftSignBranchWord d sdLen comLen rowLen chalLen expand decWit chalToIdx
            checkRel bound agreeCap sigBound spendCap x.1 x.2.1.2 x.2.2
        | .leaf => do
            let outSt ← ProbOracleComp.sample
              (memoizeLeafWord d sdLen comLen x.1.1 ((wordLeafQueryDecoder d).decode x.2.1.2)
                x.2.2.1.1)
            pure (encProd encBits encBits outSt.1, ((outSt.2, x.2.2.1.2), x.2.2.2))
        | .fs => do
            let outSt ← ProbOracleComp.sample
              (memoizeFSWord d comLen rowLen chalLen normDraftConsStmt x.1.1
                (wordFSQueryDecoder.decode x.2.1.2) x.2.2.1.2)
            pure (outSt.1, ((x.2.2.1.1, outSt.2), x.2.2.2))) := by
    refine IsOraclePPTOn.finite_cases (Tag := ROMWordOp) (tagEncoding := encROMWordOp)
      (by fun_prop : ComputableInPolyTime
        (fun x : (ℕ × List Bool) × (ROMWordOp × List Bool) × WordROMDraftState d => x.2.1.1)
        (Probability.encHandlerCall encParamInput encROMWordOp
          (encProd (encWordVOLETraceState d) encWordROMDraftShadowState))
        encROMWordOp)
      (branch := fun choice x => match choice with
        | .sign => draftSignBranchWord d sdLen comLen rowLen chalLen expand decWit chalToIdx
            checkRel bound agreeCap sigBound spendCap x.1 x.2.1.2 x.2.2
        | .leaf => do
            let outSt ← ProbOracleComp.sample
              (memoizeLeafWord d sdLen comLen x.1.1 ((wordLeafQueryDecoder d).decode x.2.1.2)
                x.2.2.1.1)
            pure (encProd encBits encBits outSt.1, ((outSt.2, x.2.2.1.2), x.2.2.2))
        | .fs => do
            let outSt ← ProbOracleComp.sample
              (memoizeFSWord d comLen rowLen chalLen normDraftConsStmt x.1.1
                (wordFSQueryDecoder.decode x.2.1.2) x.2.2.1.2)
            pure (outSt.1, ((x.2.2.1.1, outSt.2), x.2.2.2))) ?_
    intro choice
    have hsign := isOraclePPTOn_draftSignBranchWord d sdLen comLen rowLen chalLen hsdLen hcomLen
      hrowLen hchalLen expand decWit hexpand hdecWit chalToIdx hchalToIdx checkRel hcheckRel bound
      hbound agreeCap hagreeCap sigBound hsigBound spendCap hspendCap
    have hleaf := (isPPTOn_memoizeLeafWord d hsdLen hcomLen).isOraclePPTOn (Operation := Unit)
    have hfs := (isPPTOn_memoizeFSWord d hcomLen hrowLen hchalLen
      computableInPolyTime_normDraftConsStmt).isOraclePPTOn (Operation := Unit)
    cases choice <;> dsimp only <;> ppt
  exact hfin.congr fun x _ _ _ => by rcases x with ⟨c, ⟨op, arg⟩, st⟩; cases op <;> rfl

/-- Word-level straight-line extracted `WordDraftAdversary` compiled from a
`WordROMDraftConservationAdversary`. -/
noncomputable def extractedDraftAdversaryWordOfROM (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand decWit : ℕ → List Bool → List Bool)
    (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (bound : ℕ → ℕ) (agreeCap : ℕ → ℕ → ℕ → ℕ) (sigBound spendCap : ℕ → ℕ → ℕ)
    (A : WordROMDraftConservationAdversary) : WordDraftAdversary :=
  fun n keysWord =>
    Prod.fst <$>
      (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (draftConservationHandlerWord d sdLen comLen rowLen chalLen expand decWit chalToIdx
            checkRel bound agreeCap sigBound spendCap (n, keysWord)))
        (A n keysWord)).run (([], []), ⟨[], [], []⟩)

private theorem length_encList_bits_le (L : ℕ) :
    ∀ l : List (List Bool), (∀ x ∈ l, x.length ≤ L) →
      (encList encBits l).length ≤ l.length * (2 * L + 2)
  | [], _ => by simp
  | x :: xs, hx => by
    have hx0 := hx x (List.mem_cons_self ..)
    have ih := length_encList_bits_le L xs fun y hy => hx y (List.mem_cons_of_mem _ hy)
    rw [List.length_cons, Nat.succ_mul]
    enc_len [encBits_apply] at hx0 ih ⊢

private theorem length_encList_normWordBits_ofFn (k w : ℕ) (f : Fin k → List Bool) :
    (encList encBits (List.ofFn fun i : Fin k => normWordBits w (f i))).length ≤
      k * (2 * w + 2) := by
  refine (length_encList_bits_le w _ fun x hx => ?_).trans_eq ?_
  · rcases List.mem_ofFn.1 hx with ⟨i, rfl⟩
    simp only [length_normWordBits, le_refl]
  · simp only [List.length_ofFn]

private theorem draftAgree_step_inv {d : ℕ} {agreeCap : ℕ → ℕ → ℕ → ℕ}
    {agC agD qDecBound ticketMax agreeCapMax maxOut : ℕ}
    {caller : ℕ × List Bool} {st : WordROMDraftState d}
    {ctx hint : List Bool}
    (hqdec : (encWordROMDraftQuery (.agreeIssue ctx hint)).length ≤ qDecBound)
    (hpendMem : ∀ t ∈ st.2.pending, (encAgreedTicket t).length ≤ ticketMax)
    (hagreeCapBound : agreeCap caller.1 ctx.length hint.length ≤ agreeCapMax)
    (hagreeDecLen : ∀ resp : List Bool,
      (encIssueAgreement (issueAgreementDecoder.decode resp)).length ≤
        agC * (resp.length + 1) ^ agD)
    (hticket : ticketMax = 2 * qDecBound + 2 * (agC * (agreeCapMax + 2) ^ agD) + 2)
    (hmaxOut : maxOut ≥ 4 * ticketMax + 4 * qDecBound +
      4 * (agC * (agreeCapMax + 2) ^ agD) + 20)
    {res : List Bool × WordROMDraftState d}
    (hres : res ∈ OracleComp.support (draftAgreeBranchWord d agreeCap caller ctx hint st)) :
    res.2.1 = st.1 ∧
      (∀ t ∈ res.2.2.pending, (encAgreedTicket t).length ≤ ticketMax) ∧
      (encProd (encWordVOLETraceState d) encWordROMDraftShadowState res.2).length ≤
        (encProd (encWordVOLETraceState d) encWordROMDraftShadowState st).length + maxOut := by
  rw [draftAgreeBranchWord, OracleComp.support, OracleComp.mem_supportWith_bind_iff] at hres
  obtain ⟨resp, hresp, hres⟩ := hres
  rw [OracleComp.mem_supportWith_map_iff] at hresp
  obtain ⟨raw, -, rfl⟩ := hresp
  rw [OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
  subst hres
  cases hdec : (Decoder.option issueAgreementDecoder).decode
      (List.take (agreeCap caller.1 ctx.length hint.length + 1) raw) with
  | none => exact ⟨rfl, hpendMem, Nat.le_add_right _ _⟩
  | some ag =>
    have htake : (List.take (agreeCap caller.1 ctx.length hint.length + 1) raw).length ≤
        agreeCapMax + 1 :=
      (List.length_take_le _ _).trans (Nat.succ_le_succ hagreeCapBound)
    have hagEq : issueAgreementDecoder.decode
        ((List.take (agreeCap caller.1 ctx.length hint.length + 1) raw).tail) = ag := by
      rw [Decoder.option] at hdec
      dsimp only at hdec
      split_ifs at hdec
      exact Option.some.inj hdec
    have htail : ((List.take (agreeCap caller.1 ctx.length hint.length + 1) raw).tail).length ≤
        agreeCapMax + 1 := le_trans (by simp) htake
    have hpow :
        (((List.take (agreeCap caller.1 ctx.length hint.length + 1) raw).tail).length + 1) ^ agD ≤
          (agreeCapMax + 2) ^ agD :=
      Nat.pow_le_pow_left (Nat.succ_le_succ htail) agD
    have hlenAg :=
      (hagreeDecLen ((List.take (agreeCap caller.1 ctx.length hint.length + 1) raw).tail)).trans
        (Nat.mul_le_mul_left agC hpow)
    rw [hagEq] at hlenAg
    have htick : (encAgreedTicket ⟨ctx, ag.amount⟩).length ≤ ticketMax := by
      subst hticket
      have hqCtx : (encSum (encProd encBits encBits)
          (encSum encWordROMDraftIssueRequest encWordROMDraftSpendRequest)
          (.inl (ctx, hint))).length ≤ qDecBound := hqdec
      enc_len [encAgreedTicket_apply, encIssueAgreement_apply] at hqCtx hlenAg ⊢
    have := length_encList_append_singleton encAgreedTicket st.2.pending ⟨ctx, ag.amount⟩
    refine ⟨rfl, fun t ht => (List.mem_append.1 ht).elim (hpendMem t) fun h =>
      List.mem_singleton.1 h ▸ htick, ?_⟩
    enc_len [encWordROMDraftShadowState_apply, length_encProd] at htick hmaxOut this ⊢

private theorem draftIssue_step_inv {d : ℕ} {sdLen comLen rowLen chalLen : ℕ → ℕ}
    {expand decWit : ℕ → List Bool → List Bool} {chalToIdx : ℕ → List Bool → Fin (2 ^ d)}
    {checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool}
    {bound : ℕ → ℕ} {sigBound : ℕ → ℕ → ℕ}
    {qDecBound ticketMax verifyG maxOut : ℕ}
    {caller : ℕ × List Bool} {st : WordROMDraftState d}
    {req : WordROMDraftIssueRequest}
    (hinv : WordTraceLenInv d sdLen comLen rowLen chalLen normDraftConsStmt caller.1 st.1)
    (hpendMem : ∀ t ∈ st.2.pending, (encAgreedTicket t).length ≤ ticketMax)
    (hqdec : (encWordROMDraftQuery (.issue req)).length ≤ qDecBound)
    (hverifyStep : ∀ agreed ∈ st.2.pending, ∀ res,
      res ∈ (ProbComp.eval (draftConsVerifyStep d sdLen comLen rowLen chalLen expand chalToIdx
        checkRel caller.1 caller.2 (.issue ⟨agreed.ctx, agreed.amount, req.commitment⟩)
        req.proof st.1)).support →
      WordTraceLenInv d sdLen comLen rowLen chalLen normDraftConsStmt caller.1 res.2 ∧
        (encWordVOLETraceState d res.2).length ≤ (encWordVOLETraceState d st.1).length + verifyG)
    (hmaxOut : maxOut ≥ 2 * verifyG + 4 * ticketMax + 4 * qDecBound + 20)
    {res : List Bool × WordROMDraftState d}
    (hres : res ∈ OracleComp.support (draftIssueBranchWord d sdLen comLen rowLen chalLen
      expand decWit chalToIdx checkRel bound sigBound caller req st)) :
    (WordTraceLenInv d sdLen comLen rowLen chalLen normDraftConsStmt caller.1 res.2.1 ∧
      ∀ t ∈ res.2.2.pending, (encAgreedTicket t).length ≤ ticketMax) ∧
      (encProd (encWordVOLETraceState d) encWordROMDraftShadowState res.2).length ≤
        (encProd (encWordVOLETraceState d) encWordROMDraftShadowState st).length + maxOut := by
  have hkeep :
      (WordTraceLenInv d sdLen comLen rowLen chalLen normDraftConsStmt caller.1 st.1 ∧
        ∀ t ∈ st.2.pending, (encAgreedTicket t).length ≤ ticketMax) ∧
        (encProd (encWordVOLETraceState d) encWordROMDraftShadowState st).length ≤
          (encProd (encWordVOLETraceState d) encWordROMDraftShadowState st).length + maxOut :=
    ⟨⟨hinv, hpendMem⟩, Nat.le_add_right _ _⟩
  dsimp only [draftIssueBranchWord, draftIssueVerifiedStep, draftIssueDispatchWord] at hres
  rcases hlkp : st.2.pending[req.ticket]? with _ | agreed <;> simp only [hlkp] at hres
  · supp_cases hres [OracleComp.support]; exact hkeep
  · split_ifs at hres with hcond
    · rw [OracleComp.support, OracleComp.mem_supportWith_bind_iff] at hres
      obtain ⟨vRes, hvMem, hres⟩ := hres
      change vRes ∈ OracleComp.support _ at hvMem
      simp only [ProbOracleComp.support_sample] at hvMem
      have hv := hverifyStep agreed (List.mem_of_getElem? hlkp) vRes hvMem
      by_cases hok : vRes.1 = true
      · simp only [hok, ↓reduceIte] at hres
        cases hwit : wordROMConservationWitnessDecoder.decode
            (extractWitnessBitsFromTrace d sdLen comLen rowLen expand decWit caller.1 st.1.1
              req.proof) with
        | spend _ =>
          simp only [hwit] at hres
          supp_cases hres [OracleComp.support]
          refine ⟨⟨hv.1, hpendMem⟩, ?_⟩
          enc_len [length_encProd] at hmaxOut hv ⊢
        | issue w =>
          simp only [hwit] at hres
          dsimp only [draftIssueForwardWord, OracleComp.support] at hres
          rw [OracleComp.mem_supportWith_bind_iff] at hres
          obtain ⟨resp, hresp, hres⟩ := hres
          rw [OracleComp.mem_supportWith_map_iff] at hresp
          obtain ⟨raw, -, rfl⟩ := hresp
          rw [OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
          subst hres
          cases hdec : (Decoder.option Decoder.bits).decode
              (List.take (sigBound caller.1 (Conservation.wordTag req.commitment 0).length + 1)
                raw) with
          | none =>
            refine ⟨⟨hv.1, hpendMem⟩, ?_⟩
            enc_len [length_encProd] at hmaxOut hv ⊢
          | some _ =>
            have htick := hpendMem agreed (List.mem_of_getElem? hlkp)
            have h1 := length_encList_append_singleton encWordROMConservationQuery st.2.accepted
              (.issue ⟨agreed.ctx, agreed.amount, req.commitment⟩)
            refine ⟨⟨hv.1, hpendMem⟩, ?_⟩
            enc_len [encWordROMDraftShadowState_apply, length_encProd, encAgreedTicket_apply,
              encWordROMDraftQuery, wordROMDraftQueryEquiv, Function.Embedding.trans_apply,
              Equiv.coe_toEmbedding, Equiv.coe_fn_mk, encSum_inl, encSum_inr,
              encWordROMDraftIssueRequest_apply, encWordROMConservationQuery,
              romConservationQueryEquiv, encROMIssueStatement_apply]
              at hqdec htick h1 hmaxOut hv ⊢
      · simp only [eq_false hok, ↓reduceIte] at hres
        supp_cases hres [OracleComp.support]
        refine ⟨⟨hv.1, hpendMem⟩, ?_⟩
        enc_len [length_encProd] at hmaxOut hv ⊢
    · supp_cases hres [OracleComp.support]; exact hkeep

private theorem draftSpendForward_step_inv {d : ℕ} {spendCap : ℕ → ℕ → ℕ}
    {spC spD qDecBound spendCapMax verifyG maxOut : ℕ}
    {caller : ℕ × List Bool} {st : WordROMDraftState d} {vSt : WordVOLETraceState d}
    {req : WordROMDraftSpendRequest} {wit : ROMSpendWitness (List Bool) (List Bool) (List Bool)}
    (hqdec : (encWordROMDraftQuery (.spend req)).length ≤ qDecBound)
    (hspendCapBound : spendCap caller.1 req.changeCommitment.length ≤ spendCapMax)
    (hspendDecLen : ∀ resp : List Bool,
      (encSpendReply (spendReplyDecoder.decode resp)).length ≤ spC * (resp.length + 1) ^ spD)
    (hvLen : (encWordVOLETraceState d vSt).length ≤ (encWordVOLETraceState d st.1).length + verifyG)
    (hmaxOut : maxOut ≥
      2 * verifyG + 4 * qDecBound + 4 * (spC * (spendCapMax + 2) ^ spD) + 20)
    {res : List Bool × WordROMDraftState d}
    (hres : res ∈ OracleComp.support
      (draftSpendForwardWord d spendCap caller req wit vSt st.2)) :
    res.2.1 = vSt ∧ res.2.2.pending = st.2.pending ∧
      (encProd (encWordVOLETraceState d) encWordROMDraftShadowState res.2).length ≤
        (encProd (encWordVOLETraceState d) encWordROMDraftShadowState st).length + maxOut := by
  dsimp only [draftSpendForwardWord, OracleComp.support] at hres
  rw [OracleComp.mem_supportWith_bind_iff] at hres
  obtain ⟨resp, hresp, hres⟩ := hres
  rw [OracleComp.mem_supportWith_map_iff] at hresp
  obtain ⟨raw, -, rfl⟩ := hresp
  rw [OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
  subst hres
  cases hrep : (Decoder.option spendReplyDecoder).decode
      (List.take (spendCap caller.1 req.changeCommitment.length + 1) raw) with
  | none =>
    refine ⟨rfl, rfl, ?_⟩
    enc_len [length_encProd] at hmaxOut hvLen ⊢
  | some rep =>
    have htake : (List.take (spendCap caller.1 req.changeCommitment.length + 1) raw).length ≤
        spendCapMax + 1 :=
      (List.length_take_le _ _).trans (Nat.succ_le_succ hspendCapBound)
    have hrepEq : spendReplyDecoder.decode
        ((List.take (spendCap caller.1 req.changeCommitment.length + 1) raw).tail) = rep := by
      rw [Decoder.option] at hrep
      dsimp only at hrep
      split_ifs at hrep
      exact Option.some.inj hrep
    have htail : ((List.take (spendCap caller.1 req.changeCommitment.length + 1)
        raw).tail).length ≤ spendCapMax + 1 := le_trans (by simp) htake
    have hpow :
        (((List.take (spendCap caller.1 req.changeCommitment.length + 1)
            raw).tail).length + 1) ^ spD ≤
          (spendCapMax + 2) ^ spD :=
      Nat.pow_le_pow_left (Nat.succ_le_succ htail) spD
    have hlenRep :=
      (hspendDecLen ((List.take (spendCap caller.1 req.changeCommitment.length + 1)
        raw).tail)).trans (Nat.mul_le_mul_left spC hpow)
    rw [hrepEq] at hlenRep
    have h1 := length_encList_append_singleton encWordROMConservationQuery st.2.accepted
      (.spend ⟨req.ctx, req.nullifier, req.debit, rep.refund, req.changeCommitment⟩)
    refine ⟨rfl, rfl, ?_⟩
    enc_len [encWordROMDraftShadowState_apply, length_encProd, encSpendReply_apply,
      encWordROMDraftQuery, wordROMDraftQueryEquiv, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding, Equiv.coe_fn_mk, encSum_inl, encSum_inr,
      encWordROMDraftSpendRequest_apply, encWordROMConservationQuery, romConservationQueryEquiv,
      encROMSpendStatement_apply]
      at hqdec hlenRep h1 hmaxOut hvLen ⊢

private theorem draftSpend_step_inv {d : ℕ} {sdLen comLen rowLen chalLen : ℕ → ℕ}
    {expand decWit : ℕ → List Bool → List Bool} {chalToIdx : ℕ → List Bool → Fin (2 ^ d)}
    {checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool}
    {bound : ℕ → ℕ} {spendCap : ℕ → ℕ → ℕ}
    {spC spD qDecBound ticketMax spendCapMax verifyG maxOut : ℕ}
    {caller : ℕ × List Bool} {st : WordROMDraftState d}
    {req : WordROMDraftSpendRequest}
    (hinv : WordTraceLenInv d sdLen comLen rowLen chalLen normDraftConsStmt caller.1 st.1)
    (hpendMem : ∀ t ∈ st.2.pending, (encAgreedTicket t).length ≤ ticketMax)
    (hqdec : (encWordROMDraftQuery (.spend req)).length ≤ qDecBound)
    (hspendCapBound : spendCap caller.1 req.changeCommitment.length ≤ spendCapMax)
    (hspendDecLen : ∀ resp : List Bool,
      (encSpendReply (spendReplyDecoder.decode resp)).length ≤
        spC * (resp.length + 1) ^ spD)
    (hverifyStep : ∀ res,
      res ∈ (ProbComp.eval (draftConsVerifyStep d sdLen comLen rowLen chalLen expand chalToIdx
        checkRel caller.1 caller.2
        (.spend ⟨req.ctx, req.nullifier, req.debit, req.changeCommitment⟩)
        req.proof st.1)).support →
      WordTraceLenInv d sdLen comLen rowLen chalLen normDraftConsStmt caller.1 res.2 ∧
        (encWordVOLETraceState d res.2).length ≤ (encWordVOLETraceState d st.1).length + verifyG)
    (hmaxOut : maxOut ≥
      2 * verifyG + 4 * qDecBound + 4 * (spC * (spendCapMax + 2) ^ spD) + 20)
    {res : List Bool × WordROMDraftState d}
    (hres : res ∈ OracleComp.support (draftSpendBranchWord d sdLen comLen rowLen chalLen
      expand decWit chalToIdx checkRel bound spendCap caller req st)) :
    (WordTraceLenInv d sdLen comLen rowLen chalLen normDraftConsStmt caller.1 res.2.1 ∧
      ∀ t ∈ res.2.2.pending, (encAgreedTicket t).length ≤ ticketMax) ∧
      (encProd (encWordVOLETraceState d) encWordROMDraftShadowState res.2).length ≤
        (encProd (encWordVOLETraceState d) encWordROMDraftShadowState st).length + maxOut := by
  have hkeep :
      (WordTraceLenInv d sdLen comLen rowLen chalLen normDraftConsStmt caller.1 st.1 ∧
        ∀ t ∈ st.2.pending, (encAgreedTicket t).length ≤ ticketMax) ∧
        (encProd (encWordVOLETraceState d) encWordROMDraftShadowState st).length ≤
          (encProd (encWordVOLETraceState d) encWordROMDraftShadowState st).length + maxOut :=
    ⟨⟨hinv, hpendMem⟩, Nat.le_add_right _ _⟩
  dsimp only [draftSpendBranchWord, draftSpendVerifiedStep, draftSpendDispatchWord] at hres
  split_ifs at hres with hcond
  · rw [OracleComp.support, OracleComp.mem_supportWith_bind_iff] at hres
    obtain ⟨vRes, hvMem, hres⟩ := hres
    change vRes ∈ OracleComp.support _ at hvMem
    simp only [ProbOracleComp.support_sample] at hvMem
    have hv := hverifyStep vRes hvMem
    by_cases hok : vRes.1 = true
    · simp only [hok, ↓reduceIte] at hres
      cases hwit : wordROMConservationWitnessDecoder.decode
          (extractWitnessBitsFromTrace d sdLen comLen rowLen expand decWit caller.1 st.1.1
            req.proof) with
      | issue _ =>
        simp only [hwit] at hres
        supp_cases hres [OracleComp.support]
        refine ⟨⟨hv.1, hpendMem⟩, ?_⟩
        enc_len [length_encProd] at hmaxOut hv ⊢
      | spend w =>
        simp only [hwit] at hres
        have hfw := draftSpendForward_step_inv hqdec hspendCapBound hspendDecLen hv.2 hmaxOut hres
        refine ⟨⟨hfw.1 ▸ hv.1, ?_⟩, hfw.2.2⟩
        intro t ht
        rw [hfw.2.1] at ht
        exact hpendMem t ht
    · simp only [eq_false hok, ↓reduceIte] at hres
      supp_cases hres [OracleComp.support]
      refine ⟨⟨hv.1, hpendMem⟩, ?_⟩
      enc_len [length_encProd] at hmaxOut hv ⊢
  · supp_cases hres [OracleComp.support]; exact hkeep

private theorem draftConsVerify_step_bound {d : ℕ} {sdLen comLen rowLen chalLen : ℕ → ℕ}
    {expand : ℕ → List Bool → List Bool} {chalToIdx : ℕ → List Bool → Fin (2 ^ d)}
    {checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool}
    {stmtMax sdL cmL chL rwL openMax ivMax preMax verifyG : ℕ}
    {caller : ℕ × List Bool} {st : WordVOLETraceState d}
    {q : ROMDraftQueryStmt (List Bool) (List Bool) (List Bool)} {prf : WordVOLEITHProof}
    (hinv : WordTraceLenInv d sdLen comLen rowLen chalLen normDraftConsStmt caller.1 st)
    (hstmtLen :
      (normDraftConsStmt (wordDraftStmt ((Decoder.bits.pair Decoder.bits).decode caller.2).1
        q)).length ≤ stmtMax)
    (hopenLen : (encList encBits prf.openKeys).length ≤ openMax)
    (hivLen : prf.iv.length ≤ ivMax)
    (hpreLen : prf.preMsg.length ≤ preMax)
    (hsdLe : sdLen caller.1 ≤ sdL) (hcmLe : comLen caller.1 ≤ cmL)
    (hrwLe : rowLen caller.1 ≤ rwL) (hchLe : chalLen caller.1 ≤ chL)
    (hverify : verifyG ≥
      2 ^ d * (2 * (2 * (2 * openMax + 2 * ivMax + 4 * 2 ^ d + 12) +
        2 * (2 * sdL + 2 * cmL + 2) + 2) + 1) * 2 +
      (2 * (2 * (2 * stmtMax + 2 * ivMax + 2 * (2 ^ d * (2 * cmL + 2)) + 2 * rwL +
        preMax + 20) + 2 * chL + 2) + 1) * 2)
    {vRes : Bool × WordVOLETraceState d}
    (hvMem : vRes ∈ (ProbComp.eval (draftConsVerifyStep d sdLen comLen rowLen chalLen expand
      chalToIdx checkRel caller.1 caller.2 q prf st)).support) :
    WordTraceLenInv d sdLen comLen rowLen chalLen normDraftConsStmt caller.1 vRes.2 ∧
      (encWordVOLETraceState d vRes.2).length ≤ (encWordVOLETraceState d st).length + verifyG := by
  have hsup := voleithVerifyWord_support d sdLen comLen rowLen chalLen expand chalToIdx
    normDraftConsStmt normDraftConsStmt_idem checkRel caller.1
    ((Decoder.bits.pair Decoder.bits).decode caller.2).2
    (wordDraftStmt ((Decoder.bits.pair Decoder.bits).decode caller.2).1 q) prf st hinv hvMem
  have hleafPart :
      2 ^ d * (2 * (2 * (2 * (encList encBits prf.openKeys).length + 2 * prf.iv.length +
        4 * 2 ^ d + 12) + 2 * (2 * sdLen caller.1 + 2 * comLen caller.1 + 2) + 2) + 1) * 2 ≤
      2 ^ d * (2 * (2 * (2 * openMax + 2 * ivMax + 4 * 2 ^ d + 12) +
        2 * (2 * sdL + 2 * cmL + 2) + 2) + 1) * 2 := by
    gcongr
  have hcomsB :
      (encList encBits (List.ofFn fun i : Fin (2 ^ d) =>
        normWordBits (comLen caller.1) (prf.coms.getD i.val []))).length ≤
        2 ^ d * (2 * cmL + 2) :=
    (length_encList_normWordBits_ofFn (2 ^ d) (comLen caller.1) _).trans
      (Nat.mul_le_mul_left (2 ^ d) (by omega))
  have hadd := hsup.2
  rw [Nat.add_assoc] at hadd
  refine ⟨hsup.1, hadd.trans (Nat.add_le_add_left ?_ _)⟩
  enc_len [encWordFSQuery_apply, canonicalizeFSQuery, length_normWordBits]
    at hstmtLen hleafPart hcomsB hopenLen hivLen hpreLen hrwLe hchLe hverify ⊢

private theorem draftIssueSignBranch_inv_helper {d : ℕ} {sdLen comLen rowLen chalLen : ℕ → ℕ}
    {expand decWit : ℕ → List Bool → List Bool} {chalToIdx : ℕ → List Bool → Fin (2 ^ d)}
    {checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool}
    {bound : ℕ → ℕ} {sigBound : ℕ → ℕ → ℕ}
    {qDecBound ticketMax pkLenMax stmtMax sdL cmL chL rwL verifyGrowth maxOut : ℕ}
    {a : ℕ × List Bool} {ireq : WordROMDraftIssueRequest} {st : WordROMDraftState d}
    (hqdec : (encWordROMDraftQuery (.issue ireq)).length ≤ qDecBound)
    (hstmtDef : stmtMax = 4 * pkLenMax + 4 * ticketMax + 4 * qDecBound + 20)
    (hverDef : verifyGrowth =
      2 ^ d * (2 * (2 * (2 * qDecBound + 2 * qDecBound + 4 * 2 ^ d + 12) +
        2 * (2 * sdL + 2 * cmL + 2) + 2) + 1) * 2 +
      (2 * (2 * (2 * stmtMax + 2 * qDecBound + 2 * (2 ^ d * (2 * cmL + 2)) + 2 * rwL +
        qDecBound + 20) + 2 * chL + 2) + 1) * 2)
    (hmaxOut : maxOut ≥ 2 * verifyGrowth + 4 * ticketMax + 4 * qDecBound + 20)
    (hsdLe : sdLen a.1 ≤ sdL) (hcmLe : comLen a.1 ≤ cmL)
    (hrwLe : rowLen a.1 ≤ rwL) (hchLe : chalLen a.1 ≤ chL)
    (hpkLe : (encWordPair ((Decoder.bits.pair Decoder.bits).decode a.2)).length ≤ pkLenMax)
    (hinv : WordTraceLenInv d sdLen comLen rowLen chalLen normDraftConsStmt a.1 st.1)
    (hpendMem : ∀ t ∈ st.2.pending, (encAgreedTicket t).length ≤ ticketMax)
    {res : List Bool × WordROMDraftState d}
    (hres : res ∈ OracleComp.support (draftIssueBranchWord d sdLen comLen rowLen chalLen
      expand decWit chalToIdx checkRel bound sigBound a ireq st)) :
    (WordTraceLenInv d sdLen comLen rowLen chalLen normDraftConsStmt a.1 res.2.1 ∧
      ∀ t ∈ res.2.2.pending, (encAgreedTicket t).length ≤ ticketMax) ∧
      (encProd (encWordVOLETraceState d) encWordROMDraftShadowState res.2).length ≤
        (encProd (encWordVOLETraceState d) encWordROMDraftShadowState st).length + maxOut := by
  simp only [encWordROMDraftQuery, wordROMDraftQueryEquiv, Function.Embedding.trans_apply,
    Equiv.coe_toEmbedding, Equiv.coe_fn_mk, encSum_inr, List.length_cons] at hqdec
  have hver : ∀ agreed ∈ st.2.pending, ∀ vRes,
      vRes ∈ (ProbComp.eval (draftConsVerifyStep d sdLen comLen rowLen chalLen expand
        chalToIdx checkRel a.1 a.2 (.issue ⟨agreed.ctx, agreed.amount, ireq.commitment⟩)
        ireq.proof st.1)).support →
      WordTraceLenInv d sdLen comLen rowLen chalLen normDraftConsStmt a.1 vRes.2 ∧
        (encWordVOLETraceState d vRes.2).length ≤
          (encWordVOLETraceState d st.1).length + verifyGrowth := by
    intro agreed hmem vRes hvMem
    have htick := hpendMem agreed hmem
    have hstmtLen : (normDraftConsStmt (wordDraftStmt
        ((Decoder.bits.pair Decoder.bits).decode a.2).1
        (.issue ⟨agreed.ctx, agreed.amount, ireq.commitment⟩))).length ≤ stmtMax := by
      simp only [normDraftConsStmt, wordDraftStmt, wordROMDraftStmtDecoder.decode_enc]
      rw [hstmtDef]
      enc_len [encWordROMDraftStmt_apply, encWordROMDraftQueryStmt, romDraftQueryStmtEquiv,
        Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk, encSum_inl,
        encSum_inr, encROMIssueStatement_apply, encAgreedTicket_apply,
        encWordROMDraftIssueRequest_apply] at hpkLe htick hqdec ⊢
    refine draftConsVerify_step_bound hinv hstmtLen ?_ ?_ ?_ hsdLe hcmLe hrwLe hchLe
      hverDef.ge hvMem <;>
      enc_len [encWordROMDraftIssueRequest_apply, encWordVOLEITHProof_apply] at hqdec ⊢
  exact draftIssue_step_inv hinv hpendMem hqdec hver hmaxOut hres

private theorem draftSpendSignBranch_inv_helper {d : ℕ} {sdLen comLen rowLen chalLen : ℕ → ℕ}
    {expand decWit : ℕ → List Bool → List Bool} {chalToIdx : ℕ → List Bool → Fin (2 ^ d)}
    {checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool}
    {bound : ℕ → ℕ} {spendCap : ℕ → ℕ → ℕ}
    {qDecBound sCapMax ticketMax pkLenMax stmtMax sdL cmL chL rwL verifyGrowth
      maxOut sc sd_ spC spD : ℕ}
    {a : ℕ × List Bool} {sreq : WordROMDraftSpendRequest} {st : WordROMDraftState d}
    (hqdec : (encWordROMDraftQuery (.spend sreq)).length ≤ qDecBound)
    (hspendPoly : ∀ x, (encUnary (spendCap x.1 x.2)).length ≤
      sc * ((encNatPair x).length + 1) ^ sd_)
    (hspendDecLen : ∀ r, (encSpendReply (spendReplyDecoder.decode r)).length ≤
      spC * (r.length + 1) ^ spD)
    (hsCapDef : sCapMax = sc * (4 * (a.1 + qDecBound) + 4) ^ sd_)
    (hstmtDef : stmtMax = 4 * pkLenMax + 4 * ticketMax + 4 * qDecBound + 20)
    (hverDef : verifyGrowth =
      2 ^ d * (2 * (2 * (2 * qDecBound + 2 * qDecBound + 4 * 2 ^ d + 12) +
        2 * (2 * sdL + 2 * cmL + 2) + 2) + 1) * 2 +
      (2 * (2 * (2 * stmtMax + 2 * qDecBound + 2 * (2 ^ d * (2 * cmL + 2)) + 2 * rwL +
        qDecBound + 20) + 2 * chL + 2) + 1) * 2)
    (hmaxOut : maxOut ≥ 2 * verifyGrowth + 4 * qDecBound + 4 * (spC * (sCapMax + 2) ^ spD) + 20)
    (hsdLe : sdLen a.1 ≤ sdL) (hcmLe : comLen a.1 ≤ cmL)
    (hrwLe : rowLen a.1 ≤ rwL) (hchLe : chalLen a.1 ≤ chL)
    (hpkLe : (encWordPair ((Decoder.bits.pair Decoder.bits).decode a.2)).length ≤ pkLenMax)
    (hinv : WordTraceLenInv d sdLen comLen rowLen chalLen normDraftConsStmt a.1 st.1)
    (hpendMem : ∀ t ∈ st.2.pending, (encAgreedTicket t).length ≤ ticketMax)
    {res : List Bool × WordROMDraftState d}
    (hres : res ∈ OracleComp.support (draftSpendBranchWord d sdLen comLen rowLen chalLen
      expand decWit chalToIdx checkRel bound spendCap a sreq st)) :
    (WordTraceLenInv d sdLen comLen rowLen chalLen normDraftConsStmt a.1 res.2.1 ∧
      ∀ t ∈ res.2.2.pending, (encAgreedTicket t).length ≤ ticketMax) ∧
      (encProd (encWordVOLETraceState d) encWordROMDraftShadowState res.2).length ≤
        (encProd (encWordVOLETraceState d) encWordROMDraftShadowState st).length + maxOut := by
  simp only [encWordROMDraftQuery, wordROMDraftQueryEquiv, Function.Embedding.trans_apply,
    Equiv.coe_toEmbedding, Equiv.coe_fn_mk, encSum_inr, List.length_cons] at hqdec
  have hcapB : spendCap a.1 sreq.changeCommitment.length ≤ sCapMax := by
    have h1 := hspendPoly (a.1, sreq.changeCommitment.length)
    have hlen : (encNatPair (a.1, sreq.changeCommitment.length)).length + 1 ≤
        4 * (a.1 + qDecBound) + 4 := by
      enc_len [encNatPair, encUnary_apply, encWordROMDraftSpendRequest_apply] at hqdec ⊢
    rw [hsCapDef]
    simpa [encUnary_apply] using h1.trans (Nat.mul_le_mul_left sc
      (Nat.pow_le_pow_left hlen sd_))
  have hver : ∀ vRes,
      vRes ∈ (ProbComp.eval (draftConsVerifyStep d sdLen comLen rowLen chalLen expand
        chalToIdx checkRel a.1 a.2
        (.spend ⟨sreq.ctx, sreq.nullifier, sreq.debit, sreq.changeCommitment⟩)
        sreq.proof st.1)).support →
      WordTraceLenInv d sdLen comLen rowLen chalLen normDraftConsStmt a.1 vRes.2 ∧
        (encWordVOLETraceState d vRes.2).length ≤
          (encWordVOLETraceState d st.1).length + verifyGrowth := by
    intro vRes hvMem
    have hstmtLen : (normDraftConsStmt (wordDraftStmt
        ((Decoder.bits.pair Decoder.bits).decode a.2).1
        (.spend ⟨sreq.ctx, sreq.nullifier, sreq.debit, sreq.changeCommitment⟩))).length ≤
        stmtMax := by
      simp only [normDraftConsStmt, wordDraftStmt, wordROMDraftStmtDecoder.decode_enc]
      rw [hstmtDef]
      enc_len [encWordROMDraftStmt_apply, encWordROMDraftQueryStmt, romDraftQueryStmtEquiv,
        Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk, encSum_inl,
        encSum_inr, encROMDraftSpendStatement_apply, encWordROMDraftSpendRequest_apply]
        at hpkLe hqdec ⊢
    refine draftConsVerify_step_bound hinv hstmtLen ?_ ?_ ?_ hsdLe hcmLe hrwLe hchLe
      hverDef.ge hvMem <;>
      enc_len [encWordROMDraftSpendRequest_apply, encWordVOLEITHProof_apply] at hqdec ⊢
  exact draftSpend_step_inv hinv hpendMem hqdec hcapB hspendDecLen hver hmaxOut hres

private theorem draftSignBranch_inv_helper {d : ℕ} {sdLen comLen rowLen chalLen : ℕ → ℕ}
    {expand decWit : ℕ → List Bool → List Bool} {chalToIdx : ℕ → List Bool → Fin (2 ^ d)}
    {checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool}
    {bound : ℕ → ℕ} {agreeCap : ℕ → ℕ → ℕ → ℕ} {sigBound spendCap : ℕ → ℕ → ℕ}
    {qDecBound aCapMax sCapMax ticketMax pkLenMax stmtMax sdL cmL chL rwL verifyGrowth
      maxOut ac ad agC agD sc sd_ spC spD : ℕ}
    {a : ℕ × List Bool} {arg : List Bool} {st : WordROMDraftState d}
    (hqdec : (encWordROMDraftQuery (wordROMDraftQueryDecoder.decode arg)).length ≤ qDecBound)
    (hagreePoly : ∀ x, (encUnary (agreeCap x.1.1 x.1.2 x.2)).length ≤
      ac * ((encProd encNatPair encUnary x).length + 1) ^ ad)
    (hspendPoly : ∀ x, (encUnary (spendCap x.1 x.2)).length ≤
      sc * ((encNatPair x).length + 1) ^ sd_)
    (hagreeDecLen : ∀ r, (encIssueAgreement (issueAgreementDecoder.decode r)).length ≤
      agC * (r.length + 1) ^ agD)
    (hspendDecLen : ∀ r, (encSpendReply (spendReplyDecoder.decode r)).length ≤
      spC * (r.length + 1) ^ spD)
    (haCapDef : aCapMax = ac * (4 * (a.1 + qDecBound) + 4) ^ ad)
    (hsCapDef : sCapMax = sc * (4 * (a.1 + qDecBound) + 4) ^ sd_)
    (hticketDef : ticketMax = 2 * qDecBound + 2 * (agC * (aCapMax + 2) ^ agD) + 2)
    (hstmtDef : stmtMax = 4 * pkLenMax + 4 * ticketMax + 4 * qDecBound + 20)
    (hverDef : verifyGrowth =
      2 ^ d * (2 * (2 * (2 * qDecBound + 2 * qDecBound + 4 * 2 ^ d + 12) +
        2 * (2 * sdL + 2 * cmL + 2) + 2) + 1) * 2 +
      (2 * (2 * (2 * stmtMax + 2 * qDecBound + 2 * (2 ^ d * (2 * cmL + 2)) + 2 * rwL +
        qDecBound + 20) + 2 * chL + 2) + 1) * 2)
    (hmaxDef : maxOut ≥
      2 * verifyGrowth + 4 * ticketMax + 4 * qDecBound +
        4 * (agC * (aCapMax + 2) ^ agD) + 4 * (spC * (sCapMax + 2) ^ spD) + 20)
    (hsdLe : sdLen a.1 ≤ sdL) (hcmLe : comLen a.1 ≤ cmL)
    (hrwLe : rowLen a.1 ≤ rwL) (hchLe : chalLen a.1 ≤ chL)
    (hpkLe : (encWordPair ((Decoder.bits.pair Decoder.bits).decode a.2)).length ≤ pkLenMax)
    (hinv : WordTraceLenInv d sdLen comLen rowLen chalLen normDraftConsStmt a.1 st.1)
    (hpendMem : ∀ t ∈ st.2.pending, (encAgreedTicket t).length ≤ ticketMax)
    {res : List Bool × WordROMDraftState d}
    (hres : res ∈ OracleComp.support (draftSignBranchWord d sdLen comLen rowLen chalLen
      expand decWit chalToIdx checkRel bound agreeCap sigBound spendCap a arg st)) :
    (WordTraceLenInv d sdLen comLen rowLen chalLen normDraftConsStmt a.1 res.2.1 ∧
      ∀ t ∈ res.2.2.pending, (encAgreedTicket t).length ≤ ticketMax) ∧
      (encProd (encWordVOLETraceState d) encWordROMDraftShadowState res.2).length ≤
        (encProd (encWordVOLETraceState d) encWordROMDraftShadowState st).length + maxOut := by
  dsimp only [draftSignBranchWord] at hres
  cases hq : wordROMDraftQueryDecoder.decode arg <;>
    simp only [hq, encWordROMDraftQuery, wordROMDraftQueryEquiv, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding, Equiv.coe_fn_mk, encSum_inl, encSum_inr, List.length_cons]
      at hqdec <;>
    simp only [hq] at hres
  · case agreeIssue ctx hint =>
    have hcapB : agreeCap a.1 ctx.length hint.length ≤ aCapMax := by
      have h1 := hagreePoly ((a.1, ctx.length), hint.length)
      have hlen : (encProd encNatPair encUnary ((a.1, ctx.length), hint.length)).length + 1 ≤
          4 * (a.1 + qDecBound) + 4 := by
        enc_len [encNatPair, encUnary_apply, encBits_apply] at hqdec ⊢
      rw [haCapDef]
      simpa [encUnary_apply] using h1.trans (Nat.mul_le_mul_left ac (Nat.pow_le_pow_left hlen ad))
    have hag := draftAgree_step_inv (maxOut := maxOut) hqdec hpendMem hcapB hagreeDecLen
      hticketDef (by omega) hres
    exact ⟨⟨hag.1 ▸ hinv, hag.2.1⟩, hag.2.2⟩
  · case issue ireq =>
    exact draftIssueSignBranch_inv_helper hqdec hstmtDef hverDef (by omega) hsdLe hcmLe hrwLe
      hchLe hpkLe hinv hpendMem hres
  · case spend sreq =>
    exact draftSpendSignBranch_inv_helper hqdec hspendPoly hspendDecLen hsCapDef hstmtDef hverDef
      (by omega) hsdLe hcmLe hrwLe hchLe hpkLe hinv hpendMem hres

private theorem draftStep_inv_helper {d : ℕ} {sdLen comLen rowLen chalLen : ℕ → ℕ}
    {expand decWit : ℕ → List Bool → List Bool} {chalToIdx : ℕ → List Bool → Fin (2 ^ d)}
    {checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool}
    {bound : ℕ → ℕ} {agreeCap : ℕ → ℕ → ℕ → ℕ} {sigBound spendCap : ℕ → ℕ → ℕ}
    {Qval qDecBound aCapMax sCapMax ticketMax pkLenMax stmtMax fsStmtMax
      sdL cmL chL rwL verifyGrowth leafG fsG maxOut
      ac ad agC agD sc sd_ spC spD dc dd lc ld fc fd stC stD : ℕ}
    {a : ℕ × List Bool} {req : ROMWordOp × List Bool} {st : WordROMDraftState d}
    (hreq : req.2.length ≤ Qval)
    (hdecBound : (encWordROMDraftQuery (wordROMDraftQueryDecoder.decode req.2)).length ≤
      dc * (req.2.length + 1) ^ dd)
    (hagreePoly : ∀ x, (encUnary (agreeCap x.1.1 x.1.2 x.2)).length ≤
      ac * ((encProd encNatPair encUnary x).length + 1) ^ ad)
    (hspendPoly : ∀ x, (encUnary (spendCap x.1 x.2)).length ≤
      sc * ((encNatPair x).length + 1) ^ sd_)
    (hagreeDecLen : ∀ r, (encIssueAgreement (issueAgreementDecoder.decode r)).length ≤
      agC * (r.length + 1) ^ agD)
    (hspendDecLen : ∀ r, (encSpendReply (spendReplyDecoder.decode r)).length ≤
      spC * (r.length + 1) ^ spD)
    (hleafPoly : (encWordLeafQuery d ((wordLeafQueryDecoder d).decode req.2)).length ≤
      lc * (req.2.length + 1) ^ ld)
    (hfsPoly : (encWordFSQuery (wordFSQueryDecoder.decode req.2)).length ≤
      fc * (req.2.length + 1) ^ fd)
    (hstmtDecLen : ∀ s, (encWordROMDraftStmt (wordROMDraftStmtDecoder.decode s)).length ≤
      stC * (s.length + 1) ^ stD)
    (hqDecDef : qDecBound = dc * (Qval + 1) ^ dd)
    (haCapDef : aCapMax = ac * (4 * (a.1 + qDecBound) + 4) ^ ad)
    (hsCapDef : sCapMax = sc * (4 * (a.1 + qDecBound) + 4) ^ sd_)
    (hticketDef : ticketMax = 2 * qDecBound + 2 * (agC * (aCapMax + 2) ^ agD) + 2)
    (hstmtDef : stmtMax = 4 * pkLenMax + 4 * ticketMax + 4 * qDecBound + 20)
    (hfsStmtDef : fsStmtMax = stC * (fc * (Qval + 1) ^ fd + 1) ^ stD)
    (hverDef : verifyGrowth =
      2 ^ d * (2 * (2 * (2 * qDecBound + 2 * qDecBound + 4 * 2 ^ d + 12) +
        2 * (2 * sdL + 2 * cmL + 2) + 2) + 1) * 2 +
      (2 * (2 * (2 * stmtMax + 2 * qDecBound + 2 * (2 ^ d * (2 * cmL + 2)) + 2 * rwL +
        qDecBound + 20) + 2 * chL + 2) + 1) * 2)
    (hleafDef : leafG =
      2 * (2 * (2 * (lc * (Qval + 1) ^ ld) + 2 * (2 * sdL + 2 * cmL + 2) + 2) + 1))
    (hfsDef : fsG = 2 * (2 * (2 * (fc * (Qval + 1) ^ fd) + 2 * fsStmtMax +
      2 * (2 ^ d * (2 * cmL + 2)) + 4 * rwL + 20) + 2 * chL + 2) + 1)
    (hmaxDef : maxOut =
      2 * verifyGrowth + 2 * leafG + 2 * fsG + 4 * ticketMax + 4 * qDecBound +
        4 * (agC * (aCapMax + 2) ^ agD) + 4 * (spC * (sCapMax + 2) ^ spD) + 40)
    (hsdLe : sdLen a.1 ≤ sdL) (hcmLe : comLen a.1 ≤ cmL)
    (hrwLe : rowLen a.1 ≤ rwL) (hchLe : chalLen a.1 ≤ chL)
    (hpkLe : (encWordPair ((Decoder.bits.pair Decoder.bits).decode a.2)).length ≤ pkLenMax)
    (hinv : WordTraceLenInv d sdLen comLen rowLen chalLen normDraftConsStmt a.1 st.1)
    (hpendMem : ∀ t ∈ st.2.pending, (encAgreedTicket t).length ≤ ticketMax)
    {res : List Bool × WordROMDraftState d}
    (hres : res ∈ OracleComp.support (draftConservationHandlerWord d sdLen comLen rowLen chalLen
      expand decWit chalToIdx checkRel bound agreeCap sigBound spendCap a req st)) :
    (WordTraceLenInv d sdLen comLen rowLen chalLen normDraftConsStmt a.1 res.2.1 ∧
      ∀ t ∈ res.2.2.pending, (encAgreedTicket t).length ≤ ticketMax) ∧
      (encProd (encWordVOLETraceState d) encWordROMDraftShadowState res.2).length ≤
        (encProd (encWordVOLETraceState d) encWordROMDraftShadowState st).length + maxOut := by
  cases hrop : req.1
  · have hqdec : (encWordROMDraftQuery (wordROMDraftQueryDecoder.decode req.2)).length ≤
        qDecBound := by
      rw [hqDecDef]; exact hdecBound.trans (by gcongr dc * ?_ ^ dd; omega)
    simp only [draftConservationHandlerWord, hrop] at hres
    exact draftSignBranch_inv_helper hqdec hagreePoly hspendPoly hagreeDecLen hspendDecLen
      haCapDef hsCapDef hticketDef hstmtDef hverDef (by omega) hsdLe hcmLe hrwLe hchLe hpkLe
      hinv hpendMem hres
  · simp only [draftConservationHandlerWord, hrop] at hres
    supp_cases hres [OracleComp.support, ProbOracleComp.support_sample] with ⟨outSt, houtSt, rfl⟩
    obtain ⟨hLInv, _, _, hLLen⟩ := memoizeLeafWord_support d sdLen comLen a.1
      ((wordLeafQueryDecoder d).decode req.2) st.1.1 hinv.1 houtSt
    have hlq : (encWordLeafQuery d ((wordLeafQueryDecoder d).decode req.2)).length ≤
        lc * (Qval + 1) ^ ld :=
      hleafPoly.trans (by gcongr lc * ?_ ^ ld; omega)
    refine ⟨⟨⟨hLInv, hinv.2⟩, hpendMem⟩, ?_⟩
    enc_len [encWordVOLETraceState, encWordROMDraftShadowState, length_encProd, hmaxDef, hleafDef]
      at hlq hsdLe hcmLe hLLen ⊢
  · simp only [draftConservationHandlerWord, hrop] at hres
    supp_cases hres [OracleComp.support, ProbOracleComp.support_sample] with ⟨outSt, houtSt, rfl⟩
    obtain ⟨hFSInv, _, hFSLen⟩ := memoizeFSWord_support d comLen rowLen chalLen normDraftConsStmt
      normDraftConsStmt_idem a.1 (wordFSQueryDecoder.decode req.2) st.1.2 hinv.2 houtSt
    have hfq : (encWordFSQuery (wordFSQueryDecoder.decode req.2)).length ≤ fc * (Qval + 1) ^ fd :=
      hfsPoly.trans (by gcongr fc * ?_ ^ fd; omega)
    have hstmtB : (encWordROMDraftStmt (wordROMDraftStmtDecoder.decode
        (wordFSQueryDecoder.decode req.2).stmt)).length ≤ fsStmtMax := by
      rw [hfsStmtDef]
      refine (hstmtDecLen _).trans (Nat.mul_le_mul_left stC (Nat.pow_le_pow_left ?_ stD))
      enc_len [encWordFSQuery_apply, encBits_apply] at hfq ⊢
    have hcomsB :
        (encList encBits (List.ofFn fun i : Fin (2 ^ d) =>
          normWordBits (comLen a.1)
            ((wordFSQueryDecoder.decode req.2).coms.getD i.val []))).length ≤
          2 ^ d * (2 * cmL + 2) :=
      (length_encList_normWordBits_ofFn (2 ^ d) (comLen a.1) _).trans
        (Nat.mul_le_mul_left (2 ^ d) (by omega))
    refine ⟨⟨⟨hinv.1, hFSInv⟩, hpendMem⟩, ?_⟩
    enc_len [encWordVOLETraceState, encWordROMDraftShadowState, length_encProd, hmaxDef, hfsDef,
      encWordFSQuery_apply, canonicalizeFSQuery, normDraftConsStmt, length_normWordBits]
      at hfq hchLe hFSLen hstmtB hcomsB hrwLe ⊢

private theorem extractedDraftAdversaryWordOfROM_step_inv
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand decWit : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (bound : ℕ → ℕ) (agreeCap : ℕ → ℕ → ℕ → ℕ) (sigBound spendCap : ℕ → ℕ → ℕ)
    {dc dd ac ad sc sd_ agC agD spC spD lc ld fc fd stC stD pkc pkd
      sdc sdd cmc cmd rwc rwd chc chd : ℕ}
    (hdecBound : ∀ r : List Bool,
      (encWordROMDraftQuery (wordROMDraftQueryDecoder.decode r)).length ≤
        dc * (r.length + 1) ^ dd)
    (hagreePoly : ∀ x : (ℕ × ℕ) × ℕ, (encUnary (agreeCap x.1.1 x.1.2 x.2)).length ≤
      ac * ((encProd encNatPair encUnary x).length + 1) ^ ad)
    (hspendPoly : ∀ x : ℕ × ℕ, (encUnary (spendCap x.1 x.2)).length ≤
      sc * ((encNatPair x).length + 1) ^ sd_)
    (hagreeDecLen : ∀ r : List Bool, (encIssueAgreement (issueAgreementDecoder.decode r)).length ≤
      agC * (r.length + 1) ^ agD)
    (hspendDecLen : ∀ r : List Bool, (encSpendReply (spendReplyDecoder.decode r)).length ≤
      spC * (r.length + 1) ^ spD)
    (hleafPoly : ∀ r : List Bool, (encWordLeafQuery d ((wordLeafQueryDecoder d).decode r)).length ≤
      lc * (r.length + 1) ^ ld)
    (hfsPoly : ∀ r : List Bool, (encWordFSQuery (wordFSQueryDecoder.decode r)).length ≤
      fc * (r.length + 1) ^ fd)
    (hstmtDecLen : ∀ s : List Bool,
      (encWordROMDraftStmt (wordROMDraftStmtDecoder.decode s)).length ≤
        stC * (s.length + 1) ^ stD)
    (hpkDecLen : ∀ p : List Bool,
      (encWordPair ((Decoder.bits.pair Decoder.bits).decode p)).length ≤ pkc * (p.length + 1) ^ pkd)
    (hsdB : ∀ n, (encUnary (sdLen n)).length ≤ sdc * (n + 1) ^ sdd)
    (hcmB : ∀ n, (encUnary (comLen n)).length ≤ cmc * (n + 1) ^ cmd)
    (hrwB : ∀ n, (encUnary (rowLen n)).length ≤ rwc * (n + 1) ^ rwd)
    (hchB : ∀ n, (encUnary (chalLen n)).length ≤ chc * (n + 1) ^ chd)
    {a : ℕ × List Bool} {Qval qDecBound aCapMax sCapMax ticketMax pkLenMax stmtMax fsStmtMax
      sdL cmL chL rwL verifyGrowth leafG fsG maxOut : ℕ}
    (hqDecDef : qDecBound = dc * (Qval + 1) ^ dd)
    (haCapDef : aCapMax = ac * (4 * (a.1 + qDecBound) + 4) ^ ad)
    (hsCapDef : sCapMax = sc * (4 * (a.1 + qDecBound) + 4) ^ sd_)
    (hticketDef : ticketMax = 2 * qDecBound + 2 * (agC * (aCapMax + 2) ^ agD) + 2)
    (hpkLenDef : pkLenMax = pkc * ((encParamInput a).length + 1) ^ pkd)
    (hstmtDef : stmtMax = 4 * pkLenMax + 4 * ticketMax + 4 * qDecBound + 20)
    (hfsStmtDef : fsStmtMax = stC * (fc * (Qval + 1) ^ fd + 1) ^ stD)
    (hsdLDef : sdL = sdc * (a.1 + 1) ^ sdd)
    (hcmLDef : cmL = cmc * (a.1 + 1) ^ cmd)
    (hrwLDef : rwL = rwc * (a.1 + 1) ^ rwd)
    (hchLDef : chL = chc * (a.1 + 1) ^ chd)
    (hverDef : verifyGrowth =
      2 ^ d * (2 * (2 * (2 * qDecBound + 2 * qDecBound + 4 * 2 ^ d + 12) +
        2 * (2 * sdL + 2 * cmL + 2) + 2) + 1) * 2 +
      (2 * (2 * (2 * stmtMax + 2 * qDecBound + 2 * (2 ^ d * (2 * cmL + 2)) + 2 * rwL +
        qDecBound + 20) + 2 * chL + 2) + 1) * 2)
    (hleafDef : leafG =
      2 * (2 * (2 * (lc * (Qval + 1) ^ ld) + 2 * (2 * sdL + 2 * cmL + 2) + 2) + 1))
    (hfsDef : fsG = 2 * (2 * (2 * (fc * (Qval + 1) ^ fd) + 2 * fsStmtMax +
      2 * (2 ^ d * (2 * cmL + 2)) + 4 * rwL + 20) + 2 * chL + 2) + 1)
    (hmaxDef : maxOut =
      2 * verifyGrowth + 2 * leafG + 2 * fsG + 4 * ticketMax + 4 * qDecBound +
        4 * (agC * (aCapMax + 2) ^ agD) + 4 * (spC * (sCapMax + 2) ^ spD) + 40)
    {req : ROMWordOp × List Bool} {st : WordROMDraftState d}
    (hreq : req.2.length ≤ Qval)
    (hinv : WordTraceLenInv d sdLen comLen rowLen chalLen normDraftConsStmt a.1 st.1)
    (hpendMem : ∀ t ∈ st.2.pending, (encAgreedTicket t).length ≤ ticketMax)
    {res : List Bool × WordROMDraftState d}
    (hres : res ∈ OracleComp.support (draftConservationHandlerWord d sdLen comLen rowLen chalLen
      expand decWit chalToIdx checkRel bound agreeCap sigBound spendCap a req st)) :
    (WordTraceLenInv d sdLen comLen rowLen chalLen normDraftConsStmt a.1 res.2.1 ∧
      ∀ t ∈ res.2.2.pending, (encAgreedTicket t).length ≤ ticketMax) ∧
      (encProd (encWordVOLETraceState d) encWordROMDraftShadowState res.2).length ≤
        (encProd (encWordVOLETraceState d) encWordROMDraftShadowState st).length + maxOut := by
  have hpkLe : (encWordPair ((Decoder.bits.pair Decoder.bits).decode a.2)).length ≤ pkLenMax := by
    have hlen : a.2.length ≤ (encParamInput a).length := by
      enc_len [encParamInput, encBits_apply]
    exact (hpkDecLen a.2).trans (by
      rw [hpkLenDef]; gcongr pkc * ?_ ^ pkd; enc_len [encBits_apply] at hlen ⊢)
  exact draftStep_inv_helper hreq (hdecBound req.2) hagreePoly hspendPoly hagreeDecLen hspendDecLen
    (hleafPoly req.2) (hfsPoly req.2) hstmtDecLen hqDecDef haCapDef hsCapDef hticketDef hstmtDef
    hfsStmtDef hverDef hleafDef hfsDef hmaxDef
    (by rw [hsdLDef]; simpa [encUnary_apply] using hsdB a.1)
    (by rw [hcmLDef]; simpa [encUnary_apply] using hcmB a.1)
    (by rw [hrwLDef]; simpa [encUnary_apply] using hrwB a.1)
    (by rw [hchLDef]; simpa [encUnary_apply] using hchB a.1) hpkLe hinv hpendMem hres

private theorem extractedDraftAdversaryWordOfROM_isPPTOn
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
      (encProd encParamInput (encProd encBits (encProd (encWordCols d) encVOLECheckTail)))
      encBool)
    (bound : ℕ → ℕ) (hbound : ComputableInPolyTime bound encUnary encNat)
    (agreeCap : ℕ → ℕ → ℕ → ℕ)
    (hagreeCap : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => agreeCap p.1.1 p.1.2 p.2)
      (encProd encNatPair encUnary) encUnary)
    (sigBound : ℕ → ℕ → ℕ)
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) encNatPair encUnary)
    (spendCap : ℕ → ℕ → ℕ)
    (hspendCap : ComputableInPolyTime (fun p : ℕ × ℕ => spendCap p.1 p.2) encNatPair encUnary)
    (A : WordROMDraftConservationAdversary) (hA : IsOraclePPT encBits A)
    {qC qD dc dd ac ad sc sd_ agC agD spC spD lc ld fc fd stC stD pkc pkd
      sdc sdd cmc cmd rwc rwd chc chd : ℕ}
    (hqb : ∀ n x, (A n x).IsQueryBounded (qC * (n + x.length + 2) ^ qD) ∧
      (A n x).QueriesSatisfy fun q => q.2.length ≤ qC * (n + x.length + 2) ^ qD)
    (hdecBound : ∀ r, (encWordROMDraftQuery (wordROMDraftQueryDecoder.decode r)).length ≤
      dc * (r.length + 1) ^ dd)
    (hagreePoly : ∀ x : (ℕ × ℕ) × ℕ, (encUnary (agreeCap x.1.1 x.1.2 x.2)).length ≤
      ac * ((encProd encNatPair encUnary x).length + 1) ^ ad)
    (hspendPoly : ∀ x : ℕ × ℕ, (encUnary (spendCap x.1 x.2)).length ≤
      sc * ((encNatPair x).length + 1) ^ sd_)
    (hagreeDecLen : ∀ r, (encIssueAgreement (issueAgreementDecoder.decode r)).length ≤
      agC * (r.length + 1) ^ agD)
    (hspendDecLen : ∀ r, (encSpendReply (spendReplyDecoder.decode r)).length ≤
      spC * (r.length + 1) ^ spD)
    (hleafPoly : ∀ r, (encWordLeafQuery d ((wordLeafQueryDecoder d).decode r)).length ≤
      lc * (r.length + 1) ^ ld)
    (hfsPoly : ∀ r, (encWordFSQuery (wordFSQueryDecoder.decode r)).length ≤
      fc * (r.length + 1) ^ fd)
    (hstmtDecLen : ∀ s, (encWordROMDraftStmt (wordROMDraftStmtDecoder.decode s)).length ≤
      stC * (s.length + 1) ^ stD)
    (hpkDecLen : ∀ p : List Bool,
      (encWordPair ((Decoder.bits.pair Decoder.bits).decode p)).length ≤ pkc * (p.length + 1) ^ pkd)
    (hsdB : ∀ n, (encUnary (sdLen n)).length ≤ sdc * (n + 1) ^ sdd)
    (hcmB : ∀ n, (encUnary (comLen n)).length ≤ cmc * (n + 1) ^ cmd)
    (hrwB : ∀ n, (encUnary (rowLen n)).length ≤ rwc * (n + 1) ^ rwd)
    (hchB : ∀ n, (encUnary (chalLen n)).length ≤ chc * (n + 1) ^ chd) :
    IsOraclePPT encBits
      (extractedDraftAdversaryWordOfROM d sdLen comLen rowLen chalLen expand decWit chalToIdx
        checkRel bound agreeCap sigBound spendCap A) := by
  let encSt : WordROMDraftState d ↪ List Bool :=
    encProd (encWordVOLETraceState d) encWordROMDraftShadowState
  let Q (a : ℕ × List Bool) : ℕ := qC * (a.1 + a.2.length + 2) ^ qD
  let qDecBound (a : ℕ × List Bool) : ℕ := dc * (Q a + 1) ^ dd
  let aCapMax (a : ℕ × List Bool) : ℕ := ac * (4 * (a.1 + qDecBound a) + 4) ^ ad
  let sCapMax (a : ℕ × List Bool) : ℕ := sc * (4 * (a.1 + qDecBound a) + 4) ^ sd_
  let ticketMax (a : ℕ × List Bool) : ℕ := 2 * qDecBound a + 2 * (agC * (aCapMax a + 2) ^ agD) + 2
  let pkLenMax (a : ℕ × List Bool) : ℕ := pkc * ((encParamInput a).length + 1) ^ pkd
  let stmtMax (a : ℕ × List Bool) : ℕ :=
    4 * pkLenMax a + 4 * ticketMax a + 4 * qDecBound a + 20
  let fsStmtMax (a : ℕ × List Bool) : ℕ := stC * (fc * (Q a + 1) ^ fd + 1) ^ stD
  let sdL (a : ℕ × List Bool) : ℕ := sdc * (a.1 + 1) ^ sdd
  let cmL (a : ℕ × List Bool) : ℕ := cmc * (a.1 + 1) ^ cmd
  let chL (a : ℕ × List Bool) : ℕ := chc * (a.1 + 1) ^ chd
  let rwL (a : ℕ × List Bool) : ℕ := rwc * (a.1 + 1) ^ rwd
  let verifyGrowth (a : ℕ × List Bool) : ℕ :=
    2 ^ d * (2 * (2 * (2 * qDecBound a + 2 * qDecBound a + 4 * 2 ^ d + 12) +
      2 * (2 * sdL a + 2 * cmL a + 2) + 2) + 1) * 2 +
    (2 * (2 * (2 * stmtMax a + 2 * qDecBound a + 2 * (2 ^ d * (2 * cmL a + 2)) + 2 * rwL a +
      qDecBound a + 20) + 2 * chL a + 2) + 1) * 2
  let leafG (a : ℕ × List Bool) : ℕ :=
    2 * (2 * (2 * (lc * (Q a + 1) ^ ld) + 2 * (2 * sdL a + 2 * cmL a + 2) + 2) + 1)
  let fsG (a : ℕ × List Bool) : ℕ :=
    2 * (2 * (2 * (fc * (Q a + 1) ^ fd) + 2 * fsStmtMax a + 2 * (2 ^ d * (2 * cmL a + 2)) +
      4 * rwL a + 20) + 2 * chL a + 2) + 1
  let maxOut (a : ℕ × List Bool) : ℕ :=
    2 * verifyGrowth a + 2 * leafG a + 2 * fsG a + 4 * ticketMax a + 4 * qDecBound a +
      4 * (agC * (aCapMax a + 2) ^ agD) + 4 * (spC * (sCapMax a + 2) ^ spD) + 40
  let inv (a : ℕ × List Bool) (_ : ℕ) (st : WordROMDraftState d) : Prop :=
    WordTraceLenInv d sdLen comLen rowLen chalLen normDraftConsStmt a.1 st.1 ∧
    ∀ t ∈ st.2.pending, (encAgreedTicket t).length ≤ ticketMax a
  rw [IsOraclePPT]
  dsimp only [extractedDraftAdversaryWordOfROM]
  refine ((hA.on.run_interpret_preprocess_open_of_budget (input := encParamInput)
    (operationEncoding := encROMWordOp) (stateEncoding := encSt)
    (handler := draftConservationHandlerWord d sdLen comLen rowLen chalLen expand decWit
      chalToIdx checkRel bound agreeCap sigBound spendCap)
    (prepare := id) (initial := fun _ => (([], []), ⟨[], [], []⟩)) (budget := Q)
    (growth := maxOut) (@ComputableInPolyTime.id' _ encParamInput)
    (isOraclePPTOn_draftConservationHandlerWord d sdLen comLen rowLen chalLen hsdLen hcomLen
      hrowLen hchalLen expand decWit hexpand hdecWit chalToIdx hchalToIdx checkRel hcheckRel
      bound hbound agreeCap hagreeCap sigBound hsigBound spendCap hspendCap)
    (ComputableInPolyTime.const (encOut := encSt) (([], []), ⟨[], [], []⟩))
    (by dsimp only [Q, encParamInput]; fun_prop)
    (fun a => (hqb a.1 a.2).1) (fun a => (hqb a.1 a.2).2) inv
    (fun _ => ⟨by simp [WordTraceLenInv], fun _ h => by cases h⟩) (by growth_poly)
    fun a _ req st _ hreq ⟨hinv, hpendMem⟩ res hres =>
      extractedDraftAdversaryWordOfROM_step_inv d sdLen comLen rowLen chalLen expand decWit
        chalToIdx checkRel bound agreeCap sigBound spendCap hdecBound hagreePoly hspendPoly
        hagreeDecLen hspendDecLen hleafPoly hfsPoly hstmtDecLen hpkDecLen hsdB hcmB hrwB hchB
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hreq hinv hpendMem hres).map
    (ComputableInPolyTime.fst encBits encSt))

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
      (encProd encParamInput (encProd encBits (encProd (encWordCols d) encVOLECheckTail)))
      encBool)
    (bound : ℕ → ℕ) (hbound : ComputableInPolyTime bound encUnary encNat)
    (agreeCap : ℕ → ℕ → ℕ → ℕ)
    (hagreeCap : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => agreeCap p.1.1 p.1.2 p.2)
      (encProd encNatPair encUnary) encUnary)
    (sigBound : ℕ → ℕ → ℕ)
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) encNatPair encUnary)
    (spendCap : ℕ → ℕ → ℕ)
    (hspendCap : ComputableInPolyTime (fun p : ℕ × ℕ => spendCap p.1 p.2) encNatPair encUnary)
    (A : WordROMDraftConservationAdversary) (hA : IsOraclePPT encBits A) :
    IsOraclePPT encBits
      (extractedDraftAdversaryWordOfROM d sdLen comLen rowLen chalLen expand decWit chalToIdx
        checkRel bound agreeCap sigBound spendCap A) := by
  obtain ⟨_, _, hqb⟩ := hA.query_bounds
  obtain ⟨_, _, hdecBound⟩ :=
    wordROMDraftQueryDecoder.computableInPolyTime.polyBounded_length.exists_le
  obtain ⟨_, _, hagreePoly⟩ := hagreeCap.polyBounded_length.exists_le
  obtain ⟨_, _, hspendPoly⟩ := hspendCap.polyBounded_length.exists_le
  obtain ⟨_, _, hagreeDecLen⟩ :=
    issueAgreementDecoder.computableInPolyTime.polyBounded_length.exists_le
  obtain ⟨_, _, hspendDecLen⟩ :=
    spendReplyDecoder.computableInPolyTime.polyBounded_length.exists_le
  obtain ⟨_, _, hleafPoly⟩ :=
    (wordLeafQueryDecoder d).computableInPolyTime.polyBounded_length.exists_le
  obtain ⟨_, _, hfsPoly⟩ := wordFSQueryDecoder.computableInPolyTime.polyBounded_length.exists_le
  obtain ⟨_, _, hstmtDecLen⟩ :=
    wordROMDraftStmtDecoder.computableInPolyTime.polyBounded_length.exists_le
  obtain ⟨_, _, hpkDecLen⟩ :=
    (Decoder.bits.pair Decoder.bits).computableInPolyTime.polyBounded_length.exists_le
  obtain ⟨_, _, hsdB⟩ := hsdLen.polyBounded_length.exists_le
  obtain ⟨_, _, hcmB⟩ := hcomLen.polyBounded_length.exists_le
  obtain ⟨_, _, hrwB⟩ := hrowLen.polyBounded_length.exists_le
  obtain ⟨_, _, hchB⟩ := hchalLen.polyBounded_length.exists_le
  exact extractedDraftAdversaryWordOfROM_isPPTOn d sdLen comLen rowLen chalLen hsdLen hcomLen
    hrowLen hchalLen expand decWit hexpand hdecWit chalToIdx hchalToIdx checkRel hcheckRel bound
    hbound agreeCap hagreeCap sigBound hsigBound spendCap hspendCap A hA hqb
    (fun r => by simpa [encBits_apply] using hdecBound r) hagreePoly hspendPoly
    (fun r => by simpa [encBits_apply] using hagreeDecLen r)
    (fun r => by simpa [encBits_apply] using hspendDecLen r)
    (fun r => by simpa [encBits_apply] using hleafPoly r)
    (fun r => by simpa [encBits_apply] using hfsPoly r)
    (fun s => by simpa [encBits_apply] using hstmtDecLen s)
    (fun p => by simpa [encBits_apply] using hpkDecLen p)
    (fun n => by simpa [encUnary_apply] using hsdB n)
    (fun n => by simpa [encUnary_apply] using hcmB n)
    (fun n => by simpa [encUnary_apply] using hrwB n)
    (fun n => by simpa [encUnary_apply] using hchB n)

end

/-! ## Section 3: Typed adapter, bounded-key adapter, and unextracted word game -/

public section

/-- Translate a typed `ROMDraftConservationSpec` oracle into the word-level
`ROMWordOp × List Bool` interface. -/
private noncomputable def romDraftWordToTypedHandler
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ) (n : ℕ)
    (q : ROMWordOp × List Bool) :
    ProbOracleComp
      (ROMDraftConservationSpec (List Bool) (List Bool) (List Bool) d (sdLen n) (comLen n)
        (rowLen n) (List Bool) (List Bool) (List Bool) (List Bool) (BitString (chalLen n))
        (List Bool) (List Bool))
      (List Bool) :=
  match q.1 with
  | .sign =>
      let rq := wordROMDraftQueryDecoder.decode q.2
      let qt := wordROMDraftQueryToTyped d (comLen n) (rowLen n) rq
      encROMDraftReplyFor qt <$> ProbOracleComp.query (Sum.inl qt)
  | .leaf =>
      let ql := (wordLeafQueryDecoder d).decode q.2
      (fun out : Protocols.VOLE.LeafOutput (sdLen n) (comLen n) =>
        encProd encBits encBits
          (encBitString (sdLen n) out.seedOut, encBitString (comLen n) out.com)) <$>
        ProbOracleComp.query (Sum.inr (Sum.inl ql))
  | .fs =>
      let qfs := wordFSQueryDecoder.decode q.2
      let qTyped := wordFSQueryToTyped d (comLen n) (rowLen n)
        wordROMDraftStmtDecoder.decode qfs
      encBitString (chalLen n) <$> ProbOracleComp.query (Sum.inr (Sum.inr qTyped))

/-- Simulate a `WordROMDraftConservationAdversary` against a typed
`ROMDraftConservationSpec` oracle. -/
private noncomputable def romDraftAdversaryToTyped
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (A : WordROMDraftConservationAdversary) (n : ℕ) (ck pk : List Bool) :
    ProbOracleComp
      (ROMDraftConservationSpec (List Bool) (List Bool) (List Bool) d (sdLen n) (comLen n)
        (rowLen n) (List Bool) (List Bool) (List Bool) (List Bool) (BitString (chalLen n))
        (List Bool) (List Bool))
      (List Bool) :=
  ProbOracleComp.simulate (romDraftWordToTypedHandler d sdLen comLen rowLen chalLen n)
    (A.atKey ck n pk)

/-- Length-gated wrapper around `romDraftAdversaryToTyped` that outputs `[]` (making zero queries)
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

private theorem romDraftWordToTypedHandler_costBounded
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ) (n : ℕ) (q : ROMWordOp × List Bool) :
    OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (Sum.elim romDraftVerifyCost (fun _ => 0)))
        (romDraftWordToTypedHandler d sdLen comLen rowLen chalLen n q)
        (romWordDraftVerifyCost q) ∧
      OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) Protocols.VOLE.voleithLeafCost))
        (romDraftWordToTypedHandler d sdLen comLen rowLen chalLen n q)
        (romWordOpCost .leaf q) ∧
      OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) Protocols.VOLE.voleithFSCost))
        (romDraftWordToTypedHandler d sdLen comLen rowLen chalLen n q)
        (romWordOpCost .fs q) := by
  rcases q with ⟨op, arg⟩
  refine ⟨?_, ?_, ?_⟩
  · cases op
    · simp only [romDraftWordToTypedHandler, romWordDraftVerifyCost,
        OracleComp.isCostBounded_map_iff]
      cases wordROMDraftQueryDecoder.decode arg <;>
        exact (ProbOracleComp.isCostBounded_query _ _).mono
          (by simp [wordROMDraftQueryToTyped, romDraftVerifyCost])
    · simpa [romDraftWordToTypedHandler, romWordDraftVerifyCost,
        OracleComp.isCostBounded_map_iff] using
        (ProbOracleComp.isCostBounded_query _ _).mono (by simp)
    · simpa [romDraftWordToTypedHandler, romWordDraftVerifyCost,
        OracleComp.isCostBounded_map_iff] using
        (ProbOracleComp.isCostBounded_query _ _).mono (by simp)
  · cases op <;>
      simpa [romDraftWordToTypedHandler, romWordOpCost, OracleComp.isCostBounded_map_iff,
        Protocols.VOLE.voleithLeafCost] using
        (ProbOracleComp.isCostBounded_query _ _).mono (by simp [Protocols.VOLE.voleithLeafCost])
  · cases op <;>
      simpa [romDraftWordToTypedHandler, romWordOpCost, OracleComp.isCostBounded_map_iff,
        Protocols.VOLE.voleithFSCost] using
        (ProbOracleComp.isCostBounded_query _ _).mono (by simp [Protocols.VOLE.voleithFSCost])

private theorem isCostBounded_romDraftAdversaryToTypedBounded
    (d : ℕ) (sdLen comLen rowLen chalLen pkBound : ℕ → ℕ)
    {A : WordROMDraftConservationAdversary} {m Q_leaf Q_FS : ℕ → ℕ}
    (hm : ∀ n pk ck, OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) romWordDraftVerifyCost) (A n (encWordPair (pk, ck))) (m n))
    (hleaf : ∀ n pk ck, OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (romWordOpCost .leaf)) (A n (encWordPair (pk, ck))) (Q_leaf n))
    (hfs : ∀ n pk ck, OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (romWordOpCost .fs)) (A n (encWordPair (pk, ck))) (Q_FS n))
    (n : ℕ) (ck pk : List Bool) :
    OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (Sum.elim romDraftVerifyCost (fun _ => 0)))
        (romDraftAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A n ck pk)
        (m n) ∧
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
        (hAb : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) costIn) (A.atKey ck n pk) b) :
        OracleComp.IsCostBounded (Sum.elim (fun _ => 0) costOut)
          (romDraftAdversaryToTyped d sdLen comLen rowLen chalLen A n ck pk) b := by
      dsimp only [romDraftAdversaryToTyped]
      exact ProbOracleComp.isCostBounded_simulate hstep hAb
    exact ⟨hsim _ _ (fun q => (romDraftWordToTypedHandler_costBounded d sdLen comLen rowLen
        chalLen n q).1) (hm n pk ck),
      hsim _ _ (fun q => (romDraftWordToTypedHandler_costBounded d sdLen comLen rowLen
        chalLen n q).2.1) (hleaf n pk ck),
      hsim _ _ (fun q => (romDraftWordToTypedHandler_costBounded d sdLen comLen rowLen
        chalLen n q).2.2) (hfs n pk ck)⟩
  · have hfalse : (pk.length ≤ pkBound n) = False := eq_false hlen
    dsimp only [romDraftAdversaryToTypedBounded]
    simp only [hfalse, ite_false]
    exact ⟨OracleComp.IsCostBounded.pure _ _, OracleComp.IsCostBounded.pure _ _,
      OracleComp.IsCostBounded.pure _ _⟩

/-- Sign-channel handler step for `romUnextractedDraftConservationHandlerWord`. -/
private noncomputable def romDraftUnextractedSignWord
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (S : WordSignatureScheme) {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (n : ℕ) (ck : List Bool) (keys : List Bool × List Bool) (arg : List Bool)
    (roSt : WordVOLETraceState d)
    (srv : ROMDraftServerState (List Bool) (List Bool) (List Bool) PolicyState) :
    ProbComp (List Bool ×
      (WordVOLETraceState d ×
        ROMDraftServerState (List Bool) (List Bool) (List Bool) PolicyState)) :=
  match wordROMDraftQueryDecoder.decode arg with
  | .agreeIssue ctx hint => do
      let (amt?, pst') ← ((policy.policy n ck).agreeIssue ctx hint).run srv.policyState
      match amt? with
      | none =>
          pure (encSilentOption encIssueAgreement none, (roSt, { srv with policyState := pst' }))
      | some amt =>
          pure (encSilentOption encIssueAgreement (some ⟨srv.pending.length, amt⟩),
            (roSt, { srv with policyState := pst', pending := srv.pending ++ [⟨ctx, amt⟩] }))
  | .issue req =>
      match srv.pending[req.ticket]? with
      | none => pure (encSilentOption encBits none, (roSt, srv))
      | some agreed =>
          if req.ticket ∉ srv.consumed ∧ 1 ≤ agreed.amount ∧ agreed.amount < bound n then do
            let vRes ← voleithVerifyWord d sdLen comLen rowLen chalLen expand chalToIdx
              normDraftConsStmt checkRel n ck
              (wordDraftStmt keys.1 (.issue ⟨agreed.ctx, agreed.amount, req.commitment⟩))
              req.proof roSt
            if vRes.1 = true then do
              let σ ← S.sign keys.2 (Conservation.wordTag req.commitment 0)
              let srv' := { srv with
                consumed := req.ticket :: srv.consumed
                accepted := srv.accepted ++ [.issue ⟨agreed.ctx, agreed.amount, req.commitment⟩] }
              pure (encSilentOption encBits (some σ), (vRes.2, srv'))
            else
              pure (encSilentOption encBits none, (vRes.2, srv))
          else
            pure (encSilentOption encBits none, (roSt, srv))
  | .spend req =>
      if req.debit < bound n && !romHasSpentNullifier srv.accepted req.ctx req.nullifier then do
        let vRes ← voleithVerifyWord d sdLen comLen rowLen chalLen expand chalToIdx
          normDraftConsStmt checkRel n ck
          (wordDraftStmt keys.1 (.spend ⟨req.ctx, req.nullifier, req.debit, req.changeCommitment⟩))
          req.proof roSt
        if vRes.1 = true then do
          let (refund?, pst') ← ((policy.policy n ck).chooseRefund req.ctx req.nullifier req.debit
            req.changeCommitment).run srv.policyState
          let srv₁ := { srv with policyState := pst' }
          match refund? with
          | none => pure (encSilentOption encSpendReply none, (vRes.2, srv₁))
          | some refund =>
              if refund < bound n then do
                let σ ← S.sign keys.2 (Conservation.wordTag req.changeCommitment refund)
                let srv₂ := { srv₁ with
                  accepted := srv₁.accepted ++
                    [.spend ⟨req.ctx, req.nullifier, req.debit, refund, req.changeCommitment⟩] }
                pure (encSilentOption encSpendReply (some ⟨refund, σ⟩), (vRes.2, srv₂))
              else
                pure (encSilentOption encSpendReply none, (vRes.2, srv₁))
        else
          pure (encSilentOption encSpendReply none, (vRes.2, srv))
      else
        pure (encSilentOption encSpendReply none, (roSt, srv))

/-- Word-level random-oracle and draft-issuer handler for the unextracted VOLE-ACT
credit-conservation experiment. -/
noncomputable def romUnextractedDraftConservationHandlerWord
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (S : WordSignatureScheme) {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (n : ℕ) (ck : List Bool) (keys : List Bool × List Bool) :
    ((op : ROMWordOp × List Bool) →
      WordVOLETraceState d ×
        ROMDraftServerState (List Bool) (List Bool) (List Bool) PolicyState →
      ProbComp (List Bool ×
        (WordVOLETraceState d ×
          ROMDraftServerState (List Bool) (List Bool) (List Bool) PolicyState)))
  | ⟨.sign, arg⟩, ⟨roSt, srv⟩ =>
      romDraftUnextractedSignWord d sdLen comLen rowLen chalLen expand chalToIdx checkRel S
        policy bound n ck keys arg roSt srv
  | ⟨.leaf, arg⟩, ⟨roSt, srv⟩ => do
      let outSt ← memoizeLeafWord d sdLen comLen n
        ((wordLeafQueryDecoder d).decode arg) roSt.1
      pure (encProd encBits encBits outSt.1, ((outSt.2, roSt.2), srv))
  | ⟨.fs, arg⟩, ⟨roSt, srv⟩ => do
      let outSt ← memoizeFSWord d comLen rowLen chalLen normDraftConsStmt n
        (wordFSQueryDecoder.decode arg) roSt.2
      pure (outSt.1, ((roSt.1, outSt.2), srv))

/-- Execute a word-level unextracted draft conservation adversary `A` against
`romUnextractedDraftConservationHandlerWord` at commitment key `ck` and security parameter `n`. -/
noncomputable def runROMUnextractedDraftConservationWord
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (S : WordSignatureScheme) {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (A : WordROMDraftConservationAdversary) (n : ℕ) (ck : List Bool) :
    ProbComp (ROMConservationExecution (List Bool) (List Bool) (List Bool) (List Bool)) := do
  let keys ← S.keyGen n
  let pst₀ ← (policy.policy n ck).init
  let ⟨targetCtx, _, finalSrv⟩ ←
    ((A n (encWordPair (keys.1, ck))).runState
      (romUnextractedDraftConservationHandlerWord d sdLen comLen rowLen chalLen expand chalToIdx
        checkRel S policy bound n ck keys)).run (([], []), ⟨pst₀, [], [], []⟩)
  pure { publicKey := keys.1, targetCtx := targetCtx, acceptedQueries := finalSrv.accepted }

/-- Word-level unextracted draft-issuer VOLE-ACT credit-conservation game in the random oracle
model: samples `ck ← BitString.sampleList n`, executes `runROMUnextractedDraftConservationWord`,
and evaluates `romConservationAccept`. -/
noncomputable def romUnextractedDraftConservationWordGame
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (S : WordSignatureScheme) {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (A : WordROMDraftConservationAdversary) (n : ℕ) : ProbComp Bool := do
  let ck ← BitString.sampleList n
  let run ← runROMUnextractedDraftConservationWord d sdLen comLen rowLen chalLen expand chalToIdx
    checkRel S policy bound A n ck
  pure (romConservationAccept run)

/-! ## Section 3b: Exact `PMF` equivalence for the unextracted ROM game -/

private theorem eval_voleithVerifyWord_draftStmt_eq
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (n : ℕ) (ck pk : List Bool)
    (q : ROMDraftQueryStmt (List Bool) (List Bool) (List Bool))
    (prf : WordVOLEITHProof) (roSt : WordVOLETraceState d)
    (hs : WordTraceLenInv d sdLen comLen rowLen chalLen normDraftConsStmt n roSt) :
    PMF.map
        (fun x : Bool × WordVOLETraceState d =>
          (x.1, repWordVOLETraceState d sdLen comLen rowLen chalLen
            wordROMDraftStmtDecoder.decode n x.2))
        (voleithVerifyWord d sdLen comLen rowLen chalLen expand chalToIdx
          normDraftConsStmt checkRel n ck (wordDraftStmt pk q) prf roSt).eval =
      (((Protocols.VOLE.voleithVerifyROM (wordExpandBit sdLen rowLen expand n)
          (wordChalToIdxBit d chalLen chalToIdx n)
          (wordVOLECheckRelBit d rowLen chalLen encWordROMDraftStmt checkRel n ck)
          ⟨pk, q⟩ (wordProofToTyped d (comLen n) (rowLen n) prf)).runState
          Protocols.VOLE.voleithMemoizeProg).run
          (repWordVOLETraceState d sdLen comLen rowLen chalLen
            wordROMDraftStmtDecoder.decode n roSt)).eval := by
  have hv := eval_voleithVerifyWord_eq wordROMDraftStmtDecoder d sdLen comLen rowLen
    chalLen expand chalToIdx checkRel n ck (wordDraftStmt pk q) prf roSt hs
  have hstmt : wordROMDraftStmtDecoder.decode (wordDraftStmt pk q) = ⟨pk, q⟩ := by
    dsimp only [wordDraftStmt]
    exact wordROMDraftStmtDecoder.decode_enc _
  have hfun : (fun s => encWordROMDraftStmt s) = ⇑encWordROMDraftStmt := rfl
  rw [hstmt, hfun] at hv
  exact hv

private theorem romDraftUnextracted_sign_step_inv
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (S : WordSignatureScheme) {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (n : ℕ) (ck : List Bool) (keys : List Bool × List Bool) (arg : List Bool)
    (roSt roSt' : WordVOLETraceState d)
    (srv srv' : ROMDraftServerState (List Bool) (List Bool) (List Bool) PolicyState)
    (hs : WordTraceLenInv d sdLen comLen rowLen chalLen normDraftConsStmt n roSt)
    {a : List Bool}
    (ha : (a, roSt', srv') ∈ (romDraftUnextractedSignWord d sdLen comLen rowLen chalLen expand
      chalToIdx checkRel S policy bound n ck keys arg roSt srv).eval.support) :
    WordTraceLenInv d sdLen comLen rowLen chalLen normDraftConsStmt n roSt' := by
  dsimp only [romDraftUnextractedSignWord] at ha
  cases hq : wordROMDraftQueryDecoder.decode arg with
  | agreeIssue ctx hint =>
      simp only [hq, ProbComp.eval_bind, PMF.mem_support_bind_iff] at ha
      rcases ha with ⟨⟨amt?, _⟩, -, hfin⟩
      cases amt? <;>
        simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hfin <;>
        · rcases hfin with ⟨rfl, rfl, rfl⟩; exact hs
  | issue ireq =>
      simp only [hq] at ha
      rcases hpend : srv.pending[ireq.ticket]? with _ | agreed <;> simp only [hpend] at ha
      · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at ha
        rcases ha with ⟨rfl, rfl, rfl⟩; exact hs
      · split_ifs at ha
        · simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff] at ha
          rcases ha with ⟨vRes, hvMem, hfin⟩
          have hV := (voleithVerifyWord_support d sdLen comLen rowLen chalLen expand chalToIdx
            normDraftConsStmt normDraftConsStmt_idem checkRel n ck _ _ roSt hs hvMem).1
          split_ifs at hfin
          · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
              PMF.mem_support_pure_iff, Prod.mk.injEq] at hfin
            rcases hfin with ⟨_, _, rfl, rfl, rfl⟩; exact hV
          · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hfin
            rcases hfin with ⟨rfl, rfl, rfl⟩; exact hV
        · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at ha
          rcases ha with ⟨rfl, rfl, rfl⟩; exact hs
  | spend sreq =>
      simp only [hq] at ha
      split_ifs at ha
      · simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff] at ha
        rcases ha with ⟨vRes, hvMem, hfin⟩
        have hV := (voleithVerifyWord_support d sdLen comLen rowLen chalLen expand chalToIdx
          normDraftConsStmt normDraftConsStmt_idem checkRel n ck _ _ roSt hs hvMem).1
        split_ifs at hfin
        · simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hfin
          rcases hfin with ⟨⟨refund?, _⟩, -, hfin⟩
          cases refund?
          · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hfin
            rcases hfin with ⟨rfl, rfl, rfl⟩; exact hV
          · dsimp only at hfin; split_ifs at hfin
            · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
                PMF.mem_support_pure_iff, Prod.mk.injEq] at hfin
              rcases hfin with ⟨_, _, rfl, rfl, rfl⟩; exact hV
            · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hfin
              rcases hfin with ⟨rfl, rfl, rfl⟩; exact hV
        · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hfin
          rcases hfin with ⟨rfl, rfl, rfl⟩; exact hV
      · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at ha
        rcases ha with ⟨rfl, rfl, rfl⟩; exact hs

private theorem romDraftUnextracted_step_inv
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (S : WordSignatureScheme) {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (n : ℕ) (ck : List Bool) (keys : List Bool × List Bool)
    (q : ROMWordOp × List Bool)
    (s : WordVOLETraceState d ×
      ROMDraftServerState (List Bool) (List Bool) (List Bool) PolicyState)
    (hs : WordTraceLenInv d sdLen comLen rowLen chalLen normDraftConsStmt n s.1)
    {a : List Bool}
    {s' : WordVOLETraceState d ×
      ROMDraftServerState (List Bool) (List Bool) (List Bool) PolicyState}
    (ha : (a, s') ∈ (romUnextractedDraftConservationHandlerWord d sdLen comLen rowLen chalLen
      expand chalToIdx checkRel S policy bound n ck keys q s).eval.support) :
    WordTraceLenInv d sdLen comLen rowLen chalLen normDraftConsStmt n s'.1 := by
  rcases q with ⟨op, arg⟩
  rcases s with ⟨roSt, srv⟩
  rcases s' with ⟨roSt', srv'⟩
  cases op with
  | sign =>
      dsimp only [romUnextractedDraftConservationHandlerWord] at ha
      exact romDraftUnextracted_sign_step_inv d sdLen comLen rowLen chalLen expand chalToIdx
        checkRel S policy bound n ck keys arg roSt roSt' srv srv' hs ha
  | leaf =>
      simp only [romUnextractedDraftConservationHandlerWord, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at ha
      rcases ha with ⟨outSt, houtSt, rfl, rfl, rfl⟩
      exact ⟨(memoizeLeafWord_support d sdLen comLen n
        ((wordLeafQueryDecoder d).decode arg) roSt.1 hs.1 houtSt).1, hs.2⟩
  | fs =>
      simp only [romUnextractedDraftConservationHandlerWord, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at ha
      rcases ha with ⟨outSt, houtSt, rfl, rfl, rfl⟩
      exact ⟨hs.1, (memoizeFSWord_support d comLen rowLen chalLen normDraftConsStmt
        normDraftConsStmt_idem n (wordFSQueryDecoder.decode arg) roSt.2 hs.2 houtSt).1⟩

private theorem romDraftUnextracted_sign_sim
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (S : WordSignatureScheme) {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (n : ℕ) (ck : List Bool) (keys : List Bool × List Bool) (arg : List Bool)
    (roSt : WordVOLETraceState d)
    (srv : ROMDraftServerState (List Bool) (List Bool) (List Bool) PolicyState)
    (hs : WordTraceLenInv d sdLen comLen rowLen chalLen normDraftConsStmt n roSt) :
    PMF.map
        (fun x : List Bool × WordVOLETraceState d ×
            ROMDraftServerState (List Bool) (List Bool) (List Bool) PolicyState =>
          (x.1, repWordVOLETraceState d sdLen comLen rowLen chalLen
            wordROMDraftStmtDecoder.decode n x.2.1, x.2.2))
        (romDraftUnextractedSignWord d sdLen comLen rowLen chalLen expand chalToIdx checkRel S
          policy bound n ck keys arg roSt srv).eval =
      ProbComp.eval
        (((romDraftWordToTypedHandler d sdLen comLen rowLen chalLen n (.sign, arg)).runState
          (romDraftOracleProg (wordExpandBit sdLen rowLen expand n)
            (wordChalToIdxBit d chalLen chalToIdx n) Prod.mk
            (Conservation.pairScheme S Conservation.wordTag n) (policy.policy n ck)
            (wordVOLECheckRelBit d rowLen chalLen encWordROMDraftStmt checkRel n ck)
            (bound n) keys)).run
          (repWordVOLETraceState d sdLen comLen rowLen chalLen
            wordROMDraftStmtDecoder.decode n roSt, srv)) := by
  rw [ProbOracleComp.eval_runState]
  dsimp only [romDraftUnextractedSignWord, romDraftWordToTypedHandler, StateT.run]
  cases hq : wordROMDraftQueryDecoder.decode arg with
  | agreeIssue ctx hint =>
      simp only [wordROMDraftQueryToTyped, romDraftOracleProg,
        romDraftServerStep, runWith_norm, pmf_norm, ProbComp.eval_map, ProbComp.eval_bind]
      refine congrArg (PMF.bind _) (funext fun ⟨amt?, pst'⟩ => ?_)
      cases amt? <;> simp [encROMDraftReplyFor, encSilentOption_none, encSilentOption_some,
        ProbComp.eval_pure, Prod.map]
  | issue ireq =>
      simp only [wordROMDraftQueryToTyped, romDraftOracleProg,
        romDraftServerStep, runWith_norm, pmf_norm]
      rcases srv.pending[ireq.ticket]? with _ | agreed
      · simp [encROMDraftReplyFor, encSilentOption_none, ProbComp.eval_pure, Prod.map]
      · dsimp only
        split_ifs
        · have hv := eval_voleithVerifyWord_draftStmt_eq d sdLen comLen rowLen chalLen expand
            chalToIdx checkRel n ck keys.1 (.issue ⟨agreed.ctx, agreed.amount, ireq.commitment⟩)
            ireq.proof roSt hs
          simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
            pmf_norm]
          rw [← hv]
          simp only [PMF.bind_map, Function.comp_def]
          refine congrArg (PMF.bind _) (funext fun vRes => ?_)
          split_ifs <;> simp [encROMDraftReplyFor, encOption, Conservation.pairScheme,
            ProbComp.eval_pure, PMF.map_comp, Function.comp_def, Prod.map]
        · simp [encROMDraftReplyFor, encSilentOption_none, ProbComp.eval_pure, Prod.map]
  | spend sreq =>
      simp only [wordROMDraftQueryToTyped, romDraftOracleProg,
        romDraftServerStep, runWith_norm, pmf_norm]
      split_ifs
      · have hv := eval_voleithVerifyWord_draftStmt_eq d sdLen comLen rowLen chalLen expand
          chalToIdx checkRel n ck keys.1
          (.spend ⟨sreq.ctx, sreq.nullifier, sreq.debit, sreq.changeCommitment⟩)
          sreq.proof roSt hs
        simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
          pmf_norm]
        rw [← hv]
        simp only [PMF.bind_map, Function.comp_def]
        refine congrArg (PMF.bind _) (funext fun vRes => ?_)
        split_ifs
        · dsimp only [StateT.run]
          simp only [ProbComp.eval_bind, PMF.map_bind]
          refine congrArg (PMF.bind _) (funext fun ⟨refund?, pst'⟩ => ?_)
          cases refund?
          · simp [encROMDraftReplyFor, encOption, ProbComp.eval_pure, Prod.map]
          · dsimp only
            split_ifs <;> simp [encROMDraftReplyFor, encOption, Conservation.pairScheme,
              ProbComp.eval_pure, PMF.map_comp, Function.comp_def, Prod.map]
        · simp [encROMDraftReplyFor, encSilentOption_none, ProbComp.eval_pure, Prod.map]
      · simp [encROMDraftReplyFor, encSilentOption_none, ProbComp.eval_pure, Prod.map]

private theorem eval_runROMUnextractedDraftConservation_eq (d : ℕ)
    (sdLen comLen rowLen chalLen pkBound : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (S : WordSignatureScheme) {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (A : WordROMDraftConservationAdversary) (n : ℕ) (ck : List Bool)
    (hpk : ∀ pk sk, (pk, sk) ∈ (S.keyGen n).eval.support → pk.length ≤ pkBound n) :
    (runROMUnextractedDraftConservationWord d sdLen comLen rowLen chalLen expand chalToIdx
      checkRel S policy bound A n ck).eval =
    (runROMUnextractedDraftConservation (wordExpandBit sdLen rowLen expand n)
      (wordChalToIdxBit d chalLen chalToIdx n) Prod.mk
      (wordVOLECheckRelBit d rowLen chalLen encWordROMDraftStmt checkRel n ck)
      (Conservation.pairScheme S Conservation.wordTag n) (policy.policy n ck) (bound n)
      (romDraftAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A n ck)).eval := by
  unfold runROMUnextractedDraftConservationWord runROMUnextractedDraftConservation
  simp only [ProbComp.eval_bind]
  refine PMF.bind_congr_on_support (S.keyGen n).eval _ _ fun keys hmem => ?_
  refine PMF.bind_congr_on_support _ _ _ fun pst₀ _ => ?_
  have hpkLen : keys.1.length ≤ pkBound n := hpk keys.1 keys.2 hmem
  simp only [romDraftAdversaryToTypedBounded, hpkLen, ↓reduceIte, romDraftAdversaryToTyped,
    WordROMDraftConservationAdversary.atKey]
  rw [ProbOracleComp.eval_runState, eval_runState_simulate]
  let represent : WordVOLETraceState d ×
      ROMDraftServerState (List Bool) (List Bool) (List Bool) PolicyState → _ :=
    fun s => (repWordVOLETraceState d sdLen comLen rowLen chalLen
      wordROMDraftStmtDecoder.decode n s.1, s.2)
  let inv : WordVOLETraceState d ×
      ROMDraftServerState (List Bool) (List Bool) (List Bool) PolicyState → Prop :=
    fun s => WordTraceLenInv d sdLen comLen rowLen chalLen normDraftConsStmt n s.1
  have hSim : ∀ q s, inv s → PMF.map (fun x => match x with | (a, s') => (a, represent s'))
      ((romUnextractedDraftConservationHandlerWord d sdLen comLen rowLen chalLen expand chalToIdx
        checkRel S policy bound n ck keys q s).eval) =
      (((romDraftWordToTypedHandler d sdLen comLen rowLen chalLen n q).runState
        (romDraftOracleProg (wordExpandBit sdLen rowLen expand n)
          (wordChalToIdxBit d chalLen chalToIdx n) Prod.mk
          (Conservation.pairScheme S Conservation.wordTag n) (policy.policy n ck)
          (wordVOLECheckRelBit d rowLen chalLen encWordROMDraftStmt checkRel n ck)
          (bound n) keys)).run (represent s)).eval := by
    intro ⟨op, arg⟩ ⟨roSt, srv⟩ hs
    cases op with
    | sign =>
        dsimp only [romUnextractedDraftConservationHandlerWord, represent]
        exact romDraftUnextracted_sign_sim d sdLen comLen rowLen chalLen expand
          chalToIdx checkRel S policy bound n ck keys arg roSt srv hs
    | leaf =>
        rw [ProbOracleComp.eval_runState]
        simp only [romUnextractedDraftConservationHandlerWord, romDraftWordToTypedHandler,
          romDraftOracleProg, romDraftServerStep, Protocols.VOLE.voleithMemoizeProg, StateT.run,
          OracleComp.sumHandler, RandomOracle.zoomStateT, represent, repWordVOLETraceState,
          runWith_norm, pmf_norm]
        rw [← eval_memoizeLeafWord_eq d sdLen comLen n ((wordLeafQueryDecoder d).decode arg) roSt.1]
        simp only [← PMF.bind_pure_comp, pmf_norm]
        refine PMF.bind_congr_on_support _ _ _ fun outSt houtSt => ?_
        have hlen := memoizeLeafWord_support d sdLen comLen n
          ((wordLeafQueryDecoder d).decode arg) roSt.1 hs.1 houtSt
        simp only [encBitString_apply, BitString.ofFn_ofList hlen.2.1,
          BitString.ofFn_ofList hlen.2.2.1]
    | fs =>
        rw [ProbOracleComp.eval_runState]
        simp only [romUnextractedDraftConservationHandlerWord, romDraftWordToTypedHandler,
          romDraftOracleProg, romDraftServerStep, Protocols.VOLE.voleithMemoizeProg, StateT.run,
          OracleComp.sumHandler, RandomOracle.zoomStateT, represent, repWordVOLETraceState,
          runWith_norm, pmf_norm]
        rw [← eval_memoizeFSWord_eq wordROMDraftStmtDecoder d comLen rowLen chalLen n
          (wordFSQueryDecoder.decode arg) roSt.2 fun q0 d0 hmem => (hs.2 q0 d0 hmem).1]
        simp only [← PMF.bind_pure_comp, pmf_norm]
        refine PMF.bind_congr_on_support _ _ _ fun outSt houtSt => ?_
        have hlen := memoizeFSWord_support d comLen rowLen chalLen normDraftConsStmt
          normDraftConsStmt_idem n (wordFSQueryDecoder.decode arg) roSt.2 hs.2 houtSt
        simp only [encBitString_apply, BitString.ofFn_ofList hlen.2.1]
  have hBisim := ProbOracleComp.runWith_map_state_of_invariant
    (fun q s =>
      (romUnextractedDraftConservationHandlerWord d sdLen comLen rowLen chalLen expand chalToIdx
        checkRel S policy bound n ck keys q s).eval)
    (fun q s =>
      (((romDraftWordToTypedHandler d sdLen comLen rowLen chalLen n q).runState
        (romDraftOracleProg (wordExpandBit sdLen rowLen expand n)
          (wordChalToIdxBit d chalLen chalToIdx n) Prod.mk
          (Conservation.pairScheme S Conservation.wordTag n) (policy.policy n ck)
          (wordVOLECheckRelBit d rowLen chalLen encWordROMDraftStmt checkRel n ck)
          (bound n) keys)).run s).eval)
    represent inv
    (romDraftUnextracted_step_inv d sdLen comLen rowLen chalLen expand chalToIdx checkRel S policy
      bound n ck keys)
    hSim (A n (encWordPair (keys.1, ck))) (([], []), ⟨pst₀, [], [], []⟩)
    (by simp [inv, WordTraceLenInv])
  have hRep0 : represent (([], []), ⟨pst₀, [], [], []⟩) = (([], []), ⟨pst₀, [], [], []⟩) := by
    simp [represent, repWordVOLETraceState, repWordLeafTrace, repWordFSTrace]
  let f : List Bool × (Protocols.VOLE.VOLEITHTraceState d (sdLen n) (comLen n) (rowLen n)
        (ROMDraftStmt (List Bool) (List Bool) (List Bool) (List Bool)) (List Bool) (List Bool)
        (List Bool) (BitString (chalLen n)) ×
        ROMDraftServerState (List Bool) (List Bool) (List Bool) PolicyState) →
      PMF (ROMConservationExecution (List Bool) (List Bool) (List Bool) (List Bool)) :=
    fun x => PMF.pure ⟨keys.1, x.1, x.2.2.accepted⟩
  have hbind := congrArg (PMF.bind · f) hBisim
  simpa only [f, PMF.bind_map, Function.comp_def, represent, hRep0, ProbComp.eval_pure] using hbind

/-! ## Section 4: `PMF` law equality with `extractedDraftConservationExperiment` and transfer -/

private theorem list_take_succ_encSilentOption {α : Type} (encA : α ↪ List Bool) {cap : ℕ}
    {opt : Option α} (hopt : ∀ x, opt = some x → (encA x).length ≤ cap) :
    List.take (cap + 1) (encSilentOption encA opt) = encSilentOption encA opt := by
  refine List.take_of_length_le ?_
  cases opt with
  | none => simp [encSilentOption_none]
  | some x =>
      have hlen := hopt x rfl
      rw [encSilentOption_some, List.length_cons]
      omega

private theorem runWith_map_state_of_budget {Query α State State' : Type} {spec : Query → Type}
    (oracle : (q : Query) → StateT State PMF (spec q))
    (oracle' : (q : Query) → StateT State' PMF (spec q))
    (represent : State → State') (invariant : ℕ → State → Prop) (P : Query → Prop)
    (preserve : ∀ q rem s, invariant (rem + 1) s → P q →
      ∀ a s', (a, s') ∈ (oracle q s).support → invariant rem s')
    (step : ∀ q rem s, invariant (rem + 1) s → P q →
      (oracle q s).map (fun (a, s') => (a, represent s')) = oracle' q (represent s))
    (program : ProbOracleComp spec α) (rem : ℕ) (s : State)
    (hB : program.IsQueryBounded rem) (hP : program.QueriesSatisfy P) (hs : invariant rem s) :
    (ProbOracleComp.runWith oracle program s).map (fun (a, s') => (a, represent s')) =
      ProbOracleComp.runWith oracle' program (represent s) := by
  induction program using ProbOracleComp.induction generalizing rem s with
  | pure a => simp [ProbOracleComp.runWith_pure, PMF.pure_map]
  | sample_bind m cont ih =>
      rw [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_sample_bind, PMF.map_bind]
      rw [ProbOracleComp.sample_unifFin] at hB hP
      have hsub : PFunctor.FreeM.liftBind (Sum.inl m) cont =
          (OracleComp.query (Sum.inl m) : ProbOracleComp spec _) >>= cont := by
        simp [OracleComp.query]
      have hB' := (OracleComp.IsCostBounded.liftBind_iff.mp (hsub ▸ hB)).2
      have hP' := (OracleComp.QueriesSatisfy.liftBind_iff.mp (hsub ▸ hP)).2
      simp only [Sum.elim_inl, Nat.sub_zero] at hB'
      exact congrArg (PMF.bind _) (funext fun i => ih i rem s (hB' i) (hP' i) hs)
  | query_bind q cont ih =>
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_query, PMF.map_bind]
      have hsub : PFunctor.FreeM.liftBind (Sum.inr q) cont =
          ProbOracleComp.query q >>= cont := by
        simp [ProbOracleComp.query, OracleComp.query]
      obtain ⟨hle, hB'⟩ := OracleComp.IsCostBounded.liftBind_iff.mp (hsub ▸ hB)
      obtain ⟨hqP, hP'⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp (hsub ▸ hP)
      simp only [Sum.elim_inr] at hle hB' hqP
      obtain ⟨r, rfl⟩ : ∃ r, rem = r + 1 := ⟨rem - 1, by omega⟩
      have hB'' : ∀ a, ProbOracleComp.IsQueryBounded (cont a) r := by
        simpa only [Nat.add_sub_cancel] using hB'
      rw [← step q r s hs hqP, PMF.bind_map]
      exact PMF.bind_congr_on_support _ _ _ fun ⟨a, s'⟩ hmem =>
        ih a r s' (hB'' a) (hP' a) (preserve q r s hs hqP a s' hmem)

private def draftOracleAgreeCapCond {State : Type}
    (agreeCap : ℕ → ℕ → ℕ → ℕ) (sigBound spendCap : ℕ → ℕ → ℕ)
    (oracle : (q : DraftQuery (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      (List Bool)) → State → PMF (draftReply (List Bool) q × State))
    (extInv : ℕ → State → Prop) (n argMax : ℕ) : Prop :=
  (∀ rem st, extInv (rem + 1) st → extInv rem st) ∧
  (∀ rem ctx hint st ans st', extInv (rem + 1) st →
    (encProd encBits encBits (ctx, hint)).length ≤ argMax →
    (ans, st') ∈ (oracle (.agreeIssue ctx hint) st).support →
    extInv rem st' ∧ ∀ ag, ans = some ag →
      (encIssueAgreement ag).length ≤ agreeCap n ctx.length hint.length) ∧
  (∀ rem ireq st ans st', extInv (rem + 1) st →
    (ans, st') ∈ (oracle (.issue ireq) st).support →
    extInv rem st' ∧ ∀ sig, ans = some sig →
      sig.length ≤ sigBound n (Conservation.wordTag ireq.commitment 0).length) ∧
  (∀ rem sreq st ans st', extInv (rem + 1) st →
    (encProd encBits (encProd encBits (encProd encNat encBits))
      (sreq.ctx, sreq.nullifier, sreq.debit, sreq.changeCommitment)).length ≤ argMax →
    (ans, st') ∈ (oracle (.spend sreq) st).support →
    extInv rem st' ∧ ∀ rep, ans = some rep →
      (encSpendReply rep).length ≤ spendCap n sreq.changeCommitment.length)

private theorem romDraftToExtracted_issue_pres {State : Type}
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand decWit : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (bound : ℕ → ℕ) (agreeCap : ℕ → ℕ → ℕ → ℕ) (sigBound spendCap : ℕ → ℕ → ℕ)
    (n : ℕ) (ck pk : List Bool) {argMax : ℕ}
    (oracle : (q : DraftQuery (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      (List Bool)) → State → PMF (draftReply (List Bool) q × State))
    (extInv : ℕ → State → Prop)
    (horacle : draftOracleAgreeCapCond agreeCap sigBound spendCap oracle extInv n argMax)
    (ireq : WordROMDraftIssueRequest) (rem : ℕ)
    (roSt : WordVOLETraceState d) (sh : WordROMDraftShadowState) (st : State)
    (hs : WordTraceLenInv d sdLen comLen rowLen chalLen normDraftConsStmt n roSt ∧
      extInv (rem + 1) st)
    {a : List Bool} {roSt' : WordVOLETraceState d} {sh' : WordROMDraftShadowState} {st' : State}
    (ha : (a, (roSt', sh'), st') ∈ (PMF.map (fun x => (x.1.1, (x.1.2, x.2)))
      (ProbOracleComp.runWith
        (fun r ext => ProbOracleComp.runWith oracle
          (encDraftReplyFor (draftQueryDecoder.decode r.2) <$>
            ProbOracleComp.query (draftQueryDecoder.decode r.2)) ext)
        (draftIssueBranchWord d sdLen comLen rowLen chalLen expand decWit chalToIdx checkRel
          bound sigBound (n, encWordPair (pk, ck)) ireq (roSt, sh))
        st)).support) :
    WordTraceLenInv d sdLen comLen rowLen chalLen normDraftConsStmt n roSt' ∧ extInv rem st' := by
  simp only [draftIssueBranchWord, draftIssueVerifiedStep, draftIssueDispatchWord,
    draftConsVerifyStep, (Decoder.bits.pair Decoder.bits).decode_enc] at ha
  rcases srv_match : sh.pending[ireq.ticket]? with _ | agreed <;> simp only [srv_match] at ha
  · simp only [runWith_norm, pmf_norm, PMF.mem_support_pure_iff, Prod.mk.injEq] at ha
    rcases ha with ⟨rfl, ⟨rfl, rfl⟩, rfl⟩
    exact ⟨hs.1, horacle.1 rem st' hs.2⟩
  · split_ifs at ha with hcond
    · simp only [runWith_norm, pmf_norm, PMF.mem_support_bind_iff] at ha
      rcases ha with ⟨vRes, hvMem, hfin⟩
      have hV := (voleithVerifyWord_support d sdLen comLen rowLen chalLen expand chalToIdx
        normDraftConsStmt normDraftConsStmt_idem checkRel n ck _ ireq.proof roSt hs.1 hvMem).1
      by_cases hok : vRes.1 = true
      · simp only [hok, ↓reduceIte] at hfin
        cases hw : wordROMConservationWitnessDecoder.decode
            (extractWitnessBitsFromTrace d sdLen comLen rowLen expand decWit n roSt.1
              ireq.proof)
        · simp only [hw, draftIssueForwardWord, runWith_norm, pmf_norm,
            PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hfin
          rcases hfin with ⟨⟨sig?, st1⟩, hqS, rfl, ⟨rfl, rfl⟩, rfl⟩
          revert sig? hqS; rw [draftQueryDecoder.decode_enc]; intro sig? hqS
          exact ⟨hV, (horacle.2.2.1 rem _ st _ st' hs.2 hqS).1⟩
        · simp only [hw, runWith_norm, pmf_norm, PMF.mem_support_pure_iff, Prod.mk.injEq] at hfin
          rcases hfin with ⟨rfl, ⟨rfl, rfl⟩, rfl⟩
          exact ⟨hV, horacle.1 rem st' hs.2⟩
      · simp only [eq_false hok, ↓reduceIte, runWith_norm, pmf_norm, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at hfin
        rcases hfin with ⟨rfl, ⟨rfl, rfl⟩, rfl⟩
        exact ⟨hV, horacle.1 rem st' hs.2⟩
    · simp only [runWith_norm, pmf_norm, PMF.mem_support_pure_iff, Prod.mk.injEq] at ha
      rcases ha with ⟨rfl, ⟨rfl, rfl⟩, rfl⟩
      exact ⟨hs.1, horacle.1 rem st' hs.2⟩

private theorem romDraftToExtracted_spend_pres {State : Type}
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand decWit : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (bound : ℕ → ℕ) (agreeCap : ℕ → ℕ → ℕ → ℕ) (sigBound spendCap : ℕ → ℕ → ℕ)
    (n : ℕ) (ck pk : List Bool) {argMax : ℕ}
    (oracle : (q : DraftQuery (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      (List Bool)) → State → PMF (draftReply (List Bool) q × State))
    (extInv : ℕ → State → Prop)
    (horacle : draftOracleAgreeCapCond agreeCap sigBound spendCap oracle extInv n argMax)
    (sreq : WordROMDraftSpendRequest)
    (harg : (encProd encBits (encProd encBits (encProd encNat encBits))
      (sreq.ctx, sreq.nullifier, sreq.debit, sreq.changeCommitment)).length ≤ argMax)
    (rem : ℕ) (roSt : WordVOLETraceState d) (sh : WordROMDraftShadowState) (st : State)
    (hs : WordTraceLenInv d sdLen comLen rowLen chalLen normDraftConsStmt n roSt ∧
      extInv (rem + 1) st)
    {a : List Bool} {roSt' : WordVOLETraceState d} {sh' : WordROMDraftShadowState} {st' : State}
    (ha : (a, (roSt', sh'), st') ∈ (PMF.map (fun x => (x.1.1, (x.1.2, x.2)))
      (ProbOracleComp.runWith
        (fun r ext => ProbOracleComp.runWith oracle
          (encDraftReplyFor (draftQueryDecoder.decode r.2) <$>
            ProbOracleComp.query (draftQueryDecoder.decode r.2)) ext)
        (draftSpendBranchWord d sdLen comLen rowLen chalLen expand decWit chalToIdx checkRel
          bound spendCap (n, encWordPair (pk, ck)) sreq (roSt, sh))
        st)).support) :
    WordTraceLenInv d sdLen comLen rowLen chalLen normDraftConsStmt n roSt' ∧ extInv rem st' := by
  simp only [draftSpendBranchWord, draftSpendVerifiedStep, draftSpendDispatchWord,
    draftConsVerifyStep, (Decoder.bits.pair Decoder.bits).decode_enc] at ha
  split_ifs at ha with hcond
  · simp only [runWith_norm, pmf_norm, PMF.mem_support_bind_iff] at ha
    rcases ha with ⟨vRes, hvMem, hfin⟩
    have hV := (voleithVerifyWord_support d sdLen comLen rowLen chalLen expand chalToIdx
      normDraftConsStmt normDraftConsStmt_idem checkRel n ck _ sreq.proof roSt hs.1 hvMem).1
    by_cases hok : vRes.1 = true
    · simp only [hok, ↓reduceIte] at hfin
      cases hw : wordROMConservationWitnessDecoder.decode
          (extractWitnessBitsFromTrace d sdLen comLen rowLen expand decWit n roSt.1
            sreq.proof)
      · simp only [hw, runWith_norm, pmf_norm, PMF.mem_support_pure_iff, Prod.mk.injEq] at hfin
        rcases hfin with ⟨rfl, ⟨rfl, rfl⟩, rfl⟩
        exact ⟨hV, horacle.1 rem st' hs.2⟩
      · simp only [hw, draftSpendForwardWord, runWith_norm, pmf_norm,
          PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hfin
        rcases hfin with ⟨⟨rep?, st1⟩, hqS, rfl, ⟨rfl, rfl⟩, rfl⟩
        revert rep? hqS; rw [draftQueryDecoder.decode_enc]; intro rep? hqS
        exact ⟨hV, (horacle.2.2.2 rem _ st _ st' hs.2 harg hqS).1⟩
    · simp only [eq_false hok, ↓reduceIte, runWith_norm, pmf_norm, PMF.mem_support_pure_iff,
        Prod.mk.injEq] at hfin
      rcases hfin with ⟨rfl, ⟨rfl, rfl⟩, rfl⟩
      exact ⟨hV, horacle.1 rem st' hs.2⟩
  · simp only [runWith_norm, pmf_norm, PMF.mem_support_pure_iff, Prod.mk.injEq] at ha
    rcases ha with ⟨rfl, ⟨rfl, rfl⟩, rfl⟩
    exact ⟨hs.1, horacle.1 rem st' hs.2⟩

private theorem romDraftToExtracted_pres {State : Type}
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand decWit : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (bound : ℕ → ℕ) (agreeCap : ℕ → ℕ → ℕ → ℕ) (sigBound spendCap : ℕ → ℕ → ℕ)
    (n : ℕ) (ck pk : List Bool) {Q_A argMax : ℕ}
    (hdecQ : ∀ arg, arg.length ≤ Q_A →
      (encWordROMDraftQuery (wordROMDraftQueryDecoder.decode arg)).length ≤ argMax)
    (oracle : (q : DraftQuery (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      (List Bool)) → State → PMF (draftReply (List Bool) q × State))
    (extInv : ℕ → State → Prop)
    (horacle : draftOracleAgreeCapCond agreeCap sigBound spendCap oracle extInv n argMax)
    (q : ROMWordOp × List Bool) (rem : ℕ)
    (s : (WordVOLETraceState d × WordROMDraftShadowState) × State)
    (hs : WordTraceLenInv d sdLen comLen rowLen chalLen normDraftConsStmt n s.1.1 ∧
      extInv (rem + 1) s.2) (hP : q.2.length ≤ Q_A)
    {a : List Bool} {s' : (WordVOLETraceState d × WordROMDraftShadowState) × State}
    (ha : (a, s') ∈ (PMF.map (fun x => (x.1.1, (x.1.2, x.2)))
      (ProbOracleComp.runWith
        (fun r ext => ProbOracleComp.runWith oracle
          (encDraftReplyFor (draftQueryDecoder.decode r.2) <$>
            ProbOracleComp.query (draftQueryDecoder.decode r.2)) ext)
        (draftConservationHandlerWord d sdLen comLen rowLen chalLen expand decWit chalToIdx
          checkRel bound agreeCap sigBound spendCap (n, encWordPair (pk, ck)) q s.1)
        s.2)).support) :
    WordTraceLenInv d sdLen comLen rowLen chalLen normDraftConsStmt n s'.1.1 ∧
      extInv rem s'.2 := by
  have hqdec := hdecQ q.2 hP
  rcases q with ⟨op, arg⟩
  rcases s with ⟨⟨roSt, sh⟩, st⟩
  rcases s' with ⟨⟨roSt', sh'⟩, st'⟩
  cases op with
  | sign =>
      dsimp only [draftConservationHandlerWord, draftSignBranchWord] at ha
      cases hq : wordROMDraftQueryDecoder.decode arg with
      | agreeIssue ctx hint =>
          have harg : (encProd encBits encBits (ctx, hint)).length ≤ argMax := by
            simp only [hq] at hqdec
            enc_len [encWordROMDraftQuery, wordROMDraftQueryEquiv, Function.Embedding.trans_apply,
              Equiv.coe_toEmbedding, Equiv.coe_fn_mk, encSum_inl, List.length_cons] at hqdec ⊢
          simp only [hq, draftAgreeBranchWord, runWith_norm, pmf_norm,
            PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at ha
          rcases ha with ⟨⟨ans, st1⟩, hqS, rfl, ⟨rfl, rfl⟩, rfl⟩
          revert ans hqS; rw [draftQueryDecoder.decode_enc]; intro ans hqS
          exact ⟨hs.1, (horacle.2.1 rem ctx hint st ans st' hs.2 harg hqS).1⟩
      | issue ireq =>
          simp only [hq] at ha
          exact romDraftToExtracted_issue_pres d sdLen comLen rowLen chalLen expand decWit
            chalToIdx checkRel bound agreeCap sigBound spendCap n ck pk oracle extInv horacle
            ireq rem roSt sh st hs ha
      | spend sreq =>
          have harg : (encProd encBits (encProd encBits (encProd encNat encBits))
              (sreq.ctx, sreq.nullifier, sreq.debit, sreq.changeCommitment)).length ≤ argMax := by
            simp only [hq] at hqdec
            enc_len [encWordROMDraftQuery, wordROMDraftQueryEquiv, Function.Embedding.trans_apply,
              Equiv.coe_toEmbedding, Equiv.coe_fn_mk, encSum_inr, List.length_cons,
              encWordROMDraftSpendRequest_apply] at hqdec ⊢
          simp only [hq] at ha
          exact romDraftToExtracted_spend_pres d sdLen comLen rowLen chalLen expand decWit
            chalToIdx checkRel bound agreeCap sigBound spendCap n ck pk oracle extInv horacle sreq
            harg rem roSt sh st hs ha
  | leaf =>
      supp_cases ha [draftConservationHandlerWord, runWith_norm]
      exact ⟨⟨(memoizeLeafWord_support d sdLen comLen n
        ((wordLeafQueryDecoder d).decode arg) roSt.1 hs.1.1 ‹_›).1, hs.1.2⟩,
        horacle.1 rem st hs.2⟩
  | fs =>
      supp_cases ha [draftConservationHandlerWord, runWith_norm]
      exact ⟨⟨hs.1.1, (memoizeFSWord_support d comLen rowLen chalLen normDraftConsStmt
        normDraftConsStmt_idem n (wordFSQueryDecoder.decode arg) roSt.2 hs.1.2 ‹_›).1⟩,
        horacle.1 rem st hs.2⟩

private theorem romDraftToExtracted_issue_sim {State : Type}
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand decWit : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (bound : ℕ → ℕ) (agreeCap : ℕ → ℕ → ℕ → ℕ) (sigBound spendCap : ℕ → ℕ → ℕ)
    (n : ℕ) (ck pk : List Bool) {argMax : ℕ}
    (oracle : (q : DraftQuery (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      (List Bool)) → State → PMF (draftReply (List Bool) q × State))
    (extInv : ℕ → State → Prop)
    (horacle : draftOracleAgreeCapCond agreeCap sigBound spendCap oracle extInv n argMax)
    (ireq : WordROMDraftIssueRequest) (rem : ℕ)
    (roSt : WordVOLETraceState d) (sh : WordROMDraftShadowState) (st : State)
    (hs : WordTraceLenInv d sdLen comLen rowLen chalLen normDraftConsStmt n roSt ∧
      extInv (rem + 1) st) :
    PMF.map
        (fun x : List Bool × (WordVOLETraceState d × WordROMDraftShadowState) × State =>
          (x.1, ((repWordVOLETraceState d sdLen comLen rowLen chalLen
            wordROMDraftStmtDecoder.decode n x.2.1.1, ⟨x.2.1.2.pending, x.2.1.2.consumed,
              x.2.1.2.accepted⟩), x.2.2)))
        (PMF.map (fun x => (x.1.1, (x.1.2, x.2)))
          (ProbOracleComp.runWith
            (fun r ext => ProbOracleComp.runWith oracle
              (encDraftReplyFor (draftQueryDecoder.decode r.2) <$>
                ProbOracleComp.query (draftQueryDecoder.decode r.2)) ext)
            (draftIssueBranchWord d sdLen comLen rowLen chalLen expand decWit chalToIdx checkRel
              bound sigBound (n, encWordPair (pk, ck)) ireq (roSt, sh))
            st)) =
      ProbOracleComp.runWith
        (fun qTyped s => PMF.map (fun x => (x.1.1, (x.1.2, x.2)))
          (ProbOracleComp.runWith oracle
            ((consDraftToExtractedInner (wordExpandBit sdLen rowLen expand n)
              (wordConsDecWitBit rowLen decWit n) (wordChalToIdxBit d chalLen chalToIdx n)
              (wordVOLECheckRelBit d rowLen chalLen encWordROMDraftStmt checkRel n ck)
              (bound n) pk qTyped).run s.1) s.2))
        (encROMDraftReplyFor (wordROMDraftQueryToTyped d (comLen n) (rowLen n) (.issue ireq)) <$>
          ProbOracleComp.query
            (Sum.inl (wordROMDraftQueryToTyped d (comLen n) (rowLen n) (.issue ireq))))
        ((repWordVOLETraceState d sdLen comLen rowLen chalLen wordROMDraftStmtDecoder.decode n
          roSt, ⟨sh.pending, sh.consumed, sh.accepted⟩), st) := by
  have hdecPair : (Decoder.bits.pair Decoder.bits).decode (encWordPair (pk, ck)) = (pk, ck) :=
    (Decoder.bits.pair Decoder.bits).decode_enc (pk, ck)
  dsimp only [StateT.run]
  rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
  simp only [draftIssueBranchWord, draftIssueVerifiedStep, draftIssueDispatchWord,
    draftConsVerifyStep, wordROMDraftQueryToTyped, consDraftToExtractedInner,
    decide_eq_true_eq, hdecPair]
  rcases sh.pending[ireq.ticket]? with _ | agreed
  · simp [encROMDraftReplyFor, encSilentOption_none, runWith_norm, pmf_norm]
  · by_cases hcond : ireq.ticket ∉ sh.consumed ∧ 1 ≤ agreed.amount ∧ agreed.amount < bound n
    · simp only [hcond, not_false_eq_true, and_self, ↓reduceIte]
      have hv := eval_voleithVerifyWord_draftStmt_eq d sdLen comLen rowLen chalLen expand
        chalToIdx checkRel n ck pk (.issue ⟨agreed.ctx, agreed.amount, ireq.commitment⟩)
        ireq.proof roSt hs.1
      simp only [runWith_norm, pmf_norm, Function.comp_def]
      dsimp only [repWordVOLETraceState, StateT.run] at hv ⊢
      rw [← hv]
      simp only [PMF.bind_map, Function.comp_def]
      refine congrArg (PMF.bind _) (funext fun vRes => ?_)
      by_cases hok : vRes.1 = true
      · simp only [hok, ↓reduceIte, runWith_norm, pmf_norm]
        have hwit : wordROMConservationWitnessDecoder.decode
            (extractWitnessBitsFromTrace d sdLen comLen rowLen expand decWit n roSt.1
              ireq.proof) =
            Protocols.VOLE.extractWitnessFromTrace (wordExpandBit sdLen rowLen expand n)
              (wordConsDecWitBit rowLen decWit n)
              (repWordLeafTrace d (sdLen n) (comLen n) roSt.1)
              (wordProofToTyped d (comLen n) (rowLen n) ireq.proof) :=
          extractWitnessBitsFromTrace_eq d sdLen comLen rowLen expand
            (fun m bs => wordROMConservationWitnessDecoder.decode (decWit m bs)) n roSt.1
            ireq.proof
        rw [← hwit]
        cases wordROMConservationWitnessDecoder.decode _ with
        | issue wi =>
            simp only [draftIssueForwardWord, runWith_norm, pmf_norm, Function.comp_def]
            rw [draftQueryDecoder.decode_enc]
            refine PMF.bind_congr_on_support _ _ _ fun ⟨sig?, st'⟩ hmem => ?_
            have htake : List.take (sigBound n (Conservation.wordTag ireq.commitment 0).length +
                1) (encSilentOption encBits sig?) = encSilentOption encBits sig? :=
              list_take_succ_encSilentOption encBits (horacle.2.2.1 rem _ st sig? st' hs.2 hmem).2
            simp only [encDraftReplyFor] at htake ⊢
            rw [htake]
            cases sig? with
            | none =>
                have hnil : Decoder.bits.option.decode [] = none := rfl
                simp [encROMDraftReplyFor, encSilentOption_none, hnil]
            | some sig =>
                have hdec : Decoder.bits.option.decode (true :: sig) = some sig :=
                  (Decoder.option Decoder.bits).decode_enc (some sig)
                simp [encROMDraftReplyFor, encSilentOption_some, hdec]
        | spend _ => simp [encROMDraftReplyFor, encSilentOption_none, runWith_norm, pmf_norm]
      · simp [eq_false hok, encROMDraftReplyFor, encSilentOption_none, runWith_norm, pmf_norm]
    · simp [hcond, encROMDraftReplyFor, encSilentOption_none, runWith_norm, pmf_norm]

private theorem romDraftToExtracted_spend_sim {State : Type}
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand decWit : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (bound : ℕ → ℕ) (agreeCap : ℕ → ℕ → ℕ → ℕ) (sigBound spendCap : ℕ → ℕ → ℕ)
    (n : ℕ) (ck pk : List Bool) {argMax : ℕ}
    (oracle : (q : DraftQuery (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      (List Bool)) → State → PMF (draftReply (List Bool) q × State))
    (extInv : ℕ → State → Prop)
    (horacle : draftOracleAgreeCapCond agreeCap sigBound spendCap oracle extInv n argMax)
    (sreq : WordROMDraftSpendRequest)
    (harg : (encProd encBits (encProd encBits (encProd encNat encBits))
      (sreq.ctx, sreq.nullifier, sreq.debit, sreq.changeCommitment)).length ≤ argMax)
    (rem : ℕ) (roSt : WordVOLETraceState d) (sh : WordROMDraftShadowState) (st : State)
    (hs : WordTraceLenInv d sdLen comLen rowLen chalLen normDraftConsStmt n roSt ∧
      extInv (rem + 1) st) :
    PMF.map
        (fun x : List Bool × (WordVOLETraceState d × WordROMDraftShadowState) × State =>
          (x.1, ((repWordVOLETraceState d sdLen comLen rowLen chalLen
            wordROMDraftStmtDecoder.decode n x.2.1.1, ⟨x.2.1.2.pending, x.2.1.2.consumed,
              x.2.1.2.accepted⟩), x.2.2)))
        (PMF.map (fun x => (x.1.1, (x.1.2, x.2)))
          (ProbOracleComp.runWith
            (fun r ext => ProbOracleComp.runWith oracle
              (encDraftReplyFor (draftQueryDecoder.decode r.2) <$>
                ProbOracleComp.query (draftQueryDecoder.decode r.2)) ext)
            (draftSpendBranchWord d sdLen comLen rowLen chalLen expand decWit chalToIdx checkRel
              bound spendCap (n, encWordPair (pk, ck)) sreq (roSt, sh))
            st)) =
      ProbOracleComp.runWith
        (fun qTyped s => PMF.map (fun x => (x.1.1, (x.1.2, x.2)))
          (ProbOracleComp.runWith oracle
            ((consDraftToExtractedInner (wordExpandBit sdLen rowLen expand n)
              (wordConsDecWitBit rowLen decWit n) (wordChalToIdxBit d chalLen chalToIdx n)
              (wordVOLECheckRelBit d rowLen chalLen encWordROMDraftStmt checkRel n ck)
              (bound n) pk qTyped).run s.1) s.2))
        (encROMDraftReplyFor (wordROMDraftQueryToTyped d (comLen n) (rowLen n) (.spend sreq)) <$>
          ProbOracleComp.query
            (Sum.inl (wordROMDraftQueryToTyped d (comLen n) (rowLen n) (.spend sreq))))
        ((repWordVOLETraceState d sdLen comLen rowLen chalLen wordROMDraftStmtDecoder.decode n
          roSt, ⟨sh.pending, sh.consumed, sh.accepted⟩), st) := by
  have hdecPair : (Decoder.bits.pair Decoder.bits).decode (encWordPair (pk, ck)) = (pk, ck) :=
    (Decoder.bits.pair Decoder.bits).decode_enc (pk, ck)
  dsimp only [StateT.run]
  rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
  simp only [draftSpendBranchWord, draftSpendVerifiedStep, draftSpendDispatchWord,
    draftConsVerifyStep, wordROMDraftQueryToTyped, consDraftToExtractedInner, hdecPair,
    Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  by_cases hcond :
      sreq.debit < bound n ∧ romHasSpentNullifier sh.accepted sreq.ctx sreq.nullifier = false
  · simp only [hcond, and_self, ↓reduceIte]
    have hv := eval_voleithVerifyWord_draftStmt_eq d sdLen comLen rowLen chalLen expand
      chalToIdx checkRel n ck pk
      (.spend ⟨sreq.ctx, sreq.nullifier, sreq.debit, sreq.changeCommitment⟩) sreq.proof roSt hs.1
    simp only [runWith_norm, pmf_norm, Function.comp_def]
    dsimp only [repWordVOLETraceState, StateT.run] at hv ⊢
    rw [← hv]
    simp only [PMF.bind_map, Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun vRes => ?_)
    by_cases hok : vRes.1 = true
    · simp only [hok, ↓reduceIte, runWith_norm, pmf_norm]
      have hwit : wordROMConservationWitnessDecoder.decode
          (extractWitnessBitsFromTrace d sdLen comLen rowLen expand decWit n roSt.1
            sreq.proof) =
          Protocols.VOLE.extractWitnessFromTrace (wordExpandBit sdLen rowLen expand n)
            (wordConsDecWitBit rowLen decWit n)
            (repWordLeafTrace d (sdLen n) (comLen n) roSt.1)
            (wordProofToTyped d (comLen n) (rowLen n) sreq.proof) :=
        extractWitnessBitsFromTrace_eq d sdLen comLen rowLen expand
          (fun m bs => wordROMConservationWitnessDecoder.decode (decWit m bs)) n roSt.1
          sreq.proof
      rw [← hwit]
      cases wordROMConservationWitnessDecoder.decode _ with
      | issue _ => simp [encROMDraftReplyFor, encSilentOption_none, runWith_norm, pmf_norm]
      | spend ws =>
          simp only [draftSpendForwardWord, runWith_norm, pmf_norm, Function.comp_def]
          rw [draftQueryDecoder.decode_enc]
          refine PMF.bind_congr_on_support _ _ _ fun ⟨rep?, st'⟩ hmem => ?_
          have htake : List.take (spendCap n sreq.changeCommitment.length + 1)
              (encSilentOption encSpendReply rep?) = encSilentOption encSpendReply rep? :=
            list_take_succ_encSilentOption encSpendReply
              (horacle.2.2.2 rem _ st rep? st' hs.2 harg hmem).2
          simp only [encDraftReplyFor] at htake ⊢
          rw [htake]
          cases rep? with
          | none =>
              have hnil : spendReplyDecoder.option.decode [] = none := rfl
              simp [encROMDraftReplyFor, encSilentOption_none, hnil]
          | some rep =>
              have hdec : spendReplyDecoder.option.decode
                  (true :: (delimit rep.refund.bits ++ rep.signature)) = some rep :=
                (Decoder.option spendReplyDecoder).decode_enc (some rep)
              simp [encROMDraftReplyFor, encSilentOption_some, hdec]
    · simp [eq_false hok, encROMDraftReplyFor, encSilentOption_none, runWith_norm, pmf_norm]
  · simp [hcond, encROMDraftReplyFor, encSilentOption_none, runWith_norm, pmf_norm]

private theorem romDraftToExtracted_sign_sim {State : Type}
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand decWit : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (bound : ℕ → ℕ) (agreeCap : ℕ → ℕ → ℕ → ℕ) (sigBound spendCap : ℕ → ℕ → ℕ)
    (n : ℕ) (ck pk : List Bool) {Q_A argMax : ℕ}
    (hdecQ : ∀ arg, arg.length ≤ Q_A →
      (encWordROMDraftQuery (wordROMDraftQueryDecoder.decode arg)).length ≤ argMax)
    (oracle : (q : DraftQuery (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      (List Bool)) → State → PMF (draftReply (List Bool) q × State))
    (extInv : ℕ → State → Prop)
    (horacle : draftOracleAgreeCapCond agreeCap sigBound spendCap oracle extInv n argMax)
    (arg : List Bool) (rem : ℕ)
    (roSt : WordVOLETraceState d) (sh : WordROMDraftShadowState) (st : State)
    (hs : WordTraceLenInv d sdLen comLen rowLen chalLen normDraftConsStmt n roSt ∧
      extInv (rem + 1) st) (hP : arg.length ≤ Q_A) :
    PMF.map
        (fun x : List Bool × (WordVOLETraceState d × WordROMDraftShadowState) × State =>
          (x.1, ((repWordVOLETraceState d sdLen comLen rowLen chalLen
            wordROMDraftStmtDecoder.decode n x.2.1.1, ⟨x.2.1.2.pending, x.2.1.2.consumed,
              x.2.1.2.accepted⟩), x.2.2)))
        (PMF.map (fun x => (x.1.1, (x.1.2, x.2)))
          (ProbOracleComp.runWith
            (fun r ext => ProbOracleComp.runWith oracle
              (encDraftReplyFor (draftQueryDecoder.decode r.2) <$>
                ProbOracleComp.query (draftQueryDecoder.decode r.2)) ext)
            (draftConservationHandlerWord d sdLen comLen rowLen chalLen expand decWit chalToIdx
              checkRel bound agreeCap sigBound spendCap (n, encWordPair (pk, ck)) (.sign, arg)
              (roSt, sh))
            st)) =
      ProbOracleComp.runWith
        (fun qTyped s => PMF.map (fun x => (x.1.1, (x.1.2, x.2)))
          (ProbOracleComp.runWith oracle
            ((consDraftToExtractedInner (wordExpandBit sdLen rowLen expand n)
              (wordConsDecWitBit rowLen decWit n) (wordChalToIdxBit d chalLen chalToIdx n)
              (wordVOLECheckRelBit d rowLen chalLen encWordROMDraftStmt checkRel n ck)
              (bound n) pk qTyped).run s.1) s.2))
        (romDraftWordToTypedHandler d sdLen comLen rowLen chalLen n (.sign, arg))
        ((repWordVOLETraceState d sdLen comLen rowLen chalLen wordROMDraftStmtDecoder.decode n
          roSt, ⟨sh.pending, sh.consumed, sh.accepted⟩), st) := by
  have hqdec := hdecQ arg hP
  simp only [draftConservationHandlerWord, draftSignBranchWord, romDraftWordToTypedHandler,
    StateT.run]
  cases hq : wordROMDraftQueryDecoder.decode arg with
  | agreeIssue ctx hint =>
      have harg : (encProd encBits encBits (ctx, hint)).length ≤ argMax := by
        simp only [hq] at hqdec
        enc_len [encWordROMDraftQuery, wordROMDraftQueryEquiv, Function.Embedding.trans_apply,
          Equiv.coe_toEmbedding, Equiv.coe_fn_mk, encSum_inl, List.length_cons] at hqdec ⊢
      simp only [draftAgreeBranchWord, wordROMDraftQueryToTyped,
        consDraftToExtractedInner, runWith_norm, pmf_norm, Function.comp_def]
      rw [draftQueryDecoder.decode_enc]
      refine PMF.bind_congr_on_support _ _ _ fun ⟨ans, st'⟩ hmem => ?_
      have htake : List.take (agreeCap n ctx.length hint.length + 1)
          (encSilentOption encIssueAgreement ans) = encSilentOption encIssueAgreement ans :=
        list_take_succ_encSilentOption encIssueAgreement
          (horacle.2.1 rem ctx hint st ans st' hs.2 harg hmem).2
      dsimp only [encDraftReplyFor]
      rw [htake]
      cases ans with
      | none =>
          have hnil : issueAgreementDecoder.option.decode [] = none := rfl
          simp [encROMDraftReplyFor, encSilentOption_none, hnil]
      | some ag =>
          have hdec : issueAgreementDecoder.option.decode
              (true :: (delimit ag.ticket.bits ++ ag.amount.bits)) = some ag :=
            (Decoder.option issueAgreementDecoder).decode_enc (some ag)
          simp [encROMDraftReplyFor, encSilentOption_some, hdec]
  | issue ireq =>
      exact romDraftToExtracted_issue_sim d sdLen comLen rowLen chalLen expand decWit chalToIdx
        checkRel bound agreeCap sigBound spendCap n ck pk oracle extInv horacle ireq rem roSt sh
        st hs
  | spend sreq =>
      have harg : (encProd encBits (encProd encBits (encProd encNat encBits))
          (sreq.ctx, sreq.nullifier, sreq.debit, sreq.changeCommitment)).length ≤ argMax := by
        simp only [hq] at hqdec
        enc_len [encWordROMDraftQuery, wordROMDraftQueryEquiv, Function.Embedding.trans_apply,
          Equiv.coe_toEmbedding, Equiv.coe_fn_mk, encSum_inr, List.length_cons,
          encWordROMDraftSpendRequest_apply] at hqdec ⊢
      exact romDraftToExtracted_spend_sim d sdLen comLen rowLen chalLen expand decWit chalToIdx
        checkRel bound agreeCap sigBound spendCap n ck pk oracle extInv horacle sreq harg rem roSt
        sh st hs

private theorem romDraftToExtracted_ro_sim {State : Type}
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand decWit : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (bound : ℕ → ℕ) (agreeCap : ℕ → ℕ → ℕ → ℕ) (sigBound spendCap : ℕ → ℕ → ℕ)
    (n : ℕ) (ck pk : List Bool) {Q_A argMax : ℕ}
    (hdecQ : ∀ arg, arg.length ≤ Q_A →
      (encWordROMDraftQuery (wordROMDraftQueryDecoder.decode arg)).length ≤ argMax)
    (oracle : (q : DraftQuery (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      (List Bool)) → State → PMF (draftReply (List Bool) q × State))
    (extInv : ℕ → State → Prop)
    (horacle : draftOracleAgreeCapCond agreeCap sigBound spendCap oracle extInv n argMax)
    (q : ROMWordOp × List Bool) (rem : ℕ)
    (s : (WordVOLETraceState d × WordROMDraftShadowState) × State)
    (hs : WordTraceLenInv d sdLen comLen rowLen chalLen normDraftConsStmt n s.1.1 ∧
      extInv (rem + 1) s.2) (hP : q.2.length ≤ Q_A) :
    PMF.map (fun x : List Bool × ((WordVOLETraceState d × WordROMDraftShadowState) × State) =>
        (x.1, ((repWordVOLETraceState d sdLen comLen rowLen chalLen
          wordROMDraftStmtDecoder.decode n x.2.1.1, ⟨x.2.1.2.pending, x.2.1.2.consumed,
            x.2.1.2.accepted⟩), x.2.2)))
        (PMF.map (fun x => (x.1.1, (x.1.2, x.2)))
          (ProbOracleComp.runWith
            (fun r ext => ProbOracleComp.runWith oracle
              (encDraftReplyFor (draftQueryDecoder.decode r.2) <$>
                ProbOracleComp.query (draftQueryDecoder.decode r.2)) ext)
            (draftConservationHandlerWord d sdLen comLen rowLen chalLen expand decWit chalToIdx
              checkRel bound agreeCap sigBound spendCap (n, encWordPair (pk, ck)) q s.1)
            s.2)) =
      ProbOracleComp.runWith
        (fun qTyped t => PMF.map (fun x => (x.1.1, (x.1.2, x.2)))
          (ProbOracleComp.runWith oracle
            ((consDraftToExtractedInner (wordExpandBit sdLen rowLen expand n)
              (wordConsDecWitBit rowLen decWit n) (wordChalToIdxBit d chalLen chalToIdx n)
              (wordVOLECheckRelBit d rowLen chalLen encWordROMDraftStmt checkRel n ck)
              (bound n) pk qTyped).run t.1) t.2))
        (romDraftWordToTypedHandler d sdLen comLen rowLen chalLen n q)
        ((repWordVOLETraceState d sdLen comLen rowLen chalLen wordROMDraftStmtDecoder.decode n
          s.1.1, ⟨s.1.2.pending, s.1.2.consumed, s.1.2.accepted⟩), s.2) := by
  rcases q with ⟨op, arg⟩
  rcases s with ⟨⟨roSt, sh⟩, st⟩
  cases op with
  | sign =>
      exact romDraftToExtracted_sign_sim d sdLen comLen rowLen chalLen expand decWit
        chalToIdx checkRel bound agreeCap sigBound spendCap n ck pk hdecQ oracle extInv horacle
        arg rem roSt sh st hs hP
  | leaf =>
      simp only [draftConservationHandlerWord, romDraftWordToTypedHandler, StateT.run,
        consDraftToExtractedInner, Protocols.VOLE.voleithMemoizeProg, OracleComp.sumHandler,
        RandomOracle.zoomStateT, repWordVOLETraceState, runWith_norm, pmf_norm]
      rw [← eval_memoizeLeafWord_eq d sdLen comLen n ((wordLeafQueryDecoder d).decode arg) roSt.1]
      simp only [← PMF.bind_pure_comp, pmf_norm]
      refine PMF.bind_congr_on_support _ _ _ fun outSt houtSt => ?_
      have hlen := memoizeLeafWord_support d sdLen comLen n
        ((wordLeafQueryDecoder d).decode arg) roSt.1 hs.1.1 houtSt
      simp only [encBitString_apply, BitString.ofFn_ofList hlen.2.1,
        BitString.ofFn_ofList hlen.2.2.1]
  | fs =>
      simp only [draftConservationHandlerWord, romDraftWordToTypedHandler, StateT.run,
        consDraftToExtractedInner, Protocols.VOLE.voleithMemoizeProg, OracleComp.sumHandler,
        RandomOracle.zoomStateT, repWordVOLETraceState, runWith_norm, pmf_norm]
      rw [← eval_memoizeFSWord_eq wordROMDraftStmtDecoder d comLen rowLen chalLen n
        (wordFSQueryDecoder.decode arg) roSt.2 fun q0 d0 hmem => (hs.1.2 q0 d0 hmem).1]
      simp only [← PMF.bind_pure_comp, pmf_norm]
      refine PMF.bind_congr_on_support _ _ _ fun outSt houtSt => ?_
      have hlen := memoizeFSWord_support d comLen rowLen chalLen normDraftConsStmt
        normDraftConsStmt_idem n (wordFSQueryDecoder.decode arg) roSt.2 hs.1.2 houtSt
      simp only [encBitString_apply, BitString.ofFn_ofList hlen.2.1]

private theorem eval_runWith_romDraftToExtracted_eq {State : Type}
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand decWit : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (bound : ℕ → ℕ) (agreeCap : ℕ → ℕ → ℕ → ℕ) (sigBound spendCap : ℕ → ℕ → ℕ)
    (A : WordROMDraftConservationAdversary) (n : ℕ) (ck pk : List Bool)
    {Q_A argMax : ℕ}
    (hQB : (A n (encWordPair (pk, ck))).IsQueryBounded Q_A)
    (hQP : (A n (encWordPair (pk, ck))).QueriesSatisfy (fun q => q.2.length ≤ Q_A))
    (hdecQ : ∀ arg, arg.length ≤ Q_A →
      (encWordROMDraftQuery (wordROMDraftQueryDecoder.decode arg)).length ≤ argMax)
    (oracle : (q : DraftQuery (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      (List Bool)) → State → PMF (draftReply (List Bool) q × State))
    (extInv : ℕ → State → Prop)
    (horacle : draftOracleAgreeCapCond agreeCap sigBound spendCap oracle extInv n argMax)
    (extSt : State) (hext0 : extInv Q_A extSt) :
    ProbOracleComp.runWith oracle
      ((extractedDraftAdversaryWordOfROM d sdLen comLen rowLen chalLen expand decWit chalToIdx
        checkRel bound agreeCap sigBound spendCap A).toTyped n ck pk) extSt =
    ProbOracleComp.runWith oracle
      (extractedDraftAdversaryOfROM (wordExpandBit sdLen rowLen expand n)
        (wordConsDecWitBit rowLen decWit n) (wordChalToIdxBit d chalLen chalToIdx n)
        (wordVOLECheckRelBit d rowLen chalLen encWordROMDraftStmt checkRel n ck) (bound n)
        (romDraftAdversaryToTyped d sdLen comLen rowLen chalLen A n ck) pk)
      extSt := by
  dsimp only [WordDraftAdversary.toTyped, extractedDraftAdversaryWordOfROM,
    extractedDraftAdversaryOfROM, romDraftAdversaryToTyped, WordROMDraftConservationAdversary.atKey]
  rw [ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_run_interpret, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_run_interpret, ProbOracleComp.runWith_simulate]
  let represent : (WordVOLETraceState d × WordROMDraftShadowState) × State →
      (Protocols.VOLE.VOLEITHTraceState d (sdLen n) (comLen n) (rowLen n)
        (ROMDraftStmt (List Bool) (List Bool) (List Bool) (List Bool)) (List Bool) (List Bool)
        (List Bool) (BitString (chalLen n)) ×
        ROMDraftShadowState (List Bool) (List Bool) (List Bool)) × State :=
    fun s => ((repWordVOLETraceState d sdLen comLen rowLen chalLen
      wordROMDraftStmtDecoder.decode n s.1.1, ⟨s.1.2.pending, s.1.2.consumed, s.1.2.accepted⟩),
      s.2)
  have hBisim := runWith_map_state_of_budget _ _ represent
    (fun rem s => WordTraceLenInv d sdLen comLen rowLen chalLen normDraftConsStmt n s.1.1 ∧
      extInv rem s.2)
    (fun q => q.2.length ≤ Q_A)
    (romDraftToExtracted_pres d sdLen comLen rowLen chalLen expand decWit chalToIdx checkRel bound
      agreeCap sigBound spendCap n ck pk hdecQ oracle extInv horacle)
    (romDraftToExtracted_ro_sim d sdLen comLen rowLen chalLen expand decWit chalToIdx checkRel
      bound agreeCap sigBound spendCap n ck pk hdecQ oracle extInv horacle)
    (A n (encWordPair (pk, ck))) Q_A ((([], []), ⟨[], [], []⟩), extSt) hQB hQP
    ⟨by simp [WordTraceLenInv], hext0⟩
  have hRep0 : represent ((([], []), ⟨[], [], []⟩), extSt) =
      ((([], []), ⟨[], [], []⟩), extSt) := by
    simp [represent, repWordVOLETraceState, repWordLeafTrace, repWordFSTrace]
  rw [hRep0] at hBisim
  have hBisim' := congrArg (PMF.map fun ⟨a, _, c⟩ => (a, c)) hBisim
  simp only [pmf_norm, Prod.map] at hBisim' ⊢
  simpa only [pmf_norm, represent, repWordVOLETraceState, repWordLeafTrace, repWordFSTrace,
    List.map_nil, id_eq, StateT.run] using hBisim'

private theorem draftIssuerOracle_agreeCapCond_spend
    {spendCap : ℕ → ℕ → ℕ}
    {S : WordSignatureScheme} (bound : ℕ → ℕ)
    (hspendBound : ∀ n pk sk, (pk, sk) ∈ (S.keyGen n).eval.support →
      ∀ refund < bound n, ∀ cc sig,
        sig ∈ (S.sign sk (Conservation.wordTag cc refund)).eval.support →
        (encSpendReply ⟨refund, sig⟩).length ≤ spendCap n cc.length)
    (H : List Bool → List Bool → List Bool)
    {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (policy : WordIssuerPolicy PolicyState encP)
    (n : ℕ) (ck : List Bool) (keys : List Bool × List Bool)
    (hkeys : keys ∈ (S.keyGen n).eval.support)
    {Q_A argMax : ℕ} (polInv : ℕ → PolicyState → Prop)
    (hpolMono : ∀ rem pst, polInv (rem + 1) pst → polInv rem pst)
    (hpolSpend : ∀ rem ctx nf debit cc pst rep? pst', polInv (rem + 1) pst →
      (encProd encBits (encProd encBits (encProd encNat encBits)) (ctx, nf, debit, cc)).length ≤
        argMax →
      (rep?, pst') ∈ (((policy.policy n ck).chooseRefund ctx nf debit cc).run pst).eval.support →
      polInv rem pst')
    (rem : ℕ)
    (sreq : DraftSpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (ist : IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState)
    (ans : Option (SpendReply (List Bool)))
    (ist' : IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState)
    (hp : rem + 1 ≤ Q_A ∧ polInv (rem + 1) ist.policyState ∧ ist.pending.length ≤ Q_A - (rem + 1))
    (harg : (encProd encBits (encProd encBits (encProd encNat encBits))
      (sreq.ctx, sreq.nullifier, sreq.debit, sreq.changeCommitment)).length ≤ argMax)
    (hsupp : (ans, ist') ∈ ((draftIssuerOracle (Conservation.wordNoteCom H n ck) Prod.mk
      (Conservation.pairScheme S Conservation.wordTag n) (policy.policy n ck) (bound n) keys
      (.spend sreq) ist).eval).support) :
    (rem ≤ Q_A ∧ polInv rem ist'.policyState ∧ ist'.pending.length ≤ Q_A - rem) ∧
      ∀ rep, ans = some rep →
        (encSpendReply rep).length ≤ spendCap n sreq.changeCommitment.length := by
  rcases hp with ⟨hrem, hp, hpend⟩
  have hsupp' : (ans, ist') ∈
      ((if acceptDraftSpendPre (Conservation.wordNoteCom H n ck) Prod.mk
          (Conservation.pairScheme S Conservation.wordTag n) (bound n) keys.1 ist sreq then do
        let (refund?, pst') ←
          ((policy.policy n ck).chooseRefund sreq.ctx sreq.nullifier sreq.debit
            sreq.changeCommitment).run ist.policyState
        let st' := { ist with policyState := pst' }
        match refund? with
        | none => return (none, st')
        | some refund =>
            if refund < bound n then
              let creq : Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool)
                  (List Bool) :=
                .spend (sreq.toSpendRequest refund)
              let σ ← (Conservation.pairScheme S Conservation.wordTag n).sign keys.2
                (creq.signedMessage Prod.mk)
              return (some ⟨refund, σ⟩, { st' with accepted := st'.accepted ++ [creq] })
            else
              return (none, st')
      else pure (none, ist)) : ProbComp (Option (SpendReply (List Bool)) ×
        IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
          PolicyState)).eval.support :=
    Eq.mp (congrArg (fun p : ProbComp (Option (SpendReply (List Bool)) ×
        IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState) =>
      (ans, ist') ∈ p.eval.support)
      (run_draftIssuerOracle_spend (Conservation.wordNoteCom H n ck) Prod.mk
        (Conservation.pairScheme S Conservation.wordTag n) (policy.policy n ck) (bound n) keys
        sreq ist)) hsupp
  by_cases hpre : acceptDraftSpendPre (Conservation.wordNoteCom H n ck) Prod.mk
      (Conservation.pairScheme S Conservation.wordTag n) (bound n) keys.1 ist sreq = true
  · rw [ite_eq_left hpre] at hsupp'
    rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hsupp'
    obtain ⟨⟨refund?, pst'⟩, hpMem, hfin⟩ := hsupp'
    have hpNext := hpolSpend rem sreq.ctx sreq.nullifier sreq.debit sreq.changeCommitment
      ist.policyState refund? pst' hp harg hpMem
    cases refund? with
    | none =>
        simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hfin
        rcases hfin with ⟨rfl, rfl⟩
        exact ⟨⟨by omega, hpNext, le_trans hpend (by omega)⟩, fun _ h => by cases h⟩
    | some refund =>
        dsimp only at hfin
        split_ifs at hfin with href
        · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
            PMF.mem_support_pure_iff, Prod.mk.injEq] at hfin
          rcases hfin with ⟨σ, hσ, rfl, rfl⟩
          refine ⟨⟨by omega, hpNext, le_trans hpend (by omega)⟩, fun rep hrep => ?_⟩
          cases hrep
          exact hspendBound n keys.1 keys.2 hkeys refund href sreq.changeCommitment σ hσ
        · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hfin
          rcases hfin with ⟨rfl, rfl⟩
          exact ⟨⟨by omega, hpNext, le_trans hpend (by omega)⟩, fun _ h => by cases h⟩
  · rw [ite_eq_right hpre] at hsupp'
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsupp'
    rcases Prod.mk.injEq _ _ _ _ |>.mp hsupp' with ⟨rfl, rfl⟩
    exact ⟨⟨by omega, hpolMono rem ist'.policyState hp, le_trans hpend (by omega)⟩,
      fun _ h => by cases h⟩

private theorem draftIssuerOracle_agreeCapCond_issue
    {sigBound : ℕ → ℕ → ℕ} {S : WordSignatureScheme} (bound : ℕ → ℕ)
    (hsigBound : ∀ n pk sk, (pk, sk) ∈ (S.keyGen n).eval.support →
      ∀ msg sig, sig ∈ (S.sign sk msg).eval.support → sig.length ≤ sigBound n msg.length)
    (H : List Bool → List Bool → List Bool)
    {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (policy : WordIssuerPolicy PolicyState encP)
    (n : ℕ) (ck : List Bool) (keys : List Bool × List Bool)
    (hkeys : keys ∈ (S.keyGen n).eval.support)
    {Q_A : ℕ} (polInv : ℕ → PolicyState → Prop)
    (hpolMono : ∀ rem pst, polInv (rem + 1) pst → polInv rem pst)
    (rem : ℕ) (ireq : DraftIssueRequest (List Bool) (List Bool) (List Bool))
    (ist : IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState)
    (ans : Option (List Bool))
    (ist' : IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) PolicyState)
    (hp : rem + 1 ≤ Q_A ∧ polInv (rem + 1) ist.policyState ∧ ist.pending.length ≤ Q_A - (rem + 1))
    (hsupp : (ans, ist') ∈
      ((draftIssuerOracle (Conservation.wordNoteCom H n ck) Prod.mk
        (Conservation.pairScheme S Conservation.wordTag n) (policy.policy n ck) (bound n) keys
        (.issue ireq) ist).eval).support) :
    (rem ≤ Q_A ∧ polInv rem ist'.policyState ∧ ist'.pending.length ≤ Q_A - rem) ∧
      ∀ sig, ans = some sig →
        sig.length ≤ sigBound n (Conservation.wordTag ireq.commitment 0).length := by
  rcases hp with ⟨hrem, hp, hpend⟩
  have main : ∀ (ans' : draftReply (List Bool) (.issue ireq)),
      ans' = ans →
      (ans', ist') ∈ ((draftIssuerOracle (Conservation.wordNoteCom H n ck) Prod.mk
        (Conservation.pairScheme S Conservation.wordTag n) (policy.policy n ck) (bound n) keys
        (.issue ireq)).run ist).eval.support →
      (rem ≤ Q_A ∧ polInv rem ist'.policyState ∧ ist'.pending.length ≤ Q_A - rem) ∧
        ∀ sig, ans = some sig →
          sig.length ≤ sigBound n (Conservation.wordTag ireq.commitment 0).length := by
    intro ans' hansEq hsupp'
    rw [run_draftIssuerOracle_issue] at hsupp'
    rcases hacc : acceptDraftIssue (Conservation.wordNoteCom H n ck) (bound n) ireq ist with
      _ | creq <;> simp only [hacc] at hsupp'
    · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsupp'
      rcases Prod.mk.injEq _ _ _ _ |>.mp hsupp' with ⟨hans0, rfl⟩
      have hnone : ans = (none : Option (List Bool)) := hansEq.symm.trans hans0
      exact ⟨⟨by omega, hpolMono rem ist'.policyState hp, le_trans hpend (by omega)⟩,
        fun _ h => by cases hnone.symm.trans h⟩
    · rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hsupp'
      rcases hsupp' with ⟨σ, hσ, hfin⟩
      rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hfin
      rcases Prod.mk.injEq _ _ _ _ |>.mp hfin with ⟨hans1, rfl⟩
      have hmsg : creq.signedMessage Prod.mk = (ireq.commitment, 0) := by
        dsimp only [acceptDraftIssue] at hacc
        rcases hpi : ist.pending[ireq.ticket]? with _ | agreed <;> simp only [hpi] at hacc
        · cases hacc
        · split_ifs at hacc; cases hacc; rfl
      simp only [Conservation.pairScheme, hmsg] at hσ
      exact ⟨⟨by omega, hpolMono rem ist.policyState hp, le_trans hpend (by omega)⟩,
        fun _ hsig => by
          have hs : (some σ : Option (List Bool)) = some _ := hans1.symm.trans (hansEq.trans hsig)
          cases hs
          exact hsigBound n keys.1 keys.2 hkeys _ σ hσ⟩
  exact main ans rfl hsupp

private theorem draftIssuerOracle_agreeCapCond
    {agreeCap : ℕ → ℕ → ℕ → ℕ} {sigBound spendCap : ℕ → ℕ → ℕ}
    {S : WordSignatureScheme} (bound : ℕ → ℕ)
    (hsigBound : ∀ n pk sk, (pk, sk) ∈ (S.keyGen n).eval.support →
      ∀ msg sig, sig ∈ (S.sign sk msg).eval.support → sig.length ≤ sigBound n msg.length)
    (hspendBound : ∀ n pk sk, (pk, sk) ∈ (S.keyGen n).eval.support →
      ∀ refund < bound n, ∀ cc sig,
        sig ∈ (S.sign sk (Conservation.wordTag cc refund)).eval.support →
        (encSpendReply ⟨refund, sig⟩).length ≤ spendCap n cc.length)
    (H : List Bool → List Bool → List Bool)
    {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (policy : WordIssuerPolicy PolicyState encP)
    (n : ℕ) (ck : List Bool) (keys : List Bool × List Bool)
    (hkeys : keys ∈ (S.keyGen n).eval.support)
    {Q_A argMax : ℕ} (polInv : ℕ → PolicyState → Prop)
    (hpolMono : ∀ rem pst, polInv (rem + 1) pst → polInv rem pst)
    (hpolAgree : ∀ rem ctx hint pst amt? pst', polInv (rem + 1) pst →
      (encProd encBits encBits (ctx, hint)).length ≤ argMax →
      (amt?, pst') ∈ (((policy.policy n ck).agreeIssue ctx hint).run pst).eval.support →
      polInv rem pst' ∧ ∀ amt pendLen, amt? = some amt → pendLen ≤ Q_A - (rem + 1) →
        (encIssueAgreement ⟨pendLen, amt⟩).length ≤ agreeCap n ctx.length hint.length)
    (hpolSpend : ∀ rem ctx nf debit cc pst rep? pst', polInv (rem + 1) pst →
      (encProd encBits (encProd encBits (encProd encNat encBits)) (ctx, nf, debit, cc)).length ≤
        argMax →
      (rep?, pst') ∈ (((policy.policy n ck).chooseRefund ctx nf debit cc).run pst).eval.support →
      polInv rem pst') :
    draftOracleAgreeCapCond agreeCap sigBound spendCap
      (fun q ist => (draftIssuerOracle (Conservation.wordNoteCom H n ck) Prod.mk
        (Conservation.pairScheme S Conservation.wordTag n) (policy.policy n ck) (bound n) keys
        q ist).eval)
      (fun rem ist =>
        rem ≤ Q_A ∧ polInv rem ist.policyState ∧ ist.pending.length ≤ Q_A - rem)
      n argMax := by
  refine ⟨fun rem ist h => ⟨by omega, hpolMono rem ist.policyState h.2.1,
      le_trans h.2.2 (by omega)⟩, ?_, ?_, ?_⟩
  · intro rem ctx hint ist ans ist' ⟨hrem, hp, hpend⟩ harg hsupp
    change (ans, ist') ∈ (((draftIssuerOracle (Conservation.wordNoteCom H n ck) Prod.mk
      (Conservation.pairScheme S Conservation.wordTag n) (policy.policy n ck) (bound n) keys
      (.agreeIssue ctx hint)).run ist).eval).support at hsupp
    rw [run_draftIssuerOracle_agreeIssue] at hsupp
    simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hsupp
    obtain ⟨⟨amt?, pst'⟩, hpMem, hfin⟩ := hsupp
    have hpNext := hpolAgree rem ctx hint ist.policyState amt? pst' hp harg hpMem
    cases amt? with
    | none =>
        simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hfin
        rcases Prod.mk.injEq _ _ _ _ |>.mp hfin with ⟨rfl, rfl⟩
        exact ⟨⟨by omega, hpNext.1, le_trans hpend (by omega)⟩, fun _ h => by cases h⟩
    | some amt =>
        simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hfin
        rcases Prod.mk.injEq _ _ _ _ |>.mp hfin with ⟨rfl, rfl⟩
        refine ⟨⟨by omega, hpNext.1, by simp; omega⟩, fun ag hag => ?_⟩
        cases hag
        exact hpNext.2 amt ist.pending.length rfl hpend
  · intro rem ireq ist ans ist' hp hsupp
    exact draftIssuerOracle_agreeCapCond_issue bound hsigBound H policy n ck keys hkeys polInv
      hpolMono rem ireq ist ans ist' hp hsupp
  · intro rem sreq ist ans ist' hp harg hsupp
    exact draftIssuerOracle_agreeCapCond_spend bound hspendBound H policy n ck keys hkeys polInv
      hpolMono hpolSpend rem sreq ist ans ist' hp harg hsupp

private theorem eval_extractedDraftConservationExperiment_romDraftToExtracted_eq
    (d : ℕ) (sdLen comLen rowLen chalLen pkBound : ℕ → ℕ)
    (expand decWit : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (bound : ℕ → ℕ) (agreeCap : ℕ → ℕ → ℕ → ℕ) (sigBound spendCap : ℕ → ℕ → ℕ)
    (S : WordSignatureScheme)
    (hsigBound : ∀ n pk sk, (pk, sk) ∈ (S.keyGen n).eval.support →
      ∀ msg sig, sig ∈ (S.sign sk msg).eval.support → sig.length ≤ sigBound n msg.length)
    (hspendBound : ∀ n pk sk, (pk, sk) ∈ (S.keyGen n).eval.support →
      ∀ refund < bound n, ∀ cc sig,
        sig ∈ (S.sign sk (Conservation.wordTag cc refund)).eval.support →
        (encSpendReply ⟨refund, sig⟩).length ≤ spendCap n cc.length)
    (H : List Bool → List Bool → List Bool)
    {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (policy : WordIssuerPolicy PolicyState encP)
    (A : WordROMDraftConservationAdversary) (n : ℕ) (ck : List Bool)
    (hpk : ∀ pk sk, (pk, sk) ∈ (S.keyGen n).eval.support → pk.length ≤ pkBound n)
    {Q_A argMax : ℕ}
    (hQB : ∀ pk, pk.length ≤ pkBound n → (A n (encWordPair (pk, ck))).IsQueryBounded Q_A ∧
      (A n (encWordPair (pk, ck))).QueriesSatisfy (fun q => q.2.length ≤ Q_A))
    (hdecQ : ∀ arg, arg.length ≤ Q_A →
      (encWordROMDraftQuery (wordROMDraftQueryDecoder.decode arg)).length ≤ argMax)
    (polInv : ℕ → PolicyState → Prop)
    (hpol0 : ∀ pst₀ ∈ (policy.policy n ck).init.eval.support, polInv Q_A pst₀)
    (hpolMono : ∀ rem pst, polInv (rem + 1) pst → polInv rem pst)
    (hpolAgree : ∀ rem ctx hint pst amt? pst', polInv (rem + 1) pst →
      (encProd encBits encBits (ctx, hint)).length ≤ argMax →
      (amt?, pst') ∈ (((policy.policy n ck).agreeIssue ctx hint).run pst).eval.support →
      polInv rem pst' ∧ ∀ amt pendLen, amt? = some amt → pendLen ≤ Q_A - (rem + 1) →
        (encIssueAgreement ⟨pendLen, amt⟩).length ≤ agreeCap n ctx.length hint.length)
    (hpolSpend : ∀ rem ctx nf debit cc pst rep? pst', polInv (rem + 1) pst →
      (encProd encBits (encProd encBits (encProd encNat encBits)) (ctx, nf, debit, cc)).length ≤
        argMax →
      (rep?, pst') ∈ (((policy.policy n ck).chooseRefund ctx nf debit cc).run pst).eval.support →
      polInv rem pst') :
    ProbComp.eval (extractedDraftConservationExperiment (Conservation.wordNoteCom H n ck) Prod.mk
        (Conservation.pairScheme S Conservation.wordTag n) (policy.policy n ck) (bound n)
        ((extractedDraftAdversaryWordOfROM d sdLen comLen rowLen chalLen expand decWit chalToIdx
          checkRel bound agreeCap sigBound spendCap A).toTyped n ck)) =
      ProbComp.eval (extractedDraftConservationExperiment (Conservation.wordNoteCom H n ck) Prod.mk
        (Conservation.pairScheme S Conservation.wordTag n) (policy.policy n ck) (bound n)
        (extractedDraftAdversaryOfROM (wordExpandBit sdLen rowLen expand n)
          (wordConsDecWitBit rowLen decWit n) (wordChalToIdxBit d chalLen chalToIdx n)
          (wordVOLECheckRelBit d rowLen chalLen encWordROMDraftStmt checkRel n ck) (bound n)
          (romDraftAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A n ck))) := by
  unfold extractedDraftConservationExperiment runExtractedDraftConservation
  simp only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbOracleComp.eval_runState]
  refine congrArg (PMF.map extractedDraftConservationAccept) ?_
  refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  refine PMF.bind_congr_on_support _ _ _ fun pst₀ hpst₀ => ?_
  have hpkLen : keys.1.length ≤ pkBound n := hpk keys.1 keys.2 hkeys
  have hAdveq : extractedDraftAdversaryOfROM (wordExpandBit sdLen rowLen expand n)
        (wordConsDecWitBit rowLen decWit n) (wordChalToIdxBit d chalLen chalToIdx n)
        (wordVOLECheckRelBit d rowLen chalLen encWordROMDraftStmt checkRel n ck) (bound n)
        (romDraftAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A n ck)
        keys.1 =
      extractedDraftAdversaryOfROM (wordExpandBit sdLen rowLen expand n)
        (wordConsDecWitBit rowLen decWit n) (wordChalToIdxBit d chalLen chalToIdx n)
        (wordVOLECheckRelBit d rowLen chalLen encWordROMDraftStmt checkRel n ck) (bound n)
        (romDraftAdversaryToTyped d sdLen comLen rowLen chalLen A n ck) keys.1 := by
    dsimp only [extractedDraftAdversaryOfROM]
    simp only [romDraftAdversaryToTypedBounded, hpkLen, ↓reduceIte]
  rw [hAdveq]
  congr 1
  refine eval_runWith_romDraftToExtracted_eq d sdLen comLen rowLen chalLen expand decWit
    chalToIdx checkRel bound agreeCap sigBound spendCap A n ck keys.1
    (hQB keys.1 hpkLen).1 (hQB keys.1 hpkLen).2 hdecQ _
    (fun rem (ist : IssuerState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      PolicyState) =>
      rem ≤ Q_A ∧ polInv rem ist.policyState ∧ ist.pending.length ≤ Q_A - rem)
    (draftIssuerOracle_agreeCapCond bound hsigBound hspendBound H policy n ck keys hkeys polInv
      hpolMono hpolAgree hpolSpend)
    ⟨pst₀, [], [], []⟩ ⟨le_rfl, hpol0 pst₀ hpst₀, by simp⟩

private theorem romUnextractedDraftConservationWordGame_eval_le
    (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (d : ℕ) (sdLen comLen rowLen chalLen pkBound : ℕ → ℕ)
    (expand decWit : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (agreeCap : ℕ → ℕ → ℕ → ℕ) (sigBound spendCap : ℕ → ℕ → ℕ)
    {ε_rel : ℕ → ℝ≥0}
    (hSound : ∀ n ck, Protocols.VOLE.VOLEITHSoundnessError (wordConsDecWitBit rowLen decWit n)
      (wordChalToIdxBit d chalLen chalToIdx n)
      (romDraftConservationRel (Conservation.wordNoteCom H n ck) Prod.mk
        (Conservation.pairScheme S Conservation.wordTag n) (bound n))
      (wordVOLECheckRelBit d rowLen chalLen encWordROMDraftStmt checkRel n ck) (ε_rel n))
    (A : WordROMDraftConservationAdversary)
    {m_proof Q_leaf Q_FS : ℕ → ℕ}
    (hm : ∀ n pk ck, OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) romWordDraftVerifyCost) (A n (encWordPair (pk, ck))) (m_proof n))
    (hleaf : ∀ n pk ck, OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (romWordOpCost .leaf)) (A n (encWordPair (pk, ck))) (Q_leaf n))
    (hfs : ∀ n pk ck, OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (romWordOpCost .fs)) (A n (encWordPair (pk, ck))) (Q_FS n))
    (hpk : ∀ n pk sk, (pk, sk) ∈ (S.keyGen n).eval.support → pk.length ≤ pkBound n)
    (hsigBound : ∀ n pk sk, (pk, sk) ∈ (S.keyGen n).eval.support →
      ∀ msg sig, sig ∈ (S.sign sk msg).eval.support → sig.length ≤ sigBound n msg.length)
    (hspendBound : ∀ n pk sk, (pk, sk) ∈ (S.keyGen n).eval.support →
      ∀ refund < bound n, ∀ cc sig,
        sig ∈ (S.sign sk (Conservation.wordTag cc refund)).eval.support →
        (encSpendReply ⟨refund, sig⟩).length ≤ spendCap n cc.length)
    (Q_A argMax : ℕ → ℕ)
    (hQB : ∀ n ck pk, ck.length = n → pk.length ≤ pkBound n →
      (A n (encWordPair (pk, ck))).IsQueryBounded (Q_A n) ∧
      (A n (encWordPair (pk, ck))).QueriesSatisfy (fun q => q.2.length ≤ Q_A n))
    (hdecQ : ∀ n arg, arg.length ≤ Q_A n →
      (encWordROMDraftQuery (wordROMDraftQueryDecoder.decode arg)).length ≤ argMax n)
    (polInv : ℕ → List Bool → ℕ → PolicyState → Prop)
    (hpol0 : ∀ n ck pst₀, ck.length = n → pst₀ ∈ (policy.policy n ck).init.eval.support →
      polInv n ck (Q_A n) pst₀)
    (hpolMono : ∀ n ck rem pst, polInv n ck (rem + 1) pst → polInv n ck rem pst)
    (hpolAgree : ∀ n ck rem ctx hint pst amt? pst', ck.length = n → polInv n ck (rem + 1) pst →
      (encProd encBits encBits (ctx, hint)).length ≤ argMax n →
      (amt?, pst') ∈ (((policy.policy n ck).agreeIssue ctx hint).run pst).eval.support →
      polInv n ck rem pst' ∧ ∀ amt pendLen, amt? = some amt → pendLen ≤ Q_A n - (rem + 1) →
        (encIssueAgreement ⟨pendLen, amt⟩).length ≤ agreeCap n ctx.length hint.length)
    (hpolSpend : ∀ n ck rem ctx nf debit cc pst rep? pst', ck.length = n →
      polInv n ck (rem + 1) pst →
      (encProd encBits (encProd encBits (encProd encNat encBits)) (ctx, nf, debit, cc)).length ≤
        argMax n →
      (rep?, pst') ∈ (((policy.policy n ck).chooseRefund ctx nf debit cc).run pst).eval.support →
      polInv n ck rem pst')
    (n : ℕ) :
    (romUnextractedDraftConservationWordGame d sdLen comLen rowLen chalLen expand chalToIdx
        checkRel S policy bound A n).eval true ≤
      (extractedDraftConservationWordGame S H policy bound
        (extractedDraftAdversaryWordOfROM d sdLen comLen rowLen chalLen expand decWit chalToIdx
          checkRel bound agreeCap sigBound spendCap A) n).eval true +
      (Protocols.VOLE.voleithKSBound d (comLen n) (Q_leaf n + m_proof n * (2 ^ d - 1))
        (Q_FS n + m_proof n) (ε_rel n) : ENNReal) := by
  dsimp only [romUnextractedDraftConservationWordGame, extractedDraftConservationWordGame]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  have hckEval :
      ((ProbComp.eval (BitString.sampleList n)).bind fun ck =>
        (ProbComp.eval (runROMUnextractedDraftConservationWord d sdLen comLen rowLen chalLen expand
          chalToIdx checkRel S policy bound A n ck)).bind fun run =>
          PMF.pure (romConservationAccept run)) =
      (ProbComp.eval (BitString.sampleList n)).bind fun ck =>
        (ProbComp.eval (runROMUnextractedDraftConservationWord d sdLen comLen rowLen chalLen expand
          chalToIdx checkRel S policy bound A n ck)).map romConservationAccept :=
    PMF.bind_congr_on_support _ _ _ fun _ _ => PMF.bind_pure_comp _ _
  rw [hckEval, PMF.bind_apply, PMF.bind_apply]
  have hsplit : ∀ (f : List Bool → ENNReal) (c : ENNReal),
      ∑' ck : List Bool, (BitString.sampleList n).eval ck * (f ck + c) =
        ∑' ck : List Bool, (BitString.sampleList n).eval ck * f ck + c := fun f c => by
    simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [← hsplit _ _]
  refine tsum_le_tsum fun ck => ?_
  by_cases hck : ck ∈ (ProbComp.eval (BitString.sampleList n)).support
  · refine mul_le_mul_of_nonneg_left ?_ bot_le
    have hckLen : ck.length = n :=
      BitString.length_of_mem_support_uniformList (by simpa [BitString.eval_sampleList] using hck)
    have hcb := isCostBounded_romDraftAdversaryToTypedBounded d sdLen comLen rowLen chalLen
      pkBound hm hleaf hfs n ck
    have hMain := unextractedDraftConservationExperiment_succProbability_le_extracted
      (wordExpandBit sdLen rowLen expand n) (wordConsDecWitBit rowLen decWit n)
      (wordChalToIdxBit d chalLen chalToIdx n) (Conservation.wordNoteCom H n ck) Prod.mk
      (Conservation.pairScheme S Conservation.wordTag n) (policy.policy n ck)
      (wordVOLECheckRelBit d rowLen chalLen encWordROMDraftStmt checkRel n ck)
      (bound := bound n) (hSound n ck)
      (romDraftAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A n ck)
      (fun pk => (hcb pk).1) (fun pk => (hcb pk).2.1) (fun pk => (hcb pk).2.2)
    have hLhsEq : ((ProbComp.eval (runROMUnextractedDraftConservationWord d sdLen comLen rowLen
        chalLen expand chalToIdx checkRel S policy bound A n ck)).map romConservationAccept) true =
        (romUnextractedDraftConservationExperiment (wordExpandBit sdLen rowLen expand n)
          (wordChalToIdxBit d chalLen chalToIdx n) Prod.mk
          (wordVOLECheckRelBit d rowLen chalLen encWordROMDraftStmt checkRel n ck)
          (Conservation.pairScheme S Conservation.wordTag n) (policy.policy n ck) (bound n)
          (romDraftAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound
            A n ck)).eval true := by
      dsimp only [romUnextractedDraftConservationExperiment]
      rw [eval_runROMUnextractedDraftConservation_eq d sdLen comLen rowLen chalLen pkBound expand
        chalToIdx checkRel S policy bound A n ck (hpk n), ProbComp.eval_map]
    have hExtEq := eval_extractedDraftConservationExperiment_romDraftToExtracted_eq d sdLen comLen
      rowLen chalLen pkBound expand decWit chalToIdx checkRel bound agreeCap sigBound spendCap S
      hsigBound hspendBound H policy A n ck (hpk n) (fun pk => hQB n ck pk hckLen) (hdecQ n)
      (polInv n ck)
      (fun pst₀ hp => hpol0 n ck pst₀ hckLen hp) (hpolMono n ck)
      (fun rem ctx hint pst amt? pst' => hpolAgree n ck rem ctx hint pst amt? pst' hckLen)
      (fun rem ctx nf debit cc pst rep? pst' => hpolSpend n ck rem ctx nf debit cc pst rep? pst'
        hckLen)
    have hBoundEnn := ENNReal.coe_le_coe.mpr hMain
    simp only [ENNReal.coe_add, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)] at hBoundEnn
    rwa [← hLhsEq, ← hExtEq] at hBoundEnn
  · rw [BitString.eval_sampleList] at hck
    have hzero : BitString.uniformList n ck = 0 :=
      by_contra fun hnz => hck ((PMF.mem_support_iff _ _).mpr hnz)
    simp [hzero]

private theorem romDraftWordSpendCap_spec
    (S : WordSignatureScheme) (bound : ℕ → ℕ)
    (hbound : ComputableInPolyTime bound encUnary encNat) :
    ∃ (pkBound : ℕ → ℕ) (sigBound spendCap : ℕ → ℕ → ℕ),
      ComputableInPolyTime pkBound encUnary encUnary ∧
      ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) encNatPair encUnary ∧
      ComputableInPolyTime (fun p : ℕ × ℕ => spendCap p.1 p.2) encNatPair encUnary ∧
      (∀ n pk sk, (pk, sk) ∈ (S.keyGen n).eval.support → pk.length ≤ pkBound n) ∧
      (∀ n pk sk, (pk, sk) ∈ (S.keyGen n).eval.support →
        ∀ msg sig, sig ∈ (S.sign sk msg).eval.support → sig.length ≤ sigBound n msg.length) ∧
      (∀ n pk sk, (pk, sk) ∈ (S.keyGen n).eval.support →
        ∀ refund < bound n, ∀ cc sig,
          sig ∈ (S.sign sk (Conservation.wordTag cc refund)).eval.support →
          (encSpendReply ⟨refund, sig⟩).length ≤ spendCap n cc.length) := by
  obtain ⟨cpk, dpk, hpkRaw⟩ := S.keyGen_ppt.length_le
  let pkBound : ℕ → ℕ := fun n => cpk * (n + 1) ^ dpk
  have hpk : ∀ n pk sk, (pk, sk) ∈ (S.keyGen n).eval.support → pk.length ≤ pkBound n := by
    intro n pk sk hmem; have hle := hpkRaw n (pk, sk) hmem
    enc_len [length_encProd, pkBound] at hle ⊢
  have hsk : ∀ n pk sk, (pk, sk) ∈ (S.keyGen n).eval.support → sk.length ≤ pkBound n := by
    intro n pk sk hmem; have hle := hpkRaw n (pk, sk) hmem
    enc_len [length_encProd, pkBound] at hle ⊢
  obtain ⟨sc, sd, hsigRaw⟩ := S.sign_ppt.length_le
  let sigBound : ℕ → ℕ → ℕ := fun n mLen => sc * (2 * pkBound n + 1 + mLen + 1) ^ sd
  have hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      encNatPair encUnary := by
    polytime [sigBound, pkBound]
  have hsigLen : ∀ n pk sk, (pk, sk) ∈ (S.keyGen n).eval.support →
      ∀ msg sig, sig ∈ (S.sign sk msg).eval.support → sig.length ≤ sigBound n msg.length := by
    intro n pk sk hkeys msg sig hsig
    have hle := hsigRaw (sk, msg) sig hsig
    have hskLe := hsk n pk sk hkeys
    simp only [length_encProd, encBits_apply] at hle
    exact le_trans hle (Nat.mul_le_mul_left sc (Nat.pow_le_pow_left (by omega) sd))
  obtain ⟨bc, bd, hbLenRaw⟩ := hbound.polyBounded_length.exists_le
  let bLen : ℕ → ℕ := fun n => bc * (n + 1) ^ bd
  let spendCap : ℕ → ℕ → ℕ := fun n ccLen =>
    2 * bLen n + 1 + sc * (2 * pkBound n + 1 + (2 * ccLen + 1 + bLen n) + 1) ^ sd
  have hspendCap : ComputableInPolyTime (fun p : ℕ × ℕ => spendCap p.1 p.2)
      encNatPair encUnary := by
    polytime [spendCap, bLen, pkBound]
  refine ⟨pkBound, sigBound, spendCap, by polytime [pkBound], hsigBound, hspendCap, hpk,
    hsigLen, fun n pk sk hkeys refund href cc sig hsig => ?_⟩
  have hbL : (encNat (bound n)).length ≤ bLen n := by
    simpa [bLen, encUnary_apply] using hbLenRaw n
  have hrL : (encNat refund).length ≤ bLen n := (length_encNat_mono href.le).trans hbL
  have hsL := hsigLen n pk sk hkeys (Conservation.wordTag cc refund) sig hsig
  have htagL : (Conservation.wordTag cc refund).length ≤ 2 * cc.length + 1 + bLen n := by
    enc_len [Conservation.wordTag, encBits_apply] at hrL ⊢
  have hspL : sig.length ≤ sc * (2 * pkBound n + 1 + (2 * cc.length + 1 + bLen n) + 1) ^ sd :=
    hsL.trans (Nat.mul_le_mul_left sc (Nat.pow_le_pow_left (by omega) sd))
  enc_len [encSpendReply_apply, encBits_apply, spendCap] at hrL hspL ⊢

private theorem romDraftAgree_step
    {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (policy : WordIssuerPolicy PolicyState encP) {policyGrowth : ℕ → List Bool → ℕ}
    (hpolicy : policy.IsPPT policyGrowth)
    {Q_A argMax initMax pStep : ℕ → ℕ} {ac ad : ℕ}
    (hagRaw : ∀ (p : (ℕ × List Bool) × (List Bool × List Bool) × PolicyState) res,
      res ∈ (match p with
        | ((n, ck), (ctx, hint), pst) =>
          ((policy.policy n ck).agreeIssue ctx hint).run pst).eval.support →
      (encProd (encOption encNat) encP res).length ≤
        ac * ((encProd encParamInput (encProd (encProd encBits encBits) encP) p).length + 1) ^ ad)
    (hpg : ∀ n w, w.length ≤ argMax n → policyGrowth n w ≤ pStep n)
    (n : ℕ) (ck : List Bool) (rem : ℕ) (ctx hint : List Bool) (pst : PolicyState)
    (amt? : Option ℕ) (pst' : PolicyState) (hck : ck.length = n)
    (hrem : rem + 1 ≤ Q_A n) (hp : (encP pst).length ≤ initMax n + (Q_A n - (rem + 1)) * pStep n)
    (harg : (encProd encBits encBits (ctx, hint)).length ≤ argMax n)
    (hpMem : (amt?, pst') ∈ (((policy.policy n ck).agreeIssue ctx hint).run pst).eval.support) :
    (rem ≤ Q_A n ∧ (encP pst').length ≤ initMax n + (Q_A n - rem) * pStep n) ∧
      ∀ amt pendLen, amt? = some amt → pendLen ≤ Q_A n - (rem + 1) →
        (encIssueAgreement ⟨pendLen, amt⟩).length ≤
          2 * Q_A n + 1 + ac * (6 * n + 4 * ctx.length + 4 * hint.length +
            2 * (initMax n + Q_A n * pStep n) + 20) ^ ad := by
  have hgr := (hpolicy.agreeIssue_state_le n ck ctx hint pst _ hpMem).trans
    (Nat.add_le_add_left (hpg n _ harg) _)
  refine ⟨⟨by omega, le_trans hgr (by
    have hsub : Q_A n - (rem + 1) + 1 ≤ Q_A n - rem := by omega
    calc (encP pst).length + pStep n
        ≤ initMax n + (Q_A n - (rem + 1)) * pStep n + pStep n := by omega
      _ = initMax n + (Q_A n - (rem + 1) + 1) * pStep n := by rw [Nat.succ_mul]; omega
      _ ≤ initMax n + (Q_A n - rem) * pStep n := by gcongr)⟩, fun amt pendLen hamt hpend => ?_⟩
  subst hamt
  have hout := hagRaw ((n, ck), (ctx, hint), pst) (some amt, pst') hpMem
  have hlen : (encProd encParamInput (encProd (encProd encBits encBits) encP)
      ((n, ck), (ctx, hint), pst)).length + 1 ≤
      6 * n + 4 * ctx.length + 4 * hint.length + 2 * (initMax n + Q_A n * pStep n) + 20 := by
    have hpQ : (encP pst).length ≤ initMax n + Q_A n * pStep n :=
      hp.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _)
    enc_len [encParamInput, encUnary_apply, encBits_apply] at hck hpQ ⊢
  have hA1 : (encNat amt).length ≤ ac * (6 * n + 4 * ctx.length + 4 * hint.length +
      2 * (initMax n + Q_A n * pStep n) + 20) ^ ad := by
    have h1 := hout.trans (Nat.mul_le_mul_left ac (Nat.pow_le_pow_left hlen ad))
    enc_len [length_encProd, encSilentOption_some] at h1 ⊢
  have hPL : (encNat pendLen).length ≤ Q_A n :=
    (length_encNat_le_self pendLen).trans (hpend.trans (Nat.sub_le _ _))
  enc_len [encIssueAgreement_apply] at hA1 hPL ⊢

private theorem romDraftWordAgreeCap_spec
    {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (policy : WordIssuerPolicy PolicyState encP) {policyGrowth : ℕ → List Bool → ℕ}
    (hpolicy : policy.IsPPT policyGrowth) (pkBound : ℕ → ℕ)
    (hpkBound : ComputableInPolyTime pkBound encUnary encUnary)
    (A : WordROMDraftConservationAdversary) (hA : IsOraclePPT encBits A) :
    ∃ (Q_A argMax : ℕ → ℕ) (agreeCap : ℕ → ℕ → ℕ → ℕ)
      (polInv : ℕ → List Bool → ℕ → PolicyState → Prop),
      ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => agreeCap p.1.1 p.1.2 p.2)
        (encProd encNatPair encUnary) encUnary ∧
      (∀ n ck pk, ck.length = n → pk.length ≤ pkBound n →
        (A n (encWordPair (pk, ck))).IsQueryBounded (Q_A n) ∧
        (A n (encWordPair (pk, ck))).QueriesSatisfy (fun q => q.2.length ≤ Q_A n)) ∧
      (∀ n arg, arg.length ≤ Q_A n →
        (encWordROMDraftQuery (wordROMDraftQueryDecoder.decode arg)).length ≤ argMax n) ∧
      (∀ n ck pst₀, ck.length = n → pst₀ ∈ (policy.policy n ck).init.eval.support →
        polInv n ck (Q_A n) pst₀) ∧
      (∀ n ck rem pst, polInv n ck (rem + 1) pst → polInv n ck rem pst) ∧
      (∀ n ck rem ctx hint pst amt? pst', ck.length = n → polInv n ck (rem + 1) pst →
        (encProd encBits encBits (ctx, hint)).length ≤ argMax n →
        (amt?, pst') ∈ (((policy.policy n ck).agreeIssue ctx hint).run pst).eval.support →
        polInv n ck rem pst' ∧ ∀ amt pendLen, amt? = some amt → pendLen ≤ Q_A n - (rem + 1) →
          (encIssueAgreement ⟨pendLen, amt⟩).length ≤ agreeCap n ctx.length hint.length) ∧
      (∀ n ck rem ctx nf debit cc pst rep? pst', ck.length = n →
        polInv n ck (rem + 1) pst →
        (encProd encBits (encProd encBits (encProd encNat encBits)) (ctx, nf, debit, cc)).length ≤
          argMax n →
        (rep?, pst') ∈ (((policy.policy n ck).chooseRefund ctx nf debit cc).run pst).eval.support →
        polInv n ck rem pst') := by
  obtain ⟨qC, qD, hqbRaw⟩ := hA.query_bounds
  obtain ⟨dc, dd, hdecRaw⟩ :=
    wordROMDraftQueryDecoder.computableInPolyTime.polyBounded_length.exists_le
  obtain ⟨ic, id_, hinitRaw⟩ := hpolicy.init.length_le
  obtain ⟨gc, gd, hpgRaw⟩ := hpolicy.policyGrowth_polyBounded.exists_le
  obtain ⟨ac, ad, hagRaw⟩ := hpolicy.agreeIssue.length_le
  let Q_A : ℕ → ℕ := fun n => qC * (n + (2 * pkBound n + 1 + n) + 2) ^ qD
  let argMax : ℕ → ℕ := fun n => dc * (Q_A n + 1) ^ dd
  let initMax : ℕ → ℕ := fun n => ic * (3 * n + 2) ^ id_
  let pStep : ℕ → ℕ := fun n => gc * (2 * n + 2 * argMax n + 4) ^ gd
  let agreeCap : ℕ → ℕ → ℕ → ℕ := fun n ctxLen hintLen =>
    2 * Q_A n + 1 + ac * (6 * n + 4 * ctxLen + 4 * hintLen +
      2 * (initMax n + Q_A n * pStep n) + 20) ^ ad
  let polInv : ℕ → List Bool → ℕ → PolicyState → Prop := fun n _ rem pst =>
    rem ≤ Q_A n ∧ (encP pst).length ≤ initMax n + (Q_A n - rem) * pStep n
  have hpg : ∀ n w, w.length ≤ argMax n → policyGrowth n w ≤ pStep n := fun n w hw =>
    (hpgRaw (n, w)).trans (by dsimp only [pStep]; gcongr gc * ?_ ^ gd; enc_len)
  refine ⟨Q_A, argMax, agreeCap, polInv, by polytime [agreeCap, pStep, argMax, Q_A, initMax],
    fun n ck pk hckLen hpkLen => ?_, fun n arg h => ?_, fun n ck pst₀ hck hpst₀ => ?_,
    fun n ck rem pst ⟨hrem, hp⟩ => ⟨by omega, hp.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _
      (by omega)) _)⟩,
    fun n ck rem ctx hint pst amt? pst' hck ⟨hrem, hp⟩ harg hpMem =>
      romDraftAgree_step policy hpolicy hagRaw hpg n ck rem ctx hint pst amt? pst' hck hrem hp harg
        hpMem,
    fun n ck rem ctx nf debit cc pst rep? pst' _ ⟨hrem, hp⟩ harg hpMem => ?_⟩
  · obtain ⟨hb1, hb2⟩ := hqbRaw n (encWordPair (pk, ck))
    have hlen : (encWordPair (pk, ck)).length ≤ 2 * pkBound n + 1 + n := by
      enc_len [encWordPair, encBits_apply]
    have hpoly : qC * (n + (encWordPair (pk, ck)).length + 2) ^ qD ≤ Q_A n :=
      Nat.mul_le_mul_left qC (Nat.pow_le_pow_left (by omega) qD)
    exact ⟨hb1.mono hpoly, hb2.mono fun _ h => h.trans hpoly⟩
  · exact (hdecRaw arg).trans
      (Nat.mul_le_mul_left dc (Nat.pow_le_pow_left (by simpa [encBits_apply] using h) dd))
  · have h1 := hinitRaw (n, ck) pst₀ hpst₀
    have hlen : (encParamInput (n, ck)).length + 1 ≤ 3 * n + 2 := by
      enc_len [encParamInput, encUnary_apply, encBits_apply] at hck ⊢
    refine ⟨le_rfl, ?_⟩
    simpa [Nat.sub_self, initMax] using
      h1.trans (Nat.mul_le_mul_left ic (Nat.pow_le_pow_left hlen id_))
  · have hgr := (hpolicy.chooseRefund_state_le n ck ctx nf debit cc pst _ hpMem).trans
      (Nat.add_le_add_left (hpg n _ harg) _)
    refine ⟨by omega, hgr.trans ?_⟩
    have hsub : Q_A n - (rem + 1) + 1 ≤ Q_A n - rem := by omega
    calc (encP pst).length + pStep n
        ≤ initMax n + (Q_A n - (rem + 1)) * pStep n + pStep n := by omega
      _ = initMax n + (Q_A n - (rem + 1) + 1) * pStep n := by rw [Nat.succ_mul]; omega
      _ ≤ initMax n + (Q_A n - rem) * pStep n := by gcongr

/-- Conditional single-repetition word-level transfer theorem for the unextracted ROM draft-issuer
VOLE-ACT credit-conservation game: under `S.EUFCMA`, `CollisionResistant H`, uniform strict-PPT
certificates for `policy`, `bound`, `expand`, `decWit`, `chalToIdx`, `checkRel`, `A`, negligible
commitment length `2⁻¹ ^ comLen`, explicit polynomially bounded query counts `(m_proof, Q_leaf,
Q_FS)` (charging `m_proof` only on `.issue`/`.spend` proof calls, not `.agreeIssue`), and
single-repetition `VOLEITHSoundnessError` `ε_rel`, winning probability is at most
`neg n + (Q_FS n + m_proof n) * ε_rel n` (multi-repetition soundness remains open under #7068). -/
theorem romUnextractedDraftConservationWordGame_succProbability_le_negligible_add_of_soundnessError
    (S : WordSignatureScheme) (hS : S.EUFCMA)
    (H : List Bool → List Bool → List Bool)
    (hHPoly : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hHCR : CollisionResistant H)
    {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (policy : WordIssuerPolicy PolicyState encP) {policyGrowth : ℕ → List Bool → ℕ}
    (hpolicy : policy.IsPPT policyGrowth)
    (bound : ℕ → ℕ) (hbound : ComputableInPolyTime bound encUnary encNat)
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (hsdLen : ComputableInPolyTime sdLen encUnary encUnary)
    (hcomLen : ComputableInPolyTime comLen encUnary encUnary)
    (hrowLen : ComputableInPolyTime rowLen encUnary encUnary)
    (hchalLen : ComputableInPolyTime chalLen encUnary encUnary)
    (hcomNeg : Negligible (fun n => (2⁻¹ : ℝ≥0) ^ comLen n))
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
      (encProd encParamInput (encProd encBits (encProd (encWordCols d) encVOLECheckTail)))
      encBool)
    {ε_rel : ℕ → ℝ≥0}
    (hSound : ∀ n ck, Protocols.VOLE.VOLEITHSoundnessError (wordConsDecWitBit rowLen decWit n)
      (wordChalToIdxBit d chalLen chalToIdx n)
      (romDraftConservationRel (Conservation.wordNoteCom H n ck) Prod.mk
        (Conservation.pairScheme S Conservation.wordTag n) (bound n))
      (wordVOLECheckRelBit d rowLen chalLen encWordROMDraftStmt checkRel n ck) (ε_rel n))
    (A : WordROMDraftConservationAdversary) (hA : IsOraclePPT encBits A)
    (m_proof Q_leaf Q_FS : ℕ → ℕ)
    (hmPoly : PolynomiallyBounded m_proof)
    (hleafPoly : PolynomiallyBounded Q_leaf)
    (hfsPoly : PolynomiallyBounded Q_FS)
    (hm : ∀ n pk ck, OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) romWordDraftVerifyCost) (A n (encWordPair (pk, ck))) (m_proof n))
    (hleaf : ∀ n pk ck, OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (romWordOpCost .leaf)) (A n (encWordPair (pk, ck))) (Q_leaf n))
    (hfs : ∀ n pk ck, OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (romWordOpCost .fs)) (A n (encWordPair (pk, ck))) (Q_FS n)) :
    ∃ neg : ℕ → ℝ≥0, Negligible neg ∧
      ∀ n, Game.succProbability
        (romUnextractedDraftConservationWordGame d sdLen comLen rowLen chalLen expand chalToIdx
          checkRel S policy bound A n).eval ≤
        neg n + ((Q_FS n + m_proof n : ℕ) : ℝ≥0) * ε_rel n := by
  obtain ⟨pkBound, sigBound, spendCap, hpkBound, hsigBound, hspendCap, hpk, hsigLen, hspendLen⟩ :=
    romDraftWordSpendCap_spec S bound hbound
  obtain ⟨Q_A, argMax, agreeCap, polInv, hagreeCap, hQB, hdecQ, hpol0, hpolMono,
    hpolAgree, hpolSpend⟩ :=
    romDraftWordAgreeCap_spec policy hpolicy pkBound hpkBound A hA
  let Aext := extractedDraftAdversaryWordOfROM d sdLen comLen rowLen chalLen expand decWit
    chalToIdx checkRel bound agreeCap sigBound spendCap A
  have hAext : IsOraclePPT encBits Aext :=
    isOraclePPT_extractedDraftAdversaryWordOfROM d sdLen comLen rowLen chalLen hsdLen hcomLen
      hrowLen hchalLen expand decWit hexpand hdecWit chalToIdx hchalToIdx checkRel hcheckRel bound
      hbound agreeCap hagreeCap sigBound hsigBound spendCap hspendCap A hA
  let numPoly : ℕ → ℕ := fun n =>
    (Q_leaf n + m_proof n * (2 ^ d - 1)) *
      (Q_leaf n + m_proof n * (2 ^ d - 1) + 2 ^ d * (Q_FS n + m_proof n))
  have hKSPoly : PolynomiallyBounded numPoly := by dsimp [numPoly]; fun_prop
  let comSlack : ℕ → ℝ≥0 := fun n => (numPoly n : ℝ≥0) / (2 : ℝ≥0) ^ comLen n
  have hcomSlackNeg : Negligible comSlack :=
    Negligible.polynomiallyBounded_div hKSPoly (by simpa only [inv_pow] using hcomNeg)
  have hExtNeg : Negligible (fun n => Game.succProbability
      (ProbComp.eval (extractedDraftConservationWordGame S H policy bound Aext n))) :=
    negligible_extractedDraftConservationWordGame S hS H hHPoly hHCR policy hpolicy bound hbound
      Aext hAext
  refine ⟨fun n => Game.succProbability (extractedDraftConservationWordGame S H policy bound Aext
      n).eval + comSlack n, hExtNeg.add hcomSlackNeg, fun n => ?_⟩
  have hle := romUnextractedDraftConservationWordGame_eval_le S H policy bound d sdLen comLen
    rowLen chalLen pkBound expand decWit chalToIdx checkRel agreeCap sigBound spendCap hSound A hm
    hleaf hfs hpk hsigLen hspendLen Q_A argMax hQB hdecQ polInv hpol0 hpolMono hpolAgree hpolSpend n
  have hksEq : Protocols.VOLE.voleithKSBound d (comLen n)
      (Q_leaf n + m_proof n * (2 ^ d - 1)) (Q_FS n + m_proof n) (ε_rel n) =
      comSlack n + ((Q_FS n + m_proof n : ℕ) : ℝ≥0) * ε_rel n :=
    voleithKSBound_eq_slack_add d (comLen n) (Q_leaf n) (Q_FS n) (m_proof n) (ε_rel n)
  rw [hksEq, ENNReal.coe_add] at hle
  exact succProbability_le_add_of_ennreal (PMF.apply_ne_top _ _) hle

end

end Cslib.Crypto.AnonymousToken
