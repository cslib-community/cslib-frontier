/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Computational.Commitment.MultiHidingPolyTime
public import CslibFrontier.Crypto.Computational.Signature.Bridge
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.ACT.Common
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.ACT.Conservation
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.CommonPolyTime
public import CslibFrontier.Crypto.Protocols.AnonymousToken.UnlinkabilityPolyTime.Encoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.RealizePPT

/-!
# Shared Word-Level Encodings and Configuration Layer for Commit-and-Prove ACT

Provides the reusable bit-string encodings, total decoders, word-level protocol interfaces
(`WordPresentationSystem`, `WordExtractor`, `WordActConfig`), oracle codecs and adversaries
(`WordActConsAdversary`, `WordActChalBindAdversary`, `WordActUnlinkAdversary`,
`WordActZKDistinguisher`), shared polynomial-time combinators (`findBindingCollision`,
`checkActSpendRel`, `filterMap`, `findSome?`), and word-level security game wrappers shared across
all Commit-and-Prove ACT polynomial-time reduction modules (`ACT/ConservationPolyTime`,
`ACT/UnlinkabilityPolyTime`, `ACT/ChallengeBindingPolyTime`, and
`ACT/ChallengeBindingNoReissuePolyTime`).

Reuses `WordOpeningCommitment`, `WordProverSystem`, `WordSignatureScheme`, `blindComOfWord`,
`WordMultiCommitAdversary`, and the framed `encProd` / `encBits` / `encNat` / `Decoder` calculus
without duplicating primitive interfaces.

## Main definitions

* `Cslib.Crypto.AnonymousToken.MintPresent.wordActCarriers`,
  `Cslib.Crypto.AnonymousToken.MintPresent.wordActTypes`: bit-string carrier bundle and induced
  `ACT.Types`.
* Core record encodings and total decoders: `encActComMsg`, `encActTagAttr`, `encActTagPair`,
  `encActTagComDelta`, `encActIssueStmt`, `encActIssueWit`, `encActSpendStmt`, `encActSpendWit`,
  `encActRefundState`, `encActIssueRequest`, `encActIssueResponse`, `encActSpendRequest`,
  `encActSpendResponse`, `encActSpendReply`, `encActClientIssueReply`, `encActChalBindOutput`,
  `encActChalBindEntry`, `encPairSlot`, `encActZKStmt`, `encActZKWit`, `encActZKProof`,
  `encActSpendAux`, `encActZKAux`, `encActZKQuery`, `encActSimToken`, `encActSimPending`,
  `encActOpenedMsg`, `encActBindingCollision`.
* ACT oracle query/reply codecs and word-level adversaries: `encActConsQuery` /
  `encodeActConsReply` / `WordActConsAdversary`, `encActChalBindQuery` / `encodeActChalBindReply` /
  `WordActChalBindAdversary`, `encActUnlinkQuery` / `encodeActUnlinkReply` /
  `WordActUnlinkAdversary`, `encodeActZKReply` / `WordActZKDistinguisher`.
* `Cslib.Crypto.AnonymousToken.MintPresent.WordPresentationSystem`,
  `Cslib.Crypto.AnonymousToken.MintPresent.WordExtractor`,
  `Cslib.Crypto.AnonymousToken.MintPresent.WordActConfig`,
  `Cslib.Crypto.AnonymousToken.MintPresent.WordActConfig.toTyped`: uniform strict-PPT ACT
  configuration and its typed `ActConfig` slice at `(n, ck)`.
* `Cslib.Crypto.AnonymousToken.MintPresent.actTagFullHash`,
  `Cslib.Crypto.AnonymousToken.MintPresent.actTagFullValid`,
  `Cslib.Crypto.AnonymousToken.MintPresent.actTagComDeltaHash`,
  `Cslib.Crypto.AnonymousToken.MintPresent.actTagComDeltaValid`,
  `Cslib.Crypto.AnonymousToken.MintPresent.multiExtractFailWordGame`,
  `Cslib.Crypto.AnonymousToken.MintPresent.simExtractFailWordGame`,
  `Cslib.Crypto.AnonymousToken.MintPresent.actZKWordGame`,
  `Cslib.Crypto.AnonymousToken.MintPresent.actConsWordGame`,
  `Cslib.Crypto.AnonymousToken.MintPresent.actChalBindWordGame`,
  `Cslib.Crypto.AnonymousToken.MintPresent.actUnlinkWordGame`: word-level game adapters.

## Main results

* `Cslib.Crypto.AnonymousToken.MintPresent.computableInPolyTime_findSome?WithInput`,
  `Cslib.Crypto.AnonymousToken.MintPresent.computableInPolyTime_findActBindingCollision`: reusable
  polynomial-time list-search certificates.
* `Cslib.Crypto.AnonymousToken.MintPresent.computableInPolyTime_actValidInitCredit`,
  `Cslib.Crypto.AnonymousToken.MintPresent.computableInPolyTime_actIssueAttr`,
  `Cslib.Crypto.AnonymousToken.MintPresent.computableInPolyTime_checkActSpendRel`: polynomial-time
  certificates for ACT protocol predicates and spend relation checking.
-/

@[expose] public section

namespace Cslib.Crypto.AnonymousToken.MintPresent

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.AnonymousToken.Unlinkability
  (WordOpeningCommitment WordProverSystem encSecWordTriple)
open scoped NNReal ENNReal

/-! ### 1. Bit-string carrier bundle and core record encodings -/

section CoreEncodings

/-- Bit-string `ActCarriers` bundle instantiating all twelve ACT primitive carriers with
`List Bool` (supporting both proof-free and proof-bearing issuance uniformly). -/
abbrev wordActCarriers : ActCarriers where
  PK := List Bool
  SK := List Bool
  Context := List Bool
  Challenge := List Bool
  NfSecret := List Bool
  Nullifier := List Bool
  Com := List Bool
  Opening := List Bool
  Target := List Bool
  Sig := List Bool
  IssueProof := List Bool
  SpendProof := List Bool

/-- Bit-string `ACT.Types` induced by `wordActCarriers`. -/
abbrev wordActTypes : ACT.Types := actTypes wordActCarriers

/-- Framed encoding and total decoder for `ActComMsg (List Bool) (List Bool)`. -/
dec_structure encActComMsg actComMsgDecoder : ActComMsg (List Bool) (List Bool) where
  nfSec : Decoder.bits, ctxIss : Decoder.bits, credit : Decoder.nat

attribute [fun_prop] encActComMsg_nfSec_polyTime encActComMsg_ctxIss_polyTime
  encActComMsg_credit_polyTime encActComMsg_mk_polyTime

/-- Framed encoding and total decoder for `ActTagAttr (List Bool)`. -/
dec_structure encActTagAttr actTagAttrDecoder : ActTagAttr (List Bool) where
  isInit : Decoder.bool, delta : Decoder.nat, ctxIss : Decoder.bits

attribute [fun_prop] encActTagAttr_isInit_polyTime encActTagAttr_delta_polyTime
  encActTagAttr_ctxIss_polyTime encActTagAttr_mk_polyTime

/-- Framed encoding and total decoder for `ActTagPair (List Bool) (List Bool)`. -/
dec_structure encActTagPair actTagPairDecoder : ActTagPair (List Bool) (List Bool) where
  c : Decoder.bits, attr : actTagAttrDecoder

attribute [fun_prop] encActTagPair_c_polyTime encActTagPair_attr_polyTime
  encActTagPair_mk_polyTime

/-- Framed 2-argument tag-input encoding `(c, delta)` for proof-bearing tag collision resistance. -/
abbrev encActTagComDelta : (List Bool × ℕ) ↪ List Bool :=
  encProd encBits encNat

/-- Total decoder for `encActTagComDelta`. -/
def actTagComDeltaDecoder : Decoder encActTagComDelta :=
  Decoder.pair Decoder.bits Decoder.nat

/-- Project an `ActTagPair` to its 2-argument `(c, delta)` bit-string encoding. -/
def actTagPairToComDeltaWord (p : ActTagPair (List Bool) (List Bool)) : List Bool :=
  encActTagComDelta (p.c, p.attr.delta)

/-- `actTagPairToComDeltaWord` is computable in plain polynomial time. -/
@[fun_prop, program_certificate]
theorem computableInPolyTime_actTagPairToComDeltaWord :
    ComputableInPolyTime actTagPairToComDeltaWord encActTagPair encBits := by
  realize_ppt [actTagPairToComDeltaWord]

/-- Framed encoding and total decoder for `ActIssueStmt (List Bool) (List Bool)`. -/
dec_structure encActIssueStmt actIssueStmtDecoder : ActIssueStmt (List Bool) (List Bool) where
  ctxIss : Decoder.bits, initialCredits : Decoder.nat, c : Decoder.bits

attribute [fun_prop] encActIssueStmt_ctxIss_polyTime encActIssueStmt_initialCredits_polyTime
  encActIssueStmt_c_polyTime encActIssueStmt_mk_polyTime

/-- Framed encoding and total decoder for `ActIssueWit (List Bool) (List Bool)`. -/
dec_structure encActIssueWit actIssueWitDecoder : ActIssueWit (List Bool) (List Bool) where
  nfSec : Decoder.bits, r : Decoder.bits

attribute [fun_prop] encActIssueWit_nfSec_polyTime encActIssueWit_r_polyTime
  encActIssueWit_mk_polyTime

/-- Framed encoding and total decoder for
`ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)`. -/
dec_structure encActSpendStmt actSpendStmtDecoder :
    ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) where
  pk : Decoder.bits, ctxIss : Decoder.bits, chal : Decoder.bits, nf : Decoder.bits,
  debit : Decoder.nat, cNext : Decoder.bits

attribute [fun_prop] encActSpendStmt_pk_polyTime encActSpendStmt_ctxIss_polyTime
  encActSpendStmt_chal_polyTime encActSpendStmt_nf_polyTime encActSpendStmt_debit_polyTime
  encActSpendStmt_cNext_polyTime encActSpendStmt_mk_polyTime

/-- Framed encoding and total decoder for
`ActSpendWit (List Bool) (List Bool) (List Bool) (List Bool)`. -/
dec_structure encActSpendWit actSpendWitDecoder :
    ActSpendWit (List Bool) (List Bool) (List Bool) (List Bool) where
  nfSec : Decoder.bits, t : Decoder.nat, r : Decoder.bits, x : Decoder.nat,
  isInit : Decoder.bool, c : Decoder.bits, s : Decoder.bits,
  nfSecNext : Decoder.bits, tNext : Decoder.nat, rNext : Decoder.bits

attribute [fun_prop] encActSpendWit_nfSec_polyTime encActSpendWit_t_polyTime
  encActSpendWit_r_polyTime encActSpendWit_x_polyTime encActSpendWit_isInit_polyTime
  encActSpendWit_c_polyTime encActSpendWit_s_polyTime encActSpendWit_nfSecNext_polyTime
  encActSpendWit_tNext_polyTime encActSpendWit_rNext_polyTime encActSpendWit_mk_polyTime

/-- Framed encoding and total decoder for `ActRefundState (List Bool) (List Bool)`. -/
dec_structure encActRefundState actRefundStateDecoder : ActRefundState (List Bool) (List Bool) where
  cNext : Decoder.bits, ctxIss : Decoder.bits

attribute [fun_prop] encActRefundState_cNext_polyTime encActRefundState_ctxIss_polyTime
  encActRefundState_mk_polyTime

/-- Framed encoding and total decoder for `ActIssueRequest (List Bool) (List Bool)`. -/
dec_structure encActIssueRequest actIssueRequestDecoder :
    ActIssueRequest (List Bool) (List Bool) where
  c : Decoder.bits, proof : Decoder.bits

attribute [fun_prop] encActIssueRequest_c_polyTime encActIssueRequest_proof_polyTime
  encActIssueRequest_mk_polyTime

/-- Framed encoding and total decoder for `ActIssueResponse (List Bool)`. -/
dec_structure encActIssueResponse actIssueResponseDecoder : ActIssueResponse (List Bool) where
  amount : Decoder.nat, sig : Decoder.bits

attribute [fun_prop] encActIssueResponse_amount_polyTime encActIssueResponse_sig_polyTime
  encActIssueResponse_mk_polyTime

/-- Framed encoding and total decoder for `ActSpendRequest (List Bool) (List Bool) (List Bool)`. -/
dec_structure encActSpendRequest actSpendRequestDecoder :
    ActSpendRequest (List Bool) (List Bool) (List Bool) where
  nf : Decoder.bits, debit : Decoder.nat, cNext : Decoder.bits, proof : Decoder.bits

attribute [fun_prop] encActSpendRequest_nf_polyTime encActSpendRequest_debit_polyTime
  encActSpendRequest_cNext_polyTime encActSpendRequest_proof_polyTime
  encActSpendRequest_mk_polyTime

/-- Framed encoding and total decoder for `ActSpendResponse (List Bool)`. -/
dec_structure encActSpendResponse actSpendResponseDecoder : ActSpendResponse (List Bool) where
  refund : Decoder.nat, sig : Decoder.bits

attribute [fun_prop] encActSpendResponse_refund_polyTime encActSpendResponse_sig_polyTime
  encActSpendResponse_mk_polyTime

/-- Framed encoding and total decoder for `ACT.SpendReply wordActTypes`. -/
dec_structure encActSpendReply actSpendReplyDecoder : ACT.SpendReply wordActTypes where
  nf : Decoder.bits, spent : Decoder.nat, rid : Decoder.nat

attribute [fun_prop] encActSpendReply_nf_polyTime encActSpendReply_spent_polyTime
  encActSpendReply_rid_polyTime encActSpendReply_mk_polyTime

/-- Framed encoding and total decoder for `ACT.ClientIssueReply wordActTypes`. -/
dec_structure encActClientIssueReply actClientIssueReplyDecoder :
    ACT.ClientIssueReply wordActTypes where
  tid : Decoder.nat, req : actIssueRequestDecoder, resp : actIssueResponseDecoder

attribute [fun_prop] encActClientIssueReply_tid_polyTime encActClientIssueReply_req_polyTime
  encActClientIssueReply_resp_polyTime encActClientIssueReply_mk_polyTime

/-- Framed encoding and total decoder for `ACT.ChalBindOutput wordActTypes`. -/
dec_structure encActChalBindOutput actChalBindOutputDecoder :
    ACT.ChalBindOutput wordActTypes where
  req : actSpendRequestDecoder, ctxIss : Decoder.bits, chal : Decoder.bits

attribute [fun_prop] encActChalBindOutput_req_polyTime encActChalBindOutput_ctxIss_polyTime
  encActChalBindOutput_chal_polyTime encActChalBindOutput_mk_polyTime

/-- Framed encoding and total decoder for `ACT.ChalBindEntry wordActTypes`. -/
dec_structure encActChalBindEntry actChalBindEntryDecoder : ACT.ChalBindEntry wordActTypes where
  nf : Decoder.bits, ctxIss : Decoder.bits, chal : Decoder.bits, spent : Decoder.nat

attribute [fun_prop] encActChalBindEntry_nf_polyTime encActChalBindEntry_ctxIss_polyTime
  encActChalBindEntry_chal_polyTime encActChalBindEntry_spent_polyTime
  encActChalBindEntry_mk_polyTime

/-- Equivalence identifying `ACT.PairSlot` with `Bool` (`left ↦ false`, `right ↦ true`). -/
def pairSlotEquivBool : ACT.PairSlot ≃ Bool where
  toFun
    | .left => false
    | .right => true
  invFun
    | false => .left
    | true => .right
  left_inv s := by cases s <;> rfl
  right_inv b := by cases b <;> rfl

/-- One-bit encoding of `ACT.PairSlot`. -/
abbrev encPairSlot : ACT.PairSlot ↪ List Bool :=
  encOfEquiv pairSlotEquivBool encBool

/-- Total decoder for `encPairSlot`. -/
def pairSlotDecoder : Decoder encPairSlot :=
  Decoder.bool.map pairSlotEquivBool.symm pairSlotEquivBool
    pairSlotEquivBool.left_inv (fun b => by cases b <;> rfl)

/-- Tagged sum encoding of `ActZKStmt wordActCarriers`. -/
abbrev encActZKStmt : ActZKStmt wordActCarriers ↪ List Bool :=
  encSum encActIssueStmt encActSpendStmt

/-- Total decoder for `encActZKStmt`. -/
def actZKStmtDecoder : Decoder encActZKStmt :=
  Decoder.sum actIssueStmtDecoder actSpendStmtDecoder

/-- Tagged sum encoding of `ActZKWit wordActCarriers`. -/
abbrev encActZKWit : ActZKWit wordActCarriers ↪ List Bool :=
  encSum encActIssueWit encActSpendWit

/-- Total decoder for `encActZKWit`. -/
def actZKWitDecoder : Decoder encActZKWit :=
  Decoder.sum actIssueWitDecoder actSpendWitDecoder

/-- Tagged sum encoding of `ActZKProof wordActCarriers`. -/
abbrev encActZKProof : ActZKProof wordActCarriers ↪ List Bool :=
  encSum encBits encBits

/-- Total decoder for `encActZKProof`. -/
def actZKProofDecoder : Decoder encActZKProof :=
  Decoder.sum Decoder.bits Decoder.bits

/-- Framed encoding and total decoder for `ActSpendAux wordActCarriers`. -/
dec_structure encActSpendAux actSpendAuxDecoder : ActSpendAux wordActCarriers where
  x : Decoder.nat, isInit : Decoder.bool, c : Decoder.bits, s : Decoder.bits

attribute [fun_prop] encActSpendAux_x_polyTime encActSpendAux_isInit_polyTime
  encActSpendAux_c_polyTime encActSpendAux_s_polyTime encActSpendAux_mk_polyTime

/-- Tagged sum encoding of `ActZKAux wordActCarriers`. -/
abbrev encActZKAux : ActZKAux wordActCarriers ↪ List Bool :=
  encSum encUnit encActSpendAux

/-- Total decoder for `encActZKAux`. -/
def actZKAuxDecoder : Decoder encActZKAux :=
  Decoder.sum Decoder.unit actSpendAuxDecoder

/-- Equivalence identifying ACT `SecretOpeningZKQuery` with a tagged sum. -/
def actZKQueryEquiv :
    SecretOpeningZKQuery (ActComMsg (List Bool) (List Bool))
      (ActZKStmt wordActCarriers) (ActZKAux wordActCarriers) ≃
      ActComMsg (List Bool) (List Bool) ⊕
        (List ℕ × ActZKStmt wordActCarriers × ActZKAux wordActCarriers) where
  toFun
    | .commit msg => .inl msg
    | .prove handles stmt aux => .inr (handles, stmt, aux)
  invFun
    | .inl msg => .commit msg
    | .inr (handles, stmt, aux) => .prove handles stmt aux
  left_inv q := by cases q <;> rfl
  right_inv s := by cases s <;> rfl

/-- Word encoding of ACT `SecretOpeningZKQuery`. -/
abbrev encActZKQuery :
    SecretOpeningZKQuery (ActComMsg (List Bool) (List Bool))
      (ActZKStmt wordActCarriers) (ActZKAux wordActCarriers) ↪ List Bool :=
  encOfEquiv actZKQueryEquiv
    (encSum encActComMsg (encProd (encList encNat) (encProd encActZKStmt encActZKAux)))

/-- Total decoder for `encActZKQuery`. -/
def actZKQueryDecoder : Decoder encActZKQuery :=
  (Decoder.sum actComMsgDecoder
    (Decoder.pair (Decoder.list Decoder.nat)
      (Decoder.pair actZKStmtDecoder actZKAuxDecoder))).map
    actZKQueryEquiv.symm actZKQueryEquiv
    actZKQueryEquiv.left_inv (fun s => by cases s <;> rfl)

/-- Framed encoding and total decoder for `ActSimToken wordActCarriers`. -/
dec_structure encActSimToken actSimTokenDecoder : ActSimToken wordActCarriers where
  cid : Decoder.nat, ctxIss : Decoder.bits, nfSec : Decoder.bits, t : Decoder.nat,
  x : Decoder.nat, isInit : Decoder.bool, c : Decoder.bits, s : Decoder.bits

attribute [fun_prop] encActSimToken_cid_polyTime encActSimToken_ctxIss_polyTime
  encActSimToken_nfSec_polyTime encActSimToken_t_polyTime encActSimToken_x_polyTime
  encActSimToken_isInit_polyTime encActSimToken_c_polyTime encActSimToken_s_polyTime
  encActSimToken_mk_polyTime

/-- Framed encoding and total decoder for `ActSimPending wordActCarriers`. -/
dec_structure encActSimPending actSimPendingDecoder : ActSimPending wordActCarriers where
  cidNext : Decoder.nat, ctxIss : Decoder.bits, nfSecNext : Decoder.bits,
  tNext : Decoder.nat, cNext : Decoder.bits

attribute [fun_prop] encActSimPending_cidNext_polyTime encActSimPending_ctxIss_polyTime
  encActSimPending_nfSecNext_polyTime encActSimPending_tNext_polyTime
  encActSimPending_cNext_polyTime encActSimPending_mk_polyTime

/-- Framed encoding of `OpenedMsg (ActComMsg (List Bool) (List Bool)) (List Bool)`. -/
enc_structure encActOpenedMsg : OpenedMsg (ActComMsg (List Bool) (List Bool)) (List Bool) where
  msg : encActComMsg, opening : encBits

attribute [fun_prop] encActOpenedMsg_msg_polyTime encActOpenedMsg_opening_polyTime
  encActOpenedMsg_mk_polyTime

/-- Framed encoding of `Commitment.BindingCollision` over `ActComMsg`. -/
enc_structure encActBindingCollision :
    Commitment.BindingCollision (ActComMsg (List Bool) (List Bool)) (List Bool) (List Bool) where
  commitment : encBits, msg₀ : encActComMsg, opening₀ : encBits,
  msg₁ : encActComMsg, opening₁ : encBits

attribute [fun_prop] encActBindingCollision_commitment_polyTime encActBindingCollision_msg₀_polyTime
  encActBindingCollision_opening₀_polyTime encActBindingCollision_msg₁_polyTime
  encActBindingCollision_opening₁_polyTime encActBindingCollision_mk_polyTime

/-- Framed encoding of `(ck, pk, vk?)` passed to `ACT-CONS` and `ACT-ChalBind` word adversaries. -/
abbrev encActKeyInput : (List Bool × List Bool × Option (List Bool)) ↪ List Bool :=
  encProd encBits (encProd encBits (encSilentOption encBits))

/-- Total decoder for `encActKeyInput`. -/
def actKeyInputDecoder : Decoder encActKeyInput :=
  Decoder.pair Decoder.bits (Decoder.pair Decoder.bits (Decoder.option Decoder.bits))

end CoreEncodings

/-! ### 2. ACT oracle query/reply codecs and word-level adversaries -/

section OracleCodecs

/-- Sum payload type for `ACT.ConsQuery wordActTypes`. -/
abbrev ActConsQuerySum : Type :=
  (ActIssueRequest (List Bool) (List Bool) × ℕ × List Bool) ⊕
  ((ActSpendRequest (List Bool) (List Bool) (List Bool) × List Bool × List Bool) ⊕
   (ℕ × ℕ))

/-- Equivalence identifying `ACT.ConsQuery wordActTypes` with `ActConsQuerySum`. -/
def actConsQueryEquiv : ACT.ConsQuery wordActTypes ≃ ActConsQuerySum where
  toFun
    | .issue req c₀ ctxIss => .inl (req, c₀, ctxIss)
    | .spend req ctxIss chal => .inr (.inl (req, ctxIss, chal))
    | .refund rid amount => .inr (.inr (rid, amount))
  invFun
    | .inl (req, c₀, ctxIss) => .issue req c₀ ctxIss
    | .inr (.inl (req, ctxIss, chal)) => .spend req ctxIss chal
    | .inr (.inr (rid, amount)) => .refund rid amount
  left_inv q := by cases q <;> rfl
  right_inv s := by rcases s with _ | _ | _ <;> rfl

/-- Sum encoding of `ActConsQuerySum`. -/
abbrev encActConsQuerySum : ActConsQuerySum ↪ List Bool :=
  encSum
    (encProd encActIssueRequest (encProd encNat encBits))
    (encSum
      (encProd encActSpendRequest (encProd encBits encBits))
      (encProd encNat encNat))

/-- Word encoding of `ACT.ConsQuery wordActTypes`. -/
abbrev encActConsQuery : ACT.ConsQuery wordActTypes ↪ List Bool :=
  encOfEquiv actConsQueryEquiv encActConsQuerySum

/-- Total decoder for `encActConsQuery`. -/
def actConsQueryDecoder : Decoder encActConsQuery :=
  (Decoder.sum
    (Decoder.pair actIssueRequestDecoder (Decoder.pair Decoder.nat Decoder.bits))
    (Decoder.sum
      (Decoder.pair actSpendRequestDecoder (Decoder.pair Decoder.bits Decoder.bits))
      (Decoder.pair Decoder.nat Decoder.nat))).map
    actConsQueryEquiv.symm actConsQueryEquiv
    actConsQueryEquiv.left_inv (fun s => by rcases s with _ | _ | _ <;> rfl)

/-- Encode a typed `ACT.consReply wordActTypes q` into a bit string for the single `Unit` port. -/
def encodeActConsReply :
    (q : ACT.ConsQuery wordActTypes) → ACT.consReply wordActTypes q → List Bool
  | .issue _ _ _, r => encSilentOption encActIssueResponse r
  | .spend _ _ _, r => encSilentOption encActSpendReply r
  | .refund _ _, r => encSilentOption encActSpendResponse r

/-- Adaptive word-level `ACT-CONS` adversary receiving `(n, encActKeyInput (ck, pk, vk?))` and
emitting encoded `ACT.ConsQuery` words on the single `Unit` oracle port. -/
abbrev WordActConsAdversary : Type :=
  ℕ → List Bool → FunctionOracleComp Unit Unit

/-- Adapt a `WordActConsAdversary` to a typed `ACT.ConsAdversary wordActTypes` at `(n, ck)` by
decoding each query word with `actConsQueryDecoder` and encoding each typed reply with
`encodeActConsReply`. -/
def WordActConsAdversary.toTyped (A : WordActConsAdversary) (n : ℕ) (ck : List Bool) :
    ACT.ConsAdversary wordActTypes :=
  fun pk vk? =>
    ProbOracleComp.simulate
      (fun req : Unit × List Bool =>
        let q := actConsQueryDecoder.decode req.2
        encodeActConsReply q <$> ProbOracleComp.query q)
      (A n (encActKeyInput (ck, pk, vk?)))

/-- Sum payload type for `ACT.ChalBindQuery wordActTypes`. -/
abbrev ActChalBindQuerySum : Type :=
  (ActIssueRequest (List Bool) (List Bool) × ℕ × List Bool) ⊕
  ((ActSpendRequest (List Bool) (List Bool) (List Bool) × List Bool × List Bool) ⊕
  ((ℕ × ℕ) ⊕
  ((ℕ × List Bool) ⊕
  ((ℕ × List Bool × ℕ) ⊕
   (ℕ × ActSpendResponse (List Bool))))))

/-- Equivalence identifying `ACT.ChalBindQuery wordActTypes` with `ActChalBindQuerySum`. -/
def actChalBindQueryEquiv : ACT.ChalBindQuery wordActTypes ≃ ActChalBindQuerySum where
  toFun
    | .issue req c₀ ctxIss => .inl (req, c₀, ctxIss)
    | .spend req ctxIss chal => .inr (.inl (req, ctxIss, chal))
    | .refund rid amount => .inr (.inr (.inl (rid, amount)))
    | .clientIssue c₀ ctxIss => .inr (.inr (.inr (.inl (c₀, ctxIss))))
    | .clientSpend tid chal debit => .inr (.inr (.inr (.inr (.inl (tid, chal, debit)))))
    | .clientFinalize psid resp => .inr (.inr (.inr (.inr (.inr (psid, resp)))))
  invFun
    | .inl (req, c₀, ctxIss) => .issue req c₀ ctxIss
    | .inr (.inl (req, ctxIss, chal)) => .spend req ctxIss chal
    | .inr (.inr (.inl (rid, amount))) => .refund rid amount
    | .inr (.inr (.inr (.inl (c₀, ctxIss)))) => .clientIssue c₀ ctxIss
    | .inr (.inr (.inr (.inr (.inl (tid, chal, debit))))) => .clientSpend tid chal debit
    | .inr (.inr (.inr (.inr (.inr (psid, resp))))) => .clientFinalize psid resp
  left_inv q := by cases q <;> rfl
  right_inv s := by rcases s with _ | _ | _ | _ | _ | _ <;> rfl

/-- Sum encoding of `ActChalBindQuerySum`. -/
abbrev encActChalBindQuerySum : ActChalBindQuerySum ↪ List Bool :=
  encSum
    (encProd encActIssueRequest (encProd encNat encBits))
    (encSum
      (encProd encActSpendRequest (encProd encBits encBits))
      (encSum
        (encProd encNat encNat)
        (encSum
          (encProd encNat encBits)
          (encSum
            (encProd encNat (encProd encBits encNat))
            (encProd encNat encActSpendResponse)))))

/-- Word encoding of `ACT.ChalBindQuery wordActTypes`. -/
abbrev encActChalBindQuery : ACT.ChalBindQuery wordActTypes ↪ List Bool :=
  encOfEquiv actChalBindQueryEquiv encActChalBindQuerySum

/-- Unfolding equation for `encActChalBindQuery`. -/
theorem encActChalBindQuery_apply (q : ACT.ChalBindQuery wordActTypes) :
    encActChalBindQuery q = encActChalBindQuerySum (actChalBindQueryEquiv q) := rfl

/-- Total decoder for `encActChalBindQuery`. -/
def actChalBindQueryDecoder : Decoder encActChalBindQuery :=
  (Decoder.sum
    (Decoder.pair actIssueRequestDecoder (Decoder.pair Decoder.nat Decoder.bits))
    (Decoder.sum
      (Decoder.pair actSpendRequestDecoder (Decoder.pair Decoder.bits Decoder.bits))
      (Decoder.sum
        (Decoder.pair Decoder.nat Decoder.nat)
        (Decoder.sum
          (Decoder.pair Decoder.nat Decoder.bits)
          (Decoder.sum
            (Decoder.pair Decoder.nat (Decoder.pair Decoder.bits Decoder.nat))
            (Decoder.pair Decoder.nat actSpendResponseDecoder)))))).map
    actChalBindQueryEquiv.symm actChalBindQueryEquiv
    actChalBindQueryEquiv.left_inv (fun s => by rcases s with _ | _ | _ | _ | _ | _ <;> rfl)

/-- Encode a typed `ACT.chalBindReply wordActTypes q` into a bit string. -/
def encodeActChalBindReply :
    (q : ACT.ChalBindQuery wordActTypes) → ACT.chalBindReply wordActTypes q → List Bool
  | .issue _ _ _, r => encSilentOption encActIssueResponse r
  | .spend _ _ _, r => encSilentOption encActSpendReply r
  | .refund _ _, r => encSilentOption encActSpendResponse r
  | .clientIssue _ _, r => encSilentOption encActClientIssueReply r
  | .clientSpend _ _ _, r => encSilentOption (encProd encNat encActSpendRequest) r
  | .clientFinalize _ _, r => encSilentOption encNat r

/-- Adaptive word-level `ACT-ChalBind` adversary receiving `(n, encActKeyInput (ck, pk, vk?))`,
querying encoded `ACT.ChalBindQuery` words, and returning `ACT.ChalBindOutput wordActTypes`. -/
abbrev WordActChalBindAdversary : Type :=
  ℕ → List Bool → FunctionOracleComp Unit (ACT.ChalBindOutput wordActTypes)

/-- Adapt a `WordActChalBindAdversary` to a typed `ACT.ChalBindAdversary wordActTypes` at `(n, ck)`.
-/
def WordActChalBindAdversary.toTyped (A : WordActChalBindAdversary) (n : ℕ) (ck : List Bool) :
    ACT.ChalBindAdversary wordActTypes :=
  fun pk vk? =>
    ProbOracleComp.simulate
      (fun req : Unit × List Bool =>
        let q := actChalBindQueryDecoder.decode req.2
        encodeActChalBindReply q <$> ProbOracleComp.query q)
      (A n (encActKeyInput (ck, pk, vk?)))

/-- Sum payload type for `ACT.UnlinkQuery wordActTypes`. -/
abbrev ActUnlinkQuerySum : Type :=
  (List Bool × ℕ × List Bool) ⊕
  ((ℕ × ActIssueResponse (List Bool)) ⊕
  ((ℕ × List Bool × ℕ) ⊕
  ((ℕ × ActSpendResponse (List Bool)) ⊕
  ((ℕ × ℕ) ⊕
  ((ℕ × ACT.PairSlot × List Bool × ℕ) ⊕
   (ℕ × ACT.PairSlot × ActSpendResponse (List Bool)))))))

/-- Equivalence identifying `ACT.UnlinkQuery wordActTypes` with `ActUnlinkQuerySum`. -/
def actUnlinkQueryEquiv : ACT.UnlinkQuery wordActTypes ≃ ActUnlinkQuerySum where
  toFun
    | .issueStart pk c₀ ctxIss => .inl (pk, c₀, ctxIss)
    | .issueFinish iid resp => .inr (.inl (iid, resp))
    | .spend tid chal debit => .inr (.inr (.inl (tid, chal, debit)))
    | .finalizeSpend psid resp => .inr (.inr (.inr (.inl (psid, resp))))
    | .pair tid0 tid1 => .inr (.inr (.inr (.inr (.inl (tid0, tid1)))))
    | .pairSpend pid slot chal debit =>
        .inr (.inr (.inr (.inr (.inr (.inl (pid, slot, chal, debit))))))
    | .pairFinalize pid slot resp => .inr (.inr (.inr (.inr (.inr (.inr (pid, slot, resp))))))
  invFun
    | .inl (pk, c₀, ctxIss) => .issueStart pk c₀ ctxIss
    | .inr (.inl (iid, resp)) => .issueFinish iid resp
    | .inr (.inr (.inl (tid, chal, debit))) => .spend tid chal debit
    | .inr (.inr (.inr (.inl (psid, resp)))) => .finalizeSpend psid resp
    | .inr (.inr (.inr (.inr (.inl (tid0, tid1))))) => .pair tid0 tid1
    | .inr (.inr (.inr (.inr (.inr (.inl (pid, slot, chal, debit)))))) =>
        .pairSpend pid slot chal debit
    | .inr (.inr (.inr (.inr (.inr (.inr (pid, slot, resp)))))) =>
        .pairFinalize pid slot resp
  left_inv q := by cases q <;> rfl
  right_inv s := by rcases s with _ | _ | _ | _ | _ | _ | _ <;> rfl

/-- Sum encoding of `ActUnlinkQuerySum`. -/
abbrev encActUnlinkQuerySum : ActUnlinkQuerySum ↪ List Bool :=
  encSum
    (encProd encBits (encProd encNat encBits))
    (encSum
      (encProd encNat encActIssueResponse)
      (encSum
        (encProd encNat (encProd encBits encNat))
        (encSum
          (encProd encNat encActSpendResponse)
          (encSum
            (encProd encNat encNat)
            (encSum
              (encProd encNat (encProd encPairSlot (encProd encBits encNat)))
              (encProd encNat (encProd encPairSlot encActSpendResponse)))))))

/-- Word encoding of `ACT.UnlinkQuery wordActTypes`. -/
abbrev encActUnlinkQuery : ACT.UnlinkQuery wordActTypes ↪ List Bool :=
  encOfEquiv actUnlinkQueryEquiv encActUnlinkQuerySum

/-- Total decoder for `encActUnlinkQuery`. -/
def actUnlinkQueryDecoder : Decoder encActUnlinkQuery :=
  (Decoder.sum
    (Decoder.pair Decoder.bits (Decoder.pair Decoder.nat Decoder.bits))
    (Decoder.sum
      (Decoder.pair Decoder.nat actIssueResponseDecoder)
      (Decoder.sum
        (Decoder.pair Decoder.nat (Decoder.pair Decoder.bits Decoder.nat))
        (Decoder.sum
          (Decoder.pair Decoder.nat actSpendResponseDecoder)
          (Decoder.sum
            (Decoder.pair Decoder.nat Decoder.nat)
            (Decoder.sum
              (Decoder.pair Decoder.nat (Decoder.pair pairSlotDecoder
                (Decoder.pair Decoder.bits Decoder.nat)))
              (Decoder.pair Decoder.nat (Decoder.pair pairSlotDecoder
                actSpendResponseDecoder)))))))).map
    actUnlinkQueryEquiv.symm actUnlinkQueryEquiv
    actUnlinkQueryEquiv.left_inv (fun s => by rcases s with _ | _ | _ | _ | _ | _ | _ <;> rfl)

/-- Encode a typed `ACT.unlinkReply wordActTypes q` into a bit string. -/
def encodeActUnlinkReply :
    (q : ACT.UnlinkQuery wordActTypes) → ACT.unlinkReply wordActTypes q → List Bool
  | .issueStart _ _ _, r => encSilentOption (encProd encNat encActIssueRequest) r
  | .issueFinish _ _, r => encSilentOption encNat r
  | .spend _ _ _, r => encSilentOption (encProd encNat encActSpendRequest) r
  | .finalizeSpend _ _, r => encSilentOption encNat r
  | .pair _ _, r => encSilentOption encNat r
  | .pairSpend _ _ _ _, r => encSilentOption encActSpendRequest r
  | .pairFinalize _ _ _, r => encBool r

/-- Adaptive word-level `ACT-UNLINK` adversary receiving `(n, ck)`, querying encoded
`ACT.UnlinkQuery` words, and returning a challenge-bit guess `Bool`. -/
abbrev WordActUnlinkAdversary : Type :=
  ℕ → List Bool → FunctionOracleComp Unit Bool

/-- Adapt a `WordActUnlinkAdversary` to a typed `ACT.UnlinkAdversary wordActTypes` at `(n, ck)`. -/
def WordActUnlinkAdversary.toTyped (A : WordActUnlinkAdversary) (n : ℕ) (ck : List Bool) :
    ACT.UnlinkAdversary wordActTypes :=
  ProbOracleComp.simulate
    (fun req : Unit × List Bool =>
      let q := actUnlinkQueryDecoder.decode req.2
      encodeActUnlinkReply q <$> ProbOracleComp.query q)
    (A n ck)

/-- Encode a typed `ActZKSpec wordActCarriers q` reply into a bit string. -/
def encodeActZKReply :
    (q : SecretOpeningZKQuery (ActComMsg (List Bool) (List Bool))
      (ActZKStmt wordActCarriers) (ActZKAux wordActCarriers)) →
    ActZKSpec wordActCarriers q → List Bool
  | .commit _, r => encProd encNat encBits r
  | .prove _ _ _, r => encSilentOption encActZKProof r

/-- Adaptive word-level ACT `SecretOpeningZK` distinguisher receiving `(n, ck)`, querying encoded
`SecretOpeningZKQuery` words, and returning `Bool`. -/
abbrev WordActZKDistinguisher : Type :=
  ℕ → List Bool → FunctionOracleComp Unit Bool

/-- Adapt a `WordActZKDistinguisher` to a typed `ActZKSpec wordActCarriers` distinguisher at
`(n, ck)`. -/
def WordActZKDistinguisher.toTyped (D : WordActZKDistinguisher) (n : ℕ) (ck : List Bool) :
    ProbOracleComp (ActZKSpec wordActCarriers) Bool :=
  ProbOracleComp.simulate
    (fun req : Unit × List Bool =>
      let q := actZKQueryDecoder.decode req.2
      encodeActZKReply q <$> ProbOracleComp.query q)
    (D n ck)

end OracleCodecs

/-! ### 3. Word-level protocol interfaces and `WordActConfig` -/

section WordConfig

/-- Typed `BlindCom` over `ActComMsg` obtained from a `WordOpeningCommitment` at `(n, ck)` by
encoding messages via `encActComMsg` and delegating to `blindComOfWord`. -/
def actBlindComOfWord (Com : WordOpeningCommitment) (n : ℕ) (ck : List Bool) :
    BlindCom (ActComMsg (List Bool) (List Bool)) (List Bool) (List Bool) where
  openSample := Com.openSample n
  eval m r := (blindComOfWord Com n ck).eval (encActComMsg m) r

/-- Deterministic polynomial-time straight-line witness extractor taking `(n, ck, stmt, pf)` and
returning `Option Wit`. -/
structure WordExtractor {Stmt Wit : Type} (encStmt : Stmt ↪ List Bool) (encWit : Wit ↪ List Bool)
    where
  /-- Deterministic extraction function at security parameter `n` and commitment key `ck`. -/
  extract : ℕ → List Bool → Stmt → List Bool → Option Wit
  /-- Extraction is computable in plain polynomial time. -/
  extract_polyTime : ComputableInPolyTime
    (fun p : ℕ × List Bool × Stmt × List Bool => extract p.1 p.2.1 p.2.2.1 p.2.2.2)
    (encProd encUnary (encProd encBits (encProd encStmt encBits)))
    (encSilentOption encWit)

namespace WordExtractor

attribute [program_certificate] extract_polyTime

/-- Curried composition certificate for `WordExtractor.extract`. -/
@[program_certificate, fun_prop]
theorem computableInPolyTime_extract_comp {Stmt Wit : Type}
    {encStmt : Stmt ↪ List Bool} {encWit : Wit ↪ List Bool}
    (E : WordExtractor encStmt encWit) {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {ck : γ → List Bool} {stmt : γ → Stmt} {pf : γ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hck : ComputableInPolyTime ck encIn encBits)
    (hstmt : ComputableInPolyTime stmt encIn encStmt)
    (hpf : ComputableInPolyTime pf encIn encBits) :
    ComputableInPolyTime (fun a => E.extract (n a) (ck a) (stmt a) (pf a))
      encIn (encSilentOption encWit) :=
  E.extract_polyTime.comp (hn.prod (hck.prod (hstmt.prod hpf)))

end WordExtractor

/-- Polynomial-time straight-line spend witness extractor for `wordActCarriers`. -/
abbrev WordActSpendExtractor : Type :=
  WordExtractor encActSpendStmt encActSpendWit

/-- Polynomial-time straight-line issuance witness extractor for `wordActCarriers`. -/
abbrev WordActIssueExtractor : Type :=
  WordExtractor encActIssueStmt encActIssueWit

/-- Word-level Commit-and-Prove ACT configuration bundling uniform strict-PPT commitment,
signature, nullifier-seed, issuance/spend presentation systems, and polynomial-time credit bound,
nullifier derivation, and tag evaluation. -/
structure WordActConfig where
  /-- Maximum representable single-field credit value `C_max(n)` (binary-encoded). -/
  maxCredit : ℕ → ℕ
  /-- Sampler for fresh secret nullifier seeds at security parameter `n`. -/
  nfSecretGen : ℕ → ProbComp (List Bool)
  /-- Deterministic nullifier derivation `(n, nfSec) ↦ nf`. -/
  deriveNf : ℕ → List Bool → List Bool
  /-- `true` for proof-free tagged issuance; `false` for proof-bearing issuance. -/
  proofFreeIssue : Bool := true
  /-- Word-level opening commitment scheme (`keyGen := fun _ => pure []` when keyless). -/
  com : WordOpeningCommitment
  /-- Deterministic tag map `(n, ck, c, attr) ↦ target`. -/
  tag : ℕ → List Bool → List Bool → ActTagAttr (List Bool) → List Bool
  /-- Word-level issuer signature scheme on arbitrary bit-string targets. -/
  sig : WordSignatureScheme
  /-- Word-level issuance presentation system. -/
  issueSys : WordPresentationSystem
  /-- Word-level spend presentation system. -/
  spendSys : WordPresentationSystem
  /-- `maxCredit` is binary polynomial-time computable in unary `n`. -/
  maxCredit_polyTime : ComputableInPolyTime maxCredit encUnary encNat
  /-- `nfSecretGen` is uniform strict PPT in unary `n`. -/
  nfSecretGen_ppt : IsPPTOn encUnary encBits nfSecretGen
  /-- `deriveNf` is computable in plain polynomial time. -/
  deriveNf_polyTime : ComputableInPolyTime (fun p : ℕ × List Bool => deriveNf p.1 p.2)
    (encProd encUnary encBits) encBits
  /-- `tag` is computable in plain polynomial time. -/
  tag_polyTime : ComputableInPolyTime
    (fun p : ℕ × List Bool × List Bool × ActTagAttr (List Bool) => tag p.1 p.2.1 p.2.2.1 p.2.2.2)
    (encProd encUnary (encProd encBits (encProd encBits encActTagAttr))) encBits

namespace WordActConfig

attribute [program_certificate] maxCredit_polyTime nfSecretGen_ppt deriveNf_polyTime tag_polyTime

/-- Curried composition certificate for `WordActConfig.maxCredit`. -/
@[program_certificate, fun_prop]
theorem computableInPolyTime_maxCredit_comp (cfg : WordActConfig)
    {γ : Type} {encIn : γ ↪ List Bool} {n : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) :
    ComputableInPolyTime (fun a => cfg.maxCredit (n a)) encIn encNat :=
  cfg.maxCredit_polyTime.comp hn

/-- Curried composition certificate for `WordActConfig.nfSecretGen`. -/
@[program_certificate, fun_prop]
theorem isPPTOn_nfSecretGen_comp (cfg : WordActConfig)
    {γ : Type} {encIn : γ ↪ List Bool} {n : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) :
    IsPPTOn encIn encBits (fun a => cfg.nfSecretGen (n a)) :=
  cfg.nfSecretGen_ppt.preprocess hn

/-- Curried composition certificate for `WordActConfig.deriveNf`. -/
@[program_certificate, fun_prop]
theorem computableInPolyTime_deriveNf_comp (cfg : WordActConfig)
    {γ : Type} {encIn : γ ↪ List Bool} {n : γ → ℕ} {nfSec : γ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hnf : ComputableInPolyTime nfSec encIn encBits) :
    ComputableInPolyTime (fun a => cfg.deriveNf (n a) (nfSec a)) encIn encBits :=
  cfg.deriveNf_polyTime.comp (hn.prod hnf)

/-- Curried composition certificate for `WordActConfig.tag`. -/
@[program_certificate, fun_prop]
theorem computableInPolyTime_tag_comp (cfg : WordActConfig)
    {γ : Type} {encIn : γ ↪ List Bool} {n : γ → ℕ} {ck c : γ → List Bool}
    {attr : γ → ActTagAttr (List Bool)}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hck : ComputableInPolyTime ck encIn encBits)
    (hc : ComputableInPolyTime c encIn encBits)
    (hattr : ComputableInPolyTime attr encIn encActTagAttr) :
    ComputableInPolyTime (fun a => cfg.tag (n a) (ck a) (c a) (attr a)) encIn encBits :=
  cfg.tag_polyTime.comp (hn.prod (hck.prod (hc.prod hattr)))

/-- Typed `ActConfig wordActCarriers` slice of `cfg` at security parameter `n` and commitment key
`ck`. -/
def toTyped (cfg : WordActConfig) (n : ℕ) (ck : List Bool) : ActConfig wordActCarriers where
  maxCredit := cfg.maxCredit n
  nfSecretGen := cfg.nfSecretGen n
  deriveNf := cfg.deriveNf n
  proofFreeIssue := cfg.proofFreeIssue
  mint :=
    { com := actBlindComOfWord cfg.com n ck
      tag := cfg.tag n ck
      sig := cfg.sig.toScheme n
      issueProof :=
        { rel := ActIssueRel (C := wordActCarriers) (cfg.maxCredit n) cfg.proofFreeIssue
            (actBlindComOfWord cfg.com n ck)
          prove := fun stmt wit =>
            cfg.issueSys.prove n ck (encActIssueStmt stmt) (encActIssueWit wit)
          verify := fun stmt pf =>
            cfg.issueSys.verify n ck (encActIssueStmt stmt) pf
          simProve := fun stmt =>
            cfg.issueSys.simulate n ck (encActIssueStmt stmt) } }
  spendSys :=
    { rel := ActSpendRel (C := wordActCarriers) (cfg.maxCredit n) cfg.proofFreeIssue
        (cfg.deriveNf n) (actBlindComOfWord cfg.com n ck) (cfg.tag n ck) (cfg.sig.toScheme n)
      prove := fun stmt wit =>
        cfg.spendSys.prove n ck (encActSpendStmt stmt) (encActSpendWit wit)
      verify := fun stmt pf =>
        cfg.spendSys.verify n ck (encActSpendStmt stmt) pf
      simProve := fun stmt =>
        cfg.spendSys.simulate n ck (encActSpendStmt stmt) }
  spendRel_iff := fun _ _ => Iff.rfl
  issueRel_iff := fun _ _ => Iff.rfl

end WordActConfig

end WordConfig

/-! ### 4. Shared polynomial-time combinators and ACT predicate certificates -/

section PolyTimeHelpers

private theorem findSome?_eq_head?_flatMap {α β : Type} (f : α → Option β) (xs : List α) :
    xs.findSome? f = (xs.flatMap fun a => match f a with | none => [] | some b => [b]).head? := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.findSome?_cons, List.flatMap_cons, ih]
    cases f a <;> simp

/-- `List.findSome?` with captured input is computable in plain polynomial time. -/
theorem computableInPolyTime_findSome?WithInput {γ α β : Type}
    {encIn : γ ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {list : γ → List α} {f : γ → α → Option β}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hf : ComputableInPolyTime (fun p : γ × α => f p.1 p.2)
      (encProd encIn encA) (encSilentOption encB)) :
    ComputableInPolyTime (fun x => (list x).findSome? (f x)) encIn (encSilentOption encB) := by
  have hhead : ComputableInPolyTime
      (fun x => ((list x).flatMap fun a => match f x a with | none => [] | some b => [b]).head?)
      encIn (encSilentOption encB) :=
    ComputableInPolyTime.listHead?WithInput
      (ComputableInPolyTime.flatMapWithInput hlist (by realize_ppt))
  exact hhead.of_enc_eq fun x =>
    congrArg (encSilentOption encB) (findSome?_eq_head?_flatMap (f x) (list x))

private theorem findBindingCollision_eq_findSome?_range {Msg Com Opening : Type}
    [DecidableEq Msg] [DecidableEq Com]
    (eval : Msg → Opening → Com) (xs : List (OpenedMsg Msg Opening)) :
    findBindingCollision eval xs =
      (List.range xs.length).findSome? fun i =>
        match xs[i]? with
        | none => none
        | some x =>
          let cx := eval x.msg x.opening
          ((xs.drop (i + 1)).find? fun y =>
              decide (x.msg ≠ y.msg ∧ eval y.msg y.opening = cx)).map
            fun y => ⟨cx, x.msg, x.opening, y.msg, y.opening⟩ := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.findSome?_cons]
    simp only [List.getElem?_cons_zero, List.drop_succ_cons, List.drop_zero, findBindingCollision]
    cases hfind : xs.find? fun y =>
        decide (a.msg ≠ y.msg ∧ eval y.msg y.opening = eval a.msg a.opening) with
    | some y => rfl
    | none =>
      simp only [Option.map_none]
      rw [ih, List.findSome?_map]
      congr 1

/-- `findBindingCollision` over `actBlindComOfWord Com n ck` is computable in plain polynomial time.
-/
theorem computableInPolyTime_findActBindingCollision (Com : WordOpeningCommitment) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List (OpenedMsg (ActComMsg (List Bool) (List Bool)) (List Bool)) =>
        findBindingCollision (actBlindComOfWord Com p.1 p.2.1).eval p.2.2)
      (encProd encUnary (encProd encBits (encList encActOpenedMsg)))
      (encSilentOption encActBindingCollision) := by
  let encP := encProd encUnary (encProd encBits (encList encActOpenedMsg))
  have hrange : ComputableInPolyTime
      (fun p : ℕ × List Bool × List (OpenedMsg (ActComMsg (List Bool) (List Bool)) (List Bool)) =>
        List.range p.2.2.length) encP (encList encUnary) :=
    ComputableInPolyTime.unary_range'
      ((ComputableInPolyTime.length_list encActOpenedMsg).comp (by fun_prop))
  let stepFn (p : ℕ × List Bool ×
        List (OpenedMsg (ActComMsg (List Bool) (List Bool)) (List Bool))) (i : ℕ) :
      Option (Commitment.BindingCollision
        (ActComMsg (List Bool) (List Bool)) (List Bool) (List Bool)) :=
    match p.2.2[i]? with
    | none => none
    | some x =>
      let cx := Com.eval p.1 p.2.1 (encActComMsg x.msg) x.opening
      ((p.2.2.drop (i + 1)).find? fun y =>
          decide (x.msg ≠ y.msg ∧
            Com.eval p.1 p.2.1 (encActComMsg y.msg) y.opening = cx)).map
        fun y => ⟨cx, x.msg, x.opening, y.msg, y.opening⟩
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × List Bool ×
          List (OpenedMsg (ActComMsg (List Bool) (List Bool)) (List Bool))) × ℕ =>
        stepFn q.1 q.2)
      (encProd encP encUnary) (encSilentOption encActBindingCollision) := by
    let encQ := encProd encP encUnary
    have hget : ComputableInPolyTime
        (fun q : (ℕ × List Bool ×
            List (OpenedMsg (ActComMsg (List Bool) (List Bool)) (List Bool))) × ℕ =>
          q.1.2.2[q.2]?) encQ (encSilentOption encActOpenedMsg) :=
      ComputableInPolyTime.getElem? (by fun_prop) (by fun_prop)
    have hbody : ComputableInPolyTime
        (fun qx : ((ℕ × List Bool ×
            List (OpenedMsg (ActComMsg (List Bool) (List Bool)) (List Bool))) × ℕ) ×
            OpenedMsg (ActComMsg (List Bool) (List Bool)) (List Bool) =>
          let cx := Com.eval qx.1.1.1 qx.1.1.2.1 (encActComMsg qx.2.msg) qx.2.opening
          ((qx.1.1.2.2.drop (qx.1.2 + 1)).find? fun y =>
              decide (qx.2.msg ≠ y.msg ∧
                Com.eval qx.1.1.1 qx.1.1.2.1 (encActComMsg y.msg) y.opening = cx)).map
            fun y => (⟨cx, qx.2.msg, qx.2.opening, y.msg, y.opening⟩ :
              Commitment.BindingCollision
                (ActComMsg (List Bool) (List Bool)) (List Bool) (List Bool)))
        (encProd encQ encActOpenedMsg) (encSilentOption encActBindingCollision) := by
      have hdrop : ComputableInPolyTime
          (fun qx : ((ℕ × List Bool ×
              List (OpenedMsg (ActComMsg (List Bool) (List Bool)) (List Bool))) × ℕ) ×
              OpenedMsg (ActComMsg (List Bool) (List Bool)) (List Bool) =>
            qx.1.1.2.2.drop (qx.1.2 + 1))
          (encProd encQ encActOpenedMsg) (encList encActOpenedMsg) :=
        ComputableInPolyTime.listDropWithInput (by fun_prop)
          (ComputableInPolyTime.unary_add' (by fun_prop) (ComputableInPolyTime.const 1))
      have hfind : ComputableInPolyTime
          (fun qx : ((ℕ × List Bool ×
              List (OpenedMsg (ActComMsg (List Bool) (List Bool)) (List Bool))) × ℕ) ×
              OpenedMsg (ActComMsg (List Bool) (List Bool)) (List Bool) =>
            (qx.1.1.2.2.drop (qx.1.2 + 1)).find? fun y =>
              decide (qx.2.msg ≠ y.msg ∧
                Com.eval qx.1.1.1 qx.1.1.2.1 (encActComMsg y.msg) y.opening =
                  Com.eval qx.1.1.1 qx.1.1.2.1 (encActComMsg qx.2.msg) qx.2.opening))
          (encProd encQ encActOpenedMsg) (encSilentOption encActOpenedMsg) :=
        ComputableInPolyTime.findWithInput hdrop (by realize_ppt)
      exact ComputableInPolyTime.optionMapWithInput hfind (by realize_ppt)
    exact (ComputableInPolyTime.optionElimWithInput hget
      (ComputableInPolyTime.const none) hbody).of_enc_eq fun q => by
        dsimp only [stepFn]
        cases q.1.2.2[q.2]? <;> rfl
  exact (computableInPolyTime_findSome?WithInput hrange hstep).of_enc_eq fun p =>
    congrArg (encSilentOption encActBindingCollision) (by
      rw [findBindingCollision_eq_findSome?_range]
      congr 1
      funext i
      dsimp only [stepFn]
      cases p.2.2[i]? with
      | none => rfl
      | some x =>
        dsimp only [actBlindComOfWord, blindComOfWord]
        rfl)

/-- `actValidInitCredit (cfg.toTyped n ck) c₀` is computable in plain polynomial time. -/
@[fun_prop, program_certificate]
theorem computableInPolyTime_actValidInitCredit (cfg : WordActConfig) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × ℕ => actValidInitCredit (cfg.toTyped p.1 p.2.1) p.2.2)
      (encProd encUnary (encProd encBits encNat)) encBool := by
  realize_ppt [actValidInitCredit, WordActConfig.toTyped]

/-- `actIssueAttr cfg.proofFreeIssue c₀ ctxIss` is computable in plain polynomial time. -/
@[fun_prop, program_certificate]
theorem computableInPolyTime_actIssueAttr (proofFreeIssue : Bool) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool => actIssueAttr proofFreeIssue p.1 p.2)
      (encProd encNat encBits) encActTagAttr := by
  realize_ppt [actIssueAttr]

/-- `checkActSpendRel` at `cfg.toTyped n ck` is computable in plain polynomial time. -/
@[fun_prop, program_certificate]
theorem computableInPolyTime_checkActSpendRel (cfg : WordActConfig) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool ×
          ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) ×
          ActSpendWit (List Bool) (List Bool) (List Bool) (List Bool) =>
        checkActSpendRel (C := wordActCarriers) (cfg.maxCredit p.1) cfg.proofFreeIssue
          (cfg.deriveNf p.1) (actBlindComOfWord cfg.com p.1 p.2.1)
          (cfg.tag p.1 p.2.1) (cfg.sig.toScheme p.1) p.2.2.1 p.2.2.2)
      (encProd encUnary (encProd encBits (encProd encActSpendStmt encActSpendWit))) encBool := by
  realize_ppt [checkActSpendRel, actBlindComOfWord, blindComOfWord, WordSignatureScheme.toScheme]

/-- `actTagDistinctFull` is computable in plain polynomial time on `encActTagPair`. -/
@[fun_prop, program_certificate]
theorem computableInPolyTime_actTagDistinctFull :
    ComputableInPolyTime
      (fun p : ActTagPair (List Bool) (List Bool) × ActTagPair (List Bool) (List Bool) =>
        actTagDistinctFull (C := wordActCarriers) p.1 p.2)
      (encProd encActTagPair encActTagPair) encBool := by
  realize_ppt [actTagDistinctFull]

/-- `actTagDistinctComDelta` is computable in plain polynomial time on `encActTagPair`. -/
@[fun_prop, program_certificate]
theorem computableInPolyTime_actTagDistinctComDelta :
    ComputableInPolyTime
      (fun p : ActTagPair (List Bool) (List Bool) × ActTagPair (List Bool) (List Bool) =>
        actTagDistinctComDelta (C := wordActCarriers) p.1 p.2)
      (encProd encActTagPair encActTagPair) encBool := by
  realize_ppt [actTagDistinctComDelta]

/-- `actTagDistinctCom` is computable in plain polynomial time on `encActTagPair`. -/
@[fun_prop, program_certificate]
theorem computableInPolyTime_actTagDistinctCom :
    ComputableInPolyTime
      (fun p : ActTagPair (List Bool) (List Bool) × ActTagPair (List Bool) (List Bool) =>
        actTagDistinctCom (C := wordActCarriers) p.1 p.2)
      (encProd encActTagPair encActTagPair) encBool := by
  realize_ppt [actTagDistinctCom]

end PolyTimeHelpers

/-! ### 5. Shared word-level security game wrappers and tag hash adapters -/

section WordGames

/-- Four-argument word hash adapter for `cfg.tag` on decoded `ActTagPair` inputs, indexed by
public parameter `(n, ck) ← cfg.com.keyDist n`. -/
def actTagFullHash (cfg : WordActConfig) (d : ℕ × List Bool) (w : List Bool) : List Bool :=
  let p := actTagPairDecoder.decode w
  cfg.tag d.1 d.2 p.c p.attr

/-- Domain validity predicate for `actTagFullHash`: `w` is a canonical `encActTagPair` encoding
whose credit delta satisfies `delta ≤ cfg.maxCredit n`. -/
def actTagFullValid (cfg : WordActConfig) (n : ℕ) (_ : ℕ × List Bool) (w : List Bool) : Bool :=
  let p := actTagPairDecoder.decode w
  (encActTagPair p == w) && decide (p.attr.delta ≤ cfg.maxCredit n)

/-- Two-argument `(c, delta)` word hash adapter for proof-bearing `cfg.tag` (evaluating at
`isInit = false` and `ctxIss = []`), indexed by `(n, ck) ← cfg.com.keyDist n`. -/
def actTagComDeltaHash (cfg : WordActConfig) (d : ℕ × List Bool) (w : List Bool) : List Bool :=
  let cd := actTagComDeltaDecoder.decode w
  cfg.tag d.1 d.2 cd.1 ⟨false, cd.2, []⟩

/-- Domain validity predicate for `actTagComDeltaHash`: `w` is a canonical `encActTagComDelta`
encoding with `delta ≤ cfg.maxCredit n`. -/
def actTagComDeltaValid (cfg : WordActConfig) (n : ℕ) (_ : ℕ × List Bool) (w : List Bool) : Bool :=
  let cd := actTagComDeltaDecoder.decode w
  (encActTagComDelta cd == w) && decide (cd.2 ≤ cfg.maxCredit n)

/-- Word-level multi-proof straight-line extraction-failure game averaged over `ck ← keyGen n`. -/
noncomputable def multiExtractFailWordGame {Stmt Wit : Type}
    (keyGen : ℕ → ProbComp (List Bool))
    (sys : ℕ → List Bool → PresentationSystem Stmt Wit (List Bool))
    (extract : ℕ → List Bool → Stmt → List Bool → Option Wit)
    (B : ℕ → List Bool → ProbComp (List (Stmt × List Bool))) (n : ℕ) : Game :=
  (ProbComp.eval (keyGen n)).bind fun ck =>
    ProbComp.eval (multiExtractFailExperiment (sys n ck) (extract n ck) (B n ck))

/-- Word-level fresh-statement simulation-extractability failure game averaged over `ck ← keyGen n`,
running an oracle-PPT adversary against `(sys n ck).simProve`. -/
noncomputable def simExtractFailWordGame {Stmt Wit : Type} [DecidableEq Stmt]
    {encStmt : Stmt ↪ List Bool} (decStmt : Decoder encStmt)
    (keyGen : ℕ → ProbComp (List Bool))
    (sys : ℕ → List Bool → PresentationSystem Stmt Wit (List Bool))
    (extract : ℕ → List Bool → Stmt → List Bool → Option Wit)
    (B : ℕ → List Bool → FunctionOracleComp Unit (Option (Stmt × List Bool))) (n : ℕ) : Game :=
  (ProbComp.eval (keyGen n)).bind fun ck =>
    ProbComp.eval (simExtractFailExperiment (sys n ck) (extract n ck)
      (ProbOracleComp.simulate
        (fun req : Unit × List Bool => ProbOracleComp.query (decStmt.decode req.2))
        (B n ck)))

/-- Word-level ACT `SecretOpeningZK` game averaged over `ck ← cfg.com.keyGen n` for world
`useSim : Bool`. -/
noncomputable def actZKWordGame (cfg : WordActConfig)
    (D : WordActZKDistinguisher) (useSim : Bool) (n : ℕ) : Game :=
  (ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
    ProbComp.eval (secretOpeningZKExperiment (cfg.toTyped n ck).mint.com
      (actCombinedSys (cfg.toTyped n ck)) actMkWit (D.toTyped n ck) useSim)

/-- Word-level `ACT-CONS` credit-conservation experiment at security parameter `n`: samples
`ck ← cfg.com.keyGen n` and runs `ACT.consExperiment (commitProveACT (cfg.toTyped n ck))` against
`A.toTyped n ck`. -/
def actConsWordGame (cfg : WordActConfig) (mode : ACT.VerifiabilityMode)
    (A : WordActConsAdversary) (n : ℕ) : ProbComp Bool := do
  let ck ← cfg.com.keyGen n
  ACT.consExperiment (commitProveACT (cfg.toTyped n ck)) mode (A.toTyped n ck)

/-- Word-level `ACT-ChalBind` spend challenge-binding experiment at security parameter `n`. -/
def actChalBindWordGame (cfg : WordActConfig) (mode : ACT.VerifiabilityMode)
    (A : WordActChalBindAdversary) (n : ℕ) : ProbComp Bool := do
  let ck ← cfg.com.keyGen n
  ACT.chalBindExperiment (commitProveACT (cfg.toTyped n ck)) mode (A.toTyped n ck)

/-- Word-level `ACT-UNLINK` unlinkability experiment at security parameter `n` and bit `b`. -/
def actUnlinkWordGame (cfg : WordActConfig)
    (A : WordActUnlinkAdversary) (b : Bool) (n : ℕ) : ProbComp Bool := do
  let ck ← cfg.com.keyGen n
  ACT.unlinkExperiment (commitProveACT (cfg.toTyped n ck)) (A.toTyped n ck) b

end WordGames

end Cslib.Crypto.AnonymousToken.MintPresent
