/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.ROBridgePolyTime.Core
public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Computational.Signature.Bridge
public import CslibFrontier.Crypto.Protocols.AnonymousToken.PolyTime
-- `import all`: unfolds private/unexposed handlers and word helpers from `Core`, `ROBridge`, and
-- `PolyTime` without modifying `ROBridge.lean` or `PolyTime.lean`.
import all CslibFrontier.Crypto.Protocols.AnonymousToken.ROBridgePolyTime.Core
import all CslibFrontier.Crypto.Protocols.AnonymousToken.ROBridge
import all CslibFrontier.Crypto.Protocols.AnonymousToken.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.Substitution
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.PPT
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Languages.Probabilistic.QueryCount
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime

/-!
# Strict-PPT ROM Bridge for `AnonymousToken.Conservation`

Realizes the straight-line `AnonymousToken.Conservation` VOLEitH conservation extraction
reduction (`extractedAdversaryWordOfROM`) in word-level strict oracle PPT
(`isOraclePPT_extractedAdversaryWordOfROM`), proves exact `PMF` equivalence with
`ROBridge.extractedAdversaryOfROM` (`eval_runWith_romConsToExtracted_eq`), and derives
`negligible_romUnextractedConservationWordGame`.
-/

@[expose] public section

namespace Cslib.Crypto.AnonymousToken

open Cslib.Crypto.Protocols.VOLE
open Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-! ## Section 4: `AnonymousToken.Conservation` ROM bridge -/

section ConservationEncodings

/-- Binary encoding of a public ROM issuance statement. -/
enc_structure encROMIssueStatement : ROMIssueStatement (List Bool) (List Bool) where
  ctx : encBits, amount : encNat, commitment : encBits

/-- Binary encoding of a public ROM spend statement. -/
enc_structure encROMSpendStatement :
    ROMSpendStatement (List Bool) (List Bool) (List Bool) where
  ctx : encBits, nullifier : encBits, debit : encNat, refund : encNat,
  changeCommitment : encBits

/-- Binary encoding of a secret ROM issuance witness. -/
enc_structure encROMIssueWitness : ROMIssueWitness (List Bool) (List Bool) where
  nullifier : encBits, opening : encBits

/-- Binary encoding of a secret ROM spend witness. -/
enc_structure encROMSpendWitness :
    ROMSpendWitness (List Bool) (List Bool) (List Bool) where
  oldCredit : encNat, oldOpening : encBits, oldRefund : encNat, signature : encBits,
  newNullifier : encBits, newCredit : encNat, newOpening : encBits

end ConservationEncodings

attribute [fun_prop] encROMIssueStatement_ctx_polyTime encROMIssueStatement_amount_polyTime
  encROMIssueStatement_commitment_polyTime encROMIssueStatement_mk_polyTime
attribute [fun_prop] encROMSpendStatement_ctx_polyTime encROMSpendStatement_nullifier_polyTime
  encROMSpendStatement_debit_polyTime encROMSpendStatement_refund_polyTime
  encROMSpendStatement_changeCommitment_polyTime encROMSpendStatement_mk_polyTime
attribute [fun_prop] encROMIssueWitness_nullifier_polyTime encROMIssueWitness_opening_polyTime
  encROMIssueWitness_mk_polyTime
attribute [fun_prop] encROMSpendWitness_oldCredit_polyTime encROMSpendWitness_oldOpening_polyTime
  encROMSpendWitness_oldRefund_polyTime encROMSpendWitness_signature_polyTime
  encROMSpendWitness_newNullifier_polyTime encROMSpendWitness_newCredit_polyTime
  encROMSpendWitness_newOpening_polyTime encROMSpendWitness_mk_polyTime

/-- Total decoder for `encROMIssueStatement`. -/
def romIssueStatementDecoder : Decoder encROMIssueStatement :=
  (Decoder.pair Decoder.bits (Decoder.pair Decoder.nat Decoder.bits)).map
    (fun (ctx, amt, com) => ⟨ctx, amt, com⟩)
    (fun r => (r.ctx, r.amount, r.commitment))
    (fun _ => rfl)
    (fun (ctx, amt, com) => (encROMIssueStatement_apply ⟨ctx, amt, com⟩).symm)

/-- Total decoder for `encROMSpendStatement`. -/
def romSpendStatementDecoder : Decoder encROMSpendStatement :=
  (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits (Decoder.pair Decoder.nat
      (Decoder.pair Decoder.nat Decoder.bits)))).map
    (fun (ctx, nf, deb, ref, cc) => ⟨ctx, nf, deb, ref, cc⟩)
    (fun r => (r.ctx, r.nullifier, r.debit, r.refund, r.changeCommitment))
    (fun _ => rfl)
    (fun (ctx, nf, deb, ref, cc) => (encROMSpendStatement_apply ⟨ctx, nf, deb, ref, cc⟩).symm)

/-- Equivalence between `ROMConservationQuery` and the tagged sum of issue/spend statements. -/
def romConservationQueryEquiv :
    ROMConservationQuery (List Bool) (List Bool) (List Bool) ≃
      ROMIssueStatement (List Bool) (List Bool) ⊕
        ROMSpendStatement (List Bool) (List Bool) (List Bool) where
  toFun
    | .issue q => .inl q
    | .spend q => .inr q
  invFun
    | .inl q => .issue q
    | .inr q => .spend q
  left_inv q := by cases q <;> rfl
  right_inv q := by cases q <;> rfl

/-- Tagged sum encoding of `ROMConservationQuery` on bit strings. -/
abbrev encWordROMConservationQuery :
    ROMConservationQuery (List Bool) (List Bool) (List Bool) ↪ List Bool :=
  romConservationQueryEquiv.toEmbedding.trans
    (encSum encROMIssueStatement encROMSpendStatement)

/-- Total decoder for `encWordROMConservationQuery`. -/
def wordROMConservationQueryDecoder : Decoder encWordROMConservationQuery :=
  (Decoder.sum romIssueStatementDecoder romSpendStatementDecoder).map
    romConservationQueryEquiv.symm romConservationQueryEquiv romConservationQueryEquiv.left_inv
    (fun s => by cases s <;> rfl)

/-- Total decoder for `encROMIssueWitness`. -/
def romIssueWitnessDecoder : Decoder encROMIssueWitness :=
  (Decoder.pair Decoder.bits Decoder.bits).map
    (fun (nf, op) => ⟨nf, op⟩)
    (fun w => (w.nullifier, w.opening))
    (fun _ => rfl)
    (fun (nf, op) => (encROMIssueWitness_apply ⟨nf, op⟩).symm)

/-- Total decoder for `encROMSpendWitness`. -/
def romSpendWitnessDecoder : Decoder encROMSpendWitness :=
  (Decoder.pair Decoder.nat (Decoder.pair Decoder.bits (Decoder.pair Decoder.nat
      (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits (Decoder.pair Decoder.nat
        Decoder.bits)))))).map
    (fun (oc, oo, oref, sig, nnf, nc, no) => ⟨oc, oo, oref, sig, nnf, nc, no⟩)
    (fun w => (w.oldCredit, w.oldOpening, w.oldRefund, w.signature, w.newNullifier,
      w.newCredit, w.newOpening))
    (fun _ => rfl)
    (fun (oc, oo, oref, sig, nnf, nc, no) =>
      (encROMSpendWitness_apply ⟨oc, oo, oref, sig, nnf, nc, no⟩).symm)

/-- Equivalence between `ROMConservationWitness` and the tagged sum of issue/spend witnesses. -/
def romConservationWitnessEquiv :
    ROMConservationWitness (List Bool) (List Bool) (List Bool) ≃
      ROMIssueWitness (List Bool) (List Bool) ⊕
        ROMSpendWitness (List Bool) (List Bool) (List Bool) where
  toFun
    | .issue w => .inl w
    | .spend w => .inr w
  invFun
    | .inl w => .issue w
    | .inr w => .spend w
  left_inv w := by cases w <;> rfl
  right_inv w := by cases w <;> rfl

/-- Tagged sum encoding of `ROMConservationWitness` on bit strings. -/
abbrev encWordROMConservationWitness :
    ROMConservationWitness (List Bool) (List Bool) (List Bool) ↪ List Bool :=
  romConservationWitnessEquiv.toEmbedding.trans
    (encSum encROMIssueWitness encROMSpendWitness)

/-- Total decoder for `encWordROMConservationWitness`. -/
def wordROMConservationWitnessDecoder : Decoder encWordROMConservationWitness :=
  (Decoder.sum romIssueWitnessDecoder romSpendWitnessDecoder).map
    romConservationWitnessEquiv.symm romConservationWitnessEquiv
    romConservationWitnessEquiv.left_inv
    (fun s => by cases s <;> rfl)

/-- Binary encoding of `ROMConservationStmt` pairing a public key and a conservation query. -/
enc_structure encWordROMConservationStmt :
    ROMConservationStmt (List Bool) (List Bool) (List Bool) (List Bool) where
  publicKey : encBits, query : encWordROMConservationQuery

attribute [fun_prop] encWordROMConservationStmt_publicKey_polyTime
  encWordROMConservationStmt_query_polyTime encWordROMConservationStmt_mk_polyTime

/-- Total decoder for `encWordROMConservationStmt`. -/
def wordROMConservationStmtDecoder : Decoder encWordROMConservationStmt :=
  (Decoder.pair Decoder.bits wordROMConservationQueryDecoder).map
    (fun (pk, q) => ⟨pk, q⟩)
    (fun s => (s.publicKey, s.query))
    (fun _ => rfl)
    (fun (pk, q) => (encWordROMConservationStmt_apply ⟨pk, q⟩).symm)

/-- Word-encoded client request for the unextracted ROM conservation game, pairing a public
query with an arbitrary-length `WordVOLEITHProof`. -/
structure WordROMConservationRequest where
  /-- Public issue or spend query visible to the issuer. -/
  query : ROMConservationQuery (List Bool) (List Bool) (List Bool)
  /-- Word-level VOLEitH proof for `⟨pk, query⟩`. -/
  proof : WordVOLEITHProof
  deriving DecidableEq

/-- Binary encoding of `WordROMConservationRequest`. -/
enc_structure encWordROMConservationRequest : WordROMConservationRequest where
  query : encWordROMConservationQuery, proof : encWordVOLEITHProof

attribute [fun_prop] encWordROMConservationRequest_query_polyTime
  encWordROMConservationRequest_proof_polyTime encWordROMConservationRequest_mk_polyTime

/-- Total decoder for `encWordROMConservationRequest`. -/
def wordROMConservationRequestDecoder : Decoder encWordROMConservationRequest :=
  (Decoder.pair wordROMConservationQueryDecoder wordVOLEITHProofDecoder).map
    (fun (q, prf) => ⟨q, prf⟩)
    (fun r => (r.query, r.proof))
    (fun _ => rfl)
    (fun (q, prf) => (encWordROMConservationRequest_apply ⟨q, prf⟩).symm)

/-- Lift a `WordROMConservationRequest` into a typed `ROMConservationRequest`. -/
def wordROMConservationRequestToTyped (d comLen rowLen : ℕ)
    (r : WordROMConservationRequest) :
    ROMConservationRequest (List Bool) (List Bool) (List Bool) d comLen rowLen
      (List Bool) (List Bool) (List Bool) where
  query := r.query
  proof := wordProofToTyped d comLen rowLen r.proof

/-- Canonical encoded `ROMConservationStmt` associated with issuer key `pk` and query `q`. -/
def wordConsStmt (pk : List Bool)
    (q : ROMConservationQuery (List Bool) (List Bool) (List Bool)) : List Bool :=
  encWordROMConservationStmt ⟨pk, q⟩

/-- Target commitment committed/certified by a public `ROMConservationQuery`. -/
def wordConsTargetCom :
    ROMConservationQuery (List Bool) (List Bool) (List Bool) → List Bool
  | .issue q => q.commitment
  | .spend q => q.changeCommitment

/-- Target refund balance signed upon accepting a public `ROMConservationQuery`. -/
def wordConsTargetRefund :
    ROMConservationQuery (List Bool) (List Bool) (List Bool) → ℕ
  | .issue _ => 0
  | .spend q => q.refund

/-- Target commitment associated with an extracted `Conservation.Request`. -/
def wordExtractedReqTargetCom :
    Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) → List Bool
  | .issue r => r.commitment
  | .spend r => r.changeCommitment

/-- Target refund associated with an extracted `Conservation.Request`. -/
def wordExtractedReqTargetRefund :
    Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) → ℕ
  | .issue _ => 0
  | .spend r => r.refund

/-- Convert `(query, witness)` directly into an extracted `Conservation.Request`, agreeing
with `romConservationToExtractedRequest` on every proof. -/
def wordConsReqToExtracted
    (q : ROMConservationQuery (List Bool) (List Bool) (List Bool))
    (wit : ROMConservationWitness (List Bool) (List Bool) (List Bool)) :
    Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
  match q with
  | .issue qi =>
    match wit with
    | .issue wi => .issue ⟨qi.ctx, qi.amount, qi.commitment, wi.nullifier, wi.opening⟩
    | .spend _ => .issue ⟨qi.ctx, qi.amount, qi.commitment, [], []⟩
  | .spend qs =>
    match wit with
    | .spend ws =>
      .spend ⟨qs.ctx, qs.nullifier, qs.debit, qs.refund, qs.changeCommitment,
        ws.oldCredit, ws.oldOpening, ws.oldRefund, ws.signature,
        ws.newNullifier, ws.newCredit, ws.newOpening⟩
    | .issue _ =>
      .spend ⟨qs.ctx, qs.nullifier, qs.debit, qs.refund, qs.changeCommitment,
        0, [], 0, [], [], 0, []⟩

private theorem wordConsReqToExtracted_eq {d comLen rowLen : ℕ}
    (req : ROMConservationRequest (List Bool) (List Bool) (List Bool) d comLen rowLen
      (List Bool) (List Bool) (List Bool))
    (wit : ROMConservationWitness (List Bool) (List Bool) (List Bool)) :
    wordConsReqToExtracted req.query wit = romConservationToExtractedRequest req wit := by
  rcases req with ⟨q, prf⟩
  cases q <;> cases wit <;> rfl

/-- Decode bit-string witnesses from `rowLen n`-bit VOLE rows via a total bit-word decoder. -/
def wordConsDecWitBit (rowLen : ℕ → ℕ) (decWit : ℕ → List Bool → List Bool) (n : ℕ) :
    BitString (rowLen n) → ROMConservationWitness (List Bool) (List Bool) (List Bool) :=
  fun bs => wordROMConservationWitnessDecoder.decode (decWit n (List.ofFn bs))

/-- Uniform word-level unextracted ROM credit-conservation adversary. -/
abbrev WordROMConservationAdversary :=
  ℕ → List Bool → WordOracleComp ROMWordOp (List Bool)

/-- Fix the commitment-key component `ck` of a word-level conservation adversary. -/
def WordROMConservationAdversary.atKey (A : WordROMConservationAdversary) (ck : List Bool) :
    ℕ → List Bool → WordOracleComp ROMWordOp (List Bool) :=
  fun n pk => A n (encWordPair (pk, ck))

/-- Translate a typed `ROMConservationSpec` oracle into the word-level `ROMWordOp × List Bool`
interface. -/
noncomputable def romConsWordToTypedHandler
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ) (n : ℕ)
    (q : ROMWordOp × List Bool) :
    ProbOracleComp
      (ROMConservationSpec (List Bool) (List Bool) (List Bool) d (sdLen n) (comLen n) (rowLen n)
        (List Bool) (List Bool) (List Bool) (List Bool) (BitString (chalLen n)) (List Bool))
      (List Bool) :=
  match q.1 with
  | .sign =>
    let r := wordROMConservationRequestDecoder.decode q.2
    (encOption encBits) <$>
      ProbOracleComp.query
        (Sum.inl (wordROMConservationRequestToTyped d (comLen n) (rowLen n) r))
  | .leaf =>
    let ql := (wordLeafQueryDecoder d).decode q.2
    (fun out : Protocols.VOLE.LeafOutput (sdLen n) (comLen n) =>
      encPair encBits encBits
        (encBitString (sdLen n) out.seedOut, encBitString (comLen n) out.com)) <$>
      ProbOracleComp.query (Sum.inr (Sum.inl ql))
  | .fs =>
    let qfs := wordFSQueryDecoder.decode q.2
    let qTyped := wordFSQueryToTyped d (comLen n) (rowLen n)
      wordROMConservationStmtDecoder.decode qfs
    encBitString (chalLen n) <$> ProbOracleComp.query (Sum.inr (Sum.inr qTyped))

/-- Simulate a `WordROMConservationAdversary` against a typed `ROMConservationSpec` oracle. -/
noncomputable def romConsAdversaryToTyped
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (A : WordROMConservationAdversary) (n : ℕ) (ck pk : List Bool) :
    ProbOracleComp
      (ROMConservationSpec (List Bool) (List Bool) (List Bool) d (sdLen n) (comLen n) (rowLen n)
        (List Bool) (List Bool) (List Bool) (List Bool) (BitString (chalLen n)) (List Bool))
      (List Bool) :=
  ProbOracleComp.simulate (romConsWordToTypedHandler d sdLen comLen rowLen chalLen n)
    (A.atKey ck n pk)

/-- Length-gated wrapper around `romConsAdversaryToTyped` that outputs `[]` (making zero queries)
when `pk.length > pkBound n`, giving uniform query bounds across all public keys `pk`. -/
noncomputable def romConsAdversaryToTypedBounded
    (d : ℕ) (sdLen comLen rowLen chalLen pkBound : ℕ → ℕ)
    (A : WordROMConservationAdversary) (n : ℕ) (ck pk : List Bool) :
    ProbOracleComp
      (ROMConservationSpec (List Bool) (List Bool) (List Bool) d (sdLen n) (comLen n) (rowLen n)
        (List Bool) (List Bool) (List Bool) (List Bool) (BitString (chalLen n)) (List Bool))
      (List Bool) :=
  if pk.length ≤ pkBound n then
    romConsAdversaryToTyped d sdLen comLen rowLen chalLen A n ck pk
  else
    pure []

private theorem isCostBounded_romConsAdversaryToTypedBounded
    (d : ℕ) (sdLen comLen rowLen chalLen pkBound : ℕ → ℕ)
    (A : WordROMConservationAdversary) (n : ℕ) (ck : List Bool) (qBound : ℕ)
    (hq : ∀ pk : List Bool, pk.length ≤ pkBound n →
      ProbOracleComp.IsQueryBounded (A.atKey ck n pk) qBound)
    (pk : List Bool) :
    OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0)))
        (romConsAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A n ck pk)
        qBound ∧
      OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) Protocols.VOLE.voleithLeafCost))
        (romConsAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A n ck pk)
        qBound ∧
      OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) Protocols.VOLE.voleithFSCost))
        (romConsAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A n ck pk)
        qBound := by
  by_cases hlen : pk.length ≤ pkBound n
  · have hA : ProbOracleComp.IsQueryBounded (A.atKey ck n pk) qBound := hq pk hlen
    dsimp only [romConsAdversaryToTypedBounded]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlen)]
    have hsim (cost : _ → ℕ)
        (hstep : ∀ q, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost)
          (romConsWordToTypedHandler d sdLen comLen rowLen chalLen n q) 1) :
        OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost)
          (romConsAdversaryToTyped d sdLen comLen rowLen chalLen A n ck pk) qBound := by
      dsimp only [romConsAdversaryToTyped]
      have hm := ProbOracleComp.isCostBounded_simulate hstep hA
      simpa only [Nat.mul_one] using hm
    refine ⟨hsim _ fun q => ?_, hsim _ fun q => ?_, hsim _ fun q => ?_⟩
    · rcases q with ⟨op, arg⟩
      cases op <;>
        simp only [romConsWordToTypedHandler, OracleComp.isCostBounded_map_iff] <;>
        exact (ProbOracleComp.isCostBounded_query _ _).mono (by simp)
    · rcases q with ⟨op, arg⟩
      cases op <;>
        simp only [romConsWordToTypedHandler, OracleComp.isCostBounded_map_iff] <;>
        exact (ProbOracleComp.isCostBounded_query _ _).mono
          (by simp [Protocols.VOLE.voleithLeafCost])
    · rcases q with ⟨op, arg⟩
      cases op <;>
        simp only [romConsWordToTypedHandler, OracleComp.isCostBounded_map_iff] <;>
        exact (ProbOracleComp.isCostBounded_query _ _).mono
          (by simp [Protocols.VOLE.voleithFSCost])
  · have hfalse : (pk.length ≤ pkBound n) = False := eq_false hlen
    dsimp only [romConsAdversaryToTypedBounded]
    simp only [hfalse, ite_false]
    exact ⟨OracleComp.IsCostBounded.pure _ _,
      OracleComp.IsCostBounded.pure _ _,
      OracleComp.IsCostBounded.pure _ _⟩

private theorem computableInPolyTime_romConsQueryElim {γ δ : Type} {encIn : γ ↪ List Bool}
    {encOut : δ ↪ List Bool}
    (q : γ → ROMConservationQuery (List Bool) (List Bool) (List Bool))
    (left : γ → ROMIssueStatement (List Bool) (List Bool) → δ)
    (right : γ → ROMSpendStatement (List Bool) (List Bool) (List Bool) → δ)
    (hq : ComputableInPolyTime q encIn encWordROMConservationQuery)
    (hl : ComputableInPolyTime (fun p : γ × ROMIssueStatement (List Bool) (List Bool) =>
      left p.1 p.2) (encPair encIn encROMIssueStatement) encOut)
    (hr : ComputableInPolyTime (fun p : γ × ROMSpendStatement (List Bool) (List Bool) (List Bool) =>
      right p.1 p.2) (encPair encIn encROMSpendStatement) encOut) :
    ComputableInPolyTime (fun x => match q x with
      | .issue qi => left x qi
      | .spend qs => right x qs) encIn encOut := by
  have hsum : ComputableInPolyTime (fun x => romConservationQueryEquiv (q x)) encIn
      (encSum encROMIssueStatement encROMSpendStatement) :=
    (ComputableInPolyTime.of_eq (f := romConservationQueryEquiv)
      (encOut := encSum encROMIssueStatement encROMSpendStatement) fun _ => rfl).comp hq
  refine (ComputableInPolyTime.sumElimWithInput hsum hl hr).of_enc_eq fun x => ?_
  cases q x <;> rfl

private theorem computableInPolyTime_romConsWitnessElim {γ δ : Type} {encIn : γ ↪ List Bool}
    {encOut : δ ↪ List Bool}
    (w : γ → ROMConservationWitness (List Bool) (List Bool) (List Bool))
    (left : γ → ROMIssueWitness (List Bool) (List Bool) → δ)
    (right : γ → ROMSpendWitness (List Bool) (List Bool) (List Bool) → δ)
    (hw : ComputableInPolyTime w encIn encWordROMConservationWitness)
    (hl : ComputableInPolyTime (fun p : γ × ROMIssueWitness (List Bool) (List Bool) =>
      left p.1 p.2) (encPair encIn encROMIssueWitness) encOut)
    (hr : ComputableInPolyTime (fun p : γ × ROMSpendWitness (List Bool) (List Bool) (List Bool) =>
      right p.1 p.2) (encPair encIn encROMSpendWitness) encOut) :
    ComputableInPolyTime (fun x => match w x with
      | .issue wi => left x wi
      | .spend ws => right x ws) encIn encOut := by
  have hsum : ComputableInPolyTime (fun x => romConservationWitnessEquiv (w x)) encIn
      (encSum encROMIssueWitness encROMSpendWitness) :=
    (ComputableInPolyTime.of_eq (f := romConservationWitnessEquiv)
      (encOut := encSum encROMIssueWitness encROMSpendWitness) fun _ => rfl).comp hw
  refine (ComputableInPolyTime.sumElimWithInput hsum hl hr).of_enc_eq fun x => ?_
  cases w x <;> rfl

private theorem computableInPolyTime_wordConsTargetCom :
    ComputableInPolyTime wordConsTargetCom encWordROMConservationQuery encBits := by
  refine (computableInPolyTime_romConsQueryElim id (fun _ qi => qi.commitment)
    (fun _ qs => qs.changeCommitment) ComputableInPolyTime.id'
    (encROMIssueStatement_commitment_polyTime (.snd _ _))
    (encROMSpendStatement_changeCommitment_polyTime (.snd _ _))).of_enc_eq fun q => by
      cases q <;> rfl

private theorem computableInPolyTime_wordConsTargetRefund :
    ComputableInPolyTime wordConsTargetRefund encWordROMConservationQuery encNat := by
  refine (computableInPolyTime_romConsQueryElim id (fun _ _ => 0)
    (fun _ qs => qs.refund) ComputableInPolyTime.id'
    (ComputableInPolyTime.const 0)
    (encROMSpendStatement_refund_polyTime (.snd _ _))).of_enc_eq fun q => by
      cases q <;> rfl

private theorem computableInPolyTime_wordConsReqToExtracted :
    ComputableInPolyTime
      (fun p : ROMConservationQuery (List Bool) (List Bool) (List Bool) ×
          ROMConservationWitness (List Bool) (List Bool) (List Bool) =>
        wordConsReqToExtracted p.1 p.2)
      (encPair encWordROMConservationQuery encWordROMConservationWitness)
      Conservation.encWordRequest := by
  let encQW := encPair encWordROMConservationQuery encWordROMConservationWitness
  refine (computableInPolyTime_romConsQueryElim Prod.fst
    (fun p qi =>
      match p.2 with
      | .issue wi =>
        Conservation.Request.issue ⟨qi.ctx, qi.amount, qi.commitment, wi.nullifier, wi.opening⟩
      | .spend _ =>
        Conservation.Request.issue ⟨qi.ctx, qi.amount, qi.commitment, [], []⟩)
    (fun p qs =>
      match p.2 with
      | .spend ws =>
        Conservation.Request.spend ⟨qs.ctx, qs.nullifier, qs.debit, qs.refund,
          qs.changeCommitment, ws.oldCredit, ws.oldOpening, ws.oldRefund, ws.signature,
          ws.newNullifier, ws.newCredit, ws.newOpening⟩
      | .issue _ =>
        Conservation.Request.spend ⟨qs.ctx, qs.nullifier, qs.debit, qs.refund,
          qs.changeCommitment, 0, [], 0, [], [], 0, []⟩)
    (.fst _ _) ?_ ?_).of_enc_eq fun ⟨q, w⟩ => by cases q <;> cases w <;> rfl
  · refine (computableInPolyTime_romConsWitnessElim (fun x => Prod.snd x.1)
      (fun x wi => Conservation.requestEquiv.symm (Sum.inl
        ⟨x.2.ctx, x.2.amount, x.2.commitment, wi.nullifier, wi.opening⟩))
      (fun x _ => Conservation.requestEquiv.symm (Sum.inl
        ⟨x.2.ctx, x.2.amount, x.2.commitment, [], []⟩)) ?_ ?_ ?_).of_enc_eq fun ⟨p, qi⟩ => by
      cases p.2 <;> rfl
    · exact .comp (.snd _ _) (.fst _ _)
    · let QWI := (ROMConservationQuery (List Bool) (List Bool) (List Bool) ×
        ROMConservationWitness (List Bool) (List Bool) (List Bool)) ×
        ROMIssueStatement (List Bool) (List Bool)
      have hstmt : ComputableInPolyTime
          (fun z : QWI × ROMIssueWitness (List Bool) (List Bool) => Prod.snd z.1)
          (encPair (encPair encQW encROMIssueStatement) encROMIssueWitness)
          encROMIssueStatement :=
        .comp (.snd _ _) (.fst _ _)
      have hwit : ComputableInPolyTime
          (fun z : QWI × ROMIssueWitness (List Bool) (List Bool) => z.2)
          (encPair (encPair encQW encROMIssueStatement) encROMIssueWitness)
          encROMIssueWitness :=
        .snd _ _
      have hmk := Conservation.encIssueRequest_mk_polyTime
        (encROMIssueStatement_ctx_polyTime hstmt)
        (encROMIssueStatement_amount_polyTime hstmt)
        (encROMIssueStatement_commitment_polyTime hstmt)
        (encROMIssueWitness_nullifier_polyTime hwit)
        (encROMIssueWitness_opening_polyTime hwit)
      exact (ComputableInPolyTime.of_eq (encIn := Conservation.encRequestSum)
        (encOut := Conservation.encWordRequest) (f := Conservation.requestEquiv.symm)
        fun s => by cases s <;> rfl).comp
        ((ComputableInPolyTime.sumInl Conservation.encIssueRequest
          Conservation.encSpendRequest).comp hmk)
    · let QWI := (ROMConservationQuery (List Bool) (List Bool) (List Bool) ×
        ROMConservationWitness (List Bool) (List Bool) (List Bool)) ×
        ROMIssueStatement (List Bool) (List Bool)
      have hstmt : ComputableInPolyTime
          (fun z : QWI × ROMSpendWitness (List Bool) (List Bool) (List Bool) => Prod.snd z.1)
          (encPair (encPair encQW encROMIssueStatement) encROMSpendWitness)
          encROMIssueStatement :=
        .comp (.snd _ _) (.fst _ _)
      have hmk := Conservation.encIssueRequest_mk_polyTime
        (encROMIssueStatement_ctx_polyTime hstmt)
        (encROMIssueStatement_amount_polyTime hstmt)
        (encROMIssueStatement_commitment_polyTime hstmt)
        (ComputableInPolyTime.const ([] : List Bool))
        (ComputableInPolyTime.const ([] : List Bool))
      exact (ComputableInPolyTime.of_eq (encIn := Conservation.encRequestSum)
        (encOut := Conservation.encWordRequest) (f := Conservation.requestEquiv.symm)
        fun s => by cases s <;> rfl).comp
        ((ComputableInPolyTime.sumInl Conservation.encIssueRequest
          Conservation.encSpendRequest).comp hmk)
  · refine (computableInPolyTime_romConsWitnessElim (fun x => Prod.snd x.1)
      (fun x _ => Conservation.requestEquiv.symm (Sum.inr
        ⟨x.2.ctx, x.2.nullifier, x.2.debit, x.2.refund, x.2.changeCommitment,
          0, [], 0, [], [], 0, []⟩))
      (fun x ws => Conservation.requestEquiv.symm (Sum.inr
        ⟨x.2.ctx, x.2.nullifier, x.2.debit, x.2.refund, x.2.changeCommitment,
          ws.oldCredit, ws.oldOpening, ws.oldRefund, ws.signature,
          ws.newNullifier, ws.newCredit, ws.newOpening⟩)) ?_ ?_ ?_).of_enc_eq fun ⟨p, qs⟩ => by
      cases p.2 <;> rfl
    · exact .comp (.snd _ _) (.fst _ _)
    · let QWS := (ROMConservationQuery (List Bool) (List Bool) (List Bool) ×
        ROMConservationWitness (List Bool) (List Bool) (List Bool)) ×
        ROMSpendStatement (List Bool) (List Bool) (List Bool)
      have hstmt : ComputableInPolyTime
          (fun z : QWS × ROMIssueWitness (List Bool) (List Bool) => Prod.snd z.1)
          (encPair (encPair encQW encROMSpendStatement) encROMIssueWitness)
          encROMSpendStatement :=
        .comp (.snd _ _) (.fst _ _)
      have hcNil := ComputableInPolyTime.const (encIn :=
        encPair (encPair encQW encROMSpendStatement) encROMIssueWitness)
        (encOut := encBits) ([] : List Bool)
      have hcZ := ComputableInPolyTime.const (encIn :=
        encPair (encPair encQW encROMSpendStatement) encROMIssueWitness)
        (encOut := encNat) (0 : ℕ)
      have hmk := Conservation.encSpendRequest_mk_polyTime
        (encROMSpendStatement_ctx_polyTime hstmt)
        (encROMSpendStatement_nullifier_polyTime hstmt)
        (encROMSpendStatement_debit_polyTime hstmt)
        (encROMSpendStatement_refund_polyTime hstmt)
        (encROMSpendStatement_changeCommitment_polyTime hstmt)
        hcZ hcNil hcZ hcNil hcNil hcZ hcNil
      exact (ComputableInPolyTime.of_eq (encIn := Conservation.encRequestSum)
        (encOut := Conservation.encWordRequest) (f := Conservation.requestEquiv.symm)
        fun s => by cases s <;> rfl).comp
        ((ComputableInPolyTime.sumInr Conservation.encIssueRequest
          Conservation.encSpendRequest).comp hmk)
    · let QWS := (ROMConservationQuery (List Bool) (List Bool) (List Bool) ×
        ROMConservationWitness (List Bool) (List Bool) (List Bool)) ×
        ROMSpendStatement (List Bool) (List Bool) (List Bool)
      have hstmt : ComputableInPolyTime
          (fun z : QWS × ROMSpendWitness (List Bool) (List Bool) (List Bool) => Prod.snd z.1)
          (encPair (encPair encQW encROMSpendStatement) encROMSpendWitness)
          encROMSpendStatement :=
        .comp (.snd _ _) (.fst _ _)
      have hwit : ComputableInPolyTime
          (fun z : QWS × ROMSpendWitness (List Bool) (List Bool) (List Bool) => z.2)
          (encPair (encPair encQW encROMSpendStatement) encROMSpendWitness)
          encROMSpendWitness :=
        .snd _ _
      have hmk := Conservation.encSpendRequest_mk_polyTime
        (encROMSpendStatement_ctx_polyTime hstmt)
        (encROMSpendStatement_nullifier_polyTime hstmt)
        (encROMSpendStatement_debit_polyTime hstmt)
        (encROMSpendStatement_refund_polyTime hstmt)
        (encROMSpendStatement_changeCommitment_polyTime hstmt)
        (encROMSpendWitness_oldCredit_polyTime hwit)
        (encROMSpendWitness_oldOpening_polyTime hwit)
        (encROMSpendWitness_oldRefund_polyTime hwit)
        (encROMSpendWitness_signature_polyTime hwit)
        (encROMSpendWitness_newNullifier_polyTime hwit)
        (encROMSpendWitness_newCredit_polyTime hwit)
        (encROMSpendWitness_newOpening_polyTime hwit)
      exact (ComputableInPolyTime.of_eq (encIn := Conservation.encRequestSum)
        (encOut := Conservation.encWordRequest) (f := Conservation.requestEquiv.symm)
        fun s => by cases s <;> rfl).comp
        ((ComputableInPolyTime.sumInr Conservation.encIssueRequest
          Conservation.encSpendRequest).comp hmk)

/-- Canonical bit-string normalizer for `ROMConservationStmt`: decode via the total statement
decoder and re-encode. -/
def normConsStmt : List Bool → List Bool :=
  fun w => encWordROMConservationStmt (wordROMConservationStmtDecoder.decode w)

private theorem computableInPolyTime_normConsStmt :
    ComputableInPolyTime normConsStmt encBits encBits :=
  (ComputableInPolyTime.of_eq (f := encWordROMConservationStmt) (encOut := encBits)
    fun _ => rfl).comp wordROMConservationStmtDecoder.computableInPolyTime

private theorem normConsStmt_idem (w : List Bool) :
    normConsStmt (normConsStmt w) = normConsStmt w := by
  dsimp only [normConsStmt]
  rw [wordROMConservationStmtDecoder.decode_enc]

/-- Standalone verification subcomputation factored out of `consSignBranchWord` so PPT proofs
compose without unfolding `voleithVerifyWord`. -/
noncomputable def consVerifyStep (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (n : ℕ) (keysWord arg : List Bool) (roSt : WordVOLETraceState d) :
    ProbComp (Bool × WordVOLETraceState d) :=
  voleithVerifyWord d sdLen comLen rowLen chalLen expand chalToIdx normConsStmt checkRel
    n ((Decoder.bits.pair Decoder.bits).decode keysWord).2
    (wordConsStmt ((Decoder.bits.pair Decoder.bits).decode keysWord).1
      (wordROMConservationRequestDecoder.decode arg).query)
    (wordROMConservationRequestDecoder.decode arg).proof roSt

private theorem isOraclePPTOn_consVerifyStep
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (hsdLen : ComputableInPolyTime sdLen encUnary encUnary)
    (hcomLen : ComputableInPolyTime comLen encUnary encUnary)
    (hrowLen : ComputableInPolyTime rowLen encUnary encUnary)
    (hchalLen : ComputableInPolyTime chalLen encUnary encUnary)
    (expand : ℕ → List Bool → List Bool)
    (hexpand : ComputableInPolyTime (fun p : ℕ × List Bool => expand p.1 p.2)
      (encPair encUnary encBits) encBits)
    (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (hchalToIdx : ComputableInPolyTime (fun p : ℕ × List Bool => chalToIdx p.1 p.2)
      (encPair encUnary encBits) (encFinEnum (Fin (2 ^ d))))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (hcheckRel : ComputableInPolyTime
      (fun ⟨⟨n, ck⟩, stmt, cols, uVec, preMsg, chal⟩ =>
        checkRel n ck stmt cols uVec preMsg chal)
      (encPair encParamInput (encPair encBits (encPair (encWordCols d)
        (encPair encBits (encPair encBits encBits))))) encBool) :
    IsOraclePPTOn (Operation := Unit)
      (encPair encParamInput (encPair encBits (encWordVOLETraceState d)))
      (encPair encBool (encWordVOLETraceState d))
      (fun p => ProbOracleComp.sample
        (consVerifyStep d sdLen comLen rowLen chalLen expand chalToIdx checkRel
          (Prod.fst p.1) (Prod.snd p.1) (Prod.fst p.2) (Prod.snd p.2))) := by
  let encIn := encPair encParamInput (encPair encBits (encWordVOLETraceState d))
  have hcheckRel' : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool × (Fin d → List Bool) ×
          List Bool × List Bool × List Bool =>
        let p2 := p.2
        let p22 := p2.2
        let p222 := p22.2
        let p2222 := p222.2
        checkRel (Prod.fst p.1) (Prod.snd p.1) (Prod.fst p2) (Prod.fst p22) (Prod.fst p222)
          (Prod.fst p2222) (Prod.snd p2222))
      (encPair encParamInput (encPair encBits (encPair (encWordCols d)
        (encPair encBits (encPair encBits encBits))))) encBool :=
    hcheckRel.of_enc_eq fun ⟨⟨_, _⟩, _, _, _, _, _⟩ => rfl
  have hkeys : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool × WordVOLETraceState d =>
        (Decoder.bits.pair Decoder.bits).decode (Prod.snd p.1)) encIn (encPair encBits encBits) :=
    (Decoder.bits.pair Decoder.bits).computableInPolyTime.comp (.comp (.snd _ _) (.fst _ _))
  have hspk : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool × WordVOLETraceState d =>
        ((Decoder.bits.pair Decoder.bits).decode (Prod.snd p.1)).1) encIn encBits :=
    .comp (.fst _ _) hkeys
  have hck : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool × WordVOLETraceState d =>
        ((Decoder.bits.pair Decoder.bits).decode (Prod.snd p.1)).2) encIn encBits :=
    .comp (.snd _ _) hkeys
  have hreq : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool × WordVOLETraceState d =>
        wordROMConservationRequestDecoder.decode (Prod.fst p.2))
      encIn encWordROMConservationRequest :=
    wordROMConservationRequestDecoder.computableInPolyTime.comp (.comp (.fst _ _) (.snd _ _))
  have hn : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool × WordVOLETraceState d => Prod.fst p.1) encIn encUnary :=
    .comp (.fst _ _) (.fst _ _)
  have hroSt : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool × WordVOLETraceState d => Prod.snd p.2) encIn
      (encWordVOLETraceState d) :=
    .comp (.snd _ _) (.snd _ _)
  have hstmt : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool × WordVOLETraceState d =>
        wordConsStmt ((Decoder.bits.pair Decoder.bits).decode (Prod.snd p.1)).1
          (wordROMConservationRequestDecoder.decode (Prod.fst p.2)).query) encIn encBits :=
    (ComputableInPolyTime.of_eq (encIn := encWordROMConservationStmt) (encOut := encBits)
      (f := encWordROMConservationStmt) fun _ => rfl).comp
      (encWordROMConservationStmt_mk_polyTime hspk
        (encWordROMConservationRequest_query_polyTime hreq))
  have hprf : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool × WordVOLETraceState d =>
        (wordROMConservationRequestDecoder.decode (Prod.fst p.2)).proof)
      encIn encWordVOLEITHProof :=
    encWordROMConservationRequest_proof_polyTime hreq
  have hraw : IsOraclePPTOn (Operation := Unit)
      (encPair encParamInput
        (encPair encBits (encPair encWordVOLEITHProof (encWordVOLETraceState d))))
      (encPair encBool (encWordVOLETraceState d))
      (fun p => ProbOracleComp.sample
        (voleithVerifyWord d sdLen comLen rowLen chalLen expand chalToIdx normConsStmt
          checkRel p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2)) :=
    (isPPTOn_voleithVerifyWord d hsdLen hcomLen hrowLen hchalLen hexpand hchalToIdx
      computableInPolyTime_normConsStmt hcheckRel').isOraclePPTOn
  have hargV := (hn.prod hck).prod (hstmt.prod (hprf.prod hroSt))
  have hprep := hraw.preprocess hargV
  exact hprep.congr fun _ _ _ _ => by dsimp only [consVerifyStep]

/-- Word-level verification, witness extraction, and oracle forwarding branch for
`extractedAdversaryWordOfROM`. -/
noncomputable def consSignBranchWord (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand decWit : ℕ → List Bool → List Bool)
    (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (sigBound : ℕ → ℕ → ℕ)
    (param : ℕ × List Bool) (arg : List Bool) (roSt : WordVOLETraceState d) :
    WordOracleComp Unit (List Bool × WordVOLETraceState d) := do
  let vRes ← ProbOracleComp.sample
    (consVerifyStep d sdLen comLen rowLen chalLen expand chalToIdx checkRel
      param.1 param.2 arg roSt)
  if vRes.1 = true then
    let r := wordROMConservationRequestDecoder.decode arg
    let witBits := extractWitnessBitsFromTrace d sdLen comLen rowLen expand decWit
      param.1 roSt.1 r.proof
    let wit := wordROMConservationWitnessDecoder.decode witBits
    let extReq := wordConsReqToExtracted r.query wit
    let cap := sigBound param.1
      (Conservation.wordTag (wordConsTargetCom r.query) (wordConsTargetRefund r.query)).length
    let resp ← List.take (cap + 1) <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
        ((), Conservation.encWordRequest extReq)
    pure (resp, vRes.2)
  else
    pure (encOption encBits none, vRes.2)

private theorem isOraclePPTOn_consSignBranchWord
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (hsdLen : ComputableInPolyTime sdLen encUnary encUnary)
    (hcomLen : ComputableInPolyTime comLen encUnary encUnary)
    (hrowLen : ComputableInPolyTime rowLen encUnary encUnary)
    (hchalLen : ComputableInPolyTime chalLen encUnary encUnary)
    (expand decWit : ℕ → List Bool → List Bool)
    (hexpand : ComputableInPolyTime (fun p : ℕ × List Bool => expand p.1 p.2)
      (encPair encUnary encBits) encBits)
    (hdecWit : ComputableInPolyTime (fun p : ℕ × List Bool => decWit p.1 p.2)
      (encPair encUnary encBits) encBits)
    (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (hchalToIdx : ComputableInPolyTime (fun p : ℕ × List Bool => chalToIdx p.1 p.2)
      (encPair encUnary encBits) (encFinEnum (Fin (2 ^ d))))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (hcheckRel : ComputableInPolyTime
      (fun ⟨⟨n, ck⟩, stmt, cols, uVec, preMsg, chal⟩ =>
        checkRel n ck stmt cols uVec preMsg chal)
      (encPair encParamInput (encPair encBits (encPair (encWordCols d)
        encVOLECheckTail))) encBool)
    (sigBound : ℕ → ℕ → ℕ)
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) encNatPair encUnary) :
    IsOraclePPTOn (Operation := Unit)
      (encPair encParamInput (encPair encBits (encWordVOLETraceState d)))
      (encPair encBits (encWordVOLETraceState d))
      (fun p => consSignBranchWord d sdLen comLen rowLen chalLen expand decWit chalToIdx
        checkRel sigBound p.1 (Prod.fst p.2) (Prod.snd p.2)) := by
  let encIn := encPair encParamInput (encPair encBits (encWordVOLETraceState d))
  have hver := isOraclePPTOn_consVerifyStep d sdLen comLen rowLen chalLen hsdLen hcomLen hrowLen
    hchalLen expand hexpand chalToIdx hchalToIdx checkRel hcheckRel
  refine (IsOraclePPTOn.bind_with hver ?_).congr fun _ _ _ _ => rfl
  let encMid := encPair encIn (encPair encBool (encWordVOLETraceState d))
  have hcond : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × List Bool × WordVOLETraceState d) ×
          Bool × WordVOLETraceState d => Prod.fst q.2) encMid encBool :=
    .comp (.fst _ _) (.snd _ _)
  have hv2 : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × List Bool × WordVOLETraceState d) ×
          Bool × WordVOLETraceState d => Prod.snd q.2) encMid (encWordVOLETraceState d) :=
    .comp (.snd _ _) (.snd _ _)
  have hq1 : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × List Bool × WordVOLETraceState d) ×
          Bool × WordVOLETraceState d => q.1) encMid encIn :=
    .fst _ _
  have hq12 : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × List Bool × WordVOLETraceState d) ×
          Bool × WordVOLETraceState d => q.1.2)
      encMid (encPair encBits (encWordVOLETraceState d)) :=
    (ComputableInPolyTime.snd encParamInput _).comp hq1
  have hn : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × List Bool × WordVOLETraceState d) ×
          Bool × WordVOLETraceState d => Prod.fst q.1.1) encMid encUnary :=
    (ComputableInPolyTime.fst encUnary encBits).comp
      ((ComputableInPolyTime.fst encParamInput (encPair encBits (encWordVOLETraceState d))).comp
        hq1)
  have hreq : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × List Bool × WordVOLETraceState d) ×
          Bool × WordVOLETraceState d =>
        wordROMConservationRequestDecoder.decode (Prod.fst q.1.2))
      encMid encWordROMConservationRequest :=
    wordROMConservationRequestDecoder.computableInPolyTime.comp
      ((ComputableInPolyTime.fst encBits (encWordVOLETraceState d)).comp hq12)
  have hroSt1 : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × List Bool × WordVOLETraceState d) ×
          Bool × WordVOLETraceState d => (Prod.snd q.1.2).1) encMid (encWordLeafTrace d) :=
    (ComputableInPolyTime.fst (encWordLeafTrace d) encWordFSTrace).comp
      ((ComputableInPolyTime.snd encBits (encWordVOLETraceState d)).comp hq12)
  have hprf := encWordROMConservationRequest_proof_polyTime hreq
  have hqQuery := encWordROMConservationRequest_query_polyTime hreq
  have hwitBits : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × List Bool × WordVOLETraceState d) ×
          Bool × WordVOLETraceState d =>
        extractWitnessBitsFromTrace d sdLen comLen rowLen expand decWit
          (Prod.fst q.1.1) (Prod.snd q.1.2).1
          (wordROMConservationRequestDecoder.decode (Prod.fst q.1.2)).proof)
      encMid encBits :=
    (computableInPolyTime_extractWitnessBitsFromTrace d hsdLen hcomLen hrowLen
      hexpand hdecWit).comp (hn.prod (hroSt1.prod hprf))
  have hwit : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × List Bool × WordVOLETraceState d) ×
          Bool × WordVOLETraceState d =>
        wordROMConservationWitnessDecoder.decode
          (extractWitnessBitsFromTrace d sdLen comLen rowLen expand decWit
            (Prod.fst q.1.1) (Prod.snd q.1.2).1
            (wordROMConservationRequestDecoder.decode (Prod.fst q.1.2)).proof))
      encMid encWordROMConservationWitness :=
    wordROMConservationWitnessDecoder.computableInPolyTime.comp hwitBits
  have hextReq : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × List Bool × WordVOLETraceState d) ×
          Bool × WordVOLETraceState d =>
        Conservation.encWordRequest
          (wordConsReqToExtracted
            (wordROMConservationRequestDecoder.decode (Prod.fst q.1.2)).query
            (wordROMConservationWitnessDecoder.decode
              (extractWitnessBitsFromTrace d sdLen comLen rowLen expand decWit
                (Prod.fst q.1.1) (Prod.snd q.1.2).1
                (wordROMConservationRequestDecoder.decode (Prod.fst q.1.2)).proof))))
      encMid encBits :=
    (ComputableInPolyTime.of_eq (f := Conservation.encWordRequest) (encOut := encBits)
      fun _ => rfl).comp (computableInPolyTime_wordConsReqToExtracted.comp (hqQuery.prod hwit))
  have htag : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × List Bool × WordVOLETraceState d) ×
          Bool × WordVOLETraceState d =>
        Conservation.wordTag
          (wordConsTargetCom (wordROMConservationRequestDecoder.decode (Prod.fst q.1.2)).query)
          (wordConsTargetRefund
            (wordROMConservationRequestDecoder.decode (Prod.fst q.1.2)).query))
      encMid encBits :=
    Conservation.computableInPolyTime_wordTag.comp
      ((computableInPolyTime_wordConsTargetCom.comp hqQuery).prod
        (computableInPolyTime_wordConsTargetRefund.comp hqQuery))
  have hcap : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × List Bool × WordVOLETraceState d) ×
          Bool × WordVOLETraceState d =>
        sigBound (Prod.fst q.1.1)
          (Conservation.wordTag
            (wordConsTargetCom (wordROMConservationRequestDecoder.decode (Prod.fst q.1.2)).query)
            (wordConsTargetRefund
              (wordROMConservationRequestDecoder.decode (Prod.fst q.1.2)).query)).length + 1)
      encMid encUnary :=
    ComputableInPolyTime.unary_add.comp
      ((hsigBound.comp (hn.prod (ComputableInPolyTime.length_bits.comp htag))).prod
        (ComputableInPolyTime.const 1))
  have hfalse : IsOraclePPTOn (Operation := Unit) encMid (encPair encBits (encWordVOLETraceState d))
      (fun q => pure (encOption encBits none, Prod.snd q.2)) :=
    ((ComputableInPolyTime.const (encOption encBits none)).prod hv2).isOraclePPTOn
  have htrue : IsOraclePPTOn (Operation := Unit) encMid (encPair encBits (encWordVOLETraceState d))
      (fun q => do
        let resp ← List.take (sigBound (Prod.fst q.1.1)
          (Conservation.wordTag
            (wordConsTargetCom (wordROMConservationRequestDecoder.decode (Prod.fst q.1.2)).query)
            (wordConsTargetRefund
              (wordROMConservationRequestDecoder.decode (Prod.fst q.1.2)).query)).length + 1) <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
            ((), Conservation.encWordRequest
              (wordConsReqToExtracted
                (wordROMConservationRequestDecoder.decode (Prod.fst q.1.2)).query
                (wordROMConservationWitnessDecoder.decode
                  (extractWitnessBitsFromTrace d sdLen comLen rowLen expand decWit
                    (Prod.fst q.1.1) (Prod.snd q.1.2).1
                    (wordROMConservationRequestDecoder.decode (Prod.fst q.1.2)).proof))))
        pure (resp, Prod.snd q.2)) := by
    have hq := IsOraclePPTOn.query_take () hextReq hcap
    have hret : ComputableInPolyTime
        (fun s : (((ℕ × List Bool) × List Bool × WordVOLETraceState d) ×
            Bool × WordVOLETraceState d) × List Bool =>
          (s.2, Prod.snd s.1.2))
        (encPair encMid encBits) (encPair encBits (encWordVOLETraceState d)) :=
      (ComputableInPolyTime.snd encMid encBits).prod
        (hv2.comp (ComputableInPolyTime.fst encMid encBits))
    exact IsOraclePPTOn.bind_with hq hret.isOraclePPTOn
  exact IsOraclePPTOn.cond hcond htrue hfalse

private def consSignGrowth (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (caller : ℕ × List Bool) (arg : List Bool) : ℕ :=
  let spk := ((Decoder.bits.pair Decoder.bits).decode caller.2).1
  let r := wordROMConservationRequestDecoder.decode arg
  let stmt := wordConsStmt spk r.query
  let prf := r.proof
  2 ^ d * (2 * (2 * (2 * (encList encBits prf.openKeys).length + 2 * prf.iv.length +
    4 * 2 ^ d + 12) + 2 * (2 * sdLen caller.1 + 2 * comLen caller.1 + 2) + 2) + 1) * 2 +
  (2 * (2 * (encWordFSQuery (canonicalizeFSQuery d (comLen caller.1) (rowLen caller.1) normConsStmt
    ⟨stmt, prf.iv, prf.coms, prf.dCorr, prf.preMsg⟩)).length + 2 * chalLen caller.1 + 2) + 1) * 2

private theorem polyBounded_consSignGrowth
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (hsdLen : ComputableInPolyTime sdLen encUnary encUnary)
    (hcomLen : ComputableInPolyTime comLen encUnary encUnary)
    (hrowLen : ComputableInPolyTime rowLen encUnary encUnary)
    (hchalLen : ComputableInPolyTime chalLen encUnary encUnary) :
    PolyBounded (fun p : (ℕ × List Bool) × List Bool => (encPair encParamInput encBits p).length)
      (fun p => consSignGrowth d sdLen comLen rowLen chalLen p.1 p.2) := by
  let encIn := encPair encParamInput encBits
  let sz : (ℕ × List Bool) × List Bool → ℕ := fun p => (encPair encParamInput encBits p).length
  have hnormPoly := computableInPolyTime_normConsStmt
  have hn : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => Prod.fst p.1) encIn encUnary :=
    .comp (.fst _ _) (.fst _ _)
  have hspk : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool =>
        ((Decoder.bits.pair Decoder.bits).decode (Prod.snd p.1)).1) encIn encBits :=
    .comp (.fst _ _) ((Decoder.bits.pair Decoder.bits).computableInPolyTime.comp
      (.comp (.snd _ _) (.fst _ _)))
  have hreq : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool =>
        wordROMConservationRequestDecoder.decode p.2) encIn encWordROMConservationRequest :=
    wordROMConservationRequestDecoder.computableInPolyTime.comp (.snd _ _)
  have hstmt : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool =>
        wordConsStmt ((Decoder.bits.pair Decoder.bits).decode (Prod.snd p.1)).1
          (wordROMConservationRequestDecoder.decode p.2).query) encIn encBits :=
    (ComputableInPolyTime.of_eq (encIn := encWordROMConservationStmt) (encOut := encBits)
      (f := encWordROMConservationStmt) fun _ => rfl).comp
      (encWordROMConservationStmt_mk_polyTime hspk
        (encWordROMConservationRequest_query_polyTime hreq))
  have hprf : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool =>
        (wordROMConservationRequestDecoder.decode p.2).proof) encIn encWordVOLEITHProof :=
    encWordROMConservationRequest_proof_polyTime hreq
  have hok : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool =>
        (wordROMConservationRequestDecoder.decode p.2).proof.openKeys)
      encIn (encList encBits) :=
    encWordVOLEITHProof_openKeys_polyTime hprf
  have hiv : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool =>
        (wordROMConservationRequestDecoder.decode p.2).proof.iv) encIn encBits :=
    encWordVOLEITHProof_iv_polyTime hprf
  have hfsq : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool =>
        ⟨wordConsStmt ((Decoder.bits.pair Decoder.bits).decode (Prod.snd p.1)).1
            (wordROMConservationRequestDecoder.decode p.2).query,
          (wordROMConservationRequestDecoder.decode p.2).proof.iv,
          (wordROMConservationRequestDecoder.decode p.2).proof.coms,
          (wordROMConservationRequestDecoder.decode p.2).proof.dCorr,
          (wordROMConservationRequestDecoder.decode p.2).proof.preMsg⟩)
      encIn encWordFSQuery :=
    encWordFSQuery_mk_polyTime hstmt hiv
      (encWordVOLEITHProof_coms_polyTime hprf)
      (encWordVOLEITHProof_dCorr_polyTime hprf)
      (encWordVOLEITHProof_preMsg_polyTime hprf)
  have hcanon : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool =>
        canonicalizeFSQuery d (comLen (Prod.fst p.1)) (rowLen (Prod.fst p.1)) normConsStmt
          ⟨wordConsStmt ((Decoder.bits.pair Decoder.bits).decode (Prod.snd p.1)).1
              (wordROMConservationRequestDecoder.decode p.2).query,
            (wordROMConservationRequestDecoder.decode p.2).proof.iv,
            (wordROMConservationRequestDecoder.decode p.2).proof.coms,
            (wordROMConservationRequestDecoder.decode p.2).proof.dCorr,
            (wordROMConservationRequestDecoder.decode p.2).proof.preMsg⟩)
      encIn encWordFSQuery :=
    computableInPolyTime_canonicalizeFSQuery (hcomLen.comp hn) (hrowLen.comp hn) hnormPoly hfsq
  have hlen1 := hok.polyBounded_length
  have hlen2 := hiv.polyBounded_length
  have hsd := (hsdLen.comp hn).polyBounded_length
  have hcom := (hcomLen.comp hn).polyBounded_length
  have hchal := (hchalLen.comp hn).polyBounded_length
  have hfsLen := hcanon.polyBounded_length
  simp only [encBits_apply] at hlen2
  simp only [encUnary_apply, List.length_replicate] at hsd hcom hchal
  have hKeysTerm : PolyBounded sz (fun p : (ℕ × List Bool) × List Bool =>
      2 * (2 * (encList encBits
          (wordROMConservationRequestDecoder.decode p.2).proof.openKeys).length +
        2 * (wordROMConservationRequestDecoder.decode p.2).proof.iv.length +
        4 * 2 ^ d + 12)) :=
    (PolyBounded.const (size := sz) 2).mul
      ((((PolyBounded.const (size := sz) 2).mul hlen1).add
        ((PolyBounded.const (size := sz) 2).mul hlen2)).add
        (PolyBounded.const (size := sz) (4 * 2 ^ d + 12)))
  have hLenTerm : PolyBounded sz (fun p : (ℕ × List Bool) × List Bool =>
      2 * (2 * sdLen (Prod.fst p.1) + 2 * comLen (Prod.fst p.1) + 2)) :=
    (PolyBounded.const (size := sz) 2).mul
      ((((PolyBounded.const (size := sz) 2).mul hsd).add
        ((PolyBounded.const (size := sz) 2).mul hcom)).add
        (PolyBounded.const (size := sz) 2))
  have hOpenTerm : PolyBounded sz (fun p : (ℕ × List Bool) × List Bool =>
      2 ^ d * (2 * (2 * (2 * (encList encBits
          (wordROMConservationRequestDecoder.decode p.2).proof.openKeys).length +
        2 * (wordROMConservationRequestDecoder.decode p.2).proof.iv.length +
        4 * 2 ^ d + 12) + 2 * (2 * sdLen (Prod.fst p.1) + 2 * comLen (Prod.fst p.1) + 2) +
        2) + 1) * 2) :=
    ((PolyBounded.const (size := sz) (2 ^ d)).mul
      (((PolyBounded.const (size := sz) 2).mul
        ((hKeysTerm.add hLenTerm).add (PolyBounded.const (size := sz) 2))).add
        (PolyBounded.const (size := sz) 1))).mul (PolyBounded.const (size := sz) 2)
  have hFsTerm : PolyBounded sz (fun p : (ℕ × List Bool) × List Bool =>
      (2 * (2 * (encWordFSQuery (canonicalizeFSQuery d (comLen (Prod.fst p.1))
          (rowLen (Prod.fst p.1)) normConsStmt
          ⟨wordConsStmt ((Decoder.bits.pair Decoder.bits).decode (Prod.snd p.1)).1
              (wordROMConservationRequestDecoder.decode p.2).query,
            (wordROMConservationRequestDecoder.decode p.2).proof.iv,
            (wordROMConservationRequestDecoder.decode p.2).proof.coms,
            (wordROMConservationRequestDecoder.decode p.2).proof.dCorr,
            (wordROMConservationRequestDecoder.decode p.2).proof.preMsg⟩)).length +
        2 * chalLen (Prod.fst p.1) + 2) + 1) * 2) :=
    (((PolyBounded.const (size := sz) 2).mul
      ((((PolyBounded.const (size := sz) 2).mul hfsLen).add
        ((PolyBounded.const (size := sz) 2).mul hchal)).add
        (PolyBounded.const (size := sz) 2))).add
      (PolyBounded.const (size := sz) 1)).mul (PolyBounded.const (size := sz) 2)
  exact hOpenTerm.add hFsTerm

/-- Word-level straight-line extracted `Conservation.WordExtractedAdversary` compiled from a
`WordROMConservationAdversary`. -/
noncomputable def extractedAdversaryWordOfROM (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand decWit : ℕ → List Bool → List Bool)
    (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (sigBound : ℕ → ℕ → ℕ)
    (A : WordROMConservationAdversary) : Conservation.WordExtractedAdversary :=
  fun n keysWord =>
    let onSign := consSignBranchWord d sdLen comLen rowLen chalLen expand decWit chalToIdx
      checkRel sigBound
    Prod.fst <$>
      (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (romVOLEHandlerWord d sdLen comLen rowLen chalLen normConsStmt onSign (n, keysWord)))
        (A n keysWord)).run ([], [])

/-- Straight-line extraction of any efficient `WordROMConservationAdversary` preserves
`IsOraclePPT` into `Conservation.WordExtractedAdversary`. -/
theorem isOraclePPT_extractedAdversaryWordOfROM
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (hsdLen : ComputableInPolyTime sdLen encUnary encUnary)
    (hcomLen : ComputableInPolyTime comLen encUnary encUnary)
    (hrowLen : ComputableInPolyTime rowLen encUnary encUnary)
    (hchalLen : ComputableInPolyTime chalLen encUnary encUnary)
    (expand decWit : ℕ → List Bool → List Bool)
    (hexpand : ComputableInPolyTime (fun p : ℕ × List Bool => expand p.1 p.2)
      (encPair encUnary encBits) encBits)
    (hdecWit : ComputableInPolyTime (fun p : ℕ × List Bool => decWit p.1 p.2)
      (encPair encUnary encBits) encBits)
    (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (hchalToIdx : ComputableInPolyTime (fun p : ℕ × List Bool => chalToIdx p.1 p.2)
      (encPair encUnary encBits) (encFinEnum (Fin (2 ^ d))))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (hcheckRel : ComputableInPolyTime
      (fun ⟨⟨n, ck⟩, stmt, cols, uVec, preMsg, chal⟩ =>
        checkRel n ck stmt cols uVec preMsg chal)
      (encPair encParamInput (encPair encBits (encPair (encWordCols d)
        encVOLECheckTail))) encBool)
    (sigBound : ℕ → ℕ → ℕ)
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) encNatPair encUnary)
    (A : WordROMConservationAdversary) (hA : IsOraclePPT encBits A) :
    IsOraclePPT encBits
      (extractedAdversaryWordOfROM d sdLen comLen rowLen chalLen expand decWit chalToIdx
        checkRel sigBound A) := by
  have honSign := isOraclePPTOn_consSignBranchWord d sdLen comLen rowLen chalLen
    hsdLen hcomLen hrowLen hchalLen expand decWit hexpand hdecWit chalToIdx hchalToIdx
    checkRel hcheckRel sigBound hsigBound
  have hgrowth := polyBounded_consSignGrowth d sdLen comLen rowLen chalLen
    hsdLen hcomLen hrowLen hchalLen
  refine isOraclePPT_run_romVOLEHandlerWord d sdLen comLen rowLen chalLen
    hsdLen hcomLen hrowLen hchalLen computableInPolyTime_normConsStmt normConsStmt_idem honSign
    (consSignGrowth d sdLen comLen rowLen chalLen) hgrowth ?_ hA
  intro caller reqWord roSt hinv res hmem
  dsimp only [consSignBranchWord, consVerifyStep] at hmem
  rw [← PFunctor.FreeM.bind_eq_bind, OracleComp.mem_supportWith_freeMBind_iff] at hmem
  rcases hmem with ⟨vRes, hvRes, hfin⟩
  change vRes ∈ OracleComp.support _ at hvRes
  rw [ProbOracleComp.support_sample] at hvRes
  have hsupp := voleithVerifyWord_support d sdLen comLen rowLen chalLen expand chalToIdx
    normConsStmt normConsStmt_idem checkRel caller.1
    ((Decoder.bits.pair Decoder.bits).decode caller.2).2
    (wordConsStmt ((Decoder.bits.pair Decoder.bits).decode caller.2).1
      (wordROMConservationRequestDecoder.decode reqWord).query)
    (wordROMConservationRequestDecoder.decode reqWord).proof roSt hinv hvRes
  by_cases hok : vRes.1 = true
  · simp only [hok, ↓reduceIte] at hfin
    rw [← PFunctor.FreeM.bind_eq_bind, OracleComp.mem_supportWith_freeMBind_iff] at hfin
    rcases hfin with ⟨resp, _, hpure⟩
    have hres := OracleComp.eq_of_mem_supportWith_pure hpure
    rw [hres]
    simpa only [consSignGrowth, Nat.add_assoc] using hsupp
  · have hfalse : (vRes.1 = true) = False := eq_false hok
    simp only [hfalse, ite_false] at hfin
    have hres := OracleComp.eq_of_mem_supportWith_pure hfin
    rw [hres]
    simpa only [consSignGrowth, Nat.add_assoc] using hsupp

/-- Word-level random-oracle and signing handler for the unextracted anonymous-token
conservation experiment. -/
noncomputable def romUnextractedConservationHandlerWord
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (S : WordSignatureScheme) (n : ℕ) (ck : List Bool) (keys : List Bool × List Bool) :
    ((op : ROMWordOp × List Bool) →
      WordVOLETraceState d ×
        List (ROMConservationQuery (List Bool) (List Bool) (List Bool)) →
      ProbComp (List Bool ×
        (WordVOLETraceState d ×
          List (ROMConservationQuery (List Bool) (List Bool) (List Bool)))))
  | ⟨.sign, arg⟩, ⟨roSt, accepted⟩ => do
      let r := wordROMConservationRequestDecoder.decode arg
      let vRes ← voleithVerifyWord d sdLen comLen rowLen chalLen expand chalToIdx
        normConsStmt checkRel n ck (wordConsStmt keys.1 r.query) r.proof roSt
      if vRes.1 = true then do
        let out ← romConsAcceptReal Prod.mk
          (Conservation.pairScheme S Conservation.wordTag n) keys
          (wordROMConservationRequestToTyped d (comLen n) (rowLen n) r) accepted
        pure (encOption encBits out.1, (vRes.2, out.2))
      else
        pure (encOption encBits none, (vRes.2, accepted))
  | ⟨.leaf, arg⟩, ⟨roSt, accepted⟩ => do
      let outSt ← memoizeLeafWord d sdLen comLen n
        ((wordLeafQueryDecoder d).decode arg) roSt.1
      pure (encPair encBits encBits outSt.1, ((outSt.2, roSt.2), accepted))
  | ⟨.fs, arg⟩, ⟨roSt, accepted⟩ => do
      let outSt ← memoizeFSWord d comLen rowLen chalLen normConsStmt n
        (wordFSQueryDecoder.decode arg) roSt.2
      pure (outSt.1, ((roSt.1, outSt.2), accepted))

/-- Execute a word-level conservation adversary `A` against
`romUnextractedConservationHandlerWord` at commitment key `ck` and security parameter `n`. -/
noncomputable def runROMUnextractedConservationWord
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (S : WordSignatureScheme) (A : WordROMConservationAdversary) (n : ℕ) (ck : List Bool) :
    ProbComp (ROMConservationExecution (List Bool) (List Bool) (List Bool) (List Bool)) := do
  let keys ← S.keyGen n
  let ⟨targetCtx, _, acceptedQueries⟩ ←
    ((A n (encWordPair (keys.1, ck))).runState
      (romUnextractedConservationHandlerWord d sdLen comLen rowLen chalLen expand chalToIdx
        checkRel S n ck keys)).run (([], []), [])
  pure { publicKey := keys.1, targetCtx := targetCtx, acceptedQueries := acceptedQueries }

/-- Word-level unextracted anonymous-token conservation game in the random oracle model:
samples commitment key `ck ← BitString.sampleList n`, runs `runROMUnextractedConservationWord`,
and checks `romConservationAccept`. -/
noncomputable def romUnextractedConservationWordGame
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (S : WordSignatureScheme) (A : WordROMConservationAdversary) (n : ℕ) : ProbComp Bool := do
  let ck ← BitString.sampleList n
  let run ← runROMUnextractedConservationWord d sdLen comLen rowLen chalLen expand chalToIdx
    checkRel S A n ck
  pure (romConservationAccept run)

private theorem list_take_succ_encOption {cap : ℕ} {opt : Option (List Bool)}
    (hopt : ∀ sig, opt = some sig → sig.length ≤ cap) :
    List.take (cap + 1) (encOption encBits opt) = encOption encBits opt := by
  refine List.take_of_length_le ?_
  cases opt with
  | none => simp [encOption]
  | some sig =>
      have hlen := hopt sig rfl
      simp [encOption, encBits_apply]
      omega

private theorem wordExtractedReqTargetCom_wordConsReqToExtracted
    (q : ROMConservationQuery (List Bool) (List Bool) (List Bool))
    (w : ROMConservationWitness (List Bool) (List Bool) (List Bool)) :
    wordExtractedReqTargetCom (wordConsReqToExtracted q w) = wordConsTargetCom q := by
  cases q <;> cases w <;> rfl

private theorem wordExtractedReqTargetRefund_wordConsReqToExtracted
    (q : ROMConservationQuery (List Bool) (List Bool) (List Bool))
    (w : ROMConservationWitness (List Bool) (List Bool) (List Bool)) :
    wordExtractedReqTargetRefund (wordConsReqToExtracted q w) = wordConsTargetRefund q := by
  cases q <;> cases w <;> rfl

private theorem credit_target_eq_of_acceptRequest
    (com : List Bool → List Bool → ℕ → List Bool → List Bool)
    (tag : List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (n : ℕ) (pk : List Bool)
    (accepted :
      List (Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)))
    (req : Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (hacc : Conservation.acceptRequest com Prod.mk (Conservation.pairScheme S tag n)
      pk accepted req = true) :
    Credit.target com Prod.mk req.outputPayload.message req.outputPayload.opening =
      (wordExtractedReqTargetCom req, wordExtractedReqTargetRefund req) := by
  cases req with
  | issue r =>
      simp only [Conservation.acceptRequest, Conservation.acceptLocal, decide_eq_true_eq] at hacc
      simp only [Conservation.Request.outputPayload, Credit.target, wordExtractedReqTargetCom,
        wordExtractedReqTargetRefund, hacc]
  | spend r =>
      simp only [Conservation.acceptRequest, Conservation.acceptLocal,
        Bool.and_eq_true, decide_eq_true_eq] at hacc
      rcases hacc with ⟨⟨⟨_, hcom⟩, _⟩, _⟩
      simp only [Conservation.Request.outputPayload, Credit.target, wordExtractedReqTargetCom,
        wordExtractedReqTargetRefund, hcom]


private theorem eval_runROMUnextractedConservation_eq (d : ℕ)
    (sdLen comLen rowLen chalLen pkBound : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (S : WordSignatureScheme) (A : WordROMConservationAdversary) (n : ℕ) (ck : List Bool)
    (hpk : ∀ pk sk, (pk, sk) ∈ (S.keyGen n).eval.support → pk.length ≤ pkBound n) :
    (runROMUnextractedConservationWord d sdLen comLen rowLen chalLen expand chalToIdx checkRel
      S A n ck).eval =
    (runROMUnextractedConservation (wordExpandBit sdLen rowLen expand n)
      (wordChalToIdxBit d chalLen chalToIdx n) Prod.mk
      (wordVOLECheckRelBit d rowLen chalLen encWordROMConservationStmt checkRel n ck)
      (Conservation.pairScheme S Conservation.wordTag n)
      (romConsAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A n ck)).eval := by
  unfold runROMUnextractedConservationWord runROMUnextractedConservation
  simp only [ProbComp.eval_bind]
  refine PMF.bind_congr_on_support (S.keyGen n).eval _ _ fun keys hmem => ?_
  have hpkLen : keys.1.length ≤ pkBound n := hpk keys.1 keys.2 hmem
  simp only [romConsAdversaryToTypedBounded, hpkLen, ↓reduceIte, romConsAdversaryToTyped,
    WordROMConservationAdversary.atKey]
  rw [ProbOracleComp.eval_runState, eval_runState_simulate]
  let represent :
      WordVOLETraceState d × List (ROMConservationQuery (List Bool) (List Bool) (List Bool)) →
      Protocols.VOLE.VOLEITHTraceState d (sdLen n) (comLen n) (rowLen n)
        (ROMConservationStmt (List Bool) (List Bool) (List Bool) (List Bool))
        (List Bool) (List Bool) (List Bool) (BitString (chalLen n)) ×
        List (ROMConservationQuery (List Bool) (List Bool) (List Bool)) :=
    fun s =>
      (repWordVOLETraceState d sdLen comLen rowLen chalLen
        wordROMConservationStmtDecoder.decode n s.1, s.2)
  let inv :
      WordVOLETraceState d × List (ROMConservationQuery (List Bool) (List Bool) (List Bool)) →
      Prop :=
    fun s => WordTraceLenInv d sdLen comLen rowLen chalLen normConsStmt n s.1
  have hInv0 : inv (([], []), []) := by simp [inv, WordTraceLenInv]
  have hPres :
      ∀ (q : ROMWordOp × List Bool)
        (s : WordVOLETraceState d ×
          List (ROMConservationQuery (List Bool) (List Bool) (List Bool))),
        inv s →
          ∀ (a : List Bool)
            (s' : WordVOLETraceState d ×
              List (ROMConservationQuery (List Bool) (List Bool) (List Bool))),
            (a, s') ∈
              (romUnextractedConservationHandlerWord d sdLen comLen rowLen chalLen expand
                chalToIdx checkRel S n ck keys q s).eval.support →
            inv s' := by
    intro q ⟨roSt, accepted⟩ hs a ⟨roSt', accepted'⟩ ha
    rcases q with ⟨op, arg⟩
    cases op with
    | sign =>
        dsimp only [romUnextractedConservationHandlerWord] at ha
        rw [ProbComp.eval_bind] at ha
        rcases (PMF.mem_support_bind_iff _ _ _).mp ha with ⟨vRes, hvRes, hfin⟩
        have hsupp := voleithVerifyWord_support d sdLen comLen rowLen chalLen expand chalToIdx
          normConsStmt normConsStmt_idem checkRel n ck
          (wordConsStmt keys.1 (wordROMConservationRequestDecoder.decode arg).query)
          (wordROMConservationRequestDecoder.decode arg).proof roSt hs hvRes
        by_cases hok : vRes.1 = true
        · simp only [hok, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure] at hfin
          rcases (PMF.mem_support_bind_iff _ _ _).mp hfin with ⟨out, _, hp⟩
          have hro := congrArg (fun x => x.2.1) ((PMF.mem_support_pure_iff _ _).mp hp)
          subst hro
          exact hsupp.1
        · have hfalse : (vRes.1 = true) = False := eq_false hok
          simp only [hfalse, ite_false, ProbComp.eval_pure] at hfin
          have hro := congrArg (fun x => x.2.1) ((PMF.mem_support_pure_iff _ _).mp hfin)
          subst hro
          exact hsupp.1
    | leaf =>
        dsimp only [romUnextractedConservationHandlerWord] at ha
        rw [ProbComp.eval_bind] at ha
        rcases (PMF.mem_support_bind_iff _ _ _).mp ha with ⟨outSt, houtSt, hp⟩
        simp only [ProbComp.eval_pure] at hp
        have hro := congrArg (fun x => x.2.1) ((PMF.mem_support_pure_iff _ _).mp hp)
        subst hro
        dsimp only [inv, WordTraceLenInv] at hs ⊢
        exact ⟨(memoizeLeafWord_support d sdLen comLen n
          ((wordLeafQueryDecoder d).decode arg) roSt.1 hs.1 houtSt).1, hs.2⟩
    | fs =>
        dsimp only [romUnextractedConservationHandlerWord] at ha
        rw [ProbComp.eval_bind] at ha
        rcases (PMF.mem_support_bind_iff _ _ _).mp ha with ⟨outSt, houtSt, hp⟩
        simp only [ProbComp.eval_pure] at hp
        have hro := congrArg (fun x => x.2.1) ((PMF.mem_support_pure_iff _ _).mp hp)
        subst hro
        dsimp only [inv, WordTraceLenInv] at hs ⊢
        exact ⟨hs.1, (memoizeFSWord_support d comLen rowLen chalLen normConsStmt
          normConsStmt_idem n (wordFSQueryDecoder.decode arg) roSt.2 hs.2 houtSt).1⟩
  have hSim :
      ∀ (q : ROMWordOp × List Bool)
        (s : WordVOLETraceState d ×
          List (ROMConservationQuery (List Bool) (List Bool) (List Bool))),
        inv s →
          PMF.map (fun x => (x.1, represent x.2))
            ((romUnextractedConservationHandlerWord d sdLen comLen rowLen chalLen expand
              chalToIdx checkRel S n ck keys q s).eval) =
          ProbComp.eval
            ((((romConsWordToTypedHandler d sdLen comLen rowLen chalLen n q).runState
              (Protocols.VOLE.verifyGatedHandlerProg (wordExpandBit sdLen rowLen expand n)
                (wordChalToIdxBit d chalLen chalToIdx n)
                (fun req => { publicKey := keys.1, query := req.query })
                ROMConservationRequest.proof
                (wordVOLECheckRelBit d rowLen chalLen encWordROMConservationStmt checkRel n ck)
                none (romConsAcceptReal Prod.mk (Conservation.pairScheme S Conservation.wordTag n)
                  keys))).run (represent s))) := by
    intro q ⟨roSt, accepted⟩ hs
    rcases q with ⟨op, arg⟩
    cases op with
    | sign =>
        dsimp only [romUnextractedConservationHandlerWord, romConsWordToTypedHandler,
          Protocols.VOLE.voleithMemoizeProg, wordROMConservationRequestToTyped, represent,
          repWordVOLETraceState, normConsStmt]
        simp only [ProbOracleComp.eval_runState, ProbOracleComp.runWith_map,
          ProbOracleComp.runWith_query, ProbComp.eval_bind]
        dsimp only [Protocols.VOLE.verifyGatedHandlerProg, normConsStmt]
        have hv := eval_voleithVerifyWord_eq wordROMConservationStmtDecoder d sdLen comLen
          rowLen chalLen expand chalToIdx checkRel n ck
          (wordConsStmt keys.1 (wordROMConservationRequestDecoder.decode arg).query)
          (wordROMConservationRequestDecoder.decode arg).proof roSt hs
        have hstmt :
            wordROMConservationStmtDecoder.decode
              (wordConsStmt keys.1 (wordROMConservationRequestDecoder.decode arg).query) =
            { publicKey := keys.1,
              query := (wordROMConservationRequestDecoder.decode arg).query } := by
          dsimp only [wordConsStmt]
          exact wordROMConservationStmtDecoder.decode_enc _
        have hfun :
            (fun s => encWordROMConservationStmt s) = ⇑encWordROMConservationStmt := rfl
        rw [hstmt, hfun] at hv
        dsimp only [repWordVOLETraceState] at hv
        rw [ProbComp.eval_bind, ← hv, PMF.bind_map, Function.comp_def, PMF.map_bind,
          PMF.map_bind]
        refine congrArg (PMF.bind _) (funext fun vRes => ?_)
        by_cases hok : vRes.1 = true
        · simp only [hok, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
            PMF.pure_map, Prod.map, id_eq]
        · have hfalse : (vRes.1 = true) = False := eq_false hok
          simp only [hfalse, ite_false, ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq]
    | leaf =>
        dsimp only [romUnextractedConservationHandlerWord, romConsWordToTypedHandler,
          Protocols.VOLE.verifyGatedHandlerProg]
        simp only [ProbOracleComp.eval_runState, ProbOracleComp.runWith_map,
          ProbOracleComp.runWith_query, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind]
        simp only [Protocols.VOLE.verifyGatedHandlerProg, Protocols.VOLE.voleithMemoizeProg,
          StateT.run, OracleComp.sumHandler, RandomOracle.zoomStateT, ProbComp.eval_bind,
          ProbComp.eval_pure, represent, repWordVOLETraceState]
        have hl := eval_memoizeLeafWord_eq d sdLen comLen n
          ((wordLeafQueryDecoder d).decode arg) roSt.1
        rw [← hl]
        simp only [← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
        refine PMF.bind_congr_on_support _ _ _ fun outSt houtSt => ?_
        have hlen := memoizeLeafWord_support d sdLen comLen n
          ((wordLeafQueryDecoder d).decode arg) roSt.1 hs.1 houtSt
        dsimp only [Prod.map]
        rw [encBitString_apply, encBitString_apply, BitString.ofFn_ofList hlen.2.1,
          BitString.ofFn_ofList hlen.2.2.1]
        rfl
    | fs =>
        dsimp only [romUnextractedConservationHandlerWord, romConsWordToTypedHandler,
          Protocols.VOLE.verifyGatedHandlerProg, normConsStmt]
        simp only [ProbOracleComp.eval_runState, ProbOracleComp.runWith_map,
          ProbOracleComp.runWith_query, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind]
        simp only [Protocols.VOLE.verifyGatedHandlerProg, Protocols.VOLE.voleithMemoizeProg,
          StateT.run, OracleComp.sumHandler, RandomOracle.zoomStateT, ProbComp.eval_bind,
          ProbComp.eval_pure, represent, repWordVOLETraceState]
        have hf := eval_memoizeFSWord_eq wordROMConservationStmtDecoder d comLen rowLen chalLen n
          (wordFSQueryDecoder.decode arg) roSt.2 fun q0 d0 hmem => (hs.2 q0 d0 hmem).1
        rw [← hf]
        simp only [← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
        refine PMF.bind_congr_on_support _ _ _ fun outSt houtSt => ?_
        have hlen := memoizeFSWord_support d comLen rowLen chalLen normConsStmt
          normConsStmt_idem n (wordFSQueryDecoder.decode arg) roSt.2 hs.2 houtSt
        dsimp only [Prod.map]
        rw [encBitString_apply, BitString.ofFn_ofList hlen.2.1]
        rfl
  have hBisim := ProbOracleComp.runWith_map_state_of_invariant
    (fun q s => (romUnextractedConservationHandlerWord d sdLen comLen rowLen chalLen expand
      chalToIdx checkRel S n ck keys q s).eval)
    (fun q s => ProbComp.eval
      (((romConsWordToTypedHandler d sdLen comLen rowLen chalLen n q).runState
      (Protocols.VOLE.verifyGatedHandlerProg (wordExpandBit sdLen rowLen expand n)
        (wordChalToIdxBit d chalLen chalToIdx n)
        (fun req => { publicKey := keys.1, query := req.query }) ROMConservationRequest.proof
        (wordVOLECheckRelBit d rowLen chalLen encWordROMConservationStmt checkRel n ck)
        none (romConsAcceptReal Prod.mk (Conservation.pairScheme S Conservation.wordTag n)
          keys))).run s))
    represent inv hPres hSim (A n (encWordPair (keys.1, ck))) (([], []), []) hInv0
  have hRep0 : represent (([], []), []) = (([], []), []) := by
    simp [represent, repWordVOLETraceState, repWordLeafTrace, repWordFSTrace]
  rw [hRep0] at hBisim
  simp only [ProbComp.eval_pure]
  have hmap :
      PMF.map (fun x : List Bool ×
          WordVOLETraceState d ×
            List (ROMConservationQuery (List Bool) (List Bool) (List Bool)) =>
          ({ publicKey := keys.1, targetCtx := x.1,
             acceptedQueries := x.2.2 } :
            ROMConservationExecution (List Bool) (List Bool) (List Bool) (List Bool)))
        (ProbOracleComp.runWith
          (fun q s => (romUnextractedConservationHandlerWord d sdLen comLen rowLen chalLen expand
            chalToIdx checkRel S n ck keys q s).eval)
          (A n (encWordPair (keys.1, ck))) (([], []), [])) =
      PMF.map (fun x : List Bool ×
          Protocols.VOLE.VOLEITHTraceState d (sdLen n) (comLen n) (rowLen n)
            (ROMConservationStmt (List Bool) (List Bool) (List Bool) (List Bool))
            (List Bool) (List Bool) (List Bool) (BitString (chalLen n)) ×
            List (ROMConservationQuery (List Bool) (List Bool) (List Bool)) =>
          ({ publicKey := keys.1, targetCtx := x.1,
             acceptedQueries := x.2.2 } :
            ROMConservationExecution (List Bool) (List Bool) (List Bool) (List Bool)))
        (ProbOracleComp.runWith
          (fun q s => ProbComp.eval
            (((romConsWordToTypedHandler d sdLen comLen rowLen chalLen n q).runState
            (Protocols.VOLE.verifyGatedHandlerProg (wordExpandBit sdLen rowLen expand n)
              (wordChalToIdxBit d chalLen chalToIdx n)
              (fun req => { publicKey := keys.1, query := req.query })
              ROMConservationRequest.proof
              (wordVOLECheckRelBit d rowLen chalLen encWordROMConservationStmt checkRel n ck)
              none (romConsAcceptReal Prod.mk
                (Conservation.pairScheme S Conservation.wordTag n) keys))).run s))
          (A n (encWordPair (keys.1, ck))) (([], []), [])) := by
    rw [← hBisim, PMF.map_comp]
    rfl
  simpa only [PMF.map, Function.comp_def] using hmap

private theorem eval_runWith_romConsToExtracted_eq {State : Type}
    (d : ℕ) (sdLen comLen rowLen chalLen pkBound : ℕ → ℕ)
    (expand decWit : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (sigBound : ℕ → ℕ → ℕ)
    (A : WordROMConservationAdversary) (n : ℕ) (ck pk : List Bool)
    (hpkLen : pk.length ≤ pkBound n)
    (oracle :
      Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) →
        State → PMF (Option (List Bool) × State))
    (horacle :
      ∀ req st sig st',
        (some sig, st') ∈ (oracle req st).support →
        sig.length ≤ sigBound n
          (Conservation.wordTag (wordExtractedReqTargetCom req)
            (wordExtractedReqTargetRefund req)).length)
    (extSt : State) :
    ProbOracleComp.runWith oracle
      ((extractedAdversaryWordOfROM d sdLen comLen rowLen chalLen expand decWit chalToIdx
        checkRel sigBound A).toTyped n ck pk) extSt =
    ProbOracleComp.runWith oracle
      (extractedAdversaryOfROM (wordExpandBit sdLen rowLen expand n)
        (wordConsDecWitBit rowLen decWit n) (wordChalToIdxBit d chalLen chalToIdx n)
        (wordVOLECheckRelBit d rowLen chalLen encWordROMConservationStmt checkRel n ck)
        (romConsAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A n ck) pk)
      extSt := by
  dsimp only [Conservation.WordExtractedAdversary.toTyped, extractedAdversaryWordOfROM,
    extractedAdversaryOfROM]
  rw [eval_runWith_simulate, ProbOracleComp.runWith_map, ProbOracleComp.runWith_run_interpret]
  simp only [romConsAdversaryToTypedBounded, hpkLen, ↓reduceIte, romConsAdversaryToTyped,
    WordROMConservationAdversary.atKey]
  rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_run_interpret, eval_runWith_simulate]
  let lhsHandler :
      ROMWordOp × List Bool →
      WordVOLETraceState d × State → PMF (List Bool × (WordVOLETraceState d × State)) :=
    fun q ⟨roSt, st⟩ =>
      PMF.map (fun x => (x.1.1, (x.1.2, x.2)))
        (ProbOracleComp.runWith
          (fun r ext =>
            ProbOracleComp.runWith oracle
              (⇑(encOption encBits) <$>
                ProbOracleComp.query (Conservation.wordRequestDecoder.decode r.2))
              ext)
          (romVOLEHandlerWord d sdLen comLen rowLen chalLen normConsStmt
            (consSignBranchWord d sdLen comLen rowLen chalLen expand decWit chalToIdx checkRel
              sigBound) (n, encWordPair (pk, ck)) q roSt)
          st)
  let rhsHandler :
      ROMWordOp × List Bool →
      Protocols.VOLE.VOLEITHTraceState d (sdLen n) (comLen n) (rowLen n)
        (ROMConservationStmt (List Bool) (List Bool) (List Bool) (List Bool))
        (List Bool) (List Bool) (List Bool) (BitString (chalLen n)) × State →
      PMF (List Bool ×
        (Protocols.VOLE.VOLEITHTraceState d (sdLen n) (comLen n) (rowLen n)
          (ROMConservationStmt (List Bool) (List Bool) (List Bool) (List Bool))
          (List Bool) (List Bool) (List Bool) (BitString (chalLen n)) × State)) :=
    fun q ⟨roSt, st⟩ =>
      ProbOracleComp.runWith
        (fun qTyped s =>
          PMF.map (fun x => (x.1.1, (x.1.2, x.2)))
            (ProbOracleComp.runWith oracle
              ((consToExtractedInner (wordExpandBit sdLen rowLen expand n)
                (wordConsDecWitBit rowLen decWit n) (wordChalToIdxBit d chalLen chalToIdx n)
                (wordVOLECheckRelBit d rowLen chalLen encWordROMConservationStmt checkRel n ck)
                pk qTyped).run s.1)
              s.2))
        (romConsWordToTypedHandler d sdLen comLen rowLen chalLen n q) (roSt, st)
  let represent :
      WordVOLETraceState d × State →
      Protocols.VOLE.VOLEITHTraceState d (sdLen n) (comLen n) (rowLen n)
        (ROMConservationStmt (List Bool) (List Bool) (List Bool) (List Bool))
        (List Bool) (List Bool) (List Bool) (BitString (chalLen n)) × State :=
    fun s =>
      (repWordVOLETraceState d sdLen comLen rowLen chalLen
        wordROMConservationStmtDecoder.decode n s.1, s.2)
  let inv : WordVOLETraceState d × State → Prop :=
    fun s => WordTraceLenInv d sdLen comLen rowLen chalLen normConsStmt n s.1
  have hInv0 : inv (([], []), extSt) := by simp [inv, WordTraceLenInv]
  have hPres :
      ∀ (q : ROMWordOp × List Bool) (s : WordVOLETraceState d × State),
        inv s → ∀ (a : List Bool) (s' : WordVOLETraceState d × State),
          (a, s') ∈ (lhsHandler q s).support → inv s' := by
    intro q ⟨roSt, st⟩ hs a ⟨roSt', st'⟩ ha
    dsimp only [lhsHandler] at ha
    rcases (PMF.mem_support_map_iff _ _ _).mp ha with ⟨⟨⟨res1, ro1⟩, st1⟩, hsupp, heq⟩
    have hro1 : ro1 = roSt' := congrArg (fun p => p.2.1) heq
    subst hro1
    have hdecPair :
        (Decoder.bits.pair Decoder.bits).decode (encWordPair (pk, ck)) = (pk, ck) := by
      dsimp only [encWordPair]
      exact (Decoder.bits.pair Decoder.bits).decode_enc (pk, ck)
    rcases q with ⟨op, arg⟩
    cases op with
    | sign =>
        dsimp only [romVOLEHandlerWord, consSignBranchWord, consVerifyStep] at hsupp
        rw [ProbOracleComp.runWith_bind] at hsupp
        rcases (PMF.mem_support_bind_iff _ _ _).mp hsupp with ⟨⟨⟨vRes, _⟩, _⟩, hvMem, hfin⟩
        rw [ProbOracleComp.runWith_sample] at hvMem
        rcases (PMF.mem_support_map_iff _ _ _).mp hvMem with ⟨vSample, hvSample, hvEq⟩
        obtain ⟨hvOut, _⟩ := Prod.mk.inj hvEq
        rw [← hvOut] at hfin
        rw [hdecPair] at hvSample
        have hV := voleithVerifyWord_support d sdLen comLen rowLen chalLen expand chalToIdx
          normConsStmt normConsStmt_idem checkRel n ck
          (wordConsStmt pk (wordROMConservationRequestDecoder.decode arg).query)
          (wordROMConservationRequestDecoder.decode arg).proof roSt hs hvSample
        by_cases hok : vSample.1 = true
        · simp only [hok, ↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
            ProbOracleComp.runWith_query, PMF.bind_map] at hfin
          rcases (PMF.mem_support_bind_iff _ _ _).mp hfin with ⟨⟨_, stOracle⟩, _, hfin2⟩
          simp only [ProbOracleComp.runWith_pure, Function.comp_def, Prod.map,
            PMF.mem_support_pure_iff] at hfin2
          obtain ⟨_, hroFinal⟩ := Prod.mk.inj (Prod.mk.inj hfin2).1
          rw [hroFinal]
          exact hV.1
        · have hfalse : (vSample.1 = true) = False := eq_false hok
          simp only [hfalse, ite_false, ProbOracleComp.runWith_pure,
            PMF.mem_support_pure_iff] at hfin
          obtain ⟨_, hroFinal⟩ := Prod.mk.inj (Prod.mk.inj hfin).1
          rw [hroFinal]
          exact hV.1
    | leaf =>
        dsimp only [romVOLEHandlerWord] at hsupp
        rw [ProbOracleComp.runWith_bind] at hsupp
        rcases (PMF.mem_support_bind_iff _ _ _).mp hsupp with ⟨⟨outSt, _⟩, h1, h2⟩
        simp only [ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure,
          PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at h1 h2
        rcases h1 with ⟨oSample, hoSample, hoEq⟩
        obtain ⟨h11, _⟩ := Prod.mk.inj hoEq
        rw [← h11] at h2
        obtain ⟨_, hroEq⟩ := Prod.mk.inj (Prod.mk.inj h2).1
        rw [hroEq]
        dsimp only [inv, WordTraceLenInv] at hs ⊢
        exact ⟨(memoizeLeafWord_support d sdLen comLen n
          ((wordLeafQueryDecoder d).decode arg) roSt.1 hs.1 hoSample).1, hs.2⟩
    | fs =>
        dsimp only [romVOLEHandlerWord] at hsupp
        rw [ProbOracleComp.runWith_bind] at hsupp
        rcases (PMF.mem_support_bind_iff _ _ _).mp hsupp with ⟨⟨outSt, _⟩, h1, h2⟩
        simp only [ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure,
          PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at h1 h2
        rcases h1 with ⟨oSample, hoSample, hoEq⟩
        obtain ⟨h11, _⟩ := Prod.mk.inj hoEq
        rw [← h11] at h2
        obtain ⟨_, hroEq⟩ := Prod.mk.inj (Prod.mk.inj h2).1
        rw [hroEq]
        dsimp only [inv, WordTraceLenInv] at hs ⊢
        exact ⟨hs.1, (memoizeFSWord_support d comLen rowLen chalLen normConsStmt
          normConsStmt_idem n (wordFSQueryDecoder.decode arg) roSt.2 hs.2 hoSample).1⟩
  have hSim :
      ∀ (q : ROMWordOp × List Bool) (s : WordVOLETraceState d × State),
        inv s →
          PMF.map (fun x => (x.1, represent x.2)) (lhsHandler q s) =
          rhsHandler q (represent s) := by
    intro q ⟨roSt, st⟩ hs
    rcases q with ⟨op, arg⟩
    cases op with
    | sign =>
        dsimp only [lhsHandler, rhsHandler, romVOLEHandlerWord, consSignBranchWord, consVerifyStep,
          romConsWordToTypedHandler, consToExtractedInner, StateT.run,
          wordROMConservationRequestToTyped, represent, repWordVOLETraceState, normConsStmt]
        simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
          ProbOracleComp.runWith_query, ProbOracleComp.runWith_sample,
          PMF.map_bind, PMF.bind_map, Function.comp_def]
        have hdecPair :
            (Decoder.bits.pair Decoder.bits).decode (encWordPair (pk, ck)) = (pk, ck) := by
          dsimp only [encWordPair]
          exact (Decoder.bits.pair Decoder.bits).decode_enc (pk, ck)
        rw [hdecPair]
        dsimp only
        have hv := eval_voleithVerifyWord_eq wordROMConservationStmtDecoder d sdLen comLen rowLen
          chalLen expand chalToIdx checkRel n ck
          (wordConsStmt pk (wordROMConservationRequestDecoder.decode arg).query)
          (wordROMConservationRequestDecoder.decode arg).proof roSt hs
        have hstmt :
            wordROMConservationStmtDecoder.decode
              (wordConsStmt pk (wordROMConservationRequestDecoder.decode arg).query) =
            { publicKey := pk,
              query := (wordROMConservationRequestDecoder.decode arg).query } := by
          dsimp only [wordConsStmt]
          exact wordROMConservationStmtDecoder.decode_enc _
        have hfun :
            (fun s => encWordROMConservationStmt s) = ⇑encWordROMConservationStmt := rfl
        rw [hstmt, hfun] at hv
        dsimp only [repWordVOLETraceState, StateT.run] at hv
        rw [← hv, PMF.bind_map, Function.comp_def]
        refine congrArg (PMF.bind _) (funext fun vRes => ?_)
        by_cases hok : vRes.1 = true
        · simp only [hok, ↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
            ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.map_bind, PMF.bind_map,
            Function.comp_def]
          have hwit :
              wordROMConservationWitnessDecoder.decode
                (extractWitnessBitsFromTrace d sdLen comLen rowLen expand decWit n roSt.1
                  (wordROMConservationRequestDecoder.decode arg).proof) =
              Protocols.VOLE.extractWitnessFromTrace (wordExpandBit sdLen rowLen expand n)
                (wordConsDecWitBit rowLen decWit n)
                (repWordLeafTrace d (sdLen n) (comLen n) roSt.1)
                (wordProofToTyped d (comLen n) (rowLen n)
                  (wordROMConservationRequestDecoder.decode arg).proof) :=
            extractWitnessBitsFromTrace_eq d sdLen comLen rowLen expand
              (fun m bs => wordROMConservationWitnessDecoder.decode (decWit m bs)) n roSt.1
              (wordROMConservationRequestDecoder.decode arg).proof
          have hreqEq := wordConsReqToExtracted_eq
            ({ query := (wordROMConservationRequestDecoder.decode arg).query,
               proof := wordProofToTyped d (comLen n) (rowLen n)
                 (wordROMConservationRequestDecoder.decode arg).proof } :
              ROMConservationRequest (List Bool) (List Bool) (List Bool) d (comLen n) (rowLen n)
                (List Bool) (List Bool) (List Bool))
            (Protocols.VOLE.extractWitnessFromTrace (wordExpandBit sdLen rowLen expand n)
              (wordConsDecWitBit rowLen decWit n)
              (repWordLeafTrace d (sdLen n) (comLen n) roSt.1)
              (wordProofToTyped d (comLen n) (rowLen n)
                (wordROMConservationRequestDecoder.decode arg).proof))
          have hdecReq :
              Conservation.wordRequestDecoder.decode
                (Conservation.encWordRequest
                  (wordConsReqToExtracted (wordROMConservationRequestDecoder.decode arg).query
                    (wordROMConservationWitnessDecoder.decode
                      (extractWitnessBitsFromTrace d sdLen comLen rowLen expand decWit n roSt.1
                        (wordROMConservationRequestDecoder.decode arg).proof)))) =
              wordConsReqToExtracted (wordROMConservationRequestDecoder.decode arg).query
                (wordROMConservationWitnessDecoder.decode
                  (extractWitnessBitsFromTrace d sdLen comLen rowLen expand decWit n roSt.1
                    (wordROMConservationRequestDecoder.decode arg).proof)) :=
            Conservation.wordRequestDecoder.decode_enc _
          rw [hdecReq, hwit, hreqEq]
          refine PMF.ext fun z => ?_
          have hsuppBind :
              ∀ p ∈ (oracle
                (romConservationToExtractedRequest
                  { query := (wordROMConservationRequestDecoder.decode arg).query,
                    proof := wordProofToTyped d (comLen n) (rowLen n)
                      (wordROMConservationRequestDecoder.decode arg).proof }
                  (Protocols.VOLE.extractWitnessFromTrace (wordExpandBit sdLen rowLen expand n)
                    (wordConsDecWitBit rowLen decWit n)
                    (repWordLeafTrace d (sdLen n) (comLen n) roSt.1)
                    (wordProofToTyped d (comLen n) (rowLen n)
                      (wordROMConservationRequestDecoder.decode arg).proof))) st).support,
                List.take
                    (sigBound n
                      (Conservation.wordTag
                        (wordConsTargetCom (wordROMConservationRequestDecoder.decode arg).query)
                        (wordConsTargetRefund
                          (wordROMConservationRequestDecoder.decode arg).query)).length + 1)
                    (encOption encBits p.1) =
                  encOption encBits p.1 := by
            intro p hp
            refine list_take_succ_encOption fun sig hsig => ?_
            rw [show p = (some sig, p.2) from Prod.ext hsig rfl] at hp
            have hle := horacle _ st sig p.2 hp
            rw [← hreqEq, wordExtractedReqTargetCom_wordConsReqToExtracted,
              wordExtractedReqTargetRefund_wordConsReqToExtracted] at hle
            exact hle
          simp only [PMF.bind_apply, PMF.pure_map, Prod.map, id_eq]
          refine tsum_congr fun p => ?_
          by_cases hp :
              p ∈ (oracle
                (romConservationToExtractedRequest
                  { query := (wordROMConservationRequestDecoder.decode arg).query,
                    proof := wordProofToTyped d (comLen n) (rowLen n)
                      (wordROMConservationRequestDecoder.decode arg).proof }
                  (Protocols.VOLE.extractWitnessFromTrace (wordExpandBit sdLen rowLen expand n)
                    (wordConsDecWitBit rowLen decWit n)
                    (repWordLeafTrace d (sdLen n) (comLen n) roSt.1)
                    (wordProofToTyped d (comLen n) (rowLen n)
                      (wordROMConservationRequestDecoder.decode arg).proof))) st).support
          · rw [hsuppBind p hp]
          · have hz :
                (oracle
                  (romConservationToExtractedRequest
                    { query := (wordROMConservationRequestDecoder.decode arg).query,
                      proof := wordProofToTyped d (comLen n) (rowLen n)
                        (wordROMConservationRequestDecoder.decode arg).proof }
                    (Protocols.VOLE.extractWitnessFromTrace (wordExpandBit sdLen rowLen expand n)
                      (wordConsDecWitBit rowLen decWit n)
                      (repWordLeafTrace d (sdLen n) (comLen n) roSt.1)
                      (wordProofToTyped d (comLen n) (rowLen n)
                        (wordROMConservationRequestDecoder.decode arg).proof))) st) p = 0 := by
              simpa [PMF.mem_support_iff] using hp
            simp [hz]
        · have hfalse : (vRes.1 = true) = False := eq_false hok
          simp only [hfalse, ite_false, ProbOracleComp.runWith_pure, PMF.pure_map]
          rfl
    | leaf =>
        dsimp only [lhsHandler, rhsHandler, romVOLEHandlerWord, romConsWordToTypedHandler,
          represent, repWordVOLETraceState]
        simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
          ProbOracleComp.runWith_sample, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
          PMF.map_bind]
        simp only [StateT.run, consToExtractedInner, Protocols.VOLE.voleithMemoizeProg,
          OracleComp.sumHandler, RandomOracle.zoomStateT, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, PMF.map_bind,
          PMF.bind_map, Function.comp_def]
        simp only [ProbComp.eval_bind, ProbComp.eval_pure]
        have hl := eval_memoizeLeafWord_eq d sdLen comLen n
          ((wordLeafQueryDecoder d).decode arg) roSt.1
        rw [← hl]
        simp only [← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind, Function.comp_def,
          Prod.map]
        refine PMF.bind_congr_on_support _ _ _ fun outSt houtSt => ?_
        have hlen := memoizeLeafWord_support d sdLen comLen n
          ((wordLeafQueryDecoder d).decode arg) roSt.1 hs.1 houtSt
        rw [encBitString_apply, encBitString_apply, BitString.ofFn_ofList hlen.2.1,
          BitString.ofFn_ofList hlen.2.2.1]
        rfl
    | fs =>
        dsimp only [lhsHandler, rhsHandler, romVOLEHandlerWord, romConsWordToTypedHandler,
          represent, repWordVOLETraceState, normConsStmt]
        simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
          ProbOracleComp.runWith_sample, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
          PMF.map_bind]
        simp only [StateT.run, consToExtractedInner, Protocols.VOLE.voleithMemoizeProg,
          OracleComp.sumHandler, RandomOracle.zoomStateT, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, PMF.map_bind,
          PMF.bind_map, Function.comp_def]
        simp only [ProbComp.eval_bind, ProbComp.eval_pure]
        have hf := eval_memoizeFSWord_eq wordROMConservationStmtDecoder d comLen rowLen chalLen n
          (wordFSQueryDecoder.decode arg) roSt.2 fun q0 d0 hmem => (hs.2 q0 d0 hmem).1
        rw [← hf]
        simp only [← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind, Function.comp_def,
          Prod.map]
        refine PMF.bind_congr_on_support _ _ _ fun outSt houtSt => ?_
        have hlen := memoizeFSWord_support d comLen rowLen chalLen normConsStmt
          normConsStmt_idem n (wordFSQueryDecoder.decode arg) roSt.2 hs.2 houtSt
        rw [encBitString_apply, BitString.ofFn_ofList hlen.2.1]
        rfl
  have hBisim := ProbOracleComp.runWith_map_state_of_invariant lhsHandler rhsHandler represent inv
    hPres hSim (A n (encWordPair (pk, ck))) (([], []), extSt) hInv0
  have hRep0 : represent (([], []), extSt) = (([], []), extSt) := by
    simp [represent, repWordVOLETraceState, repWordLeafTrace, repWordFSTrace]
  rw [hRep0] at hBisim
  rw [← hBisim]
  simp only [PMF.map_comp, Function.comp_def]
  rfl

private theorem eval_runWith_noteForger_romConsToExtracted_eq {State : Type}
    (d : ℕ) (sdLen comLen rowLen chalLen pkBound : ℕ → ℕ)
    (expand decWit : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (sigBound : ℕ → ℕ → ℕ)
    (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (A : WordROMConservationAdversary) (n : ℕ) (ck pk : List Bool)
    (hpkLen : pk.length ≤ pkBound n)
    (oracle :
      Payload (Credit.Note (List Bool) (List Bool)) (List Bool) →
        State → PMF (List Bool × State))
    (horacle :
      ∀ payload st sig st',
        (sig, st') ∈ (oracle payload st).support →
        sig.length ≤ sigBound n
          (Conservation.wordTag
            (Conservation.wordNoteCom H n ck payload.message.nullifier payload.message.context
              payload.message.credit payload.opening)
            payload.message.refund).length)
    (extSt : State) :
    ProbOracleComp.runWith oracle
      (Conservation.noteForger (Conservation.wordNoteCom H n ck) Prod.mk
        (Conservation.pairScheme S Conservation.wordTag n)
        ((extractedAdversaryWordOfROM d sdLen comLen rowLen chalLen expand decWit chalToIdx
          checkRel sigBound A).toTyped n ck) pk) extSt =
    ProbOracleComp.runWith oracle
      (Conservation.noteForger (Conservation.wordNoteCom H n ck) Prod.mk
        (Conservation.pairScheme S Conservation.wordTag n)
        (extractedAdversaryOfROM (wordExpandBit sdLen rowLen expand n)
          (wordConsDecWitBit rowLen decWit n) (wordChalToIdxBit d chalLen chalToIdx n)
          (wordVOLECheckRelBit d rowLen chalLen encWordROMConservationStmt checkRel n ck)
          (romConsAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A n ck)) pk)
      extSt := by
  dsimp only [Conservation.noteForger]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_run_interpret]
  let liftedOracle :
      Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) →
        List (Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) ×
          State →
        PMF (Option (List Bool) ×
          (List (Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) ×
            State)) :=
    fun req s =>
      PMF.map (fun x => (x.1.1, (x.1.2, x.2)))
        (ProbOracleComp.runWith oracle
          ((Conservation.noteForgerHandler (Conservation.wordNoteCom H n ck) Prod.mk
            (Conservation.pairScheme S Conservation.wordTag n) pk req).run s.1)
          s.2)
  have horacle' :
      ∀ req s sig s',
        (some sig, s') ∈ (liftedOracle req s).support →
        sig.length ≤ sigBound n
          (Conservation.wordTag (wordExtractedReqTargetCom req)
            (wordExtractedReqTargetRefund req)).length := by
    intro req ⟨accepted, st⟩ sig s' hmem
    simp only [liftedOracle, Conservation.noteForgerHandler, StateT.run,
      PMF.mem_support_map_iff] at hmem
    rcases hmem with ⟨⟨⟨optSig, acc'⟩, st'⟩, hsupp0, heq0⟩
    obtain ⟨hsome, _⟩ := Prod.mk.inj heq0
    change optSig = some sig at hsome
    subst hsome
    split_ifs at hsupp0 with hacc
    · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        ProbOracleComp.runWith_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hsupp0
      rcases hsupp0 with ⟨⟨sig', st1⟩, hsupp, heq⟩
      obtain ⟨hsigEq, _⟩ := Prod.mk.inj (Prod.mk.inj heq).1
      obtain rfl := Option.some.inj hsigEq
      have hlen := horacle req.outputPayload st sig st1 hsupp
      have hct := credit_target_eq_of_acceptRequest (Conservation.wordNoteCom H n ck)
        Conservation.wordTag S n pk accepted req hacc
      dsimp only [Credit.target] at hct
      obtain ⟨hc, ht⟩ := Prod.mk.inj hct
      rw [hc, ht] at hlen
      exact hlen
    · simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hsupp0
      have hnone := (Prod.mk.inj (Prod.mk.inj hsupp0).1).1
      cases hnone
  have hExt := eval_runWith_romConsToExtracted_eq d sdLen comLen rowLen chalLen pkBound
    expand decWit chalToIdx checkRel sigBound A n ck pk hpkLen liftedOracle horacle' ([], extSt)
  rw [hExt]

private theorem eval_eufCmaExperiment_romConsToExtracted_eq
    (d : ℕ) (sdLen comLen rowLen chalLen pkBound : ℕ → ℕ)
    (expand decWit : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (sigBound : ℕ → ℕ → ℕ) (S : WordSignatureScheme)
    (hsigBound : ∀ n pk sk, (pk, sk) ∈ (S.keyGen n).eval.support →
      ∀ msg sig, sig ∈ (S.sign sk msg).eval.support → sig.length ≤ sigBound n msg.length)
    (hpk : ∀ n pk sk, (pk, sk) ∈ (S.keyGen n).eval.support → pk.length ≤ pkBound n)
    (H : List Bool → List Bool → List Bool)
    (A : WordROMConservationAdversary) (n : ℕ) (ck : List Bool) :
    ((Conservation.pairScheme S Conservation.wordTag n).eufCmaExperiment
      (targetForger (Credit.target (Conservation.wordNoteCom H n ck) Prod.mk)
        (Conservation.noteForger (Conservation.wordNoteCom H n ck) Prod.mk
          (Conservation.pairScheme S Conservation.wordTag n)
          ((extractedAdversaryWordOfROM d sdLen comLen rowLen chalLen expand decWit chalToIdx
            checkRel sigBound A).toTyped n ck)))).eval =
    ((Conservation.pairScheme S Conservation.wordTag n).eufCmaExperiment
      (targetForger (Credit.target (Conservation.wordNoteCom H n ck) Prod.mk)
        (Conservation.noteForger (Conservation.wordNoteCom H n ck) Prod.mk
          (Conservation.pairScheme S Conservation.wordTag n)
          (extractedAdversaryOfROM (wordExpandBit sdLen rowLen expand n)
            (wordConsDecWitBit rowLen decWit n) (wordChalToIdxBit d chalLen chalToIdx n)
            (wordVOLECheckRelBit d rowLen chalLen encWordROMConservationStmt checkRel n ck)
            (romConsAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A
              n ck))))).eval := by
  dsimp only [Signature.Scheme.eufCmaExperiment, forgeExperiment]
  simp only [ProbComp.eval_bind]
  refine PMF.bind_congr_on_support (S.keyGen n).eval _ _ fun keys hmem => ?_
  have hpkLen := hpk n keys.1 keys.2 hmem
  refine congrArg (fun x : PMF _ => x.bind _) ?_
  simp only [ProbOracleComp.runLogWith, ProbOracleComp.eval_runState, targetForger,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.logOracle,
    eval_runWith_simulate]
  refine congrArg (PMF.map _) ?_
  refine eval_runWith_noteForger_romConsToExtracted_eq d sdLen comLen rowLen chalLen pkBound
    expand decWit chalToIdx checkRel sigBound S H A n ck keys.1 hpkLen
    (fun payload log =>
      (match Signer.ofSign (Conservation.pairScheme S Conservation.wordTag n).sign keys.2 log
        (Credit.target (Conservation.wordNoteCom H n ck) Prod.mk payload.message
          payload.opening) with
      | some m =>
          (fun sig =>
            (sig, log ++ [(Credit.target (Conservation.wordNoteCom H n ck) Prod.mk
              payload.message payload.opening, sig)])) <$>
            m
      | none => pure (default, log)).eval)
    (fun payload log sig log' hsupp => by
      cases hopt : Signer.ofSign (Conservation.pairScheme S Conservation.wordTag n).sign keys.2 log
          (Credit.target (Conservation.wordNoteCom H n ck) Prod.mk payload.message
            payload.opening) with
      | none =>
          simp only [hopt, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsupp
          obtain ⟨rfl, _⟩ := Prod.mk.inj hsupp
          exact Nat.zero_le _
      | some m =>
          rw [hopt] at hsupp
          dsimp only at hsupp
          rw [ProbComp.eval_map] at hsupp
          rcases (PMF.mem_support_map_iff _ _ _).mp hsupp with ⟨sig', hsig', heq⟩
          obtain ⟨rfl, _⟩ := Prod.mk.inj heq
          dsimp only [Signer.ofSign, Conservation.pairScheme, Credit.target] at hopt
          have hmEq := Option.some.inj hopt
          rw [← hmEq] at hsig'
          exact hsigBound n keys.1 keys.2 hmem _ sig' hsig')
    []

private theorem eval_bindingReduction_romConsToExtracted_eq {K : Type}
    (d : ℕ) (sdLen comLen rowLen chalLen pkBound : ℕ → ℕ)
    (expand decWit : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (sigBound : ℕ → ℕ → ℕ) (S : WordSignatureScheme)
    (hsigBound : ∀ n pk sk, (pk, sk) ∈ (S.keyGen n).eval.support →
      ∀ msg sig, sig ∈ (S.sign sk msg).eval.support → sig.length ≤ sigBound n msg.length)
    (hpk : ∀ n pk sk, (pk, sk) ∈ (S.keyGen n).eval.support → pk.length ≤ pkBound n)
    (H : List Bool → List Bool → List Bool)
    (A : WordROMConservationAdversary) (n : ℕ) (ck : List Bool) (k : K) :
    (Conservation.commitmentBindingReduction (Conservation.wordNoteCom H n ck)
      (Conservation.pairScheme S Conservation.wordTag n)
      ((extractedAdversaryWordOfROM d sdLen comLen rowLen chalLen expand decWit chalToIdx
        checkRel sigBound A).toTyped n ck) k).eval =
    (Conservation.commitmentBindingReduction (Conservation.wordNoteCom H n ck)
      (Conservation.pairScheme S Conservation.wordTag n)
      (extractedAdversaryOfROM (wordExpandBit sdLen rowLen expand n)
        (wordConsDecWitBit rowLen decWit n) (wordChalToIdxBit d chalLen chalToIdx n)
        (wordVOLECheckRelBit d rowLen chalLen encWordROMConservationStmt checkRel n ck)
        (romConsAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A n ck)) k).eval := by
  rw [Conservation.commitmentBindingReduction_eq, Conservation.commitmentBindingReduction_eq]
  simp only [bindingReduction, runExtracted, ProbComp.eval_map, ProbComp.eval_bind]
  refine congrArg (PMF.map _) (congrArg (PMF.map _)
    (PMF.bind_congr_on_support (S.keyGen n).eval _ _ fun keys hmem => ?_))
  have hpkLen := hpk n keys.1 keys.2 hmem
  refine congrArg (fun x : PMF _ => x.bind _) ?_
  simp only [← ProbOracleComp.runLogWith_some, ProbOracleComp.runLogWith,
    ProbOracleComp.eval_runState, ProbOracleComp.logOracle, ProbComp.eval_map]
  exact eval_runWith_noteForger_romConsToExtracted_eq d sdLen comLen rowLen chalLen pkBound
    expand decWit chalToIdx checkRel sigBound S H A n ck keys.1 hpkLen
    (fun payload log =>
      PMF.map (fun sig => (sig, log ++ [(payload, sig)]))
        ((Conservation.pairScheme S Conservation.wordTag n).sign keys.2
          (Credit.target (Conservation.wordNoteCom H n ck) Prod.mk payload.message
            payload.opening)).eval)
    (fun payload log sig log' hsupp => by
      dsimp only [Conservation.pairScheme, Credit.target] at hsupp
      rcases (PMF.mem_support_map_iff _ _ _).mp hsupp with ⟨sig', hsig', heq⟩
      obtain ⟨rfl, _⟩ := Prod.mk.inj heq
      exact hsigBound n keys.1 keys.2 hmem _ sig' hsig')
    []

private theorem eval_eufCmaGame_sampledConservationForger_eq'
    (S : WordSignatureScheme) (sigBound : ℕ → ℕ → ℕ)
    (hsigBound : ∀ n pk sk, (pk, sk) ∈ (S.keyGen n).eval.support →
      ∀ msg sig, sig ∈ (S.sign sk msg).eval.support → sig.length ≤ sigBound n msg.length)
    (H : List Bool → List Bool → List Bool)
    (A : Conservation.WordExtractedAdversary) (n : ℕ) :
    (S.eufCmaGame (Conservation.sampledConservationForger sigBound H S A) n).eval =
    (BitString.sampleList n).eval.bind fun ck =>
      ((Conservation.pairScheme S Conservation.wordTag n).eufCmaExperiment
        (targetForger (Credit.target (Conservation.wordNoteCom H n ck) Prod.mk)
          (Conservation.noteForger (Conservation.wordNoteCom H n ck) Prod.mk
            (Conservation.pairScheme S Conservation.wordTag n) (A.toTyped n ck)))).eval := by
  dsimp only [WordSignatureScheme.eufCmaGame, Conservation.sampledConservationForger]
  simp only [ProbComp.eval_bind]
  have hswap : ∀ a : List Bool × List Bool,
      (((OracleComp.interpret (OracleComp.sumHandler
          (fun k => StateT.lift (ProbComp.unifFin k)) (S.signingOracle a.2))
          (ProbOracleComp.sample (BitString.sampleList n) >>= fun ck =>
            targetForgerWordOf Conservation.creditNoteDecoder sigBound
              (Conservation.noteTarget (Conservation.wordNoteCom H) Conservation.wordTag)
              (Conservation.noteForgerWord sigBound (Conservation.wordNoteCom H)
                Conservation.wordTag S A) n (a.1, ck))).run []).eval.bind
          fun a_1 =>
            (pure (!a_1.2.contains a_1.1.1 && S.verify a.1 a_1.1.1 a_1.1.2) : ProbComp Bool).eval) =
      (BitString.sampleList n).eval.bind fun ck =>
        (((OracleComp.interpret (OracleComp.sumHandler
            (fun k => StateT.lift (ProbComp.unifFin k)) (S.signingOracle a.2))
            (targetForgerWordOf Conservation.creditNoteDecoder sigBound
              (Conservation.noteTarget (Conservation.wordNoteCom H) Conservation.wordTag)
              (Conservation.noteForgerWord sigBound (Conservation.wordNoteCom H)
                Conservation.wordTag S A) n (a.1, ck))).run []).eval.bind
            fun a_1 =>
              (pure (!a_1.2.contains a_1.1.1 &&
                S.verify a.1 a_1.1.1 a_1.1.2) : ProbComp Bool).eval) := by
    intro a
    change (((ProbOracleComp.runState _ (S.signingOracle a.2)).run []).eval.bind _) = _
    rw [ProbOracleComp.eval_runState, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      PMF.bind_map, Function.comp_def, PMF.bind_bind]
    refine congrArg (PMF.bind (BitString.sampleList n).eval) (funext fun ck => ?_)
    change (ProbOracleComp.runWith _ _ [] |>.bind _) = _
    rw [← ProbOracleComp.eval_runState]
    rfl
  simp_rw [hswap]
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind (BitString.sampleList n).eval) (funext fun ck => ?_)
  rw [← Conservation.eval_eufCmaGame_noteForgerWord_eq S sigBound hsigBound
    (Conservation.wordNoteCom H) Conservation.wordTag Conservation.wordTag_injective A n ck]
  dsimp only [WordSignatureScheme.eufCmaGame]
  simp only [ProbComp.eval_bind]

/-- Word-level ROM anonymous-token conservation theorem: if `S` is EUF-CMA, `H` is PPT and
collision-resistant, and the VOLE-in-the-head protocol satisfies negligible commitment length and
relational soundness error against `romConservationRel`, then any PPT ROM adversary has negligible
advantage in `romUnextractedConservationWordGame`. -/
theorem negligible_romUnextractedConservationWordGame
    (S : WordSignatureScheme) (hS : S.EUFCMA)
    (H : List Bool → List Bool → List Bool)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encPair encBits encBits) encBits)
    (hHCR : CollisionResistant H)
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (hsdLen : ComputableInPolyTime sdLen encUnary encUnary)
    (hcomLen : ComputableInPolyTime comLen encUnary encUnary)
    (hrowLen : ComputableInPolyTime rowLen encUnary encUnary)
    (hchalLen : ComputableInPolyTime chalLen encUnary encUnary)
    (hcomNeg : Negligible fun n => (2 ^ comLen n)⁻¹)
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
      (encPair encParamInput (encPair encBits (encPair (encWordCols d)
        encVOLECheckTail))) encBool)
    {ε_rel : ℕ → ℝ≥0} (hRelNeg : Negligible ε_rel)
    (hSound : ∀ n ck,
      Protocols.VOLE.VOLEITHSoundnessError (wordConsDecWitBit rowLen decWit n)
        (wordChalToIdxBit d chalLen chalToIdx n)
        (romConservationRel (Conservation.wordNoteCom H n ck) Prod.mk
          (Conservation.pairScheme S Conservation.wordTag n))
        (wordVOLECheckRelBit d rowLen chalLen encWordROMConservationStmt checkRel n ck)
        (ε_rel n))
    (A : WordROMConservationAdversary) (hA : IsOraclePPT encBits A) :
    Negligible fun n =>
      Game.succProbability
        (romUnextractedConservationWordGame d sdLen comLen rowLen chalLen expand chalToIdx
          checkRel S A n).eval := by
  obtain ⟨cpk, dpk, hpkRaw⟩ := S.keyGen_ppt.length_le
  let pkBound : ℕ → ℕ := fun n => cpk * (n + 1) ^ dpk
  have hpk : ∀ n pk sk, (pk, sk) ∈ (S.keyGen n).eval.support → pk.length ≤ pkBound n := by
    intro n pk sk hmem
    have hle := hpkRaw n (pk, sk) hmem
    simp only [length_encPair, encBits_apply, encUnary_apply, List.length_replicate] at hle
    exact le_trans (by omega) hle
  have hsk : ∀ n pk sk, (pk, sk) ∈ (S.keyGen n).eval.support → sk.length ≤ pkBound n := by
    intro n pk sk hmem
    have hle := hpkRaw n (pk, sk) hmem
    simp only [length_encPair, encBits_apply, encUnary_apply, List.length_replicate] at hle
    exact le_trans (by omega) hle
  obtain ⟨sc, sd, hsigRaw⟩ := S.sign_ppt.length_le
  let sigBound : ℕ → ℕ → ℕ := fun n mLen => sc * (2 * pkBound n + 1 + mLen + 1) ^ sd
  have hsigBound :
      ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) encNatPair encUnary := by
    have h1 := ComputableInPolyTime.fst encUnary encUnary
    have h2 := ComputableInPolyTime.snd encUnary encUnary
    have hpkPoly : ComputableInPolyTime (fun p : ℕ × ℕ => pkBound p.1) encNatPair encUnary :=
      ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const cpk).prod
        ((ComputableInPolyTime.unary_pow dpk).comp
          (ComputableInPolyTime.unary_add.comp (h1.prod (ComputableInPolyTime.const 1)))))
    have hInner := ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.unary_mul.comp
            ((ComputableInPolyTime.const 2).prod hpkPoly)).prod
            (ComputableInPolyTime.const 1))).prod h2)).prod
        (ComputableInPolyTime.const 1))
    exact ComputableInPolyTime.unary_mul.comp
      ((ComputableInPolyTime.const sc).prod ((ComputableInPolyTime.unary_pow sd).comp hInner))
  have hsigBoundLen :
      ∀ n pk sk, (pk, sk) ∈ (S.keyGen n).eval.support →
        ∀ msg sig, sig ∈ (S.sign sk msg).eval.support → sig.length ≤ sigBound n msg.length := by
    intro n pk sk hkeys msg sig hsig
    have hle := hsigRaw (sk, msg) sig hsig
    have hskLe := hsk n pk sk hkeys
    simp only [length_encPair, encBits_apply] at hle
    refine le_trans hle (Nat.mul_le_mul_left sc (Nat.pow_le_pow_left ?_ sd))
    omega
  let Aext :=
    extractedAdversaryWordOfROM d sdLen comLen rowLen chalLen expand decWit chalToIdx checkRel
      sigBound A
  have hAext : IsOraclePPT encBits Aext :=
    isOraclePPT_extractedAdversaryWordOfROM d sdLen comLen rowLen chalLen hsdLen hcomLen hrowLen
      hchalLen expand decWit hexpand hdecWit chalToIdx hchalToIdx checkRel hcheckRel sigBound
      hsigBound A hA
  have hForgerPPT :
      IsOraclePPT (encPair encBits encBits)
        (Conservation.sampledConservationForger sigBound H S Aext) :=
    Conservation.isOraclePPT_sampledConservationForger hsigBound hH S hAext
  have hFinderPPT :
      IsPPTOn (encPair encUnary encBits) (encPair encBits encBits)
        (fun p => Conservation.noteCollisionFinder sigBound S H Aext p.1 p.2) :=
    Conservation.isPPT_noteCollisionFinder hsigBound S hH hAext
  have hForgeNeg :
      Negligible fun n =>
        Game.succProbability
          (S.eufCmaGame (Conservation.sampledConservationForger sigBound H S Aext) n).eval := by
    simpa [Game.advantage] using hS _ hForgerPPT
  have hCollNeg :
      Negligible fun n =>
        Game.succProbability
          (collisionGameFor (fun m => (BitString.sampleList m).eval) H (fun _ _ _ => true)
            (Conservation.noteCollisionFinder sigBound S H Aext) n) := by
    simpa [Game.advantage] using hHCR _ hFinderPPT
  obtain ⟨cq, dq, hqRaw⟩ := hA.query_bounds
  let qBound : ℕ → ℕ := fun n => cq * (n + (2 * pkBound n + 1 + n) + 2) ^ dq
  have hqPoly : PolynomiallyBounded qBound := by fun_prop
  have hcb :
      ∀ n ck pk, ck.length = n → pk.length ≤ pkBound n →
        (OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) fun _ => 0))
          (romConsAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A n ck pk)
          (qBound n) ∧
         OracleComp.IsCostBounded
          (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) Protocols.VOLE.voleithLeafCost))
          (romConsAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A n ck pk)
          (qBound n) ∧
         OracleComp.IsCostBounded
          (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) Protocols.VOLE.voleithFSCost))
          (romConsAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A n ck pk)
          (qBound n)) := by
    intro n ck pk hck hpkLen
    refine isCostBounded_romConsAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A n ck
      (qBound n) (fun pk' hpk' => ?_) pk
    have hqb := (hqRaw n (encWordPair (pk', ck))).1
    dsimp only [WordROMConservationAdversary.atKey]
    refine hqb.mono ?_
    simp only [encWordPair, length_encPair, encBits_apply, hck]
    exact Nat.mul_le_mul_left cq (Nat.pow_le_pow_left (by omega) dq)
  have hKSPoly :
      PolynomiallyBounded fun n =>
        (qBound n + qBound n * (2 ^ d - 1)) *
          (qBound n + qBound n * (2 ^ d - 1) + 2 ^ d * (qBound n + qBound n)) := by
    fun_prop
  have hKSNeg :
      Negligible fun n =>
        Protocols.VOLE.voleithKSBound d (comLen n) (qBound n + qBound n * (2 ^ d - 1))
          (qBound n + qBound n) (ε_rel n) := by
    have h1 := hcomNeg.polynomiallyBounded_mul hKSPoly
    have h2 := hRelNeg.polynomiallyBounded_mul (hqPoly.add hqPoly)
    refine negligible_of_le (h1.add h2) fun n => ?_
    dsimp only [Protocols.VOLE.voleithKSBound, Pi.add_apply]
    rw [div_eq_mul_inv]
    push_cast
    exact le_rfl
  refine negligible_of_le ((hForgeNeg.add hCollNeg).add hKSNeg) fun n => ?_
  have hGameNN :
      Game.succProbability
          (romUnextractedConservationWordGame d sdLen comLen rowLen chalLen expand chalToIdx
            checkRel S A n).eval ≤
        Game.succProbability
          (S.eufCmaGame (Conservation.sampledConservationForger sigBound H S Aext) n).eval +
        Game.succProbability
          (collisionGameFor (fun m => (BitString.sampleList m).eval) H (fun _ _ _ => true)
            (Conservation.noteCollisionFinder sigBound S H Aext) n) +
        Protocols.VOLE.voleithKSBound d (comLen n) (qBound n + qBound n * (2 ^ d - 1))
          (qBound n + qBound n) (ε_rel n) := by
    rw [← ENNReal.coe_le_coe]
    have hCkBound :
        ∀ ck ∈ (BitString.sampleList n).eval.support,
          ((runROMUnextractedConservationWord d sdLen comLen rowLen chalLen expand chalToIdx
              checkRel S A n ck >>= fun r => pure (romConservationAccept r)).eval true : ℝ≥0∞) ≤
            ((Conservation.pairScheme S Conservation.wordTag n).eufCmaExperiment
              (targetForger (Credit.target (Conservation.wordNoteCom H n ck) Prod.mk)
                (Conservation.noteForger (Conservation.wordNoteCom H n ck) Prod.mk
                  (Conservation.pairScheme S Conservation.wordTag n)
                  (Aext.toTyped n ck)))).eval true +
            ((Conservation.commitmentBindingReductionWord sigBound (Conservation.wordNoteCom H)
                Conservation.wordTag S Aext n ck).eval.bind fun col =>
              PMF.pure (decide
                (col.msg₀ ≠ col.msg₁ ∧
                  Conservation.wordNoteCom H n ck col.msg₀.1 col.msg₀.2.1 col.msg₀.2.2
                    col.opening₀ =
                  Conservation.wordNoteCom H n ck col.msg₁.1 col.msg₁.2.1 col.msg₁.2.2
                    col.opening₁))) true +
            (Protocols.VOLE.voleithKSBound d (comLen n) (qBound n + qBound n * (2 ^ d - 1))
              (qBound n + qBound n) (ε_rel n) : ℝ≥0∞) := by
      intro ck hck
      have hckLen : ck.length = n :=
        BitString.length_of_mem_support_uniformList
          (by simpa [BitString.eval_sampleList] using hck)
      let CS : Crypto.Commitment.Scheme (List Bool) (List Bool × List Bool × ℕ)
          (List Bool) (List Bool) :=
        { keyGen := pure ck
          commit := fun _ _ => pure ([], [])
          verify := fun _ msg c r =>
            decide (Conservation.wordNoteCom H n ck msg.1 msg.2.1 msg.2.2 r = c) }
      have hMain := unextractedConservationExperiment_succProbability_le_prod_mk
        (wordExpandBit sdLen rowLen expand n) (wordConsDecWitBit rowLen decWit n)
        (wordChalToIdxBit d chalLen chalToIdx n) (Conservation.wordNoteCom H n ck) CS
        (fun _ _ _ _ _ _ => rfl) (Conservation.pairScheme S Conservation.wordTag n)
        (wordVOLECheckRelBit d rowLen chalLen encWordROMConservationStmt checkRel n ck)
        (hSound n ck)
        (romConsAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A n ck)
        (m := qBound n) (Q_leaf := qBound n) (Q_FS := qBound n)
        (fun pk => by
          by_cases hpkLen : pk.length ≤ pkBound n
          · exact (hcb n ck pk hckLen hpkLen).1
          · simp only [romConsAdversaryToTypedBounded, hpkLen, ↓reduceIte]
            exact OracleComp.IsCostBounded.pure _ _)
        (fun pk => by
          by_cases hpkLen : pk.length ≤ pkBound n
          · exact (hcb n ck pk hckLen hpkLen).2.1
          · simp only [romConsAdversaryToTypedBounded, hpkLen, ↓reduceIte]
            exact OracleComp.IsCostBounded.pure _ _)
        (fun pk => by
          by_cases hpkLen : pk.length ≤ pkBound n
          · exact (hcb n ck pk hckLen hpkLen).2.2
          · simp only [romConsAdversaryToTypedBounded, hpkLen, ↓reduceIte]
            exact OracleComp.IsCostBounded.pure _ _)
      have hLhsEq :
          ((runROMUnextractedConservationWord d sdLen comLen rowLen chalLen expand chalToIdx
              checkRel S A n ck >>= fun r => pure (romConservationAccept r)).eval true) =
          (romUnextractedConservationExperiment (wordExpandBit sdLen rowLen expand n)
            (wordChalToIdxBit d chalLen chalToIdx n) Prod.mk
            (wordVOLECheckRelBit d rowLen chalLen encWordROMConservationStmt checkRel n ck)
            (Conservation.pairScheme S Conservation.wordTag n)
            (romConsAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A n ck)).eval
            true := by
        dsimp only [romUnextractedConservationExperiment]
        simp only [ProbComp.eval_bind]
        rw [eval_runROMUnextractedConservation_eq d sdLen comLen rowLen chalLen pkBound expand
          chalToIdx checkRel S A n ck (hpk n)]
        simp only [ProbComp.eval_map, ProbComp.eval_pure]
        rfl
      have hEufEq := eval_eufCmaExperiment_romConsToExtracted_eq d sdLen comLen rowLen chalLen
        pkBound expand decWit chalToIdx checkRel sigBound S hsigBoundLen hpk H A n ck
      have hBindEq := eval_bindingReduction_romConsToExtracted_eq (K := List Bool) d sdLen comLen
        rowLen chalLen pkBound expand decWit chalToIdx checkRel sigBound S hsigBoundLen hpk H A n
        ck ck
      have hWordBindEq := Conservation.eval_commitmentBindingReductionWord_eq S sigBound
        hsigBoundLen (Conservation.wordNoteCom H) Conservation.wordTag
        Conservation.wordTag_injective Aext n ck ck
      have hBindTerm :
          (CS.bindingExperiment
            (Conservation.commitmentBindingReduction (Conservation.wordNoteCom H n ck)
              (Conservation.pairScheme S Conservation.wordTag n)
              (extractedAdversaryOfROM (wordExpandBit sdLen rowLen expand n)
                (wordConsDecWitBit rowLen decWit n) (wordChalToIdxBit d chalLen chalToIdx n)
                (wordVOLECheckRelBit d rowLen chalLen encWordROMConservationStmt checkRel n ck)
                (romConsAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A n
                  ck)))).eval
            true ≤
          ((Conservation.commitmentBindingReductionWord sigBound (Conservation.wordNoteCom H)
              Conservation.wordTag S Aext n ck).eval.bind fun col =>
            PMF.pure (decide
              (col.msg₀ ≠ col.msg₁ ∧
                Conservation.wordNoteCom H n ck col.msg₀.1 col.msg₀.2.1 col.msg₀.2.2
                  col.opening₀ =
                Conservation.wordNoteCom H n ck col.msg₁.1 col.msg₁.2.1 col.msg₁.2.2
                  col.opening₁))) true := by
        dsimp only [Crypto.Commitment.Scheme.bindingExperiment]
        change
          (ProbComp.eval (do
            let k ← (pure ck : ProbComp (List Bool))
            let out ← Conservation.commitmentBindingReduction (Conservation.wordNoteCom H n ck)
              (Conservation.pairScheme S Conservation.wordTag n) _ k
            pure (CS.isBindingCollision k out))) true ≤ _
        simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
        rw [← hBindEq, hWordBindEq]
        simp only [PMF.bind_apply]
        refine tsum_le_tsum fun col => mul_le_mul_right ?_ _
        dsimp only [CS, Crypto.Commitment.Scheme.isBindingCollision]
        by_cases hcol :
            (decide (col.msg₀ ≠ col.msg₁) &&
              decide (Conservation.wordNoteCom H n ck col.msg₀.1 col.msg₀.2.1 col.msg₀.2.2
                col.opening₀ = col.commitment) &&
              decide (Conservation.wordNoteCom H n ck col.msg₁.1 col.msg₁.2.1 col.msg₁.2.2
                col.opening₁ = col.commitment)) = true
        · have hcol' := hcol
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcol'
          have hpair :
              decide (col.msg₀ ≠ col.msg₁ ∧
                Conservation.wordNoteCom H n ck col.msg₀.1 col.msg₀.2.1 col.msg₀.2.2
                  col.opening₀ =
                Conservation.wordNoteCom H n ck col.msg₁.1 col.msg₁.2.1 col.msg₁.2.2
                  col.opening₁) = true :=
            decide_eq_true ⟨hcol'.1.1, hcol'.1.2.trans hcol'.2.symm⟩
          rw [hcol, hpair]
        · have hcolFalse :
              (decide (col.msg₀ ≠ col.msg₁) &&
                decide (Conservation.wordNoteCom H n ck col.msg₀.1 col.msg₀.2.1 col.msg₀.2.2
                  col.opening₀ = col.commitment) &&
                decide (Conservation.wordNoteCom H n ck col.msg₁.1 col.msg₁.2.1 col.msg₁.2.2
                  col.opening₁ = col.commitment)) = false :=
            Bool.eq_false_iff.mpr hcol
          rw [hcolFalse]
          simp
      have hMainENN := ENNReal.coe_le_coe.mpr hMain
      simp only [ENNReal.coe_add, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)] at hMainENN
      rw [hLhsEq]
      refine hMainENN.trans ?_
      rw [← hEufEq]
      exact add_le_add (add_le_add le_rfl hBindTerm) le_rfl
    have hSampled :
        (romUnextractedConservationWordGame d sdLen comLen rowLen chalLen expand chalToIdx
          checkRel S A n).eval true ≤
        ((S.eufCmaGame (Conservation.sampledConservationForger sigBound H S Aext) n).eval true +
          (collisionGameFor (fun m => (BitString.sampleList m).eval) H (fun _ _ _ => true)
            (Conservation.noteCollisionFinder sigBound S H Aext) n) true +
          (Protocols.VOLE.voleithKSBound d (comLen n) (qBound n + qBound n * (2 ^ d - 1))
            (qBound n + qBound n) (ε_rel n) : ℝ≥0∞)) := by
      dsimp only [romUnextractedConservationWordGame]
      rw [ProbComp.eval_bind, PMF.bind_apply]
      have h1 :
          (∑' ck : List Bool, (BitString.sampleList n).eval ck *
            ((runROMUnextractedConservationWord d sdLen comLen rowLen chalLen expand chalToIdx
              checkRel S A n ck >>= fun r => pure (romConservationAccept r)).eval true)) ≤
          ∑' ck : List Bool, (BitString.sampleList n).eval ck *
            (((Conservation.pairScheme S Conservation.wordTag n).eufCmaExperiment
              (targetForger (Credit.target (Conservation.wordNoteCom H n ck) Prod.mk)
                (Conservation.noteForger (Conservation.wordNoteCom H n ck) Prod.mk
                  (Conservation.pairScheme S Conservation.wordTag n)
                  (Aext.toTyped n ck)))).eval true +
            ((Conservation.commitmentBindingReductionWord sigBound (Conservation.wordNoteCom H)
                Conservation.wordTag S Aext n ck).eval.bind fun col =>
              PMF.pure (decide
                (col.msg₀ ≠ col.msg₁ ∧
                  Conservation.wordNoteCom H n ck col.msg₀.1 col.msg₀.2.1 col.msg₀.2.2
                    col.opening₀ =
                  Conservation.wordNoteCom H n ck col.msg₁.1 col.msg₁.2.1 col.msg₁.2.2
                    col.opening₁))) true +
            (Protocols.VOLE.voleithKSBound d (comLen n) (qBound n + qBound n * (2 ^ d - 1))
              (qBound n + qBound n) (ε_rel n) : ℝ≥0∞)) := by
        refine tsum_le_tsum fun ck => ?_
        by_cases hck : ck ∈ (BitString.sampleList n).eval.support
        · exact mul_le_mul_right (hCkBound ck hck) _
        · have hzero : (BitString.sampleList n).eval ck = 0 := by
            simpa [PMF.mem_support_iff] using hck
          simp only [hzero, zero_mul, le_rfl]
      have hEufSum :
          (∑' ck : List Bool, (BitString.sampleList n).eval ck *
            ((Conservation.pairScheme S Conservation.wordTag n).eufCmaExperiment
              (targetForger (Credit.target (Conservation.wordNoteCom H n ck) Prod.mk)
                (Conservation.noteForger (Conservation.wordNoteCom H n ck) Prod.mk
                  (Conservation.pairScheme S Conservation.wordTag n)
                  (Aext.toTyped n ck)))).eval true) =
          (S.eufCmaGame
            (Conservation.sampledConservationForger sigBound H S Aext) n).eval true := by
        rw [eval_eufCmaGame_sampledConservationForger_eq' S sigBound hsigBoundLen H Aext n,
          PMF.bind_apply]
      have hCollSum :
          (∑' ck : List Bool, (BitString.sampleList n).eval ck *
            ((Conservation.commitmentBindingReductionWord sigBound (Conservation.wordNoteCom H)
                Conservation.wordTag S Aext n ck).eval.bind fun col =>
              PMF.pure (decide
                (col.msg₀ ≠ col.msg₁ ∧
                  Conservation.wordNoteCom H n ck col.msg₀.1 col.msg₀.2.1 col.msg₀.2.2
                    col.opening₀ =
                  Conservation.wordNoteCom H n ck col.msg₁.1 col.msg₁.2.1 col.msg₁.2.2
                    col.opening₁))) true) ≤
          collisionGameFor (fun m => (BitString.sampleList m).eval) H (fun _ _ _ => true)
            (Conservation.noteCollisionFinder sigBound S H Aext) n true := by
        dsimp only [collisionGameFor, Game.withSetup, collisionExperiment,
          Conservation.noteCollisionFinder]
        rw [PMF.bind_apply]
        refine tsum_le_tsum fun ck => mul_le_mul_right ?_ _
        rw [ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map, PMF.bind_apply]
        refine tsum_le_tsum fun col => mul_le_mul_right ?_ _
        by_cases hc :
            col.msg₀ ≠ col.msg₁ ∧
              Conservation.wordNoteCom H n ck col.msg₀.1 col.msg₀.2.1 col.msg₀.2.2 col.opening₀ =
              Conservation.wordNoteCom H n ck col.msg₁.1 col.msg₁.2.1 col.msg₁.2.2 col.opening₁
        · have hc' := hc
          rcases hc with ⟨hne, hhash⟩
          have hencNe :
              Conservation.encComInput (Conservation.ComInput.mk col.msg₀.1 col.msg₀.2.1
                col.msg₀.2.2 col.opening₀) ≠
              Conservation.encComInput (Conservation.ComInput.mk col.msg₁.1 col.msg₁.2.1
                col.msg₁.2.2 col.opening₁) := by
            intro heq
            have hinv := Conservation.encComInput.injective heq
            apply hne
            have h0 := congrArg Conservation.ComInput.nullifier hinv
            have h1 := congrArg Conservation.ComInput.context hinv
            have h2 := congrArg Conservation.ComInput.credit hinv
            exact Prod.ext h0 (Prod.ext h1 h2)
          have hdecL :
              decide (col.msg₀ ≠ col.msg₁ ∧
                Conservation.wordNoteCom H n ck col.msg₀.1 col.msg₀.2.1 col.msg₀.2.2
                  col.opening₀ =
                Conservation.wordNoteCom H n ck col.msg₁.1 col.msg₁.2.1 col.msg₁.2.2
                  col.opening₁) = true := decide_eq_true hc'
          have hcollR :
              isCollisionFor H (fun _ _ _ => true) n ck
                (Conservation.encComInput
                  (Conservation.ComInput.mk col.msg₀.1 col.msg₀.2.1 col.msg₀.2.2 col.opening₀))
                (Conservation.encComInput
                  (Conservation.ComInput.mk col.msg₁.1 col.msg₁.2.1 col.msg₁.2.2 col.opening₁)) =
                true := by
            simp only [isCollisionFor, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨⟨⟨trivial, trivial⟩, bne_iff_ne.mpr hencNe⟩, hhash⟩
          dsimp only [Function.comp_def]
          rw [hdecL, ProbComp.eval_pure, hcollR]
        · have hnegL :
              decide (col.msg₀ ≠ col.msg₁ ∧
                Conservation.wordNoteCom H n ck col.msg₀.1 col.msg₀.2.1 col.msg₀.2.2
                  col.opening₀ =
                Conservation.wordNoteCom H n ck col.msg₁.1 col.msg₁.2.1 col.msg₁.2.2
                  col.opening₁) = false := decide_eq_false hc
          rw [hnegL]
          simp
      have hKSSum :
          (∑' ck : List Bool, (BitString.sampleList n).eval ck *
            (Protocols.VOLE.voleithKSBound d (comLen n) (qBound n + qBound n * (2 ^ d - 1))
              (qBound n + qBound n) (ε_rel n) : ℝ≥0∞)) =
          (Protocols.VOLE.voleithKSBound d (comLen n) (qBound n + qBound n * (2 ^ d - 1))
            (qBound n + qBound n) (ε_rel n) : ℝ≥0∞) := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      refine le_trans h1 ?_
      simp only [mul_add, tsum_add]
      rw [hEufSum, hKSSum]
      exact add_le_add (add_le_add le_rfl hCollSum) le_rfl
    simpa only [Game.succProbability, ENNReal.coe_add,
      ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)] using hSampled
  exact hGameNN

end Cslib.Crypto.AnonymousToken
