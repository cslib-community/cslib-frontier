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
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Protocols.AnonymousToken.ACTMQ
-- `import all`: reads unexposed `ACTMQ.clawReduction` and private `clawReductionHandler` /
-- `stepValidClaim` in exact `PMF` law equality proofs (`eval_clawReductionRunWord_eq`).
import all CslibFrontier.Crypto.Protocols.AnonymousToken.ACTMQ
public import CslibFrontier.Crypto.Protocols.AnonymousToken.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.Substitution
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.PPT
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible
import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.RealizePPT

/-!
# Polynomial-time reduction witnesses for VOLE-ACT-MQ credit conservation

This module certifies the reduction components of
`Cslib.Crypto.AnonymousToken.ACTMQ` (`CslibFrontier/Crypto/Protocols/AnonymousToken/ACTMQ.lean`) in
the uniform strict-PPT / oracle-PPT word calculus (tracked under #7068):

* `Cslib.Crypto.AnonymousToken.ACTMQ.rangeBoundedAdversaryWord` (`ACTMQ.rangeBoundedAdversary`):
  enforces `(V4)` range checks `requestInRange (bound n)` with binary `encNat` bounds and
  truncated oracle replies `List.take (replyBound n (keys.length + req.2.length) + 1)`.
* `Cslib.Crypto.AnonymousToken.ACTMQ.clawReductionWord` (`ACTMQ.clawReduction`): uniform strict
  oracle-PPT structured-target one-more claw reduction outputting encoded `WordClawClaim` lists.
* `Cslib.Crypto.AnonymousToken.ACTMQ.gCollisionReductionWord` (`ACTMQ.gCollisionReduction`) and
  `Cslib.Crypto.AnonymousToken.ACTMQ.gCollisionFinderWord`: uniform strict-PPT `G`-collision
  extractor targeting `CollisionResistantFor`.
* `Cslib.Crypto.AnonymousToken.ACTMQ.WordActMQOps.actNoteForgerWord`: uniform strict oracle-PPT
  ACT-MQ instantiation of `Conservation.noteForger` with `isOraclePPTOn_actNoteForgerWord` and
  `WordActMQOps.eval_runExtracted_actNoteForgerWord_eq`.

As in `PolyTime` and `RandomTargetPolyTime`, word-level adversaries emit arbitrary bit strings
processed by total decoders (`WordClawAdversary.toTyped` via `wordPairDecoder`,
`wordClawClaimListDecoder`, and `decMsg`; `toActTyped` via `Conservation.wordRequestDecoder` and
`Decoder.pair decMsg decTail`), rather than rejecting non-codeword syntax under a `PartialDecoder`.
Combining the novel word-level assumption `WordStructuredClawUnforgeable` with standard
setup-parameterized `CollisionResistantFor` (`CollisionResistant.lean`, `[BonehShoup2023]`
Section 8.1.1) via `WordActMQOps.actMQConservationWordGame_succProbability_le` yields asymptotic
`(V4)` range-bounded VOLE-ACT-MQ credit conservation in
`negligible_actMQConservationWordGame_of_wordStructuredClawUnforgeable` (built over
`ACTMQ.actMQConservation_succProbability_le` while preserving finite-field `Set.InjOn` support
without global `Function.Injective`).
-/

namespace Cslib.Crypto.AnonymousToken.ACTMQ

open Probability Turing.MultiTapeTM

@[expose] public section

/-! ### Encodings, total decoders, and word claw game -/

section Encodings

/-- Word-level structured claw claim `(message, opening, preimage)`. -/
structure WordClawClaim where
  /-- Encoded semantic message bit string. -/
  message : List Bool
  /-- Commitment opening bit string. -/
  opening : List Bool
  /-- Candidate signature / preimage bit string. -/
  preimage : List Bool
  deriving DecidableEq

/-- Encode a `WordClawClaim` with bit-string fields (same layout as
`encProd encBits (encProd encBits encBits)`). -/
enc_structure encWordClawClaim : WordClawClaim where
  message : encBits, opening : encBits, preimage : encBits

attribute [fun_prop] encWordClawClaim_message_polyTime encWordClawClaim_opening_polyTime
  encWordClawClaim_preimage_polyTime encWordClawClaim_mk_polyTime

/-- Encode a list of word-level claw claims. -/
abbrev encWordClawClaimList : List WordClawClaim ↪ List Bool :=
  encList encWordClawClaim

/-- Encoding of a triple of bit strings `(w₀, w₁, w₂)`. -/
abbrev encWordTriple : (List Bool × List Bool × List Bool) ↪ List Bool :=
  encProd encBits (encProd encBits encBits)

end Encodings

/-- Total decoder for `encWordClawClaim`. -/
def wordClawClaimDecoder : Decoder encWordClawClaim :=
  (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits Decoder.bits)).map
    (fun (m, r, sig) => ⟨m, r, sig⟩)
    (fun c => (c.message, c.opening, c.preimage))
    (fun _ => rfl)
    (fun (m, r, sig) => (encWordClawClaim_apply ⟨m, r, sig⟩).symm)

/-- Total decoder for `encWordClawClaimList`, parsing any bit string via `Decoder.list`. -/
def wordClawClaimListDecoder : Decoder encWordClawClaimList :=
  Decoder.list wordClawClaimDecoder

/-- Lift a `WordSignatureScheme` at parameter `n` along `encT : Target → List Bool` to a typed
`Signature.Scheme` signing encoded targets. -/
def targetScheme (S : WordSignatureScheme) {Target : Type}
    (encT : Target → List Bool) (n : ℕ) :
    Signature.Scheme (List Bool) (List Bool) Target (List Bool) where
  keyGen := S.keyGen n
  sign sk tgt := S.sign sk (encT tgt)
  verify pk tgt sig := S.verify pk (encT tgt) sig

@[simp] theorem targetScheme_keyGen (S : WordSignatureScheme) {Target : Type}
    (encT : Target → List Bool) (n : ℕ) :
    (targetScheme S encT n).keyGen = S.keyGen n := rfl

@[simp] theorem targetScheme_sign (S : WordSignatureScheme) {Target : Type}
    (encT : Target → List Bool) (n : ℕ) :
    (targetScheme S encT n).sign = fun sk tgt => S.sign sk (encT tgt) := rfl

@[simp] theorem targetScheme_verify (S : WordSignatureScheme) {Target : Type}
    (encT : Target → List Bool) (n : ℕ) :
    (targetScheme S encT n).verify = fun pk tgt sig => S.verify pk (encT tgt) sig := rfl

/-- Any `targetScheme` lifted from a `WordSignatureScheme` satisfies `Signature.Scheme.Correct`. -/
theorem targetScheme_correct (S : WordSignatureScheme) {Target : Type}
    (encT : Target → List Bool) (n : ℕ) :
    (targetScheme S encT n).Correct :=
  fun ⟨pk, sk⟩ hkeys tgt sig hsig => S.verify_sign n pk sk hkeys (encT tgt) sig hsig

/-- A word-level adversary in the structured-target one-more claw game: given
`encWordPair (spk, paramWord)`, queries `encWordPair (mWord, opening)` and returns an encoded
`encWordClawClaimList`. -/
abbrev WordClawAdversary := ℕ → List Bool → WordOracleComp Unit (List Bool)

/-- Interpret a word-level claw adversary as a typed `ACTMQ.ClawAdversary` at `(n, paramWord)` by
processing every query through `wordPairDecoder` and `decM` and every output through
`wordClawClaimListDecoder` and `decM` (total decoding rather than rejecting non-codewords under
a `PartialDecoder`). -/
def WordClawAdversary.toTyped {Message : Type} {encM : Message ↪ List Bool}
    (decM : Decoder encM) (C : WordClawAdversary) (n : ℕ) (paramWord : List Bool) :
    ClawAdversary (List Bool) Message (List Bool) (List Bool) :=
  fun pk =>
    (fun out => (wordClawClaimListDecoder.decode out).map fun c =>
      (⟨decM.decode c.message, c.opening, c.preimage⟩ :
        ClawClaim Message (List Bool) (List Bool))) <$>
      ProbOracleComp.simulate
        (fun req : Unit × List Bool =>
          let q := wordPairDecoder.decode req.2
          ProbOracleComp.query (decM.decode q.1, q.2))
        (C n (encWordPair (pk, paramWord)))

/-- Word-level structured-target one-more claw game under parameter setup `setup`, target encoding
`encProd (encMsg d) (encTail d)`, and total decoders `decMsg d` and `wordClawClaimListDecoder`. -/
noncomputable def clawWordGame {Param : Type} (encParam : Param ↪ List Bool)
    (setup : ℕ → PMF Param) (S : WordSignatureScheme)
    (Message Tail : Param → Type)
    [∀ d, DecidableEq (Message d)] [∀ d, DecidableEq (Tail d)]
    (encMsg : ∀ d, Message d ↪ List Bool) (decMsg : ∀ d, Decoder (encMsg d))
    (encTail : ∀ d, Tail d ↪ List Bool)
    (J : ∀ d, Message d → List Bool → Message d × Tail d)
    (C : WordClawAdversary) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d =>
    clawExperiment
      (targetScheme S (encProd (encMsg d) (encTail d)) n)
      (J d)
      (C.toTyped (decMsg d) n (encParam d))

/-- Word-level structured-target one-more claw-freeness (novel to this library; closest sources
[BouillaguetEtAl2025], Appendix A, Definition 12, p. 38, and [VOLEACT2026], `#proof-status` and
`#mq-zero-opening-forgery`). Differs from Definition 12 in six respects:
1. the oracle answers only structured `(m, r)` queries on `J d m r` rather than arbitrary targets
   (a weaker adversary);
2. the budget counts distinct `J`-targets queried (`queriedTargets.dedup.length < claims.length`),
   stronger under randomized signers and required by `clawReduction`;
3. output distinctness requires pairwise distinct `J`-targets (`claimTargets.Nodup`);
4. adversaries run in the uniform strict oracle-PPT class `IsOraclePPT encBits` over public
   inputs `encWordPair (spk, encParam d)` rather than non-uniform PPT;
5. queries and claim lists are processed by the total decoders `wordPairDecoder`,
   `wordClawClaimListDecoder`, and `decMsg d` rather than rejecting non-codewords under a
   `PartialDecoder`; and
6. `setup : ℕ → PMF Param` is an arbitrary `PMF Param` family rather than an efficiently samplable
   parameter generator.

Plausibility: in any accepting `ACTMQ.clawAccept` run, `claimTargets` are pairwise distinct and
satisfy `queriedTargets.dedup.length < claims.length = claimTargets.length`, so at least one
verified claim target was never queried to the signing oracle (an ordinary EUF-CMA forgery). Hence
`WordStructuredClawUnforgeable` follows from `EUF-CMA` of `S` on encoded targets whenever `setup`
is efficiently samplable and `J` is word-computable; it is stated separately because raw MQ
trapdoor signers (such as UOV without hashing/salting) are not `EUF-CMA` on raw targets.

No implication to or from [BouillaguetEtAl2025] Definition 12 is established here. It is falsified
on the word-level game by echo signing
(`AnonymousTokenACTMQPolyTime.not_wordStructuredClawUnforgeable_echoSigScheme`); for the typed
`clawExperiment` (without a running-time certificate), `ACTMQ.zeroOpeningClawAttack` constructs an
attack whenever `F 0 = 0`, the verifier accepts homogeneously quadratic-rescaled signatures, and two
scalars with distinct squares exist. -/
def WordStructuredClawUnforgeable {Param : Type} (encParam : Param ↪ List Bool)
    (setup : ℕ → PMF Param) (S : WordSignatureScheme)
    (Message Tail : Param → Type)
    [∀ d, DecidableEq (Message d)] [∀ d, DecidableEq (Tail d)]
    (encMsg : ∀ d, Message d ↪ List Bool) (decMsg : ∀ d, Decoder (encMsg d))
    (encTail : ∀ d, Tail d ↪ List Bool)
    (J : ∀ d, Message d → List Bool → Message d × Tail d) : Prop :=
  Game.Indistinguishable
    (clawWordGame encParam setup S Message Tail encMsg decMsg encTail J)
    (fun _ _ => PMF.pure false)
    (IsOraclePPT encBits)

/-- Map the commitment field (`issue.commitment` / `spend.changeCommitment`) of a conservation
request. -/
def requestMapCommitment {Nullifier Context Opening C₁ C₂ Sig : Type}
    (f : C₁ → C₂) :
    Conservation.Request Nullifier Context Opening C₁ Sig →
      Conservation.Request Nullifier Context Opening C₂ Sig
  | .issue req => .issue ⟨req.ctx, req.amount, f req.commitment, req.nullifier, req.opening⟩
  | .spend req => .spend
      ⟨req.ctx, req.nullifier, req.debit, req.refund, f req.changeCommitment,
        req.oldCredit, req.oldOpening, req.oldRefund, req.signature,
        req.newNullifier, req.newCredit, req.newOpening⟩

@[simp] theorem requestMapCommitment_requestInRange {Nullifier Context Opening C₁ C₂ Sig : Type}
    (f : C₁ → C₂) (bound : ℕ)
    (req : Conservation.Request Nullifier Context Opening C₁ Sig) :
    requestInRange bound (requestMapCommitment f req) = requestInRange bound req := by
  cases req <;> rfl

/-- Interpret a `Conservation.WordExtractedAdversary` with typed `(Message × Tail)` commitments at
`(n, paramWord)` by processing requests through `Conservation.wordRequestDecoder` and
`Decoder.pair decM decT` (total decoding rather than rejecting non-codewords under a
`PartialDecoder`). -/
def toActTyped {Message Tail : Type}
    {encM : Message ↪ List Bool} {encT : Tail ↪ List Bool}
    (decM : Decoder encM) (decT : Decoder encT)
    (A : Conservation.WordExtractedAdversary) (n : ℕ) (paramWord : List Bool) :
    Conservation.ExtractedAdversary (List Bool) (List Bool) (List Bool) (Message × Tail)
      (List Bool) (List Bool) :=
  fun spk =>
    ProbOracleComp.simulate
      (fun req : Unit × List Bool =>
        encOption encBits <$> ProbOracleComp.query
          (requestMapCommitment (Decoder.pair decM decT).decode
            (Conservation.wordRequestDecoder.decode req.2)))
      (A n (encWordPair (spk, paramWord)))

/-! ### Reduction 1: `rangeBoundedAdversaryWord` -/

/-- Uniform word-level realization of `ACTMQ.rangeBoundedAdversary`: decodes each `Request` word
via `Conservation.wordRequestDecoder`, checks `requestInRange (bound n)` against binary `bound n`,
returns `encOption encBits none` immediately when out of range, and otherwise forwards the query
with reply truncation `replyBound n (keys.length + req.2.length) + 1`. -/
def rangeBoundedAdversaryWord (replyBound : ℕ → ℕ → ℕ) (bound : ℕ → ℕ)
    (A : Conservation.WordExtractedAdversary) : Conservation.WordExtractedAdversary :=
  fun n keys =>
    ProbOracleComp.simulate
      (fun req : Unit × List Bool =>
        if requestInRange (bound n) (Conservation.wordRequestDecoder.decode req.2) then
          List.take (replyBound n (keys.length + req.2.length) + 1) <$> ProbOracleComp.query req
        else
          pure (encOption encBits none))
      (A n keys)

private theorem computableInPolyTime_requestInRange :
    ComputableInPolyTime
      (fun p : ℕ × Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool)
          (List Bool) =>
        requestInRange p.1 p.2)
      (encProd encNat Conservation.encWordRequest) encBool :=
  Conservation.computableInPolyTime_requestElim
    (fun p i => decide (i.amount < p.1 ∧ 0 < p.1))
    (fun p s => decide (s.oldCredit < p.1 ∧ s.oldRefund < p.1 ∧
      s.newCredit < p.1 ∧ s.refund < p.1 ∧ s.debit < p.1))
    (ComputableInPolyTime.snd _ _) (by realize_ppt) (by realize_ppt) fun p => by
      cases p.2 <;> rfl

/-- `rangeBoundedAdversaryWord` is uniform strict oracle PPT whenever `replyBound` (unary), binary
`bound` (`encNat`), and `A` are polynomial-time. -/
theorem isOraclePPT_rangeBoundedAdversaryWord
    {replyBound : ℕ → ℕ → ℕ}
    (hreplyBound : ComputableInPolyTime (fun p : ℕ × ℕ => replyBound p.1 p.2) encNatPair encUnary)
    {bound : ℕ → ℕ} (hbound : ComputableInPolyTime bound encUnary encNat)
    {A : Conservation.WordExtractedAdversary} (hA : IsOraclePPT encBits A) :
    IsOraclePPT encBits (rangeBoundedAdversaryWord replyBound bound A) := by
  have := computableInPolyTime_requestInRange
  refine ((hA.on.interpret_preprocess_open' (operationEncoding := encFinEnum Unit)
    (handler := fun (p : ℕ × List Bool) (req : Unit × List Bool) =>
      if requestInRange (bound p.1) (Conservation.wordRequestDecoder.decode req.2) then
        List.take (replyBound p.1 (p.2.length + req.2.length) + 1) <$> ProbOracleComp.query req
      else
        pure (encOption encBits none))
    (prepare := id) (resources := fun p w => replyBound p.1 (p.2.length + w.length) + 1)
    ComputableInPolyTime.id' (by realize_ppt) (by realize_ppt) fun p req reply hreply => by
      split_ifs at hreply
      · obtain ⟨raw, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hreply
        exact List.length_take_le _ _
      · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hreply
        have hlen0 : (encOption encBits none).length ≤ 1 := by simp [encOption]
        exact hlen0.trans (Nat.le_add_left _ _)).congr
    fun _ _ _ _ => by
      simp only [rangeBoundedAdversaryWord, ProbOracleComp.simulate,
        OracleComp.substitute_eq_interpret, id_eq]).isOraclePPT

end

public section

/-! ### Reduction 2: `clawReductionWord` -/

/-- Accumulated list of verified word-level structured claw claims. -/
private abbrev ClawStateAcc := List WordClawClaim

private abbrev encClawCall :
    (ℕ × List Bool) × (Unit × List Bool) × ClawStateAcc ↪ List Bool :=
  encHandlerCall encParamInput (encFinEnum Unit) encWordClawClaimList

private abbrev encClawReply : (List Bool × ClawStateAcc) ↪ List Bool :=
  encProd encBits encWordClawClaimList

/-- Stateful query handler of `clawReductionWord`: decodes each `Payload M' (List Bool)` request,
embeds `payload.message` via `embedWord`, queries the claw oracle at `(mWord, payload.opening)` with
`sigBound`-truncation, and records verified distinct-target `WordClawClaim`s. -/
private def clawReductionHandlerWord {M' : Type} {encM' : M' ↪ List Bool}
    (D : Decoder encM') (S : WordSignatureScheme) (sigBound : ℕ → ℕ → ℕ)
    (targetWord : List Bool → List Bool → List Bool → List Bool)
    (embedWord : List Bool → M' → List Bool)
    (n : ℕ) (keys : List Bool) (req : Unit × List Bool) (acc : ClawStateAcc) :
    WordOracleComp Unit (List Bool × ClawStateAcc) :=
  let (spk, paramWord) := wordPairDecoder.decode keys
  let payload := (payloadDecoderOf D).decode req.2
  let mWord := embedWord paramWord payload.message
  let y := targetWord paramWord mWord payload.opening
  do
    let sig ← List.take (sigBound n y.length) <$>
      ProbOracleComp.query ((), encWordPair (mWord, payload.opening))
    let acc' :=
      if S.verify spk y sig &&
          !(acc.map fun c => targetWord paramWord c.message c.opening).contains y then
        acc ++ [⟨mWord, payload.opening, sig⟩]
      else
        acc
    return (sig, acc')

/-- Execution phase of `clawReductionWord`, running `B` under `clawReductionHandlerWord`. -/
private def clawReductionRunWord {M' : Type} {encM' : M' ↪ List Bool}
    (D : Decoder encM') (S : WordSignatureScheme) (sigBound : ℕ → ℕ → ℕ)
    (targetWord : List Bool → List Bool → List Bool → List Bool)
    (embedWord : List Bool → M' → List Bool)
    (B : WordExtractedForgerOf M') (n : ℕ) (keys : List Bool) :
    WordOracleComp Unit (Token M' (List Bool) (List Bool) × ClawStateAcc) :=
  (OracleComp.interpret
    (OracleComp.sumHandler
      (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
      (clawReductionHandlerWord D S sigBound targetWord embedWord n keys))
    (B n keys)).run []

/-- Uniform word-level realization of `ACTMQ.clawReduction`: executes `B` against the claw oracle
and prepends the final output token as a `WordClawClaim` when it verifies on an unlogged `J`-target,
returning `encWordClawClaimList []` otherwise. -/
def clawReductionWord {M' : Type} {encM' : M' ↪ List Bool}
    (D : Decoder encM') (S : WordSignatureScheme) (sigBound : ℕ → ℕ → ℕ)
    (targetWord : List Bool → List Bool → List Bool → List Bool)
    (embedWord : List Bool → M' → List Bool)
    (B : WordExtractedForgerOf M') : WordClawAdversary :=
  fun n keys =>
    (fun (tok, logged) =>
      let (spk, paramWord) := wordPairDecoder.decode keys
      let mOut := embedWord paramWord tok.payload.message
      let yOut := targetWord paramWord mOut tok.payload.opening
      if S.verify spk yOut tok.signature &&
          !(logged.map fun c => targetWord paramWord c.message c.opening).contains yOut then
        encWordClawClaimList (⟨mOut, tok.payload.opening, tok.signature⟩ :: logged)
      else
        encWordClawClaimList []) <$>
      clawReductionRunWord D S sigBound targetWord embedWord B n keys

end

@[expose] public section

private theorem isOraclePPTOn_clawReductionHandlerWord {M' : Type} {encM' : M' ↪ List Bool}
    (D : Decoder encM') (S : WordSignatureScheme) {sigBound : ℕ → ℕ → ℕ}
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) encNatPair encUnary)
    {targetWord : List Bool → List Bool → List Bool → List Bool}
    (htarget : ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool => targetWord p.1 p.2.1 p.2.2)
      encWordTriple encBits)
    {embedWord : List Bool → M' → List Bool}
    (hembed : ComputableInPolyTime (fun p : List Bool × M' => embedWord p.1 p.2)
      (encProd encBits encM') encBits) :
    IsOraclePPTOn encClawCall encClawReply
      (fun ⟨caller, req, acc⟩ =>
        clawReductionHandlerWord D S sigBound targetWord embedWord caller.1 caller.2 req acc) := by
  realize_ppt [clawReductionHandlerWord]

private theorem isOraclePPTOn_clawReductionRunWord {M' : Type} {encM' : M' ↪ List Bool}
    (D : Decoder encM') (S : WordSignatureScheme) {sigBound : ℕ → ℕ → ℕ}
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) encNatPair encUnary)
    {targetWord : List Bool → List Bool → List Bool → List Bool}
    (htarget : ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool => targetWord p.1 p.2.1 p.2.2)
      encWordTriple encBits)
    {embedWord : List Bool → M' → List Bool}
    (hembed : ComputableInPolyTime (fun p : List Bool × M' => embedWord p.1 p.2)
      (encProd encBits encM') encBits)
    {B : WordExtractedForgerOf M'} (hB : IsOraclePPT (encTokenOf encM') B) :
    IsOraclePPTOn encParamInput (encProd (encTokenOf encM') encWordClawClaimList)
      (fun p => clawReductionRunWord D S sigBound targetWord embedWord B p.1 p.2) := by
  let growth (caller : ℕ × List Bool) (w : List Bool) : ℕ :=
    let paramWord := (wordPairDecoder.decode caller.2).2
    let payload := (payloadDecoderOf D).decode w
    let mWord := embedWord paramWord payload.message
    let y := targetWord paramWord mWord payload.opening
    2 * (2 * mWord.length + 2 * payload.opening.length + sigBound caller.1 y.length + 2) + 2
  have hgrowth : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => growth p.1 p.2)
      (encProd encParamInput encBits) encUnary := by
    dsimp only [growth]
    realize_ppt
  have hhandler := isOraclePPTOn_clawReductionHandlerWord D S hsigBound htarget hembed
  refine hB.run_interpret_preprocess_open_of_bounded_growth
    (input := encParamInput) (stateEncoding := encWordClawClaimList)
    (operationEncoding := encFinEnum Unit)
    (handler := fun caller =>
      clawReductionHandlerWord D S sigBound targetWord embedWord caller.1 caller.2)
    (prepare := fun p => p) (initial := fun _ => []) (growth := growth)
    ComputableInPolyTime.id' hhandler (ComputableInPolyTime.const [])
    (fun _ _ => True) (fun _ => trivial)
    (by simpa only [encUnary_apply, List.length_replicate] using hgrowth.polyBounded_length) ?_
  intro caller req acc _ res hres
  dsimp only [clawReductionHandlerWord] at hres
  simp only [OracleComp.supportWith_bind, Set.mem_iUnion, exists_prop,
    OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
  obtain ⟨sig, hsig, rfl⟩ := hres
  obtain ⟨raw, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hsig
  refine ⟨trivial, ?_⟩
  dsimp only [growth]
  set p := wordPairDecoder.decode caller.2
  set payload := (payloadDecoderOf D).decode req.2
  set mWord := embedWord p.2 payload.message
  set y := targetWord p.2 mWord payload.opening
  split_ifs
  · dsimp only [encWordClawClaimList]
    rw [length_encList_append_singleton]
    have htake := List.length_take_le (sigBound caller.1 y.length) raw
    have hlen : (encWordClawClaim ⟨mWord, payload.opening,
          List.take (sigBound caller.1 y.length) raw⟩).length ≤
        2 * mWord.length + 2 * payload.opening.length + sigBound caller.1 y.length + 2 := by
      simp only [encWordClawClaim_apply, length_encProd, encBits_apply]
      omega
    omega
  · exact Nat.le_add_right _ _

/-- `clawReductionWord` is uniform strict oracle PPT whenever `sigBound`, `targetWord`, `embedWord`,
and `B` are efficient. -/
theorem isOraclePPT_clawReductionWord {M' : Type} {encM' : M' ↪ List Bool}
    (D : Decoder encM') (S : WordSignatureScheme) {sigBound : ℕ → ℕ → ℕ}
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) encNatPair encUnary)
    {targetWord : List Bool → List Bool → List Bool → List Bool}
    (htarget : ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool => targetWord p.1 p.2.1 p.2.2)
      encWordTriple encBits)
    {embedWord : List Bool → M' → List Bool}
    (hembed : ComputableInPolyTime (fun p : List Bool × M' => embedWord p.1 p.2)
      (encProd encBits encM') encBits)
    {B : WordExtractedForgerOf M'} (hB : IsOraclePPT (encTokenOf encM') B) :
    IsOraclePPT encBits (clawReductionWord D S sigBound targetWord embedWord B) := by
  have := isOraclePPTOn_clawReductionRunWord D S hsigBound htarget hembed hB
  realize_ppt [clawReductionWord]

private theorem runWith_interpret_map_state_simulate
    {Q₁ Q₂ Q₃ Q₄ α S₁ S₂ Ext : Type}
    {spec₁ : Q₁ → Type} {spec₂ : Q₂ → Type} {spec₃ : Q₃ → Type} {spec₄ : Q₄ → Type}
    (O₁ : (q : Q₁) → StateT Ext PMF (spec₁ q)) (O₂ : (q : Q₂) → StateT Ext PMF (spec₂ q))
    (h₁ : (q : Q₃) → StateT S₁ (ProbOracleComp spec₁) (spec₃ q))
    (h₂ : (q : Q₄) → StateT S₂ (ProbOracleComp spec₂) (spec₄ q))
    (adapter : (q : Q₃) → ProbOracleComp spec₄ (spec₃ q)) (rep : S₁ → S₂)
    (hstep : ∀ q s₁ ext,
      (ProbOracleComp.runWith O₁ (h₁ q s₁) ext).map (fun ⟨⟨r, s₁'⟩, ext'⟩ => ((r, rep s₁'), ext')) =
        (ProbOracleComp.runWith
          (fun q₄ (st : S₂ × Ext) =>
            (ProbOracleComp.runWith O₂ (h₂ q₄ st.1) st.2).map fun ⟨⟨r, s₂'⟩, ext'⟩ =>
              (r, s₂', ext'))
          (adapter q) (rep s₁, ext)).map fun ⟨r, s₂', ext'⟩ => ((r, s₂'), ext'))
    (prog : ProbOracleComp spec₃ α) (s₁ : S₁) (ext : Ext) :
    (ProbOracleComp.runWith O₁
      ((OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))) h₁)
        prog).run s₁) ext).map (fun ⟨⟨a, s₁'⟩, ext'⟩ => ((a, rep s₁'), ext')) =
      ProbOracleComp.runWith O₂
        ((OracleComp.interpret
          (OracleComp.sumHandler
            (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))) h₂)
          (ProbOracleComp.simulate adapter prog)).run (rep s₁)) ext := by
  rw [ProbOracleComp.runWith_run_interpret, ProbOracleComp.runWith_run_interpret,
    ProbOracleComp.runWith_simulate]
  have hsim := ProbOracleComp.runWith_map_state
    (fun q (st : S₁ × Ext) =>
      (ProbOracleComp.runWith O₁ (h₁ q st.1) st.2).map fun ⟨⟨r, s₁'⟩, ext'⟩ => (r, s₁', ext'))
    (fun q (st : S₂ × Ext) =>
      ProbOracleComp.runWith (fun q₄ (st' : S₂ × Ext) =>
        (ProbOracleComp.runWith O₂ (h₂ q₄ st'.1) st'.2).map fun ⟨⟨r, s₂'⟩, ext'⟩ =>
          (r, s₂', ext'))
        (adapter q) st)
    (fun st : S₁ × Ext => (rep st.1, st.2))
    (fun q ⟨s, e⟩ => by
      have h := congrArg (PMF.map fun ⟨⟨r, s₂'⟩, ext'⟩ => (r, s₂', ext')) (hstep q s e)
      rw [PMF.map_comp, PMF.map_comp] at h
      refine (PMF.map_comp _ _ _).trans (Eq.trans ?_ (h.trans ?_))
      · exact congrArg (PMF.map · _) (funext fun ⟨⟨_, _⟩, _⟩ => rfl)
      · exact (congrArg (PMF.map · _) (funext fun ⟨_, _, _⟩ => rfl)).trans (PMF.map_id _))
    prog (s₁, ext)
  have h := congrArg (PMF.map fun ⟨a, s₂', ext'⟩ => ((a, s₂'), ext')) hsim
  rw [PMF.map_comp] at h
  dsimp only [StateT.run]
  refine (PMF.map_comp _ _ _).trans (Eq.trans ?_ h)
  exact congrArg (PMF.map · _) (funext fun ⟨_, _, _⟩ => rfl)

private theorem runWith_interpret_simulate_congr
    {Q₁ Q₂ Q₃ Q₄ Q₅ α S Ext : Type} {spec₁ : Q₁ → Type} {spec₂ : Q₂ → Type}
    {spec₃ : Q₃ → Type} {spec₄ : Q₄ → Type} {spec₅ : Q₅ → Type}
    (O : (q : Q₁) → StateT Ext PMF (spec₁ q))
    (h : (q : Q₂) → StateT S (ProbOracleComp spec₁) (spec₂ q))
    (a₁ : (q : Q₃) → ProbOracleComp spec₂ (spec₃ q))
    (a₂ : (q : Q₅) → ProbOracleComp spec₃ (spec₅ q))
    (b₁ : (q : Q₄) → ProbOracleComp spec₂ (spec₄ q))
    (b₂ : (q : Q₅) → ProbOracleComp spec₄ (spec₅ q))
    (hstep : ∀ q (st : S × Ext),
      let OH : (q : Q₂) → StateT (S × Ext) PMF (spec₂ q) := fun q₂ st' =>
        (ProbOracleComp.runWith O (h q₂ st'.1) st'.2).map fun ⟨⟨r, s'⟩, ext'⟩ => (r, s', ext')
      ProbOracleComp.runWith (fun q₃ => ProbOracleComp.runWith OH (a₁ q₃)) (a₂ q) st =
        ProbOracleComp.runWith (fun q₄ => ProbOracleComp.runWith OH (b₁ q₄)) (b₂ q) st)
    (prog : ProbOracleComp spec₅ α) (s : S) (ext : Ext) :
    ProbOracleComp.runWith O
        ((OracleComp.interpret
          (OracleComp.sumHandler
            (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))) h)
          (ProbOracleComp.simulate a₁ (ProbOracleComp.simulate a₂ prog))).run s) ext =
      ProbOracleComp.runWith O
        ((OracleComp.interpret
          (OracleComp.sumHandler
            (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))) h)
          (ProbOracleComp.simulate b₁ (ProbOracleComp.simulate b₂ prog))).run s) ext := by
  rw [ProbOracleComp.runWith_run_interpret, ProbOracleComp.runWith_run_interpret,
    ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_simulate,
    ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_simulate]
  congr 1; congr 1; funext q st; exact hstep q st

private theorem eval_clawReductionRunWord_eq {M' Message Tail : Type}
    {encM' : M' ↪ List Bool} {encM : Message ↪ List Bool} {encT : Tail ↪ List Bool}
    [DecidableEq Message] [DecidableEq Tail]
    (D : Decoder encM') (decM : Decoder encM) (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ)
    (targetWord : List Bool → List Bool → List Bool → List Bool)
    (embedWord : List Bool → M' → List Bool)
    (J : Message → List Bool → Message × Tail)
    (embed : M' → Message)
    (n : ℕ) (paramWord pk sk : List Bool)
    (hembedEq : ∀ m', embedWord paramWord m' = encM (embed m'))
    (htargetEq : ∀ w r, targetWord paramWord w r = encProd encM encT (J (decM.decode w) r))
    (hbound : ∀ msg sig, sig ∈ (ProbComp.eval (S.sign sk msg)).support →
      sig.length ≤ sigBound n msg.length)
    (B : WordExtractedForgerOf M') :
    (ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (fun q log =>
          (fun sig =>
            (sig, log ++ [((decM.decode (wordPairDecoder.decode q.2).1,
              (wordPairDecoder.decode q.2).2), sig)])) <$>
            S.sign sk (encProd encM encT
              (J (decM.decode (wordPairDecoder.decode q.2).1)
                (wordPairDecoder.decode q.2).2))))
      (clawReductionRunWord D S sigBound targetWord embedWord B n
        (encWordPair (pk, paramWord)))).run [])).map
      (fun ⟨⟨tok, logged⟩, log⟩ =>
        (⟨tok, logged.map fun c => (⟨decM.decode c.message, c.opening, c.preimage⟩ :
          ClawClaim Message (List Bool) (List Bool))⟩, log)) =
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (fun q log =>
          (fun r => (r, log ++ [(q, r)])) <$> S.sign sk (encProd encM encT (J q.1 q.2))))
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (clawReductionHandler (targetScheme S (encProd encM encT) n) J embed pk))
        (WordExtractedForgerOf.toTyped D (B.atKey paramWord) n pk)).run [])).run []) := by
  let extOracle :
      (Message × List Bool) →
        StateT (List ((Message × List Bool) × List Bool)) PMF (List Bool) :=
    fun q log => (ProbComp.eval (S.sign sk (encProd encM encT (J q.1 q.2)))).map fun sig =>
      (sig, log ++ [(q, sig)])
  let wordClawOracle :
      Unit × List Bool → StateT (List ((Message × List Bool) × List Bool)) PMF (List Bool) :=
    fun q log =>
      let decQ := wordPairDecoder.decode q.2
      extOracle (decM.decode decQ.1, decQ.2) log
  let decClaim : WordClawClaim → ClawClaim Message (List Bool) (List Bool) :=
    fun c => ⟨decM.decode c.message, c.opening, c.preimage⟩
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.eval_run_interpret_eq_runWith]
  dsimp only [clawReductionRunWord, WordExtractedForgerOf.toTyped, WordExtractedForgerOf.atKey]
  simp only [ProbComp.eval_map]
  simpa only [List.map_nil] using runWith_interpret_map_state_simulate wordClawOracle extOracle
    (clawReductionHandlerWord D S sigBound targetWord embedWord n (encWordPair (pk, paramWord)))
    (clawReductionHandler (targetScheme S (encProd encM encT) n) J embed pk)
    (fun req : Unit × List Bool => ProbOracleComp.query ((payloadDecoderOf D).decode req.2))
    (List.map decClaim)
    (fun req acc ext => by
      simp only [clawReductionHandlerWord, clawReductionHandler, wordPairDecoder.decode_enc,
        wordClawOracle, extOracle, hembedEq, decM.decode_enc, runWith_norm, pmf_norm]
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun sig hsig => ?_
      have hlen : sig.length ≤ sigBound n (targetWord paramWord
          (encM (embed ((payloadDecoderOf D).decode req.2).message))
          ((payloadDecoderOf D).decode req.2).opening).length := by
        rw [htargetEq, decM.decode_enc]
        exact hbound _ sig hsig
      rw [List.take_of_length_le hlen]
      simp only [stepValidClaim]
      have hmem :
          encProd encM encT (J (embed ((payloadDecoderOf D).decode req.2).message)
              ((payloadDecoderOf D).decode req.2).opening) ∈
            (acc.map decClaim).map (fun c => encProd encM encT (J c.message c.opening)) ↔
          J (embed ((payloadDecoderOf D).decode req.2).message)
              ((payloadDecoderOf D).decode req.2).opening ∈
            (acc.map decClaim).map fun c => J c.message c.opening := by
        simpa [List.map_map, Function.comp_def] using
          List.mem_map_of_injective (f := encProd encM encT) (encProd encM encT).injective
            (l := (acc.map decClaim).map fun c => J c.message c.opening)
      refine congrArg PMF.pure (Prod.ext (Prod.ext rfl ?_) rfl)
      rw [apply_ite (List.map decClaim)]
      refine ite_congr (propext ?_) ?_ (fun _ => rfl)
      · simp only [htargetEq, decM.decode_enc, targetScheme_verify,
          Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, decClaim]
        refine and_congr Iff.rfl (not_congr ?_)
        simpa [decClaim, List.map_map, Function.comp_def] using hmem
      · intro _
        simp only [List.map_append, List.map_singleton, decClaim, decM.decode_enc])
    (B n (encWordPair (pk, paramWord))) [] []

/-- At every `(n, paramWord)`, `(clawReductionWord ... B).toTyped decM n paramWord` has the exact
`PMF` law of `ACTMQ.clawReduction` inside `ACTMQ.runClaw` on `targetScheme S (encProd encM encT) n`
and `WordExtractedForgerOf.toTyped D (B.atKey paramWord) n`. -/
theorem eval_runClaw_clawReductionWord_eq {M' Message Tail : Type}
    {encM' : M' ↪ List Bool} {encM : Message ↪ List Bool} {encT : Tail ↪ List Bool}
    [DecidableEq Message] [DecidableEq Tail]
    (D : Decoder encM') (decM : Decoder encM) (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ)
    (targetWord : List Bool → List Bool → List Bool → List Bool)
    (embedWord : List Bool → M' → List Bool)
    (J : Message → List Bool → Message × Tail)
    (embed : M' → Message)
    (n : ℕ) (paramWord : List Bool)
    (hembedEq : ∀ m', embedWord paramWord m' = encM (embed m'))
    (htargetEq : ∀ w r, targetWord paramWord w r = encProd encM encT (J (decM.decode w) r))
    (hbound : ∀ pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support →
      ∀ msg sig, sig ∈ (ProbComp.eval (S.sign sk msg)).support →
        sig.length ≤ sigBound n msg.length)
    (B : WordExtractedForgerOf M') :
    ProbComp.eval (runClaw (targetScheme S (encProd encM encT) n) J
      ((clawReductionWord D S sigBound targetWord embedWord B).toTyped decM n paramWord)) =
      ProbComp.eval (runClaw (targetScheme S (encProd encM encT) n) J
        (clawReduction (targetScheme S (encProd encM encT) n) J embed
          (WordExtractedForgerOf.toTyped D (B.atKey paramWord) n))) := by
  simp only [runClaw, targetScheme_keyGen, targetScheme_sign, WordClawAdversary.toTyped,
    clawReductionWord, clawReduction, ProbComp.eval_bind, ProbComp.eval_pure]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
  let decClaim : WordClawClaim → ClawClaim Message (List Bool) (List Bool) :=
    fun c => ⟨decM.decode c.message, c.opening, c.preimage⟩
  have hrun := eval_clawReductionRunWord_eq D decM S sigBound targetWord embedWord J embed
    n paramWord pk sk hembedEq htargetEq (hbound pk sk hkeys) B
  rw [ProbOracleComp.eval_run_interpret_eq_runWith,
    ProbOracleComp.eval_run_interpret_eq_runWith] at hrun
  simp only [ProbComp.eval_map] at hrun
  simp only [ProbOracleComp.runLog, ProbOracleComp.runState, ProbOracleComp.simulate_map,
    ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_simulate_eta, ProbOracleComp.runWith_query,
    ProbComp.eval_map, wordPairDecoder.decode_enc]
  rw [← hrun, PMF.bind_map, PMF.bind_map, PMF.bind_map, PMF.bind_bind]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun res _ => ?_
  rcases res with ⟨⟨tok, logged⟩, log⟩
  dsimp only [Function.comp_def, Prod.map, id_eq]
  have hmem :
      targetWord paramWord (embedWord paramWord tok.payload.message) tok.payload.opening ∈
          logged.map (fun c => targetWord paramWord c.message c.opening) ↔
        J (embed tok.payload.message) tok.payload.opening ∈
          (logged.map decClaim).map fun c => J c.message c.opening := by
    have hmap_tgt : (logged.map decClaim).map (fun c => encProd encM encT (J c.message c.opening)) =
        logged.map fun c => targetWord paramWord c.message c.opening := by
      simp only [decClaim, List.map_map, Function.comp_def, htargetEq]
    rw [← hmap_tgt, htargetEq, hembedEq, decM.decode_enc]
    simpa [List.map_map, Function.comp_def] using
      List.mem_map_of_injective (f := encProd encM encT) (encProd encM encT).injective
        (l := (logged.map decClaim).map fun c => J c.message c.opening)
  rw [apply_ite wordClawClaimListDecoder.decode,
    wordClawClaimListDecoder.decode_enc, wordClawClaimListDecoder.decode_enc,
    apply_ite (List.map decClaim), List.map_cons, List.map_nil,
    apply_ite (fun cs => PMF.pure ({ publicKey := pk, claims := cs, log := log } :
      ClawExecution (List Bool) Message (List Bool) (List Bool))),
    apply_ite (ProbOracleComp.runWith _ · _), ProbOracleComp.runWith_pure,
    ProbOracleComp.runWith_pure,
    apply_ite (PMF.bind · _), PMF.pure_bind, PMF.pure_bind]
  refine ite_congr (propext ?_) (fun _ => by simp only [decClaim, hembedEq, decM.decode_enc])
    (fun _ => rfl)
  simp only [htargetEq, hembedEq, decM.decode_enc, targetScheme_verify,
    Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
  exact and_congr Iff.rfl (not_congr <| by
    simpa [htargetEq, hembedEq, decM.decode_enc, List.map_map, Function.comp_def] using hmem)

/-- Exact `clawExperiment` `PMF` law equality between `clawReductionWord` and `ACTMQ.clawReduction`.
-/
theorem eval_clawExperiment_clawReductionWord_eq {M' Message Tail : Type}
    {encM' : M' ↪ List Bool} {encM : Message ↪ List Bool} {encT : Tail ↪ List Bool}
    [DecidableEq Message] [DecidableEq Tail]
    (D : Decoder encM') (decM : Decoder encM) (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ)
    (targetWord : List Bool → List Bool → List Bool → List Bool)
    (embedWord : List Bool → M' → List Bool)
    (J : Message → List Bool → Message × Tail)
    (embed : M' → Message)
    (n : ℕ) (paramWord : List Bool)
    (hembedEq : ∀ m', embedWord paramWord m' = encM (embed m'))
    (htargetEq : ∀ w r, targetWord paramWord w r = encProd encM encT (J (decM.decode w) r))
    (hbound : ∀ pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support →
      ∀ msg sig, sig ∈ (ProbComp.eval (S.sign sk msg)).support →
        sig.length ≤ sigBound n msg.length)
    (B : WordExtractedForgerOf M') :
    ProbComp.eval (clawExperiment (targetScheme S (encProd encM encT) n) J
      ((clawReductionWord D S sigBound targetWord embedWord B).toTyped decM n paramWord)) =
      ProbComp.eval (clawExperiment (targetScheme S (encProd encM encT) n) J
        (clawReduction (targetScheme S (encProd encM encT) n) J embed
          (WordExtractedForgerOf.toTyped D (B.atKey paramWord) n))) := by
  simp only [clawExperiment, ProbComp.eval_map,
    eval_runClaw_clawReductionWord_eq D decM S sigBound targetWord embedWord J embed n paramWord
      hembedEq htargetEq hbound B]

/-! ### Reduction 3: `gCollisionReductionWord` and `CollisionResistantFor` bridge -/

/-- Uniform word-level realization of `ACTMQ.gCollisionReduction`: runs `bindingReductionWord` on
`targetWord` and extracts the opening pair `(w.first.opening, w.second.opening)`. -/
def gCollisionReductionWord {Message : Type} {encM : Message ↪ List Bool}
    (S : WordSignatureScheme) (targetWord : ℕ → List Bool → Message → List Bool → List Bool)
    (D : Decoder encM) (B : WordExtractedForgerOf Message) (n : ℕ) (paramWord : List Bool) :
    ProbComp (Option (List Bool × List Bool)) :=
  (fun opt => opt.map fun w => (w.first.opening, w.second.opening)) <$>
    bindingReductionWord S targetWord D B n paramWord

/-- `gCollisionReductionWord` is uniform strict PPT in `(n, paramWord)` whenever `targetWord`
and `B` are efficient. -/
@[program_certificate]
theorem isPPTOn_gCollisionReductionWord {Message : Type} {encM : Message ↪ List Bool}
    (S : WordSignatureScheme)
    {targetWord : ℕ → List Bool → Message → List Bool → List Bool}
    (htarget : ComputableInPolyTime
      (fun p : ℕ × List Bool × Message × List Bool => targetWord p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encTargetArgsOf encM) encBits)
    (D : Decoder encM) {B : WordExtractedForgerOf Message} (hB : IsOraclePPT (encTokenOf encM) B) :
    IsPPTOn encParamInput (encOption encWordPair)
      (fun p => gCollisionReductionWord S targetWord D B p.1 p.2) := by
  have := isPPTOn_bindingReductionWord S htarget D hB
  realize_ppt [gCollisionReductionWord]

private theorem findBindingWitness_encTarget_eq {Message Target : Type} [DecidableEq Target]
    (encT : Target ↪ List Bool) (target : Message → List Bool → Target)
    (payload : Payload Message (List Bool))
    (log : List (Payload Message (List Bool) × List Bool)) :
    findBindingWitness (fun m r => encT (target m r)) payload log =
      findBindingWitness target payload log := by
  simp only [findBindingWitness]
  congr 2
  funext entry
  exact decide_eq_decide.mpr encT.injective.eq_iff

/-- Exact `PMF` law equality between `gCollisionReductionWord` and `ACTMQ.gCollisionReduction` on
`targetScheme S encT n`. -/
theorem eval_gCollisionReductionWord_eq {Message Target : Type} {encM : Message ↪ List Bool}
    [DecidableEq Target]
    (S : WordSignatureScheme) (encT : Target ↪ List Bool)
    (targetWord : ℕ → List Bool → Message → List Bool → List Bool)
    (D : Decoder encM) (target : Message → List Bool → Target)
    (n : ℕ) (paramWord : List Bool)
    (htargetEq : ∀ m r, targetWord n paramWord m r = encT (target m r))
    (B : WordExtractedForgerOf Message) :
    ProbComp.eval (gCollisionReductionWord S targetWord D B n paramWord) =
      ProbComp.eval (gCollisionReduction (targetScheme S encT n) target
        (WordExtractedForgerOf.toTyped D (B.atKey paramWord) n)) := by
  simp only [gCollisionReductionWord, gCollisionReduction, bindingReductionWord, bindingReduction,
    ProbComp.eval_map, PMF.map_comp, Function.comp_def]
  rw [show targetWord n paramWord = fun m r => encT (target m r) from
    funext fun m => funext (htargetEq m)]
  simp_rw [findBindingWitness_encTarget_eq encT target]
  have hrun :
      ProbComp.eval (runExtractedWord S targetWord D B n paramWord) =
        ProbComp.eval (runExtracted (targetScheme S encT n) target
          (WordExtractedForgerOf.toTyped D (B.atKey paramWord) n)) := by
    simp only [runExtractedWord, runExtracted, targetScheme_keyGen, targetScheme_sign,
      WordExtractedForgerOf.toTyped, WordExtractedForgerOf.atKey, ProbComp.eval_bind,
      ProbComp.eval_pure, ProbOracleComp.runLog, ProbOracleComp.runState]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun keys _ => ?_
    rw [ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.eval_run_interpret_eq_runWith,
      ProbOracleComp.simulate, OracleComp.substitute_eq_interpret,
      ProbOracleComp.runWith_interpret_sumHandler]
    congr 2
    funext req acc
    rw [ProbOracleComp.runWith_query]
    simp only [htargetEq]
  exact congrArg (PMF.map _) hrun

/-- Exact `gCollisionExperiment` `PMF` law equality for `gCollisionReductionWord`. -/
theorem eval_gCollisionExperiment_gCollisionReductionWord_eq {Message Tail Target : Type}
    {encM : Message ↪ List Bool} [DecidableEq Tail] [DecidableEq Target]
    (S : WordSignatureScheme) (encT : Target ↪ List Bool)
    (G : List Bool → Tail)
    (targetWord : ℕ → List Bool → Message → List Bool → List Bool)
    (D : Decoder encM) (target : Message → List Bool → Target)
    (n : ℕ) (paramWord : List Bool)
    (htargetEq : ∀ m r, targetWord n paramWord m r = encT (target m r))
    (B : WordExtractedForgerOf Message) :
    ProbComp.eval (gCollisionExperiment G (gCollisionReductionWord S targetWord D B n paramWord)) =
      ProbComp.eval (gCollisionExperiment G (gCollisionReduction (targetScheme S encT n) target
        (WordExtractedForgerOf.toTyped D (B.atKey paramWord) n))) := by
  simp only [gCollisionExperiment, ProbComp.eval_map,
    eval_gCollisionReductionWord_eq S encT targetWord D target n paramWord htargetEq B]

/-- Parameterized `CollisionFinderFor` adapter built from `gCollisionReductionWord` by mapping
`none` to `([], [])`. -/
def gCollisionFinderWord {Param : Type} (encParam : Param ↪ List Bool)
    {Message : Type} {encM : Message ↪ List Bool}
    (S : WordSignatureScheme) (targetWord : ℕ → List Bool → Message → List Bool → List Bool)
    (D : Decoder encM) (B : WordExtractedForgerOf Message) : CollisionFinderFor Param :=
  fun n d => (fun opt => opt.getD ([], [])) <$>
    gCollisionReductionWord S targetWord D B n (encParam d)

/-- `gCollisionFinderWord` is uniform strict PPT in `(n, encParam d)`. -/
@[program_certificate]
theorem isPPTOn_gCollisionFinderWord {Param : Type} {encParam : Param ↪ List Bool}
    (hencParam : ComputableInPolyTime encParam encParam encBits)
    {Message : Type} {encM : Message ↪ List Bool}
    (S : WordSignatureScheme)
    {targetWord : ℕ → List Bool → Message → List Bool → List Bool}
    (htarget : ComputableInPolyTime
      (fun p : ℕ × List Bool × Message × List Bool => targetWord p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encTargetArgsOf encM) encBits)
    (D : Decoder encM) {B : WordExtractedForgerOf Message} (hB : IsOraclePPT (encTokenOf encM) B) :
    IsPPTOn (encProd encUnary encParam) (encProd encBits encBits)
      (fun p => gCollisionFinderWord encParam S targetWord D B p.1 p.2) := by
  have := isPPTOn_gCollisionReductionWord S htarget D hB
  realize_ppt [gCollisionFinderWord]

/-! ### Section 5: Word-level ACT-MQ primitives, `actNoteForgerWord`, and conservation -/

/-- Word-level computational implementation of VOLE-ACT-MQ cryptographic primitives
`(F, G, encodeState, refundEmbed)` relative to parameter encoding `encParam`, message decoders
`decMsg`, and tail decoders `decTail`. -/
structure WordActMQOps {Param : Type} (encParam : Param ↪ List Bool)
    {Message Tail : Param → Type} [∀ d, AddCommGroup (Message d)]
    {encMsg : ∀ d, Message d ↪ List Bool} (decMsg : ∀ d, Decoder (encMsg d))
    {encTail : ∀ d, Tail d ↪ List Bool} (decTail : ∀ d, Decoder (encTail d))
    (F : ∀ d, List Bool → Message d) (G : ∀ d, List Bool → Tail d)
    (encodeState : ∀ d, List Bool → List Bool → ℕ → Message d)
    (refundEmbed : ∀ d, ℕ → Message d) where
  /-- Word-level canonicalizer `w ↦ encMsg d ((decMsg d).decode w)`. -/
  canonMsgWord : List Bool → List Bool → List Bool
  /-- Word-level canonicalizer `w ↦ encTail d ((decTail d).decode w)`. -/
  canonTailWord : List Bool → List Bool → List Bool
  /-- Word-level addition `(w₁, w₂) ↦ encMsg d ((decMsg d).decode w₁ + (decMsg d).decode w₂)`. -/
  addMsgWord : List Bool → List Bool → List Bool → List Bool
  /-- Word-level public map `F`: `(paramWord, r) ↦ encMsg d (F d r)`. -/
  fWord : List Bool → List Bool → List Bool
  /-- Word-level binding hash `G`: `(paramWord, r) ↦ encTail d (G d r)`. -/
  gWord : List Bool → List Bool → List Bool
  /-- Word-level state encoder `(paramWord, nf, ctx, t) ↦ encMsg d (encodeState d nf ctx t)`. -/
  encodeStateWord : List Bool → List Bool → List Bool → ℕ → List Bool
  /-- Word-level refund encoder `(paramWord, x) ↦ encMsg d (refundEmbed d x)`. -/
  refundEmbedWord : List Bool → ℕ → List Bool
  canonMsgWord_polyTime : ComputableInPolyTime
    (fun p : List Bool × List Bool => canonMsgWord p.1 p.2) (encProd encBits encBits) encBits
  canonTailWord_polyTime : ComputableInPolyTime
    (fun p : List Bool × List Bool => canonTailWord p.1 p.2) (encProd encBits encBits) encBits
  addMsgWord_polyTime : ComputableInPolyTime
    (fun p : List Bool × List Bool × List Bool => addMsgWord p.1 p.2.1 p.2.2)
    encWordTriple encBits
  fWord_polyTime : ComputableInPolyTime
    (fun p : List Bool × List Bool => fWord p.1 p.2) (encProd encBits encBits) encBits
  gWord_polyTime : ComputableInPolyTime
    (fun p : List Bool × List Bool => gWord p.1 p.2) (encProd encBits encBits) encBits
  encodeStateWord_polyTime : ComputableInPolyTime
    (fun p : List Bool × Conservation.ComInput =>
      encodeStateWord p.1 p.2.nullifier p.2.context p.2.credit)
    (encProd encBits Conservation.encComInput) encBits
  refundEmbedWord_polyTime : ComputableInPolyTime
    (fun p : List Bool × ℕ => refundEmbedWord p.1 p.2) (encProd encBits encNat) encBits
  canonMsgWord_eq : ∀ d w,
    canonMsgWord (encParam d) w = encMsg d ((decMsg d).decode w)
  canonTailWord_eq : ∀ d w,
    canonTailWord (encParam d) w = encTail d ((decTail d).decode w)
  addMsgWord_eq : ∀ d w₁ w₂,
    addMsgWord (encParam d) w₁ w₂ = encMsg d ((decMsg d).decode w₁ + (decMsg d).decode w₂)
  fWord_eq : ∀ d r, fWord (encParam d) r = encMsg d (F d r)
  gWord_eq : ∀ d r, gWord (encParam d) r = encTail d (G d r)
  encodeStateWord_eq : ∀ d nf ctx t,
    encodeStateWord (encParam d) nf ctx t = encMsg d (encodeState d nf ctx t)
  refundEmbedWord_eq : ∀ d x,
    refundEmbedWord (encParam d) x = encMsg d (refundEmbed d x)

namespace WordActMQOps

section
variable {Param : Type} {encParam : Param ↪ List Bool}
  {Message Tail : Param → Type} [∀ d, AddCommGroup (Message d)]
  {encMsg : ∀ d, Message d ↪ List Bool} {decMsg : ∀ d, Decoder (encMsg d)}
  {encTail : ∀ d, Tail d ↪ List Bool} {decTail : ∀ d, Decoder (encTail d)}
  {F : ∀ d, List Bool → Message d} {G : ∀ d, List Bool → Tail d}
  {encodeState : ∀ d, List Bool → List Bool → ℕ → Message d}
  {refundEmbed : ∀ d, ℕ → Message d}
  (ops : WordActMQOps encParam decMsg decTail F G encodeState refundEmbed)

/-- Word-level canonicalizer for `encProd (encMsg d) (encTail d)` commitments decoded via
`Decoder.pair (decMsg d) (decTail d)`. -/
private def canonCommitWord (paramWord cWord : List Bool) : List Bool :=
  let (wM, wT) := wordPairDecoder.decode cWord
  encWordPair (ops.canonMsgWord paramWord wM, ops.canonTailWord paramWord wT)

private theorem canonCommitWord_eq (d : Param) (cWord : List Bool) :
    ops.canonCommitWord (encParam d) cWord =
      encProd (encMsg d) (encTail d) ((Decoder.pair (decMsg d) (decTail d)).decode cWord) := by
  dsimp only [canonCommitWord, wordPairDecoder, Decoder.pair, encWordPair]
  simp only [Decoder.bits, encProd_apply, encBits_apply, ops.canonMsgWord_eq,
    ops.canonTailWord_eq]
  rfl

private theorem canonCommitWord_polyTime :
    ComputableInPolyTime (fun p : List Bool × List Bool => ops.canonCommitWord p.1 p.2)
      (encProd encBits encBits) encBits := by
  realize_ppt [canonCommitWord]

/-- Word-level realization of `ACTMQ.actCom`. -/
def comWord (paramWord nf ctx : List Bool) (credit : ℕ) (opening : List Bool) : List Bool :=
  encWordPair
    (ops.addMsgWord paramWord (ops.fWord paramWord opening)
      (ops.encodeStateWord paramWord nf ctx credit),
     ops.gWord paramWord opening)

theorem comWord_eq (d : Param) (nf ctx : List Bool) (credit : ℕ) (opening : List Bool) :
    ops.comWord (encParam d) nf ctx credit opening =
      encProd (encMsg d) (encTail d)
        (actCom (F d) (G d) (encodeState d) nf ctx credit opening) := by
  simp only [comWord, actCom, encWordPair, encProd_apply, encBits_apply,
    ops.fWord_eq, ops.encodeStateWord_eq, ops.addMsgWord_eq, ops.gWord_eq,
    (decMsg d).decode_enc]

theorem comWord_polyTime :
    ComputableInPolyTime
      (fun p : List Bool × Conservation.ComInput =>
        ops.comWord p.1 p.2.nullifier p.2.context p.2.credit p.2.opening)
      (encProd encBits Conservation.encComInput) encBits := by
  realize_ppt [comWord]

/-- Word-level realization of `ACTMQ.actEmbed`. -/
def embedWord (paramWord : List Bool) (note : Credit.Note (List Bool) (List Bool)) : List Bool :=
  ops.addMsgWord paramWord
    (ops.encodeStateWord paramWord note.nullifier note.context note.credit)
    (ops.refundEmbedWord paramWord note.refund)

theorem embedWord_eq (d : Param) (note : Credit.Note (List Bool) (List Bool)) :
    ops.embedWord (encParam d) note =
      encMsg d (actEmbed (encodeState d) (refundEmbed d) note) := by
  simp only [embedWord, actEmbed, ops.encodeStateWord_eq, ops.refundEmbedWord_eq,
    ops.addMsgWord_eq, (decMsg d).decode_enc]

theorem embedWord_polyTime :
    ComputableInPolyTime
      (fun p : List Bool × Credit.Note (List Bool) (List Bool) => ops.embedWord p.1 p.2)
      (encProd encBits Conservation.encCreditNote) encBits := by
  have henc : ComputableInPolyTime
      (fun p : List Bool × Credit.Note (List Bool) (List Bool) =>
        ops.encodeStateWord p.1 p.2.nullifier p.2.context p.2.credit)
      (encProd encBits Conservation.encCreditNote) encBits :=
    ops.encodeStateWord_polyTime.comp
      (g := fun p : List Bool × Credit.Note (List Bool) (List Bool) =>
        (p.1, Conservation.ComInput.mk p.2.nullifier p.2.context p.2.credit [])) (by realize_ppt)
  realize_ppt [embedWord]

/-- Word-level realization of `UOV.structuredTarget F G`. -/
def targetWord (paramWord mWord r : List Bool) : List Bool :=
  encWordPair
    (ops.addMsgWord paramWord (ops.fWord paramWord r) (ops.canonMsgWord paramWord mWord),
     ops.gWord paramWord r)

theorem targetWord_eq (d : Param) (w r : List Bool) :
    ops.targetWord (encParam d) w r =
      encProd (encMsg d) (encTail d)
        (UOV.structuredTarget (F d) (G d) ((decMsg d).decode w) r) := by
  simp only [targetWord, UOV.structuredTarget, encWordPair, encProd_apply, encBits_apply,
    ops.fWord_eq, ops.canonMsgWord_eq, ops.addMsgWord_eq, ops.gWord_eq,
    (decMsg d).decode_enc]

theorem targetWord_polyTime :
    ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool => ops.targetWord p.1 p.2.1 p.2.2)
      encWordTriple encBits := by
  realize_ppt [targetWord]

/-- Word-level realization of `ACTMQ.actTag`. -/
private def tagWord (paramWord cWord : List Bool) (refund : ℕ) : List Bool :=
  let (wM, wT) := wordPairDecoder.decode cWord
  encWordPair
    (ops.addMsgWord paramWord
      (ops.canonMsgWord paramWord wM) (ops.refundEmbedWord paramWord refund),
     ops.canonTailWord paramWord wT)

private theorem tagWord_eq (d : Param) (cWord : List Bool) (refund : ℕ) :
    ops.tagWord (encParam d) cWord refund =
      encProd (encMsg d) (encTail d)
        (actTag (refundEmbed d) ((Decoder.pair (decMsg d) (decTail d)).decode cWord) refund) := by
  dsimp only [tagWord, actTag, wordPairDecoder, Decoder.pair, encWordPair]
  simp only [Decoder.bits, encProd_apply, encBits_apply, ops.canonMsgWord_eq,
    ops.refundEmbedWord_eq, ops.addMsgWord_eq, ops.canonTailWord_eq, (decMsg d).decode_enc]
  rfl

private theorem tagWord_polyTime :
    ComputableInPolyTime
      (fun p : List Bool × List Bool × ℕ => ops.tagWord p.1 p.2.1 p.2.2)
      (encProd encBits (encProd encBits encNat)) encBits := by
  realize_ppt [tagWord]

/-- Word-level `Conservation.acceptLocal` check for VOLE-ACT-MQ over `WordActMQOps` and `S`. -/
private def actAcceptLocalWord (S : WordSignatureScheme) (paramWord spk : List Bool) :
    Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) → Bool
  | .issue req =>
      decide (ops.comWord paramWord req.nullifier req.ctx req.amount req.opening =
        ops.canonCommitWord paramWord req.commitment)
  | .spend req =>
      S.verify spk (ops.targetWord paramWord (ops.embedWord paramWord req.inputNote) req.oldOpening)
          req.signature &&
        decide (ops.comWord paramWord req.newNullifier req.ctx req.newCredit req.newOpening =
          ops.canonCommitWord paramWord req.changeCommitment) &&
        decide (req.oldCredit + req.oldRefund = req.newCredit + req.debit)

end

end WordActMQOps

end

public section

namespace WordActMQOps

section
variable {Param : Type} {encParam : Param ↪ List Bool}
  {Message Tail : Param → Type} [∀ d, AddCommGroup (Message d)]
  {encMsg : ∀ d, Message d ↪ List Bool} {decMsg : ∀ d, Decoder (encMsg d)}
  {encTail : ∀ d, Tail d ↪ List Bool} {decTail : ∀ d, Decoder (encTail d)}
  {F : ∀ d, List Bool → Message d} {G : ∀ d, List Bool → Tail d}
  {encodeState : ∀ d, List Bool → List Bool → ℕ → Message d}
  {refundEmbed : ∀ d, ℕ → Message d}
  (ops : WordActMQOps encParam decMsg decTail F G encodeState refundEmbed)

/-- Word-level `Conservation.acceptRequest` check for VOLE-ACT-MQ over `WordActMQOps` and `S`. -/
def actAcceptRequestWord (S : WordSignatureScheme) (paramWord spk : List Bool)
    (accepted : List (Conservation.Request (List Bool) (List Bool) (List Bool)
      (List Bool) (List Bool))) :
    Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) → Bool
  | .issue req => ops.actAcceptLocalWord S paramWord spk (.issue req)
  | .spend req =>
      ops.actAcceptLocalWord S paramWord spk (.spend req) &&
        !Conservation.hasSpentNullifier accepted req.ctx req.nullifier

private theorem hasSpentNullifier_map_requestMapCommitment
    {Nullifier Context Opening C₁ C₂ Sig : Type}
    [DecidableEq Nullifier] [DecidableEq Context]
    (f : C₁ → C₂)
    (reqs : List (Conservation.Request Nullifier Context Opening C₁ Sig))
    (ctx : Context) (nf : Nullifier) :
    Conservation.hasSpentNullifier (reqs.map (requestMapCommitment f)) ctx nf =
      Conservation.hasSpentNullifier reqs ctx nf := by
  simp only [Conservation.hasSpentNullifier, List.any_map]
  congr 1
  funext r
  cases r <;> rfl

theorem actAcceptRequestWord_eq (S : WordSignatureScheme) (n : ℕ) (d : Param)
    [DecidableEq (Message d)] [DecidableEq (Tail d)] (spk : List Bool)
    (accepted : List (Conservation.Request (List Bool) (List Bool) (List Bool)
      (List Bool) (List Bool)))
    (req : Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) :
    ops.actAcceptRequestWord S (encParam d) spk accepted req =
      Conservation.acceptRequest (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
        (targetScheme S (encProd (encMsg d) (encTail d)) n) spk
        (accepted.map (requestMapCommitment (Decoder.pair (decMsg d) (decTail d)).decode))
        (requestMapCommitment (Decoder.pair (decMsg d) (decTail d)).decode req) := by
  cases req with
  | issue ir =>
    simp only [actAcceptRequestWord, actAcceptLocalWord, Conservation.acceptRequest,
      Conservation.acceptLocal, requestMapCommitment, ops.comWord_eq, ops.canonCommitWord_eq,
      (encProd (encMsg d) (encTail d)).injective.eq_iff]
  | spend sr =>
    simp only [actAcceptRequestWord, actAcceptLocalWord, Conservation.acceptRequest,
      Conservation.acceptLocal, requestMapCommitment, targetScheme_verify,
      Conservation.SpendRequest.inputNote, credit_target_actCom_actTag,
      ops.targetWord_eq, ops.embedWord_eq, ops.comWord_eq, ops.canonCommitWord_eq,
      (decMsg d).decode_enc, (encProd (encMsg d) (encTail d)).injective.eq_iff,
      hasSpentNullifier_map_requestMapCommitment]

private theorem computableInPolyTime_actAcceptRequestWord (S : WordSignatureScheme) :
    ComputableInPolyTime
      (fun p : (List Bool × List Bool) ×
          List (Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) ×
          Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) =>
        ops.actAcceptRequestWord S p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd encWordPair (encProd Conservation.encRequestLog Conservation.encWordRequest))
      encBool := by
  have := ops.canonCommitWord_polyTime
  have := ops.targetWord_polyTime
  have := ops.embedWord_polyTime
  have := Conservation.computableInPolyTime_hasSpentNullifier
  let ETy := (List Bool × List Bool) ×
    List (Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) ×
    Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
  let encE := encProd encWordPair (encProd Conservation.encRequestLog Conservation.encWordRequest)
  have hcomI : ComputableInPolyTime
      (fun q : ETy × Conservation.IssueRequest (List Bool) (List Bool) (List Bool) (List Bool) =>
        ops.comWord q.1.1.1 q.2.nullifier q.2.ctx q.2.amount q.2.opening)
      (encProd encE Conservation.encIssueRequest) encBits :=
    ops.comWord_polyTime.comp
      (g := fun q : ETy ×
          Conservation.IssueRequest (List Bool) (List Bool) (List Bool) (List Bool) =>
        (q.1.1.1, Conservation.ComInput.mk q.2.nullifier q.2.ctx q.2.amount q.2.opening))
      (by realize_ppt)
  have hcomS : ComputableInPolyTime
      (fun q : ETy ×
          Conservation.SpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) =>
        ops.comWord q.1.1.1 q.2.newNullifier q.2.ctx q.2.newCredit q.2.newOpening)
      (encProd encE Conservation.encSpendRequest) encBits :=
    ops.comWord_polyTime.comp
      (g := fun q : ETy ×
          Conservation.SpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) =>
        (q.1.1.1,
          Conservation.ComInput.mk q.2.newNullifier q.2.ctx q.2.newCredit q.2.newOpening))
      (by realize_ppt)
  exact Conservation.computableInPolyTime_requestElim
    (fun p i => ops.actAcceptLocalWord S p.1.1 p.1.2 (.issue i))
    (fun p s => ops.actAcceptLocalWord S p.1.1 p.1.2 (.spend s) &&
      !Conservation.hasSpentNullifier p.2.1 s.ctx s.nullifier)
    ((ComputableInPolyTime.snd _ _).snd')
    (by realize_ppt [actAcceptLocalWord])
    (by realize_ppt [actAcceptLocalWord, Conservation.SpendRequest.inputNote])
    fun p => by cases p.2.2 <;> rfl

/-- Stateful handler used by `actNoteForgerWord`: instantiates
`Conservation.noteForgerHandlerWordOf` with `actAcceptRequestWord` and `targetWord`. -/
private def actNoteForgerHandlerWord (sigBound : ℕ → ℕ → ℕ) (S : WordSignatureScheme)
    (n : ℕ) (keys : List Bool) (req : Unit × List Bool)
    (accepted : List (Conservation.Request (List Bool) (List Bool) (List Bool)
      (List Bool) (List Bool))) :
    WordOracleComp Unit
      (List Bool ×
        List (Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))) :=
  Conservation.noteForgerHandlerWordOf sigBound
    (fun _ keys accepted decReq =>
      let (spk, paramWord) := wordPairDecoder.decode keys
      ops.actAcceptRequestWord S paramWord spk accepted decReq)
    (fun _ keys out =>
      let (_, paramWord) := wordPairDecoder.decode keys
      ops.targetWord paramWord (ops.embedWord paramWord out.message) out.opening)
    n keys req accepted

private theorem isOraclePPTOn_actNoteForgerHandlerWord (sigBound : ℕ → ℕ → ℕ)
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) encNatPair encUnary)
    (S : WordSignatureScheme) :
    IsOraclePPTOn Conservation.encRequestCall Conservation.encRequestReply
      (fun ⟨caller, req, accepted⟩ =>
        ops.actNoteForgerHandlerWord sigBound S caller.1 caller.2 req accepted) := by
  have := ops.computableInPolyTime_actAcceptRequestWord S
  have := ops.targetWord_polyTime
  have := ops.embedWord_polyTime
  exact Conservation.isOraclePPTOn_noteForgerHandlerWordOf hsigBound
    (by realize_ppt) (by realize_ppt)

/-- Word-level semantic note-forgery reduction corresponding to `Conservation.noteForger` on
VOLE-ACT-MQ: instantiates `Conservation.noteForgerWordOf` with `actNoteForgerHandlerWord`. -/
def actNoteForgerWord (sigBound : ℕ → ℕ → ℕ) (S : WordSignatureScheme)
    (A : Conservation.WordExtractedAdversary) :
    WordExtractedForgerOf (Credit.Note (List Bool) (List Bool)) :=
  Conservation.noteForgerWordOf (ops.actNoteForgerHandlerWord sigBound S) A

/-- `actNoteForgerWord` is uniform strict oracle PPT whenever `sigBound`, `ops`, and `A` are
efficient. -/
theorem isOraclePPTOn_actNoteForgerWord {sigBound : ℕ → ℕ → ℕ}
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) encNatPair encUnary)
    (S : WordSignatureScheme)
    {A : Conservation.WordExtractedAdversary} (hA : IsOraclePPT encBits A) :
    IsOraclePPTOn encParamInput Conservation.encNoteToken
      (fun p => ops.actNoteForgerWord sigBound S A p.1 p.2) :=
  Conservation.isOraclePPTOn_noteForgerWordOf
    (ops.isOraclePPTOn_actNoteForgerHandlerWord sigBound hsigBound S)
    (fun caller req accepted res hres =>
      Conservation.mem_support_noteForgerHandlerWordOf_length_le caller req accepted res hres)
    hA

private theorem findNoteForgery_map_requestMapCommitment
    {Nullifier Context Opening C₁ C₂ Sig : Type}
    [DecidableEq Nullifier] [DecidableEq Context]
    (f : C₁ → C₂)
    (reqs : List (Conservation.Request Nullifier Context Opening C₁ Sig)) :
    Conservation.findNoteForgery (reqs.map (requestMapCommitment f)) =
      Conservation.findNoteForgery reqs := by
  have hsp :
      Conservation.spends (reqs.map (requestMapCommitment f)) =
        (Conservation.spends reqs).map fun s =>
          { s with changeCommitment := f s.changeCommitment } := by
    induction reqs with
    | nil => rfl
    | cons r rs ih =>
      cases r with
      | issue _ => exact ih
      | spend _ =>
        simp only [List.map_cons, Conservation.spends, requestMapCommitment, List.filterMap_cons]
        exact congrArg (_ :: ·) ih
  have hout :
      (reqs.map (requestMapCommitment f)).map (fun r => r.outputPayload.message) =
        reqs.map fun r => r.outputPayload.message := by
    rw [List.map_map]
    congr 1
    funext r
    cases r <;> rfl
  dsimp only [Conservation.findNoteForgery]
  rw [hout, hsp, List.findSome?_map]
  congr 1

private theorem requestMapCommitment_outputPayload
    {Nullifier Context Opening C₁ C₂ Sig : Type} (f : C₁ → C₂)
    (req : Conservation.Request Nullifier Context Opening C₁ Sig) :
    (requestMapCommitment f req).outputPayload = req.outputPayload := by
  cases req <;> rfl

private theorem runWith_actNoteForgerWord_eq {State : Type}
    [∀ d, DecidableEq (Message d)] [∀ d, DecidableEq (Tail d)]
    (O : Payload (Credit.Note (List Bool) (List Bool)) (List Bool) → State →
      PMF (List Bool × State))
    (S : WordSignatureScheme) (sigBound : ℕ → ℕ → ℕ)
    (B : Conservation.WordExtractedAdversary) (n : ℕ) (d : Param) (pk : List Bool) (s₀ : State)
    (hreply : ∀ p s, ∀ r ∈ (O p s).support,
      r.1.length ≤ sigBound n (ops.targetWord (encParam d)
        (ops.embedWord (encParam d) p.message) p.opening).length) :
    ProbOracleComp.runWith
        (fun req s => O (Conservation.notePayloadDecoder.decode req.2) s)
        (ops.actNoteForgerWord sigBound S B n (encWordPair (pk, encParam d))) s₀ =
      ProbOracleComp.runWith O
        (Conservation.noteForger (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
          (targetScheme S (encProd (encMsg d) (encTail d)) n)
          (toActTyped (decMsg d) (decTail d) B n (encParam d)) pk) s₀ := by
  simp only [actNoteForgerWord, Conservation.noteForgerWordOf, Conservation.noteForgerRunOf,
    Conservation.noteForger, toActTyped, ProbOracleComp.runWith_map]
  let rep : List (Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool)
      (List Bool)) → List (Conservation.Request (List Bool) (List Bool) (List Bool)
      (Message d × Tail d) (List Bool)) :=
    List.map (requestMapCommitment (Decoder.pair (decMsg d) (decTail d)).decode)
  have hinner := runWith_interpret_map_state_simulate
    (fun req s => O (Conservation.notePayloadDecoder.decode req.2) s) O
    (ops.actNoteForgerHandlerWord sigBound S n (encWordPair (pk, encParam d)))
    (Conservation.noteForgerHandler (actCom (F d) (G d) (encodeState d))
      (actTag (refundEmbed d)) (targetScheme S (encProd (encMsg d) (encTail d)) n) pk)
    (fun req : Unit × List Bool => encOption encBits <$> ProbOracleComp.query
      (requestMapCommitment (Decoder.pair (decMsg d) (decTail d)).decode
        (Conservation.wordRequestDecoder.decode req.2))) rep
    (fun req acc ext => by
      unfold actNoteForgerHandlerWord Conservation.noteForgerHandlerWordOf
        Conservation.noteForgerHandler
      simp only [wordPairDecoder.decode_enc, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query, rep]
      rw [← ops.actAcceptRequestWord_eq S n d pk acc]
      split_ifs
      · simp only [Conservation.notePayloadDecoder.decode_enc,
          requestMapCommitment_outputPayload, runWith_norm, pmf_norm]
        refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
        simp only [List.take_of_length_le (hreply _ ext r hr), List.map_append, List.map_singleton]
      · simp only [runWith_norm, pmf_norm])
    (B n (encWordPair (pk, encParam d))) [] s₀
  dsimp only [rep] at hinner
  rw [List.map_nil] at hinner
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure]
  have houter := congrArg (PMF.map fun x : (List Bool ×
      List (Conservation.Request (List Bool) (List Bool) (List Bool)
        (Message d × Tail d) (List Bool))) × State =>
    ((Conservation.findNoteForgery x.1.2).getD ⟨⟨⟨default, default, 0, 0⟩, default⟩, default⟩,
      x.2)) hinner
  rw [PMF.map_comp, ← PMF.bind_pure_comp] at houter
  simpa only [Function.comp_def, Prod.map, id_eq, rep, findNoteForgery_map_requestMapCommitment,
    ← PMF.bind_pure_comp] using houter

private theorem runWith_noteForger_rangeBoundedAdversaryWord_eq {State : Type}
    [∀ d, DecidableEq (Message d)] [∀ d, DecidableEq (Tail d)]
    (O : Payload (Credit.Note (List Bool) (List Bool)) (List Bool) → State →
      PMF (List Bool × State))
    (S : WordSignatureScheme) (replyBound : ℕ → ℕ → ℕ) (bound : ℕ → ℕ)
    (A : Conservation.WordExtractedAdversary) (n : ℕ) (d : Param) (pk : List Bool) (s₀ : State)
    (hreply : ∀ (req : Unit × List Bool) s,
      let p := (requestMapCommitment (Decoder.pair (decMsg d) (decTail d)).decode
        (Conservation.wordRequestDecoder.decode req.2)).outputPayload
      ∀ r ∈ (O p s).support,
        r.1.length ≤ replyBound n ((encWordPair (pk, encParam d)).length + req.2.length)) :
    ProbOracleComp.runWith O
        (Conservation.noteForger (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
          (targetScheme S (encProd (encMsg d) (encTail d)) n)
          (toActTyped (decMsg d) (decTail d) (rangeBoundedAdversaryWord replyBound bound A) n
            (encParam d)) pk) s₀ =
      ProbOracleComp.runWith O
        (Conservation.noteForger (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
          (targetScheme S (encProd (encMsg d) (encTail d)) n)
          (rangeBoundedAdversary (bound n)
            (toActTyped (decMsg d) (decTail d) A n (encParam d))) pk) s₀ := by
  simp only [Conservation.noteForger, toActTyped, rangeBoundedAdversaryWord, rangeBoundedAdversary]
  have hinner := runWith_interpret_simulate_congr O
    (Conservation.noteForgerHandler (actCom (F d) (G d) (encodeState d))
      (actTag (refundEmbed d)) (targetScheme S (encProd (encMsg d) (encTail d)) n) pk)
    (fun req : Unit × List Bool => encOption encBits <$> ProbOracleComp.query
      (requestMapCommitment (Decoder.pair (decMsg d) (decTail d)).decode
        (Conservation.wordRequestDecoder.decode req.2)))
    (fun req : Unit × List Bool =>
      if requestInRange (bound n) (Conservation.wordRequestDecoder.decode req.2) then
        List.take (replyBound n ((encWordPair (pk, encParam d)).length + req.2.length) + 1) <$>
          ProbOracleComp.query req
      else pure (encOption encBits none))
    (fun req => if requestInRange (bound n) req then ProbOracleComp.query req else pure none)
    (fun req : Unit × List Bool => encOption encBits <$> ProbOracleComp.query
      (requestMapCommitment (Decoder.pair (decMsg d) (decTail d)).decode
        (Conservation.wordRequestDecoder.decode req.2)))
    (fun req ⟨acc, ext⟩ => by
      dsimp only
      conv_rhs => rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
      rw [requestMapCommitment_requestInRange]
      split_ifs with hrange
      · simp only [Conservation.noteForgerHandler, runWith_norm, pmf_norm]
        split_ifs
        · simp only [runWith_norm, pmf_norm]
          refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
          have hlen : (encOption encBits (some r.1)).length ≤
              replyBound n ((encWordPair (pk, encParam d)).length + req.2.length) + 1 := by
            simp only [encOption, encBits_apply]
            exact Nat.add_le_add_right (hreply req ext r hr) 1
          simp only [List.take_of_length_le hlen]
        · simp only [runWith_norm, pmf_norm]
          have hlen0 : (encOption encBits (none : Option (List Bool))).length ≤
              replyBound n ((encWordPair (pk, encParam d)).length + req.2.length) + 1 := by
            simp [encOption]
          simp only [List.take_of_length_le hlen0]
      · simp only [runWith_norm, pmf_norm])
    (A n (encWordPair (pk, encParam d))) [] s₀
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure]
  exact congrArg (fun p => p.bind fun x =>
    PMF.pure ((Conservation.findNoteForgery x.1.2).getD
      ⟨⟨⟨default, default, 0, 0⟩, default⟩, default⟩, x.2)) hinner

private noncomputable def targetSignLogOracle (S : WordSignatureScheme)
    (d : Param) (sk : List Bool)
    (p : Payload (Credit.Note (List Bool) (List Bool)) (List Bool))
    (log : List (Payload (Credit.Note (List Bool) (List Bool)) (List Bool) × List Bool)) :
    PMF (List Bool ×
      List (Payload (Credit.Note (List Bool) (List Bool)) (List Bool) × List Bool)) :=
  (ProbComp.eval (S.sign sk (encProd (encMsg d) (encTail d)
    (Credit.target (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
      p.message p.opening)))).map fun sig => (sig, log ++ [(p, sig)])

private theorem mem_support_targetSignLogOracle_length_le (S : WordSignatureScheme)
    (sk : List Bool) (d : Param)
    (p : Payload (Credit.Note (List Bool) (List Bool)) (List Bool))
    (log : List (Payload (Credit.Note (List Bool) (List Bool)) (List Bool) × List Bool))
    {boundVal : ℕ}
    (hb : ∀ sig, sig ∈ (ProbComp.eval (S.sign sk (ops.targetWord (encParam d)
      (ops.embedWord (encParam d) p.message) p.opening))).support →
        sig.length ≤ boundVal)
    {r : List Bool ×
      List (Payload (Credit.Note (List Bool) (List Bool)) (List Bool) × List Bool)}
    (hr : r ∈ (targetSignLogOracle (encMsg := encMsg) (encTail := encTail)
      (F := F) (G := G) (encodeState := encodeState) (refundEmbed := refundEmbed)
      S d sk p log).support) :
    r.1.length ≤ boundVal := by
  simp only [targetSignLogOracle, PMF.mem_support_map_iff] at hr
  obtain ⟨sig, hsig, rfl⟩ := hr
  have hmsg : encProd (encMsg d) (encTail d)
      (Credit.target (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
        p.message p.opening) =
      ops.targetWord (encParam d) (ops.embedWord (encParam d) p.message) p.opening := by
    rw [credit_target_actCom_actTag, ops.targetWord_eq, ops.embedWord_eq, (decMsg d).decode_enc]
  rw [hmsg] at hsig
  exact hb sig hsig

private theorem sign_length_le_replyBound
    (S : WordSignatureScheme) (replyBound : ℕ → ℕ → ℕ) (n : ℕ) (d : Param)
    (pk sk : List Bool)
    (hreplyBound : ∀ (d : Param) (req : Unit × List Bool) sig,
      let p := (Conservation.wordRequestDecoder.decode req.2).outputPayload
      sig ∈ (ProbComp.eval (S.sign sk (ops.targetWord (encParam d)
        (ops.embedWord (encParam d) p.message) p.opening))).support →
      sig.length ≤ replyBound n ((encWordPair (pk, encParam d)).length + req.2.length))
    (req : Unit × List Bool) :
    let p := (requestMapCommitment (Decoder.pair (decMsg d) (decTail d)).decode
      (Conservation.wordRequestDecoder.decode req.2)).outputPayload
    ∀ sig, sig ∈ (ProbComp.eval (S.sign sk (ops.targetWord (encParam d)
      (ops.embedWord (encParam d) p.message) p.opening))).support →
      sig.length ≤ replyBound n ((encWordPair (pk, encParam d)).length + req.2.length) := by
  intro p sig hsig'
  dsimp only [p] at hsig'
  rw [requestMapCommitment_outputPayload] at hsig'
  exact hreplyBound d req sig hsig'

/-- Exact `runExtracted` `PMF` law equality between `actNoteForgerWord` and
`Conservation.noteForger` on `targetScheme` at `(actCom, actTag)`. -/
theorem eval_runExtracted_actNoteForgerWord_eq
    [∀ d, DecidableEq (Message d)] [∀ d, DecidableEq (Tail d)]
    (S : WordSignatureScheme) (sigBound : ℕ → ℕ → ℕ)
    (hbound : ∀ n pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support →
      ∀ msg sig, sig ∈ (ProbComp.eval (S.sign sk msg)).support →
        sig.length ≤ sigBound n msg.length)
    (B : Conservation.WordExtractedAdversary) (n : ℕ) (d : Param) :
    ProbComp.eval (runExtractedWord S
      (fun _ paramWord note r => ops.targetWord paramWord (ops.embedWord paramWord note) r)
      Conservation.creditNoteDecoder (ops.actNoteForgerWord sigBound S B) n (encParam d)) =
      ProbComp.eval (runExtracted (targetScheme S (encProd (encMsg d) (encTail d)) n)
        (Credit.target (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d)))
        (Conservation.noteForger (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
          (targetScheme S (encProd (encMsg d) (encTail d)) n)
          (toActTyped (decMsg d) (decTail d) B n (encParam d)))) := by
  simp only [runExtractedWord, runExtracted, targetScheme_keyGen, targetScheme_sign,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbOracleComp.runLog, ProbOracleComp.runState]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.eval_run_interpret_eq_runWith]
  let O := targetSignLogOracle (encMsg := encMsg) (encTail := encTail)
    (F := F) (G := G) (encodeState := encodeState) (refundEmbed := refundEmbed) S d sk
  have hOeqL :
      (fun (req : Unit × List Bool)
          (log : List (Payload (Credit.Note (List Bool) (List Bool)) (List Bool) × List Bool)) =>
        ProbComp.eval (let payload := (payloadDecoderOf Conservation.creditNoteDecoder).decode req.2
          let msg := ops.targetWord (encParam d) (ops.embedWord (encParam d) payload.message)
            payload.opening
          (fun sig => (sig, log ++ [(payload, sig)])) <$> S.sign sk msg)) =
        fun req log => O (Conservation.notePayloadDecoder.decode req.2) log := by
    funext req log
    dsimp only [O, targetSignLogOracle]
    rw [ProbComp.eval_map, ops.embedWord_eq d, ops.targetWord_eq d, (decMsg d).decode_enc,
      ← credit_target_actCom_actTag]
  have hOeqR :
      (fun (p : Payload (Credit.Note (List Bool) (List Bool)) (List Bool)) log =>
        ProbComp.eval
          ((fun sig => (sig, log ++ [(p, sig)])) <$> S.sign sk (encProd (encMsg d) (encTail d)
            (Credit.target (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
              p.message p.opening)))) = O := by
    funext p log
    exact ProbComp.eval_map _ _
  rw [hOeqL, hOeqR]
  have hrep : ∀ p log r, r ∈ (O p log).support →
      r.1.length ≤ sigBound n (ops.targetWord (encParam d)
        (ops.embedWord (encParam d) p.message) p.opening).length :=
    fun p log r hr =>
      ops.mem_support_targetSignLogOracle_length_le S sk d p log (hbound n pk sk hkeys _) hr
  exact congrArg (fun p => p.bind fun x =>
      PMF.pure ({ publicKey := pk, output := x.1, log := x.2 } :
        Execution (List Bool) (Credit.Note (List Bool) (List Bool)) (List Bool) (List Bool)))
    (ops.runWith_actNoteForgerWord_eq O S sigBound B n d pk [] hrep)

private theorem eval_runExtracted_actNoteForgerWord_rangeBounded_eq
    [∀ d, DecidableEq (Message d)] [∀ d, DecidableEq (Tail d)]
    (S : WordSignatureScheme) (sigBound replyBound : ℕ → ℕ → ℕ) (bound : ℕ → ℕ)
    (hbound : ∀ n pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support →
      ∀ msg sig, sig ∈ (ProbComp.eval (S.sign sk msg)).support →
        sig.length ≤ sigBound n msg.length)
    (hreplyBound : ∀ n pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support →
      ∀ (d : Param) (req : Unit × List Bool) sig,
        let p := (Conservation.wordRequestDecoder.decode req.2).outputPayload
        sig ∈ (ProbComp.eval (S.sign sk (ops.targetWord (encParam d)
          (ops.embedWord (encParam d) p.message) p.opening))).support →
        sig.length ≤ replyBound n ((encWordPair (pk, encParam d)).length + req.2.length))
    (A : Conservation.WordExtractedAdversary) (n : ℕ) (d : Param) :
    ProbComp.eval (runExtracted (targetScheme S (encProd (encMsg d) (encTail d)) n)
      (Credit.target (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d)))
      (WordExtractedForgerOf.toTyped Conservation.creditNoteDecoder
        ((ops.actNoteForgerWord sigBound S
          (rangeBoundedAdversaryWord replyBound bound A)).atKey (encParam d)) n)) =
      ProbComp.eval (runExtracted (targetScheme S (encProd (encMsg d) (encTail d)) n)
        (Credit.target (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d)))
        (Conservation.noteForger (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
          (targetScheme S (encProd (encMsg d) (encTail d)) n)
          (rangeBoundedAdversary (bound n)
            (toActTyped (decMsg d) (decTail d) A n (encParam d))))) := by
  simp only [runExtracted, WordExtractedForgerOf.toTyped, WordExtractedForgerOf.atKey,
    targetScheme_keyGen, targetScheme_sign, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbOracleComp.runLog, ProbOracleComp.runState]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
  simp only [ProbOracleComp.runWith_simulate_eta, runWith_norm, pmf_norm]
  let O := targetSignLogOracle (encMsg := encMsg) (encTail := encTail)
    (F := F) (G := G) (encodeState := encodeState) (refundEmbed := refundEmbed) S d sk
  have hsig : ∀ p log r, r ∈ (O p log).support →
      r.1.length ≤ sigBound n (ops.targetWord (encParam d)
        (ops.embedWord (encParam d) p.message) p.opening).length :=
    fun p log r hr =>
      ops.mem_support_targetSignLogOracle_length_le S sk d p log (hbound n pk sk hkeys _) hr
  have hrep : ∀ (req : Unit × List Bool) log,
      let p := (requestMapCommitment (Decoder.pair (decMsg d) (decTail d)).decode
        (Conservation.wordRequestDecoder.decode req.2)).outputPayload
      ∀ r ∈ (O p log).support,
        r.1.length ≤ replyBound n ((encWordPair (pk, encParam d)).length + req.2.length) :=
    fun req log r hr =>
      ops.mem_support_targetSignLogOracle_length_le S sk d _ log
        (ops.sign_length_le_replyBound S replyBound n d pk sk (hreplyBound n pk sk hkeys) req) hr
  congr 1
  exact (ops.runWith_actNoteForgerWord_eq O S sigBound
      (rangeBoundedAdversaryWord replyBound bound A) n d pk [] hsig).trans
    (runWith_noteForger_rangeBoundedAdversaryWord_eq O S replyBound bound A n d pk [] hrep)

private theorem mem_support_clawLogOracle_length_le
    [∀ d, DecidableEq (Message d)] [∀ d, DecidableEq (Tail d)] (S : WordSignatureScheme)
    (n : ℕ) (d : Param) (pk sk : List Bool)
    (p : Payload (Credit.Note (List Bool) (List Bool)) (List Bool))
    (st : List (ClawClaim (Message d) (List Bool) (List Bool)) ×
      List ((Message d × List Bool) × List Bool))
    {boundVal : ℕ}
    (hb : ∀ sig, sig ∈ (ProbComp.eval (S.sign sk (ops.targetWord (encParam d)
      (ops.embedWord (encParam d) p.message) p.opening))).support →
        sig.length ≤ boundVal)
    {r : List Bool ×
      List (ClawClaim (Message d) (List Bool) (List Bool)) ×
      List ((Message d × List Bool) × List Bool)}
    (hr : r ∈ ((ProbOracleComp.runWith
      (fun (q : Message d × List Bool) log =>
        (ProbComp.eval (S.sign sk (encProd (encMsg d) (encTail d)
          (UOV.structuredTarget (F d) (G d) q.1 q.2)))).map fun sig =>
          (sig, log ++ [(q, sig)]))
      (clawReductionHandler (targetScheme S (encProd (encMsg d) (encTail d)) n)
        (UOV.structuredTarget (F d) (G d)) (actEmbed (encodeState d) (refundEmbed d))
        pk p st.1) st.2).map fun x => (x.1.1, x.1.2, x.2)).support) :
    r.1.length ≤ boundVal := by
  dsimp only [clawReductionHandler] at hr
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, PMF.bind_map, PMF.map_bind,
    PMF.pure_map, Function.comp_def, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
  obtain ⟨sig, hsig, rfl⟩ := hr
  have hmsg : encProd (encMsg d) (encTail d)
      (UOV.structuredTarget (F d) (G d) (actEmbed (encodeState d) (refundEmbed d) p.message)
        p.opening) =
      ops.targetWord (encParam d) (ops.embedWord (encParam d) p.message) p.opening := by
    rw [ops.targetWord_eq, ops.embedWord_eq, (decMsg d).decode_enc]
  rw [hmsg] at hsig
  exact hb sig hsig

/-- Under `clawExperiment`, running `clawReductionWord` on `ops.actNoteForgerWord` and
`rangeBoundedAdversaryWord` matches `ACTMQ.clawReduction` on `Conservation.noteForger` and
`ACTMQ.rangeBoundedAdversary`. -/
theorem eval_clawExperiment_actNoteForgerWord_rangeBounded_eq
    [∀ d, DecidableEq (Message d)] [∀ d, DecidableEq (Tail d)]
    (S : WordSignatureScheme) (sigBound replyBound : ℕ → ℕ → ℕ) (bound : ℕ → ℕ)
    (hbound : ∀ n pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support →
      ∀ msg sig, sig ∈ (ProbComp.eval (S.sign sk msg)).support →
        sig.length ≤ sigBound n msg.length)
    (hreplyBound : ∀ n pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support →
      ∀ (d : Param) (req : Unit × List Bool) sig,
        let p := (Conservation.wordRequestDecoder.decode req.2).outputPayload
        sig ∈ (ProbComp.eval (S.sign sk (ops.targetWord (encParam d)
          (ops.embedWord (encParam d) p.message) p.opening))).support →
        sig.length ≤ replyBound n ((encWordPair (pk, encParam d)).length + req.2.length))
    (A : Conservation.WordExtractedAdversary) (n : ℕ) (d : Param) :
    ProbComp.eval (clawExperiment (targetScheme S (encProd (encMsg d) (encTail d)) n)
      (UOV.structuredTarget (F d) (G d))
      ((clawReductionWord Conservation.creditNoteDecoder S sigBound
        ops.targetWord ops.embedWord
        (ops.actNoteForgerWord sigBound S
          (rangeBoundedAdversaryWord replyBound bound A))).toTyped (decMsg d) n (encParam d))) =
      ProbComp.eval (clawExperiment (targetScheme S (encProd (encMsg d) (encTail d)) n)
        (UOV.structuredTarget (F d) (G d))
        (clawReduction (targetScheme S (encProd (encMsg d) (encTail d)) n)
          (UOV.structuredTarget (F d) (G d)) (actEmbed (encodeState d) (refundEmbed d))
          (Conservation.noteForger (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
            (targetScheme S (encProd (encMsg d) (encTail d)) n)
            (rangeBoundedAdversary (bound n)
              (toActTyped (decMsg d) (decTail d) A n (encParam d)))))) := by
  rw [eval_clawExperiment_clawReductionWord_eq Conservation.creditNoteDecoder (decMsg d) S
    sigBound ops.targetWord ops.embedWord (UOV.structuredTarget (F d) (G d))
    (actEmbed (encodeState d) (refundEmbed d)) n (encParam d)
    (ops.embedWord_eq d) (ops.targetWord_eq d) (hbound n)]
  simp only [clawExperiment, ProbComp.eval_map, runClaw, clawReduction, targetScheme_keyGen,
    targetScheme_sign, WordExtractedForgerOf.toTyped, WordExtractedForgerOf.atKey,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbOracleComp.runLog, ProbOracleComp.runState,
    PMF.map_bind]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
  dsimp only
  congr 1
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.eval_run_interpret_eq_runWith,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind]
  congr 1
  rw [ProbOracleComp.runWith_run_interpret, ProbOracleComp.runWith_run_interpret,
    ProbOracleComp.runWith_simulate_eta]
  simp only [ProbOracleComp.runWith_query, ProbComp.eval_map]
  let outerO : (Message d × List Bool) → List ((Message d × List Bool) × List Bool) →
      PMF (List Bool × List ((Message d × List Bool) × List Bool)) :=
    fun q log =>
      (ProbComp.eval (S.sign sk (encProd (encMsg d) (encTail d)
        (UOV.structuredTarget (F d) (G d) q.1 q.2)))).map fun sig => (sig, log ++ [(q, sig)])
  let O_claw : Payload (Credit.Note (List Bool) (List Bool)) (List Bool) →
      List (ClawClaim (Message d) (List Bool) (List Bool)) ×
        List ((Message d × List Bool) × List Bool) →
      PMF (List Bool ×
        List (ClawClaim (Message d) (List Bool) (List Bool)) ×
        List ((Message d × List Bool) × List Bool)) :=
    fun p st =>
      (ProbOracleComp.runWith outerO
        (clawReductionHandler (targetScheme S (encProd (encMsg d) (encTail d)) n)
          (UOV.structuredTarget (F d) (G d)) (actEmbed (encodeState d) (refundEmbed d))
          pk p st.1) st.2).map fun x => (x.1.1, x.1.2, x.2)
  have hsig : ∀ p st r, r ∈ (O_claw p st).support →
      r.1.length ≤ sigBound n (ops.targetWord (encParam d)
        (ops.embedWord (encParam d) p.message) p.opening).length :=
    fun p st r hr =>
      ops.mem_support_clawLogOracle_length_le S n d pk sk p st (hbound n pk sk hkeys _) hr
  have hrep : ∀ (req : Unit × List Bool) st,
      let p := (requestMapCommitment (Decoder.pair (decMsg d) (decTail d)).decode
        (Conservation.wordRequestDecoder.decode req.2)).outputPayload
      ∀ r ∈ (O_claw p st).support,
        r.1.length ≤ replyBound n ((encWordPair (pk, encParam d)).length + req.2.length) :=
    fun req st r hr =>
      ops.mem_support_clawLogOracle_length_le S n d pk sk _ st
        (ops.sign_length_le_replyBound S replyBound n d pk sk (hreplyBound n pk sk hkeys) req) hr
  congr 1
  exact (ops.runWith_actNoteForgerWord_eq O_claw S sigBound
      (rangeBoundedAdversaryWord replyBound bound A) n d pk ([], []) hsig).trans
    (runWith_noteForger_rangeBoundedAdversaryWord_eq O_claw S replyBound bound A n d pk
      ([], []) hrep)

/-- Under `collisionExperiment` (`CollisionResistantFor`), running `gCollisionFinderWord` on
`ops.actNoteForgerWord` and `rangeBoundedAdversaryWord` matches `ACTMQ.gCollisionExperiment` on
`ACTMQ.gCollisionReduction` applied to `Conservation.noteForger` and `rangeBoundedAdversary`. -/
theorem eval_gCollisionExperiment_actNoteForgerWord_rangeBounded_eq
    [∀ d, DecidableEq (Message d)] [∀ d, DecidableEq (Tail d)]
    (S : WordSignatureScheme) (sigBound replyBound : ℕ → ℕ → ℕ) (bound : ℕ → ℕ)
    (hbound : ∀ n pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support →
      ∀ msg sig, sig ∈ (ProbComp.eval (S.sign sk msg)).support →
        sig.length ≤ sigBound n msg.length)
    (hreplyBound : ∀ n pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support →
      ∀ (d : Param) (req : Unit × List Bool) sig,
        let p := (Conservation.wordRequestDecoder.decode req.2).outputPayload
        sig ∈ (ProbComp.eval (S.sign sk (ops.targetWord (encParam d)
          (ops.embedWord (encParam d) p.message) p.opening))).support →
        sig.length ≤ replyBound n ((encWordPair (pk, encParam d)).length + req.2.length))
    (A : Conservation.WordExtractedAdversary) (n : ℕ) (d : Param) :
    ProbComp.eval (collisionExperiment G (fun _ _ _ => true)
      (gCollisionFinderWord encParam S
        (fun _ paramWord note r => ops.targetWord paramWord (ops.embedWord paramWord note) r)
        Conservation.creditNoteDecoder
        (ops.actNoteForgerWord sigBound S (rangeBoundedAdversaryWord replyBound bound A)))
      n d) =
      ProbComp.eval (gCollisionExperiment (G d)
        (gCollisionReduction (targetScheme S (encProd (encMsg d) (encTail d)) n)
          (Credit.target (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d)))
          (Conservation.noteForger (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
            (targetScheme S (encProd (encMsg d) (encTail d)) n)
            (rangeBoundedAdversary (bound n)
              (toActTyped (decMsg d) (decTail d) A n (encParam d)))))) := by
  have hcol :
      ProbComp.eval (collisionExperiment G (fun _ _ _ => true)
        (gCollisionFinderWord encParam S
          (fun _ paramWord note r => ops.targetWord paramWord (ops.embedWord paramWord note) r)
          Conservation.creditNoteDecoder
          (ops.actNoteForgerWord sigBound S (rangeBoundedAdversaryWord replyBound bound A)))
        n d) =
        ProbComp.eval (gCollisionExperiment (G d)
          (gCollisionReductionWord S
            (fun _ paramWord note r => ops.targetWord paramWord (ops.embedWord paramWord note) r)
            Conservation.creditNoteDecoder
            (ops.actNoteForgerWord sigBound S (rangeBoundedAdversaryWord replyBound bound A))
            n (encParam d))) := by
    simp only [collisionExperiment, gCollisionFinderWord, gCollisionExperiment,
      ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure]
    rw [PMF.bind_map, ← PMF.bind_pure_comp]
    congr 1
    funext opt
    cases opt with
    | none => simp [isCollisionFor, gCollisionAccept]
    | some p =>
      dsimp only [Function.comp_def, Option.getD_some]
      refine congrArg PMF.pure ?_
      rw [Bool.eq_iff_iff]
      simp [isCollisionFor_eq_true_iff, gCollisionAccept]
  rw [hcol]
  rw [eval_gCollisionExperiment_gCollisionReductionWord_eq S (encProd (encMsg d) (encTail d))
    (G d) (fun _ paramWord note r => ops.targetWord paramWord (ops.embedWord paramWord note) r)
    Conservation.creditNoteDecoder
    (Credit.target (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))) n (encParam d)
    (fun note r => by
      rw [ops.embedWord_eq d note, ops.targetWord_eq d, (decMsg d).decode_enc,
        credit_target_actCom_actTag])]
  simp only [gCollisionExperiment, gCollisionReduction, bindingReduction, ProbComp.eval_map]
  rw [ops.eval_runExtracted_actNoteForgerWord_rangeBounded_eq S sigBound replyBound bound hbound
    hreplyBound A n d]

private def reqSignedWord (paramWord : List Bool) :
    Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) →
      List Bool
  | .issue ir => ops.tagWord paramWord ir.commitment 0
  | .spend sr => ops.tagWord paramWord sr.changeCommitment sr.refund

private theorem reqSignedWord_eq (d : Param)
    (req : Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) :
    ops.reqSignedWord (encParam d) req =
      encProd (encMsg d) (encTail d)
        ((requestMapCommitment (Decoder.pair (decMsg d) (decTail d)).decode req).signedMessage
          (actTag (refundEmbed d))) := by
  cases req <;>
    simp [reqSignedWord, requestMapCommitment, Conservation.Request.signedMessage, ops.tagWord_eq]

private theorem reqSignedWord_polyTime :
    ComputableInPolyTime
      (fun p : List Bool ×
          Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) =>
        ops.reqSignedWord p.1 p.2)
      (encProd encBits Conservation.encWordRequest) encBits := by
  have := ops.tagWord_polyTime
  exact Conservation.computableInPolyTime_requestElim
    (fun p i => ops.tagWord p.1 i.commitment 0)
    (fun p s => ops.tagWord p.1 s.changeCommitment s.refund)
    (ComputableInPolyTime.snd _ _) (by realize_ppt) (by realize_ppt) fun p => by
      cases p.2 <;> rfl

private def reqOutTargetWord (paramWord : List Bool)
    (req : Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) :
    List Bool :=
  let p := req.outputPayload
  ops.targetWord paramWord (ops.embedWord paramWord p.message) p.opening

private theorem reqOutTargetWord_polyTime :
    ComputableInPolyTime
      (fun p : List Bool ×
          Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) =>
        ops.reqOutTargetWord p.1 p.2)
      (encProd encBits Conservation.encWordRequest) encBits := by
  have := Conservation.computableInPolyTime_requestOutputPayload
  have := ops.embedWord_polyTime
  have := ops.targetWord_polyTime
  realize_ppt [reqOutTargetWord]

end

end WordActMQOps

end

@[expose] public section

/-- Word-level `(V4)` range-bounded extracted credit-conservation game for VOLE-ACT-MQ over
parameter setup `setup`, range bound `bound`, domain maps `(F, G, encodeState, refundEmbed)`,
and word signature scheme `S`. -/
noncomputable def actMQConservationWordGame {Param : Type} (encParam : Param ↪ List Bool)
    (setup : ℕ → PMF Param) (bound : ℕ → ℕ)
    {Message Tail : Param → Type} [∀ d, AddCommGroup (Message d)]
    [∀ d, DecidableEq (Message d)] [∀ d, DecidableEq (Tail d)]
    {encMsg : ∀ d, Message d ↪ List Bool} (decMsg : ∀ d, Decoder (encMsg d))
    {encTail : ∀ d, Tail d ↪ List Bool} (decTail : ∀ d, Decoder (encTail d))
    (F : ∀ d, List Bool → Message d) (G : ∀ d, List Bool → Tail d)
    (encodeState : ∀ d, List Bool → List Bool → ℕ → Message d)
    (refundEmbed : ∀ d, ℕ → Message d)
    (S : WordSignatureScheme) (A : Conservation.WordExtractedAdversary) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d =>
    actMQConservationExperiment (bound n)
      (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
      (targetScheme S (encProd (encMsg d) (encTail d)) n)
      (toActTyped (decMsg d) (decTail d) A n (encParam d))

/-- Concrete single-parameter advantage reduction from `actMQConservationWordGame` to
`clawWordGame` and `collisionGameFor`. -/
theorem WordActMQOps.actMQConservationWordGame_succProbability_le
    {Param : Type} {encParam : Param ↪ List Bool}
    (setup : ℕ → PMF Param) (bound : ℕ → ℕ)
    {Message Tail : Param → Type} [∀ d, AddCommGroup (Message d)]
    [∀ d, DecidableEq (Message d)] [∀ d, DecidableEq (Tail d)]
    {encMsg : ∀ d, Message d ↪ List Bool} (decMsg : ∀ d, Decoder (encMsg d))
    {encTail : ∀ d, Tail d ↪ List Bool} (decTail : ∀ d, Decoder (encTail d))
    (F : ∀ d, List Bool → Message d) (G : ∀ d, List Bool → Tail d)
    (encodeState : ∀ d, List Bool → List Bool → ℕ → Message d)
    (refundEmbed : ∀ d, ℕ → Message d)
    (ops : WordActMQOps encParam decMsg decTail F G encodeState refundEmbed)
    (hembed : ∀ n d, d ∈ (setup n).support →
      Set.InjOn (actEmbed (encodeState d) (refundEmbed d))
        {note : Credit.Note (List Bool) (List Bool) | NoteInRange (bound n) note})
    (S : WordSignatureScheme)
    (sigBound replyBound : ℕ → ℕ → ℕ)
    (hreplyOut : ∀ n pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support →
      ∀ (d : Param) (req : Unit × List Bool) sig,
        let p := (Conservation.wordRequestDecoder.decode req.2).outputPayload
        sig ∈ (ProbComp.eval (S.sign sk (ops.targetWord (encParam d)
          (ops.embedWord (encParam d) p.message) p.opening))).support →
        sig.length ≤ replyBound n ((encWordPair (pk, encParam d)).length + req.2.length))
    (hbound : ∀ n keys, keys ∈ (ProbComp.eval (S.keyGen n)).support →
      ∀ msg sig, sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support →
        sig.length ≤ sigBound n msg.length)
    (A : Conservation.WordExtractedAdversary) (n : ℕ) :
    Game.succProbability
        (actMQConservationWordGame encParam setup bound decMsg decTail F G encodeState
          refundEmbed S A n) ≤
      Game.succProbability
          (clawWordGame encParam setup S Message Tail encMsg decMsg encTail
            (fun d => UOV.structuredTarget (F d) (G d))
            (clawReductionWord Conservation.creditNoteDecoder S sigBound ops.targetWord
              ops.embedWord (ops.actNoteForgerWord sigBound S
                (rangeBoundedAdversaryWord replyBound bound A)))
            n) +
        Game.succProbability
          (collisionGameFor setup G (fun _ _ _ => true)
            (gCollisionFinderWord encParam S
              (fun _ paramWord note r =>
                ops.targetWord paramWord (ops.embedWord paramWord note) r)
              Conservation.creditNoteDecoder
              (ops.actNoteForgerWord sigBound S
                (rangeBoundedAdversaryWord replyBound bound A)))
            n) := by
  let C : WordClawAdversary :=
    clawReductionWord Conservation.creditNoteDecoder S sigBound ops.targetWord ops.embedWord
      (ops.actNoteForgerWord sigBound S (rangeBoundedAdversaryWord replyBound bound A))
  let F_col : CollisionFinderFor Param :=
    gCollisionFinderWord encParam S
      (fun _ paramWord note r => ops.targetWord paramWord (ops.embedWord paramWord note) r)
      Conservation.creditNoteDecoder
      (ops.actNoteForgerWord sigBound S (rangeBoundedAdversaryWord replyBound bound A))
  have hle_enn :
      (actMQConservationWordGame encParam setup bound decMsg decTail F G encodeState refundEmbed
          S A n) true ≤
        (clawWordGame encParam setup S Message Tail encMsg decMsg encTail
            (fun d => UOV.structuredTarget (F d) (G d)) C n) true +
          (collisionGameFor setup G (fun _ _ _ => true) F_col n) true := by
    simp only [actMQConservationWordGame, clawWordGame, collisionGameFor, Game.withSetup]
    refine Cslib.Probability.PMF.bind_apply_le_add_on_support (setup n) true fun d hd => ?_
    have hsplit := ENNReal.coe_le_coe.mpr
      (actMQConservation_succProbability_le (bound n) (F d) (G d) (encodeState d) (refundEmbed d)
        (hembed n d hd) (targetScheme S (encProd (encMsg d) (encTail d)) n)
        (toActTyped (decMsg d) (decTail d) A n (encParam d)))
    have hinv : Experiment.succProbability
        (invalidReplyExperiment (targetScheme S (encProd (encMsg d) (encTail d)) n)
          (Credit.target (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d)))
          (Conservation.noteForger (actCom (F d) (G d) (encodeState d)) (actTag (refundEmbed d))
            (targetScheme S (encProd (encMsg d) (encTail d)) n)
            (rangeBoundedAdversary (bound n)
              (toActTyped (decMsg d) (decTail d) A n (encParam d))))) = 0 :=
      invalidReplyExperiment_eq_zero_of_correct (targetScheme_correct S _ n) _ _
    rw [hinv, add_zero] at hsplit
    simp only [Experiment.succProbability, Game.succProbability] at hsplit
    rw [← ops.eval_clawExperiment_actNoteForgerWord_rangeBounded_eq S sigBound replyBound bound
      (fun m pk sk hkeys => hbound m (pk, sk) hkeys) hreplyOut A n d] at hsplit
    rw [← ops.eval_gCollisionExperiment_actNoteForgerWord_rangeBounded_eq S sigBound replyBound
      bound (fun m pk sk hkeys => hbound m (pk, sk) hkeys) hreplyOut A n d] at hsplit
    simpa only [ENNReal.coe_add, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)] using hsplit
  have hle_nn :
      Game.succProbability
          (actMQConservationWordGame encParam setup bound decMsg decTail F G encodeState
            refundEmbed S A n) ≤
        ((clawWordGame encParam setup S Message Tail encMsg decMsg encTail
            (fun d => UOV.structuredTarget (F d) (G d)) C n) true +
          (collisionGameFor setup G (fun _ _ _ => true) F_col n) true).toNNReal :=
    ENNReal.toNNReal_mono (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩)
      hle_enn
  rw [ENNReal.toNNReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)] at hle_nn
  exact hle_nn

/-- Asymptotic credit conservation for VOLE-ACT-MQ in the extracted model (`#7068`): assuming
`WordStructuredClawUnforgeable` on `UOV.structuredTarget F G`, `CollisionResistantFor` on `G`,
efficient `encParam`, binary-encoded range bound `bound`, efficient domain ops `ops`, and
`(V4)`-range injectivity `hembed` on supported setup parameters, every oracle-PPT adversary `A` has
negligible winning probability in `actMQConservationWordGame`. Because
`WordStructuredClawUnforgeable` fails when zero-opening rescaling applies, this bound is
informative only for `(F, G, S)` instantiations where zero-opening rescaling is blocked. -/
theorem negligible_actMQConservationWordGame_of_wordStructuredClawUnforgeable
    {Param : Type} {encParam : Param ↪ List Bool}
    (hencParam : ComputableInPolyTime encParam encParam encBits)
    (setup : ℕ → PMF Param) (bound : ℕ → ℕ)
    (hboundPoly : ComputableInPolyTime bound encUnary encNat)
    {Message Tail : Param → Type} [∀ d, AddCommGroup (Message d)]
    [∀ d, DecidableEq (Message d)] [∀ d, DecidableEq (Tail d)]
    {encMsg : ∀ d, Message d ↪ List Bool} (decMsg : ∀ d, Decoder (encMsg d))
    {encTail : ∀ d, Tail d ↪ List Bool} (decTail : ∀ d, Decoder (encTail d))
    (F : ∀ d, List Bool → Message d) (G : ∀ d, List Bool → Tail d)
    (encodeState : ∀ d, List Bool → List Bool → ℕ → Message d)
    (refundEmbed : ∀ d, ℕ → Message d)
    (ops : WordActMQOps encParam decMsg decTail F G encodeState refundEmbed)
    (hembed : ∀ n d, d ∈ (setup n).support →
      Set.InjOn (actEmbed (encodeState d) (refundEmbed d))
        {note : Credit.Note (List Bool) (List Bool) | NoteInRange (bound n) note})
    (S : WordSignatureScheme)
    (hClaw : WordStructuredClawUnforgeable encParam setup S Message Tail encMsg decMsg encTail
      (fun d => UOV.structuredTarget (F d) (G d)))
    (hG : CollisionResistantFor encParam setup G)
    (A : Conservation.WordExtractedAdversary) (hA : IsOraclePPT encBits A) :
    Negligible
      (fun n => Game.succProbability
        (actMQConservationWordGame encParam setup bound decMsg decTail F G encodeState refundEmbed
          S A n)) := by
  obtain ⟨sigBound, hsigPoly, hbound⟩ := S.toSignatureScheme.exists_sign_length_bound
  simp only [WordSignatureScheme.toSignatureScheme_keyGen,
    WordSignatureScheme.toSignatureScheme_sign] at hbound
  obtain ⟨sc, sd, hsc⟩ := hsigPoly.polyBounded_length.exists_le
  have hdecWrap : ∀ {f : List Bool →
      Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) →
        List Bool},
      ComputableInPolyTime (fun p : List Bool ×
        Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) =>
          f p.1 p.2)
        (encProd encBits Conservation.encWordRequest) encBits →
      ComputableInPolyTime (fun p : List Bool × List Bool =>
          f p.1 (Conservation.wordRequestDecoder.decode p.2))
        (encProd encBits encBits) encBits := fun hf =>
    hf.comp ((ComputableInPolyTime.fst encBits encBits).prod
      (Conservation.wordRequestDecoder.computableInPolyTime.comp
        (ComputableInPolyTime.snd encBits encBits)))
  have hs1 := hdecWrap ops.reqSignedWord_polyTime
  have hs2 := hdecWrap ops.reqOutTargetWord_polyTime
  obtain ⟨c₁, d₁, hc₁⟩ := hs1.polyBounded_length.exists_le
  obtain ⟨c₂, d₂, hc₂⟩ := hs2.polyBounded_length.exists_le
  let replyBound : ℕ → ℕ → ℕ :=
    fun n L => sc * (2 * n + c₁ * (3 * L + 3) ^ d₁ + c₂ * (3 * L + 3) ^ d₂ + 3) ^ sd
  have hreplyPoly :
      ComputableInPolyTime (fun p : ℕ × ℕ => replyBound p.1 p.2) encNatPair encUnary := by
    dsimp only [replyBound]
    fun_prop
  have hsigBound_le : ∀ n (msg : List Bool), sigBound n msg.length ≤
      sc * (2 * n + msg.length + 3) ^ sd := by
    intro n msg
    have h := hsc (n, msg.length)
    dsimp only [encNatPair] at h
    rw [length_encProd] at h
    simp only [encUnary_apply, List.length_replicate] at h
    exact h.trans (Nat.mul_le_mul_left sc (Nat.pow_le_pow_left (by omega) sd))
  have hreplyOut : ∀ n pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support →
      ∀ (d : Param) (req : Unit × List Bool) sig,
        let p := (Conservation.wordRequestDecoder.decode req.2).outputPayload
        sig ∈ (ProbComp.eval (S.sign sk (ops.targetWord (encParam d)
          (ops.embedWord (encParam d) p.message) p.opening))).support →
        sig.length ≤ replyBound n ((encWordPair (pk, encParam d)).length + req.2.length) := by
    intro n pk sk hkeys d req sig p hsig
    have h1 := hbound n (pk, sk) hkeys _ sig hsig
    have h2 := hsigBound_le n
      (ops.targetWord (encParam d) (ops.embedWord (encParam d) p.message) p.opening)
    have hlen :
        (ops.targetWord (encParam d) (ops.embedWord (encParam d) p.message) p.opening).length ≤
          c₂ * (3 * ((encWordPair (pk, encParam d)).length + req.2.length) + 3) ^ d₂ := by
      change (ops.reqOutTargetWord (encParam d)
        (Conservation.wordRequestDecoder.decode req.2)).length ≤ _
      have hm := hc₂ (encParam d, req.2)
      have hpair : ((encProd encBits encBits) (encParam d, req.2)).length + 1 ≤
          3 * ((encWordPair (pk, encParam d)).length + req.2.length) + 3 := by
        simp only [encWordPair, encBits_apply, length_encProd]
        omega
      simpa only [encBits_apply] using
        hm.trans (Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left hpair d₂))
    exact h1.trans (h2.trans (Nat.mul_le_mul_left sc
      (Nat.pow_le_pow_left (by omega) sd)))
  have htargetPoly : ComputableInPolyTime
      (fun p : ℕ × List Bool × Credit.Note (List Bool) (List Bool) × List Bool =>
        ops.targetWord p.2.1 (ops.embedWord p.2.1 p.2.2.1) p.2.2.2)
      (encTargetArgsOf Conservation.encCreditNote) encBits := by
    have := ops.targetWord_polyTime
    have := ops.embedWord_polyTime
    realize_ppt
  have hForgePPT : IsOraclePPT Conservation.encNoteToken
      (ops.actNoteForgerWord sigBound S (rangeBoundedAdversaryWord replyBound bound A)) :=
    (ops.isOraclePPTOn_actNoteForgerWord hsigPoly S
      (isOraclePPT_rangeBoundedAdversaryWord hreplyPoly hboundPoly hA)).isOraclePPT
  let C : WordClawAdversary :=
    clawReductionWord Conservation.creditNoteDecoder S sigBound ops.targetWord ops.embedWord
      (ops.actNoteForgerWord sigBound S (rangeBoundedAdversaryWord replyBound bound A))
  have hC : IsOraclePPT encBits C :=
    isOraclePPT_clawReductionWord Conservation.creditNoteDecoder S hsigPoly ops.targetWord_polyTime
      ops.embedWord_polyTime hForgePPT
  let F_col : CollisionFinderFor Param :=
    gCollisionFinderWord encParam S
      (fun _ paramWord note r => ops.targetWord paramWord (ops.embedWord paramWord note) r)
      Conservation.creditNoteDecoder
      (ops.actNoteForgerWord sigBound S (rangeBoundedAdversaryWord replyBound bound A))
  have hF_col : IsPPTOn (encProd encUnary encParam) (encProd encBits encBits)
      (fun p => F_col p.1 p.2) :=
    isPPTOn_gCollisionFinderWord hencParam S htargetPoly Conservation.creditNoteDecoder hForgePPT
  have hClawNeg : Negligible (fun n => Game.succProbability
      (clawWordGame encParam setup S Message Tail encMsg decMsg encTail
        (fun d => UOV.structuredTarget (F d) (G d)) C n)) :=
    Game.Indistinguishable.negligible_succProbability hClaw C hC
  have hColNeg : Negligible (fun n => Game.succProbability
      (collisionGameFor setup G (fun _ _ _ => true) F_col n)) :=
    hG.negligible F_col hF_col
  exact negligible_of_le (hClawNeg.add hColNeg) fun n =>
    ops.actMQConservationWordGame_succProbability_le setup bound decMsg decTail F G encodeState
      refundEmbed hembed S sigBound replyBound hreplyOut hbound A n

end

end Cslib.Crypto.AnonymousToken.ACTMQ
