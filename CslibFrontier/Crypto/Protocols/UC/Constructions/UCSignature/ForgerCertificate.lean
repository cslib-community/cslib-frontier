/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.Certificates
public import CslibFrontier.Crypto.Protocols.UC.PPT.Wrappers
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Tactic.PPT

/-!
# A strict polynomial-time forger from an environment of the signature protocol

For a signature scheme `S` over bit strings,
`Cslib.Crypto.Protocols.UC.advantage_sigProtocol_le_eufCma` bounds the advantage of an
environment in telling the signature protocol of `S` from the functionality `fsig` by the success
probability of the forger `ucForger`, which runs the environment against the forger's machine
`sigForgeMachine`. That forger passes every reply of its signing oracle on unread, so it has no
running-time bound in the word model of this library, whereas unforgeability
(`Cslib.Crypto.WordSignatureScheme.EUFCMA`) speaks about strict polynomial-time forgers only.

This module builds a forger of the same shape that is strict polynomial time. The scheduling
machine of the signature protocol is put over the forger's machine, with the challenge key kept
in the state, and this machine gets a strict polynomial-time certificate in the sense of
`Cslib.Crypto.Protocols.UC.PPTCertificate`. The forger then runs the environment against it at
the word level: it reads a bounded prefix of every signature that its oracle returns, and the
environment reads a bounded prefix of every reply. No bound on the lengths of the signatures of
`S` is needed for the running time.

The module does not compare the two forgers. The comparison of their success probabilities under
a cap on the replies of the protocol to the environment (`SigReplyFit`) is
`Cslib.Crypto.Protocols.UC.eval_eufCmaGame_sigCutForger`, and the statement that the signature
protocol realizes `fsig` for an unforgeable scheme in the sense of
`Cslib.Crypto.Protocols.UC.Computational.EmulatesOn` is `Cslib.Crypto.Protocols.UC.sig_emulatesOn`;
both are in the modules that import this one. The converse of that statement is not proved; it
is tracked in #6043, #5293 and #8377.

## Main definitions

* `Cslib.Crypto.Protocols.UC.sigOracleInterface`: the word interface of a signing oracle.
* `Cslib.Crypto.Protocols.UC.sigForgeFamily`: the scheduling machine of the signature protocol
  over the forger's machine, with the challenge key in the state.
* `Cslib.Crypto.Protocols.UC.sigForgeCodec`, `Cslib.Crypto.Protocols.UC.sigForgeCertificate`: its
  state codec and its strict polynomial-time certificate.
* `Cslib.Crypto.Protocols.UC.sigCutForger`: the forger.

## Main results

* `Cslib.Crypto.Protocols.UC.isOraclePPT_sigCutForger`: the forger is strict oracle polynomial
  time for every strict polynomial-time environment and sampler.

## References

* R. Canetti, *Universally Composable Signature, Certification, and Authentication*, 2004
  (Cryptology ePrint Archive, Report 2003/239), August 15 revision, Sections 2.2 and 2.3: the
  signature functionality and its CMA equivalence.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 3.2: polynomial time in
  the UC framework. The word model, the certificate and the forger are constructions of this
  library.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

/-! ### The machine family -/

/-- Library construction (no cited definition): the word interface of a signing oracle. Its one
channel carries the message as the request word and the signature as the reply word, both
unchanged, so lowering a call at a reply bound cuts the signature at that many bits. -/
abbrev sigOracleInterface : WordInterface (fun _ : Unit × List Bool => List Bool) where
  Channel := Unit
  channel _ := ()
  request q := q.2
  decodeQuery _ w := ((), w)
  decodeQuery_request _ := rfl
  reply _ := encBits
  decodeReply _ w := w
  decodeReply_reply _ _ := rfl
  replyNormalize _ w := w
  reply_decodeReply _ _ := rfl
  computable_replyNormalize := ComputableInPolyTime.snd (encFinite Unit) encBits
  requestNormalize _ w := w
  request_decodeQuery _ _ := ⟨rfl, rfl⟩
  computable_requestNormalize := ComputableInPolyTime.snd (encFinite Unit) encBits

/-- Library construction (no cited definition): the forger's machine `sigForgeMachine S pk` with
the challenge key `pk` kept in the state instead of being a parameter, so that one machine serves
every challenge key. It starts with the empty key; a run for the challenge key `pk` starts from
the state `(pk, {})`. No activation changes the key. -/
@[expose] def sigForgeResource (S : WordSignatureScheme) :
    Machine (fun _ : Unit × List Bool => List Bool) sigResSpec where
  State := List Bool × ForgeState
  init := pure ([], {})
  handle q := fun s =>
    (fun r : sigResSpec q × ForgeState => (r.1, (s.1, r.2))) <$>
      ((sigForgeMachine S s.1).handle q).run s.2

/-- Library construction (no cited definition): the scheduling machine of the signature protocol
over the forger's machine. It exports the party and network ports of the signature protocol and
imports a signing oracle. Its state is the slots of the scheduling machine, the challenge key and
the forger's bookkeeping. -/
@[expose] def sigForgeFamily (S : WordSignatureScheme) (κ : ℕ) (C : Finset (Fin 2)) :
    Machine (fun _ : Unit × List Bool => List Bool)
      (protocolSpec 2 SigInput SigOutput SigNetQ Unit) :=
  (sigHybrid.toMachine κ C).comp (sigForgeResource S)

/-! ### The state as a word -/

/-- The state of `sigForgeFamily` as nested tuples: the five slots, then the challenge key and
the three fields of the forger's bookkeeping. -/
private abbrev ForgeTuple : Type :=
  (Bool × Option (List Bool) × Option (List Bool) ×
    Option (List Bool × List Bool × List Bool) × Option Bool) ×
  (List Bool × Bool × List (List Bool) × Option (List Bool × List Bool))

private abbrev encForgeTuple : ForgeTuple ↪ List Bool :=
  encPair
    (encPair encBool (encPair (encOption encBits) (encPair (encOption encBits)
      (encPair (encOption (encPair encBits (encPair encBits encBits))) (encOption encBool)))))
    (encPair encBits (encPair encBool (encPair (encList encBits)
      (encOption (encPair encBits encBits)))))

private def forgeTupleDecoder : Decoder encForgeTuple :=
  Decoder.pair
    (Decoder.pair Decoder.bool (Decoder.pair (Decoder.option Decoder.bits)
      (Decoder.pair (Decoder.option Decoder.bits) (Decoder.pair
        (Decoder.option (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits Decoder.bits)))
        (Decoder.option Decoder.bool)))))
    (Decoder.pair Decoder.bits (Decoder.pair Decoder.bool (Decoder.pair
      (Decoder.list Decoder.bits) (Decoder.option (Decoder.pair Decoder.bits Decoder.bits)))))

private def toTuple (s : SigSlots × (List Bool × ForgeState)) : ForgeTuple :=
  ((s.1.keyGenPending, s.1.pendingSign, s.1.sigOut, s.1.pendingVerify, s.1.verifyOut),
    (s.2.1, s.2.2.reg, s.2.2.signed, s.2.2.latch))

private def ofTuple (t : ForgeTuple) : SigSlots × (List Bool × ForgeState) :=
  ({ keyGenPending := t.1.1, pendingSign := t.1.2.1, sigOut := t.1.2.2.1,
     pendingVerify := t.1.2.2.2.1, verifyOut := t.1.2.2.2.2 },
    (t.2.1, { reg := t.2.2.1, signed := t.2.2.2.1, latch := t.2.2.2.2 }))

private theorem ofTuple_toTuple (s : SigSlots × (List Bool × ForgeState)) :
    ofTuple (toTuple s) = s := rfl

private theorem toTuple_ofTuple (t : ForgeTuple) : toTuple (ofTuple t) = t := rfl

/-- Library construction (no cited definition): the state codec of `sigForgeFamily`. The slots
come first and are framed; the signed messages and the pending message are framed alike, so that
moving the pending message into the list of signed messages does not lengthen the word. -/
def sigForgeCodec : WordCodec (SigSlots × (List Bool × ForgeState)) where
  enc := ⟨fun s => encForgeTuple (toTuple s), fun a b h => by
    simpa only [ofTuple_toTuple] using congrArg ofTuple (encForgeTuple.injective h)⟩
  decode w := ofTuple (forgeTupleDecoder.decode w)
  decode_enc s := congrArg ofTuple (forgeTupleDecoder.decode_enc (toTuple s))

/-! ### One activation on tuples -/

private abbrev InputSum : Type :=
  Unit ⊕ Unit ⊕ List Bool ⊕ Unit ⊕ (List Bool × List Bool × List Bool) ⊕ Unit

private abbrev encInputSum : InputSum ↪ List Bool :=
  encSum encUnit (encSum encUnit (encSum encBits (encSum encUnit
    (encSum (encPair encBits (encPair encBits encBits)) encUnit))))

/-- Whether the forger's machine releases the challenge key: no forgery is recorded and the key
is registered. -/
private def keyOut (t : ForgeTuple) : Bool := !t.2.2.2.2.isSome && t.2.2.1

private def partyKeyGen (c : Bool × ForgeTuple) : List Bool × ForgeTuple :=
  ([], if c.1 && !keyOut c.2 && !c.2.1.1 then ((true, c.2.1.2), c.2.2) else c.2)

private def partyPollKey (c : Bool × ForgeTuple) : List Bool × ForgeTuple :=
  (if c.1 && keyOut c.2 then true :: false :: c.2.2.1 else [], c.2)

private def partySign (c : Bool × ForgeTuple) (msg : List Bool) : List Bool × ForgeTuple :=
  ([], if c.1 && keyOut c.2 && !c.2.1.2.1.isSome then
    ((c.2.1.1, some msg, none, c.2.1.2.2.2), c.2.2) else c.2)

private def partyPollSign (c : Bool × ForgeTuple) : List Bool × ForgeTuple :=
  (if c.1 then (c.2.1.2.2.1.map fun sig => true :: true :: false :: sig).getD [] else [], c.2)

private def partyVerify (c : Bool × ForgeTuple) (r : List Bool × List Bool × List Bool) :
    List Bool × ForgeTuple :=
  ([], if !c.1 && !c.2.1.2.2.2.1.isSome then
    ((c.2.1.1, c.2.1.2.1, c.2.1.2.2.1, some r, none), c.2.2) else c.2)

private def partyPollVerify (c : Bool × ForgeTuple) : List Bool × ForgeTuple :=
  (if !c.1 && c.2.1.2.2.2.2.isSome then
    (if c.2.1.2.2.2.2.getD false then [true, true, true, true] else [true, true, true, false])
    else [], c.2)

/-- A party input on tuples: the reply word and the next state, from whether the party is the
signer, the state, and the input as a sum. -/
private def partyTuple (c : Bool × ForgeTuple) : InputSum → List Bool × ForgeTuple :=
  Sum.elim (fun _ => partyKeyGen c) (Sum.elim (fun _ => partyPollKey c) (Sum.elim (partySign c)
    (Sum.elim (fun _ => partyPollSign c) (Sum.elim (partyVerify c) fun _ => partyPollVerify c))))

private def tickKeyGenTuple (t : ForgeTuple) : ForgeTuple :=
  if t.1.1 && !t.2.2.2.2.isSome then ((t.2.2.1, t.1.2), (t.2.1, true, t.2.2.2)) else t

/-- Whether scheduling a signature calls the signing oracle: a message is pending, no forgery is
recorded and the key is registered. -/
private def needsSign (t : ForgeTuple) : Bool :=
  t.1.2.1.isSome && !t.2.2.2.2.isSome && t.2.2.1

private def afterSign (t : ForgeTuple) (sig : List Bool) : ForgeTuple :=
  ((t.1.1, none, some sig, t.1.2.2.2), (t.2.1, t.2.2.1, t.1.2.1.getD [] :: t.2.2.2.1, t.2.2.2.2))

private def verifyRequestOf (t : ForgeTuple) : List Bool × List Bool × List Bool :=
  t.1.2.2.2.1.getD ([], [], [])

private def verdictOf (S : WordSignatureScheme) (t : ForgeTuple) : Bool :=
  S.verify (verifyRequestOf t).1 (verifyRequestOf t).2.1 (verifyRequestOf t).2.2

private def tickVerifyTuple (S : WordSignatureScheme) (t : ForgeTuple) : ForgeTuple :=
  if t.1.2.2.2.1.isSome then
    if t.2.2.2.2.isSome then ((t.1.1, t.1.2.1, t.1.2.2.1, none, some false), t.2)
    else ((t.1.1, t.1.2.1, t.1.2.2.1, none, some (verdictOf S t)),
      (t.2.1, t.2.2.1, t.2.2.2.1,
        if (verifyRequestOf t).1 == t.2.1 && verdictOf S t &&
            !t.2.2.2.1.contains (verifyRequestOf t).2.1 then
          some ((verifyRequestOf t).2.1, (verifyRequestOf t).2.2) else none))
  else t

/-- A scheduling activation at the word level: the reply word `[]` and the next state word. Only
`tickSign` calls the signing oracle, and reads at most `limit` bits of its reply. -/
private def tickWord (S : WordSignatureScheme) (limit : ℕ) (t : ForgeTuple) :
    Unit ⊕ Unit ⊕ Unit → WordOracleComp Unit (List Bool × List Bool)
  | .inl _ => pure ([], encForgeTuple (tickKeyGenTuple t))
  | .inr (.inl _) =>
    if needsSign t then do
      let sig ← List.take limit <$> ProbOracleComp.query
        (spec := fun _ : Unit × List Bool => List Bool) ((), t.1.2.1.getD [])
      pure ([], encForgeTuple (afterSign t sig))
    else pure ([], encForgeTuple t)
  | .inr (.inr _) => pure ([], encForgeTuple (tickVerifyTuple S t))

/-- An activation of `sigForgeFamily S` at the word level: the reply word and the next state
word, from the reply bound, the channel, the request word and the state. -/
private def sigForgeWord (S : WordSignatureScheme) (limit : ℕ) (channel : Unit ⊕ Unit)
    (w : List Bool) (t : ForgeTuple) : WordOracleComp Unit (List Bool × List Bool) :=
  match channel with
  | .inl _ =>
    pure ((partyTuple (decide ((sigPartyPort.queryDecoder.decode w).1 = 0), t)
      (sigInputEquiv (sigPartyPort.queryDecoder.decode w).2)).1,
      encForgeTuple (partyTuple (decide ((sigPartyPort.queryDecoder.decode w).1 = 0), t)
      (sigInputEquiv (sigPartyPort.queryDecoder.decode w).2)).2)
  | .inr _ => tickWord S limit t (sigNetQEquiv (sigTickPort.queryDecoder.decode w))

/-! ### Polynomial-time pieces -/

/-- `Option.isNone` in the form that the search for certificates meets after normalization. -/
@[local fun_prop]
private theorem computable_optionIsNone {α β : Type} {encIn : α ↪ List Bool}
    {enc : β ↪ List Bool} {o : α → Option β}
    (ho : ComputableInPolyTime o encIn (encOption enc)) :
    ComputableInPolyTime (fun a => (o a).isNone) encIn encBool :=
  (ComputableInPolyTime.bool_not.comp ho.optionIsSome).of_enc_eq fun a => by
    cases h : o a <;> simp [h]

private abbrev encPartyCtx : (Bool × ForgeTuple) ↪ List Bool := encPair encBool encForgeTuple

private abbrev encPartyOut : (List Bool × ForgeTuple) ↪ List Bool :=
  encPair encBits encForgeTuple

private theorem computable_partyKeyGen :
    ComputableInPolyTime (fun p : (Bool × ForgeTuple) × Unit => partyKeyGen p.1)
      (encPair encPartyCtx encUnit) encPartyOut := by
  polytime [partyKeyGen, keyOut]

private theorem computable_partyPollKey :
    ComputableInPolyTime (fun p : (Bool × ForgeTuple) × Unit => partyPollKey p.1)
      (encPair encPartyCtx encUnit) encPartyOut := by
  polytime [partyPollKey, keyOut]

private theorem computable_partySign :
    ComputableInPolyTime (fun p : (Bool × ForgeTuple) × List Bool => partySign p.1 p.2)
      (encPair encPartyCtx encBits) encPartyOut := by
  polytime [partySign, keyOut]

private theorem computable_partyPollSign :
    ComputableInPolyTime (fun p : (Bool × ForgeTuple) × Unit => partyPollSign p.1)
      (encPair encPartyCtx encUnit) encPartyOut := by
  polytime [partyPollSign]

private theorem computable_partyVerify :
    ComputableInPolyTime
      (fun p : (Bool × ForgeTuple) × (List Bool × List Bool × List Bool) => partyVerify p.1 p.2)
      (encPair encPartyCtx (encPair encBits (encPair encBits encBits))) encPartyOut := by
  polytime [partyVerify]

private theorem computable_partyPollVerify :
    ComputableInPolyTime (fun p : (Bool × ForgeTuple) × Unit => partyPollVerify p.1)
      (encPair encPartyCtx encUnit) encPartyOut := by
  polytime [partyPollVerify]

private theorem computable_partyTuple :
    ComputableInPolyTime (fun c : (Bool × ForgeTuple) × InputSum => partyTuple c.1 c.2)
      (encPair encPartyCtx encInputSum) encPartyOut :=
  ComputableInPolyTime.sumElimSnd (left := fun c _ => partyKeyGen c)
    (right := fun c => Sum.elim (fun _ => partyPollKey c) (Sum.elim (partySign c)
      (Sum.elim (fun _ => partyPollSign c) (Sum.elim (partyVerify c) fun _ => partyPollVerify c))))
    computable_partyKeyGen
    (ComputableInPolyTime.sumElimSnd (left := fun c _ => partyPollKey c)
      (right := fun c => Sum.elim (partySign c)
        (Sum.elim (fun _ => partyPollSign c) (Sum.elim (partyVerify c) fun _ => partyPollVerify c)))
      computable_partyPollKey
      (ComputableInPolyTime.sumElimSnd (left := partySign)
        (right := fun c => Sum.elim (fun _ => partyPollSign c)
          (Sum.elim (partyVerify c) fun _ => partyPollVerify c))
        computable_partySign
        (ComputableInPolyTime.sumElimSnd (left := fun c _ => partyPollSign c)
          (right := fun c => Sum.elim (partyVerify c) fun _ => partyPollVerify c)
          computable_partyPollSign
          (ComputableInPolyTime.sumElimSnd (left := partyVerify)
            (right := fun c _ => partyPollVerify c)
            computable_partyVerify computable_partyPollVerify))))

private theorem computable_tickKeyGenTuple :
    ComputableInPolyTime tickKeyGenTuple encForgeTuple encForgeTuple := by
  polytime [tickKeyGenTuple]

private theorem computable_needsSign : ComputableInPolyTime needsSign encForgeTuple encBool := by
  polytime [needsSign]

private theorem computable_afterSign :
    ComputableInPolyTime (fun p : ForgeTuple × List Bool => afterSign p.1 p.2)
      (encPair encForgeTuple encBits) encForgeTuple := by
  polytime [afterSign]

private theorem computable_tickVerifyTuple (S : WordSignatureScheme) :
    ComputableInPolyTime (tickVerifyTuple S) encForgeTuple encForgeTuple := by
  polytime [tickVerifyTuple, verdictOf, verifyRequestOf]

private theorem computable_pendingMessage :
    ComputableInPolyTime (fun t : ForgeTuple => t.1.2.1.getD []) encForgeTuple encBits := by
  polytime

private abbrev ForgeCall : Type := PPTParam 2 × ((Unit ⊕ Unit) × List Bool) × List Bool

private noncomputable abbrev encForgeCall : ForgeCall ↪ List Bool :=
  encHandlerCall (encPPTParam 2) (encFinite (Unit ⊕ Unit)) encBits

private theorem computable_forgeCall_state :
    ComputableInPolyTime (fun x : ForgeCall => forgeTupleDecoder.decode x.2.2)
      encForgeCall encForgeTuple :=
  forgeTupleDecoder.computableInPolyTime.comp (by unfold encForgeCall encHandlerCall; fun_prop)

private theorem computable_forgeCall_word :
    ComputableInPolyTime (fun x : ForgeCall => x.2.1.2) encForgeCall encBits := by
  unfold encForgeCall encHandlerCall; fun_prop

private theorem computable_forgeCall_limit :
    ComputableInPolyTime (fun x : ForgeCall => x.1.replyBound) encForgeCall encUnary := by
  unfold encForgeCall encHandlerCall; fun_prop

/-- The word-level reply to a party input is strict oracle polynomial time. -/
private theorem isOraclePPTOn_forgeParty (S : WordSignatureScheme) :
    IsOraclePPTOn encForgeCall (encPair encBits encBits)
      (fun x : ForgeCall => sigForgeWord S x.1.replyBound (Sum.inl ()) x.2.1.2
        (forgeTupleDecoder.decode x.2.2)) := by
  have hix : ComputableInPolyTime
      (fun x : ForgeCall => sigPartyPort.queryDecoder.decode x.2.1.2) encForgeCall
      (encPair (encFinEnum (Fin 2)) sigIOPort.query) :=
    sigPartyPort.queryDecoder.computableInPolyTime.comp computable_forgeCall_word
  have hsigner : ComputableInPolyTime
      (fun x : ForgeCall => decide ((sigPartyPort.queryDecoder.decode x.2.1.2).1 = 0))
      encForgeCall encBool :=
    (ComputableInPolyTime.of_finite (fun i : Fin 2 => decide (i = 0))
      (encIn := encFinite (Fin 2)) (encOut := encBool)).comp
      ((WordPort.computable_partyIndex (n := 2) sigIOPort).comp computable_forgeCall_word)
  have hinput : ComputableInPolyTime
      (fun x : ForgeCall => sigInputEquiv (sigPartyPort.queryDecoder.decode x.2.1.2).2)
      encForgeCall encInputSum :=
    (ComputableInPolyTime.of_eq (fun _ => rfl) :
      ComputableInPolyTime (sigInputEquiv : SigInput → InputSum) sigIOPort.query
        encInputSum).comp
      ((ComputableInPolyTime.snd (encFinEnum (Fin 2)) sigIOPort.query).comp hix)
  have hstep := computable_partyTuple.comp ((hsigner.prod computable_forgeCall_state).prod hinput)
  refine (hstep.fst'.prod hstep.snd'.encoding_comp).isOraclePPTOn.congr fun x σ o t => ?_
  exact congrArg (fun prog => ProbOracleComp.runWith o prog t) rfl

/-- The word-level scheduling of a signature is strict oracle polynomial time. -/
private theorem isOraclePPTOn_forgeTickSign (S : WordSignatureScheme) :
    IsOraclePPTOn encForgeCall (encPair encBits encBits)
      (fun x : ForgeCall =>
        tickWord S x.1.replyBound (forgeTupleDecoder.decode x.2.2) (Sum.inr (Sum.inl ()))) := by
  have hafter : ComputableInPolyTime
      (fun pair : ForgeCall × List Bool =>
        (([] : List Bool),
          encForgeTuple (afterSign (forgeTupleDecoder.decode pair.1.2.2) pair.2)))
      (encPair encForgeCall encBits) (encPair encBits encBits) :=
    (ComputableInPolyTime.const (encOut := encBits) ([] : List Bool)).prod
      (computable_afterSign.comp ((computable_forgeCall_state.comp
        (ComputableInPolyTime.fst encForgeCall encBits)).prod
        (ComputableInPolyTime.snd encForgeCall encBits))).encoding_comp
  have hsame : ComputableInPolyTime
      (fun x : ForgeCall => (([] : List Bool), encForgeTuple (forgeTupleDecoder.decode x.2.2)))
      encForgeCall (encPair encBits encBits) :=
    (ComputableInPolyTime.const (encOut := encBits) ([] : List Bool)).prod
      computable_forgeCall_state.encoding_comp
  refine (IsOraclePPTOn.cond (computable_needsSign.comp computable_forgeCall_state)
    (IsOraclePPTOn.bind_with
      (second := fun (x : ForgeCall) (sig : List Bool) =>
        (pure ([], encForgeTuple (afterSign (forgeTupleDecoder.decode x.2.2) sig)) :
          WordOracleComp Unit (List Bool × List Bool)))
      (IsOraclePPTOn.query_take () (computable_pendingMessage.comp computable_forgeCall_state)
        computable_forgeCall_limit)
      hafter.isOraclePPTOn)
    hsame.isOraclePPTOn).congr fun x σ o t => ?_
  exact congrArg (fun prog => ProbOracleComp.runWith o prog t) rfl

/-- The word-level activation `sigForgeWord S` is strict oracle polynomial time in the parameter,
the request and the state word. -/
private theorem isOraclePPTOn_sigForgeWord (S : WordSignatureScheme) :
    IsOraclePPTOn encForgeCall (encPair encBits encBits)
      (fun x : ForgeCall =>
        sigForgeWord S x.1.replyBound x.2.1.1 x.2.1.2 (forgeTupleDecoder.decode x.2.2)) := by
  have htag : ComputableInPolyTime (fun x : ForgeCall => x.2.1.1) encForgeCall
      (encFinite (Unit ⊕ Unit)) := by
    unfold encForgeCall encHandlerCall; fun_prop
  have hticktag : ComputableInPolyTime
      (fun x : ForgeCall => sigNetQEquiv (sigTickPort.queryDecoder.decode x.2.1.2)) encForgeCall
      (encSum encUnit (encSum encUnit encUnit)) :=
    (ComputableInPolyTime.of_eq (fun _ => rfl) :
      ComputableInPolyTime (sigNetQEquiv : SigNetQ → Unit ⊕ Unit ⊕ Unit) sigTickPort.query
        (encSum encUnit (encSum encUnit encUnit))).comp
      (sigTickPort.queryDecoder.computableInPolyTime.comp computable_forgeCall_word)
  have hpure : ∀ {f : ForgeTuple → ForgeTuple},
      ComputableInPolyTime f encForgeTuple encForgeTuple →
      IsOraclePPTOn encForgeCall (encPair encBits encBits) (fun x : ForgeCall =>
        (pure ([], encForgeTuple (f (forgeTupleDecoder.decode x.2.2))) :
          WordOracleComp Unit (List Bool × List Bool))) :=
    fun hf => ((ComputableInPolyTime.const (encOut := encBits) ([] : List Bool)).prod
      (hf.comp computable_forgeCall_state).encoding_comp).isOraclePPTOn
  have htick : IsOraclePPTOn encForgeCall (encPair encBits encBits)
      (fun x : ForgeCall => (fun tag (x : ForgeCall) =>
        tickWord S x.1.replyBound (forgeTupleDecoder.decode x.2.2) tag)
        (sigNetQEquiv (sigTickPort.queryDecoder.decode x.2.1.2)) x) :=
    IsOraclePPTOn.finite_cases (branch := fun tag (x : ForgeCall) =>
        tickWord S x.1.replyBound (forgeTupleDecoder.decode x.2.2) tag) hticktag (by
      rintro (_ | _ | _)
      · exact (hpure computable_tickKeyGenTuple).congr fun x σ o t =>
          congrArg (fun prog => ProbOracleComp.runWith o prog t) rfl
      · exact (isOraclePPTOn_forgeTickSign S).congr fun x σ o t =>
          congrArg (fun prog => ProbOracleComp.runWith o prog t) rfl
      · exact (hpure (computable_tickVerifyTuple S)).congr fun x σ o t =>
          congrArg (fun prog => ProbOracleComp.runWith o prog t) rfl)
  have hall : IsOraclePPTOn encForgeCall (encPair encBits encBits)
      (fun x : ForgeCall => (fun chan (x : ForgeCall) =>
        sigForgeWord S x.1.replyBound chan x.2.1.2 (forgeTupleDecoder.decode x.2.2)) x.2.1.1 x) :=
    IsOraclePPTOn.finite_cases (branch := fun chan (x : ForgeCall) =>
        sigForgeWord S x.1.replyBound chan x.2.1.2 (forgeTupleDecoder.decode x.2.2)) htag (by
      rintro (_ | _)
      · exact (isOraclePPTOn_forgeParty S).congr fun x σ o t =>
          congrArg (fun prog => ProbOracleComp.runWith o prog t) rfl
      · exact htick.congr fun x σ o t =>
          congrArg (fun prog => ProbOracleComp.runWith o prog t) rfl)
  exact hall

/-! ### The activation of the family is the word-level activation -/

/-- Unfold one activation of `sigForgeFamily` and its lowering to words. -/
local macro "forge_step" : tactic => `(tactic|
  simp only [sigForgeFamily, Machine.comp, HybridFunctionality.toMachine, sigHybrid,
    sigForgeResource, sigForgeMachine, sigResDefault, StateT.run, Machine.runFrom_bind,
    Machine.runFrom_query, Machine.runFrom_pure, Option.isSome_none, Option.isSome_some,
    Bool.false_eq_true, ↓reduceIte, ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure,
    ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, WordInterface.lowerQuery,
    sigOracleInterface, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def,
    tickWord, needsSign, toTuple, Bool.not_false, Bool.not_true, Bool.and_true, Bool.true_and,
    Bool.and_false, Bool.false_and, Bool.and_self, Option.getD_some])

/-- A party input to `sigForgeFamily S`, lowered to words and re-encoded, is `partyTuple`. -/
private theorem lowerWith_sigForge_party (S : WordSignatureScheme) (κ : ℕ) (C : Finset (Fin 2))
    (limit : ℕ) (i : Fin 2) (x : SigInput) (s : SigSlots × (List Bool × ForgeState)) :
    (fun r : Option SigOutput × (SigSlots × (List Bool × ForgeState)) =>
        (sigPartyPort.reply r.1, encForgeTuple (toTuple r.2))) <$>
      ProbOracleComp.lowerWith sigOracleInterface limit
        (((sigForgeFamily S κ C).handle (Sum.inl (i, x))).run s) =
      pure ((partyTuple (decide (i = 0), toTuple s) (sigInputEquiv x)).1,
        encForgeTuple (partyTuple (decide (i = 0), toTuple s) (sigInputEquiv x)).2) := by
  obtain ⟨⟨kp, ps, so, pv, vo⟩, pk, ⟨reg, signed, latch⟩⟩ := s
  rcases latch with _ | l <;>
    simp only [sigForgeFamily, Machine.comp, HybridFunctionality.toMachine, sigHybrid,
      sigForgeResource, sigForgeMachine, sigResDefault, StateT.run, Machine.runFrom_bind,
      Machine.runFrom_query, Machine.runFrom_pure, Option.isSome_none, Option.isSome_some,
      Bool.false_eq_true, ↓reduceIte, map_pure, pure_bind, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_pure] <;>
    refine congrArg pure ?_ <;>
    rcases x with _ | _ | msg | _ | ⟨pk', msg, sig⟩ | _ <;> fin_cases i <;>
    cases reg <;> cases kp <;> rcases ps with _ | m <;> rcases so with _ | σ <;>
    rcases pv with _ | r <;> rcases vo with _ | _ | _ <;> rfl

/-- A scheduling query to `sigForgeFamily S`, lowered to words and re-encoded, is `tickWord`. -/
private theorem lowerWith_sigForge_tick (S : WordSignatureScheme) (κ : ℕ) (C : Finset (Fin 2))
    (limit : ℕ) (t : SigNetQ) (s : SigSlots × (List Bool × ForgeState)) :
    (fun r : Unit × (SigSlots × (List Bool × ForgeState)) =>
        (sigTickPort.reply r.1, encForgeTuple (toTuple r.2))) <$>
      ProbOracleComp.lowerWith sigOracleInterface limit
        (((sigForgeFamily S κ C).handle (Sum.inr t)).run s) =
      tickWord S limit (toTuple s) (sigNetQEquiv t) := by
  obtain ⟨⟨kp, ps, so, pv, vo⟩, pk, ⟨reg, signed, latch⟩⟩ := s
  rcases t with _ | _ | _
  · cases kp <;> rcases latch with _ | l <;> cases reg <;> forge_step <;> rfl
  · rcases ps with _ | msg <;> rcases latch with _ | l <;> cases reg <;> forge_step <;> rfl
  · rcases pv with _ | ⟨pk', msg, sig⟩ <;> rcases latch with _ | l
    · forge_step
      rfl
    · forge_step
      rfl
    · by_cases hc : (pk' == pk && S.verify pk' msg sig && !signed.contains msg) = true <;>
        simp only [sigForgeFamily, Machine.comp, HybridFunctionality.toMachine, sigHybrid,
          sigForgeResource, sigForgeMachine, sigResDefault, StateT.run, Machine.runFrom_bind,
          Machine.runFrom_query, Machine.runFrom_pure, Option.isSome_none, Option.isSome_some,
          Bool.false_eq_true, ↓reduceIte, ProbOracleComp.lowerWith,
          ProbOracleComp.simulate_pure, map_eq_bind_pure_comp, bind_assoc, pure_bind,
          Function.comp_def, tickWord, tickVerifyTuple, verdictOf, verifyRequestOf, toTuple,
          Option.getD_some, hc] <;> rfl
    · forge_step
      rfl

/-- A word activation of `sigForgeFamily S` under `sigForgeCodec` is `sigForgeWord S`. -/
private theorem wordHandle_sigForge (S : WordSignatureScheme) (p : PPTParam 2)
    (request : (Unit ⊕ Unit) × List Bool) (state : List Bool) :
    wordHandle (sigForgeFamily S) sigOracleInterface
        (WordInterface.protocol sigPartyPort sigTickPort) (fun _ _ => sigForgeCodec) p request
        state =
      sigForgeWord S p.replyBound request.1 request.2 (forgeTupleDecoder.decode state) := by
  obtain ⟨_ | _, w⟩ := request
  · exact lowerWith_sigForge_party S p.secParam p.corrupted p.replyBound _ _
      (ofTuple (forgeTupleDecoder.decode state))
  · exact lowerWith_sigForge_tick S p.secParam p.corrupted p.replyBound _
      (ofTuple (forgeTupleDecoder.decode state))

/-! ### Growth of the state word -/

/-- The length of an encoded state, by fields. -/
private theorem length_encForgeTuple (t : ForgeTuple) :
    (encForgeTuple t).length =
      4 * (encOption encBits t.1.2.1).length + 4 * (encOption encBits t.1.2.2.1).length +
      4 * (encOption (encPair encBits (encPair encBits encBits)) t.1.2.2.2.1).length +
      2 * (encOption encBool t.1.2.2.2.2).length + 2 * t.2.1.length +
      2 * (encList encBits t.2.2.2.1).length +
      (encOption (encPair encBits encBits) t.2.2.2.2).length + 18 := by
  obtain ⟨⟨kp, ps, so, pv, vo⟩, pk, reg, signed, latch⟩ := t
  simp only [length_encPair, encBits_apply, encBool_apply, List.length_cons, List.length_nil]
  omega

/-- The encoded input is part of the encoded party query. -/
private theorem length_inputSum_le_query (q : Fin 2 × SigInput) :
    (encInputSum (sigInputEquiv q.2)).length ≤ (sigPartyPort.query q).length := by
  have h : (sigPartyPort.query q).length =
      2 * (encFinEnum (Fin 2) q.1).length + 1 + (encInputSum (sigInputEquiv q.2)).length :=
    length_encPair q
  omega

/-- A party input lengthens the state word by at most four times the encoded input: a pending
message or a pending verification request is stored inside two frames. -/
private theorem length_partyTuple_le (b : Bool) (t : ForgeTuple) (y : InputSum) :
    (encForgeTuple (partyTuple (b, t) y).2).length ≤
      (encForgeTuple t).length + 4 * (encInputSum y).length := by
  rcases y with _ | _ | msg | _ | ⟨pk', msg, sig⟩ | _
  · simp only [partyTuple, Sum.elim_inl, partyKeyGen]
    split_ifs
    · simp only [length_encForgeTuple]
      omega
    · exact Nat.le_add_right _ _
  · exact Nat.le_add_right _ _
  · simp only [partyTuple, Sum.elim_inl, Sum.elim_inr, partySign]
    split_ifs
    · simp only [length_encForgeTuple]
      simp only [encSum_inr, encSum_inl, encOption_some, encOption_none, List.length_cons,
        List.length_nil, encBits_apply]
      omega
    · exact Nat.le_add_right _ _
  · exact Nat.le_add_right _ _
  · simp only [partyTuple, Sum.elim_inl, Sum.elim_inr, partyVerify]
    split_ifs
    · simp only [length_encForgeTuple]
      simp only [encSum_inr, encSum_inl, encOption_some, encOption_none, List.length_cons,
        List.length_nil, encBits_apply, length_encPair]
      omega
    · exact Nat.le_add_right _ _
  · exact Nat.le_add_right _ _

private theorem length_tickKeyGenTuple (t : ForgeTuple) :
    (encForgeTuple (tickKeyGenTuple t)).length = (encForgeTuple t).length := by
  unfold tickKeyGenTuple
  split_ifs
  · simp only [length_encForgeTuple]
  · rfl

/-- Recording a signature lengthens the state word by at most four times the signature plus two:
the pending message moves into the list of signed messages, which costs no more than it frees. -/
private theorem length_afterSign_le (t : ForgeTuple) (sig : List Bool)
    (h : needsSign t = true) :
    (encForgeTuple (afterSign t sig)).length ≤
      (encForgeTuple t).length + (4 * sig.length + 2) := by
  obtain ⟨⟨kp, ps, so, pv, vo⟩, pk, reg, signed, latch⟩ := t
  rcases ps with _ | msg
  · simp [needsSign] at h
  · simp only [afterSign, length_encForgeTuple, Option.getD_some]
    simp only [length_encList, encOption_some, encOption_none, List.length_cons,
      List.length_nil, encBits_apply, List.map_cons, List.sum_cons]
    omega

/-- Scheduling a verification lengthens the state word by at most six bits: the verdict is
stored, and a recorded forgery is shorter than the request that it replaces. -/
private theorem length_tickVerifyTuple_le (S : WordSignatureScheme) (t : ForgeTuple) :
    (encForgeTuple (tickVerifyTuple S t)).length ≤ (encForgeTuple t).length + 6 := by
  obtain ⟨⟨kp, ps, so, pv, vo⟩, pk, reg, signed, latch⟩ := t
  rcases pv with _ | ⟨pk', msg, sig⟩
  · exact Nat.le_add_right _ _
  · by_cases hc : (pk' == pk && S.verify pk' msg sig && !signed.contains msg) = true <;>
      simp only [tickVerifyTuple, verdictOf, verifyRequestOf, Option.isSome_some, ↓reduceIte,
        Option.getD_some, hc] <;>
      split_ifs <;> simp only [length_encForgeTuple] <;>
      simp only [encOption_some, encOption_none, List.length_cons, List.length_nil,
        encBits_apply, encBool_apply, length_encPair] <;>
      omega

/-- A scheduling activation lengthens the state word by at most `4 * limit + 6` bits. -/
private theorem length_tickWord_le (S : WordSignatureScheme) (limit : ℕ) (t : ForgeTuple)
    (tag : Unit ⊕ Unit ⊕ Unit) (result : List Bool × List Bool)
    (h : result ∈ OracleComp.support (tickWord S limit t tag)) :
    result.2.length ≤ (encForgeTuple t).length + (4 * limit + 6) := by
  rcases tag with _ | _ | _
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure h
    exact (length_tickKeyGenTuple t).le.trans (Nat.le_add_right _ _)
  · simp only [tickWord] at h
    split_ifs at h with hn
    · obtain ⟨sig, hsig, hrest⟩ := OracleComp.mem_supportWith_bind_iff.mp h
      obtain ⟨reply, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hsig
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hrest
      have hcut := List.length_take_le limit reply
      exact (length_afterSign_le t _ hn).trans (by omega)
    · obtain rfl := OracleComp.eq_of_mem_supportWith_pure h
      exact Nat.le_add_right _ _
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure h
    exact (length_tickVerifyTuple_le S t).trans (by omega)

/-- Every supported word activation lengthens the state word by at most four times the encoded
party query plus `4 * limit + 6` bits. -/
private theorem length_sigForgeWord_le (S : WordSignatureScheme) (limit : ℕ)
    (channel : Unit ⊕ Unit) (w : List Bool) (t : ForgeTuple) (result : List Bool × List Bool)
    (h : result ∈ OracleComp.support (sigForgeWord S limit channel w t)) :
    result.2.length ≤ (encForgeTuple t).length +
      (4 * (sigPartyPort.query (sigPartyPort.queryDecoder.decode w)).length + 4 * limit + 6) := by
  rcases channel with _ | _
  · simp only [sigForgeWord] at h
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure h
    have hstep := length_partyTuple_le (decide ((sigPartyPort.queryDecoder.decode w).1 = 0)) t
      (sigInputEquiv (sigPartyPort.queryDecoder.decode w).2)
    have hquery := length_inputSum_le_query (sigPartyPort.queryDecoder.decode w)
    exact hstep.trans (by omega)
  · have hstep := length_tickWord_le S limit t _ result h
    omega

/-! ### The certificate -/

/-- Library construction (no cited definition): the strict polynomial-time certificate of
`sigForgeFamily S`, importing a signing oracle and exporting the party and network ports of the
signature protocol. One activation reads the state, makes at most one call to the signing oracle
and one call to the verification algorithm of `S`, and lengthens the state word by at most four
times the encoded party query plus four times the reply bound plus six bits. Of a reply of the
signing oracle it reads at most `p.replyBound` bits; `sigForgeFamily S` stores the signature that
it read, so a longer signature is stored cut. -/
def sigForgeCertificate (S : WordSignatureScheme) :
    PPTCertificate (sigForgeFamily S) sigOracleInterface
      (WordInterface.protocol sigPartyPort sigTickPort) where
  codec _ _ := sigForgeCodec
  init := (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits)
    (sigForgeCodec.enc (({}, ([], {})) : SigSlots × (List Bool × ForgeState)))).isPPTOn.congr
      fun _ => rfl
  handle := (isOraclePPTOn_sigForgeWord S).congr fun ⟨p, request, state⟩ _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t)
      (wordHandle_sigForge S p request state).symm
  normalize := forgeTupleDecoder.computableInPolyTime.encoding_comp.comp
    (ComputableInPolyTime.snd (encPPTParam 2) encBits)
  growth p w :=
    4 * (sigPartyPort.query (sigPartyPort.queryDecoder.decode w)).length + 4 * p.replyBound + 6
  growth_poly := by
    have hbound : PolyBounded (fun p : PPTParam 2 => (encPPTParam 2 p).length)
        (·.replyBound) := by
      simpa only [encUnary_apply, List.length_replicate] using
        (by fun_prop : ComputableInPolyTime (fun p : PPTParam 2 => p.replyBound)
          (encPPTParam 2) encUnary).polyBounded_length
    exact (((PolyBounded.const 4).mul
      (sigPartyPort.queryDecoder.computableInPolyTime.comp
        (ComputableInPolyTime.snd (encPPTParam 2) encBits)).polyBounded_length).add
      ((PolyBounded.const 4).mul
        (hbound.comp (ComputableInPolyTime.fst (encPPTParam 2) encBits).polyBounded_length))).add
      (PolyBounded.const 6)
  preserve := fun p request s result hresult => by
    have hmem := (congrArg
      (fun prog : WordOracleComp Unit (List Bool × List Bool) => result ∈ OracleComp.support prog)
      (wordHandle_sigForge S p request (sigForgeCodec.enc s))).mp hresult
    rw [show forgeTupleDecoder.decode (sigForgeCodec.enc s) = toTuple s from
      forgeTupleDecoder.decode_enc (toTuple s)] at hmem
    exact length_sigForgeWord_le S p.replyBound request.1 request.2 (toTuple s) result hmem
/-! ### The forger -/

/-- The execution interface of the signature protocol behind static-corruption routing. -/
private abbrev sigExec :
    WordInterface (execSpec 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
      (RoutedNetR SigOutput Unit)) :=
  WordInterface.exec sigPartyPort sigRealNetPort

/-- The certificate of `sigForgeFamily S` behind static-corruption routing. -/
private noncomputable def sigForgeRouted (S : WordSignatureScheme) :
    PPTCertificate (fun κ C => routeCorrupt C (sigForgeFamily S κ C)) sigOracleInterface
      sigExec :=
  (sigForgeCertificate S).routeCorrupt (WordPort.computable_partyIndex (n := 2) sigIOPort)

/-- Library construction (no cited definition): the forger that runs the environment `Z` at the
word level. Given the security parameter `κ` and the challenge key `pk`, it samples the auxiliary
input `z` from `draw κ` and puts `e := ⟨κ, 0, z⟩`. It then runs `Z κ z`, reading at most `cap e`
bits of every reply, against `sigForgeFamily S` behind static-corruption routing for `C`, started
with the key `pk` and reading at most `cut e` bits of every reply of its signing oracle. It
outputs the forgery that the run recorded, or the pair of empty words. Cutting the replies makes
the forger strict polynomial time for every polynomial-time `Z` (`isOraclePPT_sigCutForger`),
whatever the length of the signatures of `S`. -/
@[expose] noncomputable def sigCutForger (S : WordSignatureScheme) (C : Finset (Fin 2))
    (Z : Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
      (RoutedNetR SigOutput Unit))
    (draw : Computational.Sampler) (cut cap : EnvParam → ℕ) : Forger :=
  fun κ pk =>
    (fun out : Bool × List Bool =>
        match sigForgeCodec.decode out.2 with
        | (_, _, forge) => forge.latch.getD ([], [])) <$>
      (ProbOracleComp.sample (draw κ) >>= fun z =>
        (wordRunFrom (fun κ C => routeCorrupt C (sigForgeFamily S κ C)) sigOracleInterface
          sigPartyPort sigRealNetPort (fun _ _ => sigForgeCodec) Z
          (fun e => ⟨e.secParam, cut e, C⟩) (fun e => ⟨e.secParam, cap e, e.aux⟩) ⟨κ, 0, z⟩
          (sigForgeCodec.enc ({}, (pk, {}))) : WordOracleComp Unit (Bool × List Bool)))

private abbrev ForgerCall : Type := (ℕ × List Bool) × List Bool

private abbrev encForgerCall : ForgerCall ↪ List Bool :=
  encPair (encPair encUnary encBits) encBits

private theorem computable_forgeStart :
    ComputableInPolyTime
      (fun pk : List Bool =>
        (((false, none, none, none, none), (pk, false, [], none)) : ForgeTuple))
      encBits encForgeTuple := by
  polytime

private theorem computable_latchOf :
    ComputableInPolyTime (fun t : ForgeTuple => t.2.2.2.2.getD ([], [])) encForgeTuple
      (encPair encBits encBits) := by
  polytime

/-- The run inside `sigCutForger` is strict oracle polynomial time in the security parameter,
the challenge key and the auxiliary input. -/
private theorem isOraclePPTOn_forgeRun (S : WordSignatureScheme) (C : Finset (Fin 2))
    {Z : Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
      (RoutedNetR SigOutput Unit)}
    (hZ : Z.IsPPT sigPartyPort sigRealNetPort)
    {cut cap : EnvParam → ℕ} (hcut : ComputableInPolyTime cut encEnvParam encUnary)
    (hcap : ComputableInPolyTime cap encEnvParam encUnary) :
    IsOraclePPTOn (Operation := Unit) encForgerCall (encPair encBool encBits)
      (fun x : ForgerCall =>
        wordRunFrom (fun κ C => routeCorrupt C (sigForgeFamily S κ C)) sigOracleInterface
          sigPartyPort sigRealNetPort (fun _ _ => sigForgeCodec) Z
          (fun e => ⟨e.secParam, cut e, C⟩) (fun e => ⟨e.secParam, cap e, e.aux⟩)
          ⟨x.1.1, 0, x.2⟩ (sigForgeCodec.enc ({}, (x.1.2, {})))) := by
  obtain ⟨cert, hcodec⟩ : ∃ cert : PPTCertificate
      (fun κ C => routeCorrupt C (sigForgeFamily S κ C)) sigOracleInterface sigExec,
      cert.codec = fun _ _ => sigForgeCodec := ⟨sigForgeRouted S, rfl⟩
  let envOf : ForgerCall → EnvParam := fun x => ⟨x.1.1, 0, x.2⟩
  let param : EnvParam → PPTParam 2 := fun e => ⟨e.secParam, cut e, C⟩
  let envParam : EnvParam → EnvParam := fun e => ⟨e.secParam, cap e, e.aux⟩
  have hzero : ComputableInPolyTime (fun _ : ForgerCall => (0 : ℕ)) encForgerCall encUnary :=
    .const 0
  have hconst : ComputableInPolyTime (fun _ : EnvParam => C) encEnvParam
      (encFinite (Finset (Fin 2))) := .const C
  have henvOf : ComputableInPolyTime envOf encForgerCall encEnvParam := by fun_prop
  have hparam : ComputableInPolyTime param encEnvParam (encPPTParam 2) := by fun_prop
  have henv : ComputableInPolyTime envParam encEnvParam encEnvParam := by fun_prop
  have hcall : ComputableInPolyTime (fun x : ForgerCall => param (envOf x)) encForgerCall
      (encPPTParam 2) := hparam.comp henvOf
  have hhandler : IsOraclePPTOn
      (encHandlerCall encForgerCall (encFinite sigExec.Channel) encBits)
      (encPair encBits encBits)
      (fun x : ForgerCall × (sigExec.Channel × List Bool) × List Bool =>
        wordHandle (fun κ C => routeCorrupt C (sigForgeFamily S κ C)) sigOracleInterface sigExec
          cert.codec (param (envOf x.1)) x.2.1 x.2.2) :=
    cert.handle.preprocess
      ((hcall.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))
  have hgrowth : PolyBounded
      (fun pair : ForgerCall × List Bool => (encPair encForgerCall encBits pair).length)
      (fun pair => cert.growth (param (envOf pair.1)) pair.2) :=
    cert.growth_poly.comp
      ((hcall.comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _)).polyBounded_length
  have hinitial : ComputableInPolyTime
      (fun x : ForgerCall =>
        sigForgeCodec.enc ((({}, (x.1.2, {})) : SigSlots × (List Bool × ForgeState))))
      encForgerCall encBits :=
    (computable_forgeStart.comp ((ComputableInPolyTime.snd encUnary encBits).comp
      (ComputableInPolyTime.fst (encPair encUnary encBits) encBits))).encoding_comp
  have hrun := IsOraclePPTOn.run_interpret_preprocess_open_of_bounded_growth
    (Operation := sigExec.Channel) (External := Unit)
    (operationEncoding := encFinite sigExec.Channel)
    (program := fun e : EnvParam =>
      ProbOracleComp.lowerWith sigExec e.replyBound (Z e.secParam e.aux))
    (handler := fun (x : ForgerCall) request state =>
      wordHandle (fun κ C => routeCorrupt C (sigForgeFamily S κ C)) sigOracleInterface sigExec
        cert.codec (param (envOf x)) request state)
    (prepare := fun x : ForgerCall => envParam (envOf x))
    (initial := fun x : ForgerCall =>
      sigForgeCodec.enc ((({}, (x.1.2, {})) : SigSlots × (List Bool × ForgeState))))
    (growth := fun (x : ForgerCall) w => cert.growth (param (envOf x)) w)
    hZ (henv.comp henvOf) hhandler hinitial
    (fun x state => state ∈ Set.range
      (cert.codec (param (envOf x)).secParam (param (envOf x)).corrupted).enc)
    (fun x => ⟨(({}, (x.1.2, {})) : SigSlots × (List Bool × ForgeState)), by rw [hcodec]; rfl⟩)
    hgrowth
    (fun x req state hinv result hmem =>
      cert.preserve_wordHandle (param (envOf x)) req state hinv result hmem)
  rw [hcodec] at hrun
  exact hrun

/-- Library infrastructure (no cited result): `sigCutForger S C Z draw cut cap` is a strict
oracle polynomial-time forger when the environment `Z` is strict polynomial time at the ports of
the signature protocol, the sampler `draw` is strict polynomial time and the two bounds are
computable in polynomial time. There is no condition on the replies of the signing oracle or on
the lengths of the signatures of `S`. -/
theorem isOraclePPT_sigCutForger (S : WordSignatureScheme) (C : Finset (Fin 2))
    {Z : Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
      (RoutedNetR SigOutput Unit)}
    (hZ : Z.IsPPT sigPartyPort sigRealNetPort)
    {draw : Computational.Sampler} (hdraw : IsPPTOn encUnary encBits draw)
    {cut cap : EnvParam → ℕ} (hcut : ComputableInPolyTime cut encEnvParam encUnary)
    (hcap : ComputableInPolyTime cap encEnvParam encUnary) :
    IsOraclePPT (encPair encBits encBits) (sigCutForger S C Z draw cut cap) := by
  have hsample : IsOraclePPTOn (Operation := Unit) (encPair encUnary encBits) encForgerCall
      (fun input : ℕ × List Bool =>
        ProbOracleComp.sample ((fun z => (input, z)) <$> draw input.1)) :=
    (hdraw.preprocess (ComputableInPolyTime.fst encUnary encBits)).keep_input.isOraclePPTOn
  have hlatch : ComputableInPolyTime
      (fun out : Bool × List Bool =>
        match sigForgeCodec.decode out.2 with
        | (_, _, forge) => forge.latch.getD ([], []))
      (encPair encBool encBits) (encPair encBits encBits) :=
    computable_latchOf.comp (forgeTupleDecoder.computableInPolyTime.comp
      (ComputableInPolyTime.snd encBool encBits))
  change IsOraclePPTOn (Operation := Unit) (encPair encUnary encBits) (encPair encBits encBits)
    (fun input : ℕ × List Bool => sigCutForger S C Z draw cut cap input.1 input.2)
  refine ((hsample.bind (isOraclePPTOn_forgeRun S C hZ hcut hcap)).map hlatch).congr
    fun input State oracle s => congrArg (fun prog => ProbOracleComp.runWith oracle prog s) ?_
  rw [ProbOracleComp.sample_map]
  exact congrArg (Functor.map _) (bind_map_left _ _ _)

end Cslib.Crypto.Protocols.UC
