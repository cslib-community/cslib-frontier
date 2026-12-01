/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature
public import CslibFrontier.Crypto.Protocols.UC.WordInterface
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Tactic.PPT

/-!
# Word interfaces of the signature functionality and the signature protocol

The strict polynomial-time predicates of this library's UC development
(`CslibFrontier/Crypto/Protocols/UC/PPT.lean`) and its computational notion of emulation
(`CslibFrontier/Crypto/Protocols/UC/Computational.lean`) speak about machines through binary
presentations of their ports (`Cslib.Crypto.Protocols.UC.WordPort`). This module supplies these
presentations for the ideal signature functionality `fsig` and for the signature protocol
`sigProtocol` of `CslibFrontier/Crypto/Protocols/UC/Constructions/UCSignature.lean`.

Each of the five interface types (`SigInput`, `SigOutput`, `SigNetQ`, `SigBackQ`, `SigBackR`) is
presented as a sum with one summand per constructor, in declaration order, through an explicit
equivalence, and the sum is encoded with `Turing.MultiTapeTM.encSum`. A word therefore starts
with the tag of the constructor (one `true` bit per skipped constructor, then a `false` bit unless
the constructor is the last), followed by the fields, all but the last one framed. The decoders
are total: every word decodes to some value.

This is a presentation layer only. It is used by the polynomial-time certificate of the simulator
in `CslibFrontier/Crypto/Protocols/UC/Constructions/UCSignature/Certificates.lean`. The statement
that `sigProtocol` realizes `fsig` for an unforgeable scheme and its converse are not proved here;
they are tracked in #6043, #5293 and #8377.

## Main definitions

* `Cslib.Crypto.Protocols.UC.sigIOPort`, `Cslib.Crypto.Protocols.UC.sigPartyPort`: the party
  interface, for one party and for the two parties.
* `Cslib.Crypto.Protocols.UC.sigTickPort`, `Cslib.Crypto.Protocols.UC.sigRealNetPort`: the
  network port of `sigProtocol`, alone and behind static-corruption routing.
* `Cslib.Crypto.Protocols.UC.sigBackPort`, `Cslib.Crypto.Protocols.UC.sigIdealNetPort`: the
  backdoor of `fsig`, alone and behind static-corruption routing.
* `Cslib.Crypto.Protocols.UC.encSigVerifyTriple`: framed triple encoding of a verification
  request `(pk, msg, sig)`.
* `Cslib.Crypto.Protocols.UC.encSigSlots`, `Cslib.Crypto.Protocols.UC.sigSlotsDecoder`: the
  framed tuple encoding and total decoder of the protocol slots `SigSlots`.
* `Cslib.Crypto.Protocols.UC.signRequest`, `Cslib.Crypto.Protocols.UC.verifyRequest`: extractors
  for pending signing and verification requests from routed backdoor replies.

## Main results

* `Cslib.Crypto.Protocols.UC.computable_sigInputEquiv_symm`,
  `Cslib.Crypto.Protocols.UC.computable_sigBackQEquiv_symm`,
  `Cslib.Crypto.Protocols.UC.computable_sigBackREquiv`: sum-presentation conversions of the
  signature ports are polynomial time.
* `Cslib.Crypto.Protocols.UC.computable_signRequest`,
  `Cslib.Crypto.Protocols.UC.computable_verifyRequest`: extracting pending signing and
  verification requests from routed backdoor replies is polynomial time.
* `Cslib.Crypto.Protocols.UC.computable_sigSlots_onSigner`,
  `Cslib.Crypto.Protocols.UC.computable_sigSlots_onVerifier`: the party slot transitions of
  `fsig` and `sigProtocol` are polynomial time on `encSigSlots`.

## References

* R. Canetti, *Universally Composable Signature, Certification, and Authentication*, 2004
  (Cryptology ePrint Archive, Report 2003/239, August 15 revision), Section 2.2: the signature
  functionality (Section 2.3 treats CMA equivalence).
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 3.2: polynomial time in
  the UC framework. The word model of this library is a construction of its own.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

/-! ### Sum presentations -/

/-- Party inputs as a sum with one summand per constructor of `SigInput`. -/
def sigInputEquiv :
    SigInput ≃ Unit ⊕ Unit ⊕ List Bool ⊕ Unit ⊕ (List Bool × List Bool × List Bool) ⊕ Unit where
  toFun
    | .keyGen => .inl ()
    | .pollKey => .inr (.inl ())
    | .sign msg => .inr (.inr (.inl msg))
    | .pollSign => .inr (.inr (.inr (.inl ())))
    | .verify pk msg sig => .inr (.inr (.inr (.inr (.inl (pk, msg, sig)))))
    | .pollVerify => .inr (.inr (.inr (.inr (.inr ()))))
  invFun
    | .inl _ => .keyGen
    | .inr (.inl _) => .pollKey
    | .inr (.inr (.inl msg)) => .sign msg
    | .inr (.inr (.inr (.inl _))) => .pollSign
    | .inr (.inr (.inr (.inr (.inl (pk, msg, sig))))) => .verify pk msg sig
    | .inr (.inr (.inr (.inr (.inr _)))) => .pollVerify
  left_inv x := by cases x <;> rfl
  right_inv s := by rcases s with _ | _ | _ | _ | ⟨_, _, _⟩ | _ <;> rfl

/-- Party outputs as a sum with one summand per constructor of `SigOutput`. -/
def sigOutputEquiv : SigOutput ≃ List Bool ⊕ List Bool ⊕ Bool where
  toFun
    | .key pk => .inl pk
    | .signature sig => .inr (.inl sig)
    | .verified ok => .inr (.inr ok)
  invFun
    | .inl pk => .key pk
    | .inr (.inl sig) => .signature sig
    | .inr (.inr ok) => .verified ok
  left_inv x := by cases x <;> rfl
  right_inv s := by rcases s with _ | _ | _ <;> rfl

/-- Scheduling queries as a sum with one summand per constructor of `SigNetQ`. -/
def sigNetQEquiv : SigNetQ ≃ Unit ⊕ Unit ⊕ Unit where
  toFun
    | .tickKeyGen => .inl ()
    | .tickSign => .inr (.inl ())
    | .tickVerify => .inr (.inr ())
  invFun
    | .inl _ => .tickKeyGen
    | .inr (.inl _) => .tickSign
    | .inr (.inr _) => .tickVerify
  left_inv x := by cases x <;> rfl
  right_inv s := by rcases s with _ | _ | _ <;> rfl

/-- Backdoor queries as a sum with one summand per constructor of `SigBackQ`. -/
def sigBackQEquiv : SigBackQ ≃ Unit ⊕ List Bool ⊕ Unit ⊕ List Bool ⊕ Unit ⊕ Bool where
  toFun
    | .pollKeyGen => .inl ()
    | .deliverKeyGen pk => .inr (.inl pk)
    | .pollSign => .inr (.inr (.inl ()))
    | .deliverSign sig => .inr (.inr (.inr (.inl sig)))
    | .pollVerify => .inr (.inr (.inr (.inr (.inl ()))))
    | .deliverVerify ok => .inr (.inr (.inr (.inr (.inr ok))))
  invFun
    | .inl _ => .pollKeyGen
    | .inr (.inl pk) => .deliverKeyGen pk
    | .inr (.inr (.inl _)) => .pollSign
    | .inr (.inr (.inr (.inl sig))) => .deliverSign sig
    | .inr (.inr (.inr (.inr (.inl _)))) => .pollVerify
    | .inr (.inr (.inr (.inr (.inr ok)))) => .deliverVerify ok
  left_inv x := by cases x <;> rfl
  right_inv s := by rcases s with _ | _ | _ | _ | _ | _ <;> rfl

/-- Backdoor replies as a sum with one summand per constructor of `SigBackR`. -/
def sigBackREquiv :
    SigBackR ≃ Bool ⊕ Option (List Bool) ⊕ Option (List Bool × List Bool × List Bool) ⊕ Unit where
  toFun
    | .keyGenPending pending => .inl pending
    | .signPending msg => .inr (.inl msg)
    | .verifyPending req => .inr (.inr (.inl req))
    | .ack => .inr (.inr (.inr ()))
  invFun
    | .inl pending => .keyGenPending pending
    | .inr (.inl msg) => .signPending msg
    | .inr (.inr (.inl req)) => .verifyPending req
    | .inr (.inr (.inr _)) => .ack
  left_inv x := by cases x <;> rfl
  right_inv s := by rcases s with _ | _ | _ | _ <;> rfl

/-! ### Ports -/

/-- Framed triple encoding of a signature verification request `(pk, msg, sig)`: the public key
`pk` (framed), followed by the message `msg` (framed), followed by the signature `sig` (unframed
tail). -/
abbrev encSigVerifyTriple : (List Bool × List Bool × List Bool) ↪ List Bool :=
  encPair encBits (encPair encBits encBits)

/-- The word port of the party interface of `fsig` and `sigProtocol` for one party: inputs
`SigInput` and outputs `SigOutput`, each encoded as its sum presentation. -/
def sigIOPort : WordPort SigInput SigOutput where
  query := sigInputEquiv.toEmbedding.trans
    (encSum encUnit (encSum encUnit (encSum encBits (encSum encUnit
      (encSum encSigVerifyTriple encUnit)))))
  queryDecoder :=
    (Decoder.sum Decoder.unit (Decoder.sum Decoder.unit (Decoder.sum Decoder.bits
      (Decoder.sum Decoder.unit (Decoder.sum
        (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits Decoder.bits))
        Decoder.unit))))).mapEquiv sigInputEquiv
  reply := sigOutputEquiv.toEmbedding.trans (encSum encBits (encSum encBits encBool))
  replyDecoder :=
    (Decoder.sum Decoder.bits (Decoder.sum Decoder.bits Decoder.bool)).mapEquiv sigOutputEquiv

/-- The word port of the party interface for the signer `0` and the verifier `1`: an input with
the index of its party, and an optional output. -/
abbrev sigPartyPort : WordPort (Fin 2 × SigInput) (Option SigOutput) := WordPort.party sigIOPort

/-- The word port of the network port of `sigProtocol`: the scheduling queries `SigNetQ`, with
the reply `()`. -/
def sigTickPort : WordPort SigNetQ Unit where
  query := sigNetQEquiv.toEmbedding.trans (encSum encUnit (encSum encUnit encUnit))
  queryDecoder :=
    (Decoder.sum Decoder.unit (Decoder.sum Decoder.unit Decoder.unit)).mapEquiv sigNetQEquiv
  reply := encUnit
  replyDecoder := Decoder.unit

/-- The word port of the network port of `sigProtocol` behind static-corruption routing: an input
of a corrupted party or a scheduling query. -/
abbrev sigRealNetPort : WordPort (RoutedNetQ 2 SigInput SigNetQ) (RoutedNetR SigOutput Unit) :=
  WordPort.sum sigPartyPort sigTickPort

/-- The word port of the backdoor of `fsig`: queries `SigBackQ` and replies `SigBackR`, each
encoded as its sum presentation. -/
def sigBackPort : WordPort SigBackQ SigBackR where
  query := sigBackQEquiv.toEmbedding.trans
    (encSum encUnit (encSum encBits (encSum encUnit (encSum encBits (encSum encUnit encBool)))))
  queryDecoder :=
    (Decoder.sum Decoder.unit (Decoder.sum Decoder.bits (Decoder.sum Decoder.unit
      (Decoder.sum Decoder.bits (Decoder.sum Decoder.unit Decoder.bool))))).mapEquiv sigBackQEquiv
  reply := sigBackREquiv.toEmbedding.trans
    (encSum encBool (encSum (encOption encBits)
      (encSum (encOption encSigVerifyTriple) encUnit)))
  replyDecoder :=
    (Decoder.sum Decoder.bool (Decoder.sum (Decoder.option Decoder.bits)
      (Decoder.sum (Decoder.option
        (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits Decoder.bits)))
        Decoder.unit))).mapEquiv sigBackREquiv

/-- The word port of the network port of `fsig` behind static-corruption routing: an input of a
corrupted party or a backdoor query. -/
abbrev sigIdealNetPort :
    WordPort (RoutedNetQ 2 SigInput SigBackQ) (RoutedNetR SigOutput SigBackR) :=
  WordPort.sum sigPartyPort sigBackPort

/-! ### Slot state encoding and decoder -/

/-- The framed tuple encoding of the protocol slots `SigSlots` in declaration order:
`keyGenPending` (Boolean, framed), `pendingSign` (optional bits, framed), `sigOut` (optional bits,
framed), `pendingVerify` (optional triple of bits, framed), and `verifyOut` (optional Boolean). -/
enc_structure encSigSlots : SigSlots where
  keyGenPending : encBool,
  pendingSign : (encOption encBits),
  sigOut : (encOption encBits),
  pendingVerify : (encOption (encPair encBits (encPair encBits encBits))),
  verifyOut : (encOption encBool)

/-- Total decoder for `encSigSlots`, decoding each framed slot component in declaration order. -/
def sigSlotsDecoder : Decoder encSigSlots :=
  (Decoder.bool.pair ((Decoder.option Decoder.bits).pair ((Decoder.option Decoder.bits).pair
    ((Decoder.option (Decoder.bits.pair (Decoder.bits.pair Decoder.bits))).pair
      (Decoder.option Decoder.bool))))).map
    (fun (keyGenPending, pendingSign, sigOut, pendingVerify, verifyOut) =>
      { keyGenPending, pendingSign, sigOut, pendingVerify, verifyOut })
    (fun s => (s.keyGenPending, s.pendingSign, s.sigOut, s.pendingVerify, s.verifyOut))
    (fun _ => rfl) fun _ => rfl

/-- Converting the sum presentation back to `SigInput` is polynomial time against
`sigIOPort.query`. -/
theorem computable_sigInputEquiv_symm :
    ComputableInPolyTime (sigInputEquiv.symm : _ → SigInput)
      (encSum encUnit (encSum encUnit (encSum encBits (encSum encUnit
        (encSum encSigVerifyTriple encUnit)))))
      sigIOPort.query :=
  ComputableInPolyTime.of_eq fun a => by simp [sigIOPort]

/-- Converting the sum presentation back to `SigBackQ` is polynomial time against
`sigBackPort.query`. -/
theorem computable_sigBackQEquiv_symm :
    ComputableInPolyTime (sigBackQEquiv.symm : _ → SigBackQ)
      (encSum encUnit
        (encSum encBits (encSum encUnit (encSum encBits (encSum encUnit encBool)))))
      sigBackPort.query :=
  ComputableInPolyTime.of_eq fun a => by simp [sigBackPort]

/-- Converting `SigBackR` to its sum presentation is polynomial time against
`sigBackPort.reply`. -/
theorem computable_sigBackREquiv :
    ComputableInPolyTime (sigBackREquiv : SigBackR → _) sigBackPort.reply
      (encSum encBool (encSum (encOption encBits)
        (encSum (encOption encSigVerifyTriple) encUnit))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-! ### Backdoor reply extractors and slot transitions -/

/-- The message that a routed backdoor reply reports as waiting for a signature, if any. -/
def signRequest : RoutedNetR SigOutput SigBackR → Option (List Bool)
  | .inr (.signPending msg) => msg
  | _ => none

/-- The verification request that a routed backdoor reply reports as unanswered, if any. -/
def verifyRequest :
    RoutedNetR SigOutput SigBackR → Option (List Bool × List Bool × List Bool)
  | .inr (.verifyPending req) => req
  | _ => none

/-- Extracting a pending signing request from a routed backdoor reply is polynomial time. -/
theorem computable_signRequest :
    ComputableInPolyTime signRequest sigIdealNetPort.reply (encOption encBits) :=
  (ComputableInPolyTime.sumElim
    (ComputableInPolyTime.const (encIn := sigPartyPort.reply) (encOut := encOption encBits) none)
    ((ComputableInPolyTime.sumElim (ComputableInPolyTime.const none)
      (ComputableInPolyTime.sumElim ComputableInPolyTime.id'
        (ComputableInPolyTime.const none))).comp computable_sigBackREquiv)).of_enc_eq
      fun r => by rcases r with _ | (_ | _ | _ | _) <;> rfl

/-- Extracting a pending verification request from a routed backdoor reply is polynomial time. -/
theorem computable_verifyRequest :
    ComputableInPolyTime verifyRequest sigIdealNetPort.reply
      (encOption encSigVerifyTriple) :=
  (ComputableInPolyTime.sumElim
    (ComputableInPolyTime.const (encIn := sigPartyPort.reply)
      (encOut := encOption encSigVerifyTriple) none)
    ((ComputableInPolyTime.sumElim (ComputableInPolyTime.const none)
      (ComputableInPolyTime.sumElim (ComputableInPolyTime.const none)
        (ComputableInPolyTime.sumElim ComputableInPolyTime.id'
          (ComputableInPolyTime.const none)))).comp computable_sigBackREquiv)).of_enc_eq
      fun r => by rcases r with _ | (_ | _ | _ | _) <;> rfl

@[local fun_prop]
private theorem computable_sigOutput_key {α : Type} {encIn : α ↪ List Bool}
    {f : α → List Bool} (hf : ComputableInPolyTime f encIn encBits) :
    ComputableInPolyTime (fun a => SigOutput.key (f a)) encIn sigIOPort.reply :=
  ((ComputableInPolyTime.sumInl encBits (encSum encBits encBool)).comp hf).of_enc_eq
    fun _ => rfl

@[local fun_prop]
private theorem computable_sigOutput_signature {α : Type} {encIn : α ↪ List Bool}
    {f : α → List Bool} (hf : ComputableInPolyTime f encIn encBits) :
    ComputableInPolyTime (fun a => SigOutput.signature (f a)) encIn sigIOPort.reply :=
  ((ComputableInPolyTime.sumInr encBits (encSum encBits encBool)).comp
    ((ComputableInPolyTime.sumInl encBits encBool).comp hf)).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_sigOutput_verified {α : Type} {encIn : α ↪ List Bool}
    {f : α → Bool} (hf : ComputableInPolyTime f encIn encBool) :
    ComputableInPolyTime (fun a => SigOutput.verified (f a)) encIn sigIOPort.reply :=
  ((ComputableInPolyTime.sumInr encBits (encSum encBits encBool)).comp
    ((ComputableInPolyTime.sumInr encBits encBool).comp hf)).of_enc_eq fun _ => rfl

private theorem computable_sigInput_cases {α β : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    (f : α → SigInput → β)
    (h1 : ComputableInPolyTime (fun p : α × Unit => f p.1 .keyGen) (encPair ea encUnit) eb)
    (h2 : ComputableInPolyTime (fun p : α × Unit => f p.1 .pollKey) (encPair ea encUnit) eb)
    (h3 : ComputableInPolyTime (fun p : α × List Bool => f p.1 (.sign p.2))
      (encPair ea encBits) eb)
    (h4 : ComputableInPolyTime (fun p : α × Unit => f p.1 .pollSign) (encPair ea encUnit) eb)
    (h5 : ComputableInPolyTime
      (fun p : α × (List Bool × List Bool × List Bool) => f p.1 (.verify p.2.1 p.2.2.1 p.2.2.2))
      (encPair ea encSigVerifyTriple) eb)
    (h6 : ComputableInPolyTime (fun p : α × Unit => f p.1 .pollVerify) (encPair ea encUnit) eb) :
    ComputableInPolyTime (fun p : α × SigInput => f p.1 p.2) (encPair ea sigIOPort.query) eb := by
  have hsum := ComputableInPolyTime.sumElimSnd
    (left := fun (c : α) (_ : Unit) => f c .keyGen)
    (right := fun (c : α) => Sum.elim (fun _ => f c .pollKey)
      (Sum.elim (fun m => f c (.sign m))
        (Sum.elim (fun _ => f c .pollSign)
          (Sum.elim (fun (r : List Bool × List Bool × List Bool) => f c (.verify r.1 r.2.1 r.2.2))
            fun _ => f c .pollVerify))))
    h1
    (ComputableInPolyTime.sumElimSnd
      (left := fun (c : α) (_ : Unit) => f c .pollKey)
      (right := fun (c : α) => Sum.elim (fun m => f c (.sign m))
        (Sum.elim (fun _ => f c .pollSign)
          (Sum.elim (fun (r : List Bool × List Bool × List Bool) => f c (.verify r.1 r.2.1 r.2.2))
            fun _ => f c .pollVerify)))
      h2
      (ComputableInPolyTime.sumElimSnd
        (left := fun (c : α) (m : List Bool) => f c (.sign m))
        (right := fun (c : α) => Sum.elim (fun _ => f c .pollSign)
          (Sum.elim (fun (r : List Bool × List Bool × List Bool) => f c (.verify r.1 r.2.1 r.2.2))
            fun _ => f c .pollVerify))
        h3
        (ComputableInPolyTime.sumElimSnd
          (left := fun (c : α) (_ : Unit) => f c .pollSign)
          (right := fun (c : α) =>
            Sum.elim (fun (r : List Bool × List Bool × List Bool) => f c (.verify r.1 r.2.1 r.2.2))
              fun _ => f c .pollVerify)
          h4
          (ComputableInPolyTime.sumElimSnd
            (left := fun (c : α) (r : List Bool × List Bool × List Bool) =>
              f c (.verify r.1 r.2.1 r.2.2))
            (right := fun (c : α) (_ : Unit) => f c .pollVerify)
            h5 h6))))
  exact (hsum.comp (ComputableInPolyTime.of_eq fun _ => rfl :
    ComputableInPolyTime (fun p : α × SigInput => (p.1, sigInputEquiv p.2))
      (encPair ea sigIOPort.query)
      (encPair ea (encSum encUnit (encSum encUnit (encSum encBits (encSum encUnit
        (encSum encSigVerifyTriple encUnit)))))))).of_enc_eq
    fun ⟨_, x⟩ => by cases x <;> rfl

/-- The signer's slot transition `SigSlots.onSigner` is polynomial time on `encSigSlots`. -/
theorem computable_sigSlots_onSigner :
    ComputableInPolyTime
      (fun x : (SigSlots × Option (List Bool)) × SigInput => x.1.1.onSigner x.1.2 x.2)
      (encPair (encPair encSigSlots (encOption encBits)) sigIOPort.query)
      (encPair (encOption sigIOPort.reply) encSigSlots) :=
  computable_sigInput_cases (fun (c : SigSlots × Option (List Bool)) x => c.1.onSigner c.2 x)
    (by simp only [SigSlots.onSigner, ← Option.not_isSome]; polytime)
    (by simp only [SigSlots.onSigner]; polytime)
    (by simp only [SigSlots.onSigner, ← Option.not_isSome]; polytime)
    (by simp only [SigSlots.onSigner]; polytime)
    (by simp only [SigSlots.onSigner]; polytime)
    (by simp only [SigSlots.onSigner]; polytime)

/-- The verifier's slot transition `SigSlots.onVerifier` is polynomial time on `encSigSlots`. -/
theorem computable_sigSlots_onVerifier :
    ComputableInPolyTime (fun x : SigSlots × SigInput => x.1.onVerifier x.2)
      (encPair encSigSlots sigIOPort.query) (encPair (encOption sigIOPort.reply) encSigSlots) :=
  computable_sigInput_cases SigSlots.onVerifier
    (by simp only [SigSlots.onVerifier]; polytime)
    (by simp only [SigSlots.onVerifier]; polytime)
    (by simp only [SigSlots.onVerifier]; polytime)
    (by simp only [SigSlots.onVerifier]; polytime)
    (by simp only [SigSlots.onVerifier, ← Option.not_isSome]; polytime)
    (by simp only [SigSlots.onVerifier]; polytime)

end Cslib.Crypto.Protocols.UC
