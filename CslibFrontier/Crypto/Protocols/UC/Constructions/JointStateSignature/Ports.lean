/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Defs
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.Ports

/-!
# Word interfaces of the joint-state signature protocol

The strict polynomial-time predicates of this library's UC development
(`CslibFrontier/Crypto/Protocols/UC/PPT.lean`) and its computational notion of emulation
(`CslibFrontier/Crypto/Protocols/UC/Computational.lean`) speak about machines through binary
presentations of their ports (`Cslib.Crypto.Protocols.UC.WordPort`). This module supplies these
presentations for the joint-state signature protocol `jucSigProtocol m` and for the multi-session
signature functionality `fsig.multiSession (Fin m)` of
`CslibFrontier/Crypto/Protocols/UC/Constructions/JointStateSignature/Defs.lean`, after
[CanettiRabin2003] in the execution model of [Canetti2020].

Nothing that the library already encodes is encoded again. Inputs, outputs and backdoor messages
of a session are those of `fsig` and use `sigIOPort`, `sigBackPort` and `sigIdealNetPort`. A
session index is written as `WordPort.party` writes a party index: in unary, framed, in front of
the message; an arbitrary word decodes to an index modulo the number `m` of sessions, which is why
every port asks for `[NeZero m]`. The scheduling queries of the protocol carry no payload beyond
their indices. All decoders are total.

This is a presentation layer only. It is used by the polynomial-time certificate of the simulator
in `CslibFrontier/Crypto/Protocols/UC/Constructions/JointStateSignature/Certificates.lean`. The
number of sessions is fixed, corruption is static and messages are pulled (#8377); polynomial
time is measured on these word interfaces (#5293).

## Main definitions

* `Cslib.Crypto.Protocols.UC.jucPartyPort`: the party interface of the protocol and of the
  multi-session functionality, for the two parties; `Cslib.Crypto.Protocols.UC.jucIOPort` is the
  interface of one party.
* `Cslib.Crypto.Protocols.UC.jucTickPort`, `Cslib.Crypto.Protocols.UC.jucRealNetPort`: the
  scheduling queries of the protocol, and its network port behind static-corruption routing.
* `Cslib.Crypto.Protocols.UC.jucBackPort`, `Cslib.Crypto.Protocols.UC.jucIdealNetPort`: the
  backdoor of the multi-session functionality, alone and behind static-corruption routing.

## References

* [R. Canetti and T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003], CRYPTO
  2003, LNCS 2729: the multi-session extension of a functionality and signatures with joint state.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 3.2: polynomial time in
  the UC framework. The word model of this library is a construction of its own.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

/-! ### Product and sum presentations -/

/-- An input to a session as the pair of the session and the input. -/
def subSessionInputEquiv (SSID SubIn : Type) : SubSessionInput SSID SubIn ≃ SSID × SubIn where
  toFun x := (x.ssid, x.input)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A backdoor query to the copy of a session as the pair of the session and the query. -/
def subSessionBackdoorEquiv (SSID BackQ : Type) :
    SubSessionBackdoor SSID BackQ ≃ SSID × BackQ where
  toFun x := (x.ssid, x.query)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The scheduling queries of the joint-state protocol as a sum with one summand per constructor
of `JucNetQ`: `key j` is the session `j`, and `submit i j` is the party `i` with the session `j`.
Each session is paired with `()`, the payload of a query that carries none. -/
def jucNetQEquiv (m : ℕ) : JucNetQ m ≃ (Fin m × Unit) ⊕ (Fin 2 × (Fin m × Unit)) where
  toFun
    | .key j => .inl (j, ())
    | .submit i j => .inr (i, j, ())
  invFun
    | .inl (j, _) => .key j
    | .inr (i, j, _) => .submit i j
  left_inv x := by cases x <;> rfl
  right_inv s := by rcases s with ⟨_, _⟩ | ⟨_, _, _⟩ <;> rfl

/-! ### Ports -/

/-- The word port with the single query `()` and the single reply `()`, both the empty word. -/
def jucUnitPort : WordPort Unit Unit where
  query := encUnit
  queryDecoder := Decoder.unit
  reply := encUnit
  replyDecoder := Decoder.unit

/-- The port `input` with every query tagged by one of `m` sessions. The session index is
written as `WordPort.party` writes a party index, in unary and framed, in front of the query, and
an arbitrary word decodes to an index modulo `m`. Replies are those of `input`. -/
def jucSessionPort (m : ℕ) [NeZero m] {Q R : Type} (input : WordPort Q R) :
    WordPort (Fin m × Q) R where
  query := (WordPort.party (n := m) input).query
  queryDecoder := (WordPort.party (n := m) input).queryDecoder
  reply := input.reply
  replyDecoder := input.replyDecoder

/-- The word port of the party interface of `jucSigProtocol m` and of `fsig.multiSession (Fin m)`
for one party: an input of `fsig` tagged by its session (`jucSessionPort` over `sigIOPort`), and
an output of `fsig`. -/
def jucIOPort (m : ℕ) [NeZero m] : WordPort (SubSessionInput (Fin m) SigInput) SigOutput where
  query := (subSessionInputEquiv (Fin m) SigInput).toEmbedding.trans
    (jucSessionPort m sigIOPort).query
  queryDecoder := (jucSessionPort m sigIOPort).queryDecoder.map
    (subSessionInputEquiv (Fin m) SigInput).symm (subSessionInputEquiv (Fin m) SigInput)
    (subSessionInputEquiv (Fin m) SigInput).symm_apply_apply (fun _ => by simp)
  reply := sigIOPort.reply
  replyDecoder := sigIOPort.replyDecoder

/-- The word port of the party interface for the signer `0` and the verifier `1`: an input to a
session with the index of its party, and an optional output. -/
abbrev jucPartyPort (m : ℕ) [NeZero m] :
    WordPort (Fin 2 × SubSessionInput (Fin m) SigInput) (Option SigOutput) :=
  WordPort.party (jucIOPort m)

/-- The word port of the scheduling queries `JucNetQ m` of the joint-state protocol: the sum
presentation `jucNetQEquiv`, with the session of `key j` written by `jucSessionPort` and the party
of `submit i j` written by `WordPort.party` in front of it. The reply is `()`. -/
def jucTickPort (m : ℕ) [NeZero m] : WordPort (JucNetQ m) Unit where
  query := (jucNetQEquiv m).toEmbedding.trans
    (encSum (jucSessionPort m jucUnitPort).query
      (WordPort.party (n := 2) (jucSessionPort m jucUnitPort)).query)
  queryDecoder :=
    (Decoder.sum (jucSessionPort m jucUnitPort).queryDecoder
      (WordPort.party (n := 2) (jucSessionPort m jucUnitPort)).queryDecoder).map
      (jucNetQEquiv m).symm (jucNetQEquiv m) (jucNetQEquiv m).symm_apply_apply (fun _ => by simp)
  reply := encUnit
  replyDecoder := Decoder.unit

/-- The word port of the network port of `jucSigProtocol m` behind static-corruption routing: an
input of a corrupted party to a session, a scheduling query, or a routed network query of the
shared copy of `fsig` (`sigIdealNetPort`). -/
abbrev jucRealNetPort (m : ℕ) [NeZero m] : WordPort (JucRoutedQ m) JucRoutedR :=
  WordPort.sum (jucPartyPort m) (WordPort.sum (jucTickPort m) sigIdealNetPort)

/-- The word port of the backdoor of `fsig.multiSession (Fin m)`: a backdoor query of `fsig`
tagged by the session of the copy that it addresses (`jucSessionPort` over `sigBackPort`), and a
backdoor reply of `fsig`. -/
def jucBackPort (m : ℕ) [NeZero m] : WordPort (SubSessionBackdoor (Fin m) SigBackQ) SigBackR where
  query := (subSessionBackdoorEquiv (Fin m) SigBackQ).toEmbedding.trans
    (jucSessionPort m sigBackPort).query
  queryDecoder := (jucSessionPort m sigBackPort).queryDecoder.map
    (subSessionBackdoorEquiv (Fin m) SigBackQ).symm (subSessionBackdoorEquiv (Fin m) SigBackQ)
    (subSessionBackdoorEquiv (Fin m) SigBackQ).symm_apply_apply (fun _ => by simp)
  reply := sigBackPort.reply
  replyDecoder := sigBackPort.replyDecoder

/-- The word port of the network port of `fsig.multiSession (Fin m)` behind static-corruption
routing: an input of a corrupted party to a session, or a backdoor query to the copy of a
session. -/
abbrev jucIdealNetPort (m : ℕ) [NeZero m] :
    WordPort (JucIdealQ m) (RoutedNetR SigOutput SigBackR) :=
  WordPort.sum (jucPartyPort m) (jucBackPort m)

end Cslib.Crypto.Protocols.UC
