/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel.Ports
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAuthChannel.Defs
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.StateCodec
public import CslibFrontier.Crypto.Protocols.UC.Functionality.Channel.PPT

/-!
# Binary word ports for the authenticated channel over signatures

This module presents the interfaces and the simulator state of the authenticated-channel
construction of `CslibFrontier/Crypto/Protocols/UC/Constructions/UCAuthChannel/Defs.lean` as bit
words, for the uniform strict-PPT word model of `CslibFrontier/Crypto/Protocols/UC/PPT.lean`,
reusing the `fauth` ports (`authPartyPort`, `authBack`, `padRaw`) from
`CslibFrontier/Crypto/Protocols/UC/Functionality/Channel/Ports.lean` and
`CslibFrontier/Crypto/Protocols/UC/Constructions/OTPSecureChannel/Ports.lean`, `encAuthState` /
`authStateDecoder` from `CslibFrontier/Crypto/Protocols/UC/Functionality/Channel/PPT.lean`, the
`fsig` ports (`sigPartyPort`, `sigBackPort`, `sigIdealNetPort`) from
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCSignature/Ports.lean`, and `encSigState` /
`sigStateDecoder` from
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCSignature/StateCodec.lean`:

* word ports (`WordPort`) with total decoders for the wire of `authChannelProtocol`, for its
  network port, and for the composed protocol-over-`fsig` network interface
  (`authChannelRealNetPort`, alongside `padRaw` for `fauth`);
* an encoding of the protocol state `AuthChanState` with a total decoder, and the encoding of the
  state of the simulator `authChannelSim`, which is a copy of the protocol state together with a
  copy of the state of `fsig`.

## Model boundary

Two fixed parties, static corruption, pull-based interfaces and one message. The encodings are
library infrastructure for the uniform strict-PPT word model; no equivalence with the interactive
Turing machine formulation of [Canetti2020] is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AuthWireQ.equivSum`, `Cslib.Crypto.Protocols.UC.encWirePair`:
  right-nested sum equivalence for `AuthWireQ` and pair encoding `(msg, sig)` on the wire.
* `Cslib.Crypto.Protocols.UC.authWirePort`, `Cslib.Crypto.Protocols.UC.authChanRawPort`,
  `Cslib.Crypto.Protocols.UC.authChanSubPort`: the wire, protocol network port, and composed
  subroutine network port.
* `Cslib.Crypto.Protocols.UC.authChannelRealNetPort`: the network port of `authChannelProtocol`
  over `fsig` behind static-corruption routing (`fauth` itself uses `padRaw`).
* `Cslib.Crypto.Protocols.UC.encAuthChanState`, `Cslib.Crypto.Protocols.UC.authChanStateDecoder`,
  `Cslib.Crypto.Protocols.UC.encAuthChanSimState`,
  `Cslib.Crypto.Protocols.UC.authChanSimStateDecoder`: the encodings of the protocol state and of
  the simulator state, with their total decoders.

## Main results

* `Cslib.Crypto.Protocols.UC.length_encAuthChanState`: the length of the encoded protocol state
  in terms of its components.

## References

* [R. Canetti, *Universally Composable Signature, Certification, and Authentication*][Canetti2004]
  (Cryptology ePrint Archive, Report 2003/239; August 15, 2004 revision; section locator not
  verified): the authentication protocol over signatures and registration. The construction encoded
  here is an adaptation to the pull model of this library, not a transcription.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: polynomial time in the UC
  framework. The word model of this library is a construction of its own.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

/-! ### Ports -/

/-- Wire queries as a right-nested sum with one summand per constructor of `AuthWireQ`:
`read`, `deliver msg sig`, `tickSender`, and `tickReceiver`. -/
@[expose] port_equiv AuthWireQ.equivSum :
    AuthWireQ ≃ Unit ⊕ (List Bool × List Bool) ⊕ Unit ⊕ Unit where
  | .read <=> .inl ()
  | .deliver msg sig <=> .inr (.inl (msg, sig))
  | .tickSender <=> .inr (.inr (.inl ()))
  | .tickReceiver <=> .inr (.inr (.inr ()))

/-- Encoding of a pair `(msg, sig)` on the wire: the message `msg` (framed), followed by the
signature `sig` (unframed tail). -/
abbrev encWirePair : (List Bool × List Bool) ↪ List Bool := encProd encBits encBits

/-- The word port of the wire of `authChannelProtocol`. A query is encoded as its sum
presentation `AuthWireQ.equivSum`, with one tag bit per level of the sum: `read` is `[false]`,
`deliver msg sig` is `[true, false]` followed by the pair encoded by `encWirePair`, `tickSender`
is `[true, true, false]`, and `tickReceiver` is `[true, true, true]`. A reply is the optional
pair on the wire: the empty word, or a `true` bit followed by the pair. -/
@[expose] def authWirePort : WordPort AuthWireQ (Option (List Bool × List Bool)) :=
  .ofDecoder
    ((Decoder.sum Decoder.unit (Decoder.sum (Decoder.bits.pair Decoder.bits)
      (Decoder.sum Decoder.unit Decoder.unit))).mapEquiv AuthWireQ.equivSum)
    (Decoder.option (Decoder.bits.pair Decoder.bits))

/-- The word port of the network port of `authChannelProtocol`: a `false` tag bit followed by a
routed query of the embedded key-registration channel `fauth D.key` (`padRaw`), or a `true` tag
bit followed by a wire query of `authWirePort`. Replies carry the same tags. -/
abbrev authChanRawPort : WordPort AuthChanNetQ AuthChanNetR :=
  WordPort.sum padRaw authWirePort

/-- The word port of the queries that reach the protocol or `fsig` in a network activation of the
composed protocol: a `false` tag bit followed by a query of `authChanRawPort`, or a `true` tag
bit followed by a routed query of `fsig` encoded by `sigIdealNetPort`. -/
abbrev authChanSubPort :
    WordPort (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ)
      (AuthChanNetR ⊕ RoutedNetR SigOutput SigBackR) :=
  WordPort.sum authChanRawPort sigIdealNetPort

/-- The word port of the network interface of `compose (authChannelProtocol D) fsig.toProtocol`
behind static-corruption routing, which is the interface the simulator `authChannelSim` exports:
a `false` tag bit followed by an input for a corrupted party encoded by `authPartyPort`, or a
`true` tag bit followed by a query of `authChanSubPort`. -/
abbrev authChannelRealNetPort : WordPort AuthChanRealQ AuthChanRealR :=
  Computational.outerNetPort authPartyPort authChanRawPort sigPartyPort sigBackPort

/-! ### The states as words -/

/-- The framed tuple encoding and total decoder of the protocol state `AuthChanState`, in
declaration order: `reg` (encoded by `encAuthState`, framed; its security parameter is the only
number in the word, in unary), `pending` (optional bits, framed), `keyed` (one bit, framed),
`wire` (the optional pair encoded by `encWirePair`, framed), `candidate` (optional bits, framed),
and `latched` (optional bits; it is the last component and is not framed). -/
dec_structure encAuthChanState authChanStateDecoder : AuthChanState where
  reg : authStateDecoder,
  pending : (Decoder.option Decoder.bits),
  keyed : Decoder.bool,
  wire : (Decoder.option (Decoder.bits.pair Decoder.bits)),
  candidate : (Decoder.option Decoder.bits),
  latched : (Decoder.option Decoder.bits)

/-- The encoding of the state `AuthChanSimState` of the simulator `authChannelSim`: its copy of
the protocol state encoded by `encAuthChanState` (framed), followed by its copy of the state of
`fsig` encoded by `encSigState` (unframed tail). -/
abbrev encAuthChanSimState : AuthChanSimState ↪ List Bool :=
  encProd encAuthChanState encSigState

/-- Total decoder for `encAuthChanSimState`: `authChanStateDecoder` on the framed first component
and `sigStateDecoder` on the tail. -/
@[expose] def authChanSimStateDecoder : Decoder encAuthChanSimState :=
  authChanStateDecoder.pair sigStateDecoder

/-- The length of the encoded protocol state in terms of its components: the four framed
components of variable length count twice, the frames and the framed bit `keyed` add seven, and
the last component counts once. -/
theorem length_encAuthChanState (s : AuthChanState) :
    (encAuthChanState s).length = 2 * (encAuthState s.reg).length +
      2 * (encSilentOption encBits s.pending).length +
      2 * (encSilentOption encWirePair s.wire).length +
      2 * (encSilentOption encBits s.candidate).length +
      (encSilentOption encBits s.latched).length + 7 := by
  simp only [encAuthChanState_apply, encAuthChanStateFields, length_encProd, encBool_apply,
    List.length_singleton, encWirePair]
  omega

end Cslib.Crypto.Protocols.UC
