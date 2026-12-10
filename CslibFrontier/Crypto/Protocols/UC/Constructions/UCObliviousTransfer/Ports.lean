/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.Protocol
public import CslibFrontier.Crypto.Protocols.UC.PortCodec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Certified word ports for PVW08 dual-mode DDH 1-out-of-2 OT in the CRS-hybrid model

Defines total polynomial-time binary `WordPort` presentations for `fot Bool` (`fotBoolPartyPort`,
`fotBoolBackPort`, `fotBoolIdealNetPort`) and for the real `fcrs`-hybrid protocol `pvwOTProtocol`
(`pvwOTRawNetPort`, `pvwOTRealNetPort`), together with `enc_structure` wire codecs, reply-size
bounds (`PVWOTReplyFits`, `length_pvwOTRealNetPort_reply_le`), and polynomial-time certificates
for all word-level PVW08 dual-mode operations (#8377, #5293).

## Model boundary

Every definition here belongs to this library's static-corruption, pull-based, uniform strict-PPT
word model (`CslibFrontier/Crypto/Protocols/UC/PPT.lean`); no equivalence with ITM UC
[Canetti2020] is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.encPVWCRS`, `Cslib.Crypto.Protocols.UC.pvwCRSDecoder`,
  `Cslib.Crypto.Protocols.UC.encPVWRecvMsg`, `Cslib.Crypto.Protocols.UC.pvwRecvMsgDecoder`,
  `Cslib.Crypto.Protocols.UC.encPVWCiphertext`, `Cslib.Crypto.Protocols.UC.pvwCiphertextDecoder`,
  `Cslib.Crypto.Protocols.UC.encPVWSendMsg`, `Cslib.Crypto.Protocols.UC.pvwSendMsgDecoder`,
  `Cslib.Crypto.Protocols.UC.encOTBoolMsgs`, `Cslib.Crypto.Protocols.UC.otBoolMsgsDecoder`,
  `Cslib.Crypto.Protocols.UC.encOTStatus`, `Cslib.Crypto.Protocols.UC.otStatusDecoder`.
* `Cslib.Crypto.Protocols.UC.fotBoolPartyPort`, `Cslib.Crypto.Protocols.UC.fotBoolBackPort`,
  `Cslib.Crypto.Protocols.UC.fotBoolIdealNetPort`, `Cslib.Crypto.Protocols.UC.pvwOTRawNetPort`,
  `Cslib.Crypto.Protocols.UC.pvwOTRealNetPort`.
* `Cslib.Crypto.Protocols.UC.pvwOTNetQElim`, `Cslib.Crypto.Protocols.UC.pvwOTNetQPK`,
  `Cslib.Crypto.Protocols.UC.pvwOTNetQCT`: shared query eliminator and payload extractors for
  `RoutedNetQ 2 (OTInput Bool) PVWFullNetQ`.
* `Cslib.Crypto.Protocols.UC.PVWOTReplyFits`.

## Main results

* `Cslib.Crypto.Protocols.UC.length_fotBoolPartyPort_reply_le`,
  `Cslib.Crypto.Protocols.UC.length_pvwOTRealNetPort_reply_le`: encoded reply-length bounds.
* `Cslib.Crypto.Protocols.UC.computableInPolyTime_pvwOTRawNetPort_query_elim`,
  `Cslib.Crypto.Protocols.UC.computableInPolyTime_pvwOTRealNetPort_query_elim`,
  `Cslib.Crypto.Protocols.UC.computableInPolyTime_pvwOTNetQElim`: polynomial-time query case
  analysis.
* `Cslib.Crypto.Protocols.UC.computableInPolyTime_pvwEncryptPair`,
  `Cslib.Crypto.Protocols.UC.computableInPolyTime_pvwDecrypt`,
  `Cslib.Crypto.Protocols.UC.computableInPolyTime_pvwExtractChoice`: polynomial-time certificates
  for the dual-mode word primitives.

## References

* [C. Peikert, V. Vaikuntanathan, B. Waters, *A Framework for Efficient and Composable Oblivious
  Transfer*][PeikertVaikuntanathanWaters2008]: Sections 3–5.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC framework context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Turing.MultiTapeTM

/-! ### Encodings and total decoders of the wire records -/

/-- Binary encoding and total polynomial-time decoder for a `PVWCRS` triple `(h, u, v)` via
`encProd encBits (encProd encBits encBits)`. -/
dec_structure encPVWCRS pvwCRSDecoder : PVWCRS where
  h : Decoder.bits, u : Decoder.bits, v : Decoder.bits

/-- Binary encoding and total polynomial-time decoder for a `PVWRecvMsg` pair `(a, b)` via
`encProd encBits encBits`. -/
dec_structure encPVWRecvMsg pvwRecvMsgDecoder : PVWRecvMsg where
  a : Decoder.bits, b : Decoder.bits

/-- Binary encoding and total polynomial-time decoder for a `PVWCiphertext` pair `(c, d)` via
`encProd encBits encBits`. -/
dec_structure encPVWCiphertext pvwCiphertextDecoder : PVWCiphertext where
  c : Decoder.bits, d : Decoder.bits

/-- Binary encoding and total polynomial-time decoder for a `PVWSendMsg` pair `(ct₀, ct₁)` via
`encProd encPVWCiphertext encPVWCiphertext`. -/
dec_structure encPVWSendMsg pvwSendMsgDecoder : PVWSendMsg where
  ct₀ : pvwCiphertextDecoder, ct₁ : pvwCiphertextDecoder

/-- Binary encoding and total polynomial-time decoder for `OTMessages Bool` as `(m₀, m₁)` via
`encProd encBool encBool`. -/
dec_structure encOTBoolMsgs otBoolMsgsDecoder : OTMessages Bool where
  m₀ : Decoder.bool, m₁ : Decoder.bool

/-- Binary encoding and total polynomial-time decoder for `OTStatus` as four framed/unframed
bits. -/
dec_structure encOTStatus otStatusDecoder : OTStatus where
  senderReady : Decoder.bool, receiverReady : Decoder.bool,
  delivered : Decoder.bool, aborted : Decoder.bool

/-! ### Finiteness witnesses for `fot Bool` port types -/

/-- Equivalence between `OTInput Bool` and the binary-encoded sum
`OTMessages Bool ⊕ Option Bool`. -/
@[expose] port_equiv otInputBoolEquiv : OTInput Bool ≃ OTMessages Bool ⊕ Option Bool where
  | .send msgs <=> .inl msgs
  | .choose b <=> .inr (some b)
  | .query <=> .inr none

/-- Equivalence between `OTOutput Bool` and `Option Bool`
(`delivered b ↦ some b`, `aborted ↦ none`). -/
@[expose] port_equiv otOutputBoolEquiv : OTOutput Bool ≃ Option Bool where
  | .delivered b <=> some b
  | .aborted <=> none

/-- Equivalence between `OTBackdoor` and `Option Bool` (`query ↦ none`, `deliver ↦ some false`,
`abort ↦ some true`). -/
@[expose] port_equiv otBackdoorEquiv : OTBackdoor ≃ Option Bool where
  | .query <=> none
  | .deliver <=> some false
  | .abort <=> some true

/-- Equivalence between `OTBackdoorReply` and `Option OTStatus` (`ack ↦ none`,
`status st ↦ some st`). -/
@[expose] port_equiv otBackdoorReplyEquiv : OTBackdoorReply ≃ Option OTStatus where
  | .ack <=> none
  | .status st <=> some st

private theorem finite_otMessagesBool : Finite (OTMessages Bool) :=
  Finite.of_equiv (Bool × Bool)
    { toFun := fun p => ⟨p.1, p.2⟩, invFun := fun m => (m.m₀, m.m₁),
      left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun ⟨_, _⟩ => rfl }

theorem finite_otInputBool : Finite (OTInput Bool) := by
  have := finite_otMessagesBool
  exact Finite.of_equiv _ otInputBoolEquiv.symm

theorem finite_otOutputBool : Finite (OTOutput Bool) :=
  Finite.of_equiv _ otOutputBoolEquiv.symm

private theorem finite_otStatus : Finite OTStatus :=
  Finite.of_equiv (Bool × Bool × Bool × Bool)
    { toFun := fun (a, b, c, d) => ⟨a, b, c, d⟩,
      invFun := fun s => (s.senderReady, s.receiverReady, s.delivered, s.aborted),
      left_inv := fun ⟨_, _, _, _⟩ => rfl, right_inv := fun ⟨_, _, _, _⟩ => rfl }

theorem finite_otBackdoorReply : Finite OTBackdoorReply := by
  have := finite_otStatus
  exact Finite.of_equiv _ otBackdoorReplyEquiv.symm

/-! ### Certified binary word ports for `fot Bool` and `pvwOTProtocol` -/

/-- Certified binary word presentation of the two-party `fot Bool` party port. Built with
`WordPort.party` over `otInputBoolEquiv` (`send msgs ↦ false :: encOTBoolMsgs msgs`,
`choose b ↦ [true, true, b]`, `query ↦ [true]`) and `otOutputBoolEquiv` (`aborted ↦ []`,
`delivered b ↦ [true, b]`). -/
@[expose] def fotBoolPartyPort : WordPort (Fin 2 × OTInput Bool) (Option (OTOutput Bool)) :=
  WordPort.party
    (WordPort.ofEquiv otInputBoolEquiv (Decoder.sum otBoolMsgsDecoder (Decoder.option Decoder.bool))
      otOutputBoolEquiv (Decoder.option Decoder.bool))

/-- Certified binary word presentation of the pull-based `fot Bool` backdoor port: requests
`query ↦ []`, `deliver ↦ [true, false]`, `abort ↦ [true, true]`, and replies `ack ↦ []`,
`status st ↦ true :: encOTStatus st`. -/
@[expose] def fotBoolBackPort : WordPort OTBackdoor OTBackdoorReply :=
  WordPort.ofEquiv otBackdoorEquiv (Decoder.option Decoder.bool)
    otBackdoorReplyEquiv (Decoder.option otStatusDecoder)

/-- Certified routed ideal network word port for `fot Bool` behind static two-party corruption
routing, formed as `WordPort.sum fotBoolPartyPort fotBoolBackPort`. -/
@[expose] def fotBoolIdealNetPort :
    WordPort (RoutedNetQ 2 (OTInput Bool) OTBackdoor)
      (RoutedNetR (OTOutput Bool) OTBackdoorReply) :=
  WordPort.sum fotBoolPartyPort fotBoolBackPort

/-- Equivalence between `PVWNetQ` and `Option Bool ⊕ (PVWRecvMsg ⊕ PVWSendMsg)` used to build the
binary word encoding of unrouted PVW OT network queries. -/
@[expose] port_equiv pvwNetQEquiv : PVWNetQ ≃ Option Bool ⊕ (PVWRecvMsg ⊕ PVWSendMsg) where
  | .readPK <=> .inl none
  | .readCT <=> .inl (some false)
  | .abort <=> .inl (some true)
  | .deliverPK pk <=> .inr (.inl pk)
  | .deliverCT ct <=> .inr (.inr ct)

/-- Equivalence between `PVWNetR` and `Option (Option PVWRecvMsg ⊕ Option PVWSendMsg)` used to build
the binary word encoding of unrouted PVW OT network replies. -/
@[expose] port_equiv pvwNetREquiv : PVWNetR ≃ Option (Option PVWRecvMsg ⊕ Option PVWSendMsg) where
  | .ack <=> none
  | .pk msg <=> some (.inl msg)
  | .ct msg <=> some (.inr msg)

/-- Certified unrouted OT-channel word port of `pvwOTHybrid`. Requests are encoded via
`encSum (encSilentOption encBool) (encSum encPVWRecvMsg encPVWSendMsg)` and replies via
`encSilentOption (encSum (encSilentOption encPVWRecvMsg) (encSilentOption encPVWSendMsg))`. -/
@[expose] def pvwOTRawNetPort : WordPort PVWNetQ PVWNetR :=
  WordPort.ofEquiv pvwNetQEquiv
    (Decoder.sum (Decoder.option Decoder.bool) (Decoder.sum pvwRecvMsgDecoder pvwSendMsgDecoder))
    pvwNetREquiv
    (Decoder.option (Decoder.sum (Decoder.option pvwRecvMsgDecoder)
      (Decoder.option pvwSendMsgDecoder)))

/-- Certified routed real network word port of `pvwOTProtocol` in the nested `WordPort.sum` layout
of `Computational.outerNetPort`. -/
@[expose] def pvwOTRealNetPort :
    WordPort (RoutedNetQ 2 (OTInput Bool) PVWFullNetQ)
      (RoutedNetR (OTOutput Bool) PVWFullNetR) :=
  WordPort.sum fotBoolPartyPort (WordPort.sum pvwOTRawNetPort
    (WordPort.sum (crsPartyPort 2 pvwCRSDecoder) (crsBackPort pvwCRSDecoder)))

/-! ### Port encoding equations and polynomial-time case analysis -/

private theorem pvwOTRawNetPort_reply (r : PVWNetR) :
    pvwOTRawNetPort.reply r =
      encSilentOption (encSum (encSilentOption encPVWRecvMsg) (encSilentOption encPVWSendMsg))
        (pvwNetREquiv r) :=
  rfl

private theorem pvwOTRealNetPort_reply (r : RoutedNetR (OTOutput Bool) PVWFullNetR) :
    pvwOTRealNetPort.reply r =
      encSum fotBoolPartyPort.reply (encSum pvwOTRawNetPort.reply
        (encSum (encSilentOption encPVWCRS) encPVWCRS)) r :=
  rfl

/-- A case analysis on a request of the OT channel is computable in polynomial time on
`pvwOTRawNetPort.query` once its payload branches are. -/
theorem computableInPolyTime_pvwOTRawNetPort_query_elim {β : Type} {out : β ↪ List Bool}
    (onReadPK onReadCT onAbort : β) {onPK : PVWRecvMsg → β} {onCT : PVWSendMsg → β}
    (hpk : ComputableInPolyTime onPK encPVWRecvMsg out)
    (hct : ComputableInPolyTime onCT encPVWSendMsg out) :
    ComputableInPolyTime
      (fun q : PVWNetQ => match q with
        | .readPK => onReadPK
        | .deliverPK pk => onPK pk
        | .readCT => onReadCT
        | .deliverCT ct => onCT ct
        | .abort => onAbort)
      pvwOTRawNetPort.query out := by
  have hflag : ComputableInPolyTime
      (fun o : Option Bool => match o with
        | none => onReadPK
        | some false => onReadCT
        | some true => onAbort) (encSilentOption encBool) out :=
    ComputableInPolyTime.of_finite _
  refine ((ComputableInPolyTime.sumElim hflag
      (ComputableInPolyTime.sumElim hpk hct)).comp
    (ComputableInPolyTime.of_eq (f := pvwNetQEquiv)
      (fun q => by cases q <;> rfl))).of_enc_eq fun q => by
    cases q <;> rfl

/-- A case analysis on a request of the routed real network port, by its four routes, is computable
in polynomial time on `pvwOTRealNetPort.query` once its four branches are. -/
theorem computableInPolyTime_pvwOTRealNetPort_query_elim {β : Type} {out : β ↪ List Bool}
    {onParty : Fin 2 × OTInput Bool → β} {onRaw : PVWNetQ → β}
    {onCrsParty : Fin 2 × Unit → β} {onCrsBack : Unit → β}
    (hparty : ComputableInPolyTime onParty fotBoolPartyPort.query out)
    (hraw : ComputableInPolyTime onRaw pvwOTRawNetPort.query out)
    (hcrsParty : ComputableInPolyTime onCrsParty (encProd (encFinEnum (Fin 2)) encUnit) out)
    (hcrsBack : ComputableInPolyTime onCrsBack encUnit out) :
    ComputableInPolyTime (Sum.elim onParty (Sum.elim onRaw (Sum.elim onCrsParty onCrsBack)))
      pvwOTRealNetPort.query out :=
  ComputableInPolyTime.sumElim hparty
    (ComputableInPolyTime.sumElim hraw (ComputableInPolyTime.sumElim hcrsParty hcrsBack))

/-- Shared case eliminator on a routed real network query `RoutedNetQ 2 (OTInput Bool) PVWFullNetQ`.
-/
@[expose] def pvwOTNetQElim {β : Type} (party rdPK rdCT ab : β) (fpk : PVWRecvMsg → β)
    (fct : PVWSendMsg → β) (crsP : Fin 2 → β) (crsB : β) :
    RoutedNetQ 2 (OTInput Bool) PVWFullNetQ → β :=
  Sum.elim (fun _ => party) (Sum.elim (fun q => match q with
    | .readPK => rdPK
    | .deliverPK pk => fpk pk
    | .readCT => rdCT
    | .deliverCT ct => fct ct
    | .abort => ab)
    (Sum.elim (fun p => crsP p.1) (fun _ => crsB)))

/-- A case eliminator built with `pvwOTNetQElim` is computable in polynomial time on
`pvwOTRealNetPort.query` once the receiver-key and ciphertext payload maps are. -/
theorem computableInPolyTime_pvwOTNetQElim {β : Type} {encOut : β ↪ List Bool}
    (party rdPK rdCT ab : β) {fpk : PVWRecvMsg → β} {fct : PVWSendMsg → β}
    (crsP : Fin 2 → β) (crsB : β)
    (hpk : ComputableInPolyTime fpk encPVWRecvMsg encOut)
    (hct : ComputableInPolyTime fct encPVWSendMsg encOut) :
    ComputableInPolyTime (pvwOTNetQElim party rdPK rdCT ab fpk fct crsP crsB)
      pvwOTRealNetPort.query encOut :=
  computableInPolyTime_pvwOTRealNetPort_query_elim (.const party)
    (computableInPolyTime_pvwOTRawNetPort_query_elim rdPK rdCT ab hpk hct)
    (.of_finite fun p : Fin 2 × Unit => crsP p.1) (.const crsB)

/-- Extract the `PVWRecvMsg` payload of a `.deliverPK` query (or `{ a := [], b := [] }` on all
other routed queries). -/
@[expose] def pvwOTNetQPK : RoutedNetQ 2 (OTInput Bool) PVWFullNetQ → PVWRecvMsg :=
  let d : PVWRecvMsg := { a := [], b := [] }
  pvwOTNetQElim d d d d id (fun _ => d) (fun _ => d) d

/-- Extract the `PVWSendMsg` payload of a `.deliverCT` query (or `{ ct₀ := ⟨[], []⟩,
ct₁ := ⟨[], []⟩ }` on all other routed queries). -/
@[expose] def pvwOTNetQCT : RoutedNetQ 2 (OTInput Bool) PVWFullNetQ → PVWSendMsg :=
  let d : PVWSendMsg := { ct₀ := ⟨[], []⟩, ct₁ := ⟨[], []⟩ }
  pvwOTNetQElim d d d d (fun _ => d) id (fun _ => d) d

/-- `pvwOTNetQPK` composed with any polynomial-time routed-query map is computable in polynomial
time. -/
@[fun_prop] theorem computableInPolyTime_pvwOTNetQPK {α : Type} {enc : α ↪ List Bool}
    {q : α → RoutedNetQ 2 (OTInput Bool) PVWFullNetQ}
    (hq : ComputableInPolyTime q enc pvwOTRealNetPort.query) :
    ComputableInPolyTime (fun a => pvwOTNetQPK (q a)) enc encPVWRecvMsg :=
  let d : PVWRecvMsg := { a := [], b := [] }
  (computableInPolyTime_pvwOTNetQElim d d d d (fun _ => d) d .id' (.const d)).comp hq

/-- `pvwOTNetQCT` composed with any polynomial-time routed-query map is computable in polynomial
time. -/
@[fun_prop] theorem computableInPolyTime_pvwOTNetQCT {α : Type} {enc : α ↪ List Bool}
    {q : α → RoutedNetQ 2 (OTInput Bool) PVWFullNetQ}
    (hq : ComputableInPolyTime q enc pvwOTRealNetPort.query) :
    ComputableInPolyTime (fun a => pvwOTNetQCT (q a)) enc encPVWSendMsg :=
  let d : PVWSendMsg := { ct₀ := ⟨[], []⟩, ct₁ := ⟨[], []⟩ }
  (computableInPolyTime_pvwOTNetQElim d d d d (fun _ => d) d (.const d) .id').comp hq

/-- Wrapping a computed optional receiver key as `PVWNetR.pk` is computable in polynomial time
into `pvwOTRawNetPort.reply`. -/
@[fun_prop] theorem computableInPolyTime_pvwNetR_pk {α : Type}
    {enc : α ↪ List Bool} {pk : α → Option PVWRecvMsg}
    (hpk : ComputableInPolyTime pk enc (encSilentOption encPVWRecvMsg)) :
    ComputableInPolyTime (fun a => (PVWNetR.pk (pk a) : PVWNetR)) enc pvwOTRawNetPort.reply :=
  ((ComputableInPolyTime.optionSome _).comp
    ((ComputableInPolyTime.sumInl _ (encSilentOption encPVWSendMsg)).comp hpk)).of_enc_eq
      fun _ => rfl

/-- Wrapping a computed optional ciphertext pair as `PVWNetR.ct` is computable in polynomial time
into `pvwOTRawNetPort.reply`. -/
@[fun_prop] theorem computableInPolyTime_pvwNetR_ct {α : Type}
    {enc : α ↪ List Bool} {ct : α → Option PVWSendMsg}
    (hct : ComputableInPolyTime ct enc (encSilentOption encPVWSendMsg)) :
    ComputableInPolyTime (fun a => (PVWNetR.ct (ct a) : PVWNetR)) enc pvwOTRawNetPort.reply :=
  ((ComputableInPolyTime.optionSome _).comp
    ((ComputableInPolyTime.sumInr (encSilentOption encPVWRecvMsg) _).comp hct)).of_enc_eq
      fun _ => rfl

/-! ### Lengths of encoded records and replies -/

/-- Every encoded reply of `fotBoolPartyPort` has at most `3` bits. -/
theorem length_fotBoolPartyPort_reply_le (r : Option (OTOutput Bool)) :
    (fotBoolPartyPort.reply r).length ≤ 3 := by
  rcases r with _ | ((_ | _) | _) <;> decide

/-- The encoded length of a `PVWCRS` in terms of its three words. -/
theorem length_encPVWCRS (t : PVWCRS) :
    (encPVWCRS t).length = 2 * t.h.length + 2 * t.u.length + t.v.length + 2 := by
  simp only [encPVWCRS_apply, encPVWCRSFields, length_encProd, encBits_apply]
  omega

/-- The encoded length of a `PVWRecvMsg` in terms of its two words. -/
theorem length_encPVWRecvMsg (pk : PVWRecvMsg) :
    (encPVWRecvMsg pk).length = 2 * pk.a.length + pk.b.length + 1 := by
  simp only [encPVWRecvMsg_apply, encPVWRecvMsgFields, length_encProd, encBits_apply]
  omega

/-- The encoded length of a `PVWCiphertext` in terms of its two words. -/
private theorem length_encPVWCiphertext (ct : PVWCiphertext) :
    (encPVWCiphertext ct).length = 2 * ct.c.length + ct.d.length + 1 := by
  simp only [encPVWCiphertext_apply, encPVWCiphertextFields, length_encProd, encBits_apply]
  omega

/-- The encoded length of a `PVWSendMsg` in terms of its four words. -/
theorem length_encPVWSendMsg (s : PVWSendMsg) :
    (encPVWSendMsg s).length =
      4 * s.ct₀.c.length + 2 * s.ct₀.d.length + 2 * s.ct₁.c.length + s.ct₁.d.length + 4 := by
  simp only [encPVWSendMsg_apply, encPVWSendMsgFields, length_encProd, length_encPVWCiphertext]
  omega

/-- Size predicate on a reply of `pvwOTRealNetPort`: every group-element word that the reply
carries (in a receiver key, ciphertext pair, or CRS triple) has length at most `B`. -/
@[expose] def PVWOTReplyFits (B : ℕ) : RoutedNetR (OTOutput Bool) PVWFullNetR → Prop
  | .inr (.inl (.pk (some msg))) => msg.a.length ≤ B ∧ msg.b.length ≤ B
  | .inr (.inl (.ct (some msg))) =>
    msg.ct₀.c.length ≤ B ∧ msg.ct₀.d.length ≤ B ∧ msg.ct₁.c.length ≤ B ∧ msg.ct₁.d.length ≤ B
  | .inr (.inr (.inl (some crs))) | .inr (.inr (.inr crs)) =>
    crs.h.length ≤ B ∧ crs.u.length ≤ B ∧ crs.v.length ≤ B
  | _ => True

/-- A reply of `pvwOTRealNetPort` satisfying `PVWOTReplyFits B` is encoded in at most `9 * B + 12`
bits. -/
theorem length_pvwOTRealNetPort_reply_le {B : ℕ}
    {r : RoutedNetR (OTOutput Bool) PVWFullNetR} (h : PVWOTReplyFits B r) :
    (pvwOTRealNetPort.reply r).length ≤ 9 * B + 12 := by
  rcases r with r | ((_ | pk) | (_ | ct) | _) | (_ | crs) | crs
  · have := length_fotBoolPartyPort_reply_le r
    simp only [pvwOTRealNetPort_reply, encSum_inl, List.length_cons]
    omega
  all_goals
    simp only [PVWOTReplyFits] at h
    simp only [pvwOTRealNetPort_reply, pvwOTRawNetPort_reply, pvwNetREquiv, Equiv.coe_fn_mk,
      encSum_inl, encSum_inr, encSilentOption_some, encSilentOption_none, List.length_cons,
      List.length_nil, length_encPVWCRS, length_encPVWRecvMsg, length_encPVWSendMsg]
    omega

/-! ### Sizes of clamped records and group operations -/

theorem length_pvwClampCRS_le (bound : ℕ) (crs : PVWCRS) :
    (pvwClampCRS bound crs).h.length ≤ bound ∧ (pvwClampCRS bound crs).u.length ≤ bound ∧
      (pvwClampCRS bound crs).v.length ≤ bound :=
  ⟨length_clampWord_le _ _, length_clampWord_le _ _, length_clampWord_le _ _⟩

theorem length_pvwClampRecvMsg_le (bound : ℕ) (pk : PVWRecvMsg) :
    (pvwClampRecvMsg bound pk).a.length ≤ bound ∧ (pvwClampRecvMsg bound pk).b.length ≤ bound :=
  ⟨length_clampWord_le _ _, length_clampWord_le _ _⟩

theorem length_pvwClampSendMsg_le (bound : ℕ) (ct : PVWSendMsg) :
    (pvwClampSendMsg bound ct).ct₀.c.length ≤ bound ∧
      (pvwClampSendMsg bound ct).ct₀.d.length ≤ bound ∧
      (pvwClampSendMsg bound ct).ct₁.c.length ≤ bound ∧
      (pvwClampSendMsg bound ct).ct₁.d.length ≤ bound :=
  ⟨length_clampWord_le _ _, length_clampWord_le _ _,
    length_clampWord_le _ _, length_clampWord_le _ _⟩

/-! ### Polynomial-time certificates for clamping and dual-mode primitives -/

@[fun_prop] theorem computableInPolyTime_pvwClampCRS {α : Type} {enc : α ↪ List Bool}
    {bound : α → ℕ} {crs : α → PVWCRS} (hb : ComputableInPolyTime bound enc encUnary)
    (hcrs : ComputableInPolyTime crs enc encPVWCRS) :
    ComputableInPolyTime (fun a => pvwClampCRS (bound a) (crs a)) enc encPVWCRS :=
  encPVWCRS_mk_polyTime (computableInPolyTime_clampWord hb (encPVWCRS_h_polyTime hcrs))
    (computableInPolyTime_clampWord hb (encPVWCRS_u_polyTime hcrs))
    (computableInPolyTime_clampWord hb (encPVWCRS_v_polyTime hcrs))

@[fun_prop] theorem computableInPolyTime_pvwClampRecvMsg {α : Type} {enc : α ↪ List Bool}
    {bound : α → ℕ} {pk : α → PVWRecvMsg} (hb : ComputableInPolyTime bound enc encUnary)
    (hpk : ComputableInPolyTime pk enc encPVWRecvMsg) :
    ComputableInPolyTime (fun a => pvwClampRecvMsg (bound a) (pk a)) enc encPVWRecvMsg :=
  encPVWRecvMsg_mk_polyTime (computableInPolyTime_clampWord hb (encPVWRecvMsg_a_polyTime hpk))
    (computableInPolyTime_clampWord hb (encPVWRecvMsg_b_polyTime hpk))

@[fun_prop] theorem computableInPolyTime_pvwClampCiphertext {α : Type} {enc : α ↪ List Bool}
    {bound : α → ℕ} {ct : α → PVWCiphertext} (hb : ComputableInPolyTime bound enc encUnary)
    (hct : ComputableInPolyTime ct enc encPVWCiphertext) :
    ComputableInPolyTime (fun a => pvwClampCiphertext (bound a) (ct a)) enc encPVWCiphertext :=
  encPVWCiphertext_mk_polyTime
    (computableInPolyTime_clampWord hb (encPVWCiphertext_c_polyTime hct))
    (computableInPolyTime_clampWord hb (encPVWCiphertext_d_polyTime hct))

@[fun_prop] theorem computableInPolyTime_pvwClampSendMsg {α : Type} {enc : α ↪ List Bool}
    {bound : α → ℕ} {ct : α → PVWSendMsg} (hb : ComputableInPolyTime bound enc encUnary)
    (hct : ComputableInPolyTime ct enc encPVWSendMsg) :
    ComputableInPolyTime (fun a => pvwClampSendMsg (bound a) (ct a)) enc encPVWSendMsg :=
  encPVWSendMsg_mk_polyTime
    (computableInPolyTime_pvwClampCiphertext hb (encPVWSendMsg_ct₀_polyTime hct))
    (computableInPolyTime_pvwClampCiphertext hb (encPVWSendMsg_ct₁_polyTime hct))

@[fun_prop] theorem computableInPolyTime_pvwDecodeBit (F : PrimeOrderGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {w : α → List Bool}
    (hd : ComputableInPolyTime d enc F.encDesc) (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => pvwDecodeBit F (d a) (w a)) enc encBool :=
  hw.decide_eq' (PrimeOrderGroupFamily.computableInPolyTime_encode_generator hd)

@[fun_prop] theorem computableInPolyTime_pvwBranchPK (F : PrimeOrderGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {crs : α → PVWCRS} {br : α → Bool}
    {pk : α → PVWRecvMsg} (hd : ComputableInPolyTime d enc F.encDesc)
    (hcrs : ComputableInPolyTime crs enc encPVWCRS) (hbr : ComputableInPolyTime br enc encBool)
    (hpk : ComputableInPolyTime pk enc encPVWRecvMsg) :
    ComputableInPolyTime (fun a => pvwBranchPK F (d a) (crs a) (br a) (pk a)) enc encPVWRecvMsg :=
  hbr.ite'
    (encPVWRecvMsg_mk_polyTime
      (F.computableInPolyTime_wordSub hd (encPVWRecvMsg_a_polyTime hpk)
        (encPVWCRS_u_polyTime hcrs))
      (F.computableInPolyTime_wordSub hd (encPVWRecvMsg_b_polyTime hpk)
        (encPVWCRS_v_polyTime hcrs)))
    hpk

@[fun_prop] theorem computableInPolyTime_pvwEncryptBranch (F : PrimeOrderGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {crs : α → PVWCRS} {br : α → Bool}
    {pk : α → PVWRecvMsg} {s t : α → ℕ} {m : α → Bool}
    (hd : ComputableInPolyTime d enc F.encDesc) (hcrs : ComputableInPolyTime crs enc encPVWCRS)
    (hbr : ComputableInPolyTime br enc encBool) (hpk : ComputableInPolyTime pk enc encPVWRecvMsg)
    (hs : ComputableInPolyTime s enc encNat) (ht : ComputableInPolyTime t enc encNat)
    (hm : ComputableInPolyTime m enc encBool) :
    ComputableInPolyTime
      (fun a => pvwEncryptBranch F (d a) (crs a) (br a) (pk a) (s a) (t a) (m a))
      enc encPVWCiphertext := by
  have hwg := PrimeOrderGroupFamily.computableInPolyTime_encode_generator hd
  have hbpk := computableInPolyTime_pvwBranchPK F hd hcrs hbr hpk
  have hc := PrimeOrderGroupFamily.computableInPolyTime_add_comp hd
    (PrimeOrderGroupFamily.computableInPolyTime_smul_comp hd hs hwg)
    (PrimeOrderGroupFamily.computableInPolyTime_smul_comp hd ht (encPVWCRS_h_polyTime hcrs))
  have hmask := PrimeOrderGroupFamily.computableInPolyTime_add_comp hd
    (PrimeOrderGroupFamily.computableInPolyTime_smul_comp hd hs (encPVWRecvMsg_a_polyTime hbpk))
    (PrimeOrderGroupFamily.computableInPolyTime_smul_comp hd ht (encPVWRecvMsg_b_polyTime hbpk))
  exact encPVWCiphertext_mk_polyTime hc
    (hm.ite' (PrimeOrderGroupFamily.computableInPolyTime_add_comp hd hmask hwg) hmask)

@[fun_prop] theorem computableInPolyTime_pvwEncryptPair (F : PrimeOrderGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {crs : α → PVWCRS} {pk : α → PVWRecvMsg}
    {s₀ t₀ s₁ t₁ : α → ℕ} {msgs : α → OTMessages Bool}
    (hd : ComputableInPolyTime d enc F.encDesc) (hcrs : ComputableInPolyTime crs enc encPVWCRS)
    (hpk : ComputableInPolyTime pk enc encPVWRecvMsg)
    (hs₀ : ComputableInPolyTime s₀ enc encNat) (ht₀ : ComputableInPolyTime t₀ enc encNat)
    (hs₁ : ComputableInPolyTime s₁ enc encNat) (ht₁ : ComputableInPolyTime t₁ enc encNat)
    (hmsgs : ComputableInPolyTime msgs enc encOTBoolMsgs) :
    ComputableInPolyTime
      (fun a => pvwEncryptPair F (d a) (crs a) (pk a) (s₀ a) (t₀ a) (s₁ a) (t₁ a) (msgs a))
      enc encPVWSendMsg :=
  encPVWSendMsg_mk_polyTime
    (computableInPolyTime_pvwEncryptBranch F hd hcrs (.const false) hpk hs₀ ht₀
      (encOTBoolMsgs_m₀_polyTime hmsgs))
    (computableInPolyTime_pvwEncryptBranch F hd hcrs (.const true) hpk hs₁ ht₁
      (encOTBoolMsgs_m₁_polyTime hmsgs))

@[fun_prop] theorem computableInPolyTime_pvwDecrypt (F : PrimeOrderGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {b : α → Bool} {r : α → ℕ} {ct : α → PVWSendMsg}
    (hd : ComputableInPolyTime d enc F.encDesc) (hb : ComputableInPolyTime b enc encBool)
    (hr : ComputableInPolyTime r enc encNat) (hct : ComputableInPolyTime ct enc encPVWSendMsg) :
    ComputableInPolyTime (fun a => pvwDecrypt F (d a) (b a) (r a) (ct a)) enc encBool := by
  have hch : ComputableInPolyTime (fun a => if b a then (ct a).ct₁ else (ct a).ct₀)
      enc encPVWCiphertext :=
    hb.ite' (encPVWSendMsg_ct₁_polyTime hct) (encPVWSendMsg_ct₀_polyTime hct)
  exact computableInPolyTime_pvwDecodeBit F hd
    (F.computableInPolyTime_wordSub hd (encPVWCiphertext_d_polyTime hch)
      (PrimeOrderGroupFamily.computableInPolyTime_smul_comp hd hr
        (encPVWCiphertext_c_polyTime hch)))

@[fun_prop] theorem computableInPolyTime_pvwExtractChoice (F : PrimeOrderGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {aExp : α → ℕ} {pk : α → PVWRecvMsg}
    (hd : ComputableInPolyTime d enc F.encDesc) (ha : ComputableInPolyTime aExp enc encNat)
    (hpk : ComputableInPolyTime pk enc encPVWRecvMsg) :
    ComputableInPolyTime (fun a => pvwExtractChoice F (d a) (aExp a) (pk a)) enc encBool :=
  (ComputableInPolyTime.of_finite (fun b : Bool => !b)).comp
    ((encPVWRecvMsg_b_polyTime hpk).beq
      (PrimeOrderGroupFamily.computableInPolyTime_smul_comp hd ha
        (encPVWRecvMsg_a_polyTime hpk)))

end Cslib.Crypto.Protocols.UC
