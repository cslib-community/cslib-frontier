/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.Defs
public import CslibFrontier.Crypto.Protocols.UC.WordInterface
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Certified word ports for UC Diffie–Hellman key exchange

This module defines total polynomial-time binary `WordPort` presentations for the party, real
network, and ideal network interfaces of the sampled-setup two-party Diffie–Hellman key exchange
(`dhReal` and `fkeGroup` in
`CslibFrontier/Crypto/Protocols/UC/Constructions/DHKeyExchange/Defs.lean`).

Because `DecodablePrimeOrderGroupFamily` carries a group-element decoder `F.decode` but not a total
decoder for arbitrary group descriptions `F.Desc`, ports carrying `F.Desc` take an explicit
`descDecoder : Turing.MultiTapeTM.Decoder F.encDesc`. Every definition here is library
infrastructure for the static-corruption pull-based word model (#8377 / #5293), not a claim of
equivalence with ITM UC [Canetti2020].

## Main definitions

* `Cslib.Crypto.Protocols.UC.keGroupPartyPort`: certified party port for `Fin 2 × KeGroupInput →
  Option (F.Desc ⊕ List Bool)`.
* `Cslib.Crypto.Protocols.UC.duplexPartyPort`, `Cslib.Crypto.Protocols.UC.duplexBackdoorPort`:
  certified party and backdoor ports for `fauthDuplex`.
* `Cslib.Crypto.Protocols.UC.dhRawNetPort`, `Cslib.Crypto.Protocols.UC.dhRealNetPort`: certified
  unrouted and corruption-routed network ports for `dhReal`.
* `Cslib.Crypto.Protocols.UC.keBackdoorPort`, `Cslib.Crypto.Protocols.UC.dhIdealNetPort`:
  certified backdoor and corruption-routed network ports for `fkeGroup`.

## Main results

* `Cslib.Crypto.Protocols.UC.computable_keGroupPartyIndex`: polynomial-time extraction of the
  party index `Fin 2` from decoded party requests.
* `Cslib.Crypto.Protocols.UC.length_encDesc_le_dhIdealNetPort_reply`: the encoded group
  description inside a backdoor reply is no longer than the encoded ideal network reply.
* `Cslib.Crypto.Protocols.UC.length_send_le_of_decode_dhRealNetPort`: decoding a duplex `send w`
  query through `dhRealNetPort` produces a payload `w` no longer than the raw request word.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: context for the UC framework.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

/-! ### Private low-level encodings and decoders -/

private def fin2ToBool (i : Fin 2) : Bool := decide (i = 1)

private def boolToFin2 (b : Bool) : Fin 2 := if b then 1 else 0

private theorem boolToFin2_fin2ToBool (i : Fin 2) : boolToFin2 (fin2ToBool i) = i := by
  fin_cases i <;> rfl

private theorem fin2ToBool_boolToFin2 (b : Bool) : fin2ToBool (boolToFin2 b) = b := by
  cases b <;> rfl

private def embedOfLeftInv {α β : Type} (enc : β ↪ List Bool) (toB : α → β) (ofB : β → α)
    (hinv : ∀ a, ofB (toB a) = a) : α ↪ List Bool where
  toFun a := enc (toB a)
  inj' a₁ a₂ h := by
    rw [← hinv a₁, ← hinv a₂, enc.injective h]

private def keGroupInputToBool : KeGroupInput → Bool
  | .params => false
  | .key => true

private def boolToKeGroupInput (b : Bool) : KeGroupInput :=
  if b then .key else .params

private def encKeGroupInput : KeGroupInput ↪ List Bool :=
  embedOfLeftInv encBool keGroupInputToBool boolToKeGroupInput fun x => by cases x <;> rfl

private def keGroupInputDecoder : Decoder encKeGroupInput :=
  Decoder.bool.map boolToKeGroupInput keGroupInputToBool
    (fun x => by cases x <;> rfl) (fun b => by cases b <;> rfl)

private def authInputToOption : AuthInput → Option (List Bool)
  | .recv => none
  | .send w => some w

private def optionToAuthInput : Option (List Bool) → AuthInput
  | none => .recv
  | some w => .send w

private def encAuthInput : AuthInput ↪ List Bool :=
  embedOfLeftInv (encOption encBits) authInputToOption optionToAuthInput
    fun x => by cases x <;> rfl

private def authInputDecoder : Decoder encAuthInput :=
  (Decoder.option Decoder.bits).map optionToAuthInput authInputToOption
    (fun x => by cases x <;> rfl) (fun o => by cases o <;> rfl)

private def duplexBackdoorToPair : DuplexBackdoor → Bool × Bool
  | .leak i => (false, fin2ToBool i)
  | .release i => (true, fin2ToBool i)

private def pairToDuplexBackdoor : Bool × Bool → DuplexBackdoor
  | (false, b) => .leak (boolToFin2 b)
  | (true, b) => .release (boolToFin2 b)

private def encDuplexBackdoor : DuplexBackdoor ↪ List Bool :=
  embedOfLeftInv (encPair encBool encBool) duplexBackdoorToPair pairToDuplexBackdoor
    fun q => by cases q <;> simp [pairToDuplexBackdoor, duplexBackdoorToPair, boolToFin2_fin2ToBool]

private def duplexBackdoorDecoder : Decoder encDuplexBackdoor :=
  (Decoder.pair Decoder.bool Decoder.bool).map pairToDuplexBackdoor duplexBackdoorToPair
    (fun q => by
      cases q <;> simp [pairToDuplexBackdoor, duplexBackdoorToPair, boolToFin2_fin2ToBool])
    (fun ⟨k, b⟩ => by
      cases k <;> simp [encDuplexBackdoor, embedOfLeftInv, pairToDuplexBackdoor,
        duplexBackdoorToPair, fin2ToBool_boolToFin2])

private def keBackdoorToSum : KeBackdoor → Unit ⊕ (Bool ⊕ List Bool)
  | .status => .inl ()
  | .deliver i => .inr (.inl (fin2ToBool i))
  | .setKey k => .inr (.inr k)

private def sumToKeBackdoor : Unit ⊕ (Bool ⊕ List Bool) → KeBackdoor
  | .inl () => .status
  | .inr (.inl b) => .deliver (boolToFin2 b)
  | .inr (.inr k) => .setKey k

private def encKeBackdoor : KeBackdoor ↪ List Bool :=
  embedOfLeftInv (encSum encUnit (encSum encBool encBits)) keBackdoorToSum sumToKeBackdoor
    fun q => by cases q <;> simp [sumToKeBackdoor, keBackdoorToSum, boolToFin2_fin2ToBool]

private def keBackdoorDecoder : Decoder encKeBackdoor :=
  (Decoder.sum Decoder.unit (Decoder.sum Decoder.bool Decoder.bits)).map
    sumToKeBackdoor keBackdoorToSum
    (fun q => by cases q <;> simp [sumToKeBackdoor, keBackdoorToSum, boolToFin2_fin2ToBool])
    (fun s => by
      rcases s with ⟨⟩ | (b | k) <;>
        simp [encKeBackdoor, embedOfLeftInv, sumToKeBackdoor, keBackdoorToSum,
          fin2ToBool_boolToFin2])

private def encKeGroupStatus (F : DecodablePrimeOrderGroupFamily) :
    KeGroupStatus F ↪ List Bool :=
  embedOfLeftInv (encPair F.encDesc (encPair encBool encBool))
    (fun st => (st.desc, st.req0, st.req1))
    (fun p => { desc := p.1, req0 := p.2.1, req1 := p.2.2 })
    (fun _ => rfl)

private def keGroupStatusDecoder (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) : Decoder (encKeGroupStatus F) :=
  (Decoder.pair descDecoder (Decoder.pair Decoder.bool Decoder.bool)).map
    (fun p => { desc := p.1, req0 := p.2.1, req1 := p.2.2 })
    (fun st => (st.desc, st.req0, st.req1))
    (fun _ => rfl) (fun _ => rfl)

/-! ### Public certified word ports -/

/-- Certified party `WordPort` for `fkeGroup` and `dhReal`: encodes `Fin 2 × KeGroupInput` via
`WordPort.party` (unary party index, one-bit `KeGroupInput` tag) and replies
`Option (F.Desc ⊕ List Bool)` via `encOption (encSum F.encDesc encBits)`. -/
def keGroupPartyPort (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc) :
    WordPort (Fin 2 × KeGroupInput) (Option (F.Desc ⊕ List Bool)) :=
  WordPort.party
    { query := encKeGroupInput
      queryDecoder := keGroupInputDecoder
      reply := encSum F.encDesc encBits
      replyDecoder := Decoder.sum descDecoder Decoder.bits }

/-- Certified party `WordPort` for the two-direction authenticated channel `fauthDuplex`: encodes
`Fin 2 × AuthInput` via `WordPort.party` (`recv ↦ none`, `send w ↦ some w`) and replies
`Option (List Bool)` via `encOption encBits`. -/
def duplexPartyPort : WordPort (Fin 2 × AuthInput) (Option (List Bool)) :=
  WordPort.party
    { query := encAuthInput
      queryDecoder := authInputDecoder
      reply := encBits
      replyDecoder := Decoder.bits }

/-- Certified backdoor `WordPort` for `fauthDuplex`: encodes `DuplexBackdoor` as a framed pair of
booleans `(isRelease, isPartyOne)` and replies `Option (List Bool)` via `encOption encBits`. -/
def duplexBackdoorPort : WordPort DuplexBackdoor (Option (List Bool)) where
  query := encDuplexBackdoor
  queryDecoder := duplexBackdoorDecoder
  reply := encOption encBits
  replyDecoder := Decoder.option Decoder.bits

/-- Certified unrouted network `WordPort` for `dhReal` (`DhNetQ → DhNetR F`): left branch carries
the parameter-read query `Unit → Option F.Desc`, right branch carries the corruption-routed
`fauthDuplex` network port `WordPort.sum duplexPartyPort duplexBackdoorPort`. -/
def dhRawNetPort (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc) :
    WordPort DhNetQ (DhNetR F) :=
  WordPort.sum
    { query := encUnit
      queryDecoder := Decoder.unit
      reply := encOption F.encDesc
      replyDecoder := Decoder.option descDecoder }
    (WordPort.sum duplexPartyPort duplexBackdoorPort)

/-- Certified corruption-routed network `WordPort` for `dhReal` (`DhRealQ → DhRealR F`), built as
the disjoint sum of `keGroupPartyPort` and `dhRawNetPort`. -/
abbrev dhRealNetPort (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) : WordPort DhRealQ (DhRealR F) :=
  WordPort.sum (keGroupPartyPort F descDecoder) (dhRawNetPort F descDecoder)

/-- Certified backdoor `WordPort` for `fkeGroup` (`KeBackdoor → KeGroupStatus F`). -/
def keBackdoorPort (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc) :
    WordPort KeBackdoor (KeGroupStatus F) where
  query := encKeBackdoor
  queryDecoder := keBackdoorDecoder
  reply := encKeGroupStatus F
  replyDecoder := keGroupStatusDecoder F descDecoder

/-- Certified corruption-routed network `WordPort` for `fkeGroup`
(`KeGroupNetQ → KeGroupNetR F`), built as the disjoint sum of `keGroupPartyPort` and
`keBackdoorPort`. -/
abbrev dhIdealNetPort (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) : WordPort KeGroupNetQ (KeGroupNetR F) :=
  WordPort.sum (keGroupPartyPort F descDecoder) (keBackdoorPort F descDecoder)

/-! ### Port encoding equations and bounds -/

/-- Extracting the party index `Fin 2` from a decoded `keGroupPartyPort` request is computable in
polynomial time. -/
theorem computable_keGroupPartyIndex (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) :
    ComputableInPolyTime
      (fun w => ((keGroupPartyPort F descDecoder).queryDecoder.decode w).1)
      encBits (encFinite (Fin 2)) :=
  WordPort.computable_partyIndex _

/-- Encoding equation for `keGroupPartyPort.query`. -/
@[simp] theorem keGroupPartyPort_query (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (i : Fin 2) (x : KeGroupInput) :
    (keGroupPartyPort F descDecoder).query (i, x) =
      encPair (encFinEnum (Fin 2)) encBool (i, match x with | .params => false | .key => true) := by
  cases x <;> rfl

/-- Encoding equation for `keGroupPartyPort.reply`. -/
@[simp] theorem keGroupPartyPort_reply (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (r : Option (F.Desc ⊕ List Bool)) :
    (keGroupPartyPort F descDecoder).reply r = encOption (encSum F.encDesc encBits) r := by
  rfl

/-- Decoding equation for `keGroupPartyPort.queryDecoder` on any raw word `w`. -/
@[simp] theorem keGroupPartyPort_decode_query (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (w : List Bool) :
    (keGroupPartyPort F descDecoder).queryDecoder.decode w =
      (⟨(undelimit w).length % 2, Nat.mod_lt _ (by decide)⟩,
        if (dropDelimited w).headD false then .key else .params) := by
  rfl

/-- Encoding equation for `duplexPartyPort.query`. -/
@[simp] theorem duplexPartyPort_query (i : Fin 2) (x : AuthInput) :
    duplexPartyPort.query (i, x) =
      encPair (encFinEnum (Fin 2)) (encOption encBits)
        (i, match x with | .recv => none | .send w => some w) := by
  cases x <;> rfl

/-- Encoding equation for `duplexPartyPort.reply`. -/
@[simp] theorem duplexPartyPort_reply (r : Option (List Bool)) :
    duplexPartyPort.reply r = encOption encBits r := by
  rfl

/-- Encoding equation for `duplexBackdoorPort.query`. -/
@[simp] theorem duplexBackdoorPort_query (q : DuplexBackdoor) :
    duplexBackdoorPort.query q =
      encPair encBool encBool
        (match q with
          | .leak i => (false, decide (i = 1))
          | .release i => (true, decide (i = 1))) := by
  cases q <;> rfl

/-- Encoding equation for `duplexBackdoorPort.reply`. -/
@[simp] theorem duplexBackdoorPort_reply (r : Option (List Bool)) :
    duplexBackdoorPort.reply r = encOption encBits r := by
  rfl

/-- Encoding equation for `dhRawNetPort.query`. -/
@[simp] theorem dhRawNetPort_query (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (q : DhNetQ) :
    (dhRawNetPort F descDecoder).query q =
      encSum encUnit (WordPort.sum duplexPartyPort duplexBackdoorPort).query q := by
  rfl

/-- Encoding equation for `dhRawNetPort.reply`. -/
@[simp] theorem dhRawNetPort_reply (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (r : DhNetR F) :
    (dhRawNetPort F descDecoder).reply r =
      encSum (encOption F.encDesc) (WordPort.sum duplexPartyPort duplexBackdoorPort).reply r := by
  rfl

/-- Encoding equation for `keBackdoorPort.query`. -/
@[simp] theorem keBackdoorPort_query (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (q : KeBackdoor) :
    (keBackdoorPort F descDecoder).query q =
      encSum encUnit (encSum encBool encBits)
        (match q with
          | .status => .inl ()
          | .deliver i => .inr (.inl (decide (i = 1)))
          | .setKey k => .inr (.inr k)) := by
  cases q <;> rfl

/-- Encoding equation for `keBackdoorPort.reply`. -/
@[simp] theorem keBackdoorPort_reply (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (st : KeGroupStatus F) :
    (keBackdoorPort F descDecoder).reply st =
      encPair F.encDesc (encPair encBool encBool) (st.desc, st.req0, st.req1) := by
  rfl

/-- The encoded group description inside `st` is no longer than its `keBackdoorPort` reply word. -/
theorem length_encDesc_le_keBackdoorPort_reply (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (st : KeGroupStatus F) :
    (F.encDesc st.desc).length ≤ ((keBackdoorPort F descDecoder).reply st).length := by
  rw [keBackdoorPort_reply]
  exact length_le_encPair_left F.encDesc (encPair encBool encBool) (st.desc, st.req0, st.req1)

/-- The encoded group description inside `.inr st` is no longer than its `dhIdealNetPort` reply
word. -/
theorem length_encDesc_le_dhIdealNetPort_reply (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (st : KeGroupStatus F) :
    (F.encDesc st.desc).length ≤ ((dhIdealNetPort F descDecoder).reply (.inr st)).length := by
  simp only [WordPort.sum, encSum_inr, List.length_cons]
  exact (length_encDesc_le_keBackdoorPort_reply F descDecoder st).trans (Nat.le_succ _)

/-- Decoding an arbitrary request word `req` through `dhRealNetPort` cannot yield a duplex `send w`
payload longer than `req`. -/
theorem length_send_le_of_decode_dhRealNetPort (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (req : List Bool) (i : Fin 2) (w : List Bool)
    (h : (dhRealNetPort F descDecoder).queryDecoder.decode req = .inr (.inr (.inl (i, .send w)))) :
    w.length ≤ req.length := by
  dsimp only [dhRealNetPort, dhRawNetPort, duplexPartyPort, WordPort.sum, WordPort.party,
    Decoder.sum, Decoder.pair, authInputDecoder, Decoder.map, Decoder.option, Decoder.bits] at h
  split_ifs at h
  all_goals first
    | (cases h; done)
    | (cases h
       have h1 := length_dropDelimited_le req.tail.tail.tail
       simp only [id_eq, List.length_tail] at h1 ⊢
       omega)

/-- Decoding an empty word on `dhRealNetPort` routes to the left branch `(0, .params)`. -/
@[simp] theorem dhRealNetPort_decode_nil (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) :
    (dhRealNetPort F descDecoder).queryDecoder.decode [] = .inl (0, .params) := by
  rfl

/-- Decoding an empty word on `keBackdoorPort` produces `KeBackdoor.status`. -/
@[simp] theorem keBackdoorPort_decode_nil (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) :
    (keBackdoorPort F descDecoder).queryDecoder.decode [] = .status := by
  rfl

end Cslib.Crypto.Protocols.UC
