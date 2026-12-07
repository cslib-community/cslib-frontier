/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.MultiSession.Defs
public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.SimStep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum

/-!
# Certified word ports and association-table codecs for multi-session DHKE

This module provides certified `WordPort` interfaces and `enc_structure` binary wire records for
the multi-session Diffie–Hellman protocol (`dhMultiReal`), ideal functionality (`fkeGroupMulti`),
and joint simulator (`dhMultiSim`) defined in
`CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.MultiSession.Defs`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.encSubSessionInput`,
  `Cslib.Crypto.Protocols.UC.encSubSessionBackdoor`,
  `Cslib.Crypto.Protocols.UC.subSessionBackdoorPort`: `enc_structure` codecs and `WordPort`
  wrappers for multi-session party and backdoor requests.
* `Cslib.Crypto.Protocols.UC.keGroupMultiPartyPort`,
  `Cslib.Crypto.Protocols.UC.duplexMultiPartyPort`,
  `Cslib.Crypto.Protocols.UC.duplexMultiBackdoorPort`,
  `Cslib.Crypto.Protocols.UC.duplexMultiNetPort`,
  `Cslib.Crypto.Protocols.UC.dhMultiRawNetPort`,
  `Cslib.Crypto.Protocols.UC.dhMultiRealNetPort`,
  `Cslib.Crypto.Protocols.UC.keMultiBackdoorPort`,
  `Cslib.Crypto.Protocols.UC.dhMultiIdealNetPort`: certified word ports for multi-session real and
  ideal executions.
* `Cslib.Crypto.Protocols.UC.encDhMultiSimState`,
  `Cslib.Crypto.Protocols.UC.dhMultiSimStateDecoder`,
  `Cslib.Crypto.Protocols.UC.dhMultiSimWordCodec`: binary `WordCodec` for `dhMultiSim` state tables
  `List (SID × DhSimState)`.

## Main results

* `Cslib.Crypto.Protocols.UC.length_encList_assocSet_le`: additive encoded-length growth
  bound for `assocSet` updates on `List (SID × V)`.
* `Cslib.Crypto.Protocols.UC.computable_assocGet`,
  `Cslib.Crypto.Protocols.UC.computable_assocSet`,
  `Cslib.Crypto.Protocols.UC.computable_routedNetSID`,
  `Cslib.Crypto.Protocols.UC.computable_routedNetToSingle`: polynomial-time certificates for
  association-table lookup/update and multi-session query routing.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

/-! ### Reusable `enc_structure` encodings for multi-session wire records -/

/-- Binary encoding of `SubSessionInput SID SubIn` in field order `(ssid, input)` via
`encProd encSID encIn`. -/
enc_structure encSubSessionInput (SID : Type) (SubIn : Type)
    (encSID : SID ↪ List Bool) (encIn : SubIn ↪ List Bool) : SubSessionInput SID SubIn where
  ssid : encSID, input : encIn

/-- Binary encoding of `SubSessionBackdoor SID BackQ` in field order `(ssid, query)` via
`encProd encSID encBackQ`. -/
enc_structure encSubSessionBackdoor (SID : Type) (BackQ : Type)
    (encSID : SID ↪ List Bool) (encBackQ : BackQ ↪ List Bool) :
    SubSessionBackdoor SID BackQ where
  ssid : encSID, query : encBackQ

private def subSessionInputDecoder {SID SubIn : Type} {encSID : SID ↪ List Bool}
    {encIn : SubIn ↪ List Bool} (sidDecoder : Decoder encSID) (inDecoder : Decoder encIn) :
    Decoder (encSubSessionInput SID SubIn encSID encIn) :=
  (Decoder.pair sidDecoder inDecoder).map
    (fun p => { ssid := p.1, input := p.2 })
    (fun req => (req.ssid, req.input))
    (fun _ => rfl) (fun _ => rfl)

private def subSessionBackdoorDecoder {SID BackQ : Type} {encSID : SID ↪ List Bool}
    {encBackQ : BackQ ↪ List Bool} (sidDecoder : Decoder encSID)
    (backDecoder : Decoder encBackQ) :
    Decoder (encSubSessionBackdoor SID BackQ encSID encBackQ) :=
  (Decoder.pair sidDecoder backDecoder).map
    (fun p => { ssid := p.1, query := p.2 })
    (fun req => (req.ssid, req.query))
    (fun _ => rfl) (fun _ => rfl)

private def subSessionInputPort {SID SubIn Out : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (port : WordPort SubIn Out) :
    WordPort (SubSessionInput SID SubIn) Out where
  query := encSubSessionInput SID SubIn encSID port.query
  queryDecoder := subSessionInputDecoder sidDecoder port.queryDecoder
  reply := port.reply
  replyDecoder := port.replyDecoder

/-- Wrap a single-session backdoor port `port : WordPort BackQ BackR` with session identifiers
`SID` using `encSubSessionBackdoor`. -/
def subSessionBackdoorPort {SID BackQ BackR : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (port : WordPort BackQ BackR) :
    WordPort (SubSessionBackdoor SID BackQ) BackR where
  query := encSubSessionBackdoor SID BackQ encSID port.query
  queryDecoder := subSessionBackdoorDecoder sidDecoder port.queryDecoder
  reply := port.reply
  replyDecoder := port.replyDecoder

/-! ### Multi-session certified `WordPort`s -/

/-- Certified per-session input `WordPort` for multi-session DHKE (`SubSessionInput SID
KeGroupInput → F.Desc ⊕ List Bool`). -/
def keGroupMultiInputPort (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc)
    {SID : Type} {encSID : SID ↪ List Bool} (sidDecoder : Decoder encSID) :
    WordPort (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool) :=
  subSessionInputPort sidDecoder (keGroupInputPort F descDecoder)

/-- Certified routed party `WordPort` for `fkeGroupMulti` and `dhMultiReal`. -/
abbrev keGroupMultiPartyPort (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc)
    {SID : Type} {encSID : SID ↪ List Bool} (sidDecoder : Decoder encSID) :
    WordPort (Fin 2 × SubSessionInput SID KeGroupInput) (Option (F.Desc ⊕ List Bool)) :=
  WordPort.party (keGroupMultiInputPort F descDecoder sidDecoder)

/-- Certified routed party `WordPort` for multi-session `fauthDuplex`. -/
def duplexMultiPartyPort {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) :
    WordPort (Fin 2 × SubSessionInput SID AuthInput) (Option (List Bool)) :=
  WordPort.party (subSessionInputPort sidDecoder authInputPort)

/-- Certified backdoor `WordPort` for multi-session `fauthDuplex`. -/
def duplexMultiBackdoorPort {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) :
    WordPort (SubSessionBackdoor SID DuplexBackdoor) (Option (List Bool)) :=
  subSessionBackdoorPort sidDecoder duplexBackdoorPort

@[simp] theorem subSessionBackdoorPort_query {SID BackQ BackR : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (port : WordPort BackQ BackR) :
    (subSessionBackdoorPort sidDecoder port).query =
      encSubSessionBackdoor SID BackQ encSID port.query := by
  simp only [subSessionBackdoorPort]

@[simp] theorem duplexMultiBackdoorPort_query {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) :
    (duplexMultiBackdoorPort sidDecoder).query =
      encSubSessionBackdoor SID DuplexBackdoor encSID duplexBackdoorPort.query := by
  simp only [duplexMultiBackdoorPort, subSessionBackdoorPort]

@[simp] theorem keGroupMultiInputPort_query (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) :
    (keGroupMultiInputPort F descDecoder sidDecoder).query =
      encSubSessionInput SID KeGroupInput encSID (keGroupInputPort F descDecoder).query := by
  simp only [keGroupMultiInputPort, subSessionInputPort]

@[simp] theorem duplexMultiPartyPort_reply {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) :
    (duplexMultiPartyPort sidDecoder).reply = duplexPartyPort.reply := by
  ext r; simp [duplexMultiPartyPort, WordPort.party, subSessionInputPort, duplexPartyPort_reply]

@[simp] theorem duplexMultiBackdoorPort_reply {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) :
    (duplexMultiBackdoorPort sidDecoder).reply = duplexBackdoorPort.reply := by
  ext r; simp [duplexMultiBackdoorPort, subSessionBackdoorPort, duplexBackdoorPort_reply]

@[simp] theorem keGroupMultiPartyPort_reply (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (r : Option (F.Desc ⊕ List Bool)) :
    (keGroupMultiPartyPort F descDecoder sidDecoder).reply r =
      (keGroupPartyPort F descDecoder).reply r := by
  simp only [keGroupMultiPartyPort, WordPort.party, keGroupMultiInputPort, subSessionInputPort,
    keGroupPartyPort]

/-- Certified corruption-routed network `WordPort` for multi-session `fauthDuplex`. -/
abbrev duplexMultiNetPort {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) :
    WordPort (RoutedNetQ 2 (SubSessionInput SID AuthInput) (SubSessionBackdoor SID DuplexBackdoor))
      (RoutedNetR (List Bool) (Option (List Bool))) :=
  WordPort.sum (duplexMultiPartyPort sidDecoder) (duplexMultiBackdoorPort sidDecoder)

/-- Certified unrouted network `WordPort` for `dhMultiReal`. -/
def dhMultiRawNetPort (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc)
    {SID : Type} {encSID : SID ↪ List Bool} (sidDecoder : Decoder encSID) :
    WordPort (DhMultiNetQ SID) (DhNetR F) :=
  WordPort.sum
    { query := encUnit
      queryDecoder := Decoder.unit
      reply := encSilentOption F.encDesc
      replyDecoder := Decoder.option descDecoder }
    (duplexMultiNetPort sidDecoder)

/-- Certified adversary-facing network `WordPort` for `dhMultiReal`. -/
abbrev dhMultiRealNetPort (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc)
    {SID : Type} {encSID : SID ↪ List Bool} (sidDecoder : Decoder encSID) :
    WordPort (DhMultiRealQ SID) (DhMultiRealR F) :=
  WordPort.sum (keGroupMultiPartyPort F descDecoder sidDecoder)
    (dhMultiRawNetPort F descDecoder sidDecoder)

/-- Certified backdoor `WordPort` for `fkeGroupMulti` (`KeMultiBackdoor SID → KeGroupStatus F`). -/
def keMultiBackdoorPort (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc)
    {SID : Type} {encSID : SID ↪ List Bool} (sidDecoder : Decoder encSID) :
    WordPort (KeMultiBackdoor SID) (KeGroupStatus F) :=
  let subPort := subSessionBackdoorPort sidDecoder (keBackdoorPort F descDecoder)
  { query := encSum encUnit subPort.query
    queryDecoder := Decoder.sum Decoder.unit subPort.queryDecoder
    reply := (keBackdoorPort F descDecoder).reply
    replyDecoder := (keBackdoorPort F descDecoder).replyDecoder }

/-- Certified adversary-facing network `WordPort` for `fkeGroupMulti`. -/
abbrev dhMultiIdealNetPort (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc)
    {SID : Type} {encSID : SID ↪ List Bool} (sidDecoder : Decoder encSID) :
    WordPort (KeMultiGroupNetQ SID) (KeGroupNetR F) :=
  WordPort.sum (keGroupMultiPartyPort F descDecoder sidDecoder)
    (keMultiBackdoorPort F descDecoder sidDecoder)

@[simp] theorem dhMultiRawNetPort_query (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (q : DhMultiNetQ SID) :
    (dhMultiRawNetPort F descDecoder sidDecoder).query q =
      encSum encUnit (duplexMultiNetPort sidDecoder).query q := by
  simp only [dhMultiRawNetPort, WordPort.sum]

@[simp] theorem dhMultiRawNetPort_reply (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (r : DhNetR F) :
    (dhMultiRawNetPort F descDecoder sidDecoder).reply r =
      encSum (encSilentOption F.encDesc) (duplexMultiNetPort sidDecoder).reply r := by
  simp only [dhMultiRawNetPort, WordPort.sum]

@[simp] theorem keMultiBackdoorPort_query (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (q : KeMultiBackdoor SID) :
    (keMultiBackdoorPort F descDecoder sidDecoder).query q =
      encSum encUnit
        (encSubSessionBackdoor SID KeBackdoor encSID (keBackdoorPort F descDecoder).query) q := by
  simp only [keMultiBackdoorPort, subSessionBackdoorPort]

@[simp] theorem keMultiBackdoorPort_reply (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (r : KeGroupStatus F) :
    (keMultiBackdoorPort F descDecoder sidDecoder).reply r = encKeGroupStatus F r := by
  simp [keMultiBackdoorPort]

/-- `dhMultiIdealNetPort` has the exact same `replyDecoder.decode` function as `dhIdealNetPort`. -/
theorem dhMultiIdealNetPort_replyDecoder_decode (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (w : List Bool) :
    (dhMultiIdealNetPort F descDecoder sidDecoder).replyDecoder.decode w =
      (dhIdealNetPort F descDecoder).replyDecoder.decode w := by
  dsimp only [dhMultiIdealNetPort, dhIdealNetPort, WordPort.sum, keGroupMultiPartyPort,
    keGroupMultiInputPort, subSessionInputPort, WordPort.party, keGroupPartyPort,
    keMultiBackdoorPort]

/-- `dhMultiIdealNetPort` encodes backdoor replies identically to `dhIdealNetPort`. -/
theorem dhMultiIdealNetPort_reply_inr (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (st : KeGroupStatus F) :
    (dhMultiIdealNetPort F descDecoder sidDecoder).reply (.inr st) =
      (dhIdealNetPort F descDecoder).reply (.inr st) := by
  simp [dhMultiIdealNetPort, dhIdealNetPort, WordPort.sum, keMultiBackdoorPort_reply,
    keBackdoorPort_reply]

/-! ### Binary state codec for `dhMultiSim` -/

/-- Binary encoding of the multi-session simulator state table `List (SID × DhSimState)`. -/
abbrev encDhMultiSimState {SID : Type} (encSID : SID ↪ List Bool) :
    List (SID × DhSimState) ↪ List Bool :=
  encList (encProd encSID encDhSimState)

/-- Total decoder for `encDhMultiSimState`. -/
def dhMultiSimStateDecoder {SID : Type} {encSID : SID ↪ List Bool} (sidDecoder : Decoder encSID) :
    Decoder (encDhMultiSimState encSID) :=
  Decoder.list (Decoder.pair sidDecoder dhSimStateDecoder)

/-- Total binary `WordCodec` for `dhMultiSim`'s state table `List (SID × DhSimState)`. -/
def dhMultiSimWordCodec {SID : Type} {encSID : SID ↪ List Bool} (sidDecoder : Decoder encSID) :
    WordCodec (List (SID × DhSimState)) where
  enc := encDhMultiSimState encSID
  decode := (dhMultiSimStateDecoder sidDecoder).decode
  decode_enc := (dhMultiSimStateDecoder sidDecoder).decode_enc

@[simp] theorem dhMultiSimWordCodec_enc {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) :
    (dhMultiSimWordCodec sidDecoder).enc = encDhMultiSimState encSID := by rfl

@[simp] theorem dhMultiSimWordCodec_decode {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) :
    (dhMultiSimWordCodec sidDecoder).decode = (dhMultiSimStateDecoder sidDecoder).decode := by rfl

/-- Normalizing a raw bit word via `dhMultiSimWordCodec` (`enc ∘ decode`) is computable in
polynomial time. -/
theorem dhMultiSimWordCodec_normalize {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) :
    ComputableInPolyTime
      (fun w => (dhMultiSimWordCodec sidDecoder).enc ((dhMultiSimWordCodec sidDecoder).decode w))
      encBits encBits :=
  (dhMultiSimStateDecoder sidDecoder).computableInPolyTime.encoding_comp

/-- Multi-session `duplexMultiNetPort` replies encode identically to single-session
`duplexNetPort` replies. -/
theorem duplexMultiNetPort_reply {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (r : RoutedNetR (List Bool) (Option (List Bool))) :
    (duplexMultiNetPort sidDecoder).reply r = duplexNetPort.reply r := by
  cases r <;>
    simp [duplexMultiNetPort, WordPort.sum, duplexMultiPartyPort, WordPort.party,
      subSessionInputPort, duplexNetPort, duplexPartyPort_reply,
      duplexMultiBackdoorPort, subSessionBackdoorPort, duplexBackdoorPort_reply]

/-- Both `(encSID (routedNetSID a)).length` and any `AuthInput.send` payload length are bounded
by `(dhMultiRealNetPort ...).query (.inr (.inr a))`. -/
theorem length_routed_send_and_sid_le (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID)
    (a : RoutedNetQ 2 (SubSessionInput SID AuthInput) (SubSessionBackdoor SID DuplexBackdoor)) :
    (encSID (routedNetSID a)).length ≤
        ((dhMultiRealNetPort F descDecoder sidDecoder).query (.inr (.inr a))).length ∧
      (match routedNetToSingle a with | .inl (_, .send w) => w.length | _ => 0) ≤
        ((dhMultiRealNetPort F descDecoder sidDecoder).query (.inr (.inr a))).length := by
  have h1 : (encSID (routedNetSID a)).length ≤
      ((duplexMultiNetPort sidDecoder).query a).length := by
    rcases a with ⟨k, ⟨sid, inp⟩⟩ | ⟨sid, bq⟩
    · simp only [routedNetSID, WordPort.sum, encSum_inl, duplexMultiPartyPort, WordPort.party,
        subSessionInputPort, encSubSessionInput_apply, encSubSessionInputFields, length_encProd,
        List.length_cons]
      omega
    · simp only [routedNetSID, WordPort.sum, encSum_inr, duplexMultiBackdoorPort,
        subSessionBackdoorPort, encSubSessionBackdoor_apply, encSubSessionBackdoorFields,
        length_encProd, List.length_cons]
      omega
  have h2 : (match routedNetToSingle a with | .inl (_, .send w) => w.length | _ => 0) ≤
      ((duplexMultiNetPort sidDecoder).query a).length := by
    rcases a with ⟨k, ⟨sid, inp⟩⟩ | ⟨sid, bq⟩
    · cases inp with
      | recv => simp [routedNetToSingle]
      | send w =>
        have hauth : (authInputPort.query (.send w)).length = w.length + 1 := by
          rw [authInputPort_query]; exact length_encAuthInput_send w
        simp only [routedNetToSingle, WordPort.sum, encSum_inl, duplexMultiPartyPort,
          WordPort.party, subSessionInputPort, encSubSessionInput_apply, encSubSessionInputFields,
          length_encProd, List.length_cons, hauth]
        omega
    · simp [routedNetToSingle]
  have hwrap : ((duplexMultiNetPort sidDecoder).query a).length ≤
      ((dhMultiRealNetPort F descDecoder sidDecoder).query (.inr (.inr a))).length := by
    simp only [WordPort.sum, dhMultiRawNetPort_query, encSum_inr, List.length_cons]
    omega
  exact ⟨h1.trans hwrap, h2.trans hwrap⟩

/-! ### Length and polynomial-time helpers for `assocGet`, `assocSet`, and routing -/

private theorem length_encList_filter_add_le {α : Type} (enc : α ↪ List Bool)
    (pred : α → Bool) {xs : List α} {x : α} (hx : x ∈ xs) (hp : pred x = false) :
    (encList enc (xs.filter pred)).length + (2 * (enc x).length + 1) ≤
      (encList enc xs).length := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hys
    · have hf := length_encList_sublist enc (List.filter_sublist (l := ys) (p := pred))
      simp [hp, length_encList] at hf ⊢
      omega
    · have ih' := ih hys
      cases hy : pred y <;>
        simp [hy, length_encList] at ih' ⊢ <;>
        omega

/-- Canonical association-list bitstring encoding `List (SID × V)` for multi-session state
tables. -/
abbrev encAssocList {SID V : Type}
    (encSID : SID ↪ List Bool) (encV : V ↪ List Bool) :
    List (SID × V) ↪ List Bool :=
  encList (encProd encSID encV)

/-- Additive growth bound on `encAssocList encSID encV (assocSet tbl sid v')`:
* if `sid` is absent (`assocGet tbl sid = none`) and `(encV v').length ≤ (encV v₀).length + Δ`,
  growth is at most `4 * (encSID sid).length + 2 * (encV v₀).length + 2 * Δ + 3`;
* if `sid` is already present with `v` (`assocGet tbl sid = some v`) and
  `(encV v').length ≤ (encV v).length + Δ`, the stripped stale entry offsets `(sid, v)` so
  growth is at most `2 * Δ ≤ 4 * (encSID sid).length + 2 * (encV v₀).length + 2 * Δ + 3`. -/
theorem length_encList_assocSet_le {SID V : Type} [DecidableEq SID]
    (encSID : SID ↪ List Bool) (encV : V ↪ List Bool)
    (tbl : List (SID × V)) (sid : SID) (v₀ v' : V) (Δ : ℕ)
    (hnone : assocGet tbl sid = none → (encV v').length ≤ (encV v₀).length + Δ)
    (hsome : ∀ v, assocGet tbl sid = some v → (encV v').length ≤ (encV v).length + Δ) :
    (encAssocList encSID encV (assocSet tbl sid v')).length ≤
      (encAssocList encSID encV tbl).length +
        (4 * (encSID sid).length + 2 * (encV v₀).length + 2 * Δ + 3) := by
  cases hfind : tbl.find? (fun p => decide (p.1 = sid)) with
  | none =>
    have hg : assocGet tbl sid = none := by simp [assocGet, hfind]
    have hΔ := hnone hg
    have hf := length_encList_sublist (encProd encSID encV)
      (List.filter_sublist (l := tbl) (p := fun p => !decide (p.1 = sid)))
    simp only [encAssocList, assocSet, length_encList, List.map_cons, List.sum_cons,
      length_encProd] at hf ⊢
    omega
  | some p =>
    have hmem : p ∈ tbl := List.mem_of_find?_eq_some hfind
    have hp1 : p.1 = sid := by simpa using List.find?_some hfind
    have hneg : (!decide (p.1 = sid)) = false := by simp [hp1]
    have hg : assocGet tbl sid = some p.2 := by simp [assocGet, hfind]
    have hΔ := hsome p.2 hg
    have hf := length_encList_filter_add_le (encProd encSID encV)
      (fun q => !decide (q.1 = sid)) hmem hneg
    simp only [encAssocList, assocSet, length_encList, List.map_cons, List.sum_cons,
      length_encProd, hp1] at hf ⊢
    omega

/-- `assocGet` is uniformly computable in polynomial time. -/
theorem computable_assocGet {SID V Γ : Type} [DecidableEq SID]
    {encSID : SID ↪ List Bool} {encV : V ↪ List Bool} {encIn : Γ ↪ List Bool}
    {tbl : Γ → List (SID × V)} {sid : Γ → SID}
    (htbl : ComputableInPolyTime tbl encIn (encAssocList encSID encV))
    (hsid : ComputableInPolyTime sid encIn encSID) :
    ComputableInPolyTime (fun x => assocGet (tbl x) (sid x)) encIn (encSilentOption encV) := by
  have hfind : ComputableInPolyTime
      (fun x => (tbl x).find? (fun p => decide (p.1 = sid x))) encIn
      (encSilentOption (encProd encSID encV)) := by
    refine ComputableInPolyTime.findWithInput htbl ?_
    fun_prop
  change ComputableInPolyTime
    (fun x => ((tbl x).find? (fun p => decide (p.1 = sid x))).map Prod.snd) encIn
    (encSilentOption encV)
  fun_prop

/-- `assocSet` is uniformly computable in polynomial time. -/
theorem computable_assocSet {SID V Γ : Type} [DecidableEq SID]
    {encSID : SID ↪ List Bool} {encV : V ↪ List Bool} {encIn : Γ ↪ List Bool}
    {tbl : Γ → List (SID × V)} {sid : Γ → SID} {val : Γ → V}
    (htbl : ComputableInPolyTime tbl encIn (encAssocList encSID encV))
    (hsid : ComputableInPolyTime sid encIn encSID)
    (hval : ComputableInPolyTime val encIn encV) :
    ComputableInPolyTime (fun x => assocSet (tbl x) (sid x) (val x)) encIn
      (encAssocList encSID encV) := by
  have hfilt : ComputableInPolyTime
      (fun x => (tbl x).filter (fun p => !decide (p.1 = sid x))) encIn
      (encList (encProd encSID encV)) := by
    refine ComputableInPolyTime.filterWithInput htbl ?_
    fun_prop
  exact ComputableInPolyTime.cons (encProd encSID encV) |>.comp ((hsid.prod hval).prod hfilt)

/-- `routedNetSID` on multi-session routed duplex queries is computable in polynomial time. -/
theorem computable_routedNetSID {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) :
    ComputableInPolyTime
      (routedNetSID : RoutedNetQ 2 (SubSessionInput SID AuthInput)
        (SubSessionBackdoor SID DuplexBackdoor) → SID)
      (duplexMultiNetPort sidDecoder).query encSID := by
  let pP := (duplexMultiPartyPort sidDecoder).query
  let pB := (duplexMultiBackdoorPort sidDecoder).query
  have hL : ComputableInPolyTime (fun q : Fin 2 × SubSessionInput SID AuthInput => q.2.ssid)
      pP encSID := by
    change ComputableInPolyTime
      (fun q : Fin 2 × SubSessionInput SID AuthInput => q.2.ssid)
      (encProd (encFinEnum (Fin 2))
        (encSubSessionInput SID AuthInput encSID authInputPort.query)) encSID
    fun_prop
  have hR : ComputableInPolyTime (fun q : SubSessionBackdoor SID DuplexBackdoor => q.ssid)
      pB encSID := by
    change ComputableInPolyTime (fun q : SubSessionBackdoor SID DuplexBackdoor => q.ssid)
      (encSubSessionBackdoor SID DuplexBackdoor encSID duplexBackdoorPort.query) encSID
    fun_prop
  exact (ComputableInPolyTime.sumElim hL hR).of_enc_eq fun q => by cases q <;> rfl

/-- `routedNetToSingle` on multi-session routed duplex queries is computable in polynomial time. -/
theorem computable_routedNetToSingle {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) :
    ComputableInPolyTime
      (routedNetToSingle : RoutedNetQ 2 (SubSessionInput SID AuthInput)
        (SubSessionBackdoor SID DuplexBackdoor) → RoutedNetQ 2 AuthInput DuplexBackdoor)
      (duplexMultiNetPort sidDecoder).query duplexNetPort.query := by
  let pP := (duplexMultiPartyPort sidDecoder).query
  let pB := (duplexMultiBackdoorPort sidDecoder).query
  have hL : ComputableInPolyTime
      (fun q : Fin 2 × SubSessionInput SID AuthInput => (q.1, q.2.input))
      pP duplexPartyPort.query := by
    rw [duplexPartyPort_query_eq]
    change ComputableInPolyTime
      (fun q : Fin 2 × SubSessionInput SID AuthInput => (q.1, q.2.input))
      (encProd (encFinEnum (Fin 2))
        (encSubSessionInput SID AuthInput encSID authInputPort.query))
      (encProd (encFinEnum (Fin 2)) encAuthInput)
    rw [authInputPort_query]
    fun_prop
  have hR : ComputableInPolyTime
      (fun q : SubSessionBackdoor SID DuplexBackdoor => q.query)
      pB duplexBackdoorPort.query := by
    change ComputableInPolyTime (fun q : SubSessionBackdoor SID DuplexBackdoor => q.query)
      (encSubSessionBackdoor SID DuplexBackdoor encSID duplexBackdoorPort.query)
      duplexBackdoorPort.query
    fun_prop
  have hR_sum :=
    (ComputableInPolyTime.sumInr duplexPartyPort.query duplexBackdoorPort.query).comp hR
  exact (ComputableInPolyTime.sumElim
    ((ComputableInPolyTime.sumInl duplexPartyPort.query duplexBackdoorPort.query).comp hL)
    hR_sum).of_enc_eq fun q => by cases q <;> rfl

end Cslib.Crypto.Protocols.UC
