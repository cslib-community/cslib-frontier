/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.Defs
public import CslibFrontier.Crypto.Protocols.UC.WordInterface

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

* `Cslib.Crypto.Protocols.UC.encKeGroupStatus`: `enc_structure` binary encoding of
  `KeGroupStatus F`.
* `Cslib.Crypto.Protocols.UC.keGroupInputPort`, `Cslib.Crypto.Protocols.UC.keGroupPartyPort`:
  per-party and `WordPort.party`-indexed certified party port for
  `Fin 2 × KeGroupInput → Option (F.Desc ⊕ List Bool)`.
* `Cslib.Crypto.Protocols.UC.duplexPartyPort`, `Cslib.Crypto.Protocols.UC.duplexBackdoorPort`,
  `Cslib.Crypto.Protocols.UC.duplexNetPort`: certified party, backdoor, and corruption-routed
  network ports for `fauthDuplex`.
* `Cslib.Crypto.Protocols.UC.dhRawNetPort`, `Cslib.Crypto.Protocols.UC.dhRealNetPort`: certified
  unrouted and corruption-routed network ports for `dhReal`.
* `Cslib.Crypto.Protocols.UC.keBackdoorPort`, `Cslib.Crypto.Protocols.UC.dhIdealNetPort`:
  certified backdoor and corruption-routed network ports for `fkeGroup`.

## Main results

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

/-! ### Public encodings and certified word ports -/

/-- Binary encoding of `AuthInput` (`recv ↦ []`, `send w ↦ true :: w`). -/
@[expose] def encAuthInput : AuthInput ↪ List Bool where
  toFun a := encSilentOption encBits (match a with | .recv => none | .send w => some w)
  inj' a₁ a₂ h := by
    have h' := (encSilentOption encBits).injective h
    cases a₁ <;> cases a₂ <;> simp_all

/-- Encoding length of `encAuthInput (.send w)`. -/
@[simp, scoped grind =, dhke_simps, dhkeGrind =]
theorem length_encAuthInput_send (w : List Bool) :
    (encAuthInput (.send w)).length = w.length + 1 :=
  rfl

/-- Total decoder for `encAuthInput`. -/
@[expose] def authInputDecoder : Decoder encAuthInput :=
  (Decoder.option Decoder.bits).map
    (fun o => match o with | none => .recv | some w => .send w)
    (fun x => match x with | .recv => none | .send w => some w)
    (fun x => by cases x <;> rfl) (fun o => by cases o <;> rfl)

/-- Binary encoding of `KeGroupStatus F` in declaration field order `(desc, req0, req1)` via
`encProd F.encDesc (encProd encBool encBool)`: framed `F.encDesc st.desc`, framed one-bit
`encBool st.req0 = [st.req0]`, and unframed one-bit `encBool st.req1 = [st.req1]`. -/
enc_structure encKeGroupStatus (F : DecodablePrimeOrderGroupFamily) : KeGroupStatus F where
  desc : F.encDesc, req0 : encBool, req1 : encBool

/-- Per-party `WordPort` wrapped by `keGroupPartyPort`: encodes `KeGroupInput` as one bit
(`params ↦ [false]`, `key ↦ [true]`) and `F.Desc ⊕ List Bool` via `encSum F.encDesc encBits`
(`false :: F.encDesc d` for `.inl d`, `true :: k` for `.inr k`). -/
@[expose] def keGroupInputPort (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) : WordPort KeGroupInput (F.Desc ⊕ List Bool) where
  query :=
    { toFun := fun x => encBool (match x with | .params => false | .key => true)
      inj' := fun a₁ a₂ h => by
        have hb := encBool.injective h
        cases a₁ <;> cases a₂ <;> simp_all }
  queryDecoder :=
    Decoder.bool.map (fun b => if b then .key else .params)
      (fun x => match x with | .params => false | .key => true)
      (fun x => by cases x <;> rfl) (fun b => by cases b <;> rfl)
  reply := encSum F.encDesc encBits
  replyDecoder := Decoder.sum descDecoder Decoder.bits

/-- Certified party `WordPort` for `fkeGroup` and `dhReal` (`Fin 2 × KeGroupInput →
Option (F.Desc ⊕ List Bool)`), defined as `WordPort.party (keGroupInputPort F descDecoder)`.

Wire layout:
* *Query `(i, x)`*: `encProd (encFinEnum (Fin 2)) encBool (i, tag x)` — unary party index
  `encUnary i.val` (`0 ↦ []`, `1 ↦ [true]`) framed via `delimit`, followed by one unframed bit
  (`KeGroupInput.params ↦ [false]`, `KeGroupInput.key ↦ [true]`).
* *Reply `r`*: `encSilentOption (encSum F.encDesc encBits) r` — `none ↦ []`,
  `some (.inl d) ↦ true :: false :: F.encDesc d`, and `some (.inr k) ↦ true :: true :: k`. -/
abbrev keGroupPartyPort (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc) :
    WordPort (Fin 2 × KeGroupInput) (Option (F.Desc ⊕ List Bool)) :=
  WordPort.party (keGroupInputPort F descDecoder)

/-- Certified per-party `WordPort` for `AuthInput → List Bool` wrapped by `duplexPartyPort` and
multi-session duplex ports. -/
@[expose] def authInputPort : WordPort AuthInput (List Bool) where
  query := encAuthInput
  queryDecoder := authInputDecoder
  reply := encBits
  replyDecoder := Decoder.bits

/-- Certified party `WordPort` for the two-direction authenticated channel `fauthDuplex`: encodes
`Fin 2 × AuthInput` via `WordPort.party` (framed unary `encUnary i.val`, then unframed
`encSilentOption encBits` with `recv ↦ []`, `send w ↦ true :: w`) and replies `Option (List Bool)`
via `encSilentOption encBits`. -/
abbrev duplexPartyPort : WordPort (Fin 2 × AuthInput) (Option (List Bool)) :=
  WordPort.party authInputPort

/-- Certified backdoor `WordPort` for `fauthDuplex`: encodes `DuplexBackdoor` as a framed pair of
booleans `(isRelease, isPartyOne)` (`leak ↦ false`, `release ↦ true`; `0 ↦ false`, `1 ↦ true`) and
replies `Option (List Bool)` via `encSilentOption encBits`. -/
@[expose] def duplexBackdoorPort : WordPort DuplexBackdoor (Option (List Bool)) where
  query :=
    { toFun := fun q => encProd encBool encBool
        (match q with | .leak i => (false, decide (i = 1)) | .release i => (true, decide (i = 1)))
      inj' := fun a₁ a₂ h => by
        have hp := (encProd encBool encBool).injective h
        cases a₁ with
        | leak i => cases a₂ with
          | leak j =>
            simp only [Prod.mk.injEq, true_and] at hp
            congr 1
            fin_cases i <;> fin_cases j <;> simp_all
          | release j => simp only [Prod.mk.injEq, Bool.false_eq_true, false_and] at hp
        | release i => cases a₂ with
          | leak j => simp only [Prod.mk.injEq, Bool.true_eq_false, false_and] at hp
          | release j =>
            simp only [Prod.mk.injEq, true_and] at hp
            congr 1
            fin_cases i <;> fin_cases j <;> simp_all }
  queryDecoder :=
    (Decoder.pair Decoder.bool Decoder.bool).map
      (fun p => if p.1 then .release (if p.2 then 1 else 0) else .leak (if p.2 then 1 else 0))
      (fun q => match q with
        | .leak i => (false, decide (i = 1))
        | .release i => (true, decide (i = 1)))
      (fun q => by cases q with | leak i | release i => fin_cases i <;> rfl)
      (fun ⟨k, b⟩ => by cases k <;> cases b <;> rfl)
  reply := encSilentOption encBits
  replyDecoder := Decoder.option Decoder.bits

/-- Certified corruption-routed network `WordPort` for `fauthDuplex`, built as the disjoint sum
`WordPort.sum duplexPartyPort duplexBackdoorPort` (`false :: ...` for routed party queries,
`true :: ...` for backdoor queries). -/
abbrev duplexNetPort : WordPort (RoutedNetQ 2 AuthInput DuplexBackdoor)
    (RoutedNetR (List Bool) (Option (List Bool))) :=
  WordPort.sum duplexPartyPort duplexBackdoorPort

/-- Certified unrouted network `WordPort` for `dhReal` (`DhNetQ → DhNetR F`): left branch
(`false :: ...`) carries the parameter-read query `Unit → Option F.Desc` (`encUnit ↦ []`,
`encSilentOption F.encDesc`), and right branch (`true :: ...`) carries `duplexNetPort`. -/
@[expose] def dhRawNetPort (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc) :
    WordPort DhNetQ (DhNetR F) :=
  WordPort.sum
    { query := encUnit
      queryDecoder := Decoder.unit
      reply := encSilentOption F.encDesc
      replyDecoder := Decoder.option descDecoder }
    duplexNetPort

/-- Certified corruption-routed network `WordPort` for `dhReal` (`DhRealQ → DhRealR F`), built as
the disjoint sum of `keGroupPartyPort` and `dhRawNetPort`. -/
abbrev dhRealNetPort (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) : WordPort DhRealQ (DhRealR F) :=
  WordPort.sum (keGroupPartyPort F descDecoder) (dhRawNetPort F descDecoder)

/-- Certified backdoor `WordPort` for `fkeGroup` (`KeBackdoor → KeGroupStatus F`).

Wire layout:
* *Query `q`*: `encSum encUnit (encSum encBool encBits)` — `KeBackdoor.status ↦ [false]`,
  `KeBackdoor.deliver i ↦ [true, false, decide (i = 1)]` (one-bit party tag), and
  `KeBackdoor.setKey k ↦ true :: true :: k` (unframed raw bit-string `k`).
* *Reply `st`*: `encKeGroupStatus F st`, i.e.,
  `encProd F.encDesc (encProd encBool encBool) (st.desc, st.req0, st.req1)` — framed
  `F.encDesc st.desc`, framed one-bit `[st.req0]`, and unframed one-bit `[st.req1]`. -/
@[expose] def keBackdoorPort (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) : WordPort KeBackdoor (KeGroupStatus F) where
  query :=
    { toFun := fun q => encSum encUnit (encSum encBool encBits)
        (match q with
          | .status => .inl ()
          | .deliver i => .inr (.inl (decide (i = 1)))
          | .setKey k => .inr (.inr k))
      inj' := fun a₁ a₂ h => by
        have hs := (encSum encUnit (encSum encBool encBits)).injective h
        cases a₁ with
        | status => cases a₂ <;> simp_all
        | deliver i => cases a₂ with
          | deliver j =>
            simp only [Sum.inr.injEq, Sum.inl.injEq] at hs
            congr 1
            fin_cases i <;> fin_cases j <;> simp_all
          | _ => simp_all
        | setKey k₁ => cases a₂ with
          | setKey k₂ =>
            simp only [Sum.inr.injEq] at hs
            exact congrArg _ hs
          | _ => simp_all }
  queryDecoder :=
    (Decoder.sum Decoder.unit (Decoder.sum Decoder.bool Decoder.bits)).map
      (fun s => match s with
        | .inl () => .status
        | .inr (.inl b) => .deliver (if b then 1 else 0)
        | .inr (.inr k) => .setKey k)
      (fun q => match q with
        | .status => .inl ()
        | .deliver i => .inr (.inl (decide (i = 1)))
        | .setKey k => .inr (.inr k))
      (fun q => by
        cases q with
        | status => rfl
        | deliver i => fin_cases i <;> rfl
        | setKey _ => rfl)
      (fun s => by
        rcases s with ⟨⟩ | (b | k)
        · rfl
        · cases b <;> rfl
        · rfl)
  reply := encKeGroupStatus F
  replyDecoder :=
    (Decoder.pair descDecoder (Decoder.pair Decoder.bool Decoder.bool)).map
      (fun ⟨desc, req0, req1⟩ => { desc, req0, req1 })
      (fun st => (st.desc, st.req0, st.req1))
      (fun _ => rfl) (fun ⟨_, _, _⟩ => rfl)

/-- Certified corruption-routed network `WordPort` for `fkeGroup`
(`KeGroupNetQ → KeGroupNetR F`), built as the disjoint sum of `keGroupPartyPort` and
`keBackdoorPort`. -/
abbrev dhIdealNetPort (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) : WordPort KeGroupNetQ (KeGroupNetR F) :=
  WordPort.sum (keGroupPartyPort F descDecoder) (keBackdoorPort F descDecoder)

/-! ### Port encoding equations and bounds -/

/-- Encoding equation for `keGroupPartyPort.query`. -/
@[simp, scoped grind =, dhke_simps, dhkeGrind =]
theorem keGroupPartyPort_query (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (i : Fin 2) (x : KeGroupInput) :
    (keGroupPartyPort F descDecoder).query (i, x) =
      encProd (encFinEnum (Fin 2)) encBool (i, match x with | .params => false | .key => true) := by
  cases x <;> rfl

/-- Encoding equation for `keGroupPartyPort.reply`. -/
@[simp, scoped grind =, dhke_simps, dhkeGrind =]
theorem keGroupPartyPort_reply (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (r : Option (F.Desc ⊕ List Bool)) :
    (keGroupPartyPort F descDecoder).reply r = encSilentOption (encSum F.encDesc encBits) r := by
  rfl

/-- Encoding equation for `authInputPort.query`. -/
@[simp, scoped grind =, dhke_simps, dhkeGrind =]
theorem authInputPort_query : authInputPort.query = encAuthInput := by
  rfl

/-- Encoding equation for `authInputPort.reply`. -/
@[simp, scoped grind =, dhke_simps, dhkeGrind =]
theorem authInputPort_reply : authInputPort.reply = encBits := by
  rfl

/-- Function-level query encoding equation for `duplexPartyPort`. -/
theorem duplexPartyPort_query_eq :
    duplexPartyPort.query = encProd (encFinEnum (Fin 2)) encAuthInput := by
  rfl

/-- Encoding equation for `duplexPartyPort.query`. -/
@[simp, scoped grind =, dhke_simps, dhkeGrind =]
theorem duplexPartyPort_query (i : Fin 2) (x : AuthInput) :
    duplexPartyPort.query (i, x) =
      encProd (encFinEnum (Fin 2)) (encSilentOption encBits)
        (i, match x with | .recv => none | .send w => some w) := by
  cases x <;> rfl

/-- Encoding equation for `duplexPartyPort.reply`. -/
@[simp, scoped grind =, dhke_simps, dhkeGrind =]
theorem duplexPartyPort_reply (r : Option (List Bool)) :
    duplexPartyPort.reply r = encSilentOption encBits r := by
  rfl

/-- Encoding equation for `duplexBackdoorPort.query`. -/
@[simp, scoped grind =, dhke_simps, dhkeGrind =]
theorem duplexBackdoorPort_query (q : DuplexBackdoor) :
    duplexBackdoorPort.query q =
      encProd encBool encBool
        (match q with
          | .leak i => (false, decide (i = 1))
          | .release i => (true, decide (i = 1))) := by
  cases q <;> rfl

/-- Encoding equation for `duplexBackdoorPort.reply`. -/
@[simp, scoped grind =, dhke_simps, dhkeGrind =]
theorem duplexBackdoorPort_reply (r : Option (List Bool)) :
    duplexBackdoorPort.reply r = encSilentOption encBits r := by
  rfl

/-- Encoding equation for `dhRawNetPort.query`. -/
@[simp, scoped grind =, dhke_simps, dhkeGrind =]
theorem dhRawNetPort_query (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (q : DhNetQ) :
    (dhRawNetPort F descDecoder).query q =
      encSum encUnit duplexNetPort.query q := by
  rfl

/-- Encoding equation for `dhRawNetPort.reply`. -/
@[simp, scoped grind =, dhke_simps, dhkeGrind =]
theorem dhRawNetPort_reply (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (r : DhNetR F) :
    (dhRawNetPort F descDecoder).reply r =
      encSum (encSilentOption F.encDesc) duplexNetPort.reply r := by
  rfl

/-- Encoding equation for `keBackdoorPort.query`. -/
@[simp, scoped grind =, dhke_simps, dhkeGrind =]
theorem keBackdoorPort_query (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (q : KeBackdoor) :
    (keBackdoorPort F descDecoder).query q =
      encSum encUnit (encSum encBool encBits)
        (match q with
          | .status => .inl ()
          | .deliver i => .inr (.inl (decide (i = 1)))
          | .setKey k => .inr (.inr k)) := by
  cases q <;> rfl

/-- `keBackdoorPort.reply` is `encKeGroupStatus F`. -/
@[simp, scoped grind =, dhke_simps, dhkeGrind =]
theorem keBackdoorPort_reply (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) :
    (keBackdoorPort F descDecoder).reply = encKeGroupStatus F := by
  rfl

/-- The encoded group description inside `.inr st` is no longer than its `dhIdealNetPort` reply
word. -/
theorem length_encDesc_le_dhIdealNetPort_reply (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (st : KeGroupStatus F) :
    (F.encDesc st.desc).length ≤ ((dhIdealNetPort F descDecoder).reply (.inr st)).length := by
  simp only [WordPort.sum, encSum_inr, List.length_cons, keBackdoorPort_reply]
  exact (encKeGroupStatus_desc_length_le F st).trans (Nat.le_succ _)

scoped grind_pattern length_encDesc_le_dhIdealNetPort_reply =>
  ((dhIdealNetPort F descDecoder).reply (.inr st)).length

/-- Decoding an arbitrary request word `req` through `dhRealNetPort` cannot yield a duplex `send w`
payload longer than `req`. -/
@[scoped grind →, dhkeGrind →]
theorem length_send_le_of_decode_dhRealNetPort (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (req : List Bool) (i : Fin 2) (w : List Bool)
    (h : (dhRealNetPort F descDecoder).queryDecoder.decode req = .inr (.inr (.inl (i, .send w)))) :
    w.length ≤ req.length := by
  dsimp only [dhRealNetPort, dhRawNetPort, duplexNetPort, duplexPartyPort, authInputPort,
    WordPort.sum, WordPort.party, Decoder.sum, Decoder.pair, authInputDecoder, Decoder.map,
    Decoder.option, Decoder.bits] at h
  split_ifs at h
  all_goals first
    | (cases h; done)
    | (cases h
       have h1 := length_dropDelimited_le req.tail.tail.tail
       simp only [id_eq, List.length_tail] at h1 ⊢
       omega)

end Cslib.Crypto.Protocols.UC
