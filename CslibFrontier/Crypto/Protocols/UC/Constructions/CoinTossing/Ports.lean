/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.CoinTossing
public import CslibFrontier.Crypto.Protocols.UC.WordInterface

/-!
# Certified Binary Word Ports for UC Coin Tossing

Constructs total, polynomial-time-decodable `WordPort` presentations for the finite party,
backdoor, and routed network types of `coinTossProtocol` (commitment-hybrid adaptation of Blum's
coin-tossing protocol [Blum1983]) and `fcoin` in the library's static-corruption, two-party,
single-session, pull-based word model (#8377, #5293; no equivalence with ITM UC [Canetti2020] is
claimed).

Each finite message type is mapped bijectively onto a nested combination of `Bool`, `Option`,
`Sum`, and `Prod` words, inheriting total decoders and polynomial-time decoding certificates from
`Decoder.bool`, `Decoder.option`, `Decoder.sum`, `Decoder.pair`, and `Decoder.map`. Every
sub-port uses `WordPort.party` and `WordPort.sum`, so `coinTossRealNetPort` matches the sum layout
of `Computational.outerNetPort` and `coinTossPartyPort` exposes the decoded party index in
polynomial time via `WordPort.computable_partyIndex`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.coinTossPartyPort`: party-port word encoding for
  `Fin 2 × CoinTossInput → Option CoinTossOutput`.
* `Cslib.Crypto.Protocols.UC.coinTossBackPort`: ideal backdoor word encoding for
  `CoinTossBackdoor → Option CoinTossStatus`.
* `Cslib.Crypto.Protocols.UC.coinTossIdealNetPort`: routed ideal network word port for `fcoin`.
* `Cslib.Crypto.Protocols.UC.coinTossRealNetPort`: routed real network word port for
  `coinTossProtocol := compose coinTossHybrid fcom.toProtocol`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

/-- Certified binary word presentation of the two-party `CoinTossInput` / `CoinTossOutput` party
port in the static-corruption, two-party, pull-based word model (#8377, #5293; not ITM UC
[Canetti2020]). Built with `WordPort.party` over inner payload encodings `toss ↦ [false]`,
`query ↦ [true]`, `abort ↦ []`, and `coin b ↦ [true, b]`; on the exported party port, requests
include the framed unary party index (e.g. `(0, .toss) ↦ [false, false]`,
`(1, .query) ↦ [true, true, false, true]`) and replies encode `none ↦ []`, `some .abort ↦ [true]`,
and `some (.coin b) ↦ [true, true, b]`. -/
@[expose] def coinTossPartyPort :
    WordPort (Fin 2 × CoinTossInput) (Option CoinTossOutput) :=
  let encIn : CoinTossInput ↪ List Bool :=
    ⟨fun
      | .toss => encBool false
      | .query => encBool true,
      by rintro (_ | _) (_ | _) h <;> simp_all⟩
  let decIn : Decoder encIn :=
    Decoder.bool.map
      (fun b => if b then .query else .toss)
      (fun
        | .toss => false
        | .query => true)
      (by rintro (_ | _) <;> rfl)
      (by rintro (_ | _) <;> rfl)
  let encOut : CoinTossOutput ↪ List Bool :=
    ⟨fun
      | .abort => encOption encBool none
      | .coin b => encOption encBool (some b),
      by rintro (_ | _) (_ | _) h <;> simp_all⟩
  let decOut : Decoder encOut :=
    (Decoder.option Decoder.bool).map
      (fun
        | none => .abort
        | some b => .coin b)
      (fun
        | .abort => none
        | .coin b => some b)
      (by rintro (_ | _) <;> rfl)
      (by rintro (_ | _) <;> rfl)
  WordPort.party ⟨encIn, decIn, encOut, decOut⟩

/-- Certified binary word presentation of the pull-based `fcoin` backdoor port
`CoinTossBackdoor → Option CoinTossStatus` in the static-corruption, two-party word model (#8377,
#5293; not ITM UC [Canetti2020]). Encodes the five `CoinTossBackdoor` constructors via
`Option (Bool ⊕ Bool)` and `CoinTossStatus` via `Bool × (Bool × Option Bool)`. -/
@[expose] def coinTossBackPort : WordPort CoinTossBackdoor (Option CoinTossStatus) :=
  let encQBase := encOption (encSum encBool encBool)
  let encQ : CoinTossBackdoor ↪ List Bool :=
    ⟨fun
      | .query => encQBase none
      | .deliver0 => encQBase (some (.inl false))
      | .deliver1 => encQBase (some (.inl true))
      | .abort0 => encQBase (some (.inr false))
      | .abort1 => encQBase (some (.inr true)),
      by rintro (_ | _ | _ | _ | _) (_ | _ | _ | _ | _) h <;> simp_all [encQBase]⟩
  let decQ : Decoder encQ :=
    (Decoder.option (Decoder.sum Decoder.bool Decoder.bool)).map
      (fun
        | none => .query
        | some (.inl false) => .deliver0
        | some (.inl true) => .deliver1
        | some (.inr false) => .abort0
        | some (.inr true) => .abort1)
      (fun
        | .query => none
        | .deliver0 => some (.inl false)
        | .deliver1 => some (.inl true)
        | .abort0 => some (.inr false)
        | .abort1 => some (.inr true))
      (by rintro (_ | _ | _ | _ | _) <;> rfl)
      (by rintro (_ | (_ | _) | (_ | _)) <;> rfl)
  let encStBase := encPair encBool (encPair encBool (encOption encBool))
  let encSt : CoinTossStatus ↪ List Bool :=
    ⟨fun st => encStBase (st.started0, st.started1, st.coin),
      by
        rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
        have heq := encStBase.injective h
        cases heq
        rfl⟩
  let decSt : Decoder encSt :=
    (Decoder.pair Decoder.bool (Decoder.pair Decoder.bool (Decoder.option Decoder.bool))).map
      (fun (started0, started1, coin) => ⟨started0, started1, coin⟩)
      (fun st => (st.started0, st.started1, st.coin))
      (fun ⟨_, _, _⟩ => rfl)
      (fun ⟨_, _, _⟩ => rfl)
  ⟨encQ, decQ, encOption encSt, Decoder.option decSt⟩

/-- Certified routed ideal network word port for `fcoin` behind static two-party corruption routing
in the pull-based word model (#8377, #5293; not ITM UC [Canetti2020]). Formed as
`WordPort.sum coinTossPartyPort coinTossBackPort`. -/
@[expose] def coinTossIdealNetPort :
    WordPort (RoutedNetQ 2 CoinTossInput CoinTossBackdoor)
      (RoutedNetR CoinTossOutput (Option CoinTossStatus)) :=
  WordPort.sum coinTossPartyPort coinTossBackPort

/-- Certified routed real network word port for `coinTossProtocol := compose coinTossHybrid
fcom.toProtocol` in the static-corruption, two-party, pull-based word model (#8377, #5293; not ITM
UC [Canetti2020]). Matches the nested `WordPort.sum` layout of `Computational.outerNetPort`,
combining `coinTossPartyPort`, raw `CoinTossNetQ`/`CoinTossNetR`, and the routed `fcom` party and
backdoor ports. Every encoded reply has length at most `6` bits. -/
@[expose] def coinTossRealNetPort :
    WordPort (RoutedNetQ 2 CoinTossInput CoinTossFullNetQ)
      (RoutedNetR CoinTossOutput CoinTossFullNetR) :=
  let encRawQBase := encOption (encSum encBool encBool)
  let encRawQ : CoinTossNetQ ↪ List Bool :=
    ⟨fun
      | .readBit => encRawQBase none
      | .deliverBit b => encRawQBase (some (.inl b))
      | .abort0 => encRawQBase (some (.inr false))
      | .abort1 => encRawQBase (some (.inr true)),
      by rintro (_ | _ | _ | _) (_ | _ | _ | _) h <;> simp_all [encRawQBase]⟩
  let decRawQ : Decoder encRawQ :=
    (Decoder.option (Decoder.sum Decoder.bool Decoder.bool)).map
      (fun
        | none => .readBit
        | some (.inl b) => .deliverBit b
        | some (.inr false) => .abort0
        | some (.inr true) => .abort1)
      (fun
        | .readBit => none
        | .deliverBit b => some (.inl b)
        | .abort0 => some (.inr false)
        | .abort1 => some (.inr true))
      (by rintro (_ | _ | _ | _) <;> rfl)
      (by rintro (_ | _ | (_ | _)) <;> rfl)
  let encRawRBase := encOption (encOption encBool)
  let encRawR : CoinTossNetR ↪ List Bool :=
    ⟨fun
      | .ack => encRawRBase none
      | .bitMsg o => encRawRBase (some o),
      by rintro (_ | _) (_ | _) h <;> simp_all [encRawRBase]⟩
  let decRawR : Decoder encRawR :=
    (Decoder.option (Decoder.option Decoder.bool)).map
      (fun
        | none => .ack
        | some o => .bitMsg o)
      (fun
        | .ack => none
        | .bitMsg o => some o)
      (by rintro (_ | _) <;> rfl)
      (by rintro (_ | _) <;> rfl)
  let rawPort : WordPort CoinTossNetQ CoinTossNetR := ⟨encRawQ, decRawQ, encRawR, decRawR⟩
  let encComInBase := encSum encBool encBool
  let encComIn : CommitmentInput ↪ List Bool :=
    ⟨fun
      | .commit b => encComInBase (.inl b)
      | .openCom => encComInBase (.inr false)
      | .query => encComInBase (.inr true),
      by rintro (_ | _ | _) (_ | _ | _) h <;> simp_all [encComInBase]⟩
  let decComIn : Decoder encComIn :=
    (Decoder.sum Decoder.bool Decoder.bool).map
      (fun
        | .inl b => .commit b
        | .inr false => .openCom
        | .inr true => .query)
      (fun
        | .commit b => .inl b
        | .openCom => .inr false
        | .query => .inr true)
      (by rintro (_ | _ | _) <;> rfl)
      (by rintro (_ | (_ | _)) <;> rfl)
  let encComOut : CommitmentOutput ↪ List Bool :=
    ⟨fun
      | .receipt => encOption encBool none
      | .opened b => encOption encBool (some b),
      by rintro (_ | _) (_ | _) h <;> simp_all⟩
  let decComOut : Decoder encComOut :=
    (Decoder.option Decoder.bool).map
      (fun
        | none => .receipt
        | some b => .opened b)
      (fun
        | .receipt => none
        | .opened b => some b)
      (by rintro (_ | _) <;> rfl)
      (by rintro (_ | _) <;> rfl)
  let comPartyPort : WordPort (Fin 2 × CommitmentInput) (Option CommitmentOutput) :=
    WordPort.party ⟨encComIn, decComIn, encComOut, decComOut⟩
  let encComBack : CommitmentBackdoor ↪ List Bool :=
    ⟨fun
      | .query => encOption encBool none
      | .deliverCommit => encOption encBool (some false)
      | .deliverOpen => encOption encBool (some true),
      by rintro (_ | _ | _) (_ | _ | _) h <;> simp_all⟩
  let decComBack : Decoder encComBack :=
    (Decoder.option Decoder.bool).map
      (fun
        | none => .query
        | some false => .deliverCommit
        | some true => .deliverOpen)
      (fun
        | .query => none
        | .deliverCommit => some false
        | .deliverOpen => some true)
      (by rintro (_ | _ | _) <;> rfl)
      (by rintro (_ | (_ | _)) <;> rfl)
  let comBackPort : WordPort CommitmentBackdoor (Option CommitmentOutput) :=
    ⟨encComBack, decComBack, encOption encComOut, Decoder.option decComOut⟩
  WordPort.sum coinTossPartyPort
    (WordPort.sum rawPort (WordPort.sum comPartyPort comBackPort))

end Cslib.Crypto.Protocols.UC

end
