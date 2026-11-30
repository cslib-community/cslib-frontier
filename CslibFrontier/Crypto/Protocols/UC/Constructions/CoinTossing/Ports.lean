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
`Sum`, and `Prod` words through one explicit `Equiv`, deriving its encoder by composition with the
representation encoding and its total decoder by passing both directions to `Decoder.map`. Every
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
  let eqIn : CoinTossInput ≃ Bool := {
    toFun := fun
      | .toss => false
      | .query => true
    invFun := fun
      | false => .toss
      | true => .query
    left_inv := by rintro (_ | _) <;> rfl
    right_inv := by rintro (_ | _) <;> rfl
  }
  let eqOut : CoinTossOutput ≃ Option Bool := {
    toFun := fun
      | .abort => none
      | .coin b => some b
    invFun := fun
      | none => .abort
      | some b => .coin b
    left_inv := by rintro (_ | _) <;> rfl
    right_inv := by rintro (_ | _) <;> rfl
  }
  WordPort.party {
    query := eqIn.toEmbedding.trans encBool
    queryDecoder := Decoder.bool.map eqIn.symm eqIn eqIn.symm_apply_apply (fun _ => by simp)
    reply := eqOut.toEmbedding.trans (encOption encBool)
    replyDecoder :=
      (Decoder.option Decoder.bool).map eqOut.symm eqOut eqOut.symm_apply_apply (fun _ => by simp)
  }

/-- Certified binary word presentation of the pull-based `fcoin` backdoor port
`CoinTossBackdoor → Option CoinTossStatus` in the static-corruption, two-party word model (#8377,
#5293; not ITM UC [Canetti2020]). Encodes the five `CoinTossBackdoor` constructors via
`Option (Bool ⊕ Bool)` and `CoinTossStatus` via `Bool × (Bool × Option Bool)`. -/
@[expose] def coinTossBackPort : WordPort CoinTossBackdoor (Option CoinTossStatus) :=
  let eqQ : CoinTossBackdoor ≃ Option (Bool ⊕ Bool) := {
    toFun := fun
      | .query => none
      | .deliver0 => some (.inl false)
      | .deliver1 => some (.inl true)
      | .abort0 => some (.inr false)
      | .abort1 => some (.inr true)
    invFun := fun
      | none => .query
      | some (.inl false) => .deliver0
      | some (.inl true) => .deliver1
      | some (.inr false) => .abort0
      | some (.inr true) => .abort1
    left_inv := by rintro (_ | _ | _ | _ | _) <;> rfl
    right_inv := by rintro (_ | (_ | _) | (_ | _)) <;> rfl
  }
  let eqSt : CoinTossStatus ≃ Bool × Bool × Option Bool := {
    toFun := fun st => (st.started0, st.started1, st.coin)
    invFun := fun (started0, started1, coin) => ⟨started0, started1, coin⟩
    left_inv := fun ⟨_, _, _⟩ => rfl
    right_inv := fun ⟨_, _, _⟩ => rfl
  }
  let encSt := eqSt.toEmbedding.trans (encPair encBool (encPair encBool (encOption encBool)))
  let decSt : Decoder encSt :=
    (Decoder.pair Decoder.bool (Decoder.pair Decoder.bool (Decoder.option Decoder.bool))).map
      eqSt.symm eqSt eqSt.symm_apply_apply (fun _ => by simp [encSt])
  { query := eqQ.toEmbedding.trans (encOption (encSum encBool encBool))
    queryDecoder := (Decoder.option (Decoder.sum Decoder.bool Decoder.bool)).map
      eqQ.symm eqQ eqQ.symm_apply_apply (fun _ => by simp)
    reply := encOption encSt
    replyDecoder := Decoder.option decSt }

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
  let eqRawQ : CoinTossNetQ ≃ Option (Bool ⊕ Bool) := {
    toFun := fun
      | .readBit => none
      | .deliverBit b => some (.inl b)
      | .abort0 => some (.inr false)
      | .abort1 => some (.inr true)
    invFun := fun
      | none => .readBit
      | some (.inl b) => .deliverBit b
      | some (.inr false) => .abort0
      | some (.inr true) => .abort1
    left_inv := by rintro (_ | _ | _ | _) <;> rfl
    right_inv := by rintro (_ | _ | (_ | _)) <;> rfl
  }
  let eqRawR : CoinTossNetR ≃ Option (Option Bool) := {
    toFun := fun
      | .ack => none
      | .bitMsg o => some o
    invFun := fun
      | none => .ack
      | some o => .bitMsg o
    left_inv := by rintro (_ | _) <;> rfl
    right_inv := by rintro (_ | _) <;> rfl
  }
  let rawPort : WordPort CoinTossNetQ CoinTossNetR := {
    query := eqRawQ.toEmbedding.trans (encOption (encSum encBool encBool))
    queryDecoder := (Decoder.option (Decoder.sum Decoder.bool Decoder.bool)).map
      eqRawQ.symm eqRawQ eqRawQ.symm_apply_apply (fun _ => by simp)
    reply := eqRawR.toEmbedding.trans (encOption (encOption encBool))
    replyDecoder := (Decoder.option (Decoder.option Decoder.bool)).map
      eqRawR.symm eqRawR eqRawR.symm_apply_apply (fun _ => by simp)
  }
  let eqComIn : CommitmentInput ≃ Bool ⊕ Bool := {
    toFun := fun
      | .commit b => .inl b
      | .openCom => .inr false
      | .query => .inr true
    invFun := fun
      | .inl b => .commit b
      | .inr false => .openCom
      | .inr true => .query
    left_inv := by rintro (_ | _ | _) <;> rfl
    right_inv := by rintro (_ | (_ | _)) <;> rfl
  }
  let eqComOut : CommitmentOutput ≃ Option Bool := {
    toFun := fun
      | .receipt => none
      | .opened b => some b
    invFun := fun
      | none => .receipt
      | some b => .opened b
    left_inv := by rintro (_ | _) <;> rfl
    right_inv := by rintro (_ | _) <;> rfl
  }
  let encComOut := eqComOut.toEmbedding.trans (encOption encBool)
  let decComOut : Decoder encComOut :=
    (Decoder.option Decoder.bool).map eqComOut.symm eqComOut eqComOut.symm_apply_apply
      (fun _ => by simp [encComOut])
  let comPartyPort : WordPort (Fin 2 × CommitmentInput) (Option CommitmentOutput) :=
    WordPort.party {
      query := eqComIn.toEmbedding.trans (encSum encBool encBool)
      queryDecoder := (Decoder.sum Decoder.bool Decoder.bool).map
        eqComIn.symm eqComIn eqComIn.symm_apply_apply (fun _ => by simp)
      reply := encComOut
      replyDecoder := decComOut
    }
  let eqComBack : CommitmentBackdoor ≃ Option Bool := {
    toFun := fun
      | .query => none
      | .deliverCommit => some false
      | .deliverOpen => some true
    invFun := fun
      | none => .query
      | some false => .deliverCommit
      | some true => .deliverOpen
    left_inv := by rintro (_ | _ | _) <;> rfl
    right_inv := by rintro (_ | (_ | _)) <;> rfl
  }
  let comBackPort : WordPort CommitmentBackdoor (Option CommitmentOutput) := {
    query := eqComBack.toEmbedding.trans (encOption encBool)
    queryDecoder := (Decoder.option Decoder.bool).map
      eqComBack.symm eqComBack eqComBack.symm_apply_apply (fun _ => by simp)
    reply := encOption encComOut
    replyDecoder := Decoder.option decComOut
  }
  WordPort.sum coinTossPartyPort
    (WordPort.sum rawPort (WordPort.sum comPartyPort comBackPort))

end Cslib.Crypto.Protocols.UC

end
