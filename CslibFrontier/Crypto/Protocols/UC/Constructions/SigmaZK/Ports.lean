/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.Core
public import CslibFrontier.Crypto.Protocols.UC.WordInterface

/-!
# Certified Binary Word Ports for UC Sigma Zero-Knowledge

Port module constructing total, polynomial-time-decodable `WordPort` presentations and length lemmas
for the party, backdoor, commitment-hybrid, and routed network interfaces of `sigmaZKProtocol` and
`fzkMembership` in this library's static-corruption, two-party, single-session, pull-based word
model (#8377, #5293; no equivalence with polynomial-time ITM UC [Canetti2020] is claimed).

Each payload inductive (`ZKInput`, `ZKOutput`, `ZKBackdoor`, `ValComInput`, `ValComOutput`,
`SigmaZKNetQ`, `SigmaZKNetR`) is mapped bijectively onto nested `Bool`, `Option`, `Sum`, and `Prod`
representations via an explicit `Equiv` (reusing `CommitmentBackdoor.equivOptionBool` from
`CslibFrontier/Crypto/Protocols/UC/Functionality/Commitment.lean`), deriving its injective encoder
and total polynomial-time decoder via `Decoder.mapEquiv` from caller-supplied total `Decoder`s on
`X`, `W`, `T`, `E`, and `Z`.

Every sub-port uses `WordPort.party` and `WordPort.sum`, so `sigmaZKRealNetPort` matches the
nested sum layout of `Computational.outerNetPort` definitionally and `zkPartyPort` exposes the
decoded party index in polynomial time via `WordPort.computable_partyIndex`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.encSigmaZKVerifyIn`, `Cslib.Crypto.Protocols.UC.encSigmaZKSimIn`:
  named compound input encodings for `(cfg.proto κ).verify` and `simComp`.
* `Cslib.Crypto.Protocols.UC.zkInputPort`, `Cslib.Crypto.Protocols.UC.zkPartyPort`: per-party and
  `WordPort.party`-indexed certified party port for `Fin 2 × ZKInput X W → Option (ZKOutput X)`.
* `Cslib.Crypto.Protocols.UC.zkBackPort`, `Cslib.Crypto.Protocols.UC.zkIdealNetPort`: certified
  backdoor and routed ideal network word ports for `fzkMembership`.
* `Cslib.Crypto.Protocols.UC.valComInputPort`, `Cslib.Crypto.Protocols.UC.valComPartyPort`,
  `Cslib.Crypto.Protocols.UC.valComBackPort`, `Cslib.Crypto.Protocols.UC.valComNetPort`: certified
  party, backdoor, and routed network word ports for `fcomVal 1 E`.
* `Cslib.Crypto.Protocols.UC.sigmaZKNetPort`, `Cslib.Crypto.Protocols.UC.sigmaZKRawNetPort`,
  `Cslib.Crypto.Protocols.UC.sigmaZKRealNetPort`: certified outer, unrouted hybrid, and
  corruption-routed real network word ports for `sigmaZKProtocol`.

## References

* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001].
* [R. Canetti, *Universally Composable Security*][Canetti2020].
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

section Equivs

variable {W X T E Z : Type}

/-! ### Payload equivalences -/

/-- Bijective payload representation of `ZKInput X W` as `Option (X × W)`:
`query ↦ none`, `prove x w ↦ some (x, w)`. -/
@[expose] def ZKInput.equivOptionProd : ZKInput X W ≃ Option (X × W) where
  toFun
    | .query => none
    | .prove x w => some (x, w)
  invFun
    | none => .query
    | some (x, w) => .prove x w
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro (_ | ⟨_, _⟩) <;> rfl

/-- Bijective payload representation of `ZKOutput X` as `X`: `verified x ↦ x`. -/
@[expose] def ZKOutput.equivId : ZKOutput X ≃ X where
  toFun
    | .verified x => x
  invFun x := .verified x
  left_inv := by rintro ⟨_⟩; rfl
  right_inv _ := rfl

/-- Bijective payload representation of `ZKBackdoor X` as `Bool ⊕ X`:
`query ↦ .inl false`, `deliver ↦ .inl true`, `corruptProve x ↦ .inr x`. -/
@[expose] def ZKBackdoor.equivSum : ZKBackdoor X ≃ Bool ⊕ X where
  toFun
    | .query => .inl false
    | .deliver => .inl true
    | .corruptProve x => .inr x
  invFun
    | .inl false => .query
    | .inl true => .deliver
    | .inr x => .corruptProve x
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro ((_ | _) | _) <;> rfl

/-- Bijective payload representation of `ValComInput E` as `E ⊕ Bool`:
`commit v ↦ .inl v`, `openCom ↦ .inr false`, `query ↦ .inr true`. -/
@[expose] def ValComInput.equivSum : ValComInput E ≃ E ⊕ Bool where
  toFun
    | .commit v => .inl v
    | .openCom => .inr false
    | .query => .inr true
  invFun
    | .inl v => .commit v
    | .inr false => .openCom
    | .inr true => .query
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | (_ | _)) <;> rfl

/-- Bijective payload representation of `ValComOutput E` as `Option E`:
`receipt ↦ none`, `opened v ↦ some v`. -/
@[expose] def ValComOutput.equivOption : ValComOutput E ≃ Option E where
  toFun
    | .receipt => none
    | .opened v => some v
  invFun
    | none => .receipt
    | some v => .opened v
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro (_ | _) <;> rfl

/-- Bijective payload representation of `SigmaZKNetQ X T Z` as `Option Bool ⊕ ((X × T) ⊕ Z)`:
`initChallenge ↦ .inl none`, `readCommit ↦ .inl (some false)`, `readResp ↦ .inl (some true)`,
`deliverCommit x t ↦ .inr (.inl (x, t))`, `deliverResp z ↦ .inr (.inr z)`. -/
@[expose] def SigmaZKNetQ.equivSum : SigmaZKNetQ X T Z ≃ Option Bool ⊕ ((X × T) ⊕ Z) where
  toFun
    | .initChallenge => .inl none
    | .readCommit => .inl (some false)
    | .readResp => .inl (some true)
    | .deliverCommit x t => .inr (.inl (x, t))
    | .deliverResp z => .inr (.inr z)
  invFun
    | .inl none => .initChallenge
    | .inl (some false) => .readCommit
    | .inl (some true) => .readResp
    | .inr (.inl (x, t)) => .deliverCommit x t
    | .inr (.inr z) => .deliverResp z
  left_inv := by rintro (_ | _ | _ | _ | _) <;> rfl
  right_inv := by rintro ((_ | (_ | _)) | (⟨_, _⟩ | _)) <;> rfl

/-- Bijective payload representation of `SigmaZKNetR X T Z` as
`Option (Option (X × T) ⊕ Option Z)`: `ack ↦ none`, `commitMsg m ↦ some (.inl m)`,
`respMsg m ↦ some (.inr m)`. -/
@[expose] def SigmaZKNetR.equivOptionSum :
    SigmaZKNetR X T Z ≃ Option (Option (X × T) ⊕ Option Z) where
  toFun
    | .ack => none
    | .commitMsg m => some (.inl m)
    | .respMsg m => some (.inr m)
  invFun
    | none => .ack
    | some (.inl m) => .commitMsg m
    | some (.inr m) => .respMsg m
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | (_ | _)) <;> rfl

/-! ### Named compound input encodings -/

/-- Input encoding for `(cfg.proto κ).verify`: `(κ, (x, (t, (e, z))))` with unary `κ`. -/
abbrev encSigmaZKVerifyIn (encX : X ↪ List Bool) (encT : T ↪ List Bool)
    (encE : E ↪ List Bool) (encZ : Z ↪ List Bool) : ℕ × X × T × E × Z ↪ List Bool :=
  encProd encUnary (encProd encX (encProd encT (encProd encE encZ)))

/-- Input encoding for `simComp`: `(κ, (x, e))` with unary `κ`. -/
abbrev encSigmaZKSimIn (encX : X ↪ List Bool) (encE : E ↪ List Bool) :
    ℕ × X × E ↪ List Bool :=
  encProd encUnary (encProd encX encE)

end Equivs

section Ports

variable {W X T E Z : Type}
  {encX : X ↪ List Bool} {encW : W ↪ List Bool} {encT : T ↪ List Bool}
  {encE : E ↪ List Bool} {encZ : Z ↪ List Bool}

/-! ### Certified binary word ports -/

/-- Per-party certified `WordPort` for `fzkMembership` and `sigmaZKProtocol`:
* *Query*: `query ↦ []`, `prove x w ↦ true :: encProd encX encW (x, w)`.
* *Reply*: `verified x ↦ encX x`. -/
@[expose] def zkInputPort (decX : Decoder encX) (decW : Decoder encW) :
    WordPort (ZKInput X W) (ZKOutput X) where
  query := ZKInput.equivOptionProd.toEmbedding.trans (encOption (encProd encX encW))
  queryDecoder := (Decoder.option (Decoder.pair decX decW)).mapEquiv ZKInput.equivOptionProd
  reply := ZKOutput.equivId.toEmbedding.trans encX
  replyDecoder := decX.mapEquiv ZKOutput.equivId

/-- Certified two-party `WordPort` for `fzkMembership` and `sigmaZKProtocol`
(`Fin 2 × ZKInput X W → Option (ZKOutput X)`), built via `WordPort.party`.

Wire layout:
* *Query `(i, inp)`*: framed unary `encUnary i.val` (`0 ↦ []`, `1 ↦ [true]`), followed by unframed
  `query ↦ []` or `prove x w ↦ true :: encProd encX encW (x, w)`.
* *Reply `r`*: `none ↦ []`, `some (.verified x) ↦ true :: encX x`. -/
abbrev zkPartyPort (decX : Decoder encX) (decW : Decoder encW) :
    WordPort (Fin 2 × ZKInput X W) (Option (ZKOutput X)) :=
  WordPort.party (zkInputPort decX decW)

/-- Certified backdoor `WordPort` for `fzkMembership` (`ZKBackdoor X → Option X`).

Wire layout:
* *Query*: `query ↦ [false, false]`, `deliver ↦ [false, true]`,
  `corruptProve x ↦ true :: encX x`.
* *Reply*: `none ↦ []`, `some x ↦ true :: encX x`. -/
@[expose] def zkBackPort (decX : Decoder encX) : WordPort (ZKBackdoor X) (Option X) where
  query := ZKBackdoor.equivSum.toEmbedding.trans (encSum encBool encX)
  queryDecoder := (Decoder.sum Decoder.bool decX).mapEquiv ZKBackdoor.equivSum
  reply := encOption encX
  replyDecoder := Decoder.option decX

/-- Certified routed ideal network `WordPort` for `fzkMembership` behind static two-party
corruption routing: `WordPort.sum (zkPartyPort decX decW) (zkBackPort decX)` (`false :: ...` for
routed party queries, `true :: ...` for backdoor queries). -/
abbrev zkIdealNetPort (decX : Decoder encX) (decW : Decoder encW) :
    WordPort (RoutedNetQ 2 (ZKInput X W) (ZKBackdoor X))
      (RoutedNetR (ZKOutput X) (Option X)) :=
  WordPort.sum (zkPartyPort decX decW) (zkBackPort decX)

/-- Per-party certified `WordPort` for `fcomVal sender E`:
* *Query*: `commit v ↦ false :: encE v`, `openCom ↦ [true, false]`, `query ↦ [true, true]`.
* *Reply*: `receipt ↦ []`, `opened v ↦ true :: encE v`. -/
@[expose] def valComInputPort (decE : Decoder encE) :
    WordPort (ValComInput E) (ValComOutput E) where
  query := ValComInput.equivSum.toEmbedding.trans (encSum encE encBool)
  queryDecoder := (Decoder.sum decE Decoder.bool).mapEquiv ValComInput.equivSum
  reply := ValComOutput.equivOption.toEmbedding.trans (encOption encE)
  replyDecoder := (Decoder.option decE).mapEquiv ValComOutput.equivOption

/-- Certified two-party `WordPort` for `fcomVal sender E`
(`Fin 2 × ValComInput E → Option (ValComOutput E)`), built via `WordPort.party`. -/
abbrev valComPartyPort (decE : Decoder encE) :
    WordPort (Fin 2 × ValComInput E) (Option (ValComOutput E)) :=
  WordPort.party (valComInputPort decE)

/-- Certified backdoor `WordPort` for `fcomVal sender E`
(`CommitmentBackdoor → Option (ValComOutput E)`).

Wire layout:
* *Query*: `query ↦ []`, `deliverCommit ↦ [true, false]`, `deliverOpen ↦ [true, true]`.
* *Reply*: `none ↦ []`, `some .receipt ↦ [true]`, `some (.opened v) ↦ true :: true :: encE v`. -/
@[expose] def valComBackPort (decE : Decoder encE) :
    WordPort CommitmentBackdoor (Option (ValComOutput E)) where
  query := CommitmentBackdoor.equivOptionBool.toEmbedding.trans (encOption encBool)
  queryDecoder := (Decoder.option Decoder.bool).mapEquiv CommitmentBackdoor.equivOptionBool
  reply := encOption (valComInputPort decE).reply
  replyDecoder := Decoder.option (valComInputPort decE).replyDecoder

/-- Certified corruption-routed network `WordPort` for `fcomVal sender E`:
`WordPort.sum (valComPartyPort decE) (valComBackPort decE)`. -/
abbrev valComNetPort (decE : Decoder encE) :
    WordPort (RoutedNetQ 2 (ValComInput E) CommitmentBackdoor)
      (RoutedNetR (ValComOutput E) (Option (ValComOutput E))) :=
  WordPort.sum (valComPartyPort decE) (valComBackPort decE)

/-- Certified outer network `WordPort` for `sigmaZKHybrid`
(`SigmaZKNetQ X T Z → SigmaZKNetR X T Z`).

Wire layout:
* *Query*: `initChallenge ↦ [false]`, `readCommit ↦ [false, true, false]`,
  `readResp ↦ [false, true, true]`, `deliverCommit x t ↦ true :: false :: encProd encX encT (x, t)`,
  `deliverResp z ↦ true :: true :: encZ z`.
* *Reply*: `ack ↦ []`, `commitMsg m ↦ true :: false :: encOption (encProd encX encT) m`,
  `respMsg m ↦ true :: true :: encOption encZ m`. -/
@[expose] def sigmaZKNetPort (decX : Decoder encX) (decT : Decoder encT) (decZ : Decoder encZ) :
    WordPort (SigmaZKNetQ X T Z) (SigmaZKNetR X T Z) where
  query := SigmaZKNetQ.equivSum.toEmbedding.trans
    (encSum (encOption encBool) (encSum (encProd encX encT) encZ))
  queryDecoder :=
    (Decoder.sum (Decoder.option Decoder.bool)
      (Decoder.sum (Decoder.pair decX decT) decZ)).mapEquiv SigmaZKNetQ.equivSum
  reply := SigmaZKNetR.equivOptionSum.toEmbedding.trans
    (encOption (encSum (encOption (encProd encX encT)) (encOption encZ)))
  replyDecoder :=
    (Decoder.option (Decoder.sum (Decoder.option (Decoder.pair decX decT))
      (Decoder.option decZ))).mapEquiv SigmaZKNetR.equivOptionSum

/-- Certified unrouted hybrid network `WordPort` for `sigmaZKProtocol`
(`SigmaZKFullNetQ X T E Z → SigmaZKFullNetR X T E Z`): left branch (`false :: ...`) carries
`sigmaZKNetPort` and right branch (`true :: ...`) carries `valComNetPort`. -/
abbrev sigmaZKRawNetPort (decX : Decoder encX) (decT : Decoder encT)
    (decE : Decoder encE) (decZ : Decoder encZ) :
    WordPort (SigmaZKFullNetQ X T E Z) (SigmaZKFullNetR X T E Z) :=
  WordPort.sum (sigmaZKNetPort decX decT decZ) (valComNetPort decE)

/-- Certified corruption-routed real network `WordPort` for `sigmaZKProtocol` in this library's
static-corruption, two-party, pull-based word model (#8377, #5293; not ITM UC [Canetti2020]).
Matches `Computational.outerNetPort (zkPartyPort decX decW) (sigmaZKNetPort decX decT decZ)
(valComPartyPort decE) (valComBackPort decE)` definitionally. -/
abbrev sigmaZKRealNetPort (decX : Decoder encX) (decW : Decoder encW)
    (decT : Decoder encT) (decE : Decoder encE) (decZ : Decoder encZ) :
    WordPort (RoutedNetQ 2 (ZKInput X W) (SigmaZKFullNetQ X T E Z))
      (RoutedNetR (ZKOutput X) (SigmaZKFullNetR X T E Z)) :=
  WordPort.sum (zkPartyPort decX decW) (sigmaZKRawNetPort decX decT decE decZ)

/-! ### Encoding-length lemmas -/

/-- Exact length of an encoded `Option (ValComOutput E)` reply. -/
@[simp] theorem length_valComPartyPort_reply (decE : Decoder encE) (o : Option (ValComOutput E)) :
    ((valComPartyPort decE).reply o).length = match o with
      | none => 0
      | some .receipt => 1
      | some (.opened v) => (encE v).length + 2 := by
  rcases o with _ | (_ | v) <;>
    simp [valComPartyPort, valComInputPort, WordPort.party, ValComOutput.equivOption]

/-- Exact length of an encoded `valComBackPort` reply. -/
@[simp] theorem length_valComBackPort_reply (decE : Decoder encE) (o : Option (ValComOutput E)) :
    ((valComBackPort decE).reply o).length = match o with
      | none => 0
      | some .receipt => 1
      | some (.opened v) => (encE v).length + 2 := by
  rcases o with _ | (_ | v) <;>
    simp [valComBackPort, valComInputPort, ValComOutput.equivOption]

/-- Exact length of an encoded `sigmaZKNetPort` reply. -/
@[simp] theorem length_sigmaZKNetPort_reply (decX : Decoder encX) (decT : Decoder encT)
    (decZ : Decoder encZ) (r : SigmaZKNetR X T Z) :
    ((sigmaZKNetPort decX decT decZ).reply r).length = match r with
      | .ack => 0
      | .commitMsg none => 2
      | .commitMsg (some (x, t)) => 2 * (encX x).length + (encT t).length + 4
      | .respMsg none => 2
      | .respMsg (some z) => (encZ z).length + 3 := by
  rcases r with (_ | ⟨x, t⟩) | (_ | z) | _ <;>
    simp [sigmaZKNetPort, SigmaZKNetR.equivOptionSum]
  omega

/-- An encoded statement inside an ideal backdoor reply is no longer than the full
`zkIdealNetPort` reply word. -/
theorem length_encX_le_zkIdealNetPort_reply (decX : Decoder encX) (decW : Decoder encW) (x : X) :
    (encX x).length ≤ ((zkIdealNetPort decX decW).reply (.inr (some x))).length := by
  simp [zkIdealNetPort, zkBackPort, WordPort.sum]; omega

/-- The encoded statement inside a `deliverCommit x t` query is no longer than the full
`sigmaZKRealNetPort` query word. -/
theorem length_encX_le_sigmaZKRealNetPort_deliverCommit (decX : Decoder encX) (decW : Decoder encW)
    (decT : Decoder encT) (decE : Decoder encE) (decZ : Decoder encZ) (x : X) (t : T) :
    (encX x).length ≤
      ((sigmaZKRealNetPort decX decW decT decE decZ).query
        (.inr (.inl (.deliverCommit x t)))).length := by
  simp only [sigmaZKRealNetPort, sigmaZKRawNetPort, sigmaZKNetPort, WordPort.sum,
    Function.Embedding.trans_apply, Equiv.coe_toEmbedding, SigmaZKNetQ.equivSum, Equiv.coe_fn_mk,
    encSum_inr, encSum_inl, List.length_cons, length_encProd]
  omega

/-- The encoded commitment inside a `deliverCommit x t` query is no longer than the full
`sigmaZKRealNetPort` query word. -/
theorem length_encT_le_sigmaZKRealNetPort_deliverCommit (decX : Decoder encX) (decW : Decoder encW)
    (decT : Decoder encT) (decE : Decoder encE) (decZ : Decoder encZ) (x : X) (t : T) :
    (encT t).length ≤
      ((sigmaZKRealNetPort decX decW decT decE decZ).query
        (.inr (.inl (.deliverCommit x t)))).length := by
  simp only [sigmaZKRealNetPort, sigmaZKRawNetPort, sigmaZKNetPort, WordPort.sum,
    Function.Embedding.trans_apply, Equiv.coe_toEmbedding, SigmaZKNetQ.equivSum, Equiv.coe_fn_mk,
    encSum_inr, encSum_inl, List.length_cons, length_encProd]
  omega

/-- The encoded committed value inside a routed `fcomVal` `commit e` query is no longer than the
full `sigmaZKRealNetPort` query word. -/
theorem length_encE_le_sigmaZKRealNetPort_commit (decX : Decoder encX) (decW : Decoder encW)
    (decT : Decoder encT) (decE : Decoder encE) (decZ : Decoder encZ) (i : Fin 2) (e : E) :
    (encE e).length ≤
      ((sigmaZKRealNetPort decX decW decT decE decZ).query
        (.inr (.inr (.inl (i, .commit e))))).length := by
  simp only [sigmaZKRealNetPort, sigmaZKRawNetPort, valComNetPort, valComPartyPort,
    valComInputPort, WordPort.sum, WordPort.party, Function.Embedding.trans_apply,
    Equiv.coe_toEmbedding, ValComInput.equivSum, Equiv.coe_fn_mk, encSum_inr, encSum_inl,
    List.length_cons, length_encProd]
  omega

end Ports

end Cslib.Crypto.Protocols.UC

end
