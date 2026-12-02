/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.PortCodec
import CslibFrontier.Crypto.Protocols.UC.Constructions.CoinTossing.Ports
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel.Ports

/-!
# Tests for `PortCodec` generators and bit-for-bit encoded-word preservation

Exercises `dec_structure` (including `private` and `protected` visibility), `port_equiv`,
`WordPort.{ofDecoder, ofEquiv}`, `WordCodec.{ofDecoder, computable_normalize_ofDecoder}`, and
`WordPort.isOraclePPTOn_netCall`, and checks non-tautological universal bit-for-bit encoded-word
equalities against the pre-migration literal match tables (ordinary `import`, no `import all`).
-/

public section

namespace CslibFrontierTests.Crypto.Protocols.UC.PortCodec

open Cslib Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM

/-- Sample record exercising `protected dec_structure`. -/
structure SampleRec where
  /-- Boolean flag. -/
  flag : Bool
  /-- Optional bit payload. -/
  payload : Option (List Bool)
  /-- Unary count. -/
  count : ℕ
  deriving DecidableEq

/-- Protected encoding of `SampleRec` exercising `protected dec_structure`. -/
protected dec_structure encSampleRec decSampleRec : SampleRec where
  flag : Decoder.bool, payload : (Decoder.option Decoder.bits), count : Decoder.unary

private inductive SampleTag | off | on deriving DecidableEq

private port_equiv sampleTagEquiv : SampleTag ≃ Bool where
  | .off <=> false
  | .on <=> true

example (r : SampleRec) (t : SampleTag) :
    PortCodec.decSampleRec.decode (PortCodec.encSampleRec r) = r ∧
    (WordCodec.ofDecoder PortCodec.decSampleRec).enc r =
      encProd encBool (encProd (encOption encBits) encUnary) (r.flag, r.payload, r.count) ∧
    (WordPort.ofEquiv sampleTagEquiv .bool sampleTagEquiv .bool).query t =
      encBool (match t with | .off => false | .on => true) :=
  ⟨PortCodec.decSampleRec.decode_enc r, rfl, by cases t <;> rfl⟩

example :
    ComputableInPolyTime
      (fun x : PPTParam 2 × List Bool =>
        (WordCodec.ofDecoder PortCodec.decSampleRec).enc
          ((WordCodec.ofDecoder PortCodec.decSampleRec).decode x.2))
      (encProd (encPPTParam 2) encBits) encBits ∧
    IsOraclePPTOn (Operation := Unit) encUnary encBool
      (fun n => ProbOracleComp.lowerWith (WordInterface.net (WordPort.ofDecoder .unit .bool))
        n (queryNet ())) :=
  ⟨WordCodec.computable_normalize_ofDecoder PortCodec.decSampleRec,
   (WordPort.ofDecoder .unit .bool).isOraclePPTOn_netCall
     (ComputableInPolyTime.const ()) ComputableInPolyTime.id'⟩

/-! ### Non-tautological encoded-word preservation: CoinTossing -/

example (i : Fin 2) (x : CoinTossInput) (r : Option CoinTossOutput)
    (bq : CoinTossBackdoor) (br : Option CoinTossStatus) :
    coinTossPartyPort.query (i, x) =
      encProd (encFinEnum (Fin 2)) encBool (i, match x with | .toss => false | .query => true) ∧
    coinTossPartyPort.reply r =
      encOption (encOption encBool) (r.map fun | .abort => none | .coin b => some b) ∧
    coinTossBackPort.query bq = encOption (encSum encBool encBool) (match bq with
      | .query => none | .deliver0 => some (.inl false) | .deliver1 => some (.inl true)
      | .abort0 => some (.inr false) | .abort1 => some (.inr true)) ∧
    coinTossBackPort.reply br = encOption (encProd encBool (encProd encBool (encOption encBool)))
      (br.map fun st => (st.started0, st.started1, st.coin)) :=
  ⟨by cases x <;> rfl, by rcases r with _ | (_ | _) <;> rfl,
   by cases bq <;> rfl, by cases br <;> rfl⟩

example (nq : CoinTossNetQ) (nr : CoinTossNetR) (i : Fin 2) (ci : CommitmentInput)
    (cb : CommitmentBackdoor) (co : Option CommitmentOutput) :
    coinTossRealNetPort.query (.inr (.inl nq)) =
      true :: false :: encOption (encSum encBool encBool) (match nq with
        | .readBit => none | .deliverBit b => some (.inl b)
        | .abort0 => some (.inr false) | .abort1 => some (.inr true)) ∧
    coinTossRealNetPort.reply (.inr (.inl nr)) =
      true :: false :: encOption (encOption encBool) (match nr with
        | .ack => none | .bitMsg o => some o) ∧
    coinTossRealNetPort.query (.inr (.inr (.inl (i, ci)))) =
      true :: true :: false :: encProd (encFinEnum (Fin 2)) (encSum encBool encBool)
        (i, match ci with | .commit b => .inl b | .openCom => .inr false | .query => .inr true) ∧
    coinTossRealNetPort.query (.inr (.inr (.inr cb))) =
      true :: true :: true :: encOption encBool (match cb with
        | .query => none | .deliverCommit => some false | .deliverOpen => some true) ∧
    coinTossRealNetPort.reply (.inr (.inr (.inr co))) =
      true :: true :: true :: encOption (encOption encBool)
        (co.map fun | .receipt => none | .opened b => some b) :=
  ⟨by cases nq <;> rfl, by cases nr <;> rfl, by cases ci <;> rfl,
   by cases cb <;> rfl, by rcases co with _ | (_ | _) <;> rfl⟩

/-! ### Non-tautological encoded-word preservation: OTPSecureChannel -/

example (q₁ : SmtInput) (q₂ : AuthInput) (q₃ : AuthBackdoor) (q₄ : SmtBackdoor) (r₄ : SmtStatus)
    (q₅ : KeBackdoor) :
    smtIn.query q₁ = encOption encBits (match q₁ with | .recv => none | .send m => some m) ∧
    authIn.query q₂ = encOption encBits (match q₂ with | .recv => none | .send w => some w) ∧
    authBack.query q₃ = encBool (match q₃ with | .leak => false | .release => true) ∧
    smtBack.query q₄ = encOption encBool (match q₄ with
      | .status => none | .arm => some false | .deliver => some true) ∧
    smtBack.reply r₄ = encProd encBool (encProd encBool encBool)
      (r₄.submitted, r₄.live, r₄.receiverActive) ∧
    keBack.query q₅ = encOption (encSum encBool encBits) (match q₅ with
      | .status => none
      | .deliver i => some (.inl (decide (i = 1)))
      | .setKey k => some (.inr k)) :=
  ⟨by cases q₁ <;> rfl, by cases q₂ <;> rfl, by cases q₃ <;> rfl,
   by cases q₄ <;> rfl, rfl, by cases q₅ <;> rfl⟩

end CslibFrontierTests.Crypto.Protocols.UC.PortCodec

end
