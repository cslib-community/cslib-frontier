/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.PortCodec
import CslibFrontier.Crypto.Protocols.UC.Constructions.CoinTossing.Ports
import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Ports
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel.Ports
import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.Ports
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.Ports
import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthenticatedEncryption
import CslibFrontier.Crypto.Protocols.UC.Functionality.PKE

/-!
# Tests for `PortCodec` generators and bit-for-bit encoded-word preservation

Exercises `dec_structure`, `dec_inductive`, `port_equiv`, and `WordPort.{ofDecoder, ofEquiv}`, and
checks non-tautological universal bit-for-bit encoded-word equalities against the pre-migration
literal match tables (ordinary `import`, no `import all`).
-/

public section

namespace CslibFrontierTests.Crypto.Protocols.UC.PortCodec

open Cslib Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM

/-- Sample record exercising `dec_structure`. -/
structure SampleRec where
  /-- Boolean flag. -/
  flag : Bool
  /-- Optional bit payload. -/
  payload : Option (List Bool)
  /-- Unary count. -/
  count : ℕ
  deriving DecidableEq

/-- Encoding of `SampleRec` exercising `dec_structure`. -/
dec_structure encSampleRec decSampleRec : SampleRec where
  flag : Decoder.bool, payload : (Decoder.option Decoder.bits), count : Decoder.unary

private inductive SampleTag | off | on deriving DecidableEq

private port_equiv sampleTagEquiv : SampleTag ≃ Bool where
  | .off <=> false
  | .on <=> true

example (r : SampleRec) (t : SampleTag) :
    (WordCodec.ofDecoder decSampleRec).enc r =
      encProd encBool (encProd (encOption encBits) encUnary) (r.flag, r.payload, r.count) ∧
    (WordPort.ofEquiv sampleTagEquiv .bool sampleTagEquiv .bool).query t =
      encBool (match t with | .off => false | .on => true) :=
  ⟨rfl, by cases t <;> rfl⟩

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

/-! ### `dec_inductive` smoke test and non-tautological preservation: UCSignature -/

/-- Sample inductive type exercising `dec_inductive`. -/
inductive SampleMsg
  | ping | send (tag : Bool) (data : List Bool) | ack
  deriving DecidableEq

/-- Encoded sample message exercising `dec_inductive`. -/
dec_inductive encSampleMsg decSampleMsg sampleMsgEquiv : SampleMsg where
  | ping | send : Decoder.bool, Decoder.bits | ack

example (m : SampleMsg) :
    encSampleMsg (sampleMsgEquiv.symm (sampleMsgEquiv m)) = encSampleMsg m ∧
    encSampleMsg .ping = [false] ∧
    encSampleMsg (.send true [false]) = [true, false, true, true, false, false] ∧
    encSampleMsg .ack = [true, true] :=
  ⟨by simp, rfl, rfl, rfl⟩

example (q : SigInput) (r : SigOutput) (t : SigNetQ) (bq : SigBackQ) (br : SigBackR)
    (slots : SigSlots) :
    sigIOPort.query q = encSum encUnit (encSum encUnit (encSum encBits (encSum encUnit
      (encSum (encProd encBits (encProd encBits encBits)) encUnit)))) (match q with
        | .keyGen => .inl () | .pollKey => .inr (.inl ())
        | .sign msg => .inr (.inr (.inl msg)) | .pollSign => .inr (.inr (.inr (.inl ())))
        | .verify pk msg sig => .inr (.inr (.inr (.inr (.inl (pk, msg, sig)))))
        | .pollVerify => .inr (.inr (.inr (.inr (.inr ()))))) ∧
    sigIOPort.reply r = encSum encBits (encSum encBits encBool) (match r with
      | .key pk => .inl pk | .signature sig => .inr (.inl sig)
      | .verified ok => .inr (.inr ok)) ∧
    sigTickPort.query t = encSum encUnit (encSum encUnit encUnit) (match t with
      | .tickKeyGen => .inl () | .tickSign => .inr (.inl ())
      | .tickVerify => .inr (.inr ())) ∧
    sigBackPort.query bq = encSum encUnit (encSum encBits (encSum encUnit (encSum encBits
      (encSum encUnit encBool)))) (match bq with
        | .pollKeyGen => .inl () | .deliverKeyGen pk => .inr (.inl pk)
        | .pollSign => .inr (.inr (.inl ())) | .deliverSign sig => .inr (.inr (.inr (.inl sig)))
        | .pollVerify => .inr (.inr (.inr (.inr (.inl ()))))
        | .deliverVerify ok => .inr (.inr (.inr (.inr (.inr ok))))) ∧
    sigBackPort.reply br = encSum encBool (encSum (encOption encBits)
      (encSum (encOption (encProd encBits (encProd encBits encBits))) encUnit)) (match br with
        | .keyGenPending pending => .inl pending | .signPending msg => .inr (.inl msg)
        | .verifyPending req => .inr (.inr (.inl req)) | .ack => .inr (.inr (.inr ()))) ∧
    encSigSlots slots = encProd encBool (encProd (encOption encBits) (encProd (encOption encBits)
      (encProd (encOption (encProd encBits (encProd encBits encBits))) (encOption encBool))))
      (slots.keyGenPending, slots.pendingSign, slots.sigOut, slots.pendingVerify,
        slots.verifyOut) :=
  ⟨by cases q <;> rfl, by cases r <;> rfl, by cases t <;> rfl,
   by cases bq <;> rfl, by cases br <;> rfl, rfl⟩

/-! ### Non-tautological encoded-word preservation: AuthenticatedEncryption and PKE -/

example (q : AEInput) (nq : AENetQ) (p : AEBackPending) (bq : AEBackQ) (br : AEBackR) :
    aeInputPort.query q = encSum encBits encUnit (match q with
      | .send m => .inl m | .poll => .inr ()) ∧
    aeNetPort.query nq = encSum encUnit (encSum encBits encUnit) (match nq with
      | .deliverSend => .inl () | .deliverRecv c => .inr (.inl c)
      | .getKey => .inr (.inr ())) ∧
    encAEBackPending p = encSum encUnary encBits (match p with
      | .leakage len => .inl len | .plaintext m => .inr m) ∧
    aeBackPort.query bq = encSum encUnit (encSum encBits (encProd encBits (encOption encBits)))
      (match bq with
        | .readPendingSend => .inl () | .deliverSend c => .inr (.inl c)
        | .deliverRecv c m? => .inr (.inr (c, m?))) ∧
    aeBackPort.reply br = encSum (encOption encAEBackPending) encUnit (match br with
      | .pendingSend p? => .inl p? | .ack => .inr ()) :=
  ⟨by cases q <;> rfl, by cases nq <;> rfl, by cases p <;> rfl,
   by cases bq <;> rfl, by cases br <;> rfl⟩

example (q : PKEInput) (r : PKEOutput) (nq : PKENetQ) (p0 : PKEBackPending0)
    (bq : PKEBackQ) (br : PKEBackR) :
    pkeInputPort.query q = encSum encUnit (encSum (encProd encBits encBits)
      (encSum encBits encUnit)) (match q with
        | .keyGen => .inl () | .encrypt pk m => .inr (.inl (pk, m))
        | .decrypt c => .inr (.inr (.inl c)) | .poll => .inr (.inr (.inr ()))) ∧
    pkeInputPort.reply r = encSum encBits (encSum encBits (encOption encBits)) (match r with
      | .publicKey pk => .inl pk | .ciphertext c => .inr (.inl c)
      | .plaintext m? => .inr (.inr m?)) ∧
    pkeNetPort.query nq = encBool (match nq with | .deliver0 => false | .deliver1 => true) ∧
    encPKEBackPending0 p0 = encSum encUnit (encSum encBits encUnit) (match p0 with
      | .keyGen => .inl () | .decrypt c => .inr (.inl c)
      | .decryptRecorded => .inr (.inr ())) ∧
    pkeBackPort.query bq = encSum encUnit (encSum encUnit (encSum encBits
      (encSum encBits (encOption encBits)))) (match bq with
        | .readPending0 => .inl () | .readPending1 => .inr (.inl ())
        | .deliverKeyGen pk => .inr (.inr (.inl pk))
        | .deliverEncrypt c => .inr (.inr (.inr (.inl c)))
        | .deliverDecrypt m? => .inr (.inr (.inr (.inr m?)))) ∧
    pkeBackPort.reply br = encSum (encOption encPKEBackPending0)
      (encSum (encOption (encProd encBits encBits)) encUnit) (match br with
        | .pending0 p? => .inl p? | .pending1 p? => .inr (.inl p?)
        | .ack => .inr (.inr ())) :=
  ⟨by cases q <;> rfl, by cases r <;> rfl, by cases nq <;> rfl,
   by cases p0 <;> rfl, by cases bq <;> rfl, by cases br <;> rfl⟩

/-! ### Non-tautological encoded-word preservation: JointStateSignature and ROCommitment -/

example (m : ℕ) [NeZero m] (x : SubSessionInput (Fin m) SigInput) (t : JucNetQ m)
    (b : SubSessionBackdoor (Fin m) SigBackQ) :
    (jucIOPort m).query x = encProd (encFinEnum (Fin m)) sigIOPort.query (x.ssid, x.input) ∧
    (jucTickPort m).query t = encSum (encProd (encFinEnum (Fin m)) encUnit)
      (encProd (encFinEnum (Fin 2)) (encProd (encFinEnum (Fin m)) encUnit)) (match t with
        | .key j => .inl (j, ()) | .submit i j => .inr (i, j, ())) ∧
    (jucBackPort m).query b = encProd (encFinEnum (Fin m)) sigBackPort.query (b.ssid, b.query) :=
  ⟨rfl, by cases t <;> rfl, rfl⟩

example (ci : CommitmentInput) (co : CommitmentOutput) (cb : CommitmentBackdoor)
    (rq : ROCommitQuery) (nq : ROCommitNetQ) (nr : ROCommitNetR) :
    comInputPort.query ci = encSum encBool encBool (match ci with
      | .commit b => .inl b | .openCom => .inr false | .query => .inr true) ∧
    comInputPort.reply co = encOption encBool (match co with
      | .receipt => none | .opened b => some b) ∧
    comBackPort.query cb = encOption encBool (match cb with
      | .query => none | .deliverCommit => some false | .deliverOpen => some true) ∧
    roQueryPort.query rq = encProd encBool encNat rq ∧
    roCommitRawNetPort.query nq = encSum encBool (encSum encNat encROCommitQuery) (match nq with
      | .readCommit => .inl false | .readOpen => .inl true
      | .deliverCommit c => .inr (.inl c) | .deliverOpen o => .inr (.inr o)) ∧
    roCommitRawNetPort.reply nr =
      encOption (encSum (encOption encNat) (encOption encROCommitQuery)) (match nr with
        | .ack => none | .commitMsg c => some (.inl c) | .openMsg o => some (.inr o)) :=
  ⟨by cases ci <;> rfl, by cases co <;> rfl, by cases cb <;> rfl, rfl,
   by cases nq <;> rfl, by cases nr <;> rfl⟩

end CslibFrontierTests.Crypto.Protocols.UC.PortCodec

end
