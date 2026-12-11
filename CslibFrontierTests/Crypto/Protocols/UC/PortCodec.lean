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
      encProd encBool (encProd (encSilentOption encBits) encUnary) (r.flag, r.payload, r.count) ∧
    (WordPort.ofEquiv sampleTagEquiv .bool sampleTagEquiv .bool).query t =
      encBool (match t with | .off => false | .on => true) :=
  ⟨rfl, by cases t <;> rfl⟩

/-! ### Non-tautological encoded-word preservation: CoinTossing -/

example (i : Fin 2) (x : CoinTossInput) (r : Option CoinTossOutput)
    (bq : CoinTossBackdoor) (br : Option CoinTossStatus) :
    coinTossPartyPort.query (i, x) =
      encProd (encFinEnum (Fin 2)) encBool (i, match x with | .toss => false | .query => true) ∧
    coinTossPartyPort.reply r =
      encSilentOption (encSilentOption encBool) (r.map fun | .abort => none | .coin b => some b) ∧
    coinTossBackPort.query bq = encSilentOption (encSum encBool encBool) (match bq with
      | .query => none | .deliver0 => some (.inl false) | .deliver1 => some (.inl true)
      | .abort0 => some (.inr false) | .abort1 => some (.inr true)) ∧
    coinTossBackPort.reply br = encSilentOption
      (encProd encBool (encProd encBool (encSilentOption encBool)))
      (br.map fun st => (st.started0, st.started1, st.coin)) :=
  ⟨by cases x <;> rfl, by rcases r with _ | (_ | _) <;> rfl,
   by cases bq <;> rfl, by cases br <;> rfl⟩

example (nq : CoinTossNetQ) (nr : CoinTossNetR) (i : Fin 2) (ci : CommitmentInput)
    (cb : CommitmentBackdoor) (co : Option CommitmentOutput) :
    coinTossRealNetPort.query (.inr (.inl nq)) =
      true :: false :: encSilentOption (encSum encBool encBool) (match nq with
        | .readBit => none | .deliverBit b => some (.inl b)
        | .abort0 => some (.inr false) | .abort1 => some (.inr true)) ∧
    coinTossRealNetPort.reply (.inr (.inl nr)) =
      true :: false :: encSilentOption (encSilentOption encBool) (match nr with
        | .ack => none | .bitMsg o => some o) ∧
    coinTossRealNetPort.query (.inr (.inr (.inl (i, ci)))) =
      true :: true :: false :: encProd (encFinEnum (Fin 2)) (encSum encBool encBool)
        (i, match ci with | .commit b => .inl b | .openCom => .inr false | .query => .inr true) ∧
    coinTossRealNetPort.query (.inr (.inr (.inr cb))) =
      true :: true :: true :: encSilentOption encBool (match cb with
        | .query => none | .deliverCommit => some false | .deliverOpen => some true) ∧
    coinTossRealNetPort.reply (.inr (.inr (.inr co))) =
      true :: true :: true :: encSilentOption (encSilentOption encBool)
        (co.map fun | .receipt => none | .opened b => some b) :=
  ⟨by cases nq <;> rfl, by cases nr <;> rfl, by cases ci <;> rfl,
   by cases cb <;> rfl, by rcases co with _ | (_ | _) <;> rfl⟩

/-! ### Non-tautological encoded-word preservation: OTPSecureChannel -/

example (q₁ : SmtInput) (q₂ : AuthInput) (q₃ : AuthBackdoor) (q₄ : SmtBackdoor) (r₄ : SmtStatus)
    (q₅ : KeBackdoor) :
    smtIn.query q₁ = encSilentOption encBits (match q₁ with | .recv => none | .send m => some m) ∧
    authIn.query q₂ = encSilentOption encBits (match q₂ with | .recv => none | .send w => some w) ∧
    authBack.query q₃ = encBool (match q₃ with | .leak => false | .release => true) ∧
    smtBack.query q₄ = encSilentOption encBool (match q₄ with
      | .status => none | .arm => some false | .deliver => some true) ∧
    smtBack.reply r₄ = encProd encBool (encProd encBool encBool)
      (r₄.submitted, r₄.live, r₄.receiverActive) ∧
    keBack.query q₅ = encSilentOption (encSum encBool encBits) (match q₅ with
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
    sigBackPort.reply br = encSum encBool (encSum (encSilentOption encBits)
      (encSum (encSilentOption (encProd encBits (encProd encBits encBits))) encUnit)) (match br with
        | .keyGenPending pending => .inl pending | .signPending msg => .inr (.inl msg)
        | .verifyPending req => .inr (.inr (.inl req)) | .ack => .inr (.inr (.inr ()))) ∧
    encSigSlots slots = encProd encBool
      (encProd (encSilentOption encBits) (encProd (encSilentOption encBits)
      (encProd (encSilentOption (encProd encBits (encProd encBits encBits)))
        (encSilentOption encBool))))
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
    aeBackPort.query bq = encSum encUnit
      (encSum encBits (encProd encBits (encSilentOption encBits)))
      (match bq with
        | .readPendingSend => .inl () | .deliverSend c => .inr (.inl c)
        | .deliverRecv c m? => .inr (.inr (c, m?))) ∧
    aeBackPort.reply br = encSum (encSilentOption encAEBackPending) encUnit (match br with
      | .pendingSend p? => .inl p? | .ack => .inr ()) :=
  ⟨by cases q <;> rfl, by cases nq <;> rfl, by cases p <;> rfl,
   by cases bq <;> rfl, by cases br <;> rfl⟩

example (q : PKEInput) (r : PKEOutput) (nq : PKENetQ) (p0 : PKEBackPending0)
    (bq : PKEBackQ) (br : PKEBackR) :
    pkeInputPort.query q = encSum encUnit (encSum (encProd encBits encBits)
      (encSum encBits encUnit)) (match q with
        | .keyGen => .inl () | .encrypt pk m => .inr (.inl (pk, m))
        | .decrypt c => .inr (.inr (.inl c)) | .poll => .inr (.inr (.inr ()))) ∧
    pkeInputPort.reply r = encSum encBits (encSum encBits (encSilentOption encBits)) (match r with
      | .publicKey pk => .inl pk | .ciphertext c => .inr (.inl c)
      | .plaintext m? => .inr (.inr m?)) ∧
    pkeNetPort.query nq = encBool (match nq with | .deliver0 => false | .deliver1 => true) ∧
    encPKEBackPending0 p0 = encSum encUnit (encSum encBits encUnit) (match p0 with
      | .keyGen => .inl () | .decrypt c => .inr (.inl c)
      | .decryptRecorded => .inr (.inr ())) ∧
    pkeBackPort.query bq = encSum encUnit (encSum encUnit (encSum encBits
      (encSum encBits (encSilentOption encBits)))) (match bq with
        | .readPending0 => .inl () | .readPending1 => .inr (.inl ())
        | .deliverKeyGen pk => .inr (.inr (.inl pk))
        | .deliverEncrypt c => .inr (.inr (.inr (.inl c)))
        | .deliverDecrypt m? => .inr (.inr (.inr (.inr m?)))) ∧
    pkeBackPort.reply br = encSum (encSilentOption encPKEBackPending0)
      (encSum (encSilentOption (encProd encBits encBits)) encUnit) (match br with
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

example (rq : ROCommitQuery) (v : ℕ) (nq : ROCommitNetQ) (nr : ROCommitNetR) :
    roQueryPort.query rq = encProd encBool encNat rq ∧
    roQueryPort.reply v = encNat v ∧
    roCommitRawNetPort.query nq = encSum encBool (encSum encNat encROCommitQuery) (match nq with
      | .readCommit => .inl false | .readOpen => .inl true
      | .deliverCommit c => .inr (.inl c) | .deliverOpen o => .inr (.inr o)) ∧
    roCommitRawNetPort.reply nr =
      encSilentOption (encSum (encSilentOption encNat) (encSilentOption encROCommitQuery))
        (match nr with
        | .ack => none | .commitMsg c => some (.inl c) | .openMsg o => some (.inr o)) :=
  ⟨rfl, rfl, by cases nq <;> rfl, by cases nr <;> rfl⟩

end CslibFrontierTests.Crypto.Protocols.UC.PortCodec

end

section BudgetBoundaries

namespace CslibFrontierTests.Crypto.Protocols.UC.PortCodec

open Cslib Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM

private def boolSamplePort : WordPort Bool Bool :=
  WordPort.ofDecoder Decoder.bool Decoder.bool

private def sampledQueryProg : ProbOracleComp (netSpec Bool Bool) Bool := do
  let _ ← ProbOracleComp.sample (ProbComp.unifFin 1)
  queryNet true

private def oneCallUnitMachine : Machine (netSpec Unit Bool) (netSpec Bool Bool) where
  State := Unit
  init := pure ()
  handle _ s := queryNet () >>= fun b => pure (b, s)

private def oneSampleBoolStep : Bool → StateT Bool ProbComp Bool :=
  fun q s => do
    let r ← ProbComp.unifFin 1
    return (q ^^ s ^^ (r.val == 0), !s)

/-- `clampWord_eq_self_iff` matches boundary `1` and rejects words above bound `2`. -/
example (b : Bool) :
    clampWord 1 (boolSamplePort.query b) = boolSamplePort.query b ∧
      clampWord 2 (List.replicate 3 true) ≠ List.replicate 3 true := by
  have hlen : (boolSamplePort.query b).length ≤ 1 := by cases b <;> decide
  exact ⟨(clampWord_eq_self_iff 1 (boolSamplePort.query b)).mpr hlen,
    (clampWord_eq_self_iff 2 (List.replicate 3 true)).not.mpr (by decide)⟩

/-- Total-call budgets and non-zero private sample weights pass through `lowerWith`,
`normalizeRequests`, and `OracleCodec.adapt`. -/
example :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 2) fun _ => 1)
        (sampledQueryProg.lowerWith (WordInterface.net boolSamplePort) 1) 3 ∧
      OracleComp.IsQueryBounded
        (sampledQueryProg.lowerWith (WordInterface.net boolSamplePort) 1) 2 ∧
      OracleComp.IsQueryBounded
        ((WordInterface.net boolSamplePort).normalizeRequests
          (sampledQueryProg.lowerWith (WordInterface.net boolSamplePort) 1)) 2 ∧
      OracleComp.IsQueryBounded
        ((WordInterface.net boolSamplePort).toOracleCodec.adapt
          (sampledQueryProg.lowerWith (WordInterface.net boolSamplePort) 1)) 2 := by
  let I := WordInterface.net boolSamplePort
  have hCost : OracleComp.IsCostBounded (Sum.elim (fun _ => 2) fun _ => 1) sampledQueryProg 3 :=
    (OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 2) fun _ => 1)
        (Sum.inl 1)).bind fun _ =>
      (OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 2) fun _ => 1)
          (Sum.inr true)).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0
  have hTot : OracleComp.IsQueryBounded sampledQueryProg 2 :=
    (OracleComp.IsCostBounded.query (cost := fun _ => 1) (Sum.inl 1)).bind fun _ =>
      (OracleComp.IsCostBounded.query (cost := fun _ => 1) (Sum.inr true)).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0
  have hLow : OracleComp.IsQueryBounded (sampledQueryProg.lowerWith I 1) 2 :=
    I.isQueryBounded_lowerWith 1 hTot
  exact ⟨I.isCostBounded_lowerWith 1 (fun _ => le_rfl) hCost, hLow,
    I.isQueryBounded_normalizeRequests_total hLow,
    I.toOracleCodec.isQueryBounded_adapt_total hLow⟩

/-- `isQueryBounded_wordHandle` and `IdealFunctionality.isQueryBounded_wordStep` preserve budget
`1` across a `1`-query machine and a `1`-sample functionality step. -/
example (req : (WordInterface.net boolSamplePort).Channel × List Bool)
    (state : List Bool) (p : List Bool × List Bool) :
    OracleComp.IsQueryBounded
        (wordHandle (fun (_ : ℕ) (_ : Finset (Fin 1)) => oneCallUnitMachine)
          (WordInterface.net (WordPort.ofDecoder Decoder.unit Decoder.bool))
          (WordInterface.net boolSamplePort) (fun _ _ => punitWordCodec)
          { secParam := 0, replyBound := 1, corrupted := (∅ : Finset (Fin 1)) } req state) 1 ∧
      (IdealFunctionality.wordStep boolSamplePort (WordCodec.ofDecoder Decoder.bool)
        oneSampleBoolStep p).IsQueryBounded 1 := by
  have hM : oneCallUnitMachine.IsBounded 1 := by
    refine ⟨(OracleComp.IsCostBounded.pure () 0).mono (Nat.zero_le 1), fun _ s => ?_⟩
    dsimp only [oneCallUnitMachine, queryNet, ProbOracleComp.query, OracleComp.IsQueryBounded]
    exact (OracleComp.IsCostBounded.query (cost := fun _ => 1) (Sum.inr ())).bind (m := 0)
      fun r => OracleComp.IsCostBounded.pure (r, s) 0
  have hStep : ∀ q s, ((oneSampleBoolStep q).run s).IsQueryBounded 1 := fun q s => by
    dsimp only [oneSampleBoolStep, StateT.run, ProbComp.unifFin, OracleComp.IsQueryBounded]
    exact (OracleComp.IsCostBounded.query (cost := fun _ => 1) 1).bind (m := 0)
      fun (r : Fin 2) => OracleComp.IsCostBounded.pure (q ^^ s ^^ (r.val == 0), !s) 0
  exact ⟨isQueryBounded_wordHandle (n := 1)
      (M := fun _ _ => oneCallUnitMachine) (fun _ _ => punitWordCodec) hM req state,
    IdealFunctionality.isQueryBounded_wordStep boolSamplePort
      (WordCodec.ofDecoder Decoder.bool) hStep p⟩

end CslibFrontierTests.Crypto.Protocols.UC.PortCodec

end BudgetBoundaries
