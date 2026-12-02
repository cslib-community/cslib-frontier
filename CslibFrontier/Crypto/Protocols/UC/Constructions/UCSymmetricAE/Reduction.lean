/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.RealIdealAE
public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSymmetricAE.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSymmetricAE.ProtocolPPT
import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
import CslibFrontier.Crypto.Protocols.UC.PPT.Link
import CslibFrontier.Crypto.Protocols.UC.PPT.Wrappers
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Direct `1:1` Reduction and Strict Oracle-PPT Witness for UC Symmetric AE

This module defines the honest-case (`C = ∅`) reduction adversary `ucToAEAdversary` from the UC
execution of `aeProtocol E` / `faeFixedLen` to `SymmetricCipher.RealIdealAE` and proves its
uniform strict oracle-PPT certificate `isOraclePPT_ucToAEAdversary` in this library's word-port
UC model.

## Main definitions

* `Cslib.Crypto.Protocols.UC.aeExecWire`: combined execution word interface for the absorbed real
  symmetric AE environment.
* `Cslib.Crypto.Protocols.UC.decodeFixedLenOpt`: length-checked decoder for truncated
  `encOption encBits` decryption-oracle replies.
* `Cslib.Crypto.Protocols.UC.AERedState`, `Cslib.Crypto.Protocols.UC.aeReplyCap`,
  `Cslib.Crypto.Protocols.UC.aeReductionHandler`, `Cslib.Crypto.Protocols.UC.ucToAEAdversary`:
  direct `1:1` reduction to `SymmetricCipher.RealIdealAE`.

## Main results

* `Cslib.Crypto.Protocols.UC.decodeFixedLenOpt_take_encOption`: exact truncation-decoding identity.
* `Cslib.Crypto.Protocols.UC.isOraclePPT_ucToAEAdversary`: uniform strict oracle-PPT certificate
  for `ucToAEAdversary` under `A.IsPPT`, `Z.IsPPT`, `Computational.AdversaryCap`, and
  `IsPPTOn encUnary encBits draw`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM UCSymmetricAEInternal

/-! ### Execution wire interface and truncated reply decoding -/

/-- Combined execution word interface for the absorbed real symmetric AE environment. -/
abbrev aeExecWire :
    WordInterface (execSpec 2 AEInput AEOutput
      (RoutedNetQ 2 AEInput AENetQ) (RoutedNetR AEOutput AENetR)) :=
  WordInterface.exec aePartyPort aeRealNetPort

/-- Decode a truncated `encOption encBits` reply word `w`, accepting only `some m` with
`m.length = κ`. With `List.take (κ + 2)`, any overlong plaintext yields `rest.length = κ + 1 ≠ κ`
and is rejected rather than silently truncated. -/
@[expose] def decodeFixedLenOpt (κ : ℕ) (w : List Bool) : Option (List Bool) :=
  match w with
  | true :: rest => if rest.length == κ then some rest else none
  | _ => none

/-- Truncating `encOption encBits o` to `κ + 2` bits and applying `decodeFixedLenOpt κ` recovers
`o.filter (·.length == κ)` identically. -/
theorem decodeFixedLenOpt_take_encOption (κ : ℕ) (o : Option (List Bool)) :
    decodeFixedLenOpt κ (List.take (κ + 2) (encOption encBits o)) =
      o.filter (fun m => m.length == κ) := by
  cases o with
  | none => rfl
  | some m =>
    simp only [encOption_some, encBits_apply, List.take_succ_cons, decodeFixedLenOpt,
      Option.filter_some, List.length_take]
    by_cases h : m.length = κ
    · simp [h, List.take_of_length_le (by omega : m.length ≤ κ + 1)]
    · have hne : min (κ + 1) m.length ≠ κ := by omega
      simp [h, hne]

/-! ### Honest case (`C = ∅`): `1:1` direct reduction to `SymmetricCipher.RealIdealAE` -/

/-- State of the `C = ∅` reduction handler `aeReductionHandler`. -/
structure AERedState : Type where
  /-- Sender `0`'s pending plaintext, if any. -/
  pending0 : Option (List Bool) := none
  /-- Receiver `1`'s pending candidate ciphertext, if any. -/
  ready1 : Option (List Bool) := none
  /-- First-write-wins `(ciphertext, plaintext)` table mirroring `faeFixedLen`. -/
  table : List (List Bool × List Bool) := []
  deriving DecidableEq, Repr

/-- Reply-length cap for lowering `absorbAdversary ∅ A Z` on `aeExecWire` when `C = ∅`. -/
@[expose] def aeReplyCap (ctBound : ℕ → ℕ) (κ : ℕ) : ℕ := ctBound κ + κ + 4

/-- Two-channel reduction handler implementing the `C = ∅` UC execution on top of
`SymmetricCipher.aeRealOracle` / `SymmetricCipher.aeIdealOracle`. -/
@[expose] def aeReductionHandler (n ctB : ℕ) :
    aeExecWire.Channel × List Bool → StateT AERedState (WordOracleComp Bool) (List Bool)
  | (.inl (), req), st =>
    let (i, inp) := aePartyPort.queryDecoder.decode req
    if i = 0 then
      match inp with
      | .send m =>
        if st.pending0.isNone && m.length == n then
          pure (aePartyPort.reply none, { st with pending0 := some m })
        else pure (aePartyPort.reply none, st)
      | .poll => pure (aePartyPort.reply none, st)
    else
      match inp with
      | .poll => match st.ready1 with
        | none => pure (aePartyPort.reply none, st)
        | some c => match st.table.lookup c with
          | some m =>
            pure (aePartyPort.reply (some (.received (some m))), { st with ready1 := none })
          | none => do
            let w ← List.take (n + 2) <$> ProbOracleComp.query (true, c)
            pure (aePartyPort.reply (some (.received (decodeFixedLenOpt n w))),
              { st with ready1 := none })
      | .send _ => pure (aePartyPort.reply none, st)
  | (.inr (), req), st =>
    match aeRealNetPort.queryDecoder.decode req with
    | .inl _ => pure (aeRealNetPort.reply (.inl none), st)
    | .inr .deliverSend => match st.pending0 with
      | none => pure (aeRealNetPort.reply (.inr none), st)
      | some m =>
        if m.length == n then do
          let c ← List.take ctB <$> ProbOracleComp.query (false, m)
          pure (aeRealNetPort.reply (.inr (some c)),
            { st with pending0 := none, table := insertTableIfAbsent st.table c m })
        else pure (aeRealNetPort.reply (.inr none), { st with pending0 := none })
    | .inr (.deliverRecv c) => pure (aeRealNetPort.reply (.inr none), { st with ready1 := some c })
    | .inr .getKey => pure (aeRealNetPort.reply (.inr none), st)

/-- Direct `1:1` reduction turning `(A, Z, draw)` at `C = ∅` into a `CCAAdversary` for
`SymmetricCipher.RealIdealAE`. -/
@[expose] noncomputable def ucToAEAdversary {Q R : Type} (ctBound : ℕ → ℕ)
    (A : ExecAdversary 2 AEInput AEOutput AENetQ AENetR Q R)
    (Z : Environment 2 AEInput AEOutput Q R) (draw : Computational.Sampler) : CCAAdversary :=
  fun n _ => do
    let z ← ProbOracleComp.sample (draw n)
    let out ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (aeReductionHandler n (ctBound n)))
      (ProbOracleComp.lowerWith aeExecWire (aeReplyCap ctBound n)
        (absorbAdversary ∅ A Z n z))).run {}
    return out.1

/-! ### Private polytime, state-encoding, and growth helpers -/

attribute [local fun_prop] computable_lookup_bits computable_insertTableIfAbsent
  computable_option_isNone

private enc_structure encAERedState : AERedState where
  pending0 : (encOption encBits), ready1 : (encOption encBits), table : encAETable

@[local fun_prop] private theorem fp_decodeFixedLenOpt :
    ComputableInPolyTime (fun p : ℕ × List Bool => decodeFixedLenOpt p.1 p.2)
      (encProd encUnary encBits) (encOption encBits) := by
  have hhead : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.headD false)
      (encProd encUnary encBits) encBool :=
    (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp (by fun_prop)
  have htail : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.tail)
      (encProd encUnary encBits) encBits :=
    (ListEncoding.tail (enc₁ := encBool) (enc := encBits)).computableInPolyTime.comp (by fun_prop)
  have hlenEq : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.tail.length == p.1)
      (encProd encUnary encBits) encBool := by polytime
  exact (ComputableInPolyTime.ite (ComputableInPolyTime.bool_and' hhead hlenEq)
    ((ComputableInPolyTime.optionSome encBits).comp htail)
    (ComputableInPolyTime.const none)).of_enc_eq fun ⟨_, w⟩ => by
      cases w with | nil => rfl | cons b _ => cases b <;> simp [decodeFixedLenOpt]

@[local fun_prop] private theorem fp_aeRecRep :
    ComputableInPolyTime (fun m? : Option (List Bool) => aePartyPort.reply (some (.received m?)))
      (encOption encBits) encBits :=
  (ComputableInPolyTime.optionSome (encOption encBits)).of_enc_eq fun _ => rfl

@[local fun_prop] private theorem fp_party_is0 :
    ComputableInPolyTime (fun w => decide ((aePartyPort.queryDecoder.decode w).1 = 0))
      encBits encBool :=
  (ComputableInPolyTime.of_finite (fun i : Fin 2 => decide (i = 0))).comp
    (WordPort.computable_partyIndex aeInputPort)

@[local fun_prop] private theorem fp_aeInput_decode :
    ComputableInPolyTime
      (fun w => match (aePartyPort.queryDecoder.decode w).2 with
        | .send m => Sum.inl m | .poll => Sum.inr ())
      encBits (encSum encBits encUnit) :=
  ((ComputableInPolyTime.snd (encFinEnum (Fin 2)) encAEInput).comp
    aePartyPort.queryDecoder.computableInPolyTime).of_enc_eq fun w => by
      dsimp only [Function.comp_def]; cases (aePartyPort.queryDecoder.decode w).2 <;> rfl

private abbrev RedCall : Type :=
  (ℕ × List Bool) × ((aeExecWire.Channel × List Bool) × AERedState)

private noncomputable abbrev encRedCall : RedCall ↪ List Bool :=
  encHandlerCall (encProd encUnary encBits) (encFinite aeExecWire.Channel) encAERedState

@[local fun_prop] private theorem fp_redCall_sec :
    ComputableInPolyTime (fun x : RedCall => x.1.1) encRedCall encUnary := by
  unfold encRedCall encHandlerCall; polytime
@[local fun_prop] private theorem fp_redCall_ch :
    ComputableInPolyTime (fun x : RedCall => x.2.1.1) encRedCall (encFinite aeExecWire.Channel) :=
  by unfold encRedCall encHandlerCall; polytime
@[local fun_prop] private theorem fp_redCall_req :
    ComputableInPolyTime (fun x : RedCall => x.2.1.2) encRedCall encBits := by
  unfold encRedCall encHandlerCall; polytime
@[local fun_prop] private theorem fp_redCall_state :
    ComputableInPolyTime (fun x : RedCall => x.2.2) encRedCall encAERedState := by
  unfold encRedCall encHandlerCall; polytime

private def redSendStep (x : RedCall) (m : List Bool) : List Bool × AERedState :=
  if (x.2.2.pending0.isNone && (m.length == x.1.1)) = true then
    (aePartyPort.reply none, { x.2.2 with pending0 := some m })
  else (aePartyPort.reply none, x.2.2)

private def redPollStep (x : RedCall) : WordOracleComp Bool (List Bool × AERedState) :=
  x.2.2.ready1.elim (pure (aePartyPort.reply none, x.2.2)) fun c =>
    (x.2.2.table.lookup c).elim
      ((fun w => (aePartyPort.reply (some (.received (decodeFixedLenOpt x.1.1 w))),
        { x.2.2 with ready1 := none })) <$>
        (List.take (x.1.1 + 2) <$> ProbOracleComp.query (true, c)))
      (fun m => pure (aePartyPort.reply (some (.received (some m))),
        { x.2.2 with ready1 := none }))

private def redDeliverSendStep (ctBound : ℕ → ℕ) (x : RedCall) :
    WordOracleComp Bool (List Bool × AERedState) :=
  x.2.2.pending0.elim (pure (aeRealNetPort.reply (.inr none), x.2.2)) fun m =>
    if m.length == x.1.1 then
      (fun c => (aeRealNetPort.reply (.inr (some c)),
        { x.2.2 with pending0 := none, table := insertTableIfAbsent x.2.2.table c m })) <$>
        (List.take (ctBound x.1.1) <$> ProbOracleComp.query (false, m))
    else pure (aeRealNetPort.reply (.inr none), { x.2.2 with pending0 := none })

private def redNetQueryStep (ctBound : ℕ → ℕ) (x : RedCall) :
    AENetQ → WordOracleComp Bool (List Bool × AERedState)
  | .deliverSend => redDeliverSendStep ctBound x
  | .deliverRecv c => pure (aeRealNetPort.reply (.inr none), { x.2.2 with ready1 := some c })
  | .getKey => pure (aeRealNetPort.reply (.inr none), x.2.2)

private theorem red_poll_isPPT :
    IsOraclePPTOn (Operation := Bool) encRedCall (encProd encBits encAERedState) redPollStep := by
  let encRes := encProd encBits encAERedState
  have hNoop : ComputableInPolyTime (fun x : RedCall => (aePartyPort.reply none, x.2.2))
      encRedCall encRes := by polytime
  have hLookup : ComputableInPolyTime (fun p : RedCall × List Bool => p.1.2.2.table.lookup p.2)
      (encProd encRedCall encBits) (encOption encBits) :=
    computable_lookup_bits.comp (by polytime : ComputableInPolyTime
      (fun p : RedCall × List Bool => (p.1.2.2.table, p.2))
      (encProd encRedCall encBits) (encProd encAETable encBits))
  have hLim : ComputableInPolyTime (fun p : RedCall × List Bool => p.1.1.1 + 2)
      (encProd encRedCall encBits) encUnary := by polytime
  have hPost : ComputableInPolyTime (fun z : (RedCall × List Bool) × List Bool =>
      (aePartyPort.reply (some (.received (decodeFixedLenOpt z.1.1.1.1 z.2))),
        { z.1.1.2.2 with ready1 := none }))
      (encProd (encProd encRedCall encBits) encBits) encRes :=
    (fp_aeRecRep.comp (by polytime : ComputableInPolyTime
      (fun z : (RedCall × List Bool) × List Bool => decodeFixedLenOpt z.1.1.1.1 z.2)
      (encProd (encProd encRedCall encBits) encBits) (encOption encBits))).prod
      (by polytime)
  have hHit : ComputableInPolyTime (fun z : (RedCall × List Bool) × List Bool =>
      (aePartyPort.reply (some (.received (some z.2))), { z.1.1.2.2 with ready1 := none }))
      (encProd (encProd encRedCall encBits) encBits) encRes :=
    (fp_aeRecRep.comp (by polytime : ComputableInPolyTime
      (fun z : (RedCall × List Bool) × List Bool => some z.2)
      (encProd (encProd encRedCall encBits) encBits) (encOption encBits))).prod
      (by polytime)
  exact IsOraclePPTOn.optionElim (by polytime) hNoop.isOraclePPTOn
    (IsOraclePPTOn.optionElim hLookup
      ((IsOraclePPTOn.query_take true (ComputableInPolyTime.snd _ _) hLim).map_with hPost)
      hHit.isOraclePPTOn)

private theorem red_party_isPPT (ctBound : ℕ → ℕ) :
    IsOraclePPTOn (Operation := Bool) encRedCall (encProd encBits encAERedState)
      (fun x => aeReductionHandler x.1.1 (ctBound x.1.1) (.inl (), x.2.1.2) x.2.2) := by
  let encRes := encProd encBits encAERedState
  have hInp : ComputableInPolyTime (fun x : RedCall =>
      match (aePartyPort.queryDecoder.decode x.2.1.2).2 with
      | .send m => Sum.inl m | .poll => Sum.inr ()) encRedCall (encSum encBits encUnit) :=
    fp_aeInput_decode.comp fp_redCall_req
  have hSend : ComputableInPolyTime (fun p : RedCall × List Bool => redSendStep p.1 p.2)
      (encProd encRedCall encBits) encRes :=
    ComputableInPolyTime.ite
      (by polytime : ComputableInPolyTime (fun p : RedCall × List Bool =>
        p.1.2.2.pending0.isNone && (p.2.length == p.1.1.1)) (encProd encRedCall encBits) encBool)
      (by polytime : ComputableInPolyTime (fun p : RedCall × List Bool =>
        (aePartyPort.reply none, { p.1.2.2 with pending0 := some p.2 }))
        (encProd encRedCall encBits) encRes)
      (by polytime : ComputableInPolyTime (fun p : RedCall × List Bool =>
        (aePartyPort.reply none, p.1.2.2)) (encProd encRedCall encBits) encRes)
  have hNoopU : ComputableInPolyTime (fun p : RedCall × Unit => (aePartyPort.reply none, p.1.2.2))
      (encProd encRedCall encUnit) encRes := by polytime
  have hNoopB : ComputableInPolyTime (fun p : RedCall × List Bool =>
      (aePartyPort.reply none, p.1.2.2)) (encProd encRedCall encBits) encRes := by polytime
  have hPollB := red_poll_isPPT.preprocess (ComputableInPolyTime.fst encRedCall encUnit)
  exact (IsOraclePPTOn.cond (by polytime : ComputableInPolyTime
      (fun x : RedCall => decide ((aePartyPort.queryDecoder.decode x.2.1.2).1 = 0))
      encRedCall encBool)
    (IsOraclePPTOn.sumElim (left := fun x m => pure (redSendStep x m))
      (right := fun x (_ : Unit) => pure (aePartyPort.reply none, x.2.2))
      hInp hSend.isOraclePPTOn hNoopU.isOraclePPTOn)
    (IsOraclePPTOn.sumElim (left := fun x (_ : List Bool) => pure (aePartyPort.reply none, x.2.2))
      (right := fun x (_ : Unit) => redPollStep x)
      hInp hNoopB.isOraclePPTOn hPollB)).congr fun x _ _ _ => by
    dsimp only [aeReductionHandler, redSendStep, redPollStep]
    by_cases hi : (aePartyPort.queryDecoder.decode x.2.1.2).1 = 0
    · simp only [hi, decide_true, ↓reduceIte]
      cases (aePartyPort.queryDecoder.decode x.2.1.2).2 with
      | send m =>
        dsimp only [Sum.elim]
        by_cases hc : (x.2.2.pending0.isNone && (m.length == x.1.1)) = true <;> simp [hc]
      | poll => rfl
    · simp only [hi, decide_false, Bool.false_eq_true, ↓reduceIte]
      cases (aePartyPort.queryDecoder.decode x.2.1.2).2 with
      | send _ => rfl
      | poll =>
        dsimp only [Sum.elim]; cases x.2.2.ready1 with
        | none => rfl
        | some c =>
          cases hlk : List.lookup c x.2.2.table <;> simp [hlk, map_eq_bind_pure_comp, bind_assoc]

private theorem red_deliverSend_isPPT (ctBound : ℕ → ℕ)
    (hctPoly : ComputableInPolyTime ctBound encUnary encUnary) :
    IsOraclePPTOn (Operation := Bool) encRedCall (encProd encBits encAERedState)
      (redDeliverSendStep ctBound) := by
  let encRes := encProd encBits encAERedState
  have hNone : ComputableInPolyTime (fun x : RedCall => (aeRealNetPort.reply (.inr none), x.2.2))
      encRedCall encRes := by polytime
  have hCond : ComputableInPolyTime (fun p : RedCall × List Bool => p.2.length == p.1.1.1)
      (encProd encRedCall encBits) encBool := by polytime
  have hLim : ComputableInPolyTime (fun p : RedCall × List Bool => ctBound p.1.1.1)
      (encProd encRedCall encBits) encUnary :=
    hctPoly.comp (fp_redCall_sec.comp (ComputableInPolyTime.fst _ _))
  have hReplySome : ComputableInPolyTime
      (fun z : (RedCall × List Bool) × List Bool => aeRealNetPort.reply (.inr (some z.2)))
      (encProd (encProd encRedCall encBits) encBits) encBits :=
    (((ComputableInPolyTime.sumInr (encOption encAEOutput) (encOption encBits)).comp
      (ComputableInPolyTime.optionSome encBits)).comp (ComputableInPolyTime.snd _ _)).of_enc_eq
      fun _ => rfl
  have hPost : ComputableInPolyTime (fun z : (RedCall × List Bool) × List Bool =>
      (aeRealNetPort.reply (.inr (some z.2)),
        { z.1.1.2.2 with
          pending0 := none, table := insertTableIfAbsent z.1.1.2.2.table z.2 z.1.2 }))
      (encProd (encProd encRedCall encBits) encBits) encRes :=
    hReplySome.prod (by polytime)
  have hDrop : ComputableInPolyTime (fun p : RedCall × List Bool =>
      (aeRealNetPort.reply (.inr none), { p.1.2.2 with pending0 := none }))
      (encProd encRedCall encBits) encRes := by polytime
  exact IsOraclePPTOn.optionElim (by polytime) hNone.isOraclePPTOn
    (IsOraclePPTOn.cond hCond
      ((IsOraclePPTOn.query_take false (ComputableInPolyTime.snd _ _) hLim).map_with hPost)
      hDrop.isOraclePPTOn)

private theorem red_netQuery_isPPT (ctBound : ℕ → ℕ)
    (hctPoly : ComputableInPolyTime ctBound encUnary encUnary) :
    IsOraclePPTOn (Operation := Bool) (encProd encRedCall encAENetQ) (encProd encBits encAERedState)
      (fun p => redNetQueryStep ctBound p.1 p.2) := by
  let encRes := encProd encBits encAERedState
  have hNq : ComputableInPolyTime (fun p : RedCall × AENetQ =>
      match p.2 with
      | .deliverSend => Sum.inl () | .deliverRecv c => Sum.inr (Sum.inl c)
      | .getKey => Sum.inr (Sum.inr ()))
      (encProd encRedCall encAENetQ) (encSum encUnit (encSum encBits encUnit)) :=
    (ComputableInPolyTime.snd encRedCall encAENetQ).of_enc_eq fun p => by cases p.2 <;> rfl
  have hDelRecv : ComputableInPolyTime
      (fun p : ((RedCall × AENetQ) × (List Bool ⊕ Unit)) × List Bool =>
        (aeRealNetPort.reply (.inr none), { p.1.1.1.2.2 with ready1 := some p.2 }))
      (encProd (encProd (encProd encRedCall encAENetQ) (encSum encBits encUnit)) encBits) encRes :=
    by polytime
  have hGetKey : ComputableInPolyTime
      (fun p : ((RedCall × AENetQ) × (List Bool ⊕ Unit)) × Unit =>
        (aeRealNetPort.reply (.inr none), p.1.1.1.2.2))
      (encProd (encProd (encProd encRedCall encAENetQ) (encSum encBits encUnit)) encUnit) encRes :=
    by polytime
  have hDelSendB := (red_deliverSend_isPPT ctBound hctPoly).preprocess
    ((ComputableInPolyTime.fst encRedCall encAENetQ).comp
      (ComputableInPolyTime.fst (encProd encRedCall encAENetQ) encUnit))
  have hRestB := IsOraclePPTOn.sumElim (Operation := Bool)
    (left := fun (p : (RedCall × AENetQ) × (List Bool ⊕ Unit)) c =>
      pure (aeRealNetPort.reply (.inr none), { p.1.1.2.2 with ready1 := some c }))
    (right := fun (p : (RedCall × AENetQ) × (List Bool ⊕ Unit)) (_ : Unit) =>
      pure (aeRealNetPort.reply (.inr none), p.1.1.2.2))
    (ComputableInPolyTime.snd (encProd encRedCall encAENetQ) (encSum encBits encUnit))
    hDelRecv.isOraclePPTOn hGetKey.isOraclePPTOn
  exact (IsOraclePPTOn.sumElim
    (left := fun (p : RedCall × AENetQ) (_ : Unit) => redDeliverSendStep ctBound p.1)
    (right := fun (p : RedCall × AENetQ) (v : List Bool ⊕ Unit) =>
      v.elim (fun c => pure (aeRealNetPort.reply (.inr none), { p.1.2.2 with ready1 := some c }))
        (fun _ => pure (aeRealNetPort.reply (.inr none), p.1.2.2)))
    hNq hDelSendB hRestB).congr fun p _ _ _ => by cases p.2 <;> rfl

private theorem red_net_isPPT (ctBound : ℕ → ℕ)
    (hctPoly : ComputableInPolyTime ctBound encUnary encUnary) :
    IsOraclePPTOn (Operation := Bool) encRedCall (encProd encBits encAERedState)
      (fun x => aeReductionHandler x.1.1 (ctBound x.1.1) (.inr (), x.2.1.2) x.2.2) := by
  have hRN : ComputableInPolyTime (fun x : RedCall => aeRealNetPort.queryDecoder.decode x.2.1.2)
      encRedCall (encSum aePartyPort.query encAENetQ) :=
    (aeRealNetPort.queryDecoder.computableInPolyTime.comp fp_redCall_req).of_enc_eq fun _ => by
      simp [aeRealNetPort, WordPort.sum, aeNetPort]
  have hInl : ComputableInPolyTime (fun p : RedCall × (Fin 2 × AEInput) =>
      (aeRealNetPort.reply (.inl none), p.1.2.2))
      (encProd encRedCall aePartyPort.query) (encProd encBits encAERedState) := by polytime
  exact (IsOraclePPTOn.sumElim
    (left := fun x (_ : Fin 2 × AEInput) => pure (aeRealNetPort.reply (.inl none), x.2.2))
    (right := fun x nq => redNetQueryStep ctBound x nq)
    hRN hInl.isOraclePPTOn (red_netQuery_isPPT ctBound hctPoly)).congr fun x _ _ _ => by
      dsimp only [aeReductionHandler]
      cases aeRealNetPort.queryDecoder.decode x.2.1.2 with
      | inl _ => rfl
      | inr nq => cases nq with
        | deliverSend =>
          dsimp only [Sum.elim, redNetQueryStep, redDeliverSendStep]
          cases x.2.2.pending0 with
          | none => rfl
          | some m =>
            dsimp only [Option.elim]
            by_cases hc : (m.length == x.1.1) = true <;>
              simp [hc, map_eq_bind_pure_comp, bind_assoc]
        | deliverRecv _ => rfl
        | getKey => rfl

private theorem length_realNet_deliverRecv_le (req c : List Bool)
    (hc : aeRealNetPort.queryDecoder.decode req = .inr (.deliverRecv c)) :
    c.length ≤ req.length := by
  dsimp only [aeRealNetPort, WordPort.sum, Decoder.sum] at hc
  split_ifs at hc with h0
  simp only [Sum.inr.injEq] at hc
  have h := length_aeNetPort_deliverRecv req.tail c hc
  simp only [List.length_tail] at h; omega

private theorem red_preserve_party (n ctB : ℕ) (req : List Bool) (s : AERedState)
    (r : List Bool) (s' : AERedState)
    (hs' : (r, s') ∈ OracleComp.support (aeReductionHandler n ctB (.inl (), req) s)) :
    (encAERedState s').length ≤ (encAERedState s).length + (4 * ctB + 2 * req.length + 4) := by
  dsimp only [aeReductionHandler] at hs'
  by_cases hi : (aePartyPort.queryDecoder.decode req).1 = 0
  · simp only [hi, ↓reduceIte] at hs'
    cases hq2 : (aePartyPort.queryDecoder.decode req).2 with
    | send m =>
      simp only [hq2] at hs'
      split_ifs at hs' with hok
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hs')
        have hm := length_aePartyPort_send req m hq2
        cases hp : s.pending0 <;> enc_len [encAERedState_apply, hp]
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hs'); omega
    | poll =>
      simp only [hq2] at hs'
      obtain ⟨_, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hs'); omega
  · simp only [hi, ↓reduceIte] at hs'
    cases hq2 : (aePartyPort.queryDecoder.decode req).2 with
    | send _ =>
      simp only [hq2] at hs'
      obtain ⟨_, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hs'); omega
    | poll =>
      simp only [hq2] at hs'
      cases hr1 : s.ready1 with
      | none =>
        simp only [hr1] at hs'
        obtain ⟨_, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hs'); omega
      | some ct =>
        simp only [hr1] at hs'
        have hs'eq : s' = { s with ready1 := none } := by
          cases hlu : s.table.lookup ct with
          | some _ =>
            simp only [hlu] at hs'
            exact (Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hs')).2
          | none =>
            simp only [hlu] at hs'
            obtain ⟨_, _, h⟩ := OracleComp.mem_supportWith_bind_iff.mp hs'
            exact (Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure h)).2
        subst hs'eq; enc_len [encAERedState_apply, hr1]

private theorem red_preserve_net (n ctB : ℕ) (req : List Bool) (s : AERedState)
    (r : List Bool) (s' : AERedState)
    (hs' : (r, s') ∈ OracleComp.support (aeReductionHandler n ctB (.inr (), req) s)) :
    (encAERedState s').length ≤ (encAERedState s).length + (4 * ctB + 2 * req.length + 4) := by
  dsimp only [aeReductionHandler] at hs'
  cases hq : aeRealNetPort.queryDecoder.decode req with
  | inl _ =>
    simp only [hq] at hs'
    obtain ⟨_, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hs'); omega
  | inr nq => cases nq with
    | deliverSend =>
      simp only [hq] at hs'
      cases hp : s.pending0 with
      | none =>
        simp only [hp] at hs'
        obtain ⟨_, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hs'); omega
      | some m =>
        simp only [hp] at hs'
        split_ifs at hs'
        · obtain ⟨ct, hct, hpure⟩ := OracleComp.mem_supportWith_bind_iff.mp hs'
          obtain ⟨w, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hct
          obtain ⟨_, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hpure)
          have hctle : (List.take ctB w).length ≤ ctB := List.length_take_le _ _
          have hmove := length_move_pending_to_table s.table (List.take ctB w) m
            (delimit (encOption encBits s.ready1)).length
          enc_len [encAERedState_apply, hp] at hmove ⊢
        · obtain ⟨_, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hs')
          enc_len [encAERedState_apply, hp]
    | deliverRecv ct =>
      simp only [hq] at hs'
      obtain ⟨_, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hs')
      have hc := length_realNet_deliverRecv_le req ct hq
      cases hr : s.ready1 <;> enc_len [encAERedState_apply, hr]
    | getKey =>
      simp only [hq] at hs'
      obtain ⟨_, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hs'); omega

/-- The reduction adversary `ucToAEAdversary` is uniform strict oracle PPT
(`IsOraclePPT encBool`) whenever `A` and `Z` are strict PPT, `Z` has a caller-specific reply cap
against `A` (`Computational.AdversaryCap`), `ctBound` is polytime, and `draw` is strict PPT. -/
theorem isOraclePPT_ucToAEAdversary {Q R : Type} (control : WordPort Q R) (ctBound : ℕ → ℕ)
    (hctPoly : ComputableInPolyTime ctBound encUnary encUnary)
    (A : ExecAdversary 2 AEInput AEOutput AENetQ AENetR Q R)
    (hA : A.IsPPT aeRealNetPort control)
    (Z : Environment 2 AEInput AEOutput Q R) (hZ : Z.IsPPT aePartyPort control)
    (hCap : Computational.AdversaryCap aePartyPort aeRealNetPort control A ∅ Z)
    (draw : Computational.Sampler) (hdraw : IsPPTOn encUnary encBits draw) :
    IsOraclePPT encBool (ucToAEAdversary ctBound A Z draw) := by
  rcases hCap with ⟨cap, hcap, hreach⟩
  have hZ' : Environment.IsPPT (absorbAdversary ∅ A Z) aePartyPort aeRealNetPort :=
    hZ.link_of_reachable (hA.liftAdversary (party := aePartyPort)) ∅ cap hcap hreach
  have hHandler : IsOraclePPTOn (Operation := Bool) encRedCall (encProd encBits encAERedState)
      (fun x => aeReductionHandler x.1.1 (ctBound x.1.1) x.2.1 x.2.2) :=
    IsOraclePPTOn.finite_cases (tagEncoding := encFinite aeExecWire.Channel)
      (tag := fun x : RedCall => x.2.1.1)
      (branch := fun ch x => aeReductionHandler x.1.1 (ctBound x.1.1) (ch, x.2.1.2) x.2.2)
      fp_redCall_ch (fun ch => by
        rcases ch with ⟨⟩ | ⟨⟩
        · exact red_party_isPPT ctBound
        · exact red_net_isPPT ctBound hctPoly)
  have hCaller : ComputableInPolyTime (fun p : ℕ × List Bool =>
      ({ secParam := p.1, replyBound := aeReplyCap ctBound p.1, aux := p.2 } : EnvParam))
      (encProd encUnary encBits) encEnvParam := by
    have hrb : ComputableInPolyTime (fun p : ℕ × List Bool => aeReplyCap ctBound p.1)
        (encProd encUnary encBits) encUnary :=
      ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add'
        (hctPoly.comp (ComputableInPolyTime.fst encUnary encBits))
        (ComputableInPolyTime.fst encUnary encBits)) (ComputableInPolyTime.const 4)
    exact ((ComputableInPolyTime.fst encUnary encBits).prod
      (hrb.prod (ComputableInPolyTime.snd encUnary encBits))).of_enc_eq fun _ => rfl
  have hctP : PolyBounded (fun pair : (ℕ × List Bool) × List Bool =>
      (encProd (encProd encUnary encBits) encBits pair).length) (fun pair => ctBound pair.1.1) := by
    simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using
      (hctPoly.comp ((ComputableInPolyTime.fst encUnary encBits).comp
        (ComputableInPolyTime.fst (encProd encUnary encBits) encBits))).polyBounded_length
  have hreqP : PolyBounded (fun pair : (ℕ × List Bool) × List Bool =>
      (encProd (encProd encUnary encBits) encBits pair).length) (fun pair => pair.2.length) := by
    simpa only [encBits_apply] using
      (ComputableInPolyTime.snd (encProd encUnary encBits) encBits).polyBounded_length
  have hRun := hZ'.run_interpret_preprocess_open_of_bounded_growth (External := Bool)
    (operationEncoding := encFinite aeExecWire.Channel)
    (handler := fun c req st => aeReductionHandler c.1 (ctBound c.1) req st)
    (initial := fun _ => ({} : AERedState)) hCaller hHandler
    (ComputableInPolyTime.const ({} : AERedState)) (fun _ _ => True) (fun _ => trivial)
    (growth := fun c req => 4 * ctBound c.1 + 2 * req.length + 4)
    ((((PolyBounded.const 4).mul hctP).add ((PolyBounded.const 2).mul hreqP)).add
      (PolyBounded.const 4))
    (fun c ⟨ch, req⟩ s _ ⟨r, s'⟩ hs' => ⟨trivial, by
      rcases ch with ⟨⟩ | ⟨⟩
      · exact red_preserve_party c.1 (ctBound c.1) req s r s' hs'
      · exact red_preserve_net c.1 (ctBound c.1) req s r s' hs'⟩)
  have hOut := hRun.map (ComputableInPolyTime.fst encBool encAERedState)
  have hNext := hOut.preprocess (((ComputableInPolyTime.fst encUnary encBits).comp
    (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))
  exact ((hdraw.isOraclePPTOn.preprocess (ComputableInPolyTime.fst encUnary encBits)).bind_with
    (second := fun (p : ℕ × List Bool) z => Prod.fst <$> (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (aeReductionHandler p.1 (ctBound p.1)))
      (ProbOracleComp.lowerWith aeExecWire (aeReplyCap ctBound p.1)
        (absorbAdversary ∅ A Z p.1 z))).run {}) hNext).congr
    (fun _ _ _ _ => by simp [ucToAEAdversary, bind_pure_comp]) |>.isOraclePPT

end Cslib.Crypto.Protocols.UC
