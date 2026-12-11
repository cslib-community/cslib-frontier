/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingSim
import CslibFrontier.Probability.PMF.Bind

/-!
# Concrete tests for `UCAdaptiveOTPChannel.ErasingSim` (`p = 23, q = 11`)

Behavioral tests on the concrete prime-order Schnorr group `(p = 23, q = 11, g = 2)` via
`schnorrDecodableGroups`:

* `bhSimSync` status decoding and synchronization helpers (`bhSimSyncSender`, `bhSimSyncRecv`,
  `bhSimSyncDeliver`), and `bhSimBody` lazy receiver-key equivocation (`K := c - m`) vs. ciphertext
  delivery (`bhSimDeliverC` setting `simDelivered := true` and `.corrupt 1` reveal).
* Concrete evaluation of `bhMidPlainMachine` on the `leakCProg23` environment trace.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.UCAdaptiveOTPErasingSim

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability

private def d23 : schnorrDecodableGroups.Desc :=
  ⟨(23, 11, 2), ⟨by decide, by decide, by norm_num, by norm_num, by norm_num⟩⟩

private def mElem23 : schnorrDecodableGroups.Carrier d23 :=
  (3 : ZMod (schnorrDecodableGroups.order d23)) • schnorrDecodableGroups.generator d23

private def cElem23 : schnorrDecodableGroups.Carrier d23 :=
  (7 : ZMod (schnorrDecodableGroups.order d23)) • schnorrDecodableGroups.generator d23

private def wM23 : List Bool := schnorrDecodableGroups.encode d23 mElem23

private def wC23 : List Bool := schnorrDecodableGroups.encode d23 cElem23

private def stLazy23 : BHSimState :=
  { bh := { corrupted := ∅, senderSent := true, honestSubmitted := true, pubC := some wC23 }
    lazyRecvKey := true }

/-! ### `bhSimSync`, lazy equivocation, and ciphertext delivery on `d23` -/

example :
    let stSynced : BHSimState :=
      { bh := { corrupted := ∅, pubA := some wM23, pubB := some wC23, recvActive := true,
                senderSent := true, honestSubmitted := true, pubC := some wC23 }
        lazyRecvKey := true }
    let smLive : SmtStatus := { submitted := true, live := true, receiverActive := true }
    let bhCorrupt1 : BHState := { corrupted := {1}, pubA := some wM23, honestSubmitted := true }
    bhSimSync schnorrDecodableGroups d23 stSynced =
        (queryNet (NetQ := AdaptiveNetQ 2 SmtInput SmtBackdoor)
            (NetR := AdaptiveNetR (List Bool) SmtStatus (Option (List Bool))) (.net .status) >>=
          fun _ => pure stSynced) ∧
      bhSimSyncSender schnorrDecodableGroups d23
          { submitted := false, live := false, receiverActive := false } stLazy23.bh =
        pure stLazy23.bh ∧
      bhSimSyncRecv schnorrDecodableGroups d23
          { submitted := true, live := false, receiverActive := true } stSynced.bh =
        pure stSynced.bh ∧
      bhSimSyncDeliver schnorrDecodableGroups d23 smLive { bh := bhCorrupt1 } bhCorrupt1 =
        (queryNet (.net .deliver) >>= fun _ =>
          queryNet (.party 1 .recv) >>= fun rM =>
            pure {
              bh := bhFinishSender schnorrDecodableGroups d23
                { bhCorrupt1 with pendingMsg := fsmtPartyOutOf rM } }) := by
  intro stSynced smLive bhCorrupt1
  have h1 : (1 : Fin 2) ∉ (∅ : Finset (Fin 2)) := Finset.notMem_empty 1
  have h0c : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have h1c : ¬ ((1 : Fin 2) ∉ ({1} : Finset (Fin 2))) := by decide
  refine ⟨?_, rfl, ?_, ?_⟩
  · dsimp only [bhSimSync]
    refine bind_congr fun rSt => ?_
    cases rSt with
    | party _ => rfl
    | corrupt _ => rfl
    | net sm =>
      simp only [bhSimSyncSender, bhSimSyncRecv, bhSimSyncDeliver, stSynced, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte, Option.isNone_some, pure_bind]
      by_cases hr : sm.receiverActive = true
      · simp only [hr, h1, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte, pure_bind,
          Bool.not_true, Bool.and_false, Bool.false_eq_true]
      · simp only [hr, Bool.and_false, Bool.false_eq_true, ↓reduceIte, pure_bind, Bool.not_true]
  · simp only [bhSimSyncRecv, stSynced, h1, not_false_eq_true, decide_true, Bool.and_self,
      ↓reduceIte, Option.isNone_some, Bool.false_eq_true]
  · simp only [bhSimSyncDeliver, bhCorrupt1, smLive, h0c, h1c, Bool.not_false, ↓reduceIte]
    rfl

example :
    bhSimDeliverC schnorrDecodableGroups d23 wC23 stLazy23 =
      (queryNet (.net .deliver) >>= fun _ =>
        pure (.net .ack, { stLazy23 with lazyRecvKey := false, simDelivered := true })) := by
  simp only [bhSimDeliverC, stLazy23, Bool.false_eq_true, ↓reduceIte, Option.isNone_none,
    decide_true, Bool.true_and]

example :
    bhSimBody schnorrDecodableGroups d23 (.corrupt 1) stLazy23 =
      (queryNet (.corrupt 1) >>= fun _ =>
        queryNet (.net .deliver) >>= fun _ =>
          queryNet (.party 1 .recv) >>= fun rM =>
            let rk :=
              match stLazy23.bh.pubC.bind (schnorrDecodableGroups.decode d23),
                  (fsmtPartyOutOf rM).bind (schnorrDecodableGroups.decode d23) with
              | some cE, some mE => some (schnorrDecodableGroups.encode d23 (cE - mE))
              | _, _ => none
            let bh₂ := { stLazy23.bh with corrupted := {1}, recvKey := rk }
            pure (.corrupt (some { current := .receiver rk none, history := none }),
              { stLazy23 with bh := bh₂, lazyRecvKey := false })) := by
  have hne : (1 : Fin 2) ≠ 0 := by decide
  simp only [bhSimBody, stLazy23, Finset.notMem_empty, ↓reduceIte, Finset.insert_empty, hne,
    bhViewOf]
  refine bind_congr fun _ => bind_congr fun _ => bind_congr fun rM => ?_
  cases (some wC23).bind (schnorrDecodableGroups.decode d23) <;>
    cases (fsmtPartyOutOf rM).bind (schnorrDecodableGroups.decode d23) <;> rfl

example (rev : Option (List Bool)) :
    let stSimDel : BHSimState := { stLazy23 with lazyRecvKey := false, simDelivered := true }
    let bh₂ := { stSimDel.bh with corrupted := {1}, delivered := rev }
    fsmtCorruptMsgOf (.corrupt (some { current := rev, history := none })) = rev ∧
      bhViewOf 1 bh₂ = .receiver none rev := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  exact ⟨rfl, by simp only [bhViewOf, stLazy23, h10, ↓reduceIte]⟩

/-! ### Ghost-free mid hybrid execution on `d23` -/

private def leakCProg23 : ProbOracleComp BHDummySpec Bool := do
  let _ ← ProbOracleComp.query (spec := BHDummySpec) (.inl (.party 0 (.send wM23)))
  let rC ← ProbOracleComp.query (spec := BHDummySpec) (.inr (.net .leakC))
  return match rC with
    | .net (.leak (some _)) => true
    | _ => false

example :
    ((bhMidPlainMachine schnorrDecodableGroups d23 ∅).run leakCProg23).eval = PMF.pure false := by
  change Machine.closeEval ((bhMidPlainMachine schnorrDecodableGroups d23 ∅).link leakCProg23) = _
  simp only [Machine.link, bhMidPlainMachine, Machine.closeEval_bind, Machine.closeEval_sample,
    ProbComp.eval_pure, PMF.pure_bind, Machine.closeEval_map, leakCProg23, StateT.run,
    Machine.runFrom_bind, Machine.runFrom_query, bhPlainHandle, Finset.notMem_empty, ↓reduceIte,
    Option.isNone_none, Bool.not_false, Bool.and_true, wM23, schnorrDecodableGroups.isElem_encode,
    bhPlainFinish, bhFinishArgs, bhNetStep, Machine.closeEval_pure, Machine.runFrom_pure,
    PMF.bind_bind, PMF.pure_map, PMF.map_bind, PMF.bind_const]

end CslibFrontierTests.Crypto.UCAdaptiveOTPErasingSim
