/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.UC.Constructions.GMW2PC.ActiveSeparation

/-!
# Behavioral tests for `UC.GMW2PC` hybrid protocol and active-OT separation

Tests concrete Boolean circuit evaluation (`andCircuit`, 4-gate `xorCircuit`, asymmetric
distinct-output `asymAndNotCircuit`), additive wire-share stepping (`stepLocalGate`,
`stepPrepMulGate`, `stepFinishMulGate`), `readView` honesty boundaries, repeated and out-of-order
request no-ops, symmetric mid-gate OT abort behavior, and the `C = {1}` active deadlock.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.UCGMW2PCProtocol

open Cslib Cslib.Circuits Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.GMW2PC
open Cslib.Crypto.Protocols.MPC (circuitFunctionality)

/-- Helper packing two single-bit party inputs into `Fin 2 → BitString 1`. -/
private def pairBit (a b : Bool) : Fin 2 → BitString 1 :=
  fun i _ => if i = 0 then a else b

/-- 2-gate asymmetric circuit delivering distinct outputs per party: party `0` gets `a ∧ b`
(gate `0`), party `1` gets `¬(a ∧ b)` (gate `1`). -/
private def asymAndNotCircuit : Circuit Boolean.signature (2 * 1) (2 * 1) where
  size := 2
  program :=
    let w0 : Wire (2 * 1) 0 := .input (finProdFinEquiv (0, 0))
    let w1 : Wire (2 * 1) 0 := .input (finProdFinEquiv (1, 0))
    let p1 : Program Boolean.signature (2 * 1) 1 :=
      Program.empty.gate ⟨Boolean.Op.and, fun j => if j = 0 then w0 else w1⟩
    p1.gate ⟨Boolean.Op.not, fun _ => .gate 0⟩
  outputs := fun outIdx =>
    if (finProdFinEquiv.symm outIdx).1 = 0 then .gate 0 else .gate 1

/-- 4-gate De Morgan XOR circuit `(a ∨ b) ∧ ¬(a ∧ b)`. -/
private def xorCircuit : Circuit Boolean.signature (2 * 1) (2 * 1) where
  size := 4
  program :=
    let w0 : Wire (2 * 1) 0 := .input (finProdFinEquiv (0, 0))
    let w1 : Wire (2 * 1) 0 := .input (finProdFinEquiv (1, 0))
    let p1 : Program Boolean.signature (2 * 1) 1 :=
      Program.empty.gate ⟨Boolean.Op.or, fun j => if j = 0 then w0 else w1⟩
    let p2 : Program Boolean.signature (2 * 1) 2 :=
      p1.gate ⟨Boolean.Op.and, fun j => if j = 0 then w0.castSucc else w1.castSucc⟩
    let p3 : Program Boolean.signature (2 * 1) 3 :=
      p2.gate ⟨Boolean.Op.not, fun _ => .gate 1⟩
    p3.gate ⟨Boolean.Op.and, fun j => if j = 0 then .gate 0 else .gate 2⟩
  outputs := fun _ => .gate 3

-- `andCircuit` computes Boolean conjunction for both parties on all four input pairs.
example (a b : Bool) (i : Fin 2) :
    circuitFunctionality 2 1 1 andCircuit (pairBit a b) i 0 = (a && b) := by
  cases a <;> cases b <;> fin_cases i <;> rfl

-- Stepping `xorCircuit` gate-by-gate using `stepPrepMulGate`, `stepFinishMulGate`, and
-- `stepLocalGate` reconstructs `a ⊕ b` for every input pair and mask pair.
example (a b m₀ m₁ : Bool) (i : Fin 2) :
    let w0 : Wire (2 * 1) xorCircuit.size := .input (finProdFinEquiv (0, 0))
    let w1 : Wire (2 * 1) xorCircuit.size := .input (finProdFinEquiv (1, 0))
    let g0 : Fin xorCircuit.size := ⟨0, by decide⟩
    let g1 : Fin xorCircuit.size := ⟨1, by decide⟩
    let g2 : Fin xorCircuit.size := ⟨2, by decide⟩
    let g3 : Fin xorCircuit.size := ⟨3, by decide⟩
    let st0 : GMWState 1 xorCircuit.size :=
      { ctrl := { inMask := fun p => some fun _ => if p = 0 then m₀ else m₁ }
        inputs := fun p => some fun _ => if p = 0 then a else b }
    let p0 := stepPrepMulGate st0 g0 w0 w1 true false
    let t00 := ((p0.gateOTSent g0).getD ⟨⟨false, false⟩, ⟨false, false⟩⟩).first.select
      (st0.wireShare1 w1)
    let t01 := ((p0.gateOTSent g0).getD ⟨⟨false, false⟩, ⟨false, false⟩⟩).second.select
      (st0.wireShare1 w0)
    let st1 := stepFinishMulGate p0 g0 .or w0 w1
      (some (.delivered t00)) (some (.delivered t01))
    let p1 := stepPrepMulGate st1 g1 w0 w1 false true
    let t10 := ((p1.gateOTSent g1).getD ⟨⟨false, false⟩, ⟨false, false⟩⟩).first.select
      (st1.wireShare1 w1)
    let t11 := ((p1.gateOTSent g1).getD ⟨⟨false, false⟩, ⟨false, false⟩⟩).second.select
      (st1.wireShare1 w0)
    let st2 := stepFinishMulGate p1 g1 .and w0 w1
      (some (.delivered t10)) (some (.delivered t11))
    let st3 := stepLocalGate xorCircuit st2 (show (2 : ℕ) < 4 by decide)
    let p3 := stepPrepMulGate st3 g3 (.gate g0) (.gate g2) true true
    let t30 := ((p3.gateOTSent g3).getD ⟨⟨false, false⟩, ⟨false, false⟩⟩).first.select
      (st3.wireShare1 (.gate g2))
    let t31 := ((p3.gateOTSent g3).getD ⟨⟨false, false⟩, ⟨false, false⟩⟩).second.select
      (st3.wireShare1 (.gate g0))
    let st4 := stepFinishMulGate p3 g3 .and (.gate g0) (.gate g2)
      (some (.delivered t30)) (some (.delivered t31))
    st4.ctrl.gateDone = 4 ∧ st4.reconstructOutput xorCircuit i 0 = xor a b := by
  cases a <;> cases b <;> cases m₀ <;> cases m₁ <;> fin_cases i <;> exact ⟨rfl, rfl⟩

-- `readView` boundary witness: in `gmwHybrid andCircuit` at `C = {0}`, `readView 1` (honest party)
-- returns `GMWNetR.view none`, while `readView 0` (corrupted party) returns `some (.party0 _)`.
example (κ : ℕ) (s : GMWState 1 andCircuit.size) :
    (((gmwHybrid andCircuit κ {0}).handle (.inr (.readView 1))).run s =
      pure (.view none, s)) ∧
    (((gmwHybrid andCircuit κ {0}).handle (.inr (.readView 0))).run s =
      pure (.view (some (s.extractView andCircuit 0)), s)) := by
  refine ⟨?_, ?_⟩
  · dsimp only [gmwHybrid, StateT.run]
    rw [ite_eq_right (by decide : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)))]
  · dsimp only [gmwHybrid, StateT.run]
    rw [ite_eq_left (by decide : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)))]

-- Asymmetric distinct-output circuit: `reconstructOutput` agrees with `circuitFunctionality` on
-- distinct per-party outputs (`a ∧ b` for party `0`, `¬(a ∧ b)` for party `1`).
example (a b m₀ m₁ : Bool) :
    let w0 : Wire (2 * 1) asymAndNotCircuit.size := .input (finProdFinEquiv (0, 0))
    let w1 : Wire (2 * 1) asymAndNotCircuit.size := .input (finProdFinEquiv (1, 0))
    let g0 : Fin asymAndNotCircuit.size := ⟨0, by decide⟩
    let st0 : GMWState 1 asymAndNotCircuit.size :=
      { ctrl := { inMask := fun p => some fun _ => if p = 0 then m₀ else m₁ }
        inputs := fun p => some fun _ => if p = 0 then a else b }
    let p0 := stepPrepMulGate st0 g0 w0 w1 true false
    let t0 := ((p0.gateOTSent g0).getD ⟨⟨false, false⟩, ⟨false, false⟩⟩).first.select
      (st0.wireShare1 w1)
    let t1 := ((p0.gateOTSent g0).getD ⟨⟨false, false⟩, ⟨false, false⟩⟩).second.select
      (st0.wireShare1 w0)
    let st1 := stepFinishMulGate p0 g0 .and w0 w1
      (some (.delivered t0)) (some (.delivered t1))
    let st2 := stepLocalGate asymAndNotCircuit st1 (show (1 : ℕ) < 2 by decide)
    let stDel0 : GMWState 1 asymAndNotCircuit.size :=
      { st2 with ctrl := { st2.ctrl with delivered := Function.update st2.ctrl.delivered 0 true } }
    let stDel1 : GMWState 1 asymAndNotCircuit.size :=
      { st2 with ctrl := { st2.ctrl with delivered := Function.update st2.ctrl.delivered 1 true } }
    st2.reconstructOutput asymAndNotCircuit 0 0 =
      circuitFunctionality 2 1 1 asymAndNotCircuit (pairBit a b) 0 0 ∧
    st2.reconstructOutput asymAndNotCircuit 1 0 =
      circuitFunctionality 2 1 1 asymAndNotCircuit (pairBit a b) 1 0 ∧
    st2.reconstructOutput asymAndNotCircuit 0 0 = (a && b) ∧
    st2.reconstructOutput asymAndNotCircuit 1 0 = !(a && b) ∧
    (match stDel0.extractView asymAndNotCircuit 0, stDel0.extractView asymAndNotCircuit 1 with
      | .party0 v0, .party1 v1 =>
        (v0.peerOutShare.map fun p => xor (st2.wireShare0 (.gate g0)) (p 0)) = some (a && b) ∧
        v1.peerOutShare = none
      | _, _ => False) ∧
    (match stDel1.extractView asymAndNotCircuit 0, stDel1.extractView asymAndNotCircuit 1 with
      | .party0 v0, .party1 v1 =>
        v0.peerOutShare = none ∧
        (v1.peerOutShare.map fun p => xor (p 0) (st2.wireShare1 (.gate ⟨1, by decide⟩))) =
          some (!(a && b))
      | _, _ => False) := by
  cases a <;> cases b <;> cases m₀ <;> cases m₁ <;>
    exact ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

-- Repeated and out-of-order model boundaries: a second `.input` for the same party is ignored,
-- `finishMulGate` before `prepMulGate` is a no-op, and `deliverOutput` before `gateDone = size`
-- is a no-op.
example (κ : ℕ) (C : Finset (Fin 2)) (x x' : BitString 1) :
    let s1 : GMWState 1 andCircuit.size :=
      { inputs := Function.update (fun _ => none) 0 (some x) }
    (((gmwHybrid andCircuit κ C).handle (.inl (0, .input x'))).run s1 = pure (none, s1)) ∧
    (((gmwHybrid andCircuit κ C).handle (.inr .finishMulGate)).run s1 = pure (.ack, s1)) ∧
    (((gmwHybrid andCircuit κ C).handle (.inr (.deliverOutput 0))).run s1 = pure (.ack, s1)) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [gmwHybrid, StateT.run]
    simp only [Function.update_self, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
  · dsimp only [gmwHybrid, handleFinishMulGate, StateT.run, GMWControl.canFinishMul]
    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  · dsimp only [gmwHybrid, StateT.run, GMWControl.canDeliver, GMWControl.inputsShared]
    simp only [Option.isSome_none, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

-- Mid-gate OT abort witness (both slots): when either the first or second OT session returns
-- `some .aborted`, `stepFinishMulGate` sets `ctrl.aborted = true` and `partyOutput` returns
-- `some .aborted` for both undelivered parties.
example (o : Option (OTOutput Bool)) (s : GMWState 1 andCircuit.size)
    (hndel : ∀ i, s.ctrl.delivered i = false) (i : Fin 2) :
    let g0 : Fin andCircuit.size := ⟨0, Nat.zero_lt_one⟩
    let w0 : Wire (2 * 1) andCircuit.size := .input (finProdFinEquiv (0, 0))
    let w1 : Wire (2 * 1) andCircuit.size := .input (finProdFinEquiv (1, 0))
    let sAb0 := stepFinishMulGate s g0 .and w0 w1 (some .aborted) o
    let sAb1 := stepFinishMulGate s g0 .and w0 w1 o (some .aborted)
    sAb0.ctrl.aborted = true ∧ sAb0.partyOutput andCircuit i = some .aborted ∧
    sAb1.ctrl.aborted = true ∧ sAb1.partyOutput andCircuit i = some .aborted := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp only [stepFinishMulGate, GMWState.partyOutput, hndel i, Bool.false_eq_true, ↓reduceIte]
  · cases o with
    | none => rfl
    | some o' => cases o' <;> rfl
  · cases o with
    | none =>
      simp only [stepFinishMulGate, GMWState.partyOutput, hndel i, Bool.false_eq_true, ↓reduceIte]
    | some o' =>
      cases o' <;>
        simp only [stepFinishMulGate, GMWState.partyOutput, hndel i, Bool.false_eq_true, ↓reduceIte]

-- Concrete `C = {1}` active deadlock witness: even when both `fot` sessions have valid delivered
-- sender messages and receiver choices, `finishMulGate` under `gmwFotProtocol andCircuit` at
-- `C = {1}` leaves `s` unchanged (`gateDone = 0`).
example (κ : ℕ) (m₀ m₁ : BitString 1) (r sc : Bool) :
    let sIn : GMWState 1 andCircuit.size :=
      { ctrl := { inMask :=
          Function.update (Function.update (fun _ => none) 0 (some m₀)) 1 (some m₁) }
        inputs := Function.update (Function.update (fun _ => none) 0 (some fun _ => true))
          1 (some fun _ => true) }
    let sP := stepPrepMulGate sIn ⟨0, Nat.zero_lt_one⟩
      (.input (finProdFinEquiv (0, 0))) (.input (finProdFinEquiv (1, 0))) r sc
    let otDel : Fin (2 * andCircuit.size) → OTState Bool := fun _ =>
      { senderMsgs := some ⟨false, true⟩, receiverChoice := some true, delivered := true }
    Machine.closeEval
        (((corruptRouter ({1} : Finset (Fin 2)) (gmwFotProtocol andCircuit κ {1})).handle
          (.inr (.inr (.outer .finishMulGate)))).run (sP, otDel)) =
      PMF.pure (.inr (.inl .ack), (sP, otDel)) ∧ sP.ctrl.gateDone = 0 := by
  intro sIn sP otDel
  refine ⟨?_, rfl⟩
  have hmem1 : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := by decide
  have hcan : sP.ctrl.canFinishMul = true := rfl
  have hgd : sP.ctrl.gateDone = 0 := rfl
  have hlt : sP.ctrl.gateDone < andCircuit.size := Nat.zero_lt_one
  have hbw : binaryWires (andCircuit.program.lines ⟨0, Nat.zero_lt_one⟩) =
      some (.and, .input (finProdFinEquiv (0, 0)), .input (finProdFinEquiv (1, 0))) := rfl
  erw [closeEval_corruptRouter_inr_inr]
  dsimp only [gmwFotProtocol, composeMulti, composeFamily]
  erw [Machine.closeEval_comp_handle, multiHybridWrap_handle_inr_outer, Machine.runFrom_map,
    Machine.closeEval_map, PMF.map_comp, PMF.map_comp]
  dsimp only [gmwHybrid, handleFinishMulGate, StateT.run]
  rw [ite_eq_left hcan, dite_eq_left hlt,
    show (⟨sP.ctrl.gateDone, hlt⟩ : Fin andCircuit.size) = ⟨0, Nat.zero_lt_one⟩ from
      Fin.ext hgd,
    hbw]
  dsimp only
  simp only [queryOT]
  have hdrop (b : Bool) : Machine.closeEval (((corruptRouter ({1} : Finset (Fin 2))
      ((fot Bool).toProtocol κ {1})).handle (.inl (1, OTInput.query))).run
        (otDel (GMW2PC.slot ⟨0, Nat.zero_lt_one⟩ b))) =
      PMF.pure (none, otDel (GMW2PC.slot ⟨0, Nat.zero_lt_one⟩ b)) := by
    rw [corruptRouter_handle_inl_of_mem _ _ hmem1]; rfl
  erw [closeEval_runFrom_sessionRouter_liftMultiParty_query_pure {1} _ _ _ _ _ _
    (hdrop false), Function.update_eq_self]
  erw [closeEval_runFrom_sessionRouter_liftMultiParty_query_pure {1} _ _ _ _ _ _
    (hdrop true), Function.update_eq_self]
  erw [liftMultiParty_pure, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  rfl

end CslibFrontierTests.Crypto.UCGMW2PCProtocol
