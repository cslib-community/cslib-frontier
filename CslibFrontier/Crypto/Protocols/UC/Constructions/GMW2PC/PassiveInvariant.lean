/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.GMW2PC.PassiveDefs
public import CslibFrontier.Crypto.Protocols.UC.Constructions.GMW2PC.WireInv
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UpdateSimp

/-!
# Closed-Step Equations and State Invariant for Passive-OT Two-Party GMW

This module provides single-step `Machine.closeEval` equations for `gmwPassiveProtocol C_circ`
and establishes the real-execution invariant `GMWRealInv` together with its preservation lemma
`passive_keep`. It is internal to `GMW2PC.Concrete` and `GMW2PC.PassiveSimulation` and is not
re-exported publicly.

## Main definitions

* `Cslib.Crypto.Protocols.UC.GMW2PC.PassiveState`: product state of `gmwPassiveProtocol`.
* `Cslib.Crypto.Protocols.UC.GMW2PC.stepOTState`, `Cslib.Crypto.Protocols.UC.GMW2PC.prepMulOT`,
  `Cslib.Crypto.Protocols.UC.GMW2PC.gmwPartyStep`, `Cslib.Crypto.Protocols.UC.GMW2PC.otPartyStep`:
  deterministic transition helpers matching `fot Bool` and `gmwHybrid`.
* `Cslib.Crypto.Protocols.UC.GMW2PC.GMWRealInv`: inductive real-world invariant relating `GMWState`
  control flags, wire shares, multiplication masks, and `fot Bool` session states.

## Main results

* `Cslib.Crypto.Protocols.UC.GMW2PC.gmwPassive_closeEval_inl`,
  `Cslib.Crypto.Protocols.UC.GMW2PC.gmwPassive_closeEval_inr_inl`,
  `Cslib.Crypto.Protocols.UC.GMW2PC.gmwPassive_closeEval_inr_inr_sub`,
  `Cslib.Crypto.Protocols.UC.GMW2PC.gmwPassive_closeEval_inr_inr_outer`: single-activation
  `Machine.closeEval` equations for `corruptRouter C (gmwPassiveProtocol C_circ κ C)`.
* `Cslib.Crypto.Protocols.UC.GMW2PC.sessionRouter_queryOT`,
  `Cslib.Crypto.Protocols.UC.GMW2PC.sessionRouter_prepMulOT`: subroutine `fot` routing lemmas under
  `sessionRouter ∅`.
* `Cslib.Crypto.Protocols.UC.GMW2PC.passive_keep`: `GMWRealInv` is preserved by every activation of
  `corruptRouter C (gmwPassiveProtocol C_circ κ C)`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.GMW2PC

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open Cslib.Crypto.Protocols.MPC (circuitFunctionality)

/-- Product state of `gmwPassiveProtocol C_circ` (hybrid GMW state paired with `2 * gCount`
underlying `fot Bool` states). -/
abbrev PassiveState (n gCount : ℕ) : Type :=
  GMWState n gCount × (Fin (2 * gCount) → OTState Bool)

/-- Injectivity of `slot g b` into `(g, b)`. -/
private theorem slot_eq_iff {gCount : ℕ} (g₁ g₂ : Fin gCount) (b₁ b₂ : Bool) :
    slot g₁ b₁ = slot g₂ b₂ ↔ g₁ = g₂ ∧ b₁ = b₂ := by
  constructor
  · intro h
    cases b₁ <;> cases b₂
    · refine ⟨Fin.ext ?_, rfl⟩
      have hv := congrArg Fin.val h
      simp [slot] at hv
      omega
    · exfalso
      have hv := congrArg Fin.val h
      simp [slot] at hv
      omega
    · exfalso
      have hv := congrArg Fin.val h
      simp [slot] at hv
      omega
    · refine ⟨Fin.ext ?_, rfl⟩
      have hv := congrArg Fin.val h
      simp [slot] at hv
      omega
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Distinct halves `slot g₁ false` and `slot g₂ true` never collide. -/
theorem slot_false_ne_true {gCount : ℕ} (g₁ g₂ : Fin gCount) :
    slot g₁ false ≠ slot g₂ true := fun h => by
  have hiff := (slot_eq_iff g₁ g₂ false true).mp h
  cases hiff.2

/-- Full `OTState Bool` transition corresponding to `fot`'s `onBackdoor` handler. -/
def stepOTState (q : OTBackdoor) (st : OTState Bool) : OTState Bool :=
  match q with
  | .query => st
  | .deliver =>
    if st.senderMsgs.isSome && st.receiverChoice.isSome && !st.aborted then
      { st with delivered := true }
    else st
  | .abort => if !st.delivered then { st with aborted := true } else st

/-- `stepOTState` preserves `senderMsgs` and `receiverChoice`, and its `status` matches
`stepOTStatus`. -/
theorem stepOTState_fields (q : OTBackdoor) (st : OTState Bool) :
    (stepOTState q st).senderMsgs = st.senderMsgs ∧
      (stepOTState q st).receiverChoice = st.receiverChoice ∧
      (stepOTState q st).status = (stepOTStatus q st.status).2 := by
  cases q <;>
    dsimp only [stepOTState, stepOTStatus, OTState.status] <;>
    (try split_ifs) <;>
    simp_all

/-- Combined OT state update executed by `handlePrepMulGate` across both slots of gate `g₀`. -/
@[expose] def prepMulOT {gCount : ℕ} (ot : Fin (2 * gCount) → OTState Bool)
    (g₀ : Fin gCount) (a₀ b₀ a₁ b₁ r sc : Bool) : Fin (2 * gCount) → OTState Bool :=
  let s0 := Function.update ot (slot g₀ false)
    (if (ot (slot g₀ false)).senderMsgs.isNone then
      { ot (slot g₀ false) with senderMsgs := some ⟨r, xor r a₀⟩ }
    else ot (slot g₀ false))
  let s1 := Function.update s0 (slot g₀ true)
    (if (s0 (slot g₀ true)).senderMsgs.isNone then
      { s0 (slot g₀ true) with senderMsgs := some ⟨sc, xor sc b₀⟩ }
    else s0 (slot g₀ true))
  let s2 := Function.update s1 (slot g₀ false)
    (if (s1 (slot g₀ false)).receiverChoice.isNone then
      { s1 (slot g₀ false) with receiverChoice := some b₁ }
    else s1 (slot g₀ false))
  Function.update s2 (slot g₀ true)
    (if (s2 (slot g₀ true)).receiverChoice.isNone then
      { s2 (slot g₀ true) with receiverChoice := some a₁ }
    else s2 (slot g₀ true))

/-- Deterministic state and reply step of `gmwHybrid` on party input `(i, inp)`. -/
@[expose] def gmwPartyStep {n k : ℕ} (C_circ : Circuit Boolean.signature (2 * n) (2 * k))
    (i : Fin 2) (inp : SFEInput (BitString n)) (g : GMWState n C_circ.size) :
    Option (SFEOutput (BitString k)) × GMWState n C_circ.size :=
  match inp with
  | .input val =>
    if (g.inputs i).isNone then (none, { g with inputs := Function.update g.inputs i (some val) })
    else (none, g)
  | .query => (g.partyOutput C_circ i, g)

/-- Deterministic single-step transition of an honest `fot Bool` session on party input `(i, inp)`.
-/
@[expose] def otPartyStep (i : Fin 2) (inp : OTInput Bool) (st : OTState Bool) :
    Option (OTOutput Bool) × OTState Bool :=
  if i = 0 then
    match inp with
    | .send msgs =>
      (none, if st.senderMsgs.isNone then { st with senderMsgs := some msgs } else st)
    | _ => (none, st)
  else
    match inp with
    | .choose b =>
      (none, if st.receiverChoice.isNone then { st with receiverChoice := some b } else st)
    | .query => (st.receiverOutput, st)
    | _ => (none, st)

/-- Closed step of `gmwPassiveProtocol C_circ` on an unrouted party input `.inl (i, inp)`. -/
private theorem gmwPassive_closeEval_party {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (inp : SFEInput (BitString n))
    (g : GMWState n C_circ.size) (ot : Fin (2 * C_circ.size) → OTState Bool) :
    Machine.closeEval (((gmwPassiveProtocol C_circ κ C).handle (.inl (i, inp))).run (g, ot)) =
      PMF.pure ((gmwPartyStep C_circ i inp g).1, ((gmwPartyStep C_circ i inp g).2, ot)) := by
  dsimp only [gmwPassiveProtocol]
  erw [Machine.closeEval_comp_handle, multiHybridWrap_handle_inl]
  cases inp <;> dsimp only [gmwHybrid, gmwPartyStep, StateT.run] <;> (try split_ifs) <;>
    uc_norm [liftMultiParty_pure]

/-- Closed step of `corruptRouter C (gmwPassiveProtocol C_circ κ C)` on party input `.inl`. -/
theorem gmwPassive_closeEval_inl {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (inp : SFEInput (BitString n)) (s : PassiveState n C_circ.size) :
    (Machine.closeEval (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle
        (.inl (i, inp))).run s) :
        PMF (Option (SFEOutput (BitString k)) × PassiveState n C_circ.size)) =
      if i ∈ C then PMF.pure (none, s)
      else
        PMF.pure ((gmwPartyStep C_circ i inp s.1).1, ((gmwPartyStep C_circ i inp s.1).2, s.2)) := by
  split_ifs with hi
  · rw [corruptRouter_handle_inl_of_mem _ _ hi]
    exact Machine.closeEval_pure _
  · rw [corruptRouter_handle_inl_of_notMem _ _ hi]
    exact gmwPassive_closeEval_party C_circ κ C i inp s.1 s.2

/-- Closed step of `corruptRouter C (gmwPassiveProtocol C_circ κ C)` on adversary-routed party
input `.inr (.inl (i, inp))`. -/
theorem gmwPassive_closeEval_inr_inl {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (inp : SFEInput (BitString n)) (s : PassiveState n C_circ.size) :
    (Machine.closeEval (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle
        (.inr (.inl (i, inp)))).run s) :
        PMF (GMWPassiveNetR n k C_circ.size × PassiveState n C_circ.size)) =
      if i ∈ C then
        PMF.pure (.inl (gmwPartyStep C_circ i inp s.1).1, ((gmwPartyStep C_circ i inp s.1).2, s.2))
      else PMF.pure (.inl none, s) := by
  split_ifs with hi
  · erw [closeEval_corruptRouter_inr_inl_mem C _ hi, gmwPassive_closeEval_party, PMF.pure_map]
    rfl
  · exact closeEval_corruptRouter_inr_inl_notMem C _ hi _ _

/-- Closed network step of an honest (`C = ∅`) `fot Bool` session. -/
private theorem fot_empty_closeEval_inr (κ : ℕ) (sq : RoutedNetQ 2 (OTInput Bool) OTBackdoor)
    (st : OTState Bool) :
    Machine.closeEval (((corruptRouter ∅ ((fot Bool).toProtocol κ ∅)).handle (.inr sq)).run st) =
      match sq with
      | .inl _ => PMF.pure (.inl none, st)
      | .inr bq => PMF.pure (.inr (stepOTStatus bq st.status).1, stepOTState bq st) := by
  rcases sq with ⟨i, x⟩ | bq
  · rw [corruptRouter_handle_inr_inl_of_notMem _ _ (Finset.notMem_empty i)]
    exact Machine.closeEval_pure _
  · rw [corruptRouter_handle_inr_inr]
    erw [StateT.run_map]
    cases bq with
    | query =>
      dsimp only [IdealFunctionality.toProtocol, fot, StateT.run, stepOTStatus, stepOTState,
        OTState.status]
      uc_norm [ProbComp.eval_pure]
    | deliver | abort =>
      dsimp only [IdealFunctionality.toProtocol, fot, StateT.run, stepOTStatus, stepOTState,
        OTState.status]
      split_ifs <;> uc_norm [ProbComp.eval_pure]

/-- Closed subroutine-network step of `corruptRouter C (gmwPassiveProtocol C_circ κ C)` on
`.inr (.inr (.sub j sq))`. -/
theorem gmwPassive_closeEval_inr_inr_sub {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    (j : Fin (2 * C_circ.size)) (sq : RoutedNetQ 2 (OTInput Bool) OTBackdoor)
    (s : PassiveState n C_circ.size) :
    (Machine.closeEval (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle
        (.inr (.inr (.sub j sq)))).run s) :
        PMF (GMWPassiveNetR n k C_circ.size × PassiveState n C_circ.size)) =
      match sq with
      | .inl _ => PMF.pure (.inr (.inr (.inl none)), s)
      | .inr bq =>
        PMF.pure (.inr (.inr (.inr (stepOTStatus bq (s.2 j).status).1)),
          (s.1, Function.update s.2 j (stepOTState bq (s.2 j)))) := by
  erw [closeEval_corruptRouter_inr_inr]
  dsimp only [gmwPassiveProtocol]
  erw [Machine.closeEval_comp_handle, multiHybridWrap_handle_inr_sub, Machine.runFrom_map,
    Machine.closeEval_map, Machine.runFrom_query, Machine.closeEval_map, fot_empty_closeEval_inr]
  rcases sq with ⟨i, x⟩ | bq <;> erw [PMF.pure_map, PMF.pure_map, PMF.pure_map, PMF.pure_map]
  · dsimp only
    erw [Function.update_eq_self]
    rfl
  · rfl

/-- Closed outer-network step of `corruptRouter C (gmwPassiveProtocol C_circ κ C)` on
`.inr (.inr (.outer gq))`. -/
theorem gmwPassive_closeEval_inr_inr_outer {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    (gq : GMWNetQ) (s : PassiveState n C_circ.size) :
    (Machine.closeEval (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle
        (.inr (.inr (.outer gq)))).run s) :
        PMF (GMWPassiveNetR n k C_circ.size × PassiveState n C_circ.size)) =
      (Machine.closeEval ((sessionRouter ∅ fun (_ : Fin (2 * C_circ.size)) =>
          (fot Bool).toProtocol κ ∅).runFrom
          (liftMultiParty (((gmwHybrid C_circ κ C).handle (.inr gq)).run s.1)) s.2)).map
        fun ((r, gmw), ot) => (.inr (.inl r), (gmw, ot)) := by
  erw [closeEval_corruptRouter_inr_inr]
  dsimp only [gmwPassiveProtocol]
  erw [Machine.closeEval_comp_handle, multiHybridWrap_handle_inr_outer, Machine.runFrom_map,
    Machine.closeEval_map, PMF.map_comp, PMF.map_comp]
  rfl

/-- Routing a single `queryOT j i inp` step through `sessionRouter ∅ (fot Bool)` reduces to
the deterministic transition `otPartyStep i inp`. -/
theorem sessionRouter_queryOT {m : ℕ} (κ : ℕ) (j : Fin m) (i : Fin 2) (inp : OTInput Bool)
    (ot : Fin m → OTState Bool) {β : Type}
    (k : Option (OTOutput Bool) → ProbOracleComp (multiPartySpec m 2 (OTInput Bool)
      (OTOutput Bool)) β) :
    Machine.closeEval ((sessionRouter ∅ fun (_ : Fin m) => (fot Bool).toProtocol κ ∅).runFrom
        (liftMultiParty (queryOT j i inp >>= k)) ot) =
      Machine.closeEval ((sessionRouter ∅ fun (_ : Fin m) => (fot Bool).toProtocol κ ∅).runFrom
        (liftMultiParty (k (otPartyStep i inp (ot j)).1))
        (Function.update ot j (otPartyStep i inp (ot j)).2)) := by
  refine closeEval_runFrom_sessionRouter_liftMultiParty_query_pure
    (∅ : Finset (Fin 2)) (fun _ => (fot Bool).toProtocol κ ∅) ⟨j, i, inp⟩ ot _ _ k ?_
  rw [corruptRouter_handle_inl_of_notMem _ _ (Finset.notMem_empty i)]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · cases inp
    · dsimp only [IdealFunctionality.toProtocol, fot, otPartyStep, StateT.run, corruptRouter]
      simp only [↓reduceIte]
      split_ifs <;> uc_norm [ProbComp.eval_pure]
    · dsimp only [IdealFunctionality.toProtocol, fot, otPartyStep, StateT.run, corruptRouter]
      simp only [↓reduceIte]
      uc_norm [ProbComp.eval_pure]
    · dsimp only [IdealFunctionality.toProtocol, fot, otPartyStep, StateT.run, corruptRouter]
      simp only [↓reduceIte]
      uc_norm [ProbComp.eval_pure]
  · cases inp
    · dsimp only [IdealFunctionality.toProtocol, fot, otPartyStep, StateT.run, corruptRouter]
      simp only [ite_eq_right (by decide : ¬((1 : Fin 2) = 0))]
      uc_norm [ProbComp.eval_pure]
    · dsimp only [IdealFunctionality.toProtocol, fot, otPartyStep, StateT.run, corruptRouter]
      simp only [ite_eq_right (by decide : ¬((1 : Fin 2) = 0))]
      split_ifs <;> uc_norm [ProbComp.eval_pure]
    · dsimp only [IdealFunctionality.toProtocol, fot, otPartyStep, StateT.run, corruptRouter]
      simp only [ite_eq_right (by decide : ¬((1 : Fin 2) = 0))]
      uc_norm [ProbComp.eval_pure]

/-- Batched reduction of the four `queryOT` calls issued by `handlePrepMulGate` to `prepMulOT`. -/
theorem sessionRouter_prepMulOT {gCount : ℕ} (κ : ℕ)
    (g₀ : Fin gCount) (a₀ b₀ a₁ b₁ r sc : Bool) (ot : Fin (2 * gCount) → OTState Bool)
    {β : Type} (k : β) :
    Machine.closeEval ((sessionRouter ∅
        fun (_ : Fin (2 * gCount)) => (fot Bool).toProtocol κ ∅).runFrom
        (liftMultiParty (do
          let _ ← queryOT (slot g₀ false) 0 (.send ⟨r, xor r a₀⟩)
          let _ ← queryOT (slot g₀ true) 0 (.send ⟨sc, xor sc b₀⟩)
          let _ ← queryOT (slot g₀ false) 1 (.choose b₁)
          let _ ← queryOT (slot g₀ true) 1 (.choose a₁)
          pure k)) ot) =
      Machine.closeEval ((sessionRouter ∅
        fun (_ : Fin (2 * gCount)) => (fot Bool).toProtocol κ ∅).runFrom
        (liftMultiParty (pure k)) (prepMulOT ot g₀ a₀ b₀ a₁ b₁ r sc)) := by
  erw [sessionRouter_queryOT κ, sessionRouter_queryOT κ,
    sessionRouter_queryOT κ, sessionRouter_queryOT κ]
  rfl

/-- Real-execution state invariant relating `GMWState` control flags, wire-sharing (`WireInv`),
and the `2 * C_circ.size` underlying `fot Bool` session states. -/
structure GMWRealInv {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k))
    (s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)) : Prop where
  /-- A sampled input-sharing mask implies the corresponding party input was submitted. -/
  mask_imp_input : ∀ i : Fin 2, (s.1.ctrl.inMask i).isSome = true → (s.1.inputs i).isSome = true
  /-- Completed gate counter never exceeds `C_circ.size`. -/
  gateDone_le : s.1.ctrl.gateDone ≤ C_circ.size
  /-- Once both input-sharing masks exist, `s.1.WireInv C_circ x` holds for the inputs `x`. -/
  wireInv : s.1.ctrl.inputsShared = true → ∃ x : Fin 2 → BitString n, s.1.WireInv C_circ x
  /-- Advancing past gate `0` requires both inputs to be shared. -/
  pos_gateDone_inputsShared : 0 < s.1.ctrl.gateDone → s.1.ctrl.inputsShared = true
  /-- A prepared multiplication gate requires both inputs to be shared. -/
  curPrep_inputsShared : s.1.ctrl.curPrep = true → s.1.ctrl.inputsShared = true
  /-- Output delivery requires shared inputs and completion of all `C_circ.size` gates. -/
  delivered_ready : ∀ i : Fin 2,
    s.1.ctrl.delivered i = true → s.1.ctrl.inputsShared = true ∧ s.1.ctrl.gateDone = C_circ.size
  /-- When `curPrep = true`, the current gate `gateDone < C_circ.size` is a binary gate. -/
  curPrep_mul : s.1.ctrl.curPrep = true → ∃ hlt : s.1.ctrl.gateDone < C_circ.size,
    ∃ op w₀ w₁, binaryWires (C_circ.program.lines ⟨s.1.ctrl.gateDone, hlt⟩) = some (op, w₀, w₁)
  /-- Unprepared / future OT session pairs still have empty sender and receiver inputs. -/
  ot_unused_ge : ∀ g' : Fin C_circ.size,
    (s.1.ctrl.gateDone < g'.val ∨ (g'.val = s.1.ctrl.gateDone ∧ s.1.ctrl.curPrep = false)) →
    ∀ b : Bool, (s.2 (slot g' b)).senderMsgs = none ∧ (s.2 (slot g' b)).receiverChoice = none
  /-- While `curPrep = true`, both OT sessions of the current gate match `gateMasks` and wire
  shares. -/
  ot_curPrep : s.1.ctrl.curPrep = true → ∀ (hlt : s.1.ctrl.gateDone < C_circ.size) {op w₀ w₁},
    binaryWires (C_circ.program.lines ⟨s.1.ctrl.gateDone, hlt⟩) = some (op, w₀, w₁) →
    let g : Fin C_circ.size := ⟨s.1.ctrl.gateDone, hlt⟩
    let masks := (s.1.gateMasks g).getD ⟨false, false⟩
    (s.2 (slot g false)).senderMsgs = some ⟨masks.fstBit, xor masks.fstBit (s.1.wireShare0 w₀)⟩ ∧
    (s.2 (slot g false)).receiverChoice = some (s.1.wireShare1 w₁) ∧
    (s.2 (slot g true)).senderMsgs = some ⟨masks.sndBit, xor masks.sndBit (s.1.wireShare0 w₁)⟩ ∧
    (s.2 (slot g true)).receiverChoice = some (s.1.wireShare1 w₀)
  /-- Recorded OT outputs are `none` at or above `gateDone`. -/
  gateOTOut_ge : ∀ g' : Fin C_circ.size, s.1.ctrl.gateDone ≤ g'.val → s.1.gateOTOut g' = none

/-- Under `GMWRealInv`, once `inputsShared = true`, `s.1` agrees with an all-submitted `SFEState`
whose ideal circuit evaluation equals `circuitFunctionality 2 n k C_circ x`. -/
theorem gmwRealInv_inputsShared_eval {n k : ℕ}
    {C_circ : Circuit Boolean.signature (2 * n) (2 * k)}
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (h : GMWRealInv C_circ s) (his : s.1.ctrl.inputsShared = true) :
    let sF : SFEState 2 (BitString n) :=
      { inputs := s.1.inputs, delivered := s.1.ctrl.delivered, aborted := s.1.ctrl.aborted }
    ∃ x : Fin 2 → BitString n, s.1.WireInv C_circ x ∧
      sF.allSubmitted = true ∧
      sF.eval? (circuitFunctionality 2 n k C_circ) =
        some (circuitFunctionality 2 n k C_circ x) := by
  intro sF
  obtain ⟨x, hx⟩ := h.wireInv his
  refine ⟨x, hx, ?_, ?_⟩
  · have hsub : ∀ i : Fin 2, (sF.inputs i).isSome = true := fun i => by
      fin_cases i <;> simp [sF, hx.input0, hx.input1]
    simp [SFEState.allSubmitted, hsub]
  · have hsub : ∀ i : Fin 2, (sF.inputs i).isSome := fun i => by
      fin_cases i <;> simp [sF, hx.input0, hx.input1]
    dsimp only [SFEState.eval?]
    split_ifs
    congr 2
    funext i
    fin_cases i <;> simp [sF, hx.input0, hx.input1]

/-- Under `GMWRealInv`, the projected `SFEState.partyOutput` agrees with `GMWState.partyOutput`
at every party `i`. -/
theorem gmwRealInv_partyOutput_eq {n k : ℕ}
    {C_circ : Circuit Boolean.signature (2 * n) (2 * k)}
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (h : GMWRealInv C_circ s) (i : Fin 2) :
    ({ inputs := s.1.inputs, delivered := s.1.ctrl.delivered, aborted := s.1.ctrl.aborted } :
        SFEState 2 (BitString n)).partyOutput (circuitFunctionality 2 n k C_circ) i =
      s.1.partyOutput C_circ i := by
  dsimp only [SFEState.partyOutput, GMWState.partyOutput]
  by_cases hd : s.1.ctrl.delivered i = true
  · obtain ⟨his, hdone⟩ := h.delivered_ready i hd
    obtain ⟨x, hx, _, hev⟩ := gmwRealInv_inputsShared_eval h his
    simp only [hd, ↓reduceIte]
    rw [hev]
    simp only [Option.map_some, Option.some.injEq, SFEOutput.output.injEq]
    exact (gmwState_reconstructOutput_eq hx hdone i).symm
  · simp [hd]

/-- `GMWRealInv` is preserved by `stepLocalGate`. -/
private theorem gmwRealInv_stepLocalGate {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k))
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (hs : GMWRealInv C_circ s) (hcan : s.1.ctrl.canStepGate = true)
    (hlt : s.1.ctrl.gateDone < C_circ.size) :
    GMWRealInv C_circ (stepLocalGate C_circ s.1 hlt, s.2) := by
  have his : s.1.ctrl.inputsShared = true := by
    simp only [GMWControl.canStepGate, Bool.and_eq_true] at hcan
    exact hcan.1.2
  obtain ⟨x, hx⟩ := hs.wireInv his
  have hw' := wireInv_stepLocalGate C_circ hx hlt
  dsimp only [stepLocalGate] at hw' ⊢
  cases hln : C_circ.program.lines ⟨s.1.ctrl.gateDone, hlt⟩ with
  | mk op ws =>
    cases op with
    | const _ | not =>
      refine ⟨hs.mask_imp_input, hlt, fun _ => ⟨x, by simpa [hln] using hw'⟩,
        fun _ => his, fun h => by simp at h, fun i hd => ?_,
        fun h => by simp at h, fun g' hg' b => ?_, fun h => by simp at h,
        fun g' hg' => hs.gateOTOut_ge g' (Nat.le_of_succ_le hg')⟩
      · obtain ⟨_, hdone⟩ := hs.delivered_ready i hd
        omega
      · refine hs.ot_unused_ge g' ?_ b
        rcases hg' with hgt | ⟨heq, _⟩
        · exact .inl (Nat.lt_trans (Nat.lt_succ_self _) hgt)
        · exact .inl (by dsimp only at heq; omega)
    | and | or => exact hs

/-- Before all circuit gates finish (`gateDone < C_circ.size`), no party output is delivered. -/
theorem gmwRealInv_delivered_false_of_lt {n k : ℕ}
    {C_circ : Circuit Boolean.signature (2 * n) (2 * k)}
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (hs : GMWRealInv C_circ s) (hlt : s.1.ctrl.gateDone < C_circ.size) (i : Fin 2) :
    s.1.ctrl.delivered i = false := by
  by_contra hc
  obtain ⟨_, hdone⟩ := hs.delivered_ready i (by simpa using hc)
  omega

/-- `GMWRealInv` is preserved by `stepPrepMulGate` paired with `prepMulOT`. -/
private theorem gmwRealInv_stepPrepMulGate {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k))
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (hs : GMWRealInv C_circ s) (hcan : s.1.ctrl.canStepGate = true)
    (hlt : s.1.ctrl.gateDone < C_circ.size) {op : BinaryGate}
    {w₀ w₁ : Wire (2 * n) C_circ.size}
    (hbw : binaryWires (C_circ.program.lines ⟨s.1.ctrl.gateDone, hlt⟩) = some (op, w₀, w₁))
    (r sc : Bool) :
    let g₀ : Fin C_circ.size := ⟨s.1.ctrl.gateDone, hlt⟩
    GMWRealInv C_circ (stepPrepMulGate s.1 g₀ w₀ w₁ r sc,
      prepMulOT s.2 g₀ (s.1.wireShare0 w₀) (s.1.wireShare0 w₁)
        (s.1.wireShare1 w₀) (s.1.wireShare1 w₁) r sc) := by
  intro g₀
  have his : s.1.ctrl.inputsShared = true := by
    simp only [GMWControl.canStepGate, Bool.and_eq_true] at hcan
    exact hcan.1.2
  have hcp : s.1.ctrl.curPrep = false := by
    simp only [GMWControl.canStepGate, Bool.and_eq_true, Bool.not_eq_true'] at hcan
    exact hcan.2
  have hu := hs.ot_unused_ge g₀ (.inr ⟨rfl, hcp⟩)
  have hwi : ∀ x, s.1.WireInv C_circ x →
      (stepPrepMulGate s.1 g₀ w₀ w₁ r sc).WireInv C_circ x := fun x hx =>
    ⟨hx.input0, hx.input1, hx.mask0, hx.mask1, hx.gateDone_le, hx.gate_xor_eq⟩
  refine ⟨hs.mask_imp_input, hs.gateDone_le, fun _ => let ⟨x, hx⟩ := hs.wireInv his; ⟨x, hwi x hx⟩,
    fun _ => his, fun _ => his, hs.delivered_ready,
    fun _ => ⟨hlt, op, w₀, w₁, hbw⟩, fun g' hg' b => ?_, fun _ hlt' op' w₀' w₁' hbw' => ?_,
    hs.gateOTOut_ge⟩
  · have hgt : s.1.ctrl.gateDone < g'.val := by
      rcases hg' with hgt | ⟨_, hff⟩
      · exact hgt
      · simp only [stepPrepMulGate] at hff
        cases hff
    have hne : g' ≠ g₀ := fun heq => by
      subst heq
      exact Nat.lt_irrefl _ hgt
    have hneF : slot g' b ≠ slot g₀ false := fun h => hne ((slot_eq_iff g' g₀ b false).mp h).1
    have hneT : slot g' b ≠ slot g₀ true := fun h => hne ((slot_eq_iff g' g₀ b true).mp h).1
    dsimp only [prepMulOT]
    update_simp [hneT, hneF]
    exact hs.ot_unused_ge g' (.inl hgt) b
  · have hbw'' : some (op', w₀', w₁') = some (op, w₀, w₁) := hbw'.symm.trans hbw
    simp only [Option.some.injEq, Prod.mk.injEq] at hbw''
    rcases hbw'' with ⟨rfl, rfl, rfl⟩
    dsimp only [stepPrepMulGate, prepMulOT]
    rw [show (⟨s.1.ctrl.gateDone, hlt'⟩ : Fin C_circ.size) = g₀ from rfl]
    have hft := slot_false_ne_true g₀ g₀
    have htf := hft.symm
    have hs0f := (hu false).1
    have hs0t := (hu true).1
    have hc0f := (hu false).2
    have hc0t := (hu true).2
    update_simp [hft, htf]
    simp [hs0f, hs0t, hc0f, hc0t, GMWState.wireShare0, GMWState.wireShare1]

/-- Setting `aborted := true` preserves `GMWRealInv`. -/
private theorem gmwRealInv_set_aborted {n k : ℕ}
    {C_circ : Circuit Boolean.signature (2 * n) (2 * k)}
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (hs : GMWRealInv C_circ s) :
    GMWRealInv C_circ ({ s.1 with ctrl := { s.1.ctrl with aborted := true } }, s.2) :=
  ⟨hs.mask_imp_input, hs.gateDone_le,
    fun his => let ⟨x, hx⟩ := hs.wireInv his;
      ⟨x, ⟨hx.input0, hx.input1, hx.mask0, hx.mask1, hx.gateDone_le, hx.gate_xor_eq⟩⟩,
    hs.pos_gateDone_inputsShared, hs.curPrep_inputsShared, hs.delivered_ready, hs.curPrep_mul,
    hs.ot_unused_ge, hs.ot_curPrep, hs.gateOTOut_ge⟩

/-- Simplification identity for `OTMessages.select` on `(x, xor x y)`. -/
private theorem ot_select_xor_eq (c x y : Bool) :
    (if c = true then xor x y else x) = xor x (y && c) := by
  cases c <;> simp

/-- `GMWRealInv` is preserved when `stepFinishMulGate` observes two delivered OT outputs. -/
private theorem gmwRealInv_stepFinishMulGate_delivered {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k))
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (hs : GMWRealInv C_circ s) (his : s.1.ctrl.inputsShared = true)
    (hlt : s.1.ctrl.gateDone < C_circ.size) {op : BinaryGate}
    {w₀ w₁ : Wire (2 * n) C_circ.size}
    (hbw : binaryWires (C_circ.program.lines ⟨s.1.ctrl.gateDone, hlt⟩) = some (op, w₀, w₁)) :
    let g₀ : Fin C_circ.size := ⟨s.1.ctrl.gateDone, hlt⟩
    let masks := (s.1.gateMasks g₀).getD ⟨false, false⟩
    let t₀ := xor masks.fstBit (s.1.wireShare0 w₀ && s.1.wireShare1 w₁)
    let t₁ := xor masks.sndBit (s.1.wireShare1 w₀ && s.1.wireShare0 w₁)
    GMWRealInv C_circ
      (stepFinishMulGate s.1 g₀ op w₀ w₁ (some (.delivered t₀)) (some (.delivered t₁)), s.2) := by
  intro g₀ masks t₀ t₁
  obtain ⟨x, hx⟩ := hs.wireInv his
  have hw' := wireInv_stepFinishMulGate C_circ hx hlt hbw
  dsimp only [stepFinishMulGate] at hw' ⊢
  refine ⟨hs.mask_imp_input, hlt, fun _ => ⟨x, hw'⟩, fun _ => his,
    fun h => by simp at h, fun i hd => ?_,
    fun h => by simp at h, fun g' hg' b => ?_, fun h => by simp at h, fun g' hg' => ?_⟩
  · obtain ⟨_, hdone⟩ := hs.delivered_ready i hd
    omega
  · refine hs.ot_unused_ge g' ?_ b
    rcases hg' with hgt | ⟨heq, _⟩
    · exact .inl (Nat.lt_trans (Nat.lt_succ_self _) hgt)
    · exact .inl (by dsimp only at heq; omega)
  · dsimp only at hg' ⊢
    have hne : g' ≠ g₀ := fun heq => by
      cases heq
      exact absurd hg' (Nat.not_le_of_gt (Nat.lt_succ_self _))
    rw [Function.update_of_ne hne]
    exact hs.gateOTOut_ge g' (Nat.le_of_succ_le hg')

/-- Closed form of `OTState.receiverOutput` when both sender messages and receiver choice exist. -/
theorem receiverOutput_of_some {st : OTState Bool} {m : OTMessages Bool} {b : Bool}
    (hm : st.senderMsgs = some m) (hb : st.receiverChoice = some b) :
    st.receiverOutput =
      if st.aborted then some .aborted
      else if st.delivered then some (.delivered (m.select b)) else none := by
  simp [OTState.receiverOutput, hm, hb]

/-- `GMWRealInv` is preserved by `stepFinishMulGate` across all OT status combinations. -/
private theorem gmwRealInv_stepFinishMulGate {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k))
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (hs : GMWRealInv C_circ s) (hcan : s.1.ctrl.canFinishMul = true)
    (hlt : s.1.ctrl.gateDone < C_circ.size) {op : BinaryGate}
    {w₀ w₁ : Wire (2 * n) C_circ.size}
    (hbw : binaryWires (C_circ.program.lines ⟨s.1.ctrl.gateDone, hlt⟩) = some (op, w₀, w₁)) :
    let g₀ : Fin C_circ.size := ⟨s.1.ctrl.gateDone, hlt⟩
    GMWRealInv C_circ (stepFinishMulGate s.1 g₀ op w₀ w₁
      (s.2 (slot g₀ false)).receiverOutput (s.2 (slot g₀ true)).receiverOutput, s.2) := by
  intro g₀
  simp only [GMWControl.canFinishMul, Bool.and_eq_true] at hcan
  obtain ⟨hsf, hcf, hst, hct⟩ := hs.ot_curPrep hcan.2 hlt hbw
  rw [receiverOutput_of_some hsf hcf, receiverOutput_of_some hst hct]
  have hdel := gmwRealInv_stepFinishMulGate_delivered C_circ hs hcan.1.2 hlt hbw
  cases (s.2 (slot g₀ false)).aborted <;> cases (s.2 (slot g₀ true)).aborted <;>
    cases (s.2 (slot g₀ false)).delivered <;> cases (s.2 (slot g₀ true)).delivered <;>
    simp only [Bool.false_eq_true, ↓reduceIte] <;>
    first
      | exact hs
      | exact gmwRealInv_set_aborted hs
      | (simp only [OTMessages.select, ot_select_xor_eq,
          Bool.and_comm (s.1.wireShare0 w₁) (s.1.wireShare1 w₀)]; exact hdel)

/-- Missing `inMask i` implies `inputsShared ≠ true`. -/
theorem inputsShared_ne_true_of_inMask_none {n : ℕ} {c : GMWControl n} {i : Fin 2}
    (h : c.inMask i = none) : c.inputsShared ≠ true := by
  fin_cases i <;> simp_all [GMWControl.inputsShared]

/-- Under `GMWRealInv`, missing `inMask i` forces `gateDone = 0` and `curPrep = false`. -/
private theorem gmwRealInv_gateDone_curPrep_of_inMask_none {n k : ℕ}
    {C_circ : Circuit Boolean.signature (2 * n) (2 * k)}
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (hs : GMWRealInv C_circ s) {i : Fin 2} (hnin : s.1.ctrl.inMask i = none) :
    s.1.ctrl.gateDone = 0 ∧ s.1.ctrl.curPrep = false := by
  have hnot := inputsShared_ne_true_of_inMask_none hnin
  refine ⟨?_, ?_⟩
  · by_contra hnz
    exact hnot (hs.pos_gateDone_inputsShared (Nat.pos_of_ne_zero hnz))
  · by_contra hcp
    simp only [Bool.not_eq_false] at hcp
    exact hnot (hs.curPrep_inputsShared hcp)

/-- `GMWRealInv` is preserved when sampling a fresh `inMask i` during `shareInput i`. -/
private theorem gmwRealInv_shareInput_some {n k : ℕ}
    {C_circ : Circuit Boolean.signature (2 * n) (2 * k)}
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (hs : GMWRealInv C_circ s) (i : Fin 2)
    (hc : ((s.1.inputs i).isSome && (s.1.ctrl.inMask i).isNone && !s.1.ctrl.aborted) = true)
    (m : BitString n) :
    GMWRealInv C_circ
      ({ s.1 with ctrl := { s.1.ctrl with inMask := Function.update s.1.ctrl.inMask i (some m) } },
        s.2) := by
  simp only [Bool.and_eq_true] at hc
  have hsubi : (s.1.inputs i).isSome = true := hc.1.1
  have hnin : s.1.ctrl.inMask i = none := Option.isNone_iff_eq_none.mp hc.1.2
  obtain ⟨hg0, hcp0⟩ := gmwRealInv_gateDone_curPrep_of_inMask_none hs hnin
  have hmem (j : Fin 2) : (Function.update s.1.ctrl.inMask i (some m) j).isSome = true →
      (s.1.inputs j).isSome = true := fun hm => by
    by_cases hji : j = i
    · subst hji
      exact hsubi
    · exact hs.mask_imp_input j (by simpa [Function.update_of_ne hji] using hm)
  refine ⟨hmem, hs.gateDone_le, fun his => ?_, fun h => by dsimp only at h; omega,
    fun h => absurd h (by simp [hcp0]), fun j hd => ?_,
    fun h => absurd h (by simp [hcp0]), hs.ot_unused_ge, fun h => absurd h (by simp [hcp0]),
    hs.gateOTOut_ge⟩
  · simp only [GMWControl.inputsShared, Bool.and_eq_true] at his
    have h0 := hmem 0 his.1
    have h1 := hmem 1 his.2
    let x : Fin 2 → BitString n :=
      fun p => if p = 0 then (s.1.inputs 0).get h0 else (s.1.inputs 1).get h1
    refine ⟨x, ⟨(Option.some_get h0).symm ▸ rfl, ?_, ?_, ?_, hs.gateDone_le, fun g hg => ?_⟩⟩
    · simp [x]
    · simpa [Function.update_apply] using his.1
    · simpa [Function.update_apply] using his.2
    · rw [hg0] at hg
      exact absurd hg (Nat.not_lt_zero _)
  · obtain ⟨hs_is, hdone⟩ := hs.delivered_ready j hd
    simp only [GMWControl.inputsShared, Bool.and_eq_true] at hs_is ⊢
    have hp0 : (Function.update s.1.ctrl.inMask i (some m) 0).isSome = true := by
      by_cases hi0 : (0 : Fin 2) = i <;> simp [Function.update, hi0, hs_is.1]
    have hp1 : (Function.update s.1.ctrl.inMask i (some m) 1).isSome = true := by
      by_cases hi1 : (1 : Fin 2) = i <;> simp [Function.update, hi1, hs_is.2]
    exact ⟨⟨hp0, hp1⟩, hdone⟩

/-- Pure outer `gmwHybrid` transition preserves `GMWRealInv` across `gmwPassiveProtocol`. -/
private theorem passive_keep_outer_pure_mem {n k : ℕ}
    {C_circ : Circuit Boolean.signature (2 * n) (2 * k)} {κ : ℕ} {C : Finset (Fin 2)}
    {gq : GMWNetQ} {s : PassiveState n C_circ.size}
    (r : GMWNetR n k C_circ.size) {s1' : GMWState n C_circ.size}
    {y : protocolSpec 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
      (GMWPassiveNetQ n C_circ.size) (GMWPassiveNetR n k C_circ.size) (.inr (.inr (.outer gq))) ×
      PassiveState n C_circ.size}
    (hstep : ((gmwHybrid C_circ κ C).handle (.inr gq)).run s.1 = pure (r, s1'))
    (hs' : GMWRealInv C_circ (s1', s.2))
    (hy : y ∈ (Machine.closeEval (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle
      (.inr (.inr (.outer gq)))).run s) :
        PMF (GMWPassiveNetR n k C_circ.size × PassiveState n C_circ.size)).support) :
    GMWRealInv C_circ y.2 := by
  erw [gmwPassive_closeEval_inr_inr_outer, hstep, liftMultiParty_pure,
    Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map] at hy
  supp_cases hy
  exact hs'

/-- Updating OT session `j` while keeping `senderMsgs` and `receiverChoice` unchanged preserves
`GMWRealInv`. -/
private theorem gmwRealInv_update_ot {n k : ℕ}
    {C_circ : Circuit Boolean.signature (2 * n) (2 * k)}
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (hs : GMWRealInv C_circ s) (j : Fin (2 * C_circ.size)) {st' : OTState Bool}
    (hsm : st'.senderMsgs = (s.2 j).senderMsgs)
    (hrc : st'.receiverChoice = (s.2 j).receiverChoice) :
    GMWRealInv C_circ (s.1, Function.update s.2 j st') := by
  have hsm_upd (k : Fin (2 * C_circ.size)) :
      (Function.update s.2 j st' k).senderMsgs = (s.2 k).senderMsgs := by
    by_cases hk : k = j <;> simp [Function.update, hk, hsm]
  have hrc_upd (k : Fin (2 * C_circ.size)) :
      (Function.update s.2 j st' k).receiverChoice = (s.2 k).receiverChoice := by
    by_cases hk : k = j <;> simp [Function.update, hk, hrc]
  refine ⟨hs.mask_imp_input, hs.gateDone_le, hs.wireInv, hs.pos_gateDone_inputsShared,
    hs.curPrep_inputsShared, hs.delivered_ready, hs.curPrep_mul, fun g' hg' b => ?_,
    fun hcp hlt op w₀ w₁ hbw => ?_, hs.gateOTOut_ge⟩
  · obtain ⟨hs0, hr0⟩ := hs.ot_unused_ge g' hg' b
    exact ⟨(hsm_upd _).trans hs0, (hrc_upd _).trans hr0⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hs.ot_curPrep hcp hlt hbw
    exact ⟨(hsm_upd _).trans h1, (hrc_upd _).trans h2,
      (hsm_upd _).trans h3, (hrc_upd _).trans h4⟩

/-- Missing party input `inputs i = none` prevents `inputsShared = true`. -/
theorem gmwRealInv_inputsShared_false_of_input_none {n k : ℕ}
    {C_circ : Circuit Boolean.signature (2 * n) (2 * k)}
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (hs : GMWRealInv C_circ s) {i : Fin 2} (hni : s.1.inputs i = none) :
    s.1.ctrl.inputsShared ≠ true := by
  intro his
  simp only [GMWControl.inputsShared, Bool.and_eq_true] at his
  have hm0 := hs.mask_imp_input 0 his.1
  have hm1 := hs.mask_imp_input 1 his.2
  fin_cases i
  · change s.1.inputs 0 = none at hni
    simp [hni] at hm0
  · change s.1.inputs 1 = none at hni
    simp [hni] at hm1

/-- When `inputsShared ≠ true`, no output has been delivered. -/
theorem gmwRealInv_delivered_false {n k : ℕ}
    {C_circ : Circuit Boolean.signature (2 * n) (2 * k)}
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (hs : GMWRealInv C_circ s) (hnot : s.1.ctrl.inputsShared ≠ true) (j : Fin 2) :
    s.1.ctrl.delivered j = false := by
  by_contra hd
  exact hnot (hs.delivered_ready j (by simpa using hd)).1

/-- `GMWRealInv` is preserved by `gmwPartyStep`. -/
private theorem gmwRealInv_party {n k : ℕ}
    {C_circ : Circuit Boolean.signature (2 * n) (2 * k)}
    {s : GMWState n C_circ.size × (Fin (2 * C_circ.size) → OTState Bool)}
    (hs : GMWRealInv C_circ s) (i : Fin 2) (inp : SFEInput (BitString n)) :
    GMWRealInv C_circ ((gmwPartyStep C_circ i inp s.1).2, s.2) := by
  cases inp with
  | query => exact hs
  | input val =>
    dsimp only [gmwPartyStep]
    split_ifs with hn
    · have hnot := gmwRealInv_inputsShared_false_of_input_none hs (Option.isNone_iff_eq_none.mp hn)
      refine ⟨fun j hm => ?_, hs.gateDone_le, fun his => absurd his hnot,
        hs.pos_gateDone_inputsShared, hs.curPrep_inputsShared, hs.delivered_ready, hs.curPrep_mul,
        hs.ot_unused_ge, fun hcp _ => absurd (hs.curPrep_inputsShared hcp) hnot, hs.gateOTOut_ge⟩
      by_cases hji : j = i
      · subst hji
        simp
      · simpa [Function.update_of_ne hji] using hs.mask_imp_input j hm
    · exact hs

/-- `prepMulGate` activation preserves `GMWRealInv`. -/
private theorem passive_keep_prepMul {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) {κ : ℕ} {C : Finset (Fin 2)}
    {s : PassiveState n C_circ.size} (hs : GMWRealInv C_circ s)
    {y : protocolSpec 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
      (GMWPassiveNetQ n C_circ.size) (GMWPassiveNetR n k C_circ.size)
        (.inr (.inr (.outer .prepMulGate))) ×
      PassiveState n C_circ.size}
    (hy : y ∈ (Machine.closeEval
      (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle
        (.inr (.inr (.outer .prepMulGate)))).run s) :
          PMF (GMWPassiveNetR n k C_circ.size × PassiveState n C_circ.size)).support) :
    GMWRealInv C_circ y.2 := by
  by_cases hcan : s.1.ctrl.canStepGate = true <;> by_cases hlt : s.1.ctrl.gateDone < C_circ.size
  · cases hbw : binaryWires (C_circ.program.lines ⟨s.1.ctrl.gateDone, hlt⟩) with
    | none =>
      exact passive_keep_outer_pure_mem .ack
        (by dsimp only [gmwHybrid, handlePrepMulGate, StateT.run]; simp [hcan, hlt, hbw]) hs hy
    | some t =>
      rcases t with ⟨op, w₀, w₁⟩
      erw [gmwPassive_closeEval_inr_inr_outer] at hy
      simp only [gmwHybrid, handlePrepMulGate, StateT.run, hcan, ↓reduceIte, hlt, ↓reduceDIte,
        hbw] at hy
      erw [closeEval_runFrom_liftMultiParty_sample_bind, PMF.map_bind,
        PMF.mem_support_bind_iff] at hy
      obtain ⟨r, -, hy⟩ := hy
      erw [closeEval_runFrom_liftMultiParty_sample_bind, PMF.map_bind,
        PMF.mem_support_bind_iff] at hy
      obtain ⟨sc, -, hy⟩ := hy
      erw [sessionRouter_prepMulOT, liftMultiParty_pure, Machine.runFrom_pure,
        Machine.closeEval_pure, PMF.pure_map] at hy
      supp_cases hy
      exact gmwRealInv_stepPrepMulGate C_circ hs hcan hlt hbw r sc
  all_goals
    exact passive_keep_outer_pure_mem .ack
      (by dsimp only [gmwHybrid, handlePrepMulGate, StateT.run]; simp [*]) hs hy

/-- `finishMulGate` activation preserves `GMWRealInv`. -/
private theorem passive_keep_finishMul {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) {κ : ℕ} {C : Finset (Fin 2)}
    {s : PassiveState n C_circ.size} (hs : GMWRealInv C_circ s)
    {y : protocolSpec 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
      (GMWPassiveNetQ n C_circ.size) (GMWPassiveNetR n k C_circ.size)
        (.inr (.inr (.outer .finishMulGate))) ×
      PassiveState n C_circ.size}
    (hy : y ∈ (Machine.closeEval
      (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle
        (.inr (.inr (.outer .finishMulGate)))).run s) :
          PMF (GMWPassiveNetR n k C_circ.size × PassiveState n C_circ.size)).support) :
    GMWRealInv C_circ y.2 := by
  erw [gmwPassive_closeEval_inr_inr_outer] at hy
  dsimp only [gmwHybrid, handleFinishMulGate, StateT.run] at hy
  split_ifs at hy with hcan hlt
  · rcases hbw : binaryWires (C_circ.program.lines ⟨s.1.ctrl.gateDone, hlt⟩) with
        _ | ⟨op, w₀, w₁⟩ <;> simp only [hbw] at hy
    · erw [liftMultiParty_pure, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map] at hy
      supp_cases hy
      exact hs
    · erw [sessionRouter_queryOT, sessionRouter_queryOT] at hy
      dsimp only [otPartyStep] at hy
      simp only [show ¬((1 : Fin 2) = 0) by decide, ↓reduceIte] at hy
      erw [Function.update_eq_self, Function.update_eq_self, liftMultiParty_pure,
        Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map] at hy
      supp_cases hy
      exact gmwRealInv_stepFinishMulGate C_circ hs hcan hlt hbw
  all_goals
    erw [liftMultiParty_pure, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map] at hy
    supp_cases hy
    exact hs

/-- Outer `GMWNetQ` activations preserve `GMWRealInv`. -/
private theorem passive_keep_outer {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    (gq : GMWNetQ) (s : PassiveState n C_circ.size) (hs : GMWRealInv C_circ s)
    (y : protocolSpec 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
      (GMWPassiveNetQ n C_circ.size) (GMWPassiveNetR n k C_circ.size) (.inr (.inr (.outer gq))) ×
      PassiveState n C_circ.size)
    (hy : y ∈ (Machine.closeEval
      (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle
        (.inr (.inr (.outer gq)))).run s) :
          PMF (GMWPassiveNetR n k C_circ.size × PassiveState n C_circ.size)).support) :
    GMWRealInv C_circ y.2 := by
  cases gq with
  | shareInput i =>
    by_cases hc :
        ((s.1.inputs i).isSome && (s.1.ctrl.inMask i).isNone && !s.1.ctrl.aborted) = true
    · erw [gmwPassive_closeEval_inr_inr_outer] at hy
      simp only [gmwHybrid, StateT.run, hc, ↓reduceIte] at hy
      erw [closeEval_runFrom_liftMultiParty_sample_bind, PMF.map_bind,
        PMF.mem_support_bind_iff] at hy
      obtain ⟨m, -, hy⟩ := hy
      erw [liftMultiParty_pure, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map] at hy
      supp_cases hy
      exact gmwRealInv_shareInput_some hs i hc m
    · exact passive_keep_outer_pure_mem (C := C) .ack
        (by simp [gmwHybrid, StateT.run, hc]) hs hy
  | evalLocalGate =>
    by_cases hcan : s.1.ctrl.canStepGate = true
    · by_cases hlt : s.1.ctrl.gateDone < C_circ.size
      · exact passive_keep_outer_pure_mem (C := C) .ack
          (by simp [gmwHybrid, StateT.run, hcan, hlt])
          (gmwRealInv_stepLocalGate C_circ hs hcan hlt) hy
      · exact passive_keep_outer_pure_mem (C := C) .ack
          (by simp [gmwHybrid, StateT.run, hcan, hlt]) hs hy
    · exact passive_keep_outer_pure_mem (C := C) .ack
        (by simp [gmwHybrid, StateT.run, hcan]) hs hy
  | prepMulGate => exact passive_keep_prepMul C_circ hs hy
  | finishMulGate => exact passive_keep_finishMul C_circ hs hy
  | deliverOutput i =>
    by_cases hc : s.1.ctrl.canDeliver C_circ.size = true
    · refine passive_keep_outer_pure_mem (C := C) .ack
        (s1' := { s.1 with
          ctrl := { s.1.ctrl with delivered := Function.update s.1.ctrl.delivered i true } })
        (by simp [gmwHybrid, StateT.run, hc]) ?_ hy
      simp only [GMWControl.canDeliver, Bool.and_eq_true, decide_eq_true_eq] at hc
      refine ⟨hs.mask_imp_input, hs.gateDone_le, fun his => let ⟨x, hx⟩ := hs.wireInv his;
          ⟨x, ⟨hx.input0, hx.input1, hx.mask0, hx.mask1, hx.gateDone_le, hx.gate_xor_eq⟩⟩,
        hs.pos_gateDone_inputsShared, hs.curPrep_inputsShared, fun k hk => ?_, hs.curPrep_mul,
        hs.ot_unused_ge, hs.ot_curPrep, hs.gateOTOut_ge⟩
      by_cases hki : k = i
      · subst hki
        exact ⟨hc.1.2, hc.2⟩
      · exact hs.delivered_ready k (by simpa [Function.update_of_ne hki] using hk)
    · exact passive_keep_outer_pure_mem (C := C) .ack
        (by simp [gmwHybrid, StateT.run, hc]) hs hy
  | abort => exact passive_keep_outer_pure_mem (C := C) .ack rfl (gmwRealInv_set_aborted hs) hy
  | readView i =>
    by_cases hi : i ∈ C
    · exact passive_keep_outer_pure_mem (C := C) (.view (some (s.1.extractView C_circ i)))
        (by simp [gmwHybrid, StateT.run, hi]) hs hy
    · exact passive_keep_outer_pure_mem (C := C) (.view none)
        (by simp [gmwHybrid, StateT.run, hi]) hs hy

/-- Every activation of `corruptRouter C (gmwPassiveProtocol C_circ κ C)` preserves `GMWRealInv`.
-/
theorem passive_keep {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × SFEInput (BitString n)) ⊕ GMWPassiveNetQ n C_circ.size)
    (s : PassiveState n C_circ.size) (hs : GMWRealInv C_circ s)
    (y : protocolSpec 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
      (GMWPassiveNetQ n C_circ.size) (GMWPassiveNetR n k C_circ.size) q ×
      PassiveState n C_circ.size)
    (hy : y ∈ (Machine.closeEval
      (((corruptRouter C (gmwPassiveProtocol C_circ κ C)).handle q).run s) :
        PMF (protocolSpec 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
          (GMWPassiveNetQ n C_circ.size) (GMWPassiveNetR n k C_circ.size) q ×
            PassiveState n C_circ.size)).support) :
    GMWRealInv C_circ y.2 := by
  rcases q with ⟨i, inp⟩ | ⟨⟨i, inp⟩ | ⟨gq | ⟨j, sq⟩⟩⟩
  · erw [gmwPassive_closeEval_inl] at hy
    split_ifs at hy <;> supp_cases hy
    exacts [hs, gmwRealInv_party hs i inp]
  · erw [gmwPassive_closeEval_inr_inl] at hy
    split_ifs at hy <;> supp_cases hy
    exacts [gmwRealInv_party hs i inp, hs]
  · exact passive_keep_outer C_circ κ C gq s hs y hy
  · erw [gmwPassive_closeEval_inr_inr_sub] at hy
    rcases sq with ⟨i, x⟩ | bq <;> supp_cases hy
    · exact hs
    · obtain ⟨hsm, hrc, _⟩ := stepOTState_fields bq (s.2 j)
      exact gmwRealInv_update_ot hs j hsm hrc

end Cslib.Crypto.Protocols.UC.GMW2PC
