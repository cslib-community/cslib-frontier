/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.RunsWords
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.InputFromTape
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.OutputToTape
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.Oracle.Normalization
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.Oracle.Phase
import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.WorkCursor
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ExtendTapes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.InputFromTape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.OutputToTape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Tactic.Step
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind

/-!
# Machine-level simulation of stateless probabilistic oracle handlers

Given a target single-channel fair-coin oracle machine `MA : MultiTapePTM kA Bool StateA Unit`
(taking a unary security parameter `encUnary n`) and a tidy clean-phase handler machine
`MH : MultiTapePTM kH Bool StateH Unit` realizing a stateless handler
`handler : ℕ × List Bool → WordOracleComp Unit (List Bool)`,
`Turing.MultiTapePTM.statelessHandlerSimMachine MH MA` constructs a single composite
`MultiTapePTM` running `MA` on `(n, blk)` while handling every external query by running `MH` in
place on an embedded query cycle.

Because `MA`'s `kA` work tapes and state space `StateA` execute directly in one transition per
non-query step while `MH`'s `kH` work tapes are restored to blank by `ComputesTidily`, the total
runtime `Turing.MultiTapePTM.statelessHandlerSimTime` has zero dependence on `kA` or `|StateA|`.

## Main definitions

* `Turing.MultiTapePTM.countingOracle`: stateful oracle wrapper counting external queries.
* `Turing.MultiTapePTM.statelessHandlerSimK`: work-tape count `kH + kA + 9` of the simulator.
* `Turing.MultiTapePTM.statelessHandlerQueryPhaseBound`: step bound for one embedded handler query
  cycle.
* `Turing.MultiTapePTM.statelessHandlerSimTime`: explicit halting runtime bound for the simulator.
* `Turing.MultiTapePTM.statelessHandlerSimMachine`: composite simulator machine.

## Main results

* `Turing.MultiTapePTM.mem_support_countingOracle_le`: query-bounded programs record at most `q`
  calls under `countingOracle`.
* `Turing.MultiTapePTM.statelessHandlerSimTime_mono`: monotonicity of `statelessHandlerSimTime`.
* `Turing.MultiTapePTM.exists_statelessHandlerSim`: machine-level stateless-handler simulation
  realizing any `IsOraclePPTOn` handler with runtime independent of the target machine's tape
  count and state space.
-/

public section

namespace Turing.MultiTapePTM

open Cslib Cslib.Probability Cslib.Encoding _root_.Turing _root_.Turing.MultiTapeMachine
  _root_.Turing.MultiTapeTM

section DeterministicCursors

private theorem tapeOfList_append_single_pos (u : List Bool) (b : Bool) :
    Function.update (tapeOfList u) (u.length : ℤ) (some b) = tapeOfList (u ++ [b]) :=
  (tapeOfList_append_single u b).symm

private theorem update_none_zero_true :
    Function.update (fun _ : ℤ => (none : Option Bool)) 0 (some true) = tapeOfList [true] := by
  have hnil : tapeOfList ([] : List Bool) = fun _ => none := by
    funext z; cases z <;> rfl
  rw [← hnil]
  simpa using (tapeOfList_append_single ([] : List Bool) true).symm

private theorem tapeOfList_singleton_true_ne_zero {x : ℤ} (hx : x ≠ 0) :
    tapeOfList [true] x = none := by
  cases x with
  | negSucc _ => rfl
  | ofNat n =>
    cases n with
    | zero => exact False.elim (hx rfl)
    | succ k => simp [tapeOfList]

private abbrev unaryPair (n m : ℕ) : List Bool :=
  delimit (encUnary n) ++ encUnary m

private theorem length_unaryPair (n m : ℕ) :
    (unaryPair n m).length = 2 * n + 1 + m := by
  simp [unaryPair, delimit_replicate_true, encUnary_apply]; omega

private theorem unaryPair_inputSymbol_left (n m k : ℕ) (hk : k < 2 * n)
    (out : List Bool) (st : Unit) (wt : Fin 1 → ℤ → Option Bool) (wp : Fin 1 → ℤ) :
    ({ state := some st, inputPos := ⟨1 + k, by rw [length_unaryPair]; omega⟩,
       workTapes := wt, workTapePos := wp, output := out } :
      Cfg 1 Bool Unit (unaryPair n m)).inputSymbol = some true := by
  have h1 : (⟨1 + k, by rw [length_unaryPair]; omega⟩ : Fin ((unaryPair n m).length + 2)) ≠ 0 :=
    Fin.ne_of_val_ne (by simp)
  simp only [Cfg.inputSymbol]
  rw [dite_eq_right_of_eq_false (eq_false h1)]
  split_ifs with h2
  · rw [length_unaryPair] at h2; omega
  · simp only [unaryPair, encUnary_apply, delimit_replicate_true, List.append_assoc]
    rw [List.getElem_append_left (by simp; omega)]
    simp

private theorem unaryPair_inputSymbol_sep (n m : ℕ)
    (out : List Bool) (st : Unit) (wt : Fin 1 → ℤ → Option Bool) (wp : Fin 1 → ℤ) :
    ({ state := some st, inputPos := ⟨1 + 2 * n, by rw [length_unaryPair]; omega⟩,
       workTapes := wt, workTapePos := wp, output := out } :
      Cfg 1 Bool Unit (unaryPair n m)).inputSymbol = some false := by
  have h1 : (⟨1 + 2 * n, by rw [length_unaryPair]; omega⟩ : Fin ((unaryPair n m).length + 2)) ≠ 0 :=
    Fin.ne_of_val_ne (by simp)
  simp only [Cfg.inputSymbol]
  rw [dite_eq_right_of_eq_false (eq_false h1)]
  split_ifs with h2
  · rw [length_unaryPair] at h2; omega
  · simp only [unaryPair, encUnary_apply, delimit_replicate_true, List.append_assoc]
    rw [List.getElem_append_right (by simp)]
    simp

private theorem unaryPair_inputSymbol_right (n m k : ℕ) (hk : k < m)
    (out : List Bool) (st : Bool) (wt : Fin 1 → ℤ → Option Bool) (wp : Fin 1 → ℤ) :
    ({ state := some st, inputPos := ⟨2 * n + 2 + k, by rw [length_unaryPair]; omega⟩,
       workTapes := wt, workTapePos := wp, output := out } :
      Cfg 1 Bool Bool (unaryPair n m)).inputSymbol = some true := by
  have h1 : (⟨2 * n + 2 + k, by rw [length_unaryPair]; omega⟩ :
      Fin ((unaryPair n m).length + 2)) ≠ 0 :=
    Fin.ne_of_val_ne (by simp)
  simp only [Cfg.inputSymbol]
  rw [dite_eq_right_of_eq_false (eq_false h1)]
  split_ifs with h2
  · rw [length_unaryPair] at h2; omega
  · simp only [unaryPair, encUnary_apply, delimit_replicate_true, List.append_assoc]
    rw [List.getElem_append_right (by simp; omega)]
    have hi : 2 * n + 2 + k - 1 - (List.replicate (2 * n) true).length = k + 1 := by
      simp; omega
    simp only [List.singleton_append, hi, List.getElem_cons_succ, List.getElem_replicate]

private theorem unaryPair_inputSymbol_end (n m : ℕ)
    (out : List Bool) (st : Bool) (wt : Fin 1 → ℤ → Option Bool) (wp : Fin 1 → ℤ) :
    ({ state := some st, inputPos := ⟨2 * n + 2 + m, by rw [length_unaryPair]; omega⟩,
       workTapes := wt, workTapePos := wp, output := out } :
      Cfg 1 Bool Bool (unaryPair n m)).inputSymbol = none := by
  have h1 : (⟨2 * n + 2 + m, by rw [length_unaryPair]; omega⟩ :
      Fin ((unaryPair n m).length + 2)) ≠ 0 :=
    Fin.ne_of_val_ne (by simp)
  simp only [Cfg.inputSymbol]
  rw [dite_eq_right_of_eq_false (eq_false h1)]
  split_ifs with h2
  · rfl
  · exfalso; apply h2; rw [length_unaryPair]; omega

/-- Origin marker tape: `0 ↦ some true`, `-1 ↦ some false`, `none` elsewhere. -/
private def originTape : ℤ → Option Bool :=
  Function.update (tapeOfList [true]) (-1) (some false)

private theorem originTape_zero : originTape 0 = some true := by
  simp [originTape, tapeOfList_zero]

private theorem originTape_neg_one : originTape (-1) = some false := by
  simp [originTape]

private theorem originTape_ne {z : ℤ} (h0 : z ≠ 0) (hm1 : z ≠ -1) :
    originTape z = none := by
  simp [originTape, Function.update_of_ne hm1, tapeOfList_singleton_true_ne_zero h0]

/-- Two-step initialization writing `originTape` (`0 ↦ true`, `-1 ↦ false`) on work tape `0`
while leaving the head at cell `0`. -/
private def initOriginTM : MultiTapeTM 1 Bool Bool :=
  MultiTapeTM.ofTr false fun st _ _ =>
    if !st then
      { inputTape := 0, workTapes := fun _ => (some (some true), -1), output := none,
        state := some true }
    else
      { inputTape := 0, workTapes := fun _ => (some (some false), 1), output := none,
        state := none }

private theorem step_initOriginTM_false {input : List Bool} (ip : Fin (input.length + 2))
    (out : List Bool) :
    initOriginTM.step ⟨some false, ip, fun _ _ => none, fun _ => 0, out⟩ =
      ⟨some true, ip, fun _ => tapeOfList [true], fun _ => (-1 : ℤ), out⟩ := by
  rw [MultiTapeTM.step_of_state rfl]
  simp only [initOriginTM, MultiTapeTM.tr_ofTr, Bool.not_false, ↓reduceIte]
  tm_step [Turing.Action.apply, update_none_zero_true]

private theorem step_initOriginTM_true {input : List Bool} (ip : Fin (input.length + 2))
    (out : List Bool) :
    initOriginTM.step ⟨some true, ip, fun _ => tapeOfList [true], fun _ => (-1 : ℤ), out⟩ =
      ⟨none, ip, fun _ => originTape, fun _ => 0, out⟩ := by
  rw [MultiTapeTM.step_of_state rfl]
  simp only [initOriginTM, MultiTapeTM.tr_ofTr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  tm_step [Turing.Action.apply, originTape]

private theorem runFrom_initOriginTM {input : List Bool} (ip : Fin (input.length + 2))
    (out : List Bool) :
    initOriginTM.runFrom ⟨some false, ip, fun _ _ => none, fun _ => 0, out⟩ 2 =
      ⟨none, ip, fun _ => originTape, fun _ => 0, out⟩ := by
  rw [MultiTapeTM.runFrom, Function.iterate_succ_apply, Function.iterate_one,
    step_initOriginTM_false, step_initOriginTM_true]

/-- Mark cell `-1` with `some true` (`virtualInFlag`) in two steps while returning head to `0`. -/
private def markMinusOneTM : MultiTapeTM 1 Bool Bool :=
  MultiTapeTM.ofTr false fun st _ _ =>
    if !st then
      { inputTape := 0, workTapes := fun _ => (none, -1), output := none, state := some true }
    else
      { inputTape := 0, workTapes := fun _ => (some (some true), 1), output := none, state := none }

private theorem step_markMinusOneTM_false {input : List Bool} (ip : Fin (input.length + 2))
    (out : List Bool) :
    markMinusOneTM.step ⟨some false, ip, fun _ _ => none, fun _ => 0, out⟩ =
      ⟨some true, ip, fun _ _ => none, fun _ => (-1 : ℤ), out⟩ := by
  rw [MultiTapeTM.step_of_state rfl]
  simp only [markMinusOneTM, MultiTapeTM.tr_ofTr, Bool.not_false, ↓reduceIte]
  tm_step [Turing.Action.apply]

private theorem step_markMinusOneTM_true {input : List Bool} (ip : Fin (input.length + 2))
    (out : List Bool) :
    markMinusOneTM.step ⟨some true, ip, fun _ _ => none, fun _ => (-1 : ℤ), out⟩ =
      ⟨none, ip, fun _ => Function.update (fun _ => none) (-1 : ℤ) (some true),
        fun _ => 0, out⟩ := by
  rw [MultiTapeTM.step_of_state rfl]
  simp only [markMinusOneTM, MultiTapeTM.tr_ofTr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  tm_step [Turing.Action.apply]

private theorem runFrom_markMinusOneTM {input : List Bool} (ip : Fin (input.length + 2))
    (out : List Bool) :
    markMinusOneTM.runFrom ⟨some false, ip, fun _ _ => none, fun _ => 0, out⟩ 2 =
      ⟨none, ip, fun _ => Function.update (fun _ => none) (-1 : ℤ) (some true),
        fun _ => 0, out⟩ := by
  rw [MultiTapeTM.runFrom, Function.iterate_succ_apply, Function.iterate_one,
    step_markMinusOneTM_false, step_markMinusOneTM_true]

/-- Copy `delimit (encUnary n)` from input (starting at `inputPos = 1`) onto work tape `0`, leaving
the input head immediately after the terminating `false` (`inputPos = 2 * n + 2`) and work head at
`2 * n + 1`. -/
private def copyUnaryFrameInputTM : MultiTapeTM 1 Bool Unit :=
  MultiTapeTM.ofTr () fun _ sym _ =>
    match sym with
    | some true =>
      { inputTape := 1, workTapes := fun _ => (some (some true), 1), output := none,
        state := some () }
    | some false =>
      { inputTape := 1, workTapes := fun _ => (some (some false), 1), output := none,
        state := none }
    | none =>
      { inputTape := 0, workTapes := fun _ => (none, 0), output := none, state := none }

private theorem copyUnaryFrameInputTM_walk (n m k : ℕ) (hk : k ≤ 2 * n)
    (out : List Bool) :
    copyUnaryFrameInputTM.runFrom
      (⟨some (), ⟨1, by rw [length_unaryPair]; omega⟩, fun _ _ => none, fun _ => 0, out⟩ :
        Cfg 1 Bool Unit (unaryPair n m)) k =
      ⟨some (), ⟨1 + k, by rw [length_unaryPair]; omega⟩,
        fun _ => tapeOfList (List.replicate k true), fun _ => (k : ℤ), out⟩ := by
  induction k with
  | zero => simp [MultiTapeTM.runFrom]
  | succ k ih =>
    have hlt : k < 2 * n := hk
    have hsym := unaryPair_inputSymbol_left n m k hlt out ()
      (fun _ => tapeOfList (List.replicate k true)) (fun _ => (k : ℤ))
    have hpos : moveInputPos (⟨1 + k, by rw [length_unaryPair]; omega⟩ :
        Fin ((unaryPair n m).length + 2)) 1 =
        ⟨1 + (k + 1), by rw [length_unaryPair]; omega⟩ := by
      have hne : (⟨1 + k, by rw [length_unaryPair]; omega⟩ :
          Fin ((unaryPair n m).length + 2)).val ≠ (unaryPair n m).length + 1 := by
        dsimp; rw [length_unaryPair]; omega
      simpa [Nat.add_assoc] using moveInputPos_pos_of_ne_right _ hne
    have hwt : Function.update (tapeOfList (List.replicate k true)) (k : ℤ) (some true) =
        tapeOfList (List.replicate (k + 1) true) := by
      rw [show (k : ℤ) = ((List.replicate k true).length : ℤ) by simp,
        tapeOfList_append_single_pos, List.replicate_succ']
    rw [MultiTapeTM.runFrom, Function.iterate_succ_apply', ← MultiTapeTM.runFrom, ih (by omega),
      MultiTapeTM.step_of_state rfl]
    simp only [copyUnaryFrameInputTM, MultiTapeTM.tr_ofTr]
    rw [hsym]
    tm_step [Turing.Action.apply, hpos, hwt]

private theorem runFrom_copyUnaryFrameInputTM (n m : ℕ) (out : List Bool) :
    copyUnaryFrameInputTM.runFrom
      (⟨some (), ⟨1, by rw [length_unaryPair]; omega⟩, fun _ _ => none, fun _ => 0, out⟩ :
        Cfg 1 Bool Unit (unaryPair n m)) (2 * n + 1) =
      ⟨none, ⟨2 * n + 2, by rw [length_unaryPair]; omega⟩,
        fun _ => tapeOfList (delimit (encUnary n)), fun _ => (2 * n + 1 : ℤ), out⟩ := by
  have hsym := unaryPair_inputSymbol_sep n m out ()
    (fun _ => tapeOfList (List.replicate (2 * n) true)) (fun _ => ((2 * n : ℕ) : ℤ))
  have hpos : moveInputPos (⟨1 + 2 * n, by rw [length_unaryPair]; omega⟩ :
      Fin ((unaryPair n m).length + 2)) 1 = ⟨2 * n + 2, by rw [length_unaryPair]; omega⟩ := by
    have hne : (⟨1 + 2 * n, by rw [length_unaryPair]; omega⟩ :
        Fin ((unaryPair n m).length + 2)).val ≠ (unaryPair n m).length + 1 := by
      dsimp; rw [length_unaryPair]; omega
    simpa [show 1 + 2 * n + 1 = 2 * n + 2 by omega] using moveInputPos_pos_of_ne_right _ hne
  have hwt : Function.update (tapeOfList (List.replicate (2 * n) true)) ((2 * n : ℕ) : ℤ)
      (some false) = tapeOfList (delimit (encUnary n)) := by
    rw [show ((2 * n : ℕ) : ℤ) = ((List.replicate (2 * n) true).length : ℤ) by simp,
      tapeOfList_append_single_pos, encUnary_apply, delimit_replicate_true]
  rw [MultiTapeTM.runFrom, Function.iterate_succ_apply', ← MultiTapeTM.runFrom,
    copyUnaryFrameInputTM_walk n m (2 * n) le_rfl out, MultiTapeTM.step_of_state rfl]
  simp only [copyUnaryFrameInputTM, MultiTapeTM.tr_ofTr]
  rw [hsym]
  tm_step [Turing.Action.apply, hpos, hwt]

/-- Two-state machine (`false` = read, `true` = dup) reading `encUnary m` starting at
`inputPos = 2 * n + 2` and writing `delimit (encUnary m)` onto work tape `0`. -/
private def copyMFrameTM : MultiTapeTM 1 Bool Bool :=
  MultiTapeTM.ofTr false fun st sym _ =>
    match st, sym with
    | false, some true =>
      { inputTape := 1, workTapes := fun _ => (some (some true), 1), output := none,
        state := some true }
    | true, _ =>
      { inputTape := 0, workTapes := fun _ => (some (some true), 1), output := none,
        state := some false }
    | false, _ =>
      { inputTape := 0, workTapes := fun _ => (some (some false), 1), output := none,
        state := none }

private theorem step_copyMFrameTM_pair (n m k : ℕ) (hk : k < m) (out : List Bool) :
    copyMFrameTM.step (copyMFrameTM.step
      (⟨some false, ⟨2 * n + 2 + k, by rw [length_unaryPair]; omega⟩,
        fun _ => tapeOfList (List.replicate (2 * k) true),
        fun _ => ((2 * k : ℕ) : ℤ), out⟩ : Cfg 1 Bool Bool (unaryPair n m))) =
      ⟨some false, ⟨2 * n + 2 + (k + 1), by rw [length_unaryPair]; omega⟩,
        fun _ => tapeOfList (List.replicate (2 * (k + 1)) true),
        fun _ => ((2 * (k + 1) : ℕ) : ℤ), out⟩ := by
  have hsym := unaryPair_inputSymbol_right n m k hk out false
    (fun _ => tapeOfList (List.replicate (2 * k) true)) (fun _ => ((2 * k : ℕ) : ℤ))
  have hne : (⟨2 * n + 2 + k, by rw [length_unaryPair]; omega⟩ :
      Fin ((unaryPair n m).length + 2)).val ≠ (unaryPair n m).length + 1 := by
    dsimp only
    rw [length_unaryPair]
    omega
  have hpos : moveInputPos (⟨2 * n + 2 + k, by rw [length_unaryPair]; omega⟩ :
      Fin ((unaryPair n m).length + 2)) 1 =
      ⟨2 * n + 2 + (k + 1), by rw [length_unaryPair]; omega⟩ := by
    simpa [Nat.add_assoc] using moveInputPos_pos_of_ne_right _ hne
  have hwt1 : Function.update (tapeOfList (List.replicate (2 * k) true)) ((2 * k : ℕ) : ℤ)
      (some true) = tapeOfList (List.replicate (2 * k + 1) true) := by
    rw [show ((2 * k : ℕ) : ℤ) = ((List.replicate (2 * k) true).length : ℤ) by simp,
      tapeOfList_append_single_pos, List.replicate_succ']
  have hwt2 : Function.update (tapeOfList (List.replicate (2 * k + 1) true))
      ((2 * k + 1 : ℕ) : ℤ) (some true) = tapeOfList (List.replicate (2 * (k + 1)) true) := by
    rw [show ((2 * k + 1 : ℕ) : ℤ) = ((List.replicate (2 * k + 1) true).length : ℤ) by simp,
      tapeOfList_append_single_pos,
      show List.replicate (2 * k + 1) true ++ [true] = List.replicate (2 * (k + 1)) true by
        simp [List.replicate_succ', Nat.mul_add]]
  have h1 : copyMFrameTM.step
      (⟨some false, ⟨2 * n + 2 + k, by rw [length_unaryPair]; omega⟩,
        fun _ => tapeOfList (List.replicate (2 * k) true),
        fun _ => ((2 * k : ℕ) : ℤ), out⟩ : Cfg 1 Bool Bool (unaryPair n m)) =
      ⟨some true, ⟨2 * n + 2 + (k + 1), by rw [length_unaryPair]; omega⟩,
        fun _ => tapeOfList (List.replicate (2 * k + 1) true),
        fun _ => ((2 * k + 1 : ℕ) : ℤ), out⟩ := by
    rw [MultiTapeTM.step_of_state rfl]
    simp only [copyMFrameTM, MultiTapeTM.tr_ofTr]
    rw [hsym]
    tm_step [Turing.Action.apply, hpos, hwt1]
  rw [h1, MultiTapeTM.step_of_state rfl]
  simp only [copyMFrameTM, MultiTapeTM.tr_ofTr]
  tm_step [Turing.Action.apply, hwt2]

private theorem copyMFrameTM_walk (n m k : ℕ) (hk : k ≤ m) (out : List Bool) :
    copyMFrameTM.runFrom
      (⟨some false, ⟨2 * n + 2, by rw [length_unaryPair]; omega⟩, fun _ _ => none, fun _ => 0,
        out⟩ : Cfg 1 Bool Bool (unaryPair n m)) (2 * k) =
      ⟨some false, ⟨2 * n + 2 + k, by rw [length_unaryPair]; omega⟩,
        fun _ => tapeOfList (List.replicate (2 * k) true), fun _ => ((2 * k : ℕ) : ℤ), out⟩ := by
  induction k with
  | zero => simp [MultiTapeTM.runFrom]
  | succ k ih =>
    conv_lhs => rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
    rw [MultiTapeTM.runFrom, Function.iterate_succ_apply', Function.iterate_succ_apply',
      ← MultiTapeTM.runFrom, ih (by omega)]
    exact step_copyMFrameTM_pair n m k hk out

private theorem runFrom_copyMFrameTM (n m : ℕ) (out : List Bool) :
    copyMFrameTM.runFrom
      (⟨some false, ⟨2 * n + 2, by rw [length_unaryPair]; omega⟩, fun _ _ => none, fun _ => 0,
        out⟩ : Cfg 1 Bool Bool (unaryPair n m)) (2 * m + 1) =
      ⟨none, ⟨2 * n + 2 + m, by rw [length_unaryPair]; omega⟩,
        fun _ => tapeOfList (delimit (encUnary m)), fun _ => (2 * m + 1 : ℤ), out⟩ := by
  have hsym := unaryPair_inputSymbol_end n m out false
    (fun _ => tapeOfList (List.replicate (2 * m) true)) (fun _ => ((2 * m : ℕ) : ℤ))
  have hwt : Function.update (tapeOfList (List.replicate (2 * m) true)) ((2 * m : ℕ) : ℤ)
      (some false) = tapeOfList (delimit (encUnary m)) := by
    rw [show ((2 * m : ℕ) : ℤ) = ((List.replicate (2 * m) true).length : ℤ) by simp,
      tapeOfList_append_single_pos, encUnary_apply, delimit_replicate_true]
  rw [MultiTapeTM.runFrom, Function.iterate_succ_apply', ← MultiTapeTM.runFrom,
    copyMFrameTM_walk n m m le_rfl out, MultiTapeTM.step_of_state rfl]
  simp only [copyMFrameTM, MultiTapeTM.tr_ofTr]
  rw [hsym]
  tm_step [Turing.Action.apply, hwt]

/-- Copy work tape `0` (starting at `0`) onto work tape `1` (starting at `u.length` on
`tapeOfList u`), advancing both heads to the end of their words. -/
private def copyForwardTM : MultiTapeTM 2 Bool Unit :=
  MultiTapeTM.ofTr () fun _ _ work =>
    match work 0 with
    | some b =>
      { inputTape := 0,
        workTapes := ![((none : Option (Option Bool)), (1 : SignType)), (some (some b), 1)],
        output := none, state := some () }
    | none =>
      { inputTape := 0, workTapes := fun _ => (none, 0), output := none, state := none }

private theorem copyForwardTM_walk {input : List Bool} (ip : Fin (input.length + 2))
    (w u : List Bool) (k : ℕ) (hk : k ≤ w.length) (out : List Bool) :
    copyForwardTM.runFrom
      ⟨some (), ip, ![tapeOfList w, tapeOfList u], ![0, (u.length : ℤ)], out⟩ k =
      ⟨some (), ip, ![tapeOfList w, tapeOfList (u ++ w.take k)],
        ![(k : ℤ), (u.length + k : ℤ)], out⟩ := by
  induction k with
  | zero => simp [MultiTapeTM.runFrom]
  | succ k ih =>
    have hlt : k < w.length := hk
    have hsym : (⟨some (), ip, ![tapeOfList w, tapeOfList (u ++ w.take k)],
        ![(k : ℤ), (u.length + k : ℤ)], out⟩ : Cfg 2 Bool Unit input).workTapeSymbols 0 =
        some (w[k]'hlt) := by
      simp [Cfg.workTapeSymbols, tapeOfList, List.getElem?_eq_getElem hlt]
    rw [MultiTapeTM.runFrom, Function.iterate_succ_apply', ← MultiTapeTM.runFrom, ih (by omega),
      MultiTapeTM.step_of_state rfl]
    simp only [copyForwardTM, MultiTapeTM.tr_ofTr]
    rw [hsym]
    refine Cfg.ext rfl (Turing.moveInputPos_zero _) ?_ ?_ (by simp)
    · funext i _
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero =>
          simp only [Turing.Action.apply_workTapes, Matrix.cons_val_succ, Matrix.cons_val_zero]
          have hwp : (![(k : ℤ), (u.length : ℤ) + k] (Fin.succ 0)) = (u.length : ℤ) + k := by simp
          have hlen : (u ++ w.take k).length = u.length + k := by
            simp [List.length_take, Nat.min_eq_left (by omega : k ≤ w.length)]
          rw [hwp, show (u.length : ℤ) + k = ((u ++ w.take k).length : ℤ) by omega,
            tapeOfList_append_single_pos, List.take_succ_eq_append_getElem hlt, List.append_assoc]
        | succ i => exact i.elim0
    · funext i
      fin_cases i
      · simp [Turing.Action.apply_workTapePos]
      · simp [Turing.Action.apply_workTapePos, Int.add_assoc]

private theorem runFrom_copyForwardTM {input : List Bool} (ip : Fin (input.length + 2))
    (w u : List Bool) (out : List Bool) :
    copyForwardTM.runFrom
      ⟨some (), ip, ![tapeOfList w, tapeOfList u], ![0, (u.length : ℤ)], out⟩ (w.length + 1) =
      ⟨none, ip, ![tapeOfList w, tapeOfList (u ++ w)],
        ![(w.length : ℤ), ((u ++ w).length : ℤ)], out⟩ := by
  have hsym : (⟨some (), ip, ![tapeOfList w, tapeOfList (u ++ w.take w.length)],
      ![(w.length : ℤ), (u.length + w.length : ℤ)], out⟩ :
      Cfg 2 Bool Unit input).workTapeSymbols 0 = none := by
    simp [Cfg.workTapeSymbols, tapeOfList]
  rw [MultiTapeTM.runFrom, Function.iterate_succ_apply', ← MultiTapeTM.runFrom,
    copyForwardTM_walk ip w u w.length le_rfl out, MultiTapeTM.step_of_state rfl]
  simp only [copyForwardTM, MultiTapeTM.tr_ofTr]
  rw [hsym]
  tm_step [Turing.Action.apply]

/-- Rewind `(aTape, originTape)` in lockstep (`true` = left from `≥ 0`, `false` = right from
`≤ -1`) until `originTape` reads `some true` at cell `0`. -/
private def rewindOriginDirTM : MultiTapeTM 2 Bool Bool :=
  MultiTapeTM.ofTr true fun side _ work =>
    match work 1 with
    | some true =>
      { inputTape := 0, workTapes := fun _ => (none, 0), output := none, state := none }
    | _ =>
      { inputTape := 0, workTapes := fun _ => (none, if side then -1 else 1), output := none,
        state := some side }

private theorem step_rewindOriginDirTM_zero {input : List Bool} (side : Bool)
    (ip : Fin (input.length + 2)) (ans : List Bool) (out : List Bool) :
    rewindOriginDirTM.step
      (⟨some side, ip, ![tapeOfList ans, originTape], ![0, 0], out⟩ : Cfg 2 Bool Bool input) =
      ⟨none, ip, ![tapeOfList ans, originTape], ![0, 0], out⟩ := by
  have hsym : (⟨some side, ip, ![tapeOfList ans, originTape], ![0, 0], out⟩ :
      Cfg 2 Bool Bool input).workTapeSymbols 1 = some true := by
    simp [Cfg.workTapeSymbols, originTape_zero]
  rw [MultiTapeTM.step_of_state rfl]
  simp only [rewindOriginDirTM, MultiTapeTM.tr_ofTr]
  rw [hsym]
  tm_step [Turing.Action.apply]

private theorem step_rewindOriginDirTM_pos_succ {input : List Bool}
    (ip : Fin (input.length + 2)) (ans : List Bool) (d : ℕ) (out : List Bool) :
    rewindOriginDirTM.step
      (⟨some true, ip, ![tapeOfList ans, originTape], ![(d + 1 : ℤ), (d + 1 : ℤ)], out⟩ :
        Cfg 2 Bool Bool input) =
      ⟨some true, ip, ![tapeOfList ans, originTape], ![(d : ℤ), (d : ℤ)], out⟩ := by
  have hsym : (⟨some true, ip, ![tapeOfList ans, originTape], ![(d + 1 : ℤ), (d + 1 : ℤ)],
      out⟩ : Cfg 2 Bool Bool input).workTapeSymbols 1 = none := by
    simp [Cfg.workTapeSymbols, originTape_ne (by omega : (d : ℤ) + 1 ≠ 0) (by omega)]
  rw [MultiTapeTM.step_of_state rfl]
  simp only [rewindOriginDirTM, MultiTapeTM.tr_ofTr]
  rw [hsym]
  tm_step [Turing.Action.apply]

private theorem step_rewindOriginDirTM_neg_one {input : List Bool}
    (ip : Fin (input.length + 2)) (ans : List Bool) (out : List Bool) :
    rewindOriginDirTM.step
      (⟨some false, ip, ![tapeOfList ans, originTape], ![-1, -1], out⟩ :
        Cfg 2 Bool Bool input) =
      ⟨some false, ip, ![tapeOfList ans, originTape], ![0, 0], out⟩ := by
  have hsym : (⟨some false, ip, ![tapeOfList ans, originTape], ![-1, -1], out⟩ :
      Cfg 2 Bool Bool input).workTapeSymbols 1 = some false := by
    simp [Cfg.workTapeSymbols, originTape_neg_one]
  rw [MultiTapeTM.step_of_state rfl]
  simp only [rewindOriginDirTM, MultiTapeTM.tr_ofTr]
  rw [hsym]
  tm_step [Turing.Action.apply]

private theorem step_rewindOriginDirTM_neg_succ {input : List Bool}
    (ip : Fin (input.length + 2)) (ans : List Bool) (d : ℕ) (out : List Bool) :
    rewindOriginDirTM.step
      (⟨some false, ip, ![tapeOfList ans, originTape],
        ![-((d + 2 : ℕ) : ℤ), -((d + 2 : ℕ) : ℤ)], out⟩ : Cfg 2 Bool Bool input) =
      ⟨some false, ip, ![tapeOfList ans, originTape],
        ![-((d + 1 : ℕ) : ℤ), -((d + 1 : ℕ) : ℤ)], out⟩ := by
  have hsym : (⟨some false, ip, ![tapeOfList ans, originTape],
      ![-((d + 2 : ℕ) : ℤ), -((d + 2 : ℕ) : ℤ)], out⟩ :
      Cfg 2 Bool Bool input).workTapeSymbols 1 = none := by
    rw [Cfg.workTapeSymbols]
    simp only [Matrix.cons_val_one]
    exact @originTape_ne (-((d + 2 : ℕ) : ℤ)) (by omega) (by omega)
  rw [MultiTapeTM.step_of_state rfl]
  simp only [rewindOriginDirTM, MultiTapeTM.tr_ofTr]
  rw [hsym]
  tm_step [Turing.Action.apply]

private theorem runFrom_rewindOriginDirTM_pos {input : List Bool}
    (ip : Fin (input.length + 2)) (ans : List Bool) (d : ℕ) (out : List Bool) :
    rewindOriginDirTM.runFrom
      ⟨some true, ip, ![tapeOfList ans, originTape], ![(d : ℤ), (d : ℤ)], out⟩ (d + 1) =
      ⟨none, ip, ![tapeOfList ans, originTape], ![0, 0], out⟩ := by
  induction d with
  | zero =>
    rw [MultiTapeTM.runFrom, Function.iterate_one]
    exact step_rewindOriginDirTM_zero true ip ans out
  | succ d ih =>
    rw [MultiTapeTM.runFrom, Function.iterate_succ_apply, ← MultiTapeTM.runFrom]
    simp only [Nat.cast_add, Nat.cast_one]
    rw [step_rewindOriginDirTM_pos_succ ip ans d out]
    exact ih

private theorem runFrom_rewindOriginDirTM_neg {input : List Bool}
    (ip : Fin (input.length + 2)) (ans : List Bool) (d : ℕ) (out : List Bool) :
    rewindOriginDirTM.runFrom
      ⟨some false, ip, ![tapeOfList ans, originTape],
        ![-((d + 1 : ℕ) : ℤ), -((d + 1 : ℕ) : ℤ)], out⟩ (d + 2) =
      ⟨none, ip, ![tapeOfList ans, originTape], ![0, 0], out⟩ := by
  induction d with
  | zero =>
    rw [show 0 + 2 = 1 + 1 by rfl, MultiTapeTM.runFrom, Function.iterate_succ_apply,
      Function.iterate_one]
    simpa using (congrArg rewindOriginDirTM.step (step_rewindOriginDirTM_neg_one ip ans out)).trans
      (step_rewindOriginDirTM_zero false ip ans out)
  | succ d ih =>
    rw [MultiTapeTM.runFrom, Function.iterate_succ_apply, ← MultiTapeTM.runFrom,
      step_rewindOriginDirTM_neg_succ ip ans d out]
    exact ih

/-- Copy `src` (`tapeOfList reply`) onto `dst` while erasing `src` and advancing `origin` in
lockstep (`false` = fwd, `true` = rew), then rewind all three tapes back to cell `0`. -/
private def copyErasePairTM : MultiTapeTM 3 Bool Bool :=
  MultiTapeTM.ofTr false fun st _ work =>
    match st, work 0, work 2 with
    | false, some b, _ =>
      { inputTape := 0,
        workTapes := ![((some none : Option (Option Bool)), (1 : SignType)),
          (some (some b), 1), (none, 1)],
        output := none, state := some false }
    | false, none, _ =>
      { inputTape := 0, workTapes := fun _ => (none, 0), output := none, state := some true }
    | true, _, some _ =>
      { inputTape := 0, workTapes := fun _ => (none, 0), output := none, state := none }
    | true, _, none =>
      { inputTape := 0, workTapes := fun _ => (none, -1), output := none, state := some true }

private theorem step_copyErasePairTM_fwd_some {input : List Bool} (ip : Fin (input.length + 2))
    (reply : List Bool) (k : ℕ) (hlt : k < reply.length) (out : List Bool) :
    copyErasePairTM.step
      (⟨some false, ip,
        ![fun z => if (k : ℤ) ≤ z then tapeOfList reply z else none,
          tapeOfList (reply.take k), originTape],
        ![(k : ℤ), (k : ℤ), (k : ℤ)], out⟩ : Cfg 3 Bool Bool input) =
      ⟨some false, ip,
        ![fun z => if (k + 1 : ℤ) ≤ z then tapeOfList reply z else none,
          tapeOfList (reply.take (k + 1)), originTape],
        ![(k + 1 : ℤ), (k + 1 : ℤ), (k + 1 : ℤ)], out⟩ := by
  have hsym : (⟨some false, ip,
      ![fun z => if (k : ℤ) ≤ z then tapeOfList reply z else none,
        tapeOfList (reply.take k), originTape],
      ![(k : ℤ), (k : ℤ), (k : ℤ)], out⟩ : Cfg 3 Bool Bool input).workTapeSymbols 0 =
      some (reply[k]'hlt) := by
    simp [Cfg.workTapeSymbols, tapeOfList, List.getElem?_eq_getElem hlt]
  rw [MultiTapeTM.step_of_state rfl]
  simp only [copyErasePairTM, MultiTapeTM.tr_ofTr]
  rw [hsym]
  refine Cfg.ext rfl (Turing.moveInputPos_zero _) ?_ ?_ (by simp)
  · funext i z
    cases i using Fin.cases with
    | zero =>
      simp only [Turing.Action.apply_workTapes, Matrix.cons_val_zero, Function.update_apply]
      split_ifs <;> first | rfl | omega
    | succ i =>
      cases i using Fin.cases with
      | zero =>
        simp only [Turing.Action.apply_workTapes, Matrix.cons_val_succ, Matrix.cons_val_zero]
        have hwp : (![(k : ℤ), (k : ℤ), (k : ℤ)] (Fin.succ 0)) = (k : ℤ) := by simp
        have hlen : (reply.take k).length = k := List.length_take_of_le (by omega)
        rw [hwp, show (k : ℤ) = ((reply.take k).length : ℤ) by omega,
          tapeOfList_append_single_pos, List.take_succ_eq_append_getElem hlt]
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i => exact i.elim0
  · funext i
    fin_cases i <;> simp [Turing.Action.apply_workTapePos]

private theorem step_copyErasePairTM_rew_zero {input : List Bool} (ip : Fin (input.length + 2))
    (reply : List Bool) (out : List Bool) :
    copyErasePairTM.step
      (⟨some true, ip, ![fun _ => none, tapeOfList reply, originTape],
        ![0, 0, 0], out⟩ : Cfg 3 Bool Bool input) =
      ⟨none, ip, ![fun _ => none, tapeOfList reply, originTape], ![0, 0, 0], out⟩ := by
  have hsym : (⟨some true, ip, ![fun _ => none, tapeOfList reply, originTape],
      ![0, 0, 0], out⟩ : Cfg 3 Bool Bool input).workTapeSymbols 2 = some true := by
    simp [Cfg.workTapeSymbols, originTape_zero]
  rw [MultiTapeTM.step_of_state rfl]
  simp only [copyErasePairTM, MultiTapeTM.tr_ofTr]
  rw [hsym]
  tm_step [Turing.Action.apply]

private theorem step_copyErasePairTM_rew_succ {input : List Bool} (ip : Fin (input.length + 2))
    (reply : List Bool) (d : ℕ) (out : List Bool) :
    copyErasePairTM.step
      (⟨some true, ip, ![fun _ => none, tapeOfList reply, originTape],
        ![(d + 1 : ℤ), (d + 1 : ℤ), (d + 1 : ℤ)], out⟩ : Cfg 3 Bool Bool input) =
      ⟨some true, ip, ![fun _ => none, tapeOfList reply, originTape],
        ![(d : ℤ), (d : ℤ), (d : ℤ)], out⟩ := by
  have hsym : (⟨some true, ip, ![fun _ => none, tapeOfList reply, originTape],
      ![(d + 1 : ℤ), (d + 1 : ℤ), (d + 1 : ℤ)], out⟩ : Cfg 3 Bool Bool input).workTapeSymbols 2 =
      none := by
    simp [Cfg.workTapeSymbols, originTape_ne (by omega : (d : ℤ) + 1 ≠ 0) (by omega)]
  rw [MultiTapeTM.step_of_state rfl]
  simp only [copyErasePairTM, MultiTapeTM.tr_ofTr]
  rw [hsym]
  tm_step [Turing.Action.apply]

private theorem copyErasePairTM_fwd {input : List Bool} (ip : Fin (input.length + 2))
    (reply : List Bool) (k : ℕ) (hk : k ≤ reply.length) (out : List Bool) :
    copyErasePairTM.runFrom
      ⟨some false, ip, ![tapeOfList reply, fun _ => none, originTape],
        ![0, 0, 0], out⟩ k =
      ⟨some false, ip,
        ![fun z => if (k : ℤ) ≤ z then tapeOfList reply z else none,
          tapeOfList (reply.take k), originTape],
        ![(k : ℤ), (k : ℤ), (k : ℤ)], out⟩ := by
  induction k with
  | zero =>
    simp only [MultiTapeTM.runFrom, Function.iterate_zero, id_eq]
    congr 1
    funext i z; fin_cases i
    · cases z <;> simp [tapeOfList]
    · simp
    · rfl
  | succ k ih =>
    rw [MultiTapeTM.runFrom, Function.iterate_succ_apply', ← MultiTapeTM.runFrom, ih (by omega)]
    exact step_copyErasePairTM_fwd_some ip reply k hk out

private theorem copyErasePairTM_rew {input : List Bool} (ip : Fin (input.length + 2))
    (reply : List Bool) (d : ℕ) (out : List Bool) :
    copyErasePairTM.runFrom
      ⟨some true, ip, ![fun _ => none, tapeOfList reply, originTape],
        ![(d : ℤ), (d : ℤ), (d : ℤ)], out⟩ (d + 1) =
      ⟨none, ip, ![fun _ => none, tapeOfList reply, originTape], ![0, 0, 0], out⟩ := by
  induction d with
  | zero =>
    rw [MultiTapeTM.runFrom, Function.iterate_one]
    exact step_copyErasePairTM_rew_zero ip reply out
  | succ d ih =>
    rw [MultiTapeTM.runFrom, Function.iterate_succ_apply, ← MultiTapeTM.runFrom]
    simp only [Nat.cast_add, Nat.cast_one]
    rw [step_copyErasePairTM_rew_succ ip reply d out]
    exact ih

private theorem runFrom_copyErasePairTM {input : List Bool} (ip : Fin (input.length + 2))
    (reply : List Bool) (out : List Bool) :
    copyErasePairTM.runFrom
      ⟨some false, ip, ![tapeOfList reply, fun _ => none, originTape],
        ![0, 0, 0], out⟩ (2 * reply.length + 2) =
      ⟨none, ip, ![fun _ => none, tapeOfList reply, originTape], ![0, 0, 0], out⟩ := by
  have hsym : (⟨some false, ip,
      ![fun z => if (reply.length : ℤ) ≤ z then tapeOfList reply z else none,
        tapeOfList (reply.take reply.length), originTape],
      ![(reply.length : ℤ), (reply.length : ℤ), (reply.length : ℤ)], out⟩ :
      Cfg 3 Bool Bool input).workTapeSymbols 0 = none := by
    simp [Cfg.workTapeSymbols, tapeOfList]
  have hblank : (fun z => if (reply.length : ℤ) ≤ z then tapeOfList reply z else none) =
      fun _ => none := by
    funext z; split_ifs with h
    · rw [tapeOfList_eq_none_iff]; right; exact h
    · rfl
  have hfwd : copyErasePairTM.runFrom
      ⟨some false, ip, ![tapeOfList reply, fun _ => none, originTape],
        ![0, 0, 0], out⟩ (reply.length + 1) =
      ⟨some true, ip, ![fun _ => none, tapeOfList reply, originTape],
        ![(reply.length : ℤ), (reply.length : ℤ), (reply.length : ℤ)], out⟩ := by
    rw [MultiTapeTM.runFrom, Function.iterate_succ_apply', ← MultiTapeTM.runFrom,
      copyErasePairTM_fwd ip reply reply.length le_rfl out, MultiTapeTM.step_of_state rfl]
    simp only [copyErasePairTM, MultiTapeTM.tr_ofTr]
    rw [hsym]
    tm_step [Turing.Action.apply, hblank, List.take_of_length_le]
  rw [show 2 * reply.length + 2 = (reply.length + 1) + (reply.length + 1) by omega,
    MultiTapeTM.runFrom_add, hfwd]
  exact copyErasePairTM_rew ip reply reply.length out

private def virtualInFlag : ℤ → Option Bool :=
  Function.update (fun _ : ℤ => (none : Option Bool)) (-1) (some true)

end DeterministicCursors

section SimHelpers

open _root_.Turing Cslib.Probability Cslib.Encoding

private def noTapesEmb (K : ℕ) : Fin 0 ↪ Fin K :=
  ⟨Fin.elim0, fun a => a.elim0⟩

private def pairEmb {K : ℕ} (a b : Fin K) (hab : a ≠ b) : Fin 2 ↪ Fin K where
  toFun := ![a, b]
  inj' i j h := by
    fin_cases i <;> fin_cases j <;>
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    · rfl
    · exact (hab h).elim
    · exact (hab h.symm).elim
    · rfl

private def tripleEmb {K : ℕ} (a b c : Fin K) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Fin 3 ↪ Fin K where
  toFun := ![a, b, c]
  inj' i j h := by
    fin_cases i <;> fin_cases j <;>
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    · rfl
    · exact (hab h).elim
    · exact (hac h).elim
    · exact (hab h.symm).elim
    · rfl
    · exact (hbc h).elim
    · exact (hac h.symm).elim
    · exact (hbc h.symm).elim
    · rfl

private theorem runFrom_seq_halted {k : ℕ} {S₀ S₁ : Type} {input : List Bool}
    {tm₀ : MultiTapeTM k Bool S₀} {tm₁ : MultiTapeTM k Bool S₁}
    {cfg mid : Cfg k Bool S₀ input} {fin : Cfg k Bool S₁ input} {t₀ t₁ : ℕ}
    (h₀ : tm₀.runFrom cfg t₀ = mid) (hh₀ : mid.Halted)
    (h₁ : tm₁.runFrom (mid.withState (some tm₁.q₀)) t₁ = fin) (hh₁ : fin.Halted)
    (hc : cfg.state = some tm₀.q₀) :
    (tm₀.seq tm₁).runFrom (cfg.withState (some (tm₀.seq tm₁).q₀)) (t₀ + t₁) =
      fin.withState (none : Option (S₀ ⊕ S₁)) := by
  have hs := MultiTapeTM.runFrom_seq h₀ hh₀ h₁ hh₁
  have hL : Cfg.mapState (MultiTapeTM.handOver tm₁.q₀) cfg =
      cfg.withState (some (tm₀.seq tm₁).q₀) := by
    cases cfg with | mk st ip wt wp out =>
    simp only [Cfg.mapState, Cfg.withState] at *
    subst hc
    rfl
  have hR : Cfg.mapState (Option.map Sum.inr) fin =
      fin.withState (none : Option (S₀ ⊕ S₁)) := by
    have hfn : fin.state = none := hh₁
    cases fin with | mk st ip wt wp out =>
    simp only [Cfg.mapState, Cfg.withState] at *
    subst hfn
    rfl
  simpa [hL, hR] using hs

private theorem runFrom_seq_at {k : ℕ} {S₀ S₁ : Type} {input : List Bool}
    {tm₀ : MultiTapeTM k Bool S₀} {tm₁ : MultiTapeTM k Bool S₁}
    {cfg mid : Cfg k Bool S₀ input} {fin : Cfg k Bool S₁ input} {t₀ t₁ : ℕ}
    (h₀ : tm₀.runFrom cfg t₀ = mid) (hh₀ : mid.Halted)
    (h₁ : tm₁.runFrom (mid.withState (some tm₁.q₀)) t₁ = fin) (hh₁ : fin.Halted) :
    (tm₀.seq tm₁).runFrom (cfg.mapState (MultiTapeTM.handOver tm₁.q₀)) (t₀ + t₁) =
      fin.withState (none : Option (S₀ ⊕ S₁)) := by
  have hs := MultiTapeTM.runFrom_seq h₀ hh₀ h₁ hh₁
  have hR : Cfg.mapState (Option.map Sum.inr) fin =
      fin.withState (none : Option (S₀ ⊕ S₁)) := by
    have hfn : fin.state = none := hh₁
    cases fin with | mk st ip wt wp out =>
    simp only [Cfg.mapState, Cfg.withState] at *
    subst hfn
    rfl
  simpa [hR] using hs

private theorem runFrom_extend_emb {k m : ℕ} {State : Type} {input : List Bool}
    (tm : MultiTapeTM m Bool State) (e : Fin m ↪ Fin k)
    (cfg mid : Cfg k Bool State input) (t : ℕ)
    (hsub : tm.runFrom (MultiTapeTM.viewCfg e cfg) t = MultiTapeTM.viewCfg e mid)
    (hrest : ∀ l, (∀ j, e j ≠ l) →
      mid.workTapes l = cfg.workTapes l ∧ mid.workTapePos l = cfg.workTapePos l) :
    (tm.extendTapes e).runFrom cfg t = mid := by
  rw [MultiTapeTM.runFrom_extendTapes, hsub]
  cases mid with | mk st ip wt wp out =>
  simp only [MultiTapeTM.viewCfg, MultiTapeTM.embed]
  refine Cfg.ext rfl rfl (funext fun l => ?_) (funext fun l => ?_) rfl
  · dsimp only
    by_cases hmem : ∃ j, e j = l
    · obtain ⟨j, rfl⟩ := hmem
      rw [MultiTapeTM.partialInv_embed]
    · have hnl : l ∉ Set.range e := fun ⟨j, hj⟩ => hmem ⟨j, hj⟩
      rw [MultiTapeTM.partialInv_eq_none e hnl]
      exact (hrest l (fun j hj => hmem ⟨j, hj⟩)).1.symm
  · dsimp only
    by_cases hmem : ∃ j, e j = l
    · obtain ⟨j, rfl⟩ := hmem
      rw [MultiTapeTM.partialInv_embed]
    · have hnl : l ∉ Set.range e := fun ⟨j, hj⟩ => hmem ⟨j, hj⟩
      rw [MultiTapeTM.partialInv_eq_none e hnl]
      exact (hrest l (fun j hj => hmem ⟨j, hj⟩)).2.symm

end SimHelpers

section SimLayout

open Turing

/-- Number of work tapes used by `statelessHandlerSimMachine` for handler tape count `kH` and
target tape count `kA`. -/
abbrev statelessHandlerSimK (kH kA : ℕ) : ℕ := kH + kA + 9

private def tATape (kH kA : ℕ) : Fin (statelessHandlerSimK kH kA) :=
  ⟨kH + 3, by dsimp only [statelessHandlerSimK]; omega⟩
private def tOrigin (kH kA : ℕ) : Fin (statelessHandlerSimK kH kA) :=
  ⟨kH + 4, by dsimp only [statelessHandlerSimK]; omega⟩
private def tNTape (kH kA : ℕ) : Fin (statelessHandlerSimK kH kA) :=
  ⟨kH + 6, by dsimp only [statelessHandlerSimK]; omega⟩
private def tVInA (kH kA : ℕ) : Fin (statelessHandlerSimK kH kA) :=
  ⟨kH + 7 + kA, by dsimp only [statelessHandlerSimK]; omega⟩
private def tVFlagA (kH kA : ℕ) : Fin (statelessHandlerSimK kH kA) :=
  ⟨kH + 8 + kA, by dsimp only [statelessHandlerSimK]; omega⟩

private def embQH (kH kA : ℕ) : Fin (kH + 7) ↪ Fin (statelessHandlerSimK kH kA) where
  toFun j := ⟨j.val, by dsimp only [statelessHandlerSimK]; omega⟩
  inj' i j h := Fin.ext (Fin.mk.inj h)

private def embA (kH kA : ℕ) : Fin (kA + 2) ↪ Fin (statelessHandlerSimK kH kA) where
  toFun j := ⟨kH + 7 + j.val, by dsimp only [statelessHandlerSimK]; omega⟩
  inj' i j h := Fin.ext (by have := Fin.mk.inj h; omega)

private noncomputable def initPrefixTM (kH kA : ℕ) :=
  (((initOriginTM.extendTapes (MultiTapeTM.tapeEmb (tOrigin kH kA))).seq
    (markMinusOneTM.extendTapes (MultiTapeTM.tapeEmb (tVFlagA kH kA)))).seq
    (copyUnaryFrameInputTM.extendTapes (MultiTapeTM.tapeEmb (tVInA kH kA)))).seq
    ((MultiTapeTM.rewindWork Bool none).extendTapes (MultiTapeTM.tapeEmb (tVInA kH kA)))

private noncomputable def initSuffixTM (kH kA : ℕ) :=
  ((copyMFrameTM.extendTapes (MultiTapeTM.tapeEmb (tNTape kH kA))).seq
    ((MultiTapeTM.rewindWork Bool none).extendTapes (MultiTapeTM.tapeEmb (tNTape kH kA)))).seq
    ((MultiTapeTM.rewindInput Bool).extendTapes (noTapesEmb (statelessHandlerSimK kH kA)))

private noncomputable def initSimTM (kH kA : ℕ) :=
  (initPrefixTM kH kA).seq (initSuffixTM kH kA)

private theorem runFrom_extend0 {k : ℕ} {State : Type} {input : List Bool}
    (tm : MultiTapeTM 0 Bool State) (cfg mid : Cfg k Bool State input) (t : ℕ)
    (hsub : tm.runFrom (MultiTapeTM.viewCfg (noTapesEmb k) cfg) t =
      MultiTapeTM.viewCfg (noTapesEmb k) mid)
    (hrest : mid.inputPos = (MultiTapeTM.viewCfg (noTapesEmb k) mid).inputPos ∧
      mid.output = (MultiTapeTM.viewCfg (noTapesEmb k) mid).output ∧
      mid.state = (MultiTapeTM.viewCfg (noTapesEmb k) mid).state ∧
      (∀ l, mid.workTapes l = cfg.workTapes l ∧ mid.workTapePos l = cfg.workTapePos l)) :
    (tm.extendTapes (noTapesEmb k)).runFrom cfg t = mid := by
  rw [MultiTapeTM.runFrom_extendTapes, hsub]
  rcases hrest with ⟨-, -, -, hl⟩
  cases mid with | mk st ip wt wp out =>
  simp only [MultiTapeTM.viewCfg, MultiTapeTM.embed]
  have hnone : ∀ l : Fin k, MultiTapeTM.partialInv (noTapesEmb k) l = none := fun l =>
    MultiTapeTM.partialInv_eq_none (noTapesEmb k) (by rintro ⟨j, _⟩; exact j.elim0)
  congr 1
  · funext l; simp only [hnone l]; exact (hl l).1.symm
  · funext l; simp only [hnone l]; exact (hl l).2.symm

private theorem runFrom_extend1 {k : ℕ} {State : Type} {input : List Bool}
    (tm : MultiTapeTM 1 Bool State) (i : Fin k) (cfg mid : Cfg k Bool State input) (t : ℕ)
    (hsub : tm.runFrom (MultiTapeTM.viewCfg (MultiTapeTM.tapeEmb i) cfg) t =
      MultiTapeTM.viewCfg (MultiTapeTM.tapeEmb i) mid)
    (hrest : mid.inputPos = (MultiTapeTM.viewCfg (MultiTapeTM.tapeEmb i) mid).inputPos ∧
      mid.output = (MultiTapeTM.viewCfg (MultiTapeTM.tapeEmb i) mid).output ∧
      mid.state = (MultiTapeTM.viewCfg (MultiTapeTM.tapeEmb i) mid).state ∧
      (∀ l, l ≠ i → mid.workTapes l = cfg.workTapes l ∧ mid.workTapePos l = cfg.workTapePos l)) :
    (tm.extendTapes (MultiTapeTM.tapeEmb i)).runFrom cfg t = mid := by
  rw [MultiTapeTM.runFrom_extendTapes, hsub, MultiTapeTM.embed_tapeEmb]
  rcases hrest with ⟨-, -, -, hl⟩
  cases mid with | mk st ip wt wp out =>
  simp only [MultiTapeTM.viewCfg]
  congr 1
  · funext l; by_cases hli : l = i
    · simp [hli]
    · simp only [Function.update_of_ne hli]; exact (hl l hli).1.symm
  · funext l; by_cases hli : l = i
    · simp [hli]
    · simp only [Function.update_of_ne hli]; exact (hl l hli).2.symm

private theorem runFrom_clearWork_tape {k : ℕ} {input : List Bool}
    (i : Fin k) (w : List Bool) (wt : Fin k → ℤ → Option Bool) (wp : Fin k → ℤ)
    (out : List Bool) (hwt : wt i = tapeOfList w) (hwp : wp i = 0) :
    ((MultiTapeTM.clearWork Bool).extendTapes (MultiTapeTM.tapeEmb i)).runFrom
      (⟨some (MultiTapeTM.clearWork Bool).q₀, 1, wt, wp, out⟩ :
        Cfg k Bool (Unit ⊕ MultiTapeTM.RewindWorkState) input) (3 * (w.length + 1)) =
      (⟨none, 1, Function.update wt i (fun _ => none), wp, out⟩ :
        Cfg k Bool (Unit ⊕ MultiTapeTM.RewindWorkState) input) := by
  refine runFrom_extend1 (MultiTapeTM.clearWork Bool) i _ _ (3 * (w.length + 1)) ?_
    ⟨rfl, rfl, rfl, fun l hl => ⟨by simp only [Function.update_of_ne hl], rfl⟩⟩
  obtain ⟨ws', emitted, hrun, ⟨rfl, rfl⟩, -⟩ :=
    (MultiTapeTM.transformsTapes_iff_runFrom.mp
      (MultiTapeTM.transformsTapes_clearWork (Symbol := Bool) w))
      input (fun _ => w) out rfl
  have hview₀ : MultiTapeTM.viewCfg (MultiTapeTM.tapeEmb i)
      (⟨some (MultiTapeTM.clearWork Bool).q₀, 1, wt, wp, out⟩ :
        Cfg k Bool (Unit ⊕ MultiTapeTM.RewindWorkState) input) =
      wordsCfg input (some (MultiTapeTM.clearWork Bool).q₀) (fun _ => w) out := by
    refine Cfg.ext rfl rfl (funext fun j => ?_) (funext fun j => ?_) rfl
    · simp [MultiTapeTM.viewCfg, wordsCfg, hwt]
    · simp [MultiTapeTM.viewCfg, wordsCfg, hwp]
  have hview₁ : MultiTapeTM.viewCfg (MultiTapeTM.tapeEmb i)
      (⟨none, 1, Function.update wt i (fun _ => none), wp, out⟩ :
        Cfg k Bool (Unit ⊕ MultiTapeTM.RewindWorkState) input) =
      wordsCfg input none (fun _ => ([] : List Bool)) (out ++ []) := by
    refine Cfg.ext rfl rfl (funext fun j => ?_) (funext fun j => ?_)
      (by simp [MultiTapeTM.viewCfg, wordsCfg])
    · simp [MultiTapeTM.viewCfg, wordsCfg, tapeOfList_nil]
    · simp [MultiTapeTM.viewCfg, wordsCfg, hwp]
  rw [hview₀, hview₁]
  exact hrun

private theorem runFrom_initOrigin (kH kA n blk : ℕ) :
    (initOriginTM.extendTapes (MultiTapeTM.tapeEmb (tOrigin kH kA))).runFrom
      (Cfg.init (k := statelessHandlerSimK kH kA) initOriginTM.q₀ (unaryPair n blk)) 2 =
      { state := none, inputPos := 1,
        workTapes := Function.update (fun _ _ => none) (tOrigin kH kA) originTape,
        workTapePos := fun _ => 0, output := [] } := by
  refine runFrom_extend1 initOriginTM (tOrigin kH kA) _ _ 2 ?_
    ⟨rfl, rfl, rfl, fun l hl => ⟨by simp [Cfg.init, Function.update_of_ne hl], rfl⟩⟩
  simpa [MultiTapeTM.viewCfg, Function.update_self,
    show initOriginTM.q₀ = false from rfl] using
    runFrom_initOriginTM (input := unaryPair n blk) 1 []

private theorem runFrom_initVFlagA (kH kA n blk : ℕ) :
    (markMinusOneTM.extendTapes (MultiTapeTM.tapeEmb (tVFlagA kH kA))).runFrom
      ({ state := some markMinusOneTM.q₀, inputPos := 1,
         workTapes := Function.update (fun _ _ => none) (tOrigin kH kA) originTape,
         workTapePos := fun _ => 0, output := [] } :
        Cfg (statelessHandlerSimK kH kA) Bool Bool (unaryPair n blk)) 2 =
      { state := none, inputPos := 1,
        workTapes := Function.update
          (Function.update (fun _ _ => none) (tOrigin kH kA) originTape)
          (tVFlagA kH kA) virtualInFlag,
        workTapePos := fun _ => 0, output := [] } := by
  refine runFrom_extend1 markMinusOneTM (tVFlagA kH kA) _ _ 2 ?_
    ⟨rfl, rfl, rfl, fun l hl => ⟨by simp only [Function.update_of_ne hl], rfl⟩⟩
  have hne : tVFlagA kH kA ≠ tOrigin kH kA :=
    Fin.ne_of_val_ne (by simp [tVFlagA, tOrigin]; omega)
  simpa [MultiTapeTM.viewCfg, Function.update_of_ne hne, Function.update_self, virtualInFlag,
    show markMinusOneTM.q₀ = false from rfl] using
    runFrom_markMinusOneTM (input := unaryPair n blk) 1 []

private theorem runFrom_rewindWork_tape {k : ℕ} {input : List Bool}
    (i : Fin k) (w : List Bool) (p : ℕ) (hp : p ≤ w.length)
    (wt : Fin k → ℤ → Option Bool) (wp wp' : Fin k → ℤ)
    (ip : Fin (input.length + 2)) (out : List Bool)
    (hwt : wt i = tapeOfList w) (hwp : wp i = (p : ℤ))
    (hwp' : ∀ l, wp' l = if l = i then 0 else wp l) :
    ((MultiTapeTM.rewindWork Bool none).extendTapes (MultiTapeTM.tapeEmb i)).runFrom
      (⟨some (MultiTapeTM.rewindWork Bool none).q₀, ip, wt, wp, out⟩ :
        Cfg k Bool MultiTapeTM.RewindWorkState input) (p + 2) =
      ⟨none, ip, wt, wp', out⟩ := by
  have hfn : wp' = Function.update wp i 0 := by
    funext l
    rw [hwp' l]
    by_cases hl : l = i <;> simp [hl]
  subst hfn
  refine runFrom_extend1 (MultiTapeTM.rewindWork Bool none) i _ _ (p + 2) ?_
    ⟨rfl, rfl, rfl, fun l hl => ⟨rfl, by simp only [Function.update_of_ne hl]⟩⟩
  simpa [MultiTapeTM.viewCfg, Function.update_self, hwt, hwp] using
    MultiTapeTM.runFrom_rewindWork_none (input := input) ip (tapeOfList w) out rfl (p := p) hp

private theorem runFrom_extend1_blank {k : ℕ} {State : Type} {input : List Bool}
    (tm : MultiTapeTM 1 Bool State) (i : Fin k) (ip₀ ip₁ : Fin (input.length + 2))
    (wt : Fin k → ℤ → Option Bool) (w : List Bool) (p : ℤ) (steps : ℕ)
    (hwt : wt i = fun _ => none)
    (hsub : tm.runFrom (⟨some tm.q₀, ip₀, fun _ _ => none, fun _ => 0, []⟩ :
        Cfg 1 Bool State input) steps =
      ⟨none, ip₁, fun _ => tapeOfList w, fun _ => p, []⟩) :
    (tm.extendTapes (MultiTapeTM.tapeEmb i)).runFrom
      (⟨some tm.q₀, ip₀, wt, fun _ => 0, []⟩ : Cfg k Bool State input) steps =
      ⟨none, ip₁, Function.update wt i (tapeOfList w), Function.update (fun _ => 0) i p, []⟩ := by
  refine runFrom_extend1 tm i _ _ steps ?_
    ⟨rfl, rfl, rfl, fun l hl =>
      ⟨by simp only [Function.update_of_ne hl], by simp only [Function.update_of_ne hl]⟩⟩
  simpa [MultiTapeTM.viewCfg, Function.update_self, hwt] using hsub

private theorem runFrom_initVInA (kH kA n blk : ℕ) :
    (copyUnaryFrameInputTM.extendTapes (MultiTapeTM.tapeEmb (tVInA kH kA))).runFrom
      ({ state := some copyUnaryFrameInputTM.q₀, inputPos := 1,
         workTapes := Function.update
           (Function.update (fun _ _ => none) (tOrigin kH kA) originTape)
           (tVFlagA kH kA) virtualInFlag,
         workTapePos := fun _ => 0, output := [] } :
        Cfg (statelessHandlerSimK kH kA) Bool Unit (unaryPair n blk)) (2 * n + 1) =
      { state := none,
        inputPos := ⟨2 * n + 2, by rw [length_unaryPair]; omega⟩,
        workTapes := Function.update
          (Function.update (Function.update (fun _ _ => none) (tOrigin kH kA) originTape)
            (tVFlagA kH kA) virtualInFlag)
          (tVInA kH kA) (tapeOfList (delimit (encUnary n))),
        workTapePos := Function.update (fun _ => 0) (tVInA kH kA) (2 * n + 1 : ℤ),
        output := [] } := by
  refine runFrom_extend1_blank copyUnaryFrameInputTM (tVInA kH kA) _ _ _ _ _ _ ?_
    (by
      simpa [show copyUnaryFrameInputTM.q₀ = () from rfl] using
        runFrom_copyUnaryFrameInputTM n blk [])
  have hne1 : tVInA kH kA ≠ tVFlagA kH kA :=
    Fin.ne_of_val_ne (by dsimp only [tVInA, tVFlagA]; omega)
  have hne2 : tVInA kH kA ≠ tOrigin kH kA :=
    Fin.ne_of_val_ne (by dsimp only [tVInA, tOrigin]; omega)
  simp [Function.update_of_ne hne1, Function.update_of_ne hne2]

private theorem runFrom_initPrefixTM (kH kA n blk : ℕ) :
    (initPrefixTM kH kA).runFrom (Cfg.init (initPrefixTM kH kA).q₀ (unaryPair n blk))
      (4 * n + 8) =
      { state := none,
        inputPos := ⟨2 * n + 2, by rw [length_unaryPair]; omega⟩,
        workTapes := Function.update
          (Function.update (Function.update (fun _ _ => none) (tOrigin kH kA) originTape)
            (tVFlagA kH kA) virtualInFlag)
          (tVInA kH kA) (tapeOfList (delimit (encUnary n))),
        workTapePos := fun _ => 0,
        output := [] } := by
  have h12 := runFrom_seq_halted (runFrom_initOrigin kH kA n blk) rfl
    (runFrom_initVFlagA kH kA n blk) rfl rfl
  have h123 := runFrom_seq_halted h12 rfl (runFrom_initVInA kH kA n blk) rfl rfl
  have h4 := runFrom_rewindWork_tape (input := unaryPair n blk)
    (tVInA kH kA) (delimit (encUnary n)) (2 * n + 1)
    (by simp [encUnary_apply, delimit_replicate_true])
    (Function.update
      (Function.update (Function.update (fun _ _ => none) (tOrigin kH kA) originTape)
        (tVFlagA kH kA) virtualInFlag)
      (tVInA kH kA) (tapeOfList (delimit (encUnary n))))
    (Function.update (fun _ => 0) (tVInA kH kA) (2 * n + 1 : ℤ))
    (fun _ => 0) ⟨2 * n + 2, by rw [length_unaryPair]; omega⟩ [] (by simp) (by simp)
    (fun l => by by_cases hl : l = tVInA kH kA <;> simp [hl])
  rw [show 4 * n + 8 = (2 + 2 + (2 * n + 1)) + (2 * n + 3) by omega]
  exact runFrom_seq_halted h123 rfl h4 rfl rfl

private theorem runFrom_initMFrame (kH kA n blk : ℕ) :
    (copyMFrameTM.extendTapes (MultiTapeTM.tapeEmb (tNTape kH kA))).runFrom
      ({ state := some copyMFrameTM.q₀,
         inputPos := ⟨2 * n + 2, by rw [length_unaryPair]; omega⟩,
         workTapes := Function.update
           (Function.update (Function.update (fun _ _ => none) (tOrigin kH kA) originTape)
             (tVFlagA kH kA) virtualInFlag)
           (tVInA kH kA) (tapeOfList (delimit (encUnary n))),
         workTapePos := fun _ => 0, output := [] } :
        Cfg (statelessHandlerSimK kH kA) Bool Bool (unaryPair n blk)) (2 * blk + 1) =
      { state := none,
        inputPos := ⟨2 * n + 2 + blk, by rw [length_unaryPair]; omega⟩,
        workTapes := Function.update
          (Function.update
            (Function.update (Function.update (fun _ _ => none) (tOrigin kH kA) originTape)
              (tVFlagA kH kA) virtualInFlag)
            (tVInA kH kA) (tapeOfList (delimit (encUnary n))))
          (tNTape kH kA) (tapeOfList (delimit (encUnary blk))),
        workTapePos := Function.update (fun _ => 0) (tNTape kH kA) (2 * blk + 1 : ℤ),
        output := [] } := by
  refine runFrom_extend1_blank copyMFrameTM (tNTape kH kA) _ _ _ _ _ _ ?_
    (by simpa [show copyMFrameTM.q₀ = false from rfl] using runFrom_copyMFrameTM n blk [])
  have h1 : tNTape kH kA ≠ tVInA kH kA :=
    Fin.ne_of_val_ne (by dsimp only [tNTape, tVInA]; omega)
  have h2 : tNTape kH kA ≠ tVFlagA kH kA :=
    Fin.ne_of_val_ne (by dsimp only [tNTape, tVFlagA]; omega)
  have h3 : tNTape kH kA ≠ tOrigin kH kA :=
    Fin.ne_of_val_ne (by dsimp only [tNTape, tOrigin]; omega)
  simp [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]

private theorem runFrom_initSuffix_rewind (kH kA n blk : ℕ) :
    ((MultiTapeTM.rewindWork Bool none).extendTapes (MultiTapeTM.tapeEmb (tNTape kH kA))).runFrom
      ({ state := some (MultiTapeTM.rewindWork Bool none).q₀,
         inputPos := ⟨2 * n + 2 + blk, by rw [length_unaryPair]; omega⟩,
         workTapes := Function.update
           (Function.update
             (Function.update (Function.update (fun _ _ => none) (tOrigin kH kA) originTape)
               (tVFlagA kH kA) virtualInFlag)
             (tVInA kH kA) (tapeOfList (delimit (encUnary n))))
           (tNTape kH kA) (tapeOfList (delimit (encUnary blk))),
         workTapePos := Function.update (fun _ => 0) (tNTape kH kA) (2 * blk + 1 : ℤ),
         output := [] } : Cfg (statelessHandlerSimK kH kA) Bool _ (unaryPair n blk)) (2 * blk + 3) =
      { state := none, inputPos := ⟨2 * n + 2 + blk, by rw [length_unaryPair]; omega⟩,
        workTapes := Function.update
          (Function.update
            (Function.update (Function.update (fun _ _ => none) (tOrigin kH kA) originTape)
              (tVFlagA kH kA) virtualInFlag)
            (tVInA kH kA) (tapeOfList (delimit (encUnary n))))
          (tNTape kH kA) (tapeOfList (delimit (encUnary blk))),
        workTapePos := fun _ => 0, output := [] } :=
  runFrom_rewindWork_tape (tNTape kH kA) (delimit (encUnary blk)) (2 * blk + 1)
    (by simp [encUnary_apply, delimit_replicate_true]) _ _ (fun _ => 0)
    ⟨2 * n + 2 + blk, by rw [length_unaryPair]; omega⟩ [] (by simp) (by simp)
    (fun l => by by_cases hl : l = tNTape kH kA <;> simp [hl])

private theorem runFrom_initSuffix_rewindIn (kH kA n blk : ℕ) :
    ((MultiTapeTM.rewindInput Bool).extendTapes (noTapesEmb (statelessHandlerSimK kH kA))).runFrom
      ({ state := some (MultiTapeTM.rewindInput Bool).q₀,
         inputPos := ⟨2 * n + 2 + blk, by rw [length_unaryPair]; omega⟩,
         workTapes := Function.update
           (Function.update
             (Function.update (Function.update (fun _ _ => none) (tOrigin kH kA) originTape)
               (tVFlagA kH kA) virtualInFlag)
             (tVInA kH kA) (tapeOfList (delimit (encUnary n))))
           (tNTape kH kA) (tapeOfList (delimit (encUnary blk))),
         workTapePos := fun _ => 0, output := [] } :
        Cfg (statelessHandlerSimK kH kA) Bool _ (unaryPair n blk)) (2 * n + blk + 3) =
      { state := none, inputPos := 1,
        workTapes := Function.update
          (Function.update
            (Function.update (Function.update (fun _ _ => none) (tOrigin kH kA) originTape)
              (tVFlagA kH kA) virtualInFlag)
            (tVInA kH kA) (tapeOfList (delimit (encUnary n))))
          (tNTape kH kA) (tapeOfList (delimit (encUnary blk))),
        workTapePos := fun _ => 0, output := [] } := by
  refine runFrom_extend0 (MultiTapeTM.rewindInput Bool) _ _ (2 * n + blk + 3) ?_
    ⟨rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
  have hr := MultiTapeTM.runFrom_rewindInput (Symbol := Bool)
    (⟨2 * n + 2 + blk, by rw [length_unaryPair]; omega⟩ : Fin ((unaryPair n blk).length + 2))
    (fun j => ((MultiTapeTM.viewCfg (noTapesEmb (statelessHandlerSimK kH kA))
      ({ state := some (MultiTapeTM.rewindInput Bool).q₀,
         inputPos := ⟨2 * n + 2 + blk, by rw [length_unaryPair]; omega⟩,
         workTapes := Function.update
           (Function.update
             (Function.update (Function.update (fun _ _ => none) (tOrigin kH kA) originTape)
               (tVFlagA kH kA) virtualInFlag)
             (tVInA kH kA) (tapeOfList (delimit (encUnary n))))
           (tNTape kH kA) (tapeOfList (delimit (encUnary blk))),
         workTapePos := fun _ => 0, output := [] } :
        Cfg (statelessHandlerSimK kH kA) Bool _ (unaryPair n blk))).workTapes j))
    (fun _ => 0) []
  rw [show ((⟨2 * n + 2 + blk, by rw [length_unaryPair]; omega⟩ :
      Fin ((unaryPair n blk).length + 2)).val - 1 + 2) = 2 * n + blk + 3 by dsimp; omega] at hr
  simpa only [MultiTapeTM.viewCfg] using hr

private theorem runFrom_initSuffixTM (kH kA n blk : ℕ) :
    (initSuffixTM kH kA).runFrom
      ({ state := some (initSuffixTM kH kA).q₀,
         inputPos := ⟨2 * n + 2, by rw [length_unaryPair]; omega⟩,
         workTapes := Function.update
           (Function.update (Function.update (fun _ _ => none) (tOrigin kH kA) originTape)
             (tVFlagA kH kA) virtualInFlag)
           (tVInA kH kA) (tapeOfList (delimit (encUnary n))),
         workTapePos := fun _ => 0, output := [] } :
        Cfg (statelessHandlerSimK kH kA) Bool _ (unaryPair n blk)) (2 * n + 5 * blk + 7) =
      { state := none, inputPos := 1,
        workTapes := Function.update
          (Function.update
            (Function.update (Function.update (fun _ _ => none) (tOrigin kH kA) originTape)
              (tVFlagA kH kA) virtualInFlag)
            (tVInA kH kA) (tapeOfList (delimit (encUnary n))))
          (tNTape kH kA) (tapeOfList (delimit (encUnary blk))),
        workTapePos := fun _ => 0, output := [] } := by
  have h12 := runFrom_seq_halted (runFrom_initMFrame kH kA n blk) rfl
    (runFrom_initSuffix_rewind kH kA n blk) rfl rfl
  rw [show 2 * n + 5 * blk + 7 = ((2 * blk + 1) + (2 * blk + 3)) + (2 * n + blk + 3) by omega]
  exact runFrom_seq_halted h12 rfl (runFrom_initSuffix_rewindIn kH kA n blk) rfl rfl

private theorem runFrom_initSimTM (kH kA n blk : ℕ) :
    (initSimTM kH kA).runFrom (Cfg.init (initSimTM kH kA).q₀ (unaryPair n blk))
      (6 * n + 5 * blk + 15) =
      { state := none, inputPos := 1,
        workTapes := Function.update
          (Function.update
            (Function.update (Function.update (fun _ _ => none) (tOrigin kH kA) originTape)
              (tVFlagA kH kA) virtualInFlag)
            (tVInA kH kA) (tapeOfList (delimit (encUnary n))))
          (tNTape kH kA) (tapeOfList (delimit (encUnary blk))),
        workTapePos := fun _ => 0, output := [] } := by
  rw [show 6 * n + 5 * blk + 15 = (4 * n + 8) + (2 * n + 5 * blk + 7) by omega]
  exact runFrom_seq_halted (runFrom_initPrefixTM kH kA n blk) rfl
    (runFrom_initSuffixTM kH kA n blk) rfl rfl

end SimLayout

section QueryCounting

open Cslib.Probability

/-- Stateful oracle wrapper incrementing a natural-number counter on every query. -/
@[expose] noncomputable def countingOracle {OracleState : Type}
    (oracle : Unit × List Bool → StateT OracleState PMF (List Bool)) :
    Unit × List Bool → StateT (OracleState × ℕ) PMF (List Bool) :=
  fun req (s, c) => (oracle req s).map fun (ans, s') => (ans, (s', c + 1))

private theorem runWith_countingOracle_shift {α OracleState : Type}
    (oracle : Unit × List Bool → StateT OracleState PMF (List Bool))
    (prog : WordOracleComp Unit α) (s : OracleState) (c : ℕ) :
    (ProbOracleComp.runWith (countingOracle oracle) prog (s, 0)).map
        (fun (a, (s', d)) => (a, (s', c + d))) =
      ProbOracleComp.runWith (countingOracle oracle) prog (s, c) := by
  apply ProbOracleComp.runWith_map_state (countingOracle oracle) (countingOracle oracle)
    (fun (s', d) => (s', c + d))
  intro req (s', d)
  simp only [countingOracle, PMF.map_comp, Function.comp_def, Nat.add_assoc]

private theorem mem_support_countingOracle_shift {α OracleState : Type}
    (oracle : Unit × List Bool → StateT OracleState PMF (List Bool))
    (prog : WordOracleComp Unit α) (s s' : OracleState) (c k : ℕ) (a : α) :
    (a, (s', k)) ∈ (ProbOracleComp.runWith (countingOracle oracle) prog (s, c)).support ↔
      ∃ d, k = c + d ∧
        (a, (s', d)) ∈ (ProbOracleComp.runWith (countingOracle oracle) prog (s, 0)).support := by
  rw [← runWith_countingOracle_shift oracle prog s c, PMF.mem_support_map_iff]
  constructor
  · rintro ⟨⟨a', s₁, d⟩, hd, heq⟩
    cases heq
    exact ⟨d, rfl, hd⟩
  · rintro ⟨d, rfl, hd⟩
    exact ⟨(a, (s', d)), hd, rfl⟩

/-- Every query-bounded word program executes at most `q` queries under `countingOracle`. -/
theorem mem_support_countingOracle_le {α OracleState : Type}
    (oracle : Unit × List Bool → StateT OracleState PMF (List Bool))
    {prog : WordOracleComp Unit α} {q : ℕ} (hq : prog.IsQueryBounded q)
    {s s' : OracleState} {a : α} {k : ℕ}
    (hk : (a, (s', k)) ∈ (ProbOracleComp.runWith (countingOracle oracle) prog (s, 0)).support) :
    k ≤ q := by
  induction hq generalizing s s' k with
  | pure b n =>
    rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hk
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj hk
    exact Nat.zero_le n
  | liftBind u cont n _ ih =>
    change (a, (s', k)) ∈ (ProbOracleComp.runWith (countingOracle oracle)
      (OracleComp.query u >>= cont) (s, 0)).support at hk
    rcases u with coin | req
    · rw [← ProbOracleComp.sample_unifFin coin, ProbOracleComp.runWith_sample_bind,
        PMF.mem_support_bind_iff] at hk
      rcases hk with ⟨x, _, hcont⟩
      simpa only [Sum.elim_inl, add_zero] using ih x hcont
    · change (a, (s', k)) ∈ (ProbOracleComp.runWith (countingOracle oracle)
        (ProbOracleComp.query req >>= cont) (s, 0)).support at hk
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        PMF.mem_support_bind_iff] at hk
      rcases hk with ⟨⟨ans, s₁, c₁⟩, hu, hcont⟩
      rw [countingOracle, PMF.mem_support_map_iff] at hu
      obtain ⟨⟨ans', s₁'⟩, _, heq⟩ := hu
      cases heq
      obtain ⟨d, rfl, hd⟩ := (mem_support_countingOracle_shift oracle (cont ans) s₁ s' 1 k a).mp
        hcont
      have hdn := ih ans hd
      simp only [Sum.elim_inr]
      omega

end QueryCounting

section QueryPhase

open _root_.Turing Cslib.Probability Cslib.Encoding

private def qReply (kH : ℕ) : Fin (kH + 7) := ⟨kH, by omega⟩
private def qVInH (kH : ℕ) : Fin (kH + 7) := ⟨kH + 1, by omega⟩
private def qATape (kH : ℕ) : Fin (kH + 7) := ⟨kH + 3, by omega⟩
private def qOrigin (kH : ℕ) : Fin (kH + 7) := ⟨kH + 4, by omega⟩
private def qQBuf (kH : ℕ) : Fin (kH + 7) := ⟨kH + 5, by omega⟩
private def qNTape (kH : ℕ) : Fin (kH + 7) := ⟨kH + 6, by omega⟩

private def embMHInQH (kH : ℕ) : Fin (kH + 3) ↪ Fin (kH + 7) where
  toFun j := ⟨j.val, by omega⟩
  inj' _ _ h := Fin.ext (Fin.mk.inj h)

private theorem qATape_ne_qOrigin (kH : ℕ) : qATape kH ≠ qOrigin kH :=
  Fin.ne_of_val_ne (by dsimp only [qATape, qOrigin]; omega)

private theorem qNTape_ne_qVInH (kH : ℕ) : qNTape kH ≠ qVInH kH :=
  Fin.ne_of_val_ne (by dsimp only [qNTape, qVInH]; omega)

private theorem qQBuf_ne_qVInH (kH : ℕ) : qQBuf kH ≠ qVInH kH :=
  Fin.ne_of_val_ne (by dsimp only [qQBuf, qVInH]; omega)

private theorem qReply_ne_qATape (kH : ℕ) : qReply kH ≠ qATape kH :=
  Fin.ne_of_val_ne (by dsimp only [qReply, qATape]; omega)

private theorem qReply_ne_qOrigin (kH : ℕ) : qReply kH ≠ qOrigin kH :=
  Fin.ne_of_val_ne (by dsimp only [qReply, qOrigin]; omega)

private def qpWork (kH blk : ℕ) (aTape qBuf vInH reply : ℤ → Option Bool) :
    Fin (kH + 7) → ℤ → Option Bool := fun j =>
  if j.val = kH then reply
  else if j.val = kH + 1 then vInH
  else if j.val = kH + 3 then aTape
  else if j.val = kH + 4 then originTape
  else if j.val = kH + 5 then qBuf
  else if j.val = kH + 6 then tapeOfList (delimit (encUnary blk))
  else fun _ => none

private def qpPos (kH : ℕ) (aPos qBufPos vInPos nPos : ℤ) : Fin (kH + 7) → ℤ := fun j =>
  if j.val = kH + 3 then aPos
  else if j.val = kH + 4 then aPos
  else if j.val = kH + 5 then qBufPos
  else if j.val = kH + 1 then vInPos
  else if j.val = kH + 6 then nPos
  else 0

private theorem qpWork_qReply (kH blk : ℕ) (a q v r : ℤ → Option Bool) :
    qpWork kH blk a q v r (qReply kH) = r := by
  simp [qpWork, qReply]

private theorem qpWork_qVInH (kH blk : ℕ) (a q v r : ℤ → Option Bool) :
    qpWork kH blk a q v r (qVInH kH) = v := by
  simp [qpWork, qVInH]

private theorem qpWork_qATape (kH blk : ℕ) (a q v r : ℤ → Option Bool) :
    qpWork kH blk a q v r (qATape kH) = a := by
  simp [qpWork, qATape]

private theorem qpWork_qOrigin (kH blk : ℕ) (a q v r : ℤ → Option Bool) :
    qpWork kH blk a q v r (qOrigin kH) = originTape := by
  simp [qpWork, qOrigin]

private theorem qpWork_qQBuf (kH blk : ℕ) (a q v r : ℤ → Option Bool) :
    qpWork kH blk a q v r (qQBuf kH) = q := by
  simp [qpWork, qQBuf]

private theorem qpWork_qNTape (kH blk : ℕ) (a q v r : ℤ → Option Bool) :
    qpWork kH blk a q v r (qNTape kH) = tapeOfList (delimit (encUnary blk)) := by
  simp [qpWork, qNTape]

private theorem qpWork_congr_tape (kH blk : ℕ) (a₁ a₂ q₁ q₂ v₁ v₂ r₁ r₂ : ℤ → Option Bool)
    (l : Fin (kH + 7))
    (ha : l = qATape kH → a₁ = a₂) (hq : l = qQBuf kH → q₁ = q₂)
    (hv : l = qVInH kH → v₁ = v₂) (hr : l = qReply kH → r₁ = r₂) :
    qpWork kH blk a₁ q₁ v₁ r₁ l = qpWork kH blk a₂ q₂ v₂ r₂ l := by
  simp only [qpWork]
  split_ifs with h0 h1 h3 h4 h5 h6
  · exact hr (Fin.ext (by dsimp only [qReply]; exact h0))
  · exact hv (Fin.ext (by dsimp only [qVInH]; exact h1))
  · exact ha (Fin.ext (by dsimp only [qATape]; exact h3))
  · rfl
  · exact hq (Fin.ext (by dsimp only [qQBuf]; exact h5))
  · rfl
  · rfl

private theorem qpPos_congr (kH : ℕ) (a₁ a₂ q₁ q₂ v₁ v₂ n₁ n₂ : ℤ) (l : Fin (kH + 7))
    (ha : l = qATape kH ∨ l = qOrigin kH → a₁ = a₂) (hq : l = qQBuf kH → q₁ = q₂)
    (hv : l = qVInH kH → v₁ = v₂) (hn : l = qNTape kH → n₁ = n₂) :
    qpPos kH a₁ q₁ v₁ n₁ l = qpPos kH a₂ q₂ v₂ n₂ l := by
  simp only [qpPos]
  split_ifs with h3 h4 h5 h1 h6
  · exact ha (Or.inl (Fin.ext (by dsimp only [qATape]; exact h3)))
  · exact ha (Or.inr (Fin.ext (by dsimp only [qOrigin]; exact h4)))
  · exact hq (Fin.ext (by dsimp only [qQBuf]; exact h5))
  · exact hv (Fin.ext (by dsimp only [qVInH]; exact h1))
  · exact hn (Fin.ext (by dsimp only [qNTape]; exact h6))
  · rfl

private theorem qpPos_qATape (kH : ℕ) (a q v n : ℤ) : qpPos kH a q v n (qATape kH) = a := by
  simp [qpPos, qATape]

private theorem qpPos_qOrigin (kH : ℕ) (a q v n : ℤ) : qpPos kH a q v n (qOrigin kH) = a := by
  simp [qpPos, qOrigin]

private theorem qpPos_qQBuf (kH : ℕ) (a q v n : ℤ) : qpPos kH a q v n (qQBuf kH) = q := by
  simp [qpPos, qQBuf]

private theorem qpPos_qVInH (kH : ℕ) (a q v n : ℤ) : qpPos kH a q v n (qVInH kH) = v := by
  simp [qpPos, qVInH]

private theorem qpPos_qNTape (kH : ℕ) (a q v n : ℤ) : qpPos kH a q v n (qNTape kH) = n := by
  simp [qpPos, qNTape]

private theorem qpPos_zero (kH : ℕ) : qpPos kH 0 0 0 0 = fun _ => 0 := by
  funext j; simp [qpPos]

private theorem pairEmb_zero {k : ℕ} (a b : Fin k) (hab : a ≠ b) : pairEmb a b hab 0 = a := rfl
private theorem pairEmb_one {k : ℕ} (a b : Fin k) (hab : a ≠ b) : pairEmb a b hab 1 = b := rfl
private theorem tripleEmb_zero {k : ℕ} (a b c : Fin k) (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) :
    tripleEmb a b c h1 h2 h3 0 = a := rfl
private theorem tripleEmb_one {k : ℕ} (a b c : Fin k) (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) :
    tripleEmb a b c h1 h2 h3 1 = b := rfl
private theorem tripleEmb_two {k : ℕ} (a b c : Fin k) (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) :
    tripleEmb a b c h1 h2 h3 2 = c := rfl

private noncomputable def qpCleanPrepA (kH : ℕ) :=
  (((MultiTapeTM.clearWork Bool).extendTapes (MultiTapeTM.tapeEmb (qATape kH))).seq
    ((MultiTapeTM.rewindWork Bool none).extendTapes (MultiTapeTM.tapeEmb (qQBuf kH)))).seq
    ((copyForwardTM.extendTapes (pairEmb (qNTape kH) (qVInH kH) (qNTape_ne_qVInH kH))).seq
      ((MultiTapeTM.rewindWork Bool none).extendTapes (MultiTapeTM.tapeEmb (qNTape kH))))

private noncomputable def qpCleanPrepB (kH : ℕ) :=
  ((copyForwardTM.extendTapes (pairEmb (qQBuf kH) (qVInH kH) (qQBuf_ne_qVInH kH))).seq
    ((MultiTapeTM.rewindWork Bool none).extendTapes (MultiTapeTM.tapeEmb (qQBuf kH)))).seq
    (((MultiTapeTM.clearWork Bool).extendTapes (MultiTapeTM.tapeEmb (qQBuf kH))).seq
      ((MultiTapeTM.rewindWork Bool none).extendTapes (MultiTapeTM.tapeEmb (qVInH kH))))

private noncomputable def qpRestTM (kH : ℕ) := (qpCleanPrepA kH).seq (qpCleanPrepB kH)

private noncomputable def qpPrefixTM (kH : ℕ) :=
  (rewindOriginDirTM.extendTapes
    (pairEmb (qATape kH) (qOrigin kH) (qATape_ne_qOrigin kH))).seq (qpRestTM kH)

private noncomputable def qpSuffixTM (kH : ℕ) :=
  (copyErasePairTM.extendTapes
    (tripleEmb (qReply kH) (qATape kH) (qOrigin kH)
      (qReply_ne_qATape kH) (qReply_ne_qOrigin kH) (qATape_ne_qOrigin kH))).seq
    ((MultiTapeTM.clearWork Bool).extendTapes (MultiTapeTM.tapeEmb (qVInH kH)))

private noncomputable def statelessHandlerQueryPhase {kH : ℕ} {StateH : Type}
    (MH : MultiTapePTM kH Bool StateH Unit) :=
  (MultiTapePTM.ofDeterministic (qpPrefixTM kH)).seq
    (((MH.onWords true).extendTapes (embMHInQH kH)).seq
      (MultiTapePTM.ofDeterministic (qpSuffixTM kH)))

private def qpPrefixTime (blk : ℕ) (aPos : ℤ) (ans qBuf : List Bool) : ℕ :=
  aPos.natAbs + 3 * ans.length + 7 * qBuf.length + 6 * blk + 20

private def qpSuffixTime (blk : ℕ) (qBuf reply : List Bool) : ℕ :=
  2 * reply.length + 3 * qBuf.length + 6 * blk + 8

/-- Step bound for one embedded handler query cycle given handler tidy clock `tH`,
target query-length bound `tA`, and auxiliary parameter `blk`. -/
@[expose] def statelessHandlerQueryPhaseBound (tH tA blk : ℕ) : ℕ :=
  7 * tH + 11 * tA + 12 * blk + 34

private theorem runFrom_qpA1 (kH blk : ℕ) (input ans qBuf out : List Bool) :
    ((MultiTapeTM.clearWork Bool).extendTapes (MultiTapeTM.tapeEmb (qATape kH))).runFrom
      ({ state := some (MultiTapeTM.clearWork Bool).q₀, inputPos := 1,
         workTapes := qpWork kH blk (tapeOfList ans) (tapeOfList qBuf)
           (fun _ => none) (fun _ => none),
         workTapePos := qpPos kH 0 qBuf.length 0 0, output := out } :
        Cfg (kH + 7) Bool _ input) (3 * (ans.length + 1)) =
      { state := none, inputPos := 1,
        workTapes := qpWork kH blk (fun _ => none) (tapeOfList qBuf)
          (fun _ => none) (fun _ => none),
        workTapePos := qpPos kH 0 qBuf.length 0 0, output := out } := by
  have hr := runFrom_clearWork_tape (input := input) (qATape kH) ans
    (qpWork kH blk (tapeOfList ans) (tapeOfList qBuf) (fun _ => none) (fun _ => none))
    (qpPos kH 0 qBuf.length 0 0) out (qpWork_qATape _ _ _ _ _ _) (qpPos_qATape _ _ _ _ _)
  convert hr using 2
  funext l; by_cases hl : l = qATape kH
  · subst hl; simp [qpWork_qATape]
  · rw [Function.update_of_ne hl]
    exact (qpWork_congr_tape _ _ _ _ _ _ _ _ _ _ l (fun h => (hl h).elim)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)).symm

private theorem runFrom_qpA2 (kH blk : ℕ) (input qBuf out : List Bool) :
    ((MultiTapeTM.rewindWork Bool none).extendTapes (MultiTapeTM.tapeEmb (qQBuf kH))).runFrom
      ({ state := some (MultiTapeTM.rewindWork Bool none).q₀, inputPos := 1,
         workTapes := qpWork kH blk (fun _ => none) (tapeOfList qBuf)
           (fun _ => none) (fun _ => none),
         workTapePos := qpPos kH 0 qBuf.length 0 0, output := out } :
        Cfg (kH + 7) Bool _ input) (qBuf.length + 2) =
      { state := none, inputPos := 1,
        workTapes := qpWork kH blk (fun _ => none) (tapeOfList qBuf)
          (fun _ => none) (fun _ => none),
        workTapePos := fun _ => 0, output := out } :=
  runFrom_rewindWork_tape (qQBuf kH) qBuf qBuf.length le_rfl _ _ (fun _ => 0) 1 out
    (qpWork_qQBuf _ _ _ _ _ _) (qpPos_qQBuf _ _ _ _ _)
    (fun l => by simp only [qpPos, qQBuf, Fin.ext_iff]; split_ifs <;> omega)

private theorem runFrom_qpA3 (kH blk : ℕ) (input qBuf out : List Bool) :
    (copyForwardTM.extendTapes (pairEmb (qNTape kH) (qVInH kH) (qNTape_ne_qVInH kH))).runFrom
      ({ state := some copyForwardTM.q₀, inputPos := 1,
         workTapes := qpWork kH blk (fun _ => none) (tapeOfList qBuf)
           (fun _ => none) (fun _ => none),
         workTapePos := fun _ => 0, output := out } :
        Cfg (kH + 7) Bool _ input) (2 * blk + 2) =
      { state := none, inputPos := 1,
        workTapes := qpWork kH blk (fun _ => none) (tapeOfList qBuf)
          (tapeOfList (delimit (encUnary blk))) (fun _ => none),
        workTapePos := qpPos kH 0 0 (2 * blk + 1 : ℤ) (2 * blk + 1 : ℤ), output := out } := by
  refine runFrom_extend_emb copyForwardTM (pairEmb (qNTape kH) (qVInH kH) (qNTape_ne_qVInH kH))
    _ _ (2 * blk + 2) ?_ (fun l hl => ⟨qpWork_congr_tape _ _ _ _ _ _ _ _ _ _ l
      (fun _ => rfl) (fun _ => rfl) (fun h => ((hl 1) h.symm).elim) (fun _ => rfl),
      Eq.trans (qpPos_congr _ _ _ _ _ _ _ _ _ l (fun _ => rfl) (fun _ => rfl)
        (fun h => ((hl 1) h.symm).elim) (fun h => ((hl 0) h.symm).elim))
        (congrFun (qpPos_zero kH) l)⟩)
  have hlen : (delimit (encUnary blk)).length = 2 * blk + 1 := by
    simp [encUnary_apply, delimit_replicate_true]
  have hr := runFrom_copyForwardTM (input := input) 1 (delimit (encUnary blk)) [] out
  rw [hlen, List.nil_append] at hr
  refine (congrArg (fun c => copyForwardTM.runFrom c _) ?_).trans (hr.trans ?_.symm)
  · refine Cfg.ext rfl rfl (funext fun j => ?_) (funext fun j => ?_) rfl
    · fin_cases j
      · simp [MultiTapeTM.viewCfg, pairEmb_zero, qpWork_qNTape]
      · simp [MultiTapeTM.viewCfg, pairEmb_one, qpWork_qVInH, tapeOfList_nil]
    · fin_cases j <;> simp [MultiTapeTM.viewCfg]
  · refine Cfg.ext rfl rfl (funext fun j => ?_) (funext fun j => ?_) rfl
    · fin_cases j
      · simp [MultiTapeTM.viewCfg, pairEmb_zero, qpWork_qNTape]
      · simp [MultiTapeTM.viewCfg, pairEmb_one, qpWork_qVInH]
    · fin_cases j
      · simp [MultiTapeTM.viewCfg, pairEmb_zero, qpPos_qNTape]
      · simp [MultiTapeTM.viewCfg, pairEmb_one, qpPos_qVInH]

private theorem runFrom_qpA4 (kH blk : ℕ) (input qBuf out : List Bool) :
    ((MultiTapeTM.rewindWork Bool none).extendTapes (MultiTapeTM.tapeEmb (qNTape kH))).runFrom
      ({ state := some (MultiTapeTM.rewindWork Bool none).q₀, inputPos := 1,
         workTapes := qpWork kH blk (fun _ => none) (tapeOfList qBuf)
           (tapeOfList (delimit (encUnary blk))) (fun _ => none),
         workTapePos := qpPos kH 0 0 (2 * blk + 1 : ℤ) (2 * blk + 1 : ℤ), output := out } :
        Cfg (kH + 7) Bool _ input) (2 * blk + 3) =
      { state := none, inputPos := 1,
        workTapes := qpWork kH blk (fun _ => none) (tapeOfList qBuf)
          (tapeOfList (delimit (encUnary blk))) (fun _ => none),
        workTapePos := qpPos kH 0 0 (2 * blk + 1 : ℤ) 0, output := out } :=
  runFrom_rewindWork_tape (qNTape kH) (delimit (encUnary blk)) (2 * blk + 1)
    (by simp [encUnary_apply, delimit_replicate_true]) _ _ _ 1 out
    (qpWork_qNTape _ _ _ _ _ _) (qpPos_qNTape _ _ _ _ _)
    (fun l => by simp only [qpPos, qNTape, Fin.ext_iff]; split_ifs <;> omega)

private theorem runFrom_qpCleanPrepA (kH blk : ℕ) (input ans qBuf out : List Bool) :
    (qpCleanPrepA kH).runFrom
      ({ state := some (qpCleanPrepA kH).q₀, inputPos := 1,
         workTapes := qpWork kH blk (tapeOfList ans) (tapeOfList qBuf)
           (fun _ => none) (fun _ => none),
         workTapePos := qpPos kH 0 qBuf.length 0 0, output := out } :
        Cfg (kH + 7) Bool _ input) (3 * ans.length + qBuf.length + 4 * blk + 10) =
      { state := none, inputPos := 1,
        workTapes := qpWork kH blk (fun _ => none) (tapeOfList qBuf)
          (tapeOfList (delimit (encUnary blk))) (fun _ => none),
        workTapePos := qpPos kH 0 0 (2 * blk + 1 : ℤ) 0, output := out } := by
  have h12 := runFrom_seq_halted (runFrom_qpA1 kH blk input ans qBuf out) rfl
    (runFrom_qpA2 kH blk input qBuf out) rfl rfl
  have h34 := runFrom_seq_halted (runFrom_qpA3 kH blk input qBuf out) rfl
    (runFrom_qpA4 kH blk input qBuf out) rfl rfl
  rw [show 3 * ans.length + qBuf.length + 4 * blk + 10 =
    (3 * (ans.length + 1) + (qBuf.length + 2)) + ((2 * blk + 2) + (2 * blk + 3)) by omega]
  exact runFrom_seq_halted h12 rfl h34 rfl rfl

private theorem runFrom_extend_pairEmb {k : ℕ} {State : Type} {input : List Bool}
    (tm : MultiTapeTM 2 Bool State) (a b : Fin k) (hab : a ≠ b)
    (st : Option State) (ip : Fin (input.length + 2))
    (wt₀ wt₁ wt₀' wt₁' : ℤ → Option Bool) (wp₀ wp₁ wp₀' wp₁' : ℤ) (out : List Bool) (steps : ℕ)
    (wt wt' : Fin k → ℤ → Option Bool) (wp wp' : Fin k → ℤ)
    (hwa : wt a = wt₀) (hwb : wt b = wt₁) (hpa : wp a = wp₀) (hpb : wp b = wp₁)
    (hwa' : wt' a = wt₀') (hwb' : wt' b = wt₁') (hpa' : wp' a = wp₀') (hpb' : wp' b = wp₁')
    (hrest : ∀ l, (∀ j, pairEmb a b hab j ≠ l) → wt' l = wt l ∧ wp' l = wp l)
    (hsub : tm.runFrom ⟨st, ip, ![wt₀, wt₁], ![wp₀, wp₁], out⟩ steps =
      ⟨none, ip, ![wt₀', wt₁'], ![wp₀', wp₁'], out⟩) :
    (tm.extendTapes (pairEmb a b hab)).runFrom ⟨st, ip, wt, wp, out⟩ steps =
      ⟨none, ip, wt', wp', out⟩ := by
  refine runFrom_extend_emb tm (pairEmb a b hab) _ _ steps ?_ hrest
  refine (congrArg (fun c => tm.runFrom c steps) ?_).trans (hsub.trans ?_.symm)
  · refine Cfg.ext rfl rfl (funext fun j => ?_) (funext fun j => ?_) rfl
    · fin_cases j <;> simp [MultiTapeTM.viewCfg, pairEmb_zero, pairEmb_one, hwa, hwb]
    · fin_cases j <;> simp [MultiTapeTM.viewCfg, pairEmb_zero, pairEmb_one, hpa, hpb]
  · refine Cfg.ext rfl rfl (funext fun j => ?_) (funext fun j => ?_) rfl
    · fin_cases j <;> simp [MultiTapeTM.viewCfg, pairEmb_zero, pairEmb_one, hwa', hwb']
    · fin_cases j <;> simp [MultiTapeTM.viewCfg, pairEmb_zero, pairEmb_one, hpa', hpb']

private theorem runFrom_qpB1 (kH blk : ℕ) (input qBuf out : List Bool) :
    (copyForwardTM.extendTapes (pairEmb (qQBuf kH) (qVInH kH) (qQBuf_ne_qVInH kH))).runFrom
      ({ state := some copyForwardTM.q₀, inputPos := 1,
         workTapes := qpWork kH blk (fun _ => none) (tapeOfList qBuf)
           (tapeOfList (delimit (encUnary blk))) (fun _ => none),
         workTapePos := qpPos kH 0 0 (2 * blk + 1 : ℤ) 0, output := out } :
        Cfg (kH + 7) Bool _ input) (qBuf.length + 1) =
      { state := none, inputPos := 1,
        workTapes := qpWork kH blk (fun _ => none) (tapeOfList qBuf)
          (tapeOfList (delimit (encUnary blk) ++ qBuf)) (fun _ => none),
        workTapePos := qpPos kH 0 qBuf.length (2 * blk + 1 + qBuf.length : ℤ) 0,
        output := out } := by
  have hlen : (delimit (encUnary blk)).length = 2 * blk + 1 := by
    simp [encUnary_apply, delimit_replicate_true]
  exact runFrom_extend_pairEmb copyForwardTM (qQBuf kH) (qVInH kH) (qQBuf_ne_qVInH kH)
    (some copyForwardTM.q₀) 1 _ _ _ _ 0 (2 * blk + 1) qBuf.length (2 * blk + 1 + qBuf.length) out
    (qBuf.length + 1) _ _ _ _ (qpWork_qQBuf _ _ _ _ _ _) (qpWork_qVInH _ _ _ _ _ _)
    (qpPos_qQBuf _ _ _ _ _) (qpPos_qVInH _ _ _ _ _) (qpWork_qQBuf _ _ _ _ _ _)
    (qpWork_qVInH _ _ _ _ _ _) (qpPos_qQBuf _ _ _ _ _) (qpPos_qVInH _ _ _ _ _)
    (fun l hl => ⟨qpWork_congr_tape _ _ _ _ _ _ _ _ _ _ l
      (fun _ => rfl) (fun _ => rfl) (fun h => ((hl 1) h.symm).elim) (fun _ => rfl),
      qpPos_congr _ _ _ _ _ _ _ _ _ l (fun _ => rfl) (fun h => ((hl 0) h.symm).elim)
        (fun h => ((hl 1) h.symm).elim) (fun _ => rfl)⟩)
    (by
      simpa [hlen] using runFrom_copyForwardTM (input := input) 1 qBuf (delimit (encUnary blk)) out)

private theorem runFrom_qpB2 (kH blk : ℕ) (input qBuf out : List Bool) :
    ((MultiTapeTM.rewindWork Bool none).extendTapes (MultiTapeTM.tapeEmb (qQBuf kH))).runFrom
      ({ state := some (MultiTapeTM.rewindWork Bool none).q₀, inputPos := 1,
         workTapes := qpWork kH blk (fun _ => none) (tapeOfList qBuf)
           (tapeOfList (delimit (encUnary blk) ++ qBuf)) (fun _ => none),
         workTapePos := qpPos kH 0 qBuf.length (2 * blk + 1 + qBuf.length : ℤ) 0,
         output := out } : Cfg (kH + 7) Bool _ input) (qBuf.length + 2) =
      { state := none, inputPos := 1,
        workTapes := qpWork kH blk (fun _ => none) (tapeOfList qBuf)
          (tapeOfList (delimit (encUnary blk) ++ qBuf)) (fun _ => none),
        workTapePos := qpPos kH 0 0 (2 * blk + 1 + qBuf.length : ℤ) 0, output := out } :=
  runFrom_rewindWork_tape (qQBuf kH) qBuf qBuf.length le_rfl _ _ _ 1 out
    (qpWork_qQBuf _ _ _ _ _ _) (qpPos_qQBuf _ _ _ _ _)
    (fun l => by simp only [qpPos, qQBuf, Fin.ext_iff]; split_ifs <;> omega)

private theorem runFrom_qpB3 (kH blk : ℕ) (input qBuf out : List Bool) :
    ((MultiTapeTM.clearWork Bool).extendTapes (MultiTapeTM.tapeEmb (qQBuf kH))).runFrom
      ({ state := some (MultiTapeTM.clearWork Bool).q₀, inputPos := 1,
         workTapes := qpWork kH blk (fun _ => none) (tapeOfList qBuf)
           (tapeOfList (delimit (encUnary blk) ++ qBuf)) (fun _ => none),
         workTapePos := qpPos kH 0 0 (2 * blk + 1 + qBuf.length : ℤ) 0, output := out } :
        Cfg (kH + 7) Bool _ input) (3 * (qBuf.length + 1)) =
      { state := none, inputPos := 1,
        workTapes := qpWork kH blk (fun _ => none) (fun _ => none)
          (tapeOfList (delimit (encUnary blk) ++ qBuf)) (fun _ => none),
        workTapePos := qpPos kH 0 0 (2 * blk + 1 + qBuf.length : ℤ) 0, output := out } := by
  have hr := runFrom_clearWork_tape (input := input) (qQBuf kH) qBuf
    (qpWork kH blk (fun _ => none) (tapeOfList qBuf)
      (tapeOfList (delimit (encUnary blk) ++ qBuf)) (fun _ => none))
    (qpPos kH 0 0 (2 * blk + 1 + qBuf.length : ℤ) 0) out
    (qpWork_qQBuf _ _ _ _ _ _) (qpPos_qQBuf _ _ _ _ _)
  convert hr using 2
  funext l; by_cases hl : l = qQBuf kH
  · subst hl; simp [qpWork_qQBuf]
  · rw [Function.update_of_ne hl]
    exact (qpWork_congr_tape _ _ _ _ _ _ _ _ _ _ l (fun _ => rfl)
      (fun h => (hl h).elim) (fun _ => rfl) (fun _ => rfl)).symm

private theorem runFrom_qpB4 (kH blk : ℕ) (input qBuf out : List Bool) :
    ((MultiTapeTM.rewindWork Bool none).extendTapes (MultiTapeTM.tapeEmb (qVInH kH))).runFrom
      ({ state := some (MultiTapeTM.rewindWork Bool none).q₀, inputPos := 1,
         workTapes := qpWork kH blk (fun _ => none) (fun _ => none)
           (tapeOfList (delimit (encUnary blk) ++ qBuf)) (fun _ => none),
         workTapePos := qpPos kH 0 0 (2 * blk + 1 + qBuf.length : ℤ) 0, output := out } :
        Cfg (kH + 7) Bool _ input) (2 * blk + qBuf.length + 3) =
      { state := none, inputPos := 1,
        workTapes := qpWork kH blk (fun _ => none) (fun _ => none)
          (tapeOfList (delimit (encUnary blk) ++ qBuf)) (fun _ => none),
        workTapePos := fun _ => 0, output := out } := by
  have hlen : (delimit (encUnary blk) ++ qBuf).length = 2 * blk + 1 + qBuf.length := by
    simp [encUnary_apply, delimit_replicate_true]; omega
  rw [show 2 * blk + qBuf.length + 3 = (2 * blk + 1 + qBuf.length) + 2 by omega]
  exact runFrom_rewindWork_tape (qVInH kH) (delimit (encUnary blk) ++ qBuf)
    (2 * blk + 1 + qBuf.length) (by rw [hlen]) _ _ (fun _ => 0) 1 out
    (qpWork_qVInH _ _ _ _ _ _) (qpPos_qVInH _ _ _ _ _)
    (fun l => by simp only [qpPos, qVInH, Fin.ext_iff]; split_ifs <;> omega)

private theorem runFrom_qpCleanPrepB (kH blk : ℕ) (input qBuf out : List Bool) :
    (qpCleanPrepB kH).runFrom
      ({ state := some (qpCleanPrepB kH).q₀, inputPos := 1,
         workTapes := qpWork kH blk (fun _ => none) (tapeOfList qBuf)
           (tapeOfList (delimit (encUnary blk))) (fun _ => none),
         workTapePos := qpPos kH 0 0 (2 * blk + 1 : ℤ) 0, output := out } :
        Cfg (kH + 7) Bool _ input) (6 * qBuf.length + 2 * blk + 9) =
      { state := none, inputPos := 1,
        workTapes := qpWork kH blk (fun _ => none) (fun _ => none)
          (tapeOfList (delimit (encUnary blk) ++ qBuf)) (fun _ => none),
        workTapePos := fun _ => 0, output := out } := by
  have h12 := runFrom_seq_halted (runFrom_qpB1 kH blk input qBuf out) rfl
    (runFrom_qpB2 kH blk input qBuf out) rfl rfl
  have h34 := runFrom_seq_halted (runFrom_qpB3 kH blk input qBuf out) rfl
    (runFrom_qpB4 kH blk input qBuf out) rfl rfl
  rw [show 6 * qBuf.length + 2 * blk + 9 =
    ((qBuf.length + 1) + (qBuf.length + 2)) +
      (3 * (qBuf.length + 1) + (2 * blk + qBuf.length + 3)) by omega]
  exact runFrom_seq_halted h12 rfl h34 rfl rfl

private theorem runFrom_qpRewOrigin_step {input : List Bool} (ip : Fin (input.length + 2))
    (ans out : List Bool) (aPos : ℤ) (side : Bool)
    (hside : if side then 0 ≤ aPos else aPos ≤ -1) :
    rewindOriginDirTM.runFrom
      ⟨some side, ip, ![tapeOfList ans, originTape], ![aPos, aPos], out⟩ (aPos.natAbs + 1) =
      ⟨none, ip, ![tapeOfList ans, originTape], ![0, 0], out⟩ := by
  cases side
  · simp only [Bool.false_eq_true, ↓reduceIte] at hside
    obtain ⟨d, hd⟩ := Int.eq_negSucc_of_lt_zero (by omega : aPos < 0)
    rw [show aPos.natAbs + 1 = d + 2 by omega, hd]
    simpa [Int.negSucc_eq] using runFrom_rewindOriginDirTM_neg ip ans d out
  · simp only [↓reduceIte] at hside
    have hnat : (aPos.natAbs : ℤ) = aPos := Int.natAbs_of_nonneg hside
    simpa [hnat] using runFrom_rewindOriginDirTM_pos ip ans aPos.natAbs out

private theorem runFrom_qpRewOrigin (kH blk : ℕ) (input ans qBuf out : List Bool)
    (aPos : ℤ) (side : Bool) (hside : if side then 0 ≤ aPos else aPos ≤ -1) :
    (rewindOriginDirTM.extendTapes
      (pairEmb (qATape kH) (qOrigin kH) (qATape_ne_qOrigin kH))).runFrom
      ({ state := some side, inputPos := 1,
         workTapes := qpWork kH blk (tapeOfList ans) (tapeOfList qBuf)
           (fun _ => none) (fun _ => none),
         workTapePos := qpPos kH aPos qBuf.length 0 0, output := out } :
        Cfg (kH + 7) Bool _ input) (aPos.natAbs + 1) =
      { state := none, inputPos := 1,
        workTapes := qpWork kH blk (tapeOfList ans) (tapeOfList qBuf)
          (fun _ => none) (fun _ => none),
        workTapePos := qpPos kH 0 qBuf.length 0 0, output := out } :=
  runFrom_extend_pairEmb rewindOriginDirTM (qATape kH) (qOrigin kH) (qATape_ne_qOrigin kH)
    (some side) 1 _ _ _ _ aPos aPos 0 0 out (aPos.natAbs + 1) _ _ _ _
    (qpWork_qATape _ _ _ _ _ _) (qpWork_qOrigin _ _ _ _ _ _) (qpPos_qATape _ _ _ _ _)
    (qpPos_qOrigin _ _ _ _ _) (qpWork_qATape _ _ _ _ _ _) (qpWork_qOrigin _ _ _ _ _ _)
    (qpPos_qATape _ _ _ _ _) (qpPos_qOrigin _ _ _ _ _)
    (fun l hl => ⟨rfl, qpPos_congr _ _ _ _ _ _ _ _ _ l
      (fun h => h.elim (fun h1 => ((hl 0) h1.symm).elim) (fun h2 => ((hl 1) h2.symm).elim))
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)⟩)
    (runFrom_qpRewOrigin_step 1 ans out aPos side hside)

private theorem runFrom_qpPrefixTM (kH blk : ℕ) (input ans qBuf out : List Bool)
    (aPos : ℤ) (side : Bool) (hside : if side then 0 ≤ aPos else aPos ≤ -1) :
    (qpPrefixTM kH).runFrom
      ({ state := some (Sum.inl side), inputPos := 1,
         workTapes := qpWork kH blk (tapeOfList ans) (tapeOfList qBuf)
           (fun _ => none) (fun _ => none),
         workTapePos := qpPos kH aPos qBuf.length 0 0, output := out } :
        Cfg (kH + 7) Bool _ input) (qpPrefixTime blk aPos ans qBuf) =
      { state := none, inputPos := 1,
        workTapes := qpWork kH blk (fun _ => none) (fun _ => none)
          (tapeOfList (delimit (encUnary blk) ++ qBuf)) (fun _ => none),
        workTapePos := fun _ => 0, output := out } := by
  have h1 := runFrom_qpRewOrigin kH blk input ans qBuf out aPos side hside
  have hAB := runFrom_seq_halted (runFrom_qpCleanPrepA kH blk input ans qBuf out) rfl
    (runFrom_qpCleanPrepB kH blk input qBuf out) rfl rfl
  rw [show (3 * ans.length + qBuf.length + 4 * blk + 10) + (6 * qBuf.length + 2 * blk + 9) =
    3 * ans.length + 7 * qBuf.length + 6 * blk + 19 by omega] at hAB
  rw [show qpPrefixTime blk aPos ans qBuf =
    (aPos.natAbs + 1) + (3 * ans.length + 7 * qBuf.length + 6 * blk + 19) by
      dsimp only [qpPrefixTime]; omega]
  exact runFrom_seq_at h1 rfl hAB rfl

private theorem runFrom_qpS1 (kH blk : ℕ) (input qBuf reply out : List Bool) :
    (copyErasePairTM.extendTapes (tripleEmb (qReply kH) (qATape kH) (qOrigin kH)
      (qReply_ne_qATape kH) (qReply_ne_qOrigin kH) (qATape_ne_qOrigin kH))).runFrom
      ({ state := some copyErasePairTM.q₀, inputPos := 1,
         workTapes := qpWork kH blk (fun _ => none) (fun _ => none)
           (tapeOfList (delimit (encUnary blk) ++ qBuf)) (tapeOfList reply),
         workTapePos := fun _ => 0, output := out } :
        Cfg (kH + 7) Bool _ input) (2 * reply.length + 2) =
      { state := none, inputPos := 1,
        workTapes := qpWork kH blk (tapeOfList reply) (fun _ => none)
          (tapeOfList (delimit (encUnary blk) ++ qBuf)) (fun _ => none),
        workTapePos := fun _ => 0, output := out } := by
  refine runFrom_extend_emb copyErasePairTM (tripleEmb (qReply kH) (qATape kH) (qOrigin kH)
      (qReply_ne_qATape kH) (qReply_ne_qOrigin kH) (qATape_ne_qOrigin kH)) _ _
      (2 * reply.length + 2) ?_
    (fun l hl => ⟨qpWork_congr_tape _ _ _ _ _ _ _ _ _ _ l
      (fun h => ((hl 1) h.symm).elim) (fun _ => rfl) (fun _ => rfl)
      (fun h => ((hl 0) h.symm).elim), rfl⟩)
  have hr := runFrom_copyErasePairTM (input := input) 1 reply out
  refine (congrArg (fun c => copyErasePairTM.runFrom c _) ?_).trans (hr.trans ?_.symm)
  · refine Cfg.ext rfl rfl (funext fun j => ?_) (funext fun j => ?_) rfl
    · fin_cases j
      · simp [MultiTapeTM.viewCfg, tripleEmb_zero, qpWork_qReply]
      · simp [MultiTapeTM.viewCfg, tripleEmb_one, qpWork_qATape]
      · simp [MultiTapeTM.viewCfg, tripleEmb_two, qpWork_qOrigin]
    · fin_cases j <;> simp [MultiTapeTM.viewCfg]
  · refine Cfg.ext rfl rfl (funext fun j => ?_) (funext fun j => ?_) rfl
    · fin_cases j
      · simp [MultiTapeTM.viewCfg, tripleEmb_zero, qpWork_qReply]
      · simp [MultiTapeTM.viewCfg, tripleEmb_one, qpWork_qATape]
      · simp [MultiTapeTM.viewCfg, tripleEmb_two, qpWork_qOrigin]
    · fin_cases j <;> simp [MultiTapeTM.viewCfg]

private theorem runFrom_qpSuffixTM (kH blk : ℕ) (input qBuf reply out : List Bool) :
    (qpSuffixTM kH).runFrom
      ({ state := some (qpSuffixTM kH).q₀, inputPos := 1,
         workTapes := qpWork kH blk (fun _ => none) (fun _ => none)
           (tapeOfList (delimit (encUnary blk) ++ qBuf)) (tapeOfList reply),
         workTapePos := fun _ => 0, output := out } :
        Cfg (kH + 7) Bool _ input) (qpSuffixTime blk qBuf reply) =
      { state := none, inputPos := 1,
        workTapes := qpWork kH blk (tapeOfList reply) (fun _ => none)
          (fun _ => none) (fun _ => none),
        workTapePos := fun _ => 0, output := out } := by
  have h2 : ((MultiTapeTM.clearWork Bool).extendTapes (MultiTapeTM.tapeEmb (qVInH kH))).runFrom
      ({ state := some (MultiTapeTM.clearWork Bool).q₀, inputPos := 1,
         workTapes := qpWork kH blk (tapeOfList reply) (fun _ => none)
           (tapeOfList (delimit (encUnary blk) ++ qBuf)) (fun _ => none),
         workTapePos := fun _ => 0, output := out } : Cfg (kH + 7) Bool _ input)
      (3 * ((delimit (encUnary blk) ++ qBuf).length + 1)) =
      { state := none, inputPos := 1,
        workTapes := qpWork kH blk (tapeOfList reply) (fun _ => none)
          (fun _ => none) (fun _ => none),
        workTapePos := fun _ => 0, output := out } := by
    have hr := runFrom_clearWork_tape (input := input) (qVInH kH)
      (delimit (encUnary blk) ++ qBuf)
      (qpWork kH blk (tapeOfList reply) (fun _ => none)
        (tapeOfList (delimit (encUnary blk) ++ qBuf)) (fun _ => none))
      (fun _ => 0) out (qpWork_qVInH _ _ _ _ _ _) rfl
    convert hr using 2
    funext l; by_cases hl : l = qVInH kH
    · subst hl; simp [qpWork_qVInH]
    · rw [Function.update_of_ne hl]
      exact (qpWork_congr_tape _ _ _ _ _ _ _ _ _ _ l (fun _ => rfl) (fun _ => rfl)
        (fun h => (hl h).elim) (fun _ => rfl)).symm
  have hlen : 3 * ((delimit (encUnary blk) ++ qBuf).length + 1) =
      3 * qBuf.length + 6 * blk + 6 := by
    simp [encUnary_apply, delimit_replicate_true]; omega
  rw [hlen] at h2
  rw [show qpSuffixTime blk qBuf reply =
    (2 * reply.length + 2) + (3 * qBuf.length + 6 * blk + 6) by dsimp only [qpSuffixTime]; omega]
  exact runFrom_seq_halted (runFrom_qpS1 kH blk input qBuf reply out) rfl h2 rfl rfl

private theorem embMHInQH_val (kH : ℕ) (j : Fin (kH + 3)) :
    (embMHInQH kH j).val = j.val := rfl

private theorem qpWork_embMH {kH blk : ℕ} (w : List Bool) (j : Fin (kH + 3)) :
    qpWork kH blk (fun _ => none) (fun _ => none) (tapeOfList w) (fun _ => none)
      (embMHInQH kH j) =
      tapeOfList (Function.update (fun _ : Fin (kH + 3) => ([] : List Bool))
        (Fin.natAdd (kH + 1) (0 : Fin 2)) w j) := by
  have hj := j.isLt
  by_cases h1 : j.val = kH + 1
  · have hjeq : j = Fin.natAdd (kH + 1) (0 : Fin 2) := Fin.ext (by simp [h1])
    subst hjeq
    simp [qpWork, embMHInQH_val, Function.update_self]
  · have hne : j ≠ Fin.natAdd (kH + 1) (0 : Fin 2) := Fin.ne_of_val_ne (by simp [h1])
    rw [Function.update_of_ne hne, tapeOfList_nil]
    by_cases h0 : j.val = kH
    · simp only [qpWork, embMHInQH_val, h0, ↓reduceIte]
    · simp only [qpWork, embMHInQH_val, h0, ↓reduceIte, h1, show j.val ≠ kH + 3 by omega,
        show j.val ≠ kH + 4 by omega, show j.val ≠ kH + 5 by omega,
        show j.val ≠ kH + 6 by omega]

private theorem qpWork_embMH_out {kH blk : ℕ} (w w' : List Bool) (j : Fin (kH + 3)) :
    Function.update (qpWork kH blk (fun _ => none) (fun _ => none) (tapeOfList w) (fun _ => none))
      (qReply kH) (tapeOfList w') (embMHInQH kH j) =
      tapeOfList (Function.update (Function.update (fun _ : Fin (kH + 3) => ([] : List Bool))
        (Fin.natAdd (kH + 1) (0 : Fin 2)) w) ((Fin.last kH).castAdd 2) w' j) := by
  by_cases h0 : j.val = kH
  · have hjeq : j = (Fin.last kH).castAdd 2 := Fin.ext (by simp [h0])
    subst hjeq
    have hq : embMHInQH kH ((Fin.last kH).castAdd 2) = qReply kH := Fin.ext rfl
    rw [hq, Function.update_self, Function.update_self]
  · have hne : embMHInQH kH j ≠ qReply kH := Fin.ne_of_val_ne (by simpa [embMHInQH, qReply])
    have hne' : j ≠ (Fin.last kH).castAdd 2 := Fin.ne_of_val_ne (by simpa)
    rw [Function.update_of_ne hne, Function.update_of_ne hne']
    exact qpWork_embMH w j

private theorem cfgM_eq_embed_words {kH blk : ℕ} {StateH : Type}
    (MH : MultiTapePTM kH Bool StateH Unit) {input qBuf out : List Bool}
    (ch : Unit → MultiTapeMachine.Channel Bool) :
    let w := encProd encUnary Cslib.Encoding.encBits (blk, qBuf)
    let extraT := qpWork kH blk (fun _ => none) (fun _ => none) (tapeOfList w) (fun _ => none)
    ({ tapes := ⟨some (MH.onWords true).initial, 1, extraT, fun _ => 0, out⟩,
       channels := ch } : MultiTapeMachine.Config (kH + 7) Bool _ Unit input) =
      ({ tapes := wordsCfg input (some (MH.onWords true).initial)
          (Function.update (fun _ => []) (Fin.natAdd (kH + 1) (0 : Fin 2)) w) out,
         channels := ch } :
        MultiTapeMachine.Config (kH + 3) Bool _ Unit input).embed (embMHInQH kH) extraT
        (fun _ => 0) := by
  intro w extraT
  refine MultiTapeMachine.Config.ext (Cfg.ext rfl rfl (funext fun l => ?_)
    (funext fun l => ?_) rfl) rfl
  · dsimp only [MultiTapeMachine.Config.embed, MultiTapeTM.embed, wordsCfg, extraT]
    by_cases hmem : ∃ j, embMHInQH kH j = l
    · obtain ⟨j, rfl⟩ := hmem
      simp only [MultiTapeTM.partialInv_embed]; exact qpWork_embMH (blk := blk) w j
    · simp only [MultiTapeTM.partialInv_eq_none _ (fun ⟨j, hj⟩ => hmem ⟨j, hj⟩)]
  · dsimp only [MultiTapeMachine.Config.embed, MultiTapeTM.embed, wordsCfg]
    by_cases hmem : ∃ j, embMHInQH kH j = l
    · obtain ⟨j, rfl⟩ := hmem; simp only [MultiTapeTM.partialInv_embed]
    · simp only [MultiTapeTM.partialInv_eq_none _ (fun ⟨j, hj⟩ => hmem ⟨j, hj⟩)]

private theorem statelessHandlerQueryPhase_onWords_map_tapes {kH blk : ℕ} {StateH : Type}
    (_ : MultiTapePTM kH Bool StateH Unit) {input qBuf reply out : List Bool}
    {State₁ : Type} (st : Option State₁) :
    let w := encProd encUnary Cslib.Encoding.encBits (blk, qBuf)
    let extraT := qpWork kH blk (fun _ => none) (fun _ => none) (tapeOfList w) (fun _ => none)
    MultiTapeTM.embed (embMHInQH kH)
      (wordsCfg input st (Function.update
        (Function.update (fun _ => []) (Fin.natAdd (kH + 1) (0 : Fin 2)) w)
        ((Fin.last kH).castAdd 2) reply) out) extraT (fun _ => 0) =
      ⟨st, 1, qpWork kH blk (fun _ => none) (fun _ => none) (tapeOfList w) (tapeOfList reply),
        fun _ => 0, out⟩ := by
  intro w extraT
  refine Cfg.ext rfl rfl (funext fun l => ?_) (funext fun l => ?_) (by simp [wordsCfg])
  · by_cases hmem : ∃ j, embMHInQH kH j = l
    · obtain ⟨j, rfl⟩ := hmem
      simp only [MultiTapeTM.embed, MultiTapeTM.partialInv_embed, wordsCfg]
      rw [← qpWork_embMH_out (blk := blk) w reply j]
      have hq : embMHInQH kH j = qReply kH ↔ j.val = kH := by
        simp [embMHInQH_val, qReply, Fin.ext_iff]
      by_cases hj : j.val = kH
      · rw [hq.mpr hj, Function.update_self, qpWork_qReply]
      · rw [Function.update_of_ne (fun h => hj (hq.mp h))]
        exact qpWork_congr_tape kH blk _ _ _ _ _ _ _ _ ((embMHInQH kH) j)
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun h => (hj (hq.mp h)).elim)
    · have hnl : l ∉ Set.range (embMHInQH kH) := fun ⟨j, hj⟩ => hmem ⟨j, hj⟩
      simp only [MultiTapeTM.embed, MultiTapeTM.partialInv_eq_none _ hnl]
      have hne : l ≠ qReply kH := fun h => hmem ⟨(Fin.last kH).castAdd 2,
        Fin.ext (by simp [embMHInQH_val, qReply, h])⟩
      exact (qpWork_congr_tape kH blk _ _ _ _ _ _ _ _ l
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun h => (hne h).elim)).symm
  · by_cases hmem : ∃ j, embMHInQH kH j = l
    · obtain ⟨j, rfl⟩ := hmem; simp [MultiTapeTM.embed, MultiTapeTM.partialInv_embed, wordsCfg]
    · simp [MultiTapeTM.embed, MultiTapeTM.partialInv_eq_none _ (by simpa using hmem)]

private theorem runWith_statelessHandlerQueryPhase_onWords
    {kH : ℕ} {StateH : Type} (MH : MultiTapePTM kH Bool StateH Unit)
    {handler : ℕ × List Bool → WordOracleComp Unit (List Bool)}
    {OracleState : Type} (oracle : Unit × List Bool → StateT OracleState PMF (List Bool))
    {blk tMH : ℕ} {input qBuf out : List Bool}
    (hMH : MH.ComputesTidily (encProd encUnary Cslib.Encoding.encBits (blk, qBuf)) tMH
      (Cslib.Encoding.encBits <$> handler (blk, qBuf)))
    (ch : Unit → MultiTapeMachine.Channel Bool) (hch : ∀ op, (ch op).queryBuffer = [])
    (s : OracleState) :
    let w := encProd encUnary Cslib.Encoding.encBits (blk, qBuf)
    let cfgM : MultiTapeMachine.Config (kH + 7) Bool _ Unit input :=
      { tapes := ⟨some (MH.onWords true).initial, 1,
          qpWork kH blk (fun _ => none) (fun _ => none) (tapeOfList w) (fun _ => none),
          fun _ => 0, out⟩,
        channels := ch }
    let run := ProbOracleComp.runWith oracle
      (((MH.onWords true).extendTapes (embMHInQH kH)).runOracleConfigFrom (2 * tMH + 6) cfgM) s
    (run.map (fun (f, s') => (f.tapes, s')) =
      (ProbOracleComp.runWith oracle (handler (blk, qBuf)) s).map fun (reply, s') =>
        (⟨none, 1, qpWork kH blk (fun _ => none) (fun _ => none) (tapeOfList w)
            (tapeOfList reply),
          fun _ => 0, out⟩, s')) ∧
    ∀ final ∈ run.support,
      final.1.tapes.state = none ∧ ∀ op, (final.1.channels op).queryBuffer = [] := by
  intro w cfgM run
  let extraT := qpWork kH blk (fun _ => none) (fun _ => none) (tapeOfList w) (fun _ => none)
  let cfg₀ : MultiTapeMachine.Config (kH + 3) Bool _ Unit input :=
    { tapes := wordsCfg input (some (MH.onWords true).initial)
        (Function.update (fun _ => []) (Fin.natAdd (kH + 1) (0 : Fin 2)) w) out,
      channels := ch }
  have hcfg : cfgM = cfg₀.embed (embMHInQH kH) extraT (fun _ => 0) :=
    cfgM_eq_embed_words MH ch
  have hlen : ∀ (OS : Type) (orc : Unit × List Bool → StateT OS PMF (List Bool))
      (s₀ : OS) (w' : List Bool) (s₁ : OS),
      (w', s₁) ∈ (ProbOracleComp.runWith orc
          (Cslib.Encoding.encBits <$> handler (blk, qBuf)) s₀).support →
      w'.length ≤ tMH := fun OS orc s₀ w' s₁ hw' => hMH.length_output_le orc s₀ hw'
  obtain ⟨hlaw, hclean⟩ := hMH.onWords_of_le (x := input) true hlen out
    OracleState oracle s cfg₀ rfl hch
  have hrun : (((MH.onWords true).extendTapes (embMHInQH kH)).runOracleConfigFrom (2 * tMH + 6)
      cfgM) =
      (fun final => final.embed (embMHInQH kH) extraT (fun _ => 0)) <$>
        ((MH.onWords true).runOracleConfigFrom (2 * tMH + 6) cfg₀) := by
    rw [hcfg, show 2 * tMH + 6 = tMH + tMH + 6 by omega]
    exact MultiTapePTM.runConfigFrom_embed (MH.onWords true) (embMHInQH kH) _ _ cfg₀ _ _ _
  refine ⟨?_, ?_⟩
  · have hmap := congrArg (PMF.map fun (t, s') =>
        (MultiTapeTM.embed (embMHInQH kH) t extraT (fun _ => 0), s')) hlaw
    simp only [PMF.map_comp, ProbOracleComp.runWith_map, Function.comp_def,
      show tMH + tMH + 6 = 2 * tMH + 6 by omega] at hmap
    dsimp only [run]
    rw [hrun, ProbOracleComp.runWith_map, PMF.map_comp]
    change PMF.map (fun x =>
        (MultiTapeTM.embed (embMHInQH kH) x.1.tapes extraT (fun _ => 0), x.2))
      (ProbOracleComp.runWith oracle ((MH.onWords true).runOracleConfigFrom (2 * tMH + 6) cfg₀)
        s) = _
    rw [hmap]
    refine congrArg (PMF.map · _) (funext fun x => ?_)
    rcases x with ⟨reply, s'⟩
    simp only [Prod.map_apply, Cslib.Encoding.encBits_apply, id_eq, List.append_nil]
    exact Prod.ext (statelessHandlerQueryPhase_onWords_map_tapes MH none) rfl
  · intro final hfinal
    dsimp only [run] at hfinal
    rw [hrun, ProbOracleComp.runWith_map, PMF.mem_support_map_iff] at hfinal
    obtain ⟨⟨final₀, s'⟩, hfinal₀, rfl⟩ := hfinal
    have hm := (hMH.onWords_of_le (x := input) true hlen out).halted oracle s cfg₀ rfl hch
      (final₀, s') (by simpa [show 2 * tMH + 6 = tMH + tMH + 6 by omega] using hfinal₀)
    exact ⟨hm, hclean (final₀, s') (by simpa [show 2 * tMH + 6 = tMH + tMH + 6 by omega]
      using hfinal₀)⟩

private theorem runWith_qpSuffix_of_onWords {kH : ℕ}
    {OracleState : Type} (oracle : Unit × List Bool → StateT OracleState PMF (List Bool))
    {blk tMH : ℕ} {input qBuf reply out : List Bool} (hlen : reply.length ≤ tMH)
    (ch : Unit → MultiTapeMachine.Channel Bool) (s : OracleState) :
    let w := encProd encUnary Cslib.Encoding.encBits (blk, qBuf)
    let tSuf := 2 * tMH + 3 * qBuf.length + 6 * blk + 8
    let cfg₀ : MultiTapeMachine.Config (kH + 7) Bool _ Unit input :=
      { tapes := ⟨some (qpSuffixTM kH).q₀, 1,
          qpWork kH blk (fun _ => none) (fun _ => none) (tapeOfList w) (tapeOfList reply),
          fun _ => 0, out⟩,
        channels := ch }
    ProbOracleComp.runWith oracle
      ((MultiTapePTM.ofDeterministic (qpSuffixTM kH)).runOracleConfigFrom tSuf cfg₀) s =
      PMF.pure ({ tapes := ⟨none, 1, qpWork kH blk (tapeOfList reply) (fun _ => none)
        (fun _ => none) (fun _ => none), fun _ => 0, out⟩, channels := ch }, s) := by
  intro w tSuf cfg₀
  have hle : qpSuffixTime blk qBuf reply ≤ tSuf := by dsimp only [qpSuffixTime, tSuf]; omega
  have hrun : ∀ f ∈ (ProbOracleComp.runWith oracle
      ((MultiTapePTM.ofDeterministic (qpSuffixTM kH)).runOracleConfigFrom
        (qpSuffixTime blk qBuf reply) cfg₀) s).support, f.1.tapes.state = none := by
    intro f hf
    rw [MultiTapePTM.run_interpret_runOracleConfigFrom_ofDeterministic,
      PMF.mem_support_pure_iff] at hf
    rw [hf]
    simp only [cfg₀, w, Cslib.Encoding.encProd_apply, Cslib.Encoding.encBits_apply, id_eq,
      runFrom_qpSuffixTM]
  rw [MultiTapePTM.run_interpret_runOracleConfigFrom_eq_of_halted _ oracle cfg₀ hle s hrun,
    MultiTapePTM.run_interpret_runOracleConfigFrom_ofDeterministic]
  simp only [cfg₀, w, Cslib.Encoding.encProd_apply, Cslib.Encoding.encBits_apply, id_eq,
    runFrom_qpSuffixTM]

private theorem statelessHandlerQueryPhase_onWords_suffix_step
    {kH : ℕ} {StateH : Type} {MH : MultiTapePTM kH Bool StateH Unit}
    {handler : ℕ × List Bool → WordOracleComp Unit (List Bool)}
    {OracleState : Type} (oracle : Unit × List Bool → StateT OracleState PMF (List Bool))
    {blk tMH : ℕ} {input qBuf out : List Bool}
    (hMH : MH.ComputesTidily (encProd encUnary Cslib.Encoding.encBits (blk, qBuf)) tMH
      (Cslib.Encoding.encBits <$> handler (blk, qBuf)))
    (ch : Unit → MultiTapeMachine.Channel Bool) (hch : ∀ op, (ch op).queryBuffer = [])
    (s : OracleState) :
    let w := encProd encUnary Cslib.Encoding.encBits (blk, qBuf)
    let cfgW : MultiTapeMachine.Config (kH + 7) Bool _ Unit input :=
      { tapes := ⟨some (MH.onWords true).initial, 1,
          qpWork kH blk (fun _ => none) (fun _ => none) (tapeOfList w) (fun _ => none),
          fun _ => 0, out⟩,
        channels := ch }
    let tSuf := 2 * tMH + 3 * qBuf.length + 6 * blk + 8
    ∀ res ∈ (ProbOracleComp.runWith oracle
        (((MH.onWords true).extendTapes (embMHInQH kH)).runOracleConfigFrom (2 * tMH + 6) cfgW)
        s).support,
      ProbOracleComp.runWith oracle
        ((MultiTapePTM.ofDeterministic (qpSuffixTM kH)).runOracleConfigFrom tSuf
          (MultiTapeMachine.Sequential.start (MultiTapePTM.ofDeterministic (qpSuffixTM kH))
            res.1)) res.2 =
        PMF.pure
          ({ tapes := ⟨none, 1, qpWork kH blk (res.1.tapes.workTapes (qReply kH))
              (fun _ => none) (fun _ => none) (fun _ => none), fun _ => 0, out⟩,
             channels := res.1.channels }, res.2) ∧
      ∀ op, (res.1.channels op).queryBuffer = [] := by
  intro w cfgW tSuf res hres
  obtain ⟨hlawW, hhaltW⟩ := runWith_statelessHandlerQueryPhase_onWords MH oracle hMH ch hch s
  have hmap : (res.1.tapes, res.2) ∈ ((ProbOracleComp.runWith oracle
      (((MH.onWords true).extendTapes (embMHInQH kH)).runOracleConfigFrom (2 * tMH + 6) cfgW)
      s).map fun (f, s') => (f.tapes, s')).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨res, hres, rfl⟩
  rw [hlawW, PMF.mem_support_map_iff] at hmap
  obtain ⟨⟨reply, s'⟩, hrep, heq⟩ := hmap
  have hlen : reply.length ≤ tMH := hMH.length_output_le oracle s (by simpa using hrep)
  have ht : res.1.tapes =
      ⟨none, 1, qpWork kH blk (fun _ => none) (fun _ => none) (tapeOfList w) (tapeOfList reply),
        fun _ => 0, out⟩ :=
    (congrArg Prod.fst heq).symm
  have hst : MultiTapeMachine.Sequential.start (MultiTapePTM.ofDeterministic (qpSuffixTM kH))
      res.1 =
      { tapes := ⟨some (qpSuffixTM kH).q₀, 1, qpWork kH blk (fun _ => none)
          (fun _ => none) (tapeOfList w) (tapeOfList reply), fun _ => 0, out⟩,
        channels := res.1.channels } := by
    refine MultiTapeMachine.Config.ext ?_ rfl
    dsimp only [MultiTapeMachine.Sequential.start, MultiTapePTM.ofDeterministic]
    rw [ht]; rfl
  refine ⟨?_, (hhaltW res hres).2⟩
  rw [hst, runWith_qpSuffix_of_onWords oracle hlen res.1.channels res.2, ht]
  dsimp only; rw [qpWork_qReply]

private theorem runWith_statelessHandlerQueryPhase_onWords_suffix
    {kH : ℕ} {StateH : Type} {MH : MultiTapePTM kH Bool StateH Unit}
    {handler : ℕ × List Bool → WordOracleComp Unit (List Bool)}
    {OracleState : Type} (oracle : Unit × List Bool → StateT OracleState PMF (List Bool))
    {blk tMH : ℕ} {input qBuf out : List Bool}
    (hMH : MH.ComputesTidily (encProd encUnary Cslib.Encoding.encBits (blk, qBuf)) tMH
      (Cslib.Encoding.encBits <$> handler (blk, qBuf)))
    (ch : Unit → MultiTapeMachine.Channel Bool) (hch : ∀ op, (ch op).queryBuffer = [])
    (s : OracleState) :
    let w := encProd encUnary Cslib.Encoding.encBits (blk, qBuf)
    let cfgM : MultiTapeMachine.Config (kH + 7) Bool _ Unit input :=
      { tapes := ⟨some (((MH.onWords true).extendTapes (embMHInQH kH)).seq
            (MultiTapePTM.ofDeterministic (qpSuffixTM kH))).initial, 1,
          qpWork kH blk (fun _ => none) (fun _ => none) (tapeOfList w) (fun _ => none),
          fun _ => 0, out⟩,
        channels := ch }
    let fuelM := (2 * tMH + 6) + (2 * tMH + 3 * qBuf.length + 6 * blk + 8)
    let run := ProbOracleComp.runWith oracle
      ((((MH.onWords true).extendTapes (embMHInQH kH)).seq
        (MultiTapePTM.ofDeterministic (qpSuffixTM kH))).runOracleConfigFrom fuelM cfgM) s
    (run.map (fun (f, s') => (f.tapes, s')) =
      (ProbOracleComp.runWith oracle (handler (blk, qBuf)) s).map fun (reply, s') =>
        (⟨none, 1, qpWork kH blk (tapeOfList reply) (fun _ => none) (fun _ => none) (fun _ => none),
          fun _ => 0, out⟩, s')) ∧
    ∀ final ∈ run.support,
      final.1.tapes.state = none ∧ ∀ op, (final.1.channels op).queryBuffer = [] := by
  intro w cfgM fuelM run
  let cfgW : MultiTapeMachine.Config (kH + 7) Bool _ Unit input :=
    { tapes := ⟨some (MH.onWords true).initial, 1,
        qpWork kH blk (fun _ => none) (fun _ => none) (tapeOfList w) (fun _ => none),
        fun _ => 0, out⟩,
      channels := ch }
  obtain ⟨hlawW, hhaltW⟩ := runWith_statelessHandlerQueryPhase_onWords MH oracle hMH ch hch s
  let tSuf := 2 * tMH + 3 * qBuf.length + 6 * blk + 8
  have hstep := statelessHandlerQueryPhase_onWords_suffix_step (input := input) (out := out)
    oracle hMH ch hch s
  have hseq := MultiTapePTM.run_interpret_runOracleConfigFrom_seq
    ((MH.onWords true).extendTapes (embMHInQH kH))
    (MultiTapePTM.ofDeterministic (qpSuffixTM kH)) oracle cfgW (2 * tMH + 6) tSuf s
    (fun res hres => (hhaltW res hres).1)
    (fun res hres final hf => by
      rw [(hstep res hres).1, PMF.mem_support_pure_iff] at hf; rw [hf])
  have hleft : MultiTapeMachine.Sequential.left
      (MultiTapePTM.ofDeterministic (qpSuffixTM kH)) cfgW = cfgM := by
    simp [MultiTapeMachine.Sequential.left, cfgW, cfgM, Cfg.mapState]
  rw [hleft] at hseq
  refine ⟨?_, ?_⟩
  · dsimp only [tSuf] at hseq; dsimp only [run, fuelM]
    rw [congrArg (PMF.map fun x => (x.1.tapes, x.2)) hseq, PMF.map_bind]
    rw [PMF.bind_congr_on_support _ _ _ fun res hres => by rw [(hstep res hres).1]]
    simp only [PMF.pure_map, MultiTapeMachine.Sequential.right, Cfg.mapState, Option.map_none]
    rw [show (fun res : MultiTapeMachine.Config (kH + 7) Bool _ Unit input × OracleState =>
        PMF.pure
          (({ state := none, inputPos := 1,
              workTapes := qpWork kH blk (res.1.tapes.workTapes (qReply kH))
                (fun _ => none) (fun _ => none) (fun _ => none),
              workTapePos := fun _ => 0, output := out } : Cfg (kH + 7) Bool _ input), res.2)) =
      PMF.pure ∘ ((fun (x : Cfg (kH + 7) Bool _ input × OracleState) =>
        ({ state := none, inputPos := 1,
           workTapes := qpWork kH blk (x.1.workTapes (qReply kH))
             (fun _ => none) (fun _ => none) (fun _ => none),
           workTapePos := fun _ => 0, output := out }, x.2)) ∘
        (fun (f, s') => (f.tapes, s')))
      from rfl]
    rw [PMF.bind_pure_comp, ← PMF.map_comp, hlawW, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun ⟨reply, s'⟩ => ?_)
    simp [qpWork_qReply]
  · intro final hfin
    dsimp only [run, fuelM] at hfin
    rw [hseq, PMF.mem_support_bind_iff] at hfin
    obtain ⟨res, hres, hf⟩ := hfin
    rw [(hstep res hres).1, PMF.pure_map, PMF.mem_support_pure_iff] at hf
    rw [hf]
    exact ⟨rfl, (hstep res hres).2⟩

private def qpPrefixCfg {kH : ℕ} {State₁ : Type} {input : List Bool}
    (_tm : MultiTapeTM (kH + 7) Bool State₁) (st : Option State₁)
    (wt : Fin (kH + 7) → ℤ → Option Bool) (wp : Fin (kH + 7) → ℤ)
    (out : List Bool) (ch : Unit → MultiTapeMachine.Channel Bool) :
    MultiTapeMachine.Config (kH + 7) Bool State₁ Unit input :=
  { tapes := ⟨st, 1, wt, wp, out⟩, channels := ch }

private def qpMapRight {k : ℕ} {S₁ S₂ : Type} {input : List Bool}
    (_cfg : MultiTapeMachine.Config k Bool S₁ Unit input) (t : Cfg k Bool S₂ input) :
    Cfg k Bool (S₁ ⊕ S₂) input :=
  Cfg.mapState (Option.map Sum.inr) t

private theorem runWith_statelessHandlerQueryPhase_exact {kH : ℕ} {StateH : Type}
    (MH : MultiTapePTM kH Bool StateH Unit)
    {handler : ℕ × List Bool → WordOracleComp Unit (List Bool)}
    {OracleState : Type} (oracle : Unit × List Bool → StateT OracleState PMF (List Bool))
    {blk tMH : ℕ} {input ans qBuf out : List Bool} {aPos : ℤ} {side : Bool}
    (hMH : MH.ComputesTidily (encProd encUnary Cslib.Encoding.encBits (blk, qBuf)) tMH
      (Cslib.Encoding.encBits <$> handler (blk, qBuf)))
    (hside : if side then 0 ≤ aPos else aPos ≤ -1)
    (ch : Unit → MultiTapeMachine.Channel Bool) (hch : ∀ op, (ch op).queryBuffer = [])
    (s : OracleState) :
    let cfg₀ : MultiTapeMachine.Config (kH + 7) Bool _ Unit input :=
      { tapes := ⟨some (Sum.inl (Sum.inl side)), 1,
          qpWork kH blk (tapeOfList ans) (tapeOfList qBuf) (fun _ => none) (fun _ => none),
          qpPos kH aPos qBuf.length 0 0, out⟩,
        channels := ch }
    let tEx := qpPrefixTime blk aPos ans qBuf +
      ((2 * tMH + 6) + (2 * tMH + 3 * qBuf.length + 6 * blk + 8))
    let run := ProbOracleComp.runWith oracle
      ((statelessHandlerQueryPhase MH).runOracleConfigFrom tEx cfg₀) s
    (run.map (fun (f, s') => (f.tapes, s')) =
      (ProbOracleComp.runWith oracle (handler (blk, qBuf)) s).map fun (reply, s') =>
        (⟨none, 1, qpWork kH blk (tapeOfList reply) (fun _ => none) (fun _ => none) (fun _ => none),
          fun _ => 0, out⟩, s')) ∧
    ∀ final ∈ run.support,
      final.1.tapes.state = none ∧ ∀ op, (final.1.channels op).queryBuffer = [] := by
  intro cfg₀ tEx run
  let cfgP := qpPrefixCfg (input := input) (qpPrefixTM kH) (some (Sum.inl side))
    (qpWork kH blk (tapeOfList ans) (tapeOfList qBuf) (fun _ => none) (fun _ => none))
    (qpPos kH aPos qBuf.length 0 0) out ch
  let tailM := ((MH.onWords true).extendTapes (embMHInQH kH)).seq
    (MultiTapePTM.ofDeterministic (qpSuffixTM kH))
  have hleft : MultiTapeMachine.Sequential.left tailM cfgP = cfg₀ := by
    simp [MultiTapeMachine.Sequential.left, cfgP, qpPrefixCfg, cfg₀, Cfg.mapState]
  let tPre := qpPrefixTime blk aPos ans qBuf
  let fuelM := (2 * tMH + 6) + (2 * tMH + 3 * qBuf.length + 6 * blk + 8)
  let w := encProd encUnary Cslib.Encoding.encBits (blk, qBuf)
  have hw : delimit (encUnary blk) ++ qBuf = w := by
    simp [w, Cslib.Encoding.encProd_apply, Cslib.Encoding.encBits_apply]
  have hpre : ProbOracleComp.runWith oracle
      ((MultiTapePTM.ofDeterministic (qpPrefixTM kH)).runOracleConfigFrom tPre cfgP) s =
      PMF.pure (qpPrefixCfg (input := input) (qpPrefixTM kH) none
        (qpWork kH blk (fun _ => none) (fun _ => none) (tapeOfList w) (fun _ => none))
        (fun _ => 0) out ch, s) := by
    rw [MultiTapePTM.run_interpret_runOracleConfigFrom_ofDeterministic]
    simp only [cfgP, qpPrefixCfg, tPre,
      runFrom_qpPrefixTM kH blk input ans qBuf out aPos side hside, hw]
  have hstart : MultiTapeMachine.Sequential.start tailM
      (qpPrefixCfg (input := input) (qpPrefixTM kH) none
        (qpWork kH blk (fun _ => none) (fun _ => none) (tapeOfList w) (fun _ => none))
        (fun _ => 0) out ch) =
      { tapes := ⟨some tailM.initial, 1, qpWork kH blk (fun _ => none) (fun _ => none)
          (tapeOfList w) (fun _ => none), fun _ => 0, out⟩, channels := ch } := rfl
  obtain ⟨hlawM, hhaltM⟩ := runWith_statelessHandlerQueryPhase_onWords_suffix
    (input := input) (out := out) oracle hMH ch hch s
  have hseq := MultiTapePTM.run_interpret_runOracleConfigFrom_seq
    (MultiTapePTM.ofDeterministic (qpPrefixTM kH)) tailM oracle cfgP tPre fuelM s
    (fun res hres => by rw [hpre, PMF.mem_support_pure_iff] at hres; rw [hres]; rfl)
    (fun res hres final hfin => by
      rw [hpre, PMF.mem_support_pure_iff] at hres; rw [hres, hstart] at hfin
      exact (hhaltM final (by simpa only [tailM, fuelM, MultiTapeMachine.initial, w] using hfin)).1)
  rw [hleft, hpre, PMF.pure_bind, hstart] at hseq
  refine ⟨?_, ?_⟩
  · have hlawM' := congrArg (PMF.map fun (t, s') => (qpMapRight cfgP t, s')) hlawM
    simp only [qpMapRight, PMF.map_comp, Function.comp_def, Cfg.mapState, Option.map_none] at hlawM'
    dsimp only [run, tEx, statelessHandlerQueryPhase]; rw [hseq, PMF.map_comp]
    simpa [Function.comp_def, MultiTapeMachine.Sequential.right, tailM, fuelM,
      MultiTapeMachine.initial, w, Cfg.mapState] using hlawM'
  · intro final hfin
    dsimp only [run, tEx, statelessHandlerQueryPhase] at hfin
    rw [hseq, PMF.mem_support_map_iff] at hfin
    obtain ⟨⟨f, s'⟩, hf, heq⟩ := hfin; rw [← heq]
    have hm := hhaltM (f, s') (by simpa only [tailM, fuelM, MultiTapeMachine.initial, w] using hf)
    exact ⟨by simpa [MultiTapeMachine.Sequential.right, Cfg.mapState] using hm.1, hm.2⟩

private theorem runWith_statelessHandlerQueryPhase {kH : ℕ} {StateH : Type}
    (MH : MultiTapePTM kH Bool StateH Unit)
    {handler : ℕ × List Bool → WordOracleComp Unit (List Bool)}
    {OracleState : Type} (oracle : Unit × List Bool → StateT OracleState PMF (List Bool))
    {blk tMH tH tA : ℕ} {input ans qBuf out : List Bool} {aPos : ℤ} {side : Bool}
    (hMH : MH.ComputesTidily (encProd encUnary Cslib.Encoding.encBits (blk, qBuf)) tMH
      (Cslib.Encoding.encBits <$> handler (blk, qBuf)))
    (htH : tMH ≤ tH) (hans : ans.length ≤ tH) (hqB : qBuf.length ≤ tA)
    (haPos : aPos.natAbs ≤ tA) (hside : if side then 0 ≤ aPos else aPos ≤ -1)
    (ch : Unit → MultiTapeMachine.Channel Bool) (hch : ∀ op, (ch op).queryBuffer = [])
    (s : OracleState) :
    let cfg₀ : MultiTapeMachine.Config (kH + 7) Bool _ Unit input :=
      { tapes := ⟨some (Sum.inl (Sum.inl side)), 1,
          qpWork kH blk (tapeOfList ans) (tapeOfList qBuf) (fun _ => none) (fun _ => none),
          qpPos kH aPos qBuf.length 0 0, out⟩,
        channels := ch }
    let run := ProbOracleComp.runWith oracle
      ((statelessHandlerQueryPhase MH).runOracleConfigFrom
        (statelessHandlerQueryPhaseBound tH tA blk) cfg₀) s
    (run.map (fun (f, s') => (f.tapes, s')) =
      (ProbOracleComp.runWith oracle (handler (blk, qBuf)) s).map fun (reply, s') =>
        (⟨none, 1, qpWork kH blk (tapeOfList reply) (fun _ => none) (fun _ => none) (fun _ => none),
          fun _ => 0, out⟩, s')) ∧
    ∀ final ∈ run.support,
      final.1.tapes.state = none ∧ ∀ op, (final.1.channels op).queryBuffer = [] := by
  intro cfg₀ run
  obtain ⟨hexact, hhaltedExact⟩ :=
    runWith_statelessHandlerQueryPhase_exact MH oracle hMH hside ch hch s (ans := ans)
      (input := input) (out := out)
  have hle : qpPrefixTime blk aPos ans qBuf +
      ((2 * tMH + 6) + (2 * tMH + 3 * qBuf.length + 6 * blk + 8)) ≤
      statelessHandlerQueryPhaseBound tH tA blk := by
    dsimp only [qpPrefixTime, statelessHandlerQueryPhaseBound]; omega
  have hpad := MultiTapePTM.run_interpret_runOracleConfigFrom_eq_of_halted
    (statelessHandlerQueryPhase MH) oracle cfg₀ hle s (fun f hf => (hhaltedExact f hf).1)
  refine ⟨?_, ?_⟩
  · dsimp only [run]; rw [hpad]; exact hexact
  · intro final hfin; dsimp only [run] at hfin; rw [hpad] at hfin; exact hhaltedExact final hfin

end QueryPhase

section SimMachine

open _root_.Turing Cslib.Probability Cslib.Encoding

private def nextSide (side : Bool) (origSym : Option Bool) (m : SignType) : Bool :=
  if side then !(decide (origSym = some true ∧ m = .neg))
  else decide (origSym = some false ∧ m = .pos)

private theorem nextSide_spec {side : Bool} {aPos : ℤ}
    (hside : if side then 0 ≤ aPos else aPos ≤ -1) (m : SignType) :
    if nextSide side (originTape aPos) m then 0 ≤ aPos + (m.cast : ℤ)
    else aPos + (m.cast : ℤ) ≤ -1 := by
  rcases side with _ | _ <;> rcases m with _ | _ | _ <;>
    by_cases h0 : aPos = 0 <;> by_cases hm : aPos = -1 <;>
    simp only [nextSide, originTape_zero, originTape_neg_one, originTape_ne, h0, hm,
      ↓reduceIte, Bool.false_eq_true, not_false_eq_true, SignType.cast, decide_true,
      decide_false, Bool.not_true, Bool.not_false,
      ne_eq, true_and, false_and, reduceCtorEq] at hside ⊢ <;>
    omega

private theorem answerSymbol_eq_tapeOfList {ans : List Bool} {aPos : ℤ} :
    ({ queryBuffer := [], answer := ans, answerPos := aPos } :
      MultiTapeMachine.Channel Bool).answerSymbol = tapeOfList ans aPos := by
  cases aPos with
  | ofNat m => simp [MultiTapeMachine.Channel.answerSymbol, tapeOfList]
  | negSucc m =>
    have hlt : ¬ (0 : ℤ) ≤ Int.negSucc m := by omega
    simp [MultiTapeMachine.Channel.answerSymbol, hlt, tapeOfList]

private theorem runOracleConfigFrom_none {k : ℕ} {State Operation : Type} [DecidableEq Operation]
    (M : MultiTapePTM k Bool State Operation) (fuel : ℕ) {input : List Bool}
    (cfg : MultiTapeMachine.Config k Bool State Operation input)
    (hnone : cfg.tapes.state = none) :
    M.runOracleConfigFrom fuel cfg = pure cfg := by
  induction fuel with
  | zero => rfl
  | succ fuel _ =>
    dsimp only [MultiTapePTM.runOracleConfigFrom, MultiTapePTM.runConfigFrom]
    rw [MultiTapeMachine.runConfigFrom]
    simp [hnone]

private theorem runWith_runOracleConfigFrom_succ {k : ℕ} {State Operation OracleState : Type}
    [DecidableEq Operation] (M : MultiTapePTM k Bool State Operation)
    (oracle : Operation × List Bool → StateT OracleState PMF (List Bool))
    (fuel : ℕ) {input : List Bool} (cfg : MultiTapeMachine.Config k Bool State Operation input)
    (s : OracleState) {st : State} (hst : cfg.tapes.state = some st) :
    ProbOracleComp.runWith oracle (M.runOracleConfigFrom (fuel + 1) cfg) s =
      (PMF.uniformOfFintype Bool).bind fun bit =>
        match M.tr st cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols bit with
        | .step action symbol move =>
          ProbOracleComp.runWith oracle
            (M.runOracleConfigFrom fuel (cfg.step action symbol move)) s
        | .query op next =>
          (oracle (op, (cfg.channels op).queryBuffer) s).bind fun (answer, s') =>
            ProbOracleComp.runWith oracle
              (M.runOracleConfigFrom fuel (cfg.receive op next answer)) s' := by
  dsimp only [MultiTapePTM.runOracleConfigFrom, MultiTapePTM.runConfigFrom]
  rw [MultiTapeMachine.runConfigFrom]
  simp only [hst, bind_map_left, ProbOracleComp.runWith_bind,
    MultiTapePTM.run_interpret_sample_uniform_bool, PMF.bind_map, Function.comp_def]
  congr 1; funext bit
  cases M.tr st cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols bit with
  | step _ _ _ => rfl
  | query _ _ => simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]

private def simCoreMachine {kH kA : ℕ} {StateQH StateA : Type}
    (QH : MultiTapePTM (kH + 7) Bool StateQH Unit) (qInit : Bool → StateQH)
    (MA' : MultiTapePTM (kA + 2) Bool StateA Unit) :
    MultiTapePTM (statelessHandlerSimK kH kA) Bool ((StateA × Bool) ⊕ (StateA × StateQH)) Unit where
  initial := Sum.inl (MA'.initial, true)
  tr state inp work ans bit :=
    match state with
    | Sum.inl (qA, side) =>
      match MA'.tr qA none
          (fun j => work (embA kH kA j)) (fun _ => work (tATape kH kA)) bit with
      | .step a qSym aMove =>
        .step
          { inputTape := 0
            workTapes := fun l =>
              if l.val = kH + 5 then
                match qSym () with
                | none => (none, 0)
                | some b => (some (some b), 1)
              else if l.val = kH + 3 ∨ l.val = kH + 4 then (none, aMove ())
              else if he : kH + 7 ≤ l.val then
                a.workTapes ⟨l.val - (kH + 7), by
                  have := l.isLt; dsimp only [statelessHandlerSimK] at *; omega⟩
              else (none, 0)
            output := a.output
            state := a.state.map fun qA' =>
              Sum.inl (qA', nextSide side (work (tOrigin kH kA)) (aMove ())) }
          (fun _ => none) (fun _ => 0)
      | .query _ next =>
        .step (Turing.Action.idle (some (Sum.inr (next, qInit side))))
          (fun _ => none) (fun _ => 0)
    | Sum.inr (next, qH) =>
      match QH.tr qH inp (fun j => work (embQH kH kA j)) ans bit with
      | .step a qSym aMove =>
        .step
          { inputTape := a.inputTape
            workTapes := fun l =>
              if hl : l.val < kH + 7 then a.workTapes ⟨l.val, hl⟩ else (none, 0)
            output := a.output
            state := some (match a.state with
              | some qH' => Sum.inr (next, qH')
              | none => Sum.inl (next, true)) }
          qSym aMove
      | .query op qH' => .query op (Sum.inr (next, qH'))

private def simEmbedMA {kH kA n blk : ℕ} {StateQH StateA : Type}
    (side : Bool)
    (cfgA : MultiTapeMachine.Config (kA + 2) Bool StateA Unit (unaryPair n blk))
    (ch : Unit → MultiTapeMachine.Channel Bool) :
    MultiTapeMachine.Config (statelessHandlerSimK kH kA) Bool ((StateA × Bool) ⊕ (StateA × StateQH))
      Unit (unaryPair n blk) where
  tapes :=
    { state := cfgA.tapes.state.map fun qA => Sum.inl (qA, side)
      inputPos := 1
      workTapes := fun l =>
        if l.val = kH + 3 then tapeOfList (cfgA.channels ()).answer
        else if l.val = kH + 4 then originTape
        else if l.val = kH + 5 then tapeOfList (cfgA.channels ()).queryBuffer
        else if l.val = kH + 6 then tapeOfList (delimit (encUnary blk))
        else if he : kH + 7 ≤ l.val then
          cfgA.tapes.workTapes ⟨l.val - (kH + 7), by
            have := l.isLt; dsimp only [statelessHandlerSimK] at *; omega⟩
        else fun _ => none
      workTapePos := fun l =>
        if l.val = kH + 3 then (cfgA.channels ()).answerPos
        else if l.val = kH + 4 then (cfgA.channels ()).answerPos
        else if l.val = kH + 5 then ((cfgA.channels ()).queryBuffer.length : ℤ)
        else if he : kH + 7 ≤ l.val then
          cfgA.tapes.workTapePos ⟨l.val - (kH + 7), by
            have := l.isLt; dsimp only [statelessHandlerSimK] at *; omega⟩
        else 0
      output := cfgA.tapes.output }
  channels := ch

private def simEmbedQH {kH kA n blk : ℕ} {StateQH StateA : Type}
    (next : StateA)
    (wtA : Fin (kA + 2) → ℤ → Option Bool) (wpA : Fin (kA + 2) → ℤ)
    (cfgQH : MultiTapeMachine.Config (kH + 7) Bool StateQH Unit (unaryPair n blk)) :
    MultiTapeMachine.Config (statelessHandlerSimK kH kA) Bool ((StateA × Bool) ⊕ (StateA × StateQH))
      Unit (unaryPair n blk) where
  tapes :=
    { state := some (match cfgQH.tapes.state with
        | some qH => Sum.inr (next, qH)
        | none => Sum.inl (next, true))
      inputPos := cfgQH.tapes.inputPos
      workTapes := fun l =>
        if hl : l.val < kH + 7 then cfgQH.tapes.workTapes ⟨l.val, hl⟩
        else wtA ⟨l.val - (kH + 7), by
          have := l.isLt; dsimp only [statelessHandlerSimK] at *; omega⟩
      workTapePos := fun l =>
        if hl : l.val < kH + 7 then cfgQH.tapes.workTapePos ⟨l.val, hl⟩
        else wpA ⟨l.val - (kH + 7), by
          have := l.isLt; dsimp only [statelessHandlerSimK] at *; omega⟩
      output := cfgQH.tapes.output }
  channels := cfgQH.channels

private theorem simEmbedMA_workTapeSymbols_embA {kH kA n blk : ℕ} {StateQH StateA : Type}
    (side : Bool) (cfgA : MultiTapeMachine.Config (kA + 2) Bool StateA Unit (unaryPair n blk))
    (ch : Unit → MultiTapeMachine.Channel Bool) (j : Fin (kA + 2)) :
    (simEmbedMA (kH := kH) (StateQH := StateQH) side cfgA ch).tapes.workTapeSymbols
      (embA kH kA j) = cfgA.tapes.workTapeSymbols j := by
  have h3 : (embA kH kA j).val ≠ kH + 3 := by change kH + 7 + j.val ≠ kH + 3; omega
  have h4 : (embA kH kA j).val ≠ kH + 4 := by change kH + 7 + j.val ≠ kH + 4; omega
  have h5 : (embA kH kA j).val ≠ kH + 5 := by change kH + 7 + j.val ≠ kH + 5; omega
  have h6 : (embA kH kA j).val ≠ kH + 6 := by change kH + 7 + j.val ≠ kH + 6; omega
  have he : kH + 7 ≤ (embA kH kA j).val := by change kH + 7 ≤ kH + 7 + j.val; omega
  dsimp only [Cfg.workTapeSymbols, simEmbedMA]
  simp only [h3, h4, h5, h6, he, ↓reduceIte, ↓reduceDIte]
  have hfin : (⟨(embA kH kA j).val - (kH + 7), by
      have := (embA kH kA j).isLt
      dsimp only [statelessHandlerSimK] at *
      omega⟩ : Fin (kA + 2)) = j :=
    Fin.ext (Nat.add_sub_cancel_left (kH + 7) j.val)
  rw [hfin]

private theorem simEmbedMA_workTapeSymbols_tATape {kH kA n blk : ℕ} {StateQH StateA : Type}
    (side : Bool) (cfgA : MultiTapeMachine.Config (kA + 2) Bool StateA Unit (unaryPair n blk))
    (ch : Unit → MultiTapeMachine.Channel Bool) :
    (simEmbedMA (kH := kH) (StateQH := StateQH) side cfgA ch).tapes.workTapeSymbols
      (tATape kH kA) = cfgA.answerSymbols () := by
  simp only [Cfg.workTapeSymbols, simEmbedMA, tATape, ↓reduceIte,
    MultiTapeMachine.Config.answerSymbols]
  rw [← answerSymbol_eq_tapeOfList]
  rfl

private theorem simEmbedMA_workTapeSymbols_tOrigin {kH kA n blk : ℕ} {StateQH StateA : Type}
    (side : Bool) (cfgA : MultiTapeMachine.Config (kA + 2) Bool StateA Unit (unaryPair n blk))
    (ch : Unit → MultiTapeMachine.Channel Bool) :
    (simEmbedMA (kH := kH) (StateQH := StateQH) side cfgA ch).tapes.workTapeSymbols
      (tOrigin kH kA) = originTape (cfgA.channels ()).answerPos := by
  simp [Cfg.workTapeSymbols, simEmbedMA, tOrigin]

private theorem simEmbedMA_step {kH kA n blk : ℕ} {StateQH StateA : Type}
    (side : Bool) (cfgA : MultiTapeMachine.Config (kA + 2) Bool StateA Unit (unaryPair n blk))
    (ch : Unit → MultiTapeMachine.Channel Bool) (_hch : ∀ op, (ch op).queryBuffer = [])
    (hpos : cfgA.tapes.inputPos = 1)
    (a : Turing.Action (kA + 2) Bool StateA) (hinp : a.inputTape = 0)
    (qSym : Unit → Option Bool) (aMove : Unit → SignType) :
    (simEmbedMA (kH := kH) (StateQH := StateQH) side cfgA ch).step
      { inputTape := 0
        workTapes := fun l =>
          if l.val = kH + 5 then
            match qSym () with
            | none => (none, 0)
            | some b => (some (some b), 1)
          else if l.val = kH + 3 ∨ l.val = kH + 4 then (none, aMove ())
          else if he : kH + 7 ≤ l.val then
            a.workTapes ⟨l.val - (kH + 7), by
              have := l.isLt; dsimp only [statelessHandlerSimK] at *; omega⟩
          else (none, 0)
        output := a.output
        state := a.state.map fun qA' =>
          Sum.inl (qA', nextSide side (originTape (cfgA.channels ()).answerPos) (aMove ())) }
      (fun _ => none) (fun _ => 0) =
      simEmbedMA (nextSide side (originTape (cfgA.channels ()).answerPos) (aMove ()))
        (cfgA.step a qSym aMove) ch := by
  refine MultiTapeMachine.Config.ext (Cfg.ext ?_ ?_ (funext fun l => ?_) (funext fun l => ?_) ?_)
    (funext fun op => ?_)
  · simp [MultiTapeMachine.Config.step, Turing.Action.apply, simEmbedMA]
  · simp [MultiTapeMachine.Config.step, Turing.Action.apply, simEmbedMA, hpos, hinp]
  · simp only [MultiTapeMachine.Config.step, Turing.Action.apply, simEmbedMA]
    by_cases h3 : l.val = kH + 3
    · simp [h3]
    · by_cases h4 : l.val = kH + 4
      · simp [h4]
      · by_cases h5 : l.val = kH + 5
        · cases hq : qSym () with
          | none => simp [h5]
          | some b => simp [h5, tapeOfList_append_single_pos]
        · by_cases h6 : l.val = kH + 6
          · simp [h6]
          · by_cases he : kH + 7 ≤ l.val
            · simp [h5, h4, h3, h6, he]
            · simp [h5, h4, h3, h6, he]
  · simp only [MultiTapeMachine.Config.step, Turing.Action.apply, simEmbedMA]
    by_cases h3 : l.val = kH + 3
    · simp [h3]
    · by_cases h4 : l.val = kH + 4
      · simp [h4]
      · by_cases h5 : l.val = kH + 5
        · cases qSym () <;> simp [h5, SignType.cast]
        · by_cases he : kH + 7 ≤ l.val
          · simp [h5, h4, h3, he]
          · simp [h5, h4, h3, he]
  · simp [MultiTapeMachine.Config.step, Turing.Action.apply, simEmbedMA]
  · simp [MultiTapeMachine.Config.step, simEmbedMA]

private theorem simEmbedQH_workTapeSymbols {kH kA n blk : ℕ} {StateQH StateA : Type}
    (next : StateA) (wtA : Fin (kA + 2) → ℤ → Option Bool) (wpA : Fin (kA + 2) → ℤ)
    (cfgQH : MultiTapeMachine.Config (kH + 7) Bool StateQH Unit (unaryPair n blk))
    (j : Fin (kH + 7)) :
    (simEmbedQH next wtA wpA cfgQH).tapes.workTapeSymbols (embQH kH kA j) =
      cfgQH.tapes.workTapeSymbols j := by
  have hl : (embQH kH kA j).val < kH + 7 := j.isLt
  dsimp only [Cfg.workTapeSymbols, simEmbedQH]
  simp only [hl, ↓reduceDIte]
  have hfin : (⟨(embQH kH kA j).val, hl⟩ : Fin (kH + 7)) = j := Fin.ext rfl
  rw [hfin]

private theorem simEmbedQH_step {kH kA n blk : ℕ} {StateQH StateA : Type}
    (next : StateA) (wtA : Fin (kA + 2) → ℤ → Option Bool) (wpA : Fin (kA + 2) → ℤ)
    (cfgQH : MultiTapeMachine.Config (kH + 7) Bool StateQH Unit (unaryPair n blk))
    (a : Turing.Action (kH + 7) Bool StateQH) (qSym : Unit → Option Bool)
    (aMove : Unit → SignType) :
    (simEmbedQH next wtA wpA cfgQH).step
      { inputTape := a.inputTape
        workTapes := fun l =>
          if hl : l.val < kH + 7 then a.workTapes ⟨l.val, hl⟩ else (none, 0)
        output := a.output
        state := some (match a.state with
          | some qH' => Sum.inr (next, qH')
          | none => Sum.inl (next, true)) }
      qSym aMove =
      simEmbedQH next wtA wpA (cfgQH.step a qSym aMove) := by
  refine MultiTapeMachine.Config.ext
    (Cfg.ext rfl rfl (funext fun l => ?_) (funext fun l => ?_) rfl) rfl
  · simp only [MultiTapeMachine.Config.step, Turing.Action.apply, simEmbedQH]
    by_cases hl : l.val < kH + 7
    · simp [hl]
    · simp [hl]
  · simp only [MultiTapeMachine.Config.step, Turing.Action.apply, simEmbedQH]
    by_cases hl : l.val < kH + 7
    · simp [hl]
    · simp [hl, SignType.cast]

private theorem tapeOfList_injective : Function.Injective (tapeOfList (Symbol := Bool)) := by
  intro u v h
  exact List.ext_getElem? fun i => by simpa [tapeOfList] using congrFun h (i : ℤ)

private noncomputable def extractReply {kH n blk : ℕ} {StateQH : Type}
    (t : Cfg (kH + 7) Bool StateQH (unaryPair n blk)) : List Bool :=
  haveI : Decidable (∃ r : List Bool, t.workTapes (qATape kH) = tapeOfList r) :=
    Classical.propDecidable _
  if h : ∃ r : List Bool, t.workTapes (qATape kH) = tapeOfList r then h.choose else []

private theorem extractReply_qpWork {kH n blk : ℕ} {StateQH : Type} (reply : List Bool)
    (out : List Bool) :
    extractReply (⟨none, 1,
      qpWork kH blk (tapeOfList reply) (fun _ => none) (fun _ => none) (fun _ => none),
      fun _ => 0, out⟩ : Cfg (kH + 7) Bool StateQH (unaryPair n blk)) =
      reply := by
  have hex : ∃ r : List Bool, qpWork kH blk (tapeOfList reply) (fun _ => none)
      (fun _ => none) (fun _ => none) (qATape kH) = tapeOfList r :=
    ⟨reply, qpWork_qATape kH blk _ _ _ _⟩
  dsimp only [extractReply]
  simp only [hex, ↓reduceDIte]
  exact tapeOfList_injective (hex.choose_spec.symm.trans (qpWork_qATape kH blk _ _ _ _))

private theorem simCore_tr_inr {kH kA n blk : ℕ} {StateQH StateA : Type}
    (QH : MultiTapePTM (kH + 7) Bool StateQH Unit) (qInit : Bool → StateQH)
    (MA' : MultiTapePTM (kA + 2) Bool StateA Unit) (next : StateA) (qH : StateQH)
    (wtA : Fin (kA + 2) → ℤ → Option Bool) (wpA : Fin (kA + 2) → ℤ)
    (cfgQH : MultiTapeMachine.Config (kH + 7) Bool StateQH Unit (unaryPair n blk)) (bit : Bool) :
    (simCoreMachine QH qInit MA').tr (Sum.inr (next, qH))
        (simEmbedQH next wtA wpA cfgQH).tapes.inputSymbol
        (simEmbedQH next wtA wpA cfgQH).tapes.workTapeSymbols
        (simEmbedQH next wtA wpA cfgQH).answerSymbols bit =
      match QH.tr qH cfgQH.tapes.inputSymbol cfgQH.tapes.workTapeSymbols
          cfgQH.answerSymbols bit with
      | .step a qSym aMove =>
        .step
          { inputTape := a.inputTape
            workTapes := fun l =>
              if hl : l.val < kH + 7 then a.workTapes ⟨l.val, hl⟩ else (none, 0)
            output := a.output
            state := some (match a.state with
              | some qH' => Sum.inr (next, qH')
              | none => Sum.inl (next, true)) } qSym aMove
      | .query op qH' => .query op (Sum.inr (next, qH')) := by
  have hsym : (fun j => (simEmbedQH next wtA wpA cfgQH).tapes.workTapeSymbols
      (embQH kH kA j)) = cfgQH.tapes.workTapeSymbols :=
    funext (simEmbedQH_workTapeSymbols next wtA wpA cfgQH)
  have hans : (simEmbedQH next wtA wpA cfgQH).answerSymbols = cfgQH.answerSymbols := rfl
  have hinp : (simEmbedQH next wtA wpA cfgQH).tapes.inputSymbol = cfgQH.tapes.inputSymbol := rfl
  dsimp only [simCoreMachine]
  rw [hsym, hans, hinp]

private theorem simCore_tr_inl {kH kA n blk : ℕ} {StateQH StateA : Type}
    (QH : MultiTapePTM (kH + 7) Bool StateQH Unit) (qInit : Bool → StateQH)
    (MA' : MultiTapePTM (kA + 2) Bool StateA Unit) (qA : StateA) (side : Bool)
    (cfgA : MultiTapeMachine.Config (kA + 2) Bool StateA Unit (unaryPair n blk))
    (ch : Unit → MultiTapeMachine.Channel Bool) (bit : Bool)
    (hA_indep : ∀ q inp₁ inp₂ work ans bit,
      MA'.tr q inp₁ work ans bit = MA'.tr q inp₂ work ans bit) :
    (simCoreMachine QH qInit MA').tr (Sum.inl (qA, side))
        (simEmbedMA (kH := kH) (StateQH := StateQH) side cfgA ch).tapes.inputSymbol
        (simEmbedMA (kH := kH) (StateQH := StateQH) side cfgA ch).tapes.workTapeSymbols
        (simEmbedMA (kH := kH) (StateQH := StateQH) side cfgA ch).answerSymbols bit =
      match MA'.tr qA cfgA.tapes.inputSymbol cfgA.tapes.workTapeSymbols
          cfgA.answerSymbols bit with
      | .step a qSym aMove =>
        .step
          { inputTape := 0
            workTapes := fun l =>
              if l.val = kH + 5 then
                match qSym () with
                | none => (none, 0)
                | some b => (some (some b), 1)
              else if l.val = kH + 3 ∨ l.val = kH + 4 then (none, aMove ())
              else if he : kH + 7 ≤ l.val then
                a.workTapes ⟨l.val - (kH + 7), by
                  have := l.isLt; dsimp only [statelessHandlerSimK] at *; omega⟩
              else (none, 0)
            output := a.output
            state := a.state.map fun qA' =>
              Sum.inl (qA', nextSide side (originTape (cfgA.channels ()).answerPos) (aMove ())) }
          (fun _ => none) (fun _ => 0)
      | .query _ next =>
        .step (Turing.Action.idle (some (Sum.inr (next, qInit side))))
          (fun _ => none) (fun _ => 0) := by
  have hwork :
      (fun j =>
        (simEmbedMA (kH := kH) (StateQH := StateQH) side cfgA ch).tapes.workTapeSymbols
          (embA kH kA j)) = cfgA.tapes.workTapeSymbols :=
    funext (simEmbedMA_workTapeSymbols_embA side cfgA ch)
  have hans : (fun (_ : Unit) =>
      (simEmbedMA (kH := kH) (StateQH := StateQH) side cfgA ch).tapes.workTapeSymbols
        (tATape kH kA)) = cfgA.answerSymbols :=
    funext fun _ => simEmbedMA_workTapeSymbols_tATape side cfgA ch
  have horig : (simEmbedMA (kH := kH) (StateQH := StateQH) side cfgA ch).tapes.workTapeSymbols
      (tOrigin kH kA) = originTape (cfgA.channels ()).answerPos :=
    simEmbedMA_workTapeSymbols_tOrigin side cfgA ch
  dsimp only [simCoreMachine]
  rw [hwork, hans, horig, hA_indep qA none cfgA.tapes.inputSymbol]

private theorem simEmbedQH_qpWork_apply {kH kA : ℕ} (blk : ℕ)
    (a q : ℤ → Option Bool) (wtA : Fin (kA + 2) → ℤ → Option Bool)
    (l : Fin (statelessHandlerSimK kH kA)) :
    (if hl : l.val < kH + 7 then
      qpWork kH blk a q (fun _ => none) (fun _ => none) ⟨l.val, hl⟩
    else wtA ⟨l.val - (kH + 7), by have := l.isLt; dsimp only [statelessHandlerSimK] at *; omega⟩) =
      if l.val = kH + 3 then a
      else if l.val = kH + 4 then originTape
      else if l.val = kH + 5 then q
      else if l.val = kH + 6 then tapeOfList (delimit (encUnary blk))
      else if he : kH + 7 ≤ l.val then
        wtA ⟨l.val - (kH + 7), by have := l.isLt; dsimp only [statelessHandlerSimK] at *; omega⟩
      else fun _ => none := by
  by_cases hl : l.val < kH + 7
  · simp only [hl, ↓reduceDIte, show ¬ kH + 7 ≤ l.val by omega]
    by_cases h3 : l.val = kH + 3
    · simp [h3, qpWork]
    · by_cases h4 : l.val = kH + 4
      · simp [h4, qpWork]
      · by_cases h5 : l.val = kH + 5
        · simp [h5, qpWork]
        · by_cases h6 : l.val = kH + 6
          · simp [h6, qpWork]
          · simp [h6, h5, h4, h3, qpWork]
  · simp [hl, show ¬ l.val = kH + 3 by omega, show ¬ l.val = kH + 4 by omega,
      show ¬ l.val = kH + 5 by omega, show ¬ l.val = kH + 6 by omega,
      show kH + 7 ≤ l.val by omega]

private theorem simEmbedQH_qpPos_apply {kH kA : ℕ} (aPos qLen : ℤ)
    (wpA : Fin (kA + 2) → ℤ) (l : Fin (statelessHandlerSimK kH kA)) :
    (if hl : l.val < kH + 7 then
      qpPos kH aPos qLen 0 0 ⟨l.val, hl⟩
    else wpA ⟨l.val - (kH + 7), by have := l.isLt; dsimp only [statelessHandlerSimK] at *; omega⟩) =
      if l.val = kH + 3 then aPos
      else if l.val = kH + 4 then aPos
      else if l.val = kH + 5 then qLen
      else if he : kH + 7 ≤ l.val then
        wpA ⟨l.val - (kH + 7), by have := l.isLt; dsimp only [statelessHandlerSimK] at *; omega⟩
      else 0 := by
  by_cases hl : l.val < kH + 7
  · simp only [hl, ↓reduceDIte, show ¬ kH + 7 ≤ l.val by omega]
    by_cases h3 : l.val = kH + 3
    · simp [h3, qpPos]
    · by_cases h4 : l.val = kH + 4
      · simp [h4, qpPos]
      · by_cases h5 : l.val = kH + 5
        · simp [h5, qpPos]
        · simp [h5, h4, h3, qpPos]
  · simp [hl, show ¬ l.val = kH + 3 by omega, show ¬ l.val = kH + 4 by omega,
      show ¬ l.val = kH + 5 by omega, show kH + 7 ≤ l.val by omega]

private theorem simCore_inQueryPhase_init {kH kA n blk : ℕ} {StateQH StateA : Type}
    (side : Bool) (cfgA : MultiTapeMachine.Config (kA + 2) Bool StateA Unit (unaryPair n blk))
    (ch : Unit → MultiTapeMachine.Channel Bool) (next : StateA) (qInit : StateQH) :
    ((simEmbedMA (kH := kH) (StateQH := StateQH) side cfgA ch).step
        (Turing.Action.idle (some (Sum.inr (next, qInit)))) (fun _ => none) (fun _ => 0)) =
      simEmbedQH next cfgA.tapes.workTapes cfgA.tapes.workTapePos
        { tapes := ⟨some qInit, 1, qpWork kH blk (tapeOfList (cfgA.channels ()).answer)
              (tapeOfList (cfgA.channels ()).queryBuffer) (fun _ => none) (fun _ => none),
            qpPos kH (cfgA.channels ()).answerPos (cfgA.channels ()).queryBuffer.length 0 0,
            cfgA.tapes.output⟩
          channels := ch } := by
  refine MultiTapeMachine.Config.ext
    (Cfg.ext rfl rfl (funext fun l => ?_) (funext fun l => ?_)
      (by simp [MultiTapeMachine.Config.step, Turing.Action.apply, Turing.Action.idle,
        simEmbedMA, simEmbedQH]))
    (funext fun op => by simp [MultiTapeMachine.Config.step, simEmbedMA, simEmbedQH])
  · simpa [MultiTapeMachine.Config.step, Turing.Action.apply, Turing.Action.idle,
      simEmbedMA, simEmbedQH] using
      (simEmbedQH_qpWork_apply blk _ _ cfgA.tapes.workTapes l).symm
  · simpa [MultiTapeMachine.Config.step, Turing.Action.apply, Turing.Action.idle,
      simEmbedMA, simEmbedQH] using
      (simEmbedQH_qpPos_apply (cfgA.channels ()).answerPos
        (cfgA.channels ()).queryBuffer.length cfgA.tapes.workTapePos l).symm

private theorem simEmbedQH_after_qp {kH kA n blk : ℕ} {StateQH StateA : Type}
    (next : StateA) (cfgA : MultiTapeMachine.Config (kA + 2) Bool StateA Unit (unaryPair n blk))
    (ch : Unit → MultiTapeMachine.Channel Bool) (reply : List Bool) :
    simEmbedQH next cfgA.tapes.workTapes cfgA.tapes.workTapePos
        ⟨⟨(none : Option StateQH), 1,
            qpWork kH blk (tapeOfList reply) (fun _ => none) (fun _ => none) (fun _ => none),
            fun _ => 0, cfgA.tapes.output⟩, ch⟩ =
      simEmbedMA (kH := kH) (StateQH := StateQH) true (cfgA.receive () next reply) ch := by
  refine MultiTapeMachine.Config.ext
    (Cfg.ext rfl rfl (funext fun l => ?_) (funext fun l => ?_) rfl) rfl
  · simpa [simEmbedQH, simEmbedMA, MultiTapeMachine.Config.receive, Function.update] using
      simEmbedQH_qpWork_apply blk (tapeOfList reply) (fun _ => none) cfgA.tapes.workTapes l
  · simpa [simEmbedQH, simEmbedMA, MultiTapeMachine.Config.receive, Function.update,
      show ∀ l : Fin (kH + 7), qpPos kH 0 0 0 0 l = 0 from fun l => congrFun (qpPos_zero kH) l]
      using simEmbedQH_qpPos_apply 0 0 cfgA.tapes.workTapePos l

private theorem countingOracle_query_pos {k : ℕ} {State : Type} {input : List Bool}
    {OracleState : Type} (oracle : Unit × List Bool → StateT OracleState PMF (List Bool))
    (M : MultiTapePTM k Bool State Unit) (remSteps : ℕ)
    (cfg : MultiTapeMachine.Config k Bool State Unit input) (s : OracleState)
    {q : State} (hq : cfg.tapes.state = some q) (bit : Bool) {next : State}
    (htr : M.tr q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
      cfg.answerSymbols bit = .query () next)
    {bound : ℕ}
    (hcnt : ∀ x ∈ (ProbOracleComp.runWith (countingOracle oracle)
        (M.runOracleConfigFrom (remSteps + 1) cfg) (s, 0)).support, x.2.2 ≤ bound) :
    ∃ bound', bound = bound' + 1 ∧
      ∀ p ∈ (oracle ((), (cfg.channels ()).queryBuffer) s).support,
        ∀ x ∈ (ProbOracleComp.runWith (countingOracle oracle)
          (M.runOracleConfigFrom remSteps (cfg.receive () next p.1)) (p.2, 0)).support,
          x.2.2 ≤ bound' := by
  have hRun := runWith_runOracleConfigFrom_succ M (countingOracle oracle) remSteps cfg (s, 0) hq
  have step_mem : ∀ (ans : List Bool) (s' s'' : OracleState) f d,
      (ans, s') ∈ (oracle ((), (cfg.channels ()).queryBuffer) s).support →
      (f, (s'', d)) ∈ (ProbOracleComp.runWith (countingOracle oracle)
        (M.runOracleConfigFrom remSteps (cfg.receive () next ans)) (s', 0)).support →
      1 + d ≤ bound := by
    intro ans s' s'' f d hp hf
    have hshift : (f, (s'', 1 + d)) ∈ (ProbOracleComp.runWith (countingOracle oracle)
        (M.runOracleConfigFrom remSteps (cfg.receive () next ans)) (s', 1)).support :=
      (mem_support_countingOracle_shift oracle _ s' s'' 1 (1 + d) f).mpr ⟨d, rfl, hf⟩
    have hqmem : (ans, (s', 1)) ∈
        (countingOracle oracle ((), (cfg.channels ()).queryBuffer) (s, 0)).support := by
      rw [countingOracle, PMF.mem_support_map_iff]
      exact ⟨(ans, s'), hp, rfl⟩
    have hfull : (f, (s'', 1 + d)) ∈ (ProbOracleComp.runWith (countingOracle oracle)
        (M.runOracleConfigFrom (remSteps + 1) cfg) (s, 0)).support := by
      rw [hRun, PMF.mem_support_bind_iff]
      refine ⟨bit, by simp, ?_⟩
      rw [htr]; dsimp only
      rw [PMF.mem_support_bind_iff]
      exact ⟨(ans, (s', 1)), hqmem, hshift⟩
    exact hcnt _ hfull
  obtain ⟨⟨ans₀, s₀⟩, hp₀⟩ := PMF.support_nonempty (oracle ((), (cfg.channels ()).queryBuffer) s)
  obtain ⟨⟨f₀, st₀, d₀⟩, hf₀⟩ :=
    PMF.support_nonempty (ProbOracleComp.runWith (countingOracle oracle)
      (M.runOracleConfigFrom remSteps (cfg.receive () next ans₀)) (s₀, 0))
  have hpos : 1 + d₀ ≤ bound := step_mem ans₀ s₀ st₀ f₀ d₀ hp₀ hf₀
  refine ⟨bound - 1, by omega, fun ⟨ans, s'⟩ hp ⟨f, st, d⟩ hf => ?_⟩
  have := step_mem ans s' st f d hp hf
  dsimp only
  omega

private theorem mem_support_runOracleConfigFrom_step {k : ℕ}
    {State Operation OracleState : Type} [DecidableEq Operation] {input : List Bool}
    (M : MultiTapePTM k Bool State Operation)
    (oracle : Operation × List Bool → StateT OracleState PMF (List Bool))
    (rem : ℕ) (cfg : MultiTapeMachine.Config k Bool State Operation input) (s : OracleState)
    {q : State} (hq : cfg.tapes.state = some q) (bit : Bool)
    {a : Turing.Action k Bool State} {qSym : Operation → Option Bool}
    {aMove : Operation → SignType}
    (htr : M.tr q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols bit =
      .step a qSym aMove)
    {res : MultiTapeMachine.Config k Bool State Operation input × OracleState}
    (hres : res ∈ (ProbOracleComp.runWith oracle
      (M.runOracleConfigFrom rem (cfg.step a qSym aMove)) s).support) :
    res ∈ (ProbOracleComp.runWith oracle (M.runOracleConfigFrom (rem + 1) cfg) s).support := by
  rw [runWith_runOracleConfigFrom_succ M oracle rem cfg s hq, PMF.mem_support_bind_iff]
  exact ⟨bit, by simp, by simpa [htr] using hres⟩

private theorem simCore_inQueryPhase_step {kH kA n blk : ℕ} {StateQH StateA : Type}
    (QH : MultiTapePTM (kH + 7) Bool StateQH Unit) (qInit : Bool → StateQH)
    (MA' : MultiTapePTM (kA + 2) Bool StateA Unit)
    {OracleState : Type} (oracle : Unit × List Bool → StateT OracleState PMF (List Bool))
    (next : StateA) (wtA : Fin (kA + 2) → ℤ → Option Bool) (wpA : Fin (kA + 2) → ℤ)
    (target : Cfg (kH + 7) Bool StateQH (unaryPair n blk) →
      (Unit → MultiTapeMachine.Channel Bool) → OracleState → PMF (List Bool × OracleState))
    (b R : ℕ) (cfgQH : MultiTapeMachine.Config (kH + 7) Bool StateQH Unit (unaryPair n blk))
    (s : OracleState) {qH : StateQH} (hst : cfgQH.tapes.state = some qH) (bit : Bool)
    (a : Turing.Action (kH + 7) Bool StateQH) (qSym : Unit → Option Bool)
    (aMove : Unit → SignType)
    (hqtr : QH.tr qH cfgQH.tapes.inputSymbol cfgQH.tapes.workTapeSymbols
      cfgQH.answerSymbols bit = .step a qSym aMove)
    (ih : ∀ cfgQH' s',
      (∀ res ∈ (ProbOracleComp.runWith oracle (QH.runOracleConfigFrom b cfgQH') s').support,
        res.1.tapes.state = none) →
      (∀ res ∈ (ProbOracleComp.runWith oracle (QH.runOracleConfigFrom b cfgQH') s').support,
        ∀ extra : ℕ,
          ((ProbOracleComp.runWith oracle ((simCoreMachine QH qInit MA').runOracleConfigFrom
              (R + extra) (simEmbedQH next wtA wpA res.1)) res.2).map
              (fun (f, s') => (f.tapes.output, s')) =
            target res.1.tapes res.1.channels res.2) ∧
          ∀ f ∈ (ProbOracleComp.runWith oracle ((simCoreMachine QH qInit MA').runOracleConfigFrom
              (R + extra) (simEmbedQH next wtA wpA res.1)) res.2).support,
            f.1.tapes.state = none) →
      ((ProbOracleComp.runWith oracle ((simCoreMachine QH qInit MA').runOracleConfigFrom
          (b + R) (simEmbedQH next wtA wpA cfgQH')) s').map
          (fun (f, s'') => (f.tapes.output, s'')) =
        (ProbOracleComp.runWith oracle (QH.runOracleConfigFrom b cfgQH') s').bind
          fun (res, s'') => target res.tapes res.channels s'') ∧
      ∀ f ∈ (ProbOracleComp.runWith oracle ((simCoreMachine QH qInit MA').runOracleConfigFrom
          (b + R) (simEmbedQH next wtA wpA cfgQH')) s').support,
        f.1.tapes.state = none)
    (hhaltQH : ∀ res ∈ (ProbOracleComp.runWith oracle
      (QH.runOracleConfigFrom (b + 1) cfgQH) s).support, res.1.tapes.state = none)
    (hcont : ∀ res ∈ (ProbOracleComp.runWith oracle
        (QH.runOracleConfigFrom (b + 1) cfgQH) s).support,
      ∀ extra : ℕ,
        ((ProbOracleComp.runWith oracle ((simCoreMachine QH qInit MA').runOracleConfigFrom
            (R + extra) (simEmbedQH next wtA wpA res.1)) res.2).map
            (fun (f, s') => (f.tapes.output, s')) = target res.1.tapes res.1.channels res.2) ∧
        ∀ f ∈ (ProbOracleComp.runWith oracle ((simCoreMachine QH qInit MA').runOracleConfigFrom
            (R + extra) (simEmbedQH next wtA wpA res.1)) res.2).support,
          f.1.tapes.state = none) :
    ((ProbOracleComp.runWith oracle ((simCoreMachine QH qInit MA').runOracleConfigFrom
        (b + R) (simEmbedQH next wtA wpA (cfgQH.step a qSym aMove))) s).map
        (fun (f, s') => (f.tapes.output, s')) =
      (ProbOracleComp.runWith oracle
        (QH.runOracleConfigFrom b (cfgQH.step a qSym aMove)) s).bind
        fun (res, s') => target res.tapes res.channels s') ∧
    ∀ f ∈ (ProbOracleComp.runWith oracle ((simCoreMachine QH qInit MA').runOracleConfigFrom
        (b + R) (simEmbedQH next wtA wpA (cfgQH.step a qSym aMove))) s).support,
      f.1.tapes.state = none := by
  have hsub : ∀ res ∈ (ProbOracleComp.runWith oracle
      (QH.runOracleConfigFrom b (cfgQH.step a qSym aMove)) s).support,
      res ∈ (ProbOracleComp.runWith oracle
        (QH.runOracleConfigFrom (b + 1) cfgQH) s).support :=
    fun _ hres => mem_support_runOracleConfigFrom_step QH oracle b cfgQH s hst bit hqtr hres
  cases hast : a.state with
  | some qH' =>
    exact ih (cfgQH.step a qSym aMove) s (fun res hres => hhaltQH res (hsub res hres))
      (fun res hres => hcont res (hsub res hres))
  | none =>
    have hnone' : (cfgQH.step a qSym aMove).tapes.state = none := by
      simp [MultiTapeMachine.Config.step, Turing.Action.apply, hast]
    have hqb : ProbOracleComp.runWith oracle
        (QH.runOracleConfigFrom b (cfgQH.step a qSym aMove)) s =
        PMF.pure (cfgQH.step a qSym aMove, s) := by
      rw [runOracleConfigFrom_none QH b _ hnone', ProbOracleComp.runWith_pure]
    have hc := hcont (cfgQH.step a qSym aMove, s) (hsub _ (by rw [hqb]; simp)) b
    rw [show R + b = b + R by omega] at hc
    rw [hqb, PMF.pure_bind]
    exact hc

private theorem simCore_inQueryPhase_query {kH kA n blk : ℕ} {StateQH StateA : Type}
    (QH : MultiTapePTM (kH + 7) Bool StateQH Unit) (qInit : Bool → StateQH)
    (MA' : MultiTapePTM (kA + 2) Bool StateA Unit)
    {OracleState : Type} (oracle : Unit × List Bool → StateT OracleState PMF (List Bool))
    (next : StateA) (wtA : Fin (kA + 2) → ℤ → Option Bool) (wpA : Fin (kA + 2) → ℤ)
    (target : Cfg (kH + 7) Bool StateQH (unaryPair n blk) →
      (Unit → MultiTapeMachine.Channel Bool) → OracleState → PMF (List Bool × OracleState))
    (b R : ℕ) (cfgQH : MultiTapeMachine.Config (kH + 7) Bool StateQH Unit (unaryPair n blk))
    (s : OracleState) {qH : StateQH} (hst : cfgQH.tapes.state = some qH) (bit : Bool)
    (op : Unit) (qH' : StateQH)
    (hqtr : QH.tr qH cfgQH.tapes.inputSymbol cfgQH.tapes.workTapeSymbols
      cfgQH.answerSymbols bit = .query op qH')
    (ih : ∀ cfgQH' s',
      (∀ res ∈ (ProbOracleComp.runWith oracle (QH.runOracleConfigFrom b cfgQH') s').support,
        res.1.tapes.state = none) →
      (∀ res ∈ (ProbOracleComp.runWith oracle (QH.runOracleConfigFrom b cfgQH') s').support,
        ∀ extra : ℕ,
          ((ProbOracleComp.runWith oracle ((simCoreMachine QH qInit MA').runOracleConfigFrom
              (R + extra) (simEmbedQH next wtA wpA res.1)) res.2).map
              (fun (f, s') => (f.tapes.output, s')) =
            target res.1.tapes res.1.channels res.2) ∧
          ∀ f ∈ (ProbOracleComp.runWith oracle ((simCoreMachine QH qInit MA').runOracleConfigFrom
              (R + extra) (simEmbedQH next wtA wpA res.1)) res.2).support,
            f.1.tapes.state = none) →
      ((ProbOracleComp.runWith oracle ((simCoreMachine QH qInit MA').runOracleConfigFrom
          (b + R) (simEmbedQH next wtA wpA cfgQH')) s').map
          (fun (f, s'') => (f.tapes.output, s'')) =
        (ProbOracleComp.runWith oracle (QH.runOracleConfigFrom b cfgQH') s').bind
          fun (res, s'') => target res.tapes res.channels s'') ∧
      ∀ f ∈ (ProbOracleComp.runWith oracle ((simCoreMachine QH qInit MA').runOracleConfigFrom
          (b + R) (simEmbedQH next wtA wpA cfgQH')) s').support,
        f.1.tapes.state = none)
    (hhaltQH : ∀ res ∈ (ProbOracleComp.runWith oracle
      (QH.runOracleConfigFrom (b + 1) cfgQH) s).support, res.1.tapes.state = none)
    (hcont : ∀ res ∈ (ProbOracleComp.runWith oracle
        (QH.runOracleConfigFrom (b + 1) cfgQH) s).support,
      ∀ extra : ℕ,
        ((ProbOracleComp.runWith oracle ((simCoreMachine QH qInit MA').runOracleConfigFrom
            (R + extra) (simEmbedQH next wtA wpA res.1)) res.2).map
            (fun (f, s') => (f.tapes.output, s')) = target res.1.tapes res.1.channels res.2) ∧
        ∀ f ∈ (ProbOracleComp.runWith oracle ((simCoreMachine QH qInit MA').runOracleConfigFrom
            (R + extra) (simEmbedQH next wtA wpA res.1)) res.2).support,
          f.1.tapes.state = none) :
    (((oracle (op, (cfgQH.channels op).queryBuffer) s).bind fun (ans, s') =>
        ProbOracleComp.runWith oracle ((simCoreMachine QH qInit MA').runOracleConfigFrom (b + R)
          (simEmbedQH next wtA wpA (cfgQH.receive op qH' ans))) s').map
        (fun (f, s') => (f.tapes.output, s')) =
      ((oracle (op, (cfgQH.channels op).queryBuffer) s).bind fun (ans, s') =>
        ProbOracleComp.runWith oracle (QH.runOracleConfigFrom b (cfgQH.receive op qH' ans)) s').bind
        fun (res, s') => target res.tapes res.channels s') ∧
    ∀ f ∈ ((oracle (op, (cfgQH.channels op).queryBuffer) s).bind fun (ans, s') =>
        ProbOracleComp.runWith oracle ((simCoreMachine QH qInit MA').runOracleConfigFrom (b + R)
          (simEmbedQH next wtA wpA (cfgQH.receive op qH' ans))) s').support,
      f.1.tapes.state = none := by
  have hR := runWith_runOracleConfigFrom_succ QH oracle b cfgQH s hst
  have hper : ∀ p ∈ (oracle (op, (cfgQH.channels op).queryBuffer) s).support,
      ((ProbOracleComp.runWith oracle ((simCoreMachine QH qInit MA').runOracleConfigFrom (b + R)
          (simEmbedQH next wtA wpA (cfgQH.receive op qH' p.1))) p.2).map
          (fun (f, s') => (f.tapes.output, s')) =
        (ProbOracleComp.runWith oracle
          (QH.runOracleConfigFrom b (cfgQH.receive op qH' p.1)) p.2).bind
          fun (res, s') => target res.tapes res.channels s') ∧
      ∀ f ∈ (ProbOracleComp.runWith oracle ((simCoreMachine QH qInit MA').runOracleConfigFrom
          (b + R) (simEmbedQH next wtA wpA (cfgQH.receive op qH' p.1))) p.2).support,
        f.1.tapes.state = none := by
    intro ⟨ans, s'⟩ hp
    have hsub : ∀ res ∈ (ProbOracleComp.runWith oracle
        (QH.runOracleConfigFrom b (cfgQH.receive op qH' ans)) s').support,
        res ∈ (ProbOracleComp.runWith oracle
          (QH.runOracleConfigFrom (b + 1) cfgQH) s).support := by
      intro res hres; rw [hR, PMF.mem_support_bind_iff]
      refine ⟨bit, by simp, ?_⟩
      rw [hqtr]; dsimp only; rw [PMF.mem_support_bind_iff]
      exact ⟨(ans, s'), hp, hres⟩
    exact ih (cfgQH.receive op qH' ans) s' (fun res hres => hhaltQH res (hsub res hres))
      (fun res hres => hcont res (hsub res hres))
  refine ⟨?_, ?_⟩
  · rw [PMF.map_bind, PMF.bind_bind]
    exact PMF.bind_congr_on_support _ _ _ fun p hp => (hper p hp).1
  · intro f hf; rw [PMF.mem_support_bind_iff] at hf
    obtain ⟨p, hp, hf'⟩ := hf; exact (hper p hp).2 f hf'

private theorem simCore_inQueryPhase_some {kH kA : ℕ} {StateQH StateA : Type}
    (QH : MultiTapePTM (kH + 7) Bool StateQH Unit) (qInit : Bool → StateQH)
    (MA' : MultiTapePTM (kA + 2) Bool StateA Unit)
    {OracleState : Type} (oracle : Unit × List Bool → StateT OracleState PMF (List Bool))
    {n blk : ℕ} (next : StateA)
    (wtA : Fin (kA + 2) → ℤ → Option Bool) (wpA : Fin (kA + 2) → ℤ)
    (target : Cfg (kH + 7) Bool StateQH (unaryPair n blk) →
      (Unit → MultiTapeMachine.Channel Bool) → OracleState → PMF (List Bool × OracleState))
    (b R : ℕ) (cfgQH : MultiTapeMachine.Config (kH + 7) Bool StateQH Unit (unaryPair n blk))
    (s : OracleState) {qH : StateQH} (hst : cfgQH.tapes.state = some qH)
    (ih : ∀ (cfgQH : MultiTapeMachine.Config (kH + 7) Bool StateQH Unit (unaryPair n blk))
        (s : OracleState),
      (∀ res ∈ (ProbOracleComp.runWith oracle (QH.runOracleConfigFrom b cfgQH) s).support,
        res.1.tapes.state = none) →
      (∀ res ∈ (ProbOracleComp.runWith oracle (QH.runOracleConfigFrom b cfgQH) s).support,
        ∀ extra : ℕ,
          ((ProbOracleComp.runWith oracle ((simCoreMachine QH qInit MA').runOracleConfigFrom
              (R + extra) (simEmbedQH next wtA wpA res.1)) res.2).map
              (fun (f, s') => (f.tapes.output, s')) = target res.1.tapes res.1.channels res.2) ∧
          ∀ f ∈ (ProbOracleComp.runWith oracle ((simCoreMachine QH qInit MA').runOracleConfigFrom
              (R + extra) (simEmbedQH next wtA wpA res.1)) res.2).support,
            f.1.tapes.state = none) →
      ((ProbOracleComp.runWith oracle ((simCoreMachine QH qInit MA').runOracleConfigFrom
          (b + R) (simEmbedQH next wtA wpA cfgQH)) s).map
          (fun (f, s') => (f.tapes.output, s')) =
        (ProbOracleComp.runWith oracle (QH.runOracleConfigFrom b cfgQH) s).bind
          fun (res, s') => target res.tapes res.channels s') ∧
      ∀ f ∈ (ProbOracleComp.runWith oracle ((simCoreMachine QH qInit MA').runOracleConfigFrom
          (b + R) (simEmbedQH next wtA wpA cfgQH)) s).support,
        f.1.tapes.state = none)
    (hhaltQH : ∀ res ∈ (ProbOracleComp.runWith oracle
      (QH.runOracleConfigFrom (b + 1) cfgQH) s).support, res.1.tapes.state = none)
    (hcont : ∀ res ∈ (ProbOracleComp.runWith oracle
        (QH.runOracleConfigFrom (b + 1) cfgQH) s).support,
      ∀ extra : ℕ,
        ((ProbOracleComp.runWith oracle ((simCoreMachine QH qInit MA').runOracleConfigFrom
            (R + extra) (simEmbedQH next wtA wpA res.1)) res.2).map
            (fun (f, s') => (f.tapes.output, s')) = target res.1.tapes res.1.channels res.2) ∧
        ∀ f ∈ (ProbOracleComp.runWith oracle ((simCoreMachine QH qInit MA').runOracleConfigFrom
            (R + extra) (simEmbedQH next wtA wpA res.1)) res.2).support,
          f.1.tapes.state = none) :
    ((ProbOracleComp.runWith oracle ((simCoreMachine QH qInit MA').runOracleConfigFrom
        ((b + 1) + R) (simEmbedQH next wtA wpA cfgQH)) s).map
        (fun (f, s') => (f.tapes.output, s')) =
      (ProbOracleComp.runWith oracle (QH.runOracleConfigFrom (b + 1) cfgQH) s).bind
        fun (res, s') => target res.tapes res.channels s') ∧
    ∀ f ∈ (ProbOracleComp.runWith oracle ((simCoreMachine QH qInit MA').runOracleConfigFrom
        ((b + 1) + R) (simEmbedQH next wtA wpA cfgQH)) s).support,
      f.1.tapes.state = none := by
  have hL := runWith_runOracleConfigFrom_succ (simCoreMachine QH qInit MA') oracle (b + R)
    (simEmbedQH next wtA wpA cfgQH) s (st := Sum.inr (next, qH)) (by simp [simEmbedQH, hst])
  have hR := runWith_runOracleConfigFrom_succ QH oracle b cfgQH s hst
  rw [show b + 1 + R = (b + R) + 1 by omega]
  refine ⟨?_, ?_⟩
  · rw [hL, hR, PMF.map_bind, PMF.bind_bind]
    refine PMF.bind_congr_on_support _ _ _ fun bit _ => ?_
    rw [simCore_tr_inr]
    cases hqtr : QH.tr qH cfgQH.tapes.inputSymbol cfgQH.tapes.workTapeSymbols
        cfgQH.answerSymbols bit with
    | step a qSym aMove =>
      dsimp only; rw [simEmbedQH_step]
      exact (simCore_inQueryPhase_step QH qInit MA' oracle next wtA wpA target b R cfgQH s hst
        bit a qSym aMove hqtr ih hhaltQH hcont).1
    | query op qH' =>
      dsimp only
      exact (simCore_inQueryPhase_query QH qInit MA' oracle next wtA wpA target b R cfgQH s hst
        bit op qH' hqtr ih hhaltQH hcont).1
  · intro f hf
    rw [hL, PMF.mem_support_bind_iff] at hf
    obtain ⟨bit, _, hf'⟩ := hf
    rw [simCore_tr_inr] at hf'
    cases hqtr : QH.tr qH cfgQH.tapes.inputSymbol cfgQH.tapes.workTapeSymbols
        cfgQH.answerSymbols bit with
    | step a qSym aMove =>
      rw [hqtr] at hf'; dsimp only at hf'; rw [simEmbedQH_step] at hf'
      exact (simCore_inQueryPhase_step QH qInit MA' oracle next wtA wpA target b R cfgQH s hst
        bit a qSym aMove hqtr ih hhaltQH hcont).2 f hf'
    | query op qH' =>
      rw [hqtr] at hf'; dsimp only at hf'
      exact (simCore_inQueryPhase_query QH qInit MA' oracle next wtA wpA target b R cfgQH s hst
        bit op qH' hqtr ih hhaltQH hcont).2 f hf'

private theorem runWith_simCore_inQueryPhase {kH kA : ℕ} {StateQH StateA : Type}
    (QH : MultiTapePTM (kH + 7) Bool StateQH Unit) (qInit : Bool → StateQH)
    (MA' : MultiTapePTM (kA + 2) Bool StateA Unit)
    {OracleState : Type} (oracle : Unit × List Bool → StateT OracleState PMF (List Bool))
    {n blk : ℕ} (next : StateA)
    (wtA : Fin (kA + 2) → ℤ → Option Bool) (wpA : Fin (kA + 2) → ℤ)
    (target : Cfg (kH + 7) Bool StateQH (unaryPair n blk) →
      (Unit → MultiTapeMachine.Channel Bool) → OracleState → PMF (List Bool × OracleState))
    (b R : ℕ) (cfgQH : MultiTapeMachine.Config (kH + 7) Bool StateQH Unit (unaryPair n blk))
    (s : OracleState)
    (hhaltQH : ∀ res ∈ (ProbOracleComp.runWith oracle
      (QH.runOracleConfigFrom b cfgQH) s).support, res.1.tapes.state = none)
    (hcont : ∀ res ∈ (ProbOracleComp.runWith oracle
        (QH.runOracleConfigFrom b cfgQH) s).support,
      ∀ extra : ℕ,
        ((ProbOracleComp.runWith oracle ((simCoreMachine QH qInit MA').runOracleConfigFrom
            (R + extra) (simEmbedQH next wtA wpA res.1)) res.2).map
            (fun (f, s') => (f.tapes.output, s')) = target res.1.tapes res.1.channels res.2) ∧
        ∀ f ∈ (ProbOracleComp.runWith oracle ((simCoreMachine QH qInit MA').runOracleConfigFrom
            (R + extra) (simEmbedQH next wtA wpA res.1)) res.2).support,
          f.1.tapes.state = none) :
    ((ProbOracleComp.runWith oracle ((simCoreMachine QH qInit MA').runOracleConfigFrom
        (b + R) (simEmbedQH next wtA wpA cfgQH)) s).map
        (fun (f, s') => (f.tapes.output, s')) =
      (ProbOracleComp.runWith oracle (QH.runOracleConfigFrom b cfgQH) s).bind
        fun (res, s') => target res.tapes res.channels s') ∧
    ∀ f ∈ (ProbOracleComp.runWith oracle ((simCoreMachine QH qInit MA').runOracleConfigFrom
        (b + R) (simEmbedQH next wtA wpA cfgQH)) s).support,
      f.1.tapes.state = none := by
  induction b generalizing cfgQH s with
  | zero =>
    have hmem : (cfgQH, s) ∈ (ProbOracleComp.runWith oracle
        (QH.runOracleConfigFrom 0 cfgQH) s).support := by
      simp [MultiTapePTM.runOracleConfigFrom, MultiTapePTM.runConfigFrom,
        MultiTapeMachine.runConfigFrom, ProbOracleComp.runWith_pure]
    simpa [MultiTapePTM.runOracleConfigFrom, MultiTapePTM.runConfigFrom,
      MultiTapeMachine.runConfigFrom, ProbOracleComp.runWith_pure] using hcont (cfgQH, s) hmem 0
  | succ b ih =>
    cases hst : cfgQH.tapes.state with
    | none =>
      have hq : ProbOracleComp.runWith oracle (QH.runOracleConfigFrom (b + 1) cfgQH) s =
          PMF.pure (cfgQH, s) := by
        rw [runOracleConfigFrom_none QH (b + 1) cfgQH hst, ProbOracleComp.runWith_pure]
      have hc := hcont (cfgQH, s) (by rw [hq]; simp) (b + 1)
      rw [show R + (b + 1) = b + 1 + R by omega] at hc
      rw [hq, PMF.pure_bind]; exact hc
    | some qH =>
      exact simCore_inQueryPhase_some QH qInit MA' oracle next wtA wpA target b R cfgQH s hst
        ih hhaltQH hcont

private theorem simCore_step_branch {kH kA n blk tH tA : ℕ} {StateH StateA : Type}
    (MH : MultiTapePTM kH Bool StateH Unit) (MA' : MultiTapePTM (kA + 2) Bool StateA Unit)
    {handler : ℕ × List Bool → WordOracleComp Unit (List Bool)}
    {OracleState : Type} (oracle : Unit × List Bool → StateT OracleState PMF (List Bool))
    (hA_inp0 : ∀ q inp work ans bit a s m,
      MA'.tr q inp work ans bit = .step a s m → a.inputTape = 0)
    (remQ remSteps F' : ℕ) (side : Bool)
    (cfgA : MultiTapeMachine.Config (kA + 2) Bool StateA Unit (unaryPair n blk))
    (ch : Unit → MultiTapeMachine.Channel Bool) (s : OracleState)
    {qA : StateA} (hqA : cfgA.tapes.state = some qA) (bit : Bool)
    (a : Turing.Action (kA + 2) Bool StateA) (qSym : Unit → Option Bool) (aMove : Unit → SignType)
    (htrA : MA'.tr qA cfgA.tapes.inputSymbol cfgA.tapes.workTapeSymbols cfgA.answerSymbols bit =
      .step a qSym aMove)
    (hF' : remSteps + remQ * (1 + statelessHandlerQueryPhaseBound tH tA blk) ≤ F')
    (hpos : cfgA.tapes.inputPos = 1)
    (hqB : (cfgA.channels ()).queryBuffer.length + (remSteps + 1) ≤ tA)
    (haPos : (cfgA.channels ()).answerPos.natAbs + (remSteps + 1) ≤ tA)
    (hans : (cfgA.channels ()).answer.length ≤ tH)
    (hside : if side then 0 ≤ (cfgA.channels ()).answerPos else (cfgA.channels ()).answerPos ≤ -1)
    (hch : ∀ op, (ch op).queryBuffer = [])
    (hhaltA : ∀ final ∈ (ProbOracleComp.runWith
        (fun req st => ProbOracleComp.runWith oracle (handler (blk, req.2)) st)
        (MA'.runOracleConfigFrom (remSteps + 1) cfgA) s).support, final.1.tapes.state = none)
    (hcntA : ∀ x ∈ (ProbOracleComp.runWith
        (countingOracle (fun req st => ProbOracleComp.runWith oracle (handler (blk, req.2)) st))
        (MA'.runOracleConfigFrom (remSteps + 1) cfgA) (s, 0)).support, x.2.2 ≤ remQ)
    (ihSteps : ∀ F side
        (cfgA' : MultiTapeMachine.Config (kA + 2) Bool StateA Unit (unaryPair n blk))
        (ch : Unit → MultiTapeMachine.Channel Bool) (s : OracleState),
      remSteps + remQ * (1 + statelessHandlerQueryPhaseBound tH tA blk) ≤ F →
      cfgA'.tapes.inputPos = 1 →
      (cfgA'.channels ()).queryBuffer.length + remSteps ≤ tA →
      (cfgA'.channels ()).answerPos.natAbs + remSteps ≤ tA →
      (cfgA'.channels ()).answer.length ≤ tH →
      (if side then 0 ≤ (cfgA'.channels ()).answerPos else (cfgA'.channels ()).answerPos ≤ -1) →
      (∀ op, (ch op).queryBuffer = []) →
      (∀ final ∈ (ProbOracleComp.runWith
          (fun req st => ProbOracleComp.runWith oracle (handler (blk, req.2)) st)
          (MA'.runOracleConfigFrom remSteps cfgA') s).support, final.1.tapes.state = none) →
      (∀ x ∈ (ProbOracleComp.runWith
          (countingOracle (fun req st => ProbOracleComp.runWith oracle (handler (blk, req.2)) st))
          (MA'.runOracleConfigFrom remSteps cfgA') (s, 0)).support, x.2.2 ≤ remQ) →
      ((ProbOracleComp.runWith oracle
          ((simCoreMachine (statelessHandlerQueryPhase MH) (fun sb => Sum.inl (Sum.inl sb))
            MA').runOracleConfigFrom F (simEmbedMA side cfgA' ch)) s).map
            (fun (f, s') => (f.tapes.output, s')) =
        (ProbOracleComp.runWith
          (fun req st => ProbOracleComp.runWith oracle (handler (blk, req.2)) st)
          (MA'.runOracleConfigFrom remSteps cfgA') s).map
            (fun (f, s') => (f.tapes.output, s'))) ∧
      ∀ f ∈ (ProbOracleComp.runWith oracle
          ((simCoreMachine (statelessHandlerQueryPhase MH) (fun sb => Sum.inl (Sum.inl sb))
            MA').runOracleConfigFrom F (simEmbedMA side cfgA' ch)) s).support,
        f.1.tapes.state = none) :
    ((ProbOracleComp.runWith oracle
        ((simCoreMachine (statelessHandlerQueryPhase MH) (fun sb => Sum.inl (Sum.inl sb))
          MA').runOracleConfigFrom F'
          (simEmbedMA (nextSide side (originTape (cfgA.channels ()).answerPos) (aMove ()))
            (cfgA.step a qSym aMove) ch)) s).map (fun (f, s') => (f.tapes.output, s')) =
      (ProbOracleComp.runWith
        (fun req st => ProbOracleComp.runWith oracle (handler (blk, req.2)) st)
        (MA'.runOracleConfigFrom remSteps (cfgA.step a qSym aMove)) s).map
        (fun (f, s') => (f.tapes.output, s'))) ∧
    ∀ f ∈ (ProbOracleComp.runWith oracle
        ((simCoreMachine (statelessHandlerQueryPhase MH) (fun sb => Sum.inl (Sum.inl sb))
          MA').runOracleConfigFrom F'
          (simEmbedMA (nextSide side (originTape (cfgA.channels ()).answerPos) (aMove ()))
            (cfgA.step a qSym aMove) ch)) s).support, f.1.tapes.state = none := by
  let hOracle : Unit × List Bool → StateT OracleState PMF (List Bool) :=
    fun req st => ProbOracleComp.runWith oracle (handler (blk, req.2)) st
  have hsubH : ∀ fin ∈ (ProbOracleComp.runWith hOracle
      (MA'.runOracleConfigFrom remSteps (cfgA.step a qSym aMove)) s).support,
      fin ∈ (ProbOracleComp.runWith hOracle
        (MA'.runOracleConfigFrom (remSteps + 1) cfgA) s).support :=
    fun _ hf => mem_support_runOracleConfigFrom_step MA' hOracle remSteps cfgA s hqA bit htrA hf
  have hsubC : ∀ x ∈ (ProbOracleComp.runWith (countingOracle hOracle)
      (MA'.runOracleConfigFrom remSteps (cfgA.step a qSym aMove)) (s, 0)).support,
      x ∈ (ProbOracleComp.runWith (countingOracle hOracle)
        (MA'.runOracleConfigFrom (remSteps + 1) cfgA) (s, 0)).support :=
    fun _ hx => mem_support_runOracleConfigFrom_step MA' (countingOracle hOracle)
      remSteps cfgA (s, 0) hqA bit htrA hx
  have hqb' : ((cfgA.step a qSym aMove).channels ()).queryBuffer.length + remSteps ≤ tA := by
    simp only [MultiTapeMachine.Config.step, List.length_append]
    cases qSym () <;> simp <;> omega
  have haPos' : ((cfgA.step a qSym aMove).channels ()).answerPos.natAbs + remSteps ≤ tA := by
    simp only [MultiTapeMachine.Config.step]
    rcases aMove () with _ | _ | _ <;> simp [SignType.cast] <;> omega
  exact ihSteps F' (nextSide side (originTape (cfgA.channels ()).answerPos) (aMove ()))
    (cfgA.step a qSym aMove) ch s hF'
    (by simp [MultiTapeMachine.Config.step, Turing.Action.apply, hpos,
      hA_inp0 _ _ _ _ _ _ _ _ htrA])
    hqb' haPos' (by simpa [MultiTapeMachine.Config.step] using hans)
    (by simpa [MultiTapeMachine.Config.step] using nextSide_spec hside (aMove ()))
    hch (fun fin hf => hhaltA fin (hsubH fin hf)) (fun x hx => hcntA x (hsubC x hx))

private theorem simCore_query_cont {kH kA n blk tH tA : ℕ} {StateQH StateA : Type}
    (QH : MultiTapePTM (kH + 7) Bool StateQH Unit) (qInit : Bool → StateQH)
    (MA' : MultiTapePTM (kA + 2) Bool StateA Unit)
    {handler : ℕ × List Bool → WordOracleComp Unit (List Bool)}
    {OracleState : Type} (oracle : Unit × List Bool → StateT OracleState PMF (List Bool))
    {qBuf : List Bool} (remQ remSteps B R : ℕ)
    (cfgQH₀ : MultiTapeMachine.Config (kH + 7) Bool StateQH Unit (unaryPair n blk))
    (cfgA : MultiTapeMachine.Config (kA + 2) Bool StateA Unit (unaryPair n blk))
    (hqBufEq : (cfgA.channels ()).queryBuffer = qBuf)
    (s : OracleState) {qA : StateA} (hqA : cfgA.tapes.state = some qA) (bit : Bool) (next : StateA)
    (htrA : MA'.tr qA cfgA.tapes.inputSymbol cfgA.tapes.workTapeSymbols cfgA.answerSymbols bit =
      .query () next)
    (hR : remSteps + remQ * (1 + statelessHandlerQueryPhaseBound tH tA blk) ≤ R)
    (hpos : cfgA.tapes.inputPos = 1)
    (hqB : qBuf.length + (remSteps + 1) ≤ tA)
    (hhaltA : ∀ final ∈ (ProbOracleComp.runWith
        (fun req st => ProbOracleComp.runWith oracle (handler (blk, req.2)) st)
        (MA'.runOracleConfigFrom (remSteps + 1) cfgA) s).support, final.1.tapes.state = none)
    (hcntRec : ∀ p ∈ (ProbOracleComp.runWith oracle (handler (blk, qBuf)) s).support,
      ∀ x ∈ (ProbOracleComp.runWith
        (countingOracle (fun req st => ProbOracleComp.runWith oracle (handler (blk, req.2)) st))
        (MA'.runOracleConfigFrom remSteps (cfgA.receive () next p.1)) (p.2, 0)).support,
        x.2.2 ≤ remQ)
    (hlawQP :
      (ProbOracleComp.runWith oracle (QH.runOracleConfigFrom B cfgQH₀) s).map
          (fun (f, s') => (f.tapes, s')) =
        (ProbOracleComp.runWith oracle (handler (blk, qBuf)) s).map
          (fun (reply, s') =>
            ({ state := none, inputPos := 1,
               workTapes := qpWork kH blk (tapeOfList reply) (fun _ => none) (fun _ => none)
                 (fun _ => none),
               workTapePos := fun _ => 0, output := cfgA.tapes.output }, s')))
    (hhaltQP : ∀ final ∈ (ProbOracleComp.runWith oracle
        (QH.runOracleConfigFrom B cfgQH₀) s).support,
      ∀ op, (final.1.channels op).queryBuffer = [])
    (hlenQP : ∀ reply s₁,
      (reply, s₁) ∈ (ProbOracleComp.runWith oracle (handler (blk, qBuf)) s).support →
        reply.length ≤ tH)
    (ihQ : ∀ remSteps F side
        (cfgA' : MultiTapeMachine.Config (kA + 2) Bool StateA Unit (unaryPair n blk))
        (ch : Unit → MultiTapeMachine.Channel Bool) (s : OracleState),
      remSteps + remQ * (1 + statelessHandlerQueryPhaseBound tH tA blk) ≤ F →
      cfgA'.tapes.inputPos = 1 →
      (cfgA'.channels ()).queryBuffer.length + remSteps ≤ tA →
      (cfgA'.channels ()).answerPos.natAbs + remSteps ≤ tA →
      (cfgA'.channels ()).answer.length ≤ tH →
      (if side then 0 ≤ (cfgA'.channels ()).answerPos else (cfgA'.channels ()).answerPos ≤ -1) →
      (∀ op, (ch op).queryBuffer = []) →
      (∀ final ∈ (ProbOracleComp.runWith
          (fun req st => ProbOracleComp.runWith oracle (handler (blk, req.2)) st)
          (MA'.runOracleConfigFrom remSteps cfgA') s).support, final.1.tapes.state = none) →
      (∀ x ∈ (ProbOracleComp.runWith
          (countingOracle (fun req st => ProbOracleComp.runWith oracle (handler (blk, req.2)) st))
          (MA'.runOracleConfigFrom remSteps cfgA') (s, 0)).support, x.2.2 ≤ remQ) →
      ((ProbOracleComp.runWith oracle
          ((simCoreMachine QH qInit MA').runOracleConfigFrom F (simEmbedMA side cfgA' ch)) s).map
            (fun (f, s') => (f.tapes.output, s')) =
        (ProbOracleComp.runWith
          (fun req st => ProbOracleComp.runWith oracle (handler (blk, req.2)) st)
          (MA'.runOracleConfigFrom remSteps cfgA') s).map
            (fun (f, s') => (f.tapes.output, s'))) ∧
      ∀ f ∈ (ProbOracleComp.runWith oracle
          ((simCoreMachine QH qInit MA').runOracleConfigFrom F
            (simEmbedMA side cfgA' ch)) s).support,
        f.1.tapes.state = none) :
    ∀ res ∈ (ProbOracleComp.runWith oracle (QH.runOracleConfigFrom B cfgQH₀) s).support,
      ∀ extra : ℕ,
        ((ProbOracleComp.runWith oracle ((simCoreMachine QH qInit MA').runOracleConfigFrom
            (R + extra) (simEmbedQH next cfgA.tapes.workTapes cfgA.tapes.workTapePos res.1))
            res.2).map (fun (f, s') => (f.tapes.output, s')) =
          (ProbOracleComp.runWith
            (fun req st => ProbOracleComp.runWith oracle (handler (blk, req.2)) st)
            (MA'.runOracleConfigFrom remSteps (cfgA.receive () next (extractReply res.1.tapes)))
            res.2).map (fun (f, s'') => (f.tapes.output, s''))) ∧
        ∀ f ∈ (ProbOracleComp.runWith oracle ((simCoreMachine QH qInit MA').runOracleConfigFrom
            (R + extra) (simEmbedQH next cfgA.tapes.workTapes cfgA.tapes.workTapePos res.1))
            res.2).support,
          f.1.tapes.state = none := by
  intro ⟨fQP, s'⟩ hres extra
  have hmap : (fQP.tapes, s') ∈ ((ProbOracleComp.runWith oracle
      (QH.runOracleConfigFrom B cfgQH₀) s).map fun (f, s') => (f.tapes, s')).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨(fQP, s'), hres, rfl⟩
  rw [hlawQP, PMF.mem_support_map_iff] at hmap
  obtain ⟨⟨reply, s₁⟩, hrep, heq⟩ := hmap
  obtain ⟨htp, hs₁⟩ := Prod.mk.inj heq
  subst hs₁
  let hOracle : Unit × List Bool → StateT OracleState PMF (List Bool) :=
    fun req st => ProbOracleComp.runWith oracle (handler (blk, req.2)) st
  have hlen : reply.length ≤ tH := hlenQP reply s₁ hrep
  have hRun := runWith_runOracleConfigFrom_succ MA' hOracle remSteps cfgA s hqA
  have hsubH : ∀ fin ∈ (ProbOracleComp.runWith hOracle
      (MA'.runOracleConfigFrom remSteps (cfgA.receive () next reply)) s₁).support,
      fin ∈ (ProbOracleComp.runWith hOracle
        (MA'.runOracleConfigFrom (remSteps + 1) cfgA) s).support := by
    intro fin hf; rw [hRun, PMF.mem_support_bind_iff]
    refine ⟨bit, by simp, ?_⟩
    rw [htrA]; dsimp only [hOracle]; rw [hqBufEq, PMF.mem_support_bind_iff]
    exact ⟨(reply, s₁), hrep, hf⟩
  have hfg : fQP =
      ⟨⟨none, 1,
          qpWork kH blk (tapeOfList reply) (fun _ => none) (fun _ => none) (fun _ => none),
          fun _ => 0, cfgA.tapes.output⟩,
        fQP.channels⟩ := by cases fQP; exact MultiTapeMachine.Config.ext htp.symm rfl
  rw [hfg, simEmbedQH_after_qp (StateQH := StateQH) next cfgA fQP.channels reply,
    extractReply_qpWork]
  exact ihQ remSteps (R + extra) true (cfgA.receive () next reply) fQP.channels s₁
    (by omega) (by simp [MultiTapeMachine.Config.receive, hpos])
    (by simp [MultiTapeMachine.Config.receive]; omega)
    (by simp [MultiTapeMachine.Config.receive]; omega)
    (by simpa [MultiTapeMachine.Config.receive] using hlen)
    (by simp [MultiTapeMachine.Config.receive]) (hhaltQP (fQP, s₁) hres)
    (fun fin hf => hhaltA fin (hsubH fin hf))
    (fun x hx => hcntRec (reply, s₁) hrep x hx)

private theorem simCore_query_branch_core {kH kA n blk tH tA : ℕ}
    {StateA StateQH : Type}
    (QH : MultiTapePTM (kH + 7) Bool StateQH Unit) (qInit : Bool → StateQH)
    (MA' : MultiTapePTM (kA + 2) Bool StateA Unit)
    {handler : ℕ × List Bool → WordOracleComp Unit (List Bool)}
    {OracleState : Type} (oracle : Unit × List Bool → StateT OracleState PMF (List Bool))
    (remQ remSteps F' B R : ℕ) (hBR : B + R = F') (side : Bool)
    (cfgQH₀ : MultiTapeMachine.Config (kH + 7) Bool StateQH Unit (unaryPair n blk))
    (cfgA : MultiTapeMachine.Config (kA + 2) Bool StateA Unit (unaryPair n blk))
    (ch : Unit → MultiTapeMachine.Channel Bool) (s : OracleState)
    {qA : StateA} (hqA : cfgA.tapes.state = some qA) (bit : Bool) (next : StateA)
    (htrA : MA'.tr qA cfgA.tapes.inputSymbol cfgA.tapes.workTapeSymbols cfgA.answerSymbols bit =
      .query () next)
    (hInit : (simEmbedMA (kH := kH) (StateQH := StateQH) side cfgA ch).step
        (Turing.Action.idle (some (Sum.inr (next, qInit side)))) (fun _ => none) (fun _ => 0) =
      simEmbedQH (StateQH := StateQH) next cfgA.tapes.workTapes cfgA.tapes.workTapePos cfgQH₀)
    (hR : remSteps + remQ * (1 + statelessHandlerQueryPhaseBound tH tA blk) ≤ R)
    (hpos : cfgA.tapes.inputPos = 1)
    (hqB : (cfgA.channels ()).queryBuffer.length + (remSteps + 1) ≤ tA)
    (hhaltA : ∀ final ∈ (ProbOracleComp.runWith
        (fun req st => ProbOracleComp.runWith oracle (handler (blk, req.2)) st)
        (MA'.runOracleConfigFrom (remSteps + 1) cfgA) s).support, final.1.tapes.state = none)
    (hcntRec : ∀ p ∈ (ProbOracleComp.runWith oracle
          (handler (blk, (cfgA.channels ()).queryBuffer)) s).support,
        ∀ x ∈ (ProbOracleComp.runWith
          (countingOracle (fun req st => ProbOracleComp.runWith oracle (handler (blk, req.2)) st))
          (MA'.runOracleConfigFrom remSteps (cfgA.receive () next p.1)) (p.2, 0)).support,
          x.2.2 ≤ remQ)
    (hlawQP :
      (ProbOracleComp.runWith oracle (QH.runOracleConfigFrom B cfgQH₀) s).map
          (fun (f, s') => (f.tapes, s')) =
        (ProbOracleComp.runWith oracle (handler (blk, (cfgA.channels ()).queryBuffer)) s).map
          (fun (reply, s') =>
            ({ state := none, inputPos := 1,
               workTapes := qpWork kH blk (tapeOfList reply) (fun _ => none) (fun _ => none)
                 (fun _ => none),
               workTapePos := fun _ => 0, output := cfgA.tapes.output }, s')))
    (hhaltQP : ∀ final ∈
      (ProbOracleComp.runWith oracle (QH.runOracleConfigFrom B cfgQH₀) s).support,
      final.1.tapes.state = none ∧ ∀ op, (final.1.channels op).queryBuffer = [])
    (hlenQP : ∀ reply s₁,
      (reply, s₁) ∈ (ProbOracleComp.runWith oracle
        (handler (blk, (cfgA.channels ()).queryBuffer)) s).support → reply.length ≤ tH)
    (ihQ : ∀ remSteps F side
        (cfgA' : MultiTapeMachine.Config (kA + 2) Bool StateA Unit (unaryPair n blk))
        (ch : Unit → MultiTapeMachine.Channel Bool) (s : OracleState),
      remSteps + remQ * (1 + statelessHandlerQueryPhaseBound tH tA blk) ≤ F →
      cfgA'.tapes.inputPos = 1 →
      (cfgA'.channels ()).queryBuffer.length + remSteps ≤ tA →
      (cfgA'.channels ()).answerPos.natAbs + remSteps ≤ tA →
      (cfgA'.channels ()).answer.length ≤ tH →
      (if side then 0 ≤ (cfgA'.channels ()).answerPos else (cfgA'.channels ()).answerPos ≤ -1) →
      (∀ op, (ch op).queryBuffer = []) →
      (∀ final ∈ (ProbOracleComp.runWith
          (fun req st => ProbOracleComp.runWith oracle (handler (blk, req.2)) st)
          (MA'.runOracleConfigFrom remSteps cfgA') s).support, final.1.tapes.state = none) →
      (∀ x ∈ (ProbOracleComp.runWith
          (countingOracle (fun req st => ProbOracleComp.runWith oracle (handler (blk, req.2)) st))
          (MA'.runOracleConfigFrom remSteps cfgA') (s, 0)).support, x.2.2 ≤ remQ) →
      ((ProbOracleComp.runWith oracle
          ((simCoreMachine QH qInit MA').runOracleConfigFrom F (simEmbedMA side cfgA' ch)) s).map
            (fun (f, s') => (f.tapes.output, s')) =
        (ProbOracleComp.runWith
          (fun req st => ProbOracleComp.runWith oracle (handler (blk, req.2)) st)
          (MA'.runOracleConfigFrom remSteps cfgA') s).map
            (fun (f, s') => (f.tapes.output, s'))) ∧
      ∀ f ∈ (ProbOracleComp.runWith oracle
          ((simCoreMachine QH qInit MA').runOracleConfigFrom F
            (simEmbedMA side cfgA' ch)) s).support,
        f.1.tapes.state = none) :
    ((ProbOracleComp.runWith oracle
        ((simCoreMachine QH qInit MA').runOracleConfigFrom F'
          ((simEmbedMA (kH := kH) (StateQH := StateQH) side cfgA ch).step
            (Turing.Action.idle (some (Sum.inr (next, qInit side))))
            (fun _ => none) (fun _ => 0))) s).map (fun (f, s') => (f.tapes.output, s')) =
      ((ProbOracleComp.runWith oracle (handler (blk, (cfgA.channels ()).queryBuffer)) s).bind
        fun (ans, s') => ProbOracleComp.runWith
          (fun req st => ProbOracleComp.runWith oracle (handler (blk, req.2)) st)
          (MA'.runOracleConfigFrom remSteps (cfgA.receive () next ans)) s').map
        (fun (f, s') => (f.tapes.output, s'))) ∧
    ∀ f ∈ (ProbOracleComp.runWith oracle
        ((simCoreMachine QH qInit MA').runOracleConfigFrom F'
          ((simEmbedMA (kH := kH) (StateQH := StateQH) side cfgA ch).step
            (Turing.Action.idle (some (Sum.inr (next, qInit side))))
            (fun _ => none) (fun _ => 0))) s).support, f.1.tapes.state = none := by
  subst hBR
  let hOracle : Unit × List Bool → StateT OracleState PMF (List Bool) :=
    fun req st => ProbOracleComp.runWith oracle (handler (blk, req.2)) st
  rw [hInit]
  have hcont := simCore_query_cont QH qInit MA' oracle remQ remSteps B R cfgQH₀ cfgA
    (qBuf := (cfgA.channels ()).queryBuffer) rfl s hqA bit next htrA hR hpos hqB hhaltA hcntRec
    hlawQP (fun res hres => (hhaltQP res hres).2) hlenQP ihQ
  have hmain := runWith_simCore_inQueryPhase QH qInit MA' oracle next cfgA.tapes.workTapes
    cfgA.tapes.workTapePos
    (fun t _ s' => (ProbOracleComp.runWith hOracle
      (MA'.runOracleConfigFrom remSteps (cfgA.receive () next (extractReply t))) s').map
      (fun (f, s'') => (f.tapes.output, s'')))
    B R cfgQH₀ s (fun res hres => (hhaltQP res hres).1) hcont
  refine ⟨hmain.1.trans ?_, hmain.2⟩
  dsimp only; rw [← PMF.map_bind]
  refine congrArg (PMF.map fun (x : MultiTapeMachine.Config (kA + 2) Bool StateA Unit
      (unaryPair n blk) × OracleState) => (x.1.tapes.output, x.2)) ?_
  have hbind :
      ((ProbOracleComp.runWith oracle (QH.runOracleConfigFrom B cfgQH₀) s).bind fun x =>
        ProbOracleComp.runWith hOracle
          (MA'.runOracleConfigFrom remSteps (cfgA.receive () next (extractReply x.1.tapes)))
          x.2) =
      ((ProbOracleComp.runWith oracle (QH.runOracleConfigFrom B cfgQH₀) s).map
          fun (f, s') => (f.tapes, s')).bind fun (t, s') =>
        ProbOracleComp.runWith hOracle
          (MA'.runOracleConfigFrom remSteps (cfgA.receive () next (extractReply t))) s' := by
    rw [PMF.bind_map]; rfl
  rw [hbind, hlawQP, PMF.bind_map]
  congr 1; funext ⟨ans, s'⟩
  simp only [Function.comp_def, extractReply_qpWork]; rfl

private theorem simCore_query_branch {kH kA n blk tH tA : ℕ} {StateH StateA : Type}
    (MH : MultiTapePTM kH Bool StateH Unit) (MA' : MultiTapePTM (kA + 2) Bool StateA Unit)
    {handler : ℕ × List Bool → WordOracleComp Unit (List Bool)}
    {OracleState : Type} (oracle : Unit × List Bool → StateT OracleState PMF (List Bool))
    (htH : ∀ qBuf : List Bool, qBuf.length ≤ tA →
      ∃ tMH ≤ tH, MH.ComputesTidily (encProd encUnary Cslib.Encoding.encBits (blk, qBuf)) tMH
        (Cslib.Encoding.encBits <$> handler (blk, qBuf)))
    (remQ remSteps F' : ℕ) (side : Bool)
    (cfgA : MultiTapeMachine.Config (kA + 2) Bool StateA Unit (unaryPair n blk))
    (ch : Unit → MultiTapeMachine.Channel Bool) (s : OracleState)
    {qA : StateA} (hqA : cfgA.tapes.state = some qA) (bit : Bool) (next : StateA)
    (htrA : MA'.tr qA cfgA.tapes.inputSymbol cfgA.tapes.workTapeSymbols cfgA.answerSymbols bit =
      .query () next)
    (hF' : remSteps + remQ * (1 + statelessHandlerQueryPhaseBound tH tA blk) +
      statelessHandlerQueryPhaseBound tH tA blk ≤ F')
    (hpos : cfgA.tapes.inputPos = 1)
    (hqB : (cfgA.channels ()).queryBuffer.length + (remSteps + 1) ≤ tA)
    (haPos : (cfgA.channels ()).answerPos.natAbs + (remSteps + 1) ≤ tA)
    (hans : (cfgA.channels ()).answer.length ≤ tH)
    (hside : if side then 0 ≤ (cfgA.channels ()).answerPos else (cfgA.channels ()).answerPos ≤ -1)
    (hch : ∀ op, (ch op).queryBuffer = [])
    (hhaltA : ∀ final ∈ (ProbOracleComp.runWith
        (fun req st => ProbOracleComp.runWith oracle (handler (blk, req.2)) st)
        (MA'.runOracleConfigFrom (remSteps + 1) cfgA) s).support, final.1.tapes.state = none)
    (hcntA : ∀ x ∈ (ProbOracleComp.runWith
        (countingOracle (fun req st => ProbOracleComp.runWith oracle (handler (blk, req.2)) st))
        (MA'.runOracleConfigFrom (remSteps + 1) cfgA) (s, 0)).support, x.2.2 ≤ remQ + 1)
    (ihQ : ∀ remSteps F side
        (cfgA' : MultiTapeMachine.Config (kA + 2) Bool StateA Unit (unaryPair n blk))
        (ch : Unit → MultiTapeMachine.Channel Bool) (s : OracleState),
      remSteps + remQ * (1 + statelessHandlerQueryPhaseBound tH tA blk) ≤ F →
      cfgA'.tapes.inputPos = 1 →
      (cfgA'.channels ()).queryBuffer.length + remSteps ≤ tA →
      (cfgA'.channels ()).answerPos.natAbs + remSteps ≤ tA →
      (cfgA'.channels ()).answer.length ≤ tH →
      (if side then 0 ≤ (cfgA'.channels ()).answerPos else (cfgA'.channels ()).answerPos ≤ -1) →
      (∀ op, (ch op).queryBuffer = []) →
      (∀ final ∈ (ProbOracleComp.runWith
          (fun req st => ProbOracleComp.runWith oracle (handler (blk, req.2)) st)
          (MA'.runOracleConfigFrom remSteps cfgA') s).support, final.1.tapes.state = none) →
      (∀ x ∈ (ProbOracleComp.runWith
          (countingOracle (fun req st => ProbOracleComp.runWith oracle (handler (blk, req.2)) st))
          (MA'.runOracleConfigFrom remSteps cfgA') (s, 0)).support, x.2.2 ≤ remQ) →
      ((ProbOracleComp.runWith oracle
          ((simCoreMachine (statelessHandlerQueryPhase MH) (fun sb => Sum.inl (Sum.inl sb))
            MA').runOracleConfigFrom F (simEmbedMA side cfgA' ch)) s).map
            (fun (f, s') => (f.tapes.output, s')) =
        (ProbOracleComp.runWith
          (fun req st => ProbOracleComp.runWith oracle (handler (blk, req.2)) st)
          (MA'.runOracleConfigFrom remSteps cfgA') s).map
            (fun (f, s') => (f.tapes.output, s'))) ∧
      ∀ f ∈ (ProbOracleComp.runWith oracle
          ((simCoreMachine (statelessHandlerQueryPhase MH) (fun sb => Sum.inl (Sum.inl sb))
            MA').runOracleConfigFrom F (simEmbedMA side cfgA' ch)) s).support,
        f.1.tapes.state = none) :
    ((ProbOracleComp.runWith oracle
        ((simCoreMachine (statelessHandlerQueryPhase MH) (fun sb => Sum.inl (Sum.inl sb))
          MA').runOracleConfigFrom F'
          ((simEmbedMA (kH := kH) (StateQH := _) side cfgA ch).step
            (Turing.Action.idle (some (Sum.inr (next, Sum.inl (Sum.inl side)))))
            (fun _ => none) (fun _ => 0))) s).map (fun (f, s') => (f.tapes.output, s')) =
      ((ProbOracleComp.runWith oracle (handler (blk, (cfgA.channels ()).queryBuffer)) s).bind
        fun (ans, s') => ProbOracleComp.runWith
          (fun req st => ProbOracleComp.runWith oracle (handler (blk, req.2)) st)
          (MA'.runOracleConfigFrom remSteps (cfgA.receive () next ans)) s').map
        (fun (f, s') => (f.tapes.output, s'))) ∧
    ∀ f ∈ (ProbOracleComp.runWith oracle
        ((simCoreMachine (statelessHandlerQueryPhase MH) (fun sb => Sum.inl (Sum.inl sb))
          MA').runOracleConfigFrom F'
          ((simEmbedMA (kH := kH) (StateQH := _) side cfgA ch).step
            (Turing.Action.idle (some (Sum.inr (next, Sum.inl (Sum.inl side)))))
            (fun _ => none) (fun _ => 0))) s).support, f.1.tapes.state = none := by
  let hOracle : Unit × List Bool → StateT OracleState PMF (List Bool) :=
    fun req st => ProbOracleComp.runWith oracle (handler (blk, req.2)) st
  let B := statelessHandlerQueryPhaseBound tH tA blk
  let R := F' - B
  obtain ⟨tMH, htMH, hMH⟩ := htH (cfgA.channels ()).queryBuffer (by omega)
  obtain ⟨hlawQP, hhaltQP⟩ := runWith_statelessHandlerQueryPhase MH oracle
    (input := unaryPair n blk) (tA := tA) (out := cfgA.tapes.output) hMH htMH hans (by omega)
    (by omega) hside ch hch s
  obtain ⟨remQ', hqeq, hcntRec⟩ :=
    countingOracle_query_pos hOracle MA' remSteps cfgA s hqA bit htrA hcntA
  have hcntRec' : ∀ p ∈
      (ProbOracleComp.runWith oracle (handler (blk, (cfgA.channels ()).queryBuffer)) s).support,
      ∀ x ∈ (ProbOracleComp.runWith (countingOracle hOracle)
        (MA'.runOracleConfigFrom remSteps (cfgA.receive () next p.1)) (p.2, 0)).support,
        x.2.2 ≤ remQ := fun p hp x hx => (hcntRec p hp x hx).trans (by omega)
  exact simCore_query_branch_core (statelessHandlerQueryPhase MH)
    (fun sb => Sum.inl (Sum.inl sb)) MA' oracle remQ remSteps F' B R
    (by dsimp only [B, R]; omega) side
    { tapes := ⟨some (Sum.inl (Sum.inl side)), 1,
        qpWork kH blk (tapeOfList (cfgA.channels ()).answer)
          (tapeOfList (cfgA.channels ()).queryBuffer) (fun _ => none) (fun _ => none),
        qpPos kH (cfgA.channels ()).answerPos (cfgA.channels ()).queryBuffer.length 0 0,
        cfgA.tapes.output⟩
      channels := ch }
    cfgA ch s hqA bit next htrA
    (simCore_inQueryPhase_init (kH := kH) side cfgA ch next (Sum.inl (Sum.inl side)))
    (by dsimp only [R]; omega) hpos (by omega) hhaltA hcntRec' hlawQP hhaltQP
    (fun reply s₁ hrep => (hMH.length_output_le oracle s (by simpa using hrep)).trans htMH) ihQ

private theorem runWith_simCore_succ {kH kA n blk tH tA : ℕ} {StateH StateA : Type}
    (MH : MultiTapePTM kH Bool StateH Unit) (MA' : MultiTapePTM (kA + 2) Bool StateA Unit)
    {handler : ℕ × List Bool → WordOracleComp Unit (List Bool)}
    {OracleState : Type} (oracle : Unit × List Bool → StateT OracleState PMF (List Bool))
    (hA_indep : ∀ q inp₁ inp₂ work ans bit,
      MA'.tr q inp₁ work ans bit = MA'.tr q inp₂ work ans bit)
    (hA_inp0 : ∀ q inp work ans bit a s m,
      MA'.tr q inp work ans bit = .step a s m → a.inputTape = 0)
    (remQ remSteps F : ℕ) (side : Bool)
    (cfgA : MultiTapeMachine.Config (kA + 2) Bool StateA Unit (unaryPair n blk))
    (ch : Unit → MultiTapeMachine.Channel Bool) (s : OracleState)
    (hF : (remSteps + 1) + remQ * (1 + statelessHandlerQueryPhaseBound tH tA blk) ≤ F)
    (hpos : cfgA.tapes.inputPos = 1)
    (hqB : (cfgA.channels ()).queryBuffer.length + (remSteps + 1) ≤ tA)
    (haPos : (cfgA.channels ()).answerPos.natAbs + (remSteps + 1) ≤ tA)
    (hans : (cfgA.channels ()).answer.length ≤ tH)
    (hside : if side then 0 ≤ (cfgA.channels ()).answerPos else (cfgA.channels ()).answerPos ≤ -1)
    (hch : ∀ op, (ch op).queryBuffer = [])
    (hhaltA : ∀ final ∈ (ProbOracleComp.runWith
        (fun req st => ProbOracleComp.runWith oracle (handler (blk, req.2)) st)
        (MA'.runOracleConfigFrom (remSteps + 1) cfgA) s).support, final.1.tapes.state = none)
    (hcntA : ∀ x ∈ (ProbOracleComp.runWith
        (countingOracle (fun req st => ProbOracleComp.runWith oracle (handler (blk, req.2)) st))
        (MA'.runOracleConfigFrom (remSteps + 1) cfgA) (s, 0)).support, x.2.2 ≤ remQ)
    (ihSteps : ∀ F side
        (cfgA' : MultiTapeMachine.Config (kA + 2) Bool StateA Unit (unaryPair n blk))
        (ch : Unit → MultiTapeMachine.Channel Bool) (s : OracleState),
      remSteps + remQ * (1 + statelessHandlerQueryPhaseBound tH tA blk) ≤ F →
      cfgA'.tapes.inputPos = 1 →
      (cfgA'.channels ()).queryBuffer.length + remSteps ≤ tA →
      (cfgA'.channels ()).answerPos.natAbs + remSteps ≤ tA →
      (cfgA'.channels ()).answer.length ≤ tH →
      (if side then 0 ≤ (cfgA'.channels ()).answerPos else (cfgA'.channels ()).answerPos ≤ -1) →
      (∀ op, (ch op).queryBuffer = []) →
      (∀ final ∈ (ProbOracleComp.runWith
          (fun req st => ProbOracleComp.runWith oracle (handler (blk, req.2)) st)
          (MA'.runOracleConfigFrom remSteps cfgA') s).support, final.1.tapes.state = none) →
      (∀ x ∈ (ProbOracleComp.runWith
          (countingOracle (fun req st => ProbOracleComp.runWith oracle (handler (blk, req.2)) st))
          (MA'.runOracleConfigFrom remSteps cfgA') (s, 0)).support, x.2.2 ≤ remQ) →
      ((ProbOracleComp.runWith oracle
          ((simCoreMachine (statelessHandlerQueryPhase MH) (fun sb => Sum.inl (Sum.inl sb))
            MA').runOracleConfigFrom F (simEmbedMA side cfgA' ch)) s).map
            (fun (f, s') => (f.tapes.output, s')) =
        (ProbOracleComp.runWith
          (fun req st => ProbOracleComp.runWith oracle (handler (blk, req.2)) st)
          (MA'.runOracleConfigFrom remSteps cfgA') s).map
            (fun (f, s') => (f.tapes.output, s'))) ∧
      ∀ f ∈ (ProbOracleComp.runWith oracle
          ((simCoreMachine (statelessHandlerQueryPhase MH) (fun sb => Sum.inl (Sum.inl sb))
            MA').runOracleConfigFrom F (simEmbedMA side cfgA' ch)) s).support,
        f.1.tapes.state = none)
    (hqBr : ∀ (qA next : StateA) (bit : Bool),
      cfgA.tapes.state = some qA →
      MA'.tr qA cfgA.tapes.inputSymbol cfgA.tapes.workTapeSymbols cfgA.answerSymbols bit =
        .query () next →
      ((ProbOracleComp.runWith oracle
          ((simCoreMachine (statelessHandlerQueryPhase MH) (fun sb => Sum.inl (Sum.inl sb))
            MA').runOracleConfigFrom (F - 1)
              ((simEmbedMA (kH := kH) (StateQH := _) side cfgA ch).step
              (Turing.Action.idle (some (Sum.inr (next, Sum.inl (Sum.inl side)))))
              (fun _ => none) (fun _ => 0))) s).map (fun (f, s') => (f.tapes.output, s')) =
        ((ProbOracleComp.runWith oracle (handler (blk, (cfgA.channels ()).queryBuffer)) s).bind
          fun (ans, s') => ProbOracleComp.runWith
            (fun req st => ProbOracleComp.runWith oracle (handler (blk, req.2)) st)
            (MA'.runOracleConfigFrom remSteps (cfgA.receive () next ans)) s').map
          (fun (f, s') => (f.tapes.output, s'))) ∧
      ∀ f ∈ (ProbOracleComp.runWith oracle
          ((simCoreMachine (statelessHandlerQueryPhase MH) (fun sb => Sum.inl (Sum.inl sb))
            MA').runOracleConfigFrom (F - 1)
              ((simEmbedMA (kH := kH) (StateQH := _) side cfgA ch).step
              (Turing.Action.idle (some (Sum.inr (next, Sum.inl (Sum.inl side)))))
              (fun _ => none) (fun _ => 0))) s).support, f.1.tapes.state = none) :
    ((ProbOracleComp.runWith oracle
        ((simCoreMachine (statelessHandlerQueryPhase MH) (fun sb => Sum.inl (Sum.inl sb))
          MA').runOracleConfigFrom F (simEmbedMA side cfgA ch)) s).map
          (fun (f, s') => (f.tapes.output, s')) =
      (ProbOracleComp.runWith
        (fun req st => ProbOracleComp.runWith oracle (handler (blk, req.2)) st)
        (MA'.runOracleConfigFrom (remSteps + 1) cfgA) s).map
          (fun (f, s') => (f.tapes.output, s'))) ∧
    ∀ f ∈ (ProbOracleComp.runWith oracle
        ((simCoreMachine (statelessHandlerQueryPhase MH) (fun sb => Sum.inl (Sum.inl sb))
          MA').runOracleConfigFrom F (simEmbedMA side cfgA ch)) s).support,
      f.1.tapes.state = none := by
  let hOracle := fun (req : Unit × List Bool) st =>
    ProbOracleComp.runWith oracle (handler (blk, req.2)) st
  let core := simCoreMachine (statelessHandlerQueryPhase MH) (fun sb => Sum.inl (Sum.inl sb)) MA'
  cases hqA : cfgA.tapes.state with
  | none =>
    rw [runOracleConfigFrom_none core F _ (by simp [simEmbedMA, hqA]),
      runOracleConfigFrom_none MA' _ _ hqA, ProbOracleComp.runWith_pure,
      ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_map]
    exact ⟨rfl, fun f hf => by
      simp only [PMF.mem_support_pure_iff] at hf; rw [hf]; simp [simEmbedMA, hqA]⟩
  | some qA =>
    obtain ⟨F', hFeq⟩ : ∃ F', F = F' + 1 ∧ F' = F - 1 := ⟨F - 1, by omega, rfl⟩
    have hL := runWith_runOracleConfigFrom_succ core oracle F' (simEmbedMA side cfgA ch) s
      (st := Sum.inl (qA, side)) (by simp [simEmbedMA, hqA])
    have hR := runWith_runOracleConfigFrom_succ MA' hOracle remSteps cfgA s hqA
    rw [hFeq.1]
    refine ⟨?_, ?_⟩
    · rw [hL, hR, PMF.map_bind, PMF.map_bind]
      refine PMF.bind_congr_on_support _ _ _ fun bit _ => ?_
      rw [simCore_tr_inl (statelessHandlerQueryPhase MH) _ MA' qA side cfgA ch bit hA_indep]
      cases htrA : MA'.tr qA cfgA.tapes.inputSymbol cfgA.tapes.workTapeSymbols
          cfgA.answerSymbols bit with
      | step a qSym aMove =>
        dsimp only
        rw [simEmbedMA_step side cfgA ch hch hpos a (hA_inp0 _ _ _ _ _ _ _ _ htrA) qSym aMove]
        exact (simCore_step_branch MH MA' oracle hA_inp0 remQ remSteps F' side cfgA ch s hqA bit
          a qSym aMove htrA (by omega) hpos hqB haPos hans hside hch hhaltA hcntA ihSteps).1
      | query op next =>
        rcases op with ⟨⟩
        simpa [hFeq.2] using (hqBr qA next bit hqA htrA).1
    · intro f hf
      rw [hL, PMF.mem_support_bind_iff] at hf
      obtain ⟨bit, _, hf'⟩ := hf
      rw [simCore_tr_inl (statelessHandlerQueryPhase MH) _ MA' qA side cfgA ch bit hA_indep] at hf'
      cases htrA : MA'.tr qA cfgA.tapes.inputSymbol cfgA.tapes.workTapeSymbols
          cfgA.answerSymbols bit with
      | step a qSym aMove =>
        rw [htrA] at hf'; dsimp only at hf'
        rw [simEmbedMA_step side cfgA ch hch hpos a (hA_inp0 _ _ _ _ _ _ _ _ htrA) qSym aMove]
          at hf'
        exact (simCore_step_branch MH MA' oracle hA_inp0 remQ remSteps F' side cfgA ch s hqA bit
          a qSym aMove htrA (by omega) hpos hqB haPos hans hside hch hhaltA hcntA ihSteps).2 f hf'
      | query op next =>
        rcases op with ⟨⟩; rw [htrA] at hf'; dsimp only at hf'
        exact (hqBr qA next bit hqA htrA).2 f (by simpa [hFeq.2] using hf')

private theorem runWith_simCore_zero {kH kA n blk : ℕ} {StateH StateA : Type}
    (MH : MultiTapePTM kH Bool StateH Unit) (MA' : MultiTapePTM (kA + 2) Bool StateA Unit)
    {handler : ℕ × List Bool → WordOracleComp Unit (List Bool)}
    {OracleState : Type} (oracle : Unit × List Bool → StateT OracleState PMF (List Bool))
    (F : ℕ) (side : Bool)
    (cfgA : MultiTapeMachine.Config (kA + 2) Bool StateA Unit (unaryPair n blk))
    (ch : Unit → MultiTapeMachine.Channel Bool) (s : OracleState)
    (hhaltA : ∀ final ∈ (ProbOracleComp.runWith
        (fun req st => ProbOracleComp.runWith oracle (handler (blk, req.2)) st)
        (MA'.runOracleConfigFrom 0 cfgA) s).support, final.1.tapes.state = none) :
    ((ProbOracleComp.runWith oracle
        ((simCoreMachine (statelessHandlerQueryPhase MH) (fun sb => Sum.inl (Sum.inl sb))
          MA').runOracleConfigFrom F (simEmbedMA side cfgA ch)) s).map
          (fun (f, s') => (f.tapes.output, s')) =
      (ProbOracleComp.runWith
        (fun req st => ProbOracleComp.runWith oracle (handler (blk, req.2)) st)
        (MA'.runOracleConfigFrom 0 cfgA) s).map (fun (f, s') => (f.tapes.output, s'))) ∧
    ∀ f ∈ (ProbOracleComp.runWith oracle
        ((simCoreMachine (statelessHandlerQueryPhase MH) (fun sb => Sum.inl (Sum.inl sb))
          MA').runOracleConfigFrom F (simEmbedMA side cfgA ch)) s).support,
      f.1.tapes.state = none := by
  have hnone : cfgA.tapes.state = none := hhaltA (cfgA, s) (by
    simp [MultiTapePTM.runOracleConfigFrom, MultiTapePTM.runConfigFrom,
      MultiTapeMachine.runConfigFrom])
  let core := simCoreMachine (statelessHandlerQueryPhase MH) (fun sb => Sum.inl (Sum.inl sb)) MA'
  rw [runOracleConfigFrom_none core F (simEmbedMA side cfgA ch) (by simp [simEmbedMA, hnone]),
    ProbOracleComp.runWith_pure, MultiTapePTM.runOracleConfigFrom, MultiTapePTM.runConfigFrom,
    MultiTapeMachine.runConfigFrom, ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_map]
  exact ⟨rfl, fun f hf => by
    simp only [PMF.mem_support_pure_iff] at hf; rw [hf]; simp [simEmbedMA, hnone]⟩

private theorem runWith_simCore {kH kA : ℕ} {StateH StateA : Type}
    (MH : MultiTapePTM kH Bool StateH Unit) (MA' : MultiTapePTM (kA + 2) Bool StateA Unit)
    {handler : ℕ × List Bool → WordOracleComp Unit (List Bool)}
    {OracleState : Type} (oracle : Unit × List Bool → StateT OracleState PMF (List Bool))
    {n blk tH tA : ℕ}
    (htH : ∀ qBuf : List Bool, qBuf.length ≤ tA →
      ∃ tMH ≤ tH, MH.ComputesTidily (encProd encUnary Cslib.Encoding.encBits (blk, qBuf)) tMH
        (Cslib.Encoding.encBits <$> handler (blk, qBuf)))
    (hA_indep : ∀ q inp₁ inp₂ work ans bit,
      MA'.tr q inp₁ work ans bit = MA'.tr q inp₂ work ans bit)
    (hA_inp0 : ∀ q inp work ans bit a s m,
      MA'.tr q inp work ans bit = .step a s m → a.inputTape = 0) :
    ∀ remQ remSteps F side
      (cfgA : MultiTapeMachine.Config (kA + 2) Bool StateA Unit (unaryPair n blk))
      (ch : Unit → MultiTapeMachine.Channel Bool) (s : OracleState),
      remSteps + remQ * (1 + statelessHandlerQueryPhaseBound tH tA blk) ≤ F →
      cfgA.tapes.inputPos = 1 →
      (cfgA.channels ()).queryBuffer.length + remSteps ≤ tA →
      (cfgA.channels ()).answerPos.natAbs + remSteps ≤ tA →
      (cfgA.channels ()).answer.length ≤ tH →
      (if side then 0 ≤ (cfgA.channels ()).answerPos else (cfgA.channels ()).answerPos ≤ -1) →
      (∀ op, (ch op).queryBuffer = []) →
      (∀ final ∈ (ProbOracleComp.runWith
          (fun req st => ProbOracleComp.runWith oracle (handler (blk, req.2)) st)
          (MA'.runOracleConfigFrom remSteps cfgA) s).support, final.1.tapes.state = none) →
      (∀ x ∈ (ProbOracleComp.runWith
          (countingOracle (fun req st => ProbOracleComp.runWith oracle (handler (blk, req.2)) st))
          (MA'.runOracleConfigFrom remSteps cfgA) (s, 0)).support, x.2.2 ≤ remQ) →
      ((ProbOracleComp.runWith oracle
          ((simCoreMachine (statelessHandlerQueryPhase MH) (fun sb => Sum.inl (Sum.inl sb))
            MA').runOracleConfigFrom F (simEmbedMA side cfgA ch)) s).map
            (fun (f, s') => (f.tapes.output, s')) =
        (ProbOracleComp.runWith
          (fun req st => ProbOracleComp.runWith oracle (handler (blk, req.2)) st)
          (MA'.runOracleConfigFrom remSteps cfgA) s).map
            (fun (f, s') => (f.tapes.output, s'))) ∧
      ∀ f ∈ (ProbOracleComp.runWith oracle
          ((simCoreMachine (statelessHandlerQueryPhase MH) (fun sb => Sum.inl (Sum.inl sb))
            MA').runOracleConfigFrom F (simEmbedMA side cfgA ch)) s).support,
        f.1.tapes.state = none := by
  let hOracle : Unit × List Bool → StateT OracleState PMF (List Bool) :=
    fun req st => ProbOracleComp.runWith oracle (handler (blk, req.2)) st
  intro remQ
  induction remQ with
  | zero =>
    intro remSteps
    induction remSteps with
    | zero =>
      intro F side cfgA ch s _ _ _ _ _ _ _ hhaltA _
      exact runWith_simCore_zero MH MA' oracle F side cfgA ch s hhaltA
    | succ remSteps ihSteps =>
      intro F side cfgA ch s hF hpos hqB haPos hans hside hch hhaltA hcntA
      refine runWith_simCore_succ MH MA' oracle hA_indep hA_inp0 0 remSteps F side cfgA ch s
        hF hpos hqB haPos hans hside hch hhaltA hcntA ihSteps fun qA next bit hqA htrA => ?_
      obtain ⟨_, heq, _⟩ := countingOracle_query_pos hOracle MA' remSteps cfgA s hqA bit htrA hcntA
      omega
  | succ remQ ihQ =>
    intro remSteps
    induction remSteps with
    | zero =>
      intro F side cfgA ch s _ _ _ _ _ _ _ hhaltA _
      exact runWith_simCore_zero MH MA' oracle F side cfgA ch s hhaltA
    | succ remSteps ihSteps =>
      intro F side cfgA ch s hF hpos hqB haPos hans hside hch hhaltA hcntA
      refine runWith_simCore_succ MH MA' oracle hA_indep hA_inp0 (remQ + 1) remSteps F side
        cfgA ch s hF hpos hqB haPos hans hside hch hhaltA hcntA ihSteps
        fun qA next bit hqA htrA => ?_
      exact simCore_query_branch MH MA' oracle htH remQ remSteps (F - 1) side cfgA ch s
        hqA bit next htrA (by rw [Nat.succ_mul] at hF; omega) hpos hqB haPos hans hside hch
        hhaltA hcntA ihQ

private noncomputable def statelessHandlerSimMachine {kH kA : ℕ} {StateH StateA : Type}
    (MH : MultiTapePTM kH Bool StateH Unit) (MA : MultiTapePTM kA Bool StateA Unit) :=
  (MultiTapePTM.ofDeterministic (initSimTM kH kA)).seq
    (simCoreMachine (statelessHandlerQueryPhase MH)
      (fun sb => Sum.inl (Sum.inl sb)) MA.inputFromTape)

private theorem simStart_eq_embedMA {kH kA n blk : ℕ} {StateH StateA State₁ : Type}
    (MH : MultiTapePTM kH Bool StateH Unit) (MA : MultiTapePTM kA Bool StateA Unit) :
    MultiTapeMachine.Sequential.start
        (simCoreMachine (statelessHandlerQueryPhase MH)
          (fun sb => Sum.inl (Sum.inl sb)) MA.inputFromTape)
        ⟨(⟨none, 1,
            Function.update
              (Function.update
                (Function.update (Function.update (fun _ _ => none) (tOrigin kH kA) originTape)
                  (tVFlagA kH kA) virtualInFlag)
                (tVInA kH kA) (tapeOfList (delimit (encUnary n))))
              (tNTape kH kA) (tapeOfList (delimit (encUnary blk))),
            fun _ => 0, []⟩ : Cfg (statelessHandlerSimK kH kA) Bool State₁ (unaryPair n blk)),
          fun _ => {}⟩ =
      simEmbedMA (kH := kH) (StateQH := _) true
        (MultiTapeMachine.InputFromTape.config true
          (MA.initialConfig (delimit (encUnary n))) (unaryPair n blk) 1) (fun _ => {}) := by
  refine MultiTapeMachine.Config.ext
    (Cfg.ext rfl rfl (funext fun l => ?_) (funext fun l => ?_) rfl) rfl
  · simp only [MultiTapeMachine.Sequential.start, Cfg.withState, simEmbedMA,
      MultiTapeMachine.InputFromTape.config, MultiTapeTM.inCfg, MultiTapeMachine.initialConfig]
    by_cases he : kH + 7 ≤ l.val
    · simp only [he, ↓reduceDIte, show ¬ l.val = kH + 3 by omega,
        show ¬ l.val = kH + 4 by omega, show ¬ l.val = kH + 5 by omega,
        show ¬ l.val = kH + 6 by omega, ↓reduceIte]
      have hl_lt := l.isLt
      dsimp only [statelessHandlerSimK] at hl_lt
      simp only [tNTape, tVInA, tVFlagA, tOrigin, virtualInFlag, Function.update_apply, Fin.ext_iff]
      by_cases hIn : l.val = kH + 7 + kA
      · simp only [hIn, show kH + 7 + kA ≠ kH + 6 by omega, ↓reduceIte]
        have hidx : (⟨kH + 7 + kA - (kH + 7), by omega⟩ : Fin (kA + 2)) = Fin.natAdd kA 0 :=
          Fin.ext (by simp)
        rw [hidx, Fin.append_right]
        rfl
      · by_cases hFl : l.val = kH + 8 + kA
        · simp only [hFl, show kH + 8 + kA ≠ kH + 6 by omega, ↓reduceIte]
          have hidx : (⟨kH + 8 + kA - (kH + 7), by omega⟩ : Fin (kA + 2)) = Fin.natAdd kA 1 :=
            Fin.ext (by simp; omega)
          rw [hidx, Fin.append_right]
          split_ifs <;> [omega; rfl]
        · have hltA : l.val - (kH + 7) < kA := by omega
          have hidx : (⟨l.val - (kH + 7), by omega⟩ : Fin (kA + 2)) =
              Fin.castAdd 2 ⟨l.val - (kH + 7), hltA⟩ := Fin.ext rfl
          simp only [show l.val ≠ kH + 6 by omega, hIn, hFl, show l.val ≠ kH + 4 by omega,
            ↓reduceIte]
          rw [hidx, Fin.append_left]
          rfl
    · simp only [tOrigin, tVFlagA, tVInA, tNTape, Function.update_apply, Fin.ext_iff,
        show ¬ kH + 7 ≤ l.val by omega, ↓reduceDIte,
        show l.val ≠ kH + 7 + kA by omega, show l.val ≠ kH + 8 + kA by omega, ↓reduceIte]
      by_cases h6 : l.val = kH + 6
      · simp [h6]
      · by_cases h4 : l.val = kH + 4
        · simp [h4]
        · by_cases h3 : l.val = kH + 3
          · simp [h3]
          · by_cases h5 : l.val = kH + 5
            · simp [h5]
            · simp [h6, h4, h3, h5]
  · simp only [MultiTapeMachine.Sequential.start, Cfg.withState, simEmbedMA,
      MultiTapeMachine.InputFromTape.config, MultiTapeTM.inCfg, MultiTapeMachine.initialConfig]
    by_cases he : kH + 7 ≤ l.val
    · simp only [he, ↓reduceDIte, show ¬ l.val = kH + 3 by omega,
        show ¬ l.val = kH + 4 by omega, show ¬ l.val = kH + 5 by omega, ↓reduceIte]
      let j : Fin (kA + 2) := ⟨l.val - (kH + 7), by
        have := l.isLt; dsimp only [statelessHandlerSimK] at *; omega⟩
      change 0 = (Fin.append (fun _ : Fin kA => (0 : ℤ)) (fun _ : Fin 2 => (1 : ℤ) - 1)) j
      induction j using Fin.addCases <;> simp
    · simp only [he, ↓reduceDIte]
      split_ifs <;> rfl

private theorem inputFromTape_indep_inp0 {kA : ℕ} {StateA : Type}
    (MA : MultiTapePTM kA Bool StateA Unit) :
    (∀ q inp₁ inp₂ work ans bit,
      MA.inputFromTape.tr q inp₁ work ans bit = MA.inputFromTape.tr q inp₂ work ans bit) ∧
    (∀ q inp work ans bit a s m,
      MA.inputFromTape.tr q inp work ans bit = .step a s m → a.inputTape = 0) := by
  refine ⟨fun _ _ _ _ _ _ => rfl, fun q inp work ans bit a s m h => ?_⟩
  simp only [MultiTapeMachine.inputFromTape, Functor.map] at h
  cases htr : MA.tr q (work (Fin.natAdd kA 0)) (fun i => work (i.castAdd 2)) ans bit with
  | step a' s' m' =>
    rw [htr] at h
    dsimp only [MultiTapeMachine.InputFromTape.instruction] at h
    obtain ⟨ha, -, -⟩ := MultiTapeMachine.Action.step.inj h
    rw [← ha]; rfl
  | query op nxt => rw [htr] at h; cases h

/-- Explicit halting runtime schedule `statelessHandlerSimTime cH dH n blk tA qA` for
`statelessHandlerSimMachine` on `(n, blk)`. It has zero dependence on `kA` or `|StateA|`. -/
@[expose] def statelessHandlerSimTime (cH dH n blk tA qA : ℕ) : ℕ :=
  (6 * n + 5 * blk + 15) +
    (tA + qA * (1 + statelessHandlerQueryPhaseBound (cH * (2 * blk + tA + 3) ^ dH) tA blk))

private theorem runWith_inputFromTape_unaryPair {kA n blk tA : ℕ} {StateA : Type}
    (MA : MultiTapePTM kA Bool StateA Unit) {OS : Type}
    (orc : Unit × List Bool → StateT OS PMF (List Bool)) (st : OS) :
    ProbOracleComp.runWith orc (MA.inputFromTape.runOracleConfigFrom tA
      (MultiTapeMachine.InputFromTape.config true
        (MA.initialConfig (delimit (encUnary n))) (unaryPair n blk) 1)) st =
    (ProbOracleComp.runWith orc
      (MA.runOracleConfigFrom tA (MA.initialConfig (delimit (encUnary n)))) st).map
      (fun (f, st') =>
        (MultiTapeMachine.InputFromTape.config true f (unaryPair n blk) 1, st')) := by
  dsimp only [MultiTapePTM.runOracleConfigFrom]
  rw [MultiTapePTM.runConfigFrom_inputFromTape, ProbOracleComp.runWith_map]
  rfl

private theorem runWith_initSimTM {kH kA n blk : ℕ} {OracleState : Type}
    (oracle : Unit × List Bool → StateT OracleState PMF (List Bool)) (s : OracleState) :
    ProbOracleComp.runWith oracle
      ((MultiTapePTM.ofDeterministic (Oracle := Unit) (initSimTM kH kA)).runOracleConfigFrom
        (6 * n + 5 * blk + 15)
        ((MultiTapePTM.ofDeterministic (Oracle := Unit)
          (initSimTM kH kA)).initialConfig (unaryPair n blk))) s =
      PMF.pure
        ({ tapes := ⟨none, 1,
            Function.update (Function.update (Function.update
              (Function.update (fun _ _ => none) (tOrigin kH kA) originTape)
              (tVFlagA kH kA) virtualInFlag) (tVInA kH kA) (tapeOfList (delimit (encUnary n))))
              (tNTape kH kA) (tapeOfList (delimit (encUnary blk))),
            fun _ => 0, []⟩
           channels := fun _ => {} }, s) := by
  rw [MultiTapePTM.run_interpret_runOracleConfigFrom_ofDeterministic]
  refine congrArg (PMF.pure ·) (Prod.ext (MultiTapeMachine.Config.ext ?_ rfl) rfl)
  exact runFrom_initSimTM kH kA n blk

private theorem runWith_statelessHandlerSim {kH kA n blk cH dH tA qA : ℕ} {StateH StateA : Type}
    (MH : MultiTapePTM kH Bool StateH Unit) (MA : MultiTapePTM kA Bool StateA Unit)
    {handler : ℕ × List Bool → WordOracleComp Unit (List Bool)}
    {OracleState : Type} (oracle : Unit × List Bool → StateT OracleState PMF (List Bool))
    (hcH : ∀ qBuf : List Bool, qBuf.length ≤ tA →
      ∃ tMH ≤ cH * (2 * blk + tA + 3) ^ dH,
        MH.ComputesTidily (encProd encUnary Cslib.Encoding.encBits (blk, qBuf)) tMH
          (Cslib.Encoding.encBits <$> handler (blk, qBuf)))
    (s : OracleState)
    (hhaltA : ∀ final ∈ (ProbOracleComp.runWith
        (fun req st => ProbOracleComp.runWith oracle (handler (blk, req.2)) st)
        (MA.runOracleConfigFrom tA (MA.initialConfig (delimit (encUnary n)))) s).support,
      final.1.tapes.state = none)
    (hcntA : ∀ x ∈ (ProbOracleComp.runWith
        (countingOracle (fun req st => ProbOracleComp.runWith oracle (handler (blk, req.2)) st))
        (MA.runOracleConfigFrom tA (MA.initialConfig (delimit (encUnary n)))) (s, 0)).support,
      x.2.2 ≤ qA) :
    ((ProbOracleComp.runWith oracle ((statelessHandlerSimMachine MH MA).runOracleConfigFrom
        (statelessHandlerSimTime cH dH n blk tA qA)
        ((statelessHandlerSimMachine MH MA).initialConfig (unaryPair n blk))) s).map
        (fun (f, s') => (f.tapes.output, s')) =
      (ProbOracleComp.runWith
        (fun req st => ProbOracleComp.runWith oracle (handler (blk, req.2)) st)
        (MA.runOracleConfigFrom tA (MA.initialConfig (delimit (encUnary n)))) s).map
        (fun (f, s') => (f.tapes.output, s'))) ∧
    ∀ f ∈ (ProbOracleComp.runWith oracle ((statelessHandlerSimMachine MH MA).runOracleConfigFrom
        (statelessHandlerSimTime cH dH n blk tA qA)
        ((statelessHandlerSimMachine MH MA).initialConfig (unaryPair n blk))) s).support,
      f.1.tapes.state = none := by
  let hOracle : Unit × List Bool → StateT OracleState PMF (List Bool) :=
    fun req st => ProbOracleComp.runWith oracle (handler (blk, req.2)) st
  let cfgI := (MultiTapePTM.ofDeterministic (Oracle := Unit)
    (initSimTM kH kA)).initialConfig (unaryPair n blk)
  let cfgA := MultiTapeMachine.InputFromTape.config true
    (MA.initialConfig (delimit (encUnary n))) (unaryPair n blk) 1
  have hinit := runWith_initSimTM (kH := kH) (kA := kA) (n := n) (blk := blk) oracle s
  have hhaltIn : ∀ fin ∈ (ProbOracleComp.runWith hOracle
      (MA.inputFromTape.runOracleConfigFrom tA cfgA) s).support, fin.1.tapes.state = none := by
    intro fin hf
    rw [runWith_inputFromTape_unaryPair, PMF.mem_support_map_iff] at hf
    obtain ⟨⟨f, s'⟩, hf', rfl⟩ := hf
    exact hhaltA (f, s') hf'
  have hcntIn : ∀ x ∈ (ProbOracleComp.runWith (countingOracle hOracle)
      (MA.inputFromTape.runOracleConfigFrom tA cfgA) (s, 0)).support, x.2.2 ≤ qA := by
    intro x hx
    rw [runWith_inputFromTape_unaryPair, PMF.mem_support_map_iff] at hx
    obtain ⟨⟨f, st'⟩, hf', rfl⟩ := hx
    exact hcntA (f, st') hf'
  obtain ⟨hind, hinp0⟩ := inputFromTape_indep_inp0 MA
  have hch0 : cfgA.channels () = {} := rfl
  have hcore := runWith_simCore MH MA.inputFromTape oracle hcH hind hinp0 qA tA
    (tA + qA * (1 + statelessHandlerQueryPhaseBound (cH * (2 * blk + tA + 3) ^ dH) tA blk))
    true cfgA (fun _ => {}) s le_rfl rfl (by simp [hch0]) (by simp [hch0])
    (by simp [hch0]) (by simp [hch0]) (fun _ => rfl) hhaltIn hcntIn
  have hseq := MultiTapePTM.run_interpret_runOracleConfigFrom_seq
    (MultiTapePTM.ofDeterministic (initSimTM kH kA))
    (simCoreMachine (statelessHandlerQueryPhase MH)
      (fun sb => Sum.inl (Sum.inl sb)) MA.inputFromTape)
    oracle cfgI (6 * n + 5 * blk + 15)
    (tA + qA * (1 + statelessHandlerQueryPhaseBound (cH * (2 * blk + tA + 3) ^ dH) tA blk)) s
    (by dsimp only [cfgI]; rw [hinit]; simp)
    (by
      rintro ⟨res, s'⟩ hr
      rw [hinit, PMF.mem_support_pure_iff] at hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr
      dsimp only
      rw [simStart_eq_embedMA MH MA]
      exact hcore.2)
  change _ ∧ _
  rw [show statelessHandlerSimTime cH dH n blk tA qA =
      (6 * n + 5 * blk + 15) + (tA + qA *
        (1 + statelessHandlerQueryPhaseBound (cH * (2 * blk + tA + 3) ^ dH) tA blk)) from rfl]
  have hleft : MultiTapeMachine.Sequential.left
      (simCoreMachine (statelessHandlerQueryPhase MH)
        (fun sb => Sum.inl (Sum.inl sb)) MA.inputFromTape)
      cfgI = (statelessHandlerSimMachine MH MA).initialConfig (unaryPair n blk) := rfl
  dsimp only [statelessHandlerSimMachine] at hleft ⊢
  rw [← hleft, hseq, hinit, PMF.pure_bind, simStart_eq_embedMA MH MA, PMF.map_comp]
  refine ⟨?_, ?_⟩
  · have hlaw := hcore.1
    rw [runWith_inputFromTape_unaryPair, PMF.map_comp] at hlaw
    exact hlaw
  · intro f hf
    rw [PMF.mem_support_map_iff] at hf
    obtain ⟨⟨x, s'⟩, hx, rfl⟩ := hf
    simpa [MultiTapeMachine.Sequential.right] using hcore.2 (x, s') hx

end SimMachine

private theorem exists_statelessHandlerSim_tidy {kH kA : ℕ} {StateH StateA : Type}
    [Finite StateH] [Finite StateA]
    (MH : MultiTapePTM kH Bool StateH Unit) (MA : MultiTapePTM kA Bool StateA Unit) :
    ∃ (StateSim : Type) (_ : Finite StateSim)
      (Msim : MultiTapePTM (statelessHandlerSimK kH kA) Bool StateSim Unit),
      ∀ {n blk cH dH tA qA : ℕ} {handler : ℕ × List Bool → WordOracleComp Unit (List Bool)}
        {OracleState : Type} (oracle : Unit × List Bool → StateT OracleState PMF (List Bool)),
        (∀ qBuf : List Bool, qBuf.length ≤ tA →
          ∃ tMH ≤ cH * (2 * blk + tA + 3) ^ dH,
            MH.ComputesTidily (encProd encUnary Cslib.Encoding.encBits (blk, qBuf)) tMH
              (Cslib.Encoding.encBits <$> handler (blk, qBuf))) →
        ∀ s : OracleState,
          (∀ final ∈ (ProbOracleComp.runWith
              (fun req st => ProbOracleComp.runWith oracle (handler (blk, req.2)) st)
              (MA.runOracleConfigFrom tA (MA.initialConfig (delimit (encUnary n)))) s).support,
            final.1.tapes.state = none) →
          (∀ a s' cnt, (a, (s', cnt)) ∈ (ProbOracleComp.runWith
              (countingOracle (fun req st =>
                ProbOracleComp.runWith oracle (handler (blk, req.2)) st))
              (MA.runOracleConfigFrom tA (MA.initialConfig (delimit (encUnary n))))
              (s, 0)).support →
            cnt ≤ qA) →
          ((ProbOracleComp.runWith oracle (Msim.runOracleConfigFrom
              (statelessHandlerSimTime cH dH n blk tA qA)
              (Msim.initialConfig (encProd encUnary encUnary (n, blk)))) s).map
              (fun (f, s') => (f.tapes.output, s')) =
            (ProbOracleComp.runWith
              (fun req st => ProbOracleComp.runWith oracle (handler (blk, req.2)) st)
              (MA.runOracleConfigFrom tA (MA.initialConfig (delimit (encUnary n)))) s).map
              (fun (f, s') => (f.tapes.output, s'))) ∧
          ∀ f ∈ (ProbOracleComp.runWith oracle (Msim.runOracleConfigFrom
              (statelessHandlerSimTime cH dH n blk tA qA)
              (Msim.initialConfig (encProd encUnary encUnary (n, blk)))) s).support,
            f.1.tapes.state = none := by
  refine ⟨_, inferInstance, statelessHandlerSimMachine MH MA, ?_⟩
  intro n blk cH dH tA qA handler OracleState oracle hcH s hhaltA hcntA
  let Q : List Bool → Prop := fun inp =>
    ((ProbOracleComp.runWith oracle ((statelessHandlerSimMachine MH MA).runOracleConfigFrom
        (statelessHandlerSimTime cH dH n blk tA qA)
        ((statelessHandlerSimMachine MH MA).initialConfig inp)) s).map
        (fun (f, s') => (f.tapes.output, s')) =
      (ProbOracleComp.runWith
        (fun req st => ProbOracleComp.runWith oracle (handler (blk, req.2)) st)
        (MA.runOracleConfigFrom tA (MA.initialConfig (delimit (encUnary n)))) s).map
        (fun (f, s') => (f.tapes.output, s'))) ∧
    ∀ f ∈ (ProbOracleComp.runWith oracle ((statelessHandlerSimMachine MH MA).runOracleConfigFrom
        (statelessHandlerSimTime cH dH n blk tA qA)
        ((statelessHandlerSimMachine MH MA).initialConfig inp)) s).support,
      f.1.tapes.state = none
  have hpair_in : unaryPair n blk = encProd encUnary encUnary (n, blk) := by
    simp [unaryPair, Cslib.Encoding.encProd_apply]
  exact (congrArg Q hpair_in).mp (runWith_statelessHandlerSim MH MA oracle hcH s hhaltA
    fun ⟨a, s', cnt⟩ hx => hcntA a s' cnt hx)

private theorem handler_tidy_le
    {handler : ℕ × List Bool → WordOracleComp Unit (List Bool)}
    {kH : ℕ} {StateH : Type} (MH : MultiTapePTM kH Bool StateH Unit)
    {cH cMax dH dMax : ℕ} (hc : cH ≤ cMax) (hd : dH ≤ dMax) (blk T : ℕ)
    (hMH_spec : ∀ a : ℕ × List Bool,
      MH.ComputesTidily (encProd encUnary Cslib.Encoding.encBits a)
        (cH * ((encProd encUnary Cslib.Encoding.encBits a).length + 1) ^ dH)
        (Cslib.Encoding.encBits <$> handler a)) :
    ∀ qBuf : List Bool, qBuf.length ≤ T →
      ∃ tMH ≤ cMax * (2 * blk + T + 3) ^ dMax,
        MH.ComputesTidily (encProd encUnary Cslib.Encoding.encBits (blk, qBuf)) tMH
          (Cslib.Encoding.encBits <$> handler (blk, qBuf)) := by
  intro qBuf hqB
  refine ⟨cH * ((encProd encUnary Cslib.Encoding.encBits (blk, qBuf)).length + 1) ^ dH,
    ?_, hMH_spec (blk, qBuf)⟩
  have hlen :
      (encProd encUnary Cslib.Encoding.encBits (blk, qBuf)).length + 1 =
        2 * blk + 2 + qBuf.length := by
    simp [Cslib.Encoding.encProd_apply, encUnary_apply, Cslib.Encoding.encBits_apply,
      length_delimit]
    omega
  rw [hlen]
  calc cH * (2 * blk + 2 + qBuf.length) ^ dH
      ≤ cMax * (2 * blk + 2 + qBuf.length) ^ dH := Nat.mul_le_mul_right _ hc
    _ ≤ cMax * (2 * blk + T + 3) ^ dH := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ ≤ cMax * (2 * blk + T + 3) ^ dMax :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hd)

/-- Machine-level simulation of a stateless probabilistic oracle handler `handler : ℕ × List Bool →
WordOracleComp Unit (List Bool)`: given a strict oracle-PPT certificate for `handler`, yields fixed
constants `(cH, dH)` such that any finite-control machine `MA` on `encUnary n` is simulated
against `handler` on `(n, blk)` within `statelessHandlerSimTime cMax dMax n blk tA qA` steps
(for any `cMax ≥ cH`, `dMax ≥ dH`), with zero dependence on `MA`'s tape count or state space. -/
theorem exists_statelessHandlerSim
    {handler : ℕ × List Bool → WordOracleComp Unit (List Bool)}
    (hh : IsOraclePPTOn (encProd encUnary Cslib.Encoding.encBits) Cslib.Encoding.encBits handler) :
    ∃ cH dH : ℕ, ∀ {cMax dMax : ℕ}, cH ≤ cMax → dH ≤ dMax →
      ∀ {kA : ℕ} {StateA : Type} [Finite StateA] (MA : MultiTapePTM kA Bool StateA Unit),
        ∃ (kSim : ℕ) (StateSim : Type) (_ : Finite StateSim)
          (Msim : MultiTapePTM kSim Bool StateSim Unit),
          ∀ {n blk tA qA : ℕ} {OracleState : Type}
            (oracle : Unit × List Bool → StateT OracleState PMF (List Bool)) (s : OracleState),
            (∀ final ∈ (ProbOracleComp.runWith
                (fun req st => ProbOracleComp.runWith oracle (handler (blk, req.2)) st)
                (MA.runOracleConfigFrom tA (MA.initialConfig (delimit (encUnary n)))) s).support,
              final.1.tapes.state = none) →
            (∀ a s' cnt, (a, (s', cnt)) ∈ (ProbOracleComp.runWith
                (countingOracle (fun req st =>
                  ProbOracleComp.runWith oracle (handler (blk, req.2)) st))
                (MA.runOracleConfigFrom tA (MA.initialConfig (delimit (encUnary n))))
                (s, 0)).support →
              cnt ≤ qA) →
            ((ProbOracleComp.runWith oracle (Msim.runOracleConfigFrom
                (statelessHandlerSimTime cMax dMax n blk tA qA)
                (Msim.initialConfig (encProd encUnary encUnary (n, blk)))) s).map
                (fun (f, s') => (f.tapes.output, s')) =
              (ProbOracleComp.runWith
                (fun req st => ProbOracleComp.runWith oracle (handler (blk, req.2)) st)
                (MA.runOracleConfigFrom tA (MA.initialConfig (delimit (encUnary n)))) s).map
                (fun (f, s') => (f.tapes.output, s'))) ∧
            ∀ f ∈ (ProbOracleComp.runWith oracle (Msim.runOracleConfigFrom
                (statelessHandlerSimTime cMax dMax n blk tA qA)
                (Msim.initialConfig (encProd encUnary encUnary (n, blk)))) s).support,
              f.1.tapes.state = none := by
  obtain ⟨_, kH, StateH, _, MH, cH, dH, hspec⟩ := IsOraclePPTOn.oraclePhase hh
  refine ⟨cH, dH, fun {cMax dMax} hc hd {kA StateA} _ MA => ?_⟩
  obtain ⟨StateSim, hfinSim, Msim, hsim⟩ := exists_statelessHandlerSim_tidy MH MA
  exact ⟨statelessHandlerSimK kH kA, StateSim, hfinSim, Msim,
    fun {n blk tA qA OracleState} oracle s =>
      hsim oracle (handler_tidy_le MH hc hd blk tA hspec) s⟩

/-- Monotonicity of `statelessHandlerSimTime` in the block parameter `blk`, target step bound `t`,
and target query bound `q`. -/
theorem statelessHandlerSimTime_mono {cH dH n blk₁ blk₂ t₁ t₂ q₁ q₂ : ℕ}
    (hb : blk₁ ≤ blk₂) (ht : t₁ ≤ t₂) (hq : q₁ ≤ q₂) :
    statelessHandlerSimTime cH dH n blk₁ t₁ q₁ ≤ statelessHandlerSimTime cH dH n blk₂ t₂ q₂ := by
  unfold statelessHandlerSimTime statelessHandlerQueryPhaseBound
  gcongr

end Turing.MultiTapePTM
