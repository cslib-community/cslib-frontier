/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Randomized.Verdict
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.ChoiceTable
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.Space
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Streaming deterministic coin-replay on delimited pairs and choice-table bounds

`Turing.MultiTapePTM.streamReplay machine` is a deterministic multi-tape Turing machine on
`delimit x ++ w` that decodes the framed instance `x` onto a work tape in `3 * |x| + 3` steps and
then simulates `machine` on virtual input `x`, streaming one coin bit per step from `w` (defaulting
to `false` once `w` is exhausted) and halting immediately with `[decide (output = [true])]` when
`machine` halts.

Because `streamReplay` stops reading `w` the instant `machine` halts, its running time
`3 * |x| + 3 + T` and work space `(k + 2) * (2 * (S + |x| + 1) + 1)` depend only on `|x|`, `T`,
and `S` — never on `|w|`. This bridges `BPTISP` to instance-clocked `BPTIMERAND` and, combined with
`Turing.MultiTapeNTM.runsInTime_choiceTable` and `Turing.MultiTapeNTM.runsInSpace_choiceTable`,
bridges `NTISP` to `ExistsBPTISP`.

## Main definitions

* `Turing.MultiTapePTM.StreamState`: finite control states for `streamReplay`.
* `Turing.MultiTapePTM.streamReplay`: deterministic streaming coin-replay machine.

## Main results

* `Turing.MultiTapePTM.streamReplay_spec`: halting time, output verdict, and work-space bound for
  `streamReplay`.
* `Turing.MultiTapeNTM.runsInTime_choiceTable`,
  `Turing.MultiTapeNTM.runsInSpace_choiceTable`: time and work-space bounds for
  `Turing.MultiTapeNTM.choiceTable`.
-/

public section

namespace Turing.MultiTapePTM

open Cslib MultiTapeMachine

variable {k : ℕ} {State : Type}

/-- Control states for `streamReplay`. -/
inductive StreamState (State : Type) : Type
  | mark
  | readTag
  | readBit
  | rewind
  | sim (q : State) (track : OutputSummary)
  deriving DecidableEq

instance [Finite State] : Finite (StreamState State) :=
  Finite.of_equiv (Fin 4 ⊕ (State × OutputSummary))
    { toFun
        | .inl ⟨0, _⟩ => .mark
        | .inl ⟨1, _⟩ => .readTag
        | .inl ⟨2, _⟩ => .readBit
        | .inl ⟨3, _⟩ => .rewind
        | .inr (q, tr) => .sim q tr
      invFun
        | .mark => .inl ⟨0, by decide⟩
        | .readTag => .inl ⟨1, by decide⟩
        | .readBit => .inl ⟨2, by decide⟩
        | .rewind => .inl ⟨3, by decide⟩
        | .sim q tr => .inr (q, tr)
      left_inv := fun s => by
        rcases s with ⟨i, hi⟩ | ⟨q, tr⟩
        · interval_cases i <;> rfl
        · rfl
      right_inv := fun s => by cases s <;> rfl }

private def streamVMove (dir : SignType) (vSym lMark : Option Bool) : SignType :=
  if dir = -1 ∧ lMark = some true then 0
  else if dir = 1 ∧ vSym = none ∧ lMark = none then 0
  else dir

private def streamSimAction (machine : MultiTapePTM k Bool State) (q : State)
    (track : OutputSummary) (symbol : Option Bool) (work : Fin (k + 2) → Option Bool) :
    Turing.Action (k + 2) Bool (StreamState State) :=
  let vSym := work (Fin.natAdd k 0)
  let lMark := work (Fin.natAdd k 1)
  let a := Action.emptyOracleEquiv
    (machine.tr q vSym (fun i => work (Fin.castAdd 2 i)) Empty.elim (symbol.getD false))
  let vMove := streamVMove a.inputTape vSym lMark
  let nextTrack := track.append a.output
  match a.state with
  | some q' =>
    ⟨1, Fin.append a.workTapes ![(none, vMove), (none, vMove)], none, some (.sim q' nextTrack)⟩
  | none =>
    ⟨1, Fin.append a.workTapes ![(none, vMove), (none, vMove)],
      some (decide (nextTrack == .accept)), none⟩

/-- **Deterministic streaming coin-replay machine**: on `delimit x ++ w`, decodes `x` onto work
tape `k` (with left marker on tape `k + 1`) in `3 * |x| + 3` steps, then simulates `machine` on
virtual input `x` streaming one coin bit per step from `w` (defaulting to `false` past `w`) and
halting immediately when `machine` halts with verdict `[decide (output = [true])]`. -/
def streamReplay (machine : MultiTapePTM k Bool State) :
    MultiTapeTM (k + 2) Bool (StreamState State) :=
  MultiTapeTM.ofTr .mark fun state symbol work =>
    match state with
    | .mark => ⟨0, Fin.append (fun _ => (none, 0)) ![(none, 1), (some (some true), 1)], none,
        some .readTag⟩
    | .readTag =>
      match symbol with
      | some true => ⟨1, fun _ => (none, 0), none, some .readBit⟩
      | _ => ⟨1, Fin.append (fun _ => (none, 0)) ![(none, -1), (none, -1)], none, some .rewind⟩
    | .readBit => ⟨1, Fin.append (fun _ => (none, 0)) ![(some symbol, 1), (none, 1)], none,
        some .readTag⟩
    | .rewind =>
      match work (Fin.natAdd k 1) with
      | none => ⟨0, Fin.append (fun _ => (none, 0)) ![(none, -1), (none, -1)], none, some .rewind⟩
      | some _ => ⟨0, Fin.append (fun _ => (none, 0)) ![(none, 1), (none, 1)], none,
          some (.sim machine.initial .empty)⟩
    | .sim q track => streamSimAction machine q track symbol work

private def vTapePrefix (x : List Bool) (i : ℕ) : ℤ → Option Bool :=
  fun z => if 1 ≤ z ∧ z ≤ i then x[z.toNat - 1]? else none

private def lMarkTape : ℤ → Option Bool := Function.update (fun _ => none) 0 (some true)

private def streamSetupCfg (x w : List Bool) (s : StreamState State) (ip : ℕ)
    (hip : ip < (Cslib.Encoding.delimit x ++ w).length + 2) (i : ℕ) (hp : ℤ) :
    Cfg (k + 2) Bool (StreamState State) (Cslib.Encoding.delimit x ++ w) where
  state := some s
  inputPos := ⟨ip, hip⟩
  workTapes := Fin.append (fun _ _ => none) ![vTapePrefix x i, lMarkTape]
  workTapePos := Fin.append (fun _ => 0) ![hp, hp]
  output := []

private theorem runFrom_succ_step {m : ℕ} {S : Type*} {y : List Bool} (tm : MultiTapeTM m Bool S)
    (c : Cfg m Bool S y) (t : ℕ) :
    tm.runFrom c (t + 1) = tm.runFrom (tm.step c) t := by
  rw [MultiTapeTM.runFrom, Function.iterate_succ_apply, ← MultiTapeTM.runFrom]

private theorem step_streamSetup_mark (machine : MultiTapePTM k Bool State) (x w : List Bool) :
    (streamReplay machine).step
        ((streamReplay machine).initCfg (Cslib.Encoding.delimit x ++ w)) =
      streamSetupCfg x w .readTag 1 (by simp) 0 1 := by
  rw [MultiTapeTM.step_of_state (q := .mark) rfl]
  simp only [streamReplay, MultiTapeTM.tr_ofTr]
  refine Cfg.ext rfl (by simp [MultiTapeNTM.initCfg, Cfg.init, streamSetupCfg]) ?_ ?_
    (by simp [streamSetupCfg])
  · funext l z
    induction l using Fin.addCases with
    | left j => simp [MultiTapeNTM.initCfg, Cfg.init, streamSetupCfg, Turing.Action.apply_workTapes]
    | right j =>
      fin_cases j
      · dsimp only
        simp only [MultiTapeNTM.initCfg, Cfg.init, streamSetupCfg, Turing.Action.apply_workTapes,
          Fin.append_right, Fin.zero_eta, Matrix.cons_val_zero, vTapePrefix]
        split_ifs
        · omega
        · rfl
      · simp [MultiTapeNTM.initCfg, Cfg.init, streamSetupCfg, Turing.Action.apply_workTapes,
          lMarkTape]
  · funext l
    induction l using Fin.addCases with
    | left j =>
      simp [MultiTapeNTM.initCfg, Cfg.init, streamSetupCfg, Turing.Action.apply_workTapePos]
    | right j => fin_cases j <;> simp [MultiTapeNTM.initCfg, Cfg.init, streamSetupCfg,
        Turing.Action.apply_workTapePos]

private theorem lt_delimit_append_len (x w : List Bool) {p : ℕ} (hp : p ≤ 2 * x.length + 2) :
    p < (Cslib.Encoding.delimit x ++ w).length + 2 := by
  rw [List.length_append, Cslib.Encoding.length_delimit]
  omega

private theorem streamSetupCfg_inputSymbol (x w : List Bool) (st : StreamState State) (p : ℕ)
    (hp : p < (Cslib.Encoding.delimit x ++ w).length + 2) (hp0 : p ≠ 0) (filled : ℕ) (vpos : ℤ) :
    (streamSetupCfg x w st p hp filled vpos :
        Cfg (k + 2) Bool (StreamState State) (Cslib.Encoding.delimit x ++ w)).inputSymbol =
      (Cslib.Encoding.delimit x ++ w)[p - 1]? := by
  rw [Cfg.inputSymbol_eq_inputAt, inputAt]
  simp [streamSetupCfg, hp0]

private theorem step_streamSetup_readTag_true (machine : MultiTapePTM k Bool State)
    (x w : List Bool) {i : ℕ} (hi : i < x.length) :
    (streamReplay machine).step (streamSetupCfg x w .readTag (2 * i + 1)
        (lt_delimit_append_len x w (by omega)) i (i + 1)) =
      streamSetupCfg x w .readBit (2 * i + 2)
        (lt_delimit_append_len x w (by omega)) i (i + 1) := by
  have hsym : (streamSetupCfg x w .readTag (2 * i + 1)
      (lt_delimit_append_len x w (by omega)) i (i + 1) :
      Cfg (k + 2) Bool (StreamState State) (Cslib.Encoding.delimit x ++ w)).inputSymbol =
      some true := by
    rw [streamSetupCfg_inputSymbol _ _ _ _ _ (by omega), Nat.add_sub_cancel]
    exact getElem?_delimit_append_even x w hi
  rw [MultiTapeTM.step_of_state rfl]
  simp only [streamReplay, MultiTapeTM.tr_ofTr, hsym]
  refine Cfg.ext rfl (Fin.ext (by
    simp only [streamSetupCfg, Turing.Action.apply_inputPos, ← SignType.pos_eq_one,
      val_moveInputPos_pos, List.length_append, Cslib.Encoding.length_delimit]; omega))
    (by funext l z; simp [streamSetupCfg, Turing.Action.apply_workTapes])
    (by funext l; simp [streamSetupCfg, Turing.Action.apply_workTapePos])
    (by simp [streamSetupCfg])

private theorem step_streamSetup_readBit (machine : MultiTapePTM k Bool State) (x w : List Bool)
    {i : ℕ} (hi : i < x.length) :
    (streamReplay machine).step (streamSetupCfg x w .readBit (2 * i + 2)
        (lt_delimit_append_len x w (by omega)) i (i + 1)) =
      streamSetupCfg x w .readTag (2 * (i + 1) + 1)
        (lt_delimit_append_len x w (by omega)) (i + 1) ((i + 1 : ℕ) + 1) := by
  have hsym : (streamSetupCfg x w .readBit (2 * i + 2)
      (lt_delimit_append_len x w (by omega)) i (i + 1) :
      Cfg (k + 2) Bool (StreamState State) (Cslib.Encoding.delimit x ++ w)).inputSymbol =
      some x[i] := by
    rw [streamSetupCfg_inputSymbol _ _ _ _ _ (by omega), show 2 * i + 2 - 1 = 2 * i + 1 by omega]
    exact getElem?_delimit_append_odd x w hi
  rw [MultiTapeTM.step_of_state rfl]
  simp only [streamReplay, MultiTapeTM.tr_ofTr, hsym]
  refine Cfg.ext rfl (Fin.ext (by
    simp only [streamSetupCfg, Turing.Action.apply_inputPos, ← SignType.pos_eq_one,
      val_moveInputPos_pos, List.length_append, Cslib.Encoding.length_delimit]; omega)) ?_ ?_
    (by simp [streamSetupCfg])
  · funext l z
    induction l using Fin.addCases with
    | left j => simp [streamSetupCfg, Turing.Action.apply_workTapes]
    | right j =>
      fin_cases j
      · simp only [streamSetupCfg, Turing.Action.apply_workTapes, Fin.append_right]
        change Function.update (vTapePrefix x i) ((i : ℤ) + 1) (some x[i]) z =
          vTapePrefix x (i + 1) z
        simp only [Function.update_apply, vTapePrefix]
        split_ifs with h1 h2 h3
        · subst h1
          simp [List.getElem?_eq_getElem hi]
        · omega
        · rfl
        · omega
        · omega
        · rfl
      · simp [streamSetupCfg, Turing.Action.apply_workTapes]
  · funext l
    induction l using Fin.addCases with
    | left j => simp [streamSetupCfg, Turing.Action.apply_workTapePos]
    | right j =>
      fin_cases j <;> simp [streamSetupCfg, Turing.Action.apply_workTapePos]

private theorem streamReplay_decode_loop (machine : MultiTapePTM k Bool State) (x w : List Bool) :
    ∀ i (hi : i ≤ x.length),
      (streamReplay machine).runFrom (streamSetupCfg x w .readTag 1 (by simp) 0 1) (2 * i) =
      streamSetupCfg x w .readTag (2 * i + 1)
        (lt_delimit_append_len x w (by omega)) i (i + 1) := by
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    have hstep : (streamReplay machine).runFrom
        (streamSetupCfg x w .readTag 1 (by simp) 0 1) (2 * i + 1 + 1) =
        (streamReplay machine).step ((streamReplay machine).step
          ((streamReplay machine).runFrom
            (streamSetupCfg x w .readTag 1 (by simp) 0 1) (2 * i))) := by
      rw [MultiTapeTM.runFrom_succ, MultiTapeTM.runFrom_succ]
    conv_lhs => rw [show 2 * (i + 1) = 2 * i + 1 + 1 by omega]
    rw [hstep, ih (by omega), step_streamSetup_readTag_true machine x w (by omega),
      step_streamSetup_readBit machine x w (by omega)]

private theorem step_streamSetup_endTag (machine : MultiTapePTM k Bool State) (x w : List Bool) :
    (streamReplay machine).step (streamSetupCfg x w .readTag (2 * x.length + 1)
        (lt_delimit_append_len x w (by omega)) x.length (x.length + 1)) =
      streamSetupCfg x w .rewind (2 * x.length + 2)
        (lt_delimit_append_len x w (by omega)) x.length x.length := by
  have hsym : (streamSetupCfg x w .readTag (2 * x.length + 1)
      (lt_delimit_append_len x w (by omega)) x.length (x.length + 1) :
      Cfg (k + 2) Bool (StreamState State) (Cslib.Encoding.delimit x ++ w)).inputSymbol =
      some false := by
    rw [streamSetupCfg_inputSymbol _ _ _ _ _ (by omega), Nat.add_sub_cancel]
    exact getElem?_delimit_append_end x w
  rw [MultiTapeTM.step_of_state rfl]
  simp only [streamReplay, MultiTapeTM.tr_ofTr, hsym]
  refine Cfg.ext rfl (Fin.ext (by
    simp only [streamSetupCfg, Turing.Action.apply_inputPos, ← SignType.pos_eq_one,
      val_moveInputPos_pos, List.length_append, Cslib.Encoding.length_delimit]; omega)) ?_ ?_
    (by simp [streamSetupCfg])
  · funext l z
    induction l using Fin.addCases with
    | left j => simp [streamSetupCfg, Turing.Action.apply_workTapes]
    | right j => fin_cases j <;> simp [streamSetupCfg, Turing.Action.apply_workTapes]
  · funext l
    induction l using Fin.addCases with
    | left j => simp [streamSetupCfg, Turing.Action.apply_workTapePos]
    | right j => fin_cases j <;> simp [streamSetupCfg, Turing.Action.apply_workTapePos]

private theorem step_streamSetup_rewind_pos (machine : MultiTapePTM k Bool State) (x w : List Bool)
    (d : ℕ) :
    (streamReplay machine).step (streamSetupCfg x w .rewind (2 * x.length + 2)
        (lt_delimit_append_len x w (by omega)) x.length ((d + 1 : ℕ) : ℤ)) =
      streamSetupCfg x w .rewind (2 * x.length + 2)
        (lt_delimit_append_len x w (by omega)) x.length (d : ℤ) := by
  have hmk : (streamSetupCfg x w .rewind (2 * x.length + 2)
      (lt_delimit_append_len x w (by omega)) x.length ((d + 1 : ℕ) : ℤ) :
      Cfg (k + 2) Bool (StreamState State) (Cslib.Encoding.delimit x ++ w)).workTapeSymbols
      (Fin.natAdd k 1) = none := by
    simp only [Cfg.workTapeSymbols, streamSetupCfg, lMarkTape, Fin.append_right,
      Matrix.cons_val_one, Matrix.cons_val_zero, Function.update_apply]
    split_ifs
    · omega
    · rfl
  rw [MultiTapeTM.step_of_state rfl]
  simp only [streamReplay, MultiTapeTM.tr_ofTr, hmk]
  refine Cfg.ext rfl (by simp [streamSetupCfg]) ?_ ?_ (by simp [streamSetupCfg])
  · funext l z
    induction l using Fin.addCases with
    | left j => simp [streamSetupCfg, Turing.Action.apply_workTapes]
    | right j => fin_cases j <;> simp [streamSetupCfg, Turing.Action.apply_workTapes]
  · funext l
    induction l using Fin.addCases with
    | left j => simp [streamSetupCfg, Turing.Action.apply_workTapePos]
    | right j =>
      fin_cases j
      · simp only [streamSetupCfg, Turing.Action.apply_workTapePos, Fin.append_right,
          ← SignType.neg_eq_neg_one]
        change (d : ℤ) + 1 + (-1 : ℤ) = (d : ℤ)
        omega
      · simp only [streamSetupCfg, Turing.Action.apply_workTapePos, Fin.append_right,
          ← SignType.neg_eq_neg_one]
        change (d : ℤ) + 1 + (-1 : ℤ) = (d : ℤ)
        omega

private theorem streamReplay_rewind_partial (machine : MultiTapePTM k Bool State)
    (x w : List Bool) :
    ∀ (d r : ℕ), r ≤ d →
      (streamReplay machine).runFrom (streamSetupCfg x w .rewind (2 * x.length + 2)
          (lt_delimit_append_len x w (by omega)) x.length d) r =
        streamSetupCfg x w .rewind (2 * x.length + 2)
          (lt_delimit_append_len x w (by omega)) x.length ((d - r : ℕ) : ℤ) := by
  intro d r
  induction r generalizing d with
  | zero =>
    intro _
    simp [MultiTapeTM.runFrom]
  | succ r ih =>
    intro hr
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    rw [runFrom_succ_step, step_streamSetup_rewind_pos, ih d' (by omega), Nat.succ_sub_succ]

private theorem streamReplay_rewind_loop (machine : MultiTapePTM k Bool State) (x w : List Bool)
    (d : ℕ) :
    (streamReplay machine).runFrom (streamSetupCfg x w .rewind (2 * x.length + 2)
        (lt_delimit_append_len x w (by omega)) x.length d) (d + 1) =
      streamSetupCfg x w (.sim machine.initial .empty) (2 * x.length + 2)
        (lt_delimit_append_len x w (by omega)) x.length 1 := by
  rw [MultiTapeTM.runFrom_succ, streamReplay_rewind_partial machine x w d d le_rfl, Nat.sub_self,
    MultiTapeTM.step_of_state rfl]
  have hmk : (streamSetupCfg x w .rewind (2 * x.length + 2)
      (lt_delimit_append_len x w (by omega)) x.length ((0 : ℕ) : ℤ) :
      Cfg (k + 2) Bool (StreamState State) (Cslib.Encoding.delimit x ++ w)).workTapeSymbols
      (Fin.natAdd k 1) = some true := by
    simp [Cfg.workTapeSymbols, streamSetupCfg, lMarkTape]
  simp only [streamReplay, MultiTapeTM.tr_ofTr, hmk]
  refine Cfg.ext rfl (by simp [streamSetupCfg]) ?_ ?_ (by simp [streamSetupCfg])
  · funext l z
    induction l using Fin.addCases with
    | left j => simp [streamSetupCfg, Turing.Action.apply_workTapes]
    | right j => fin_cases j <;> simp [streamSetupCfg, Turing.Action.apply_workTapes]
  · funext l
    induction l using Fin.addCases with
    | left j => simp [streamSetupCfg, Turing.Action.apply_workTapePos]
    | right j => fin_cases j <;> simp [streamSetupCfg, Turing.Action.apply_workTapePos]

private def streamSimCfg (w : List Bool) {x : List Bool} (c : Cfg k Bool State x) (j : ℕ) :
    Cfg (k + 2) Bool (StreamState State) (Cslib.Encoding.delimit x ++ w) where
  state := c.state.map fun q => .sim q (OutputSummary.ofList c.output)
  inputPos := ⟨min (2 * x.length + 2 + j) ((Cslib.Encoding.delimit x ++ w).length + 1), by omega⟩
  workTapes := Fin.append c.workTapes ![vTapePrefix x x.length, lMarkTape]
  workTapePos := Fin.append c.workTapePos ![c.inputPos.val, c.inputPos.val]
  output := if c.state.isNone = true then [decide (c.output = [true])] else []

private theorem streamSimCfg_inputSymbol_getD (w : List Bool) {x : List Bool}
    (c : Cfg k Bool State x) (j : ℕ) :
    (streamSimCfg w c j).inputSymbol.getD false = w.getD j false := by
  rw [Cfg.inputSymbol_eq_inputAt, inputAt]
  simp only [streamSimCfg, List.length_append, Cslib.Encoding.length_delimit]
  by_cases hlt : j < w.length
  · have hmin : min (2 * x.length + 2 + j) (2 * x.length + 1 + w.length + 1) =
        2 * x.length + 2 + j := by omega
    rw [hmin]
    have hne : 2 * x.length + 2 + j ≠ 0 := by omega
    have hidx : 2 * x.length + 2 + j - 1 = (Cslib.Encoding.delimit x).length + j := by
      simp [Cslib.Encoding.length_delimit]
    simp only [hne, ↓reduceIte, hidx, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, List.getElem?_eq_getElem hlt, Option.getD_some,
      List.getD_eq_getElem?_getD]
  · have hmin : min (2 * x.length + 2 + j) (2 * x.length + 1 + w.length + 1) =
        2 * x.length + 1 + w.length + 1 := by omega
    rw [hmin]
    have hne : 2 * x.length + 1 + w.length + 1 ≠ 0 := by omega
    have hnone : (Cslib.Encoding.delimit x ++ w)[2 * x.length + 1 + w.length]? = none :=
      List.getElem?_eq_none (by simp [Cslib.Encoding.length_delimit])
    simp only [hne, ↓reduceIte, Nat.add_sub_cancel, hnone, Option.getD_none,
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : w.length ≤ j)]

private theorem streamSimCfg_vsym (w : List Bool) {x : List Bool} (c : Cfg k Bool State x)
    (j : ℕ) : (streamSimCfg w c j).workTapeSymbols (Fin.natAdd k 0) = c.inputSymbol := by
  rw [Cfg.workTapeSymbols, Cfg.inputSymbol_eq_inputAt, inputAt]
  simp only [streamSimCfg, Fin.append_right, Matrix.cons_val_zero, vTapePrefix]
  have hlt := c.inputPos.isLt
  split_ifs with h1 h2
  · omega
  · simp only [Int.toNat_natCast]
  · rfl
  · exact (List.getElem?_eq_none (by omega)).symm

private theorem streamSim_vMove_eq (w : List Bool) {x : List Bool} (c : Cfg k Bool State x) (j : ℕ)
    (dir : SignType) :
    (c.inputPos.val : ℤ) +
      (streamVMove dir c.inputSymbol ((streamSimCfg w c j).workTapeSymbols (Fin.natAdd k 1)) : ℤ) =
      ((moveInputPos c.inputPos dir).val : ℤ) := by
  have hlmark : (streamSimCfg w c j).workTapeSymbols (Fin.natAdd k 1) =
      if c.inputPos.val = 0 then some true else none := by
    simp [Cfg.workTapeSymbols, streamSimCfg, lMarkTape, Function.update_apply]
  rw [streamVMove, hlmark, Cfg.inputSymbol_eq_inputAt, inputAt]
  have hlt := c.inputPos.isLt
  cases dir with
  | zero => simp [SignType.zero_eq_zero, moveInputPos_zero]
  | neg =>
    rw [val_moveInputPos_neg]
    by_cases h0 : c.inputPos.val = 0
    · simp [h0]
    · simp [h0, SignType.coe_neg]
      omega
  | pos =>
    rw [val_moveInputPos_pos]
    by_cases h0 : c.inputPos.val = 0
    · simp [h0]
    · by_cases hend : c.inputPos.val = x.length + 1
      · simp [hend]
      · simp [h0, List.getElem?_eq_getElem (by omega : c.inputPos.val - 1 < x.length)]
        omega

private theorem step_streamSimCfg (machine : MultiTapePTM k Bool State) (w : List Bool)
    {x : List Bool} (c : Cfg k Bool State x) (j : ℕ) {q : State} (hs : c.state = some q) :
    (streamReplay machine).step (streamSimCfg w c j) =
      streamSimCfg w ((machine.withCoin (w.getD j false)).toTM.step c) (j + 1) := by
  have hwork : (fun i : Fin k => (streamSimCfg w c j).workTapeSymbols (Fin.castAdd 2 i)) =
      c.workTapeSymbols := funext fun i => by simp [Cfg.workTapeSymbols, streamSimCfg]
  have hstep_m : (machine.withCoin (w.getD j false)).toTM.step c =
      (Action.emptyOracleEquiv
        (machine.tr q c.inputSymbol c.workTapeSymbols Empty.elim (w.getD j false))).apply c := by
    rw [← step_withCoin_tapes_eq machine (w.getD j false) ⟨c, Empty.elim⟩,
      step_withCoin_of_state machine (c := ⟨c, Empty.elim⟩) hs (w.getD j false)]
  rw [MultiTapeTM.step_of_state (q := .sim q (OutputSummary.ofList c.output))
      (by simp [streamSimCfg, hs]), hstep_m]
  simp only [streamReplay, MultiTapeTM.tr_ofTr, streamSimAction, streamSimCfg_inputSymbol_getD,
    streamSimCfg_vsym, hwork]
  cases htr : machine.tr q c.inputSymbol c.workTapeSymbols Empty.elim (w.getD j false) with
  | query op _ => exact op.elim
  | step a _ _ =>
    rw [emptyOracleEquiv_step]
    set vMove := streamVMove a.inputTape c.inputSymbol
      ((streamSimCfg w c j).workTapeSymbols (Fin.natAdd k 1))
    have hvmove : (c.inputPos.val : ℤ) + (vMove : ℤ) =
        ((moveInputPos c.inputPos a.inputTape).val : ℤ) := streamSim_vMove_eq w c j a.inputTape
    have hwt (out : Option Bool) (st : Option (StreamState State)) :
        ((⟨1, Fin.append a.workTapes ![(none, vMove), (none, vMove)], out, st⟩ :
          Turing.Action (k + 2) Bool (StreamState State)).apply (streamSimCfg w c j)).workTapes =
          (streamSimCfg w (a.apply c) (j + 1)).workTapes := by
      funext l z
      induction l using Fin.addCases with
      | left i => simp only [streamSimCfg, Turing.Action.apply_workTapes, Fin.append_left]
      | right i =>
        fin_cases i <;> simp [streamSimCfg, Turing.Action.apply_workTapes]
    have hwp (out : Option Bool) (st : Option (StreamState State)) :
        ((⟨1, Fin.append a.workTapes ![(none, vMove), (none, vMove)], out, st⟩ :
          Turing.Action (k + 2) Bool (StreamState State)).apply (streamSimCfg w c j)).workTapePos =
          (streamSimCfg w (a.apply c) (j + 1)).workTapePos := by
      funext l
      induction l using Fin.addCases with
      | left i => simp [streamSimCfg, Turing.Action.apply_workTapePos]
      | right i =>
        fin_cases i
        · dsimp only
          simpa only [streamSimCfg, Turing.Action.apply_workTapePos, Fin.append_right,
            Fin.zero_eta, Matrix.cons_val_zero, Turing.Action.apply_inputPos] using hvmove
        · dsimp only
          simpa only [streamSimCfg, Turing.Action.apply_workTapePos, Fin.append_right,
            Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
            Turing.Action.apply_inputPos] using hvmove
    have hip : moveInputPos (streamSimCfg w c j).inputPos 1 =
        (streamSimCfg w (a.apply c) (j + 1)).inputPos := Fin.ext (by
      simp only [streamSimCfg, ← SignType.pos_eq_one, val_moveInputPos_pos, List.length_append,
        Cslib.Encoding.length_delimit]
      omega)
    cases hast : a.state with
    | some q' =>
      exact Cfg.ext (by simp [streamSimCfg, hast, OutputSummary.ofList_append]) hip (hwt _ _)
        (hwp _ _) (by simp [streamSimCfg, hs, hast])
    | none =>
      refine Cfg.ext (by simp [streamSimCfg, hast]) hip (hwt _ _) (hwp _ _) ?_
      simp only [streamSimCfg, hs, Turing.Action.apply_state, hast, Option.isNone_some,
        Option.isNone_none, Bool.false_eq_true, ↓reduceIte, Turing.Action.apply_output,
        List.nil_append, Option.toList_some, beq_iff_eq, ← OutputSummary.ofList_append,
        OutputSummary.ofList_eq_accept_iff]

private theorem streamReplay_setup_to_rewind (machine : MultiTapePTM k Bool State)
    (x w : List Bool) :
    (streamReplay machine).runFrom
        ((streamReplay machine).initCfg (Cslib.Encoding.delimit x ++ w)) (2 * x.length + 2) =
      streamSetupCfg x w .rewind (2 * x.length + 2)
        (lt_delimit_append_len x w (by omega)) x.length x.length := by
  conv_lhs => rw [show 2 * x.length + 2 = (1 + 2 * x.length) + 1 by omega]
  rw [MultiTapeTM.runFrom_succ, MultiTapeTM.runFrom_add, MultiTapeTM.runFrom_one,
    step_streamSetup_mark, streamReplay_decode_loop machine x w x.length le_rfl,
    step_streamSetup_endTag]

private theorem streamReplay_setup (machine : MultiTapePTM k Bool State) (x w : List Bool) :
    (streamReplay machine).runFrom
        ((streamReplay machine).initCfg (Cslib.Encoding.delimit x ++ w)) (3 * x.length + 3) =
      streamSimCfg w (machine.toNTM.initCfg x) 0 := by
  rw [show 3 * x.length + 3 = (2 * x.length + 2) + (x.length + 1) by omega,
    MultiTapeTM.runFrom_add, streamReplay_setup_to_rewind, streamReplay_rewind_loop]
  refine Cfg.ext (by
      change some (StreamState.sim machine.initial .empty) =
        some (StreamState.sim machine.toNTM.q₀ (OutputSummary.ofList []))
      rfl)
    (Fin.ext (by simp only [streamSetupCfg, streamSimCfg, List.length_append,
      Cslib.Encoding.length_delimit]; omega))
    rfl (by funext l; induction l using Fin.addCases with
      | left j => simp [streamSetupCfg, streamSimCfg, MultiTapeNTM.initCfg, Cfg.init]
      | right j => fin_cases j <;> simp [streamSetupCfg, streamSimCfg, MultiTapeNTM.initCfg,
          Cfg.init])
    (by simp [streamSetupCfg, streamSimCfg, MultiTapeNTM.initCfg, Cfg.init])

private theorem streamReplay_sim_runFrom (machine : MultiTapePTM k Bool State) (x w : List Bool) :
    ∀ t j (c : Cfg k Bool State x),
      ∃ j', (streamReplay machine).runFrom (streamSimCfg w c j) t =
        streamSimCfg w (machine.stepCoins (List.ofFn fun i : Fin t => w.getD (j + i.val) false) c)
          j' := by
  intro t
  induction t with
  | zero =>
    intro j c
    exact ⟨j, by simp [MultiTapeTM.runFrom, stepCoins]⟩
  | succ t ih =>
    intro j c
    rw [runFrom_succ_step, List.ofFn_succ, stepCoins_cons]
    cases hs : c.state with
    | none =>
      have hhalt : (streamSimCfg w c j).state = none := by simp [streamSimCfg, hs]
      rw [MultiTapeTM.step_of_halt hhalt, MultiTapeTM.step_of_halt hs]
      have hconst : (streamReplay machine).runFrom (streamSimCfg w c j) t =
          streamSimCfg w c j :=
        MultiTapeTM.runFrom_eq_of_halt (streamReplay machine) (streamSimCfg w c j) (Nat.zero_le t)
          hhalt
      have hc_const : ∀ cs, machine.stepCoins cs c = c := by
        intro cs
        induction cs with
        | nil => rfl
        | cons b cs ihc => rw [stepCoins_cons, MultiTapeTM.step_of_halt hs, ihc]
      exact ⟨j, by rw [hconst, hc_const]⟩
    | some q =>
      rw [step_streamSimCfg machine w c j hs]
      obtain ⟨j', hj'⟩ := ih (j + 1) ((machine.withCoin (w.getD j false)).toTM.step c)
      refine ⟨j', ?_⟩
      have hfn : (fun i : Fin t => w.getD (j + 1 + i.val) false) =
          (fun i : Fin t => w.getD (j + i.succ.val) false) := by
        funext i
        congr 1
        simp only [Fin.val_succ]
        omega
      simpa only [Fin.val_zero, Nat.add_zero, hfn] using hj'

private theorem streamReplay_setup_window (machine : MultiTapePTM k Bool State) (x w : List Bool)
    (S u : ℕ) (hu : u ≤ 3 * x.length + 3) (l : Fin (k + 2)) :
    ((streamReplay machine).runFrom
        ((streamReplay machine).initCfg (Cslib.Encoding.delimit x ++ w)) u).workTapePos l ∈
      window (S + x.length + 1) := by
  by_cases h0 : u = 0
  · subst h0
    simp [MultiTapeTM.runFrom, MultiTapeNTM.initCfg, Cfg.init, mem_window]
  · by_cases hdec : u ≤ 2 * x.length + 1
    · obtain ⟨q, rfl | rfl⟩ : ∃ q, u = 1 + 2 * q ∨ u = 1 + 2 * q + 1 := ⟨(u - 1) / 2, by omega⟩
      · rw [MultiTapeTM.runFrom_add, MultiTapeTM.runFrom_one, step_streamSetup_mark,
          streamReplay_decode_loop machine x w q (by omega)]
        induction l using Fin.addCases with
        | left j => simp [streamSetupCfg, mem_window]
        | right j => fin_cases j <;> (simp [streamSetupCfg, mem_window]; omega)
      · rw [MultiTapeTM.runFrom_succ, MultiTapeTM.runFrom_add, MultiTapeTM.runFrom_one,
          step_streamSetup_mark, streamReplay_decode_loop machine x w q (by omega),
          step_streamSetup_readTag_true machine x w (by omega)]
        induction l using Fin.addCases with
        | left j => simp [streamSetupCfg, mem_window]
        | right j => fin_cases j <;> (simp [streamSetupCfg, mem_window]; omega)
    · by_cases hlast : u = 3 * x.length + 3
      · rw [hlast, streamReplay_setup]
        induction l using Fin.addCases with
        | left j => simp [streamSimCfg, MultiTapeNTM.initCfg, Cfg.init, mem_window]
        | right j => fin_cases j <;> simp [streamSimCfg, MultiTapeNTM.initCfg, Cfg.init, mem_window]
      · rw [show u = (2 * x.length + 2) + (u - (2 * x.length + 2)) by omega,
          MultiTapeTM.runFrom_add, streamReplay_setup_to_rewind,
          streamReplay_rewind_partial machine x w x.length (u - (2 * x.length + 2)) (by omega)]
        induction l using Fin.addCases with
        | left j => simp [streamSetupCfg, mem_window]
        | right j => fin_cases j <;> (simp [streamSetupCfg, mem_window]; omega)

private theorem eq_step_of_toMultiTapeNTM_step {m : ℕ} {S : Type*} {y : List Bool}
    {tm : MultiTapeTM m Bool S} {c c' : Cfg m Bool S y} (h : tm.toMultiTapeNTM.Step c c') :
    c' = tm.step c := by
  cases hs : c.state with
  | none =>
    rw [MultiTapeTM.step_of_halt hs]
    exact (MultiTapeNTM.step_of_halt hs).mp h
  | some q =>
    simp only [MultiTapeNTM.Step, hs] at h
    obtain ⟨a, ha, rfl⟩ := h
    rw [MultiTapeTM.step_of_state hs, MultiTapeTM.tr_iff.mp ha]

/-- **Streaming coin-replay specification**: when `machine` halts on `x` within `T` steps and uses
at most `S` work space, `streamReplay machine` on `delimit x ++ w` halts within `3 * |x| + 3 + T`
steps (independent of `|w|`), uses at most `(k + 2) * (2 * (S + |x| + 1) + 1)` work space, and
outputs
`[decide (machine.runClosedCoins (List.ofFn fun i : Fin T => w.getD i.val false) x = [true])]`. -/
theorem streamReplay_spec (machine : MultiTapePTM k Bool State) (x w : List Bool) {T S : ℕ}
    (ht : machine.toNTM.RunsInTime x T) (hs : machine.toNTM.RunsInSpace x S) :
    ((streamReplay machine).runFrom
      ((streamReplay machine).initCfg (Cslib.Encoding.delimit x ++ w))
      (3 * x.length + 3 + T)).Halted ∧
    ((streamReplay machine).runFrom
      ((streamReplay machine).initCfg (Cslib.Encoding.delimit x ++ w))
      (3 * x.length + 3 + T)).output =
      [decide (machine.runClosedCoins (List.ofFn fun i : Fin T => w.getD i.val false) x = [true])] ∧
    (streamReplay machine).toMultiTapeNTM.RunsInSpace (Cslib.Encoding.delimit x ++ w)
      ((k + 2) * (2 * (S + x.length + 1) + 1)) := by
  have hrun : ∃ j', (streamReplay machine).runFrom
      ((streamReplay machine).initCfg (Cslib.Encoding.delimit x ++ w)) (3 * x.length + 3 + T) =
      streamSimCfg w (machine.stepCoins (List.ofFn fun i : Fin T => w.getD i.val false)
        (machine.toNTM.initCfg x)) j' := by
    rw [MultiTapeTM.runFrom_add, streamReplay_setup]
    simpa only [Nat.zero_add] using
      streamReplay_sim_runFrom machine x w T 0 (machine.toNTM.initCfg x)
  obtain ⟨j', hj'⟩ := hrun
  have hhalt_m : (machine.stepCoins (List.ofFn fun i : Fin T => w.getD i.val false)
      (machine.toNTM.initCfg x)).state = none :=
    machine.halted_stepCoins ht (coins := List.ofFn fun i : Fin T => w.getD i.val false) (by simp)
  refine ⟨?_, ?_, fun p => ?_⟩
  · rw [hj']
    simp only [Cfg.Halted, streamSimCfg, Option.map_eq_none_iff]
    exact hhalt_m
  · rw [hj']
    simp only [streamSimCfg, hhalt_m, Option.isNone_none, ↓reduceIte, runClosedCoins,
      tapes_runClosedConfigFromCoins, ← initCfg_toNTM]
  · apply MultiTapeNTM.RunPath.InWindow.space_le
    rintro _ ⟨idx, rfl⟩ l
    have hdet : p.toRunPath idx = (streamReplay machine).runFrom
        ((streamReplay machine).initCfg (Cslib.Encoding.delimit x ++ w)) idx.val := by
      have h0 : p.toRunPath 0 = (streamReplay machine).initCfg (Cslib.Encoding.delimit x ++ w) :=
        p.head_eq
      induction hval : idx.val generalizing idx with
      | zero => obtain rfl : idx = 0 := Fin.ext hval; exact h0
      | succ n ih =>
        have hlt : n < p.toRunPath.length := by omega
        have heq := eq_step_of_toMultiTapeNTM_step (p.toRunPath.step ⟨n, hlt⟩)
        have hprev := ih (⟨n, hlt⟩ : Fin p.toRunPath.length).castSucc rfl
        have hidx : idx = (⟨n, hlt⟩ : Fin p.toRunPath.length).succ := Fin.ext hval
        rw [hidx, heq, hprev, MultiTapeTM.runFrom_succ]
    rw [hdet]
    by_cases hle : idx.val ≤ 3 * x.length + 3
    · exact streamReplay_setup_window machine x w S idx.val hle l
    · set t := idx.val - (3 * x.length + 3)
      rw [show idx.val = (3 * x.length + 3) + t by omega, MultiTapeTM.runFrom_add,
        streamReplay_setup]
      obtain ⟨j'', hj''⟩ := streamReplay_sim_runFrom machine x w t 0 (machine.toNTM.initCfg x)
      rw [hj'']
      induction l using Fin.addCases with
      | left i =>
        have hwin := workTapePos_runClosedCoins_mem_window machine hs
          (List.ofFn fun m : Fin t => w.getD (0 + m.val) false) i
        rw [tapes_runClosedConfigFromCoins, ← initCfg_toNTM] at hwin
        simp only [streamSimCfg, Fin.append_left, mem_window] at hwin ⊢
        omega
      | right i =>
        have hlt := (machine.stepCoins (List.ofFn fun m : Fin t => w.getD (0 + m.val) false)
          (machine.toNTM.initCfg x)).inputPos.isLt
        fin_cases i <;> (simp [streamSimCfg, mem_window]; omega)

end Turing.MultiTapePTM

namespace Turing.MultiTapeNTM

open ChoiceTable

variable {k : ℕ} {State : Type} [Finite State] {input : List Bool}

private def ChoiceReach (ntm : MultiTapeNTM k Bool State) (input : List Bool) (steps : ℕ)
    (b : Cfg k Bool (ScanState k State) input) : Prop :=
  (∃ p : ntm.ComputationPath input, b.state = none ∧ b.workTapePos = p.last.workTapePos) ∨
  ∃ (p : ntm.ComputationPath input) (state : State)
    (j : Fin (Nat.card (Turing.Action k Bool State) + 1)),
    p.last.state = some state ∧ b = scanCfg p.last state j ∧
    steps ≤ Nat.card (Turing.Action k Bool State) * p.time + j.val

private theorem choiceReach_step (ntm : MultiTapeNTM k Bool State) {steps : ℕ}
    {b : Cfg k Bool (ScanState k State) input} (h : ChoiceReach ntm input steps b) (bit : Bool) :
    ChoiceReach ntm input (steps + 1) ((ntm.choiceTable.withCoin bit).toTM.step b) := by
  rcases h with ⟨p, hhalt, hpos⟩ | ⟨p, state, j, hstate, rfl, hsteps⟩
  · rw [MultiTapeTM.step_of_halt hhalt]
    exact Or.inl ⟨p, hhalt, hpos⟩
  · rcases hj : (ntm.actions state p.last.inputSymbol p.last.workTapeSymbols)[j.val]? with
      _ | action
    · rw [step_scanCfg_reject hj]
      exact Or.inl ⟨p, rfl, rfl⟩
    · have hmem := List.mem_of_getElem? hj
      have hlen_j : j.val < (ntm.actions state p.last.inputSymbol p.last.workTapeSymbols).length :=
        (List.getElem?_eq_some_iff.mp hj).1
      have hlen_card := ntm.length_actions_le state p.last.inputSymbol p.last.workTapeSymbols
      have hstep : ntm.Step p.last (action.apply p.last) := by
        simp only [Step, hstate]
        exact ⟨action, (ntm.mem_actions).mp hmem, rfl⟩
      obtain ⟨q, hqlen, hq⟩ := ComputationPath.exists_snoc p hstep
      have htake : ∀ b' : Bool,
          b' = true ∨ j.val + 1 = (ntm.actions state p.last.inputSymbol
            p.last.workTapeSymbols).length →
          ChoiceReach ntm input (steps + 1)
            ((ntm.choiceTable.withCoin b').toTM.step (scanCfg p.last state j)) := by
        intro b' hb'
        rw [step_scanCfg_take hj hb', ← hq]
        rcases hs : q.last.state with _ | next
        · exact Or.inl ⟨q, by simp [simCfg, hs, haltCfg], by simp [simCfg, hs, haltCfg]⟩
        · refine Or.inr ⟨q, next, 0, hs, by simp [simCfg, hs], ?_⟩
          have htime : q.time = p.time + 1 := hqlen
          rw [htime, Nat.mul_succ]
          simp only [Fin.val_zero, Nat.add_zero]
          omega
      by_cases hlast : j.val + 1 = (ntm.actions state p.last.inputSymbol
          p.last.workTapeSymbols).length
      · exact htake bit (Or.inr hlast)
      · cases bit
        · rw [step_scanCfg_skip hj hlast]
          exact Or.inr ⟨p, state, _, hstate, rfl, by simp only; omega⟩
        · exact htake true (Or.inl rfl)

private theorem choiceReach_stepCoins (ntm : MultiTapeNTM k Bool State) (coins : List Bool) :
    ChoiceReach ntm input coins.length
      (ntm.choiceTable.stepCoins coins (ntm.choiceTable.toNTM.initCfg input)) := by
  have hgen : ∀ (cs : List Bool) (n : ℕ) (b : Cfg k Bool (ScanState k State) input),
      ChoiceReach ntm input n b →
      ChoiceReach ntm input (n + cs.length) (ntm.choiceTable.stepCoins cs b) := by
    intro cs
    induction cs with
    | nil => intro n b hb; simpa using hb
    | cons bit cs ih =>
      intro n b hb
      rw [MultiTapePTM.stepCoins_cons, List.length_cons,
        show n + (cs.length + 1) = (n + 1) + cs.length by omega]
      exact ih (n + 1) _ (choiceReach_step ntm hb bit)
  simpa using hgen coins 0 (ntm.choiceTable.toNTM.initCfg input)
    (Or.inr ⟨⟨RelSeries.singleton _ (ntm.initCfg input), rfl⟩, ntm.q₀, 0, rfl, rfl, by simp⟩)

/-- **Choice-table halting time**: if `ntm` halts on `input` within `T` steps, then
`ntm.choiceTable` halts on every coin branch within `Nat.card (Action k Bool State) * T + 1`
steps. -/
theorem runsInTime_choiceTable (ntm : MultiTapeNTM k Bool State) {T : ℕ}
    (ht : ntm.RunsInTime input T) :
    ntm.choiceTable.toNTM.RunsInTime input (Nat.card (Turing.Action k Bool State) * T + 1) := by
  rw [MultiTapePTM.runsInTime_iff_stepCoins]
  intro coins hlen
  rcases choiceReach_stepCoins (input := input) ntm coins with
    ⟨-, hhalt, -⟩ | ⟨p, state, j, hstate, -, hsteps⟩
  · exact hhalt
  · exfalso
    have hlt : p.time < T := by
      by_contra hge
      have h := ht p (Nat.le_of_not_lt hge)
      simp [Cfg.Halted, hstate] at h
    have hmul : Nat.card (Turing.Action k Bool State) * p.time +
        Nat.card (Turing.Action k Bool State) ≤ Nat.card (Turing.Action k Bool State) * T := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ hlt
    have hj := j.isLt
    omega

/-- **Choice-table work space**: if `ntm` uses at most `S` work-tape cells on `input`, then
`ntm.choiceTable` uses at most `k * (2 * S + 1)` work-tape cells on every coin branch. -/
theorem runsInSpace_choiceTable (ntm : MultiTapeNTM k Bool State) {S : ℕ}
    (hs : ntm.RunsInSpace input S) :
    ntm.choiceTable.toNTM.RunsInSpace input (k * (2 * S + 1)) := by
  intro p
  apply RunPath.InWindow.space_le
  rintro _ ⟨idx, rfl⟩ i
  obtain ⟨coins, -, hcoins⟩ := (ntm.choiceTable.exists_runPath_toNTM_iff).mp
    ⟨p.toRunPath.take idx, RelSeries.head_take _ _, rfl, RelSeries.last_take _ _⟩
  rw [← hcoins, p.head_eq]
  have hreach := choiceReach_stepCoins (input := input) ntm coins
  have hwin_path (q : ntm.ComputationPath input) : q.last.workTapePos i ∈ window S :=
    RunPath.inWindow_of_space_le (p := q.toRunPath) (s := S)
      (fun j => by rw [q.head_eq]; rfl) (hs q) _ q.toRunPath.last_mem i
  rcases hreach with ⟨q, -, hpos⟩ | ⟨q, state, j, -, hscan, -⟩
  · rw [hpos]
    exact hwin_path q
  · rw [hscan]
    exact hwin_path q

end Turing.MultiTapeNTM

namespace Turing.MultiTapePTM

/-- Padding a list of length `≤ T` by reading `getD` up to `T` appends `false` bits. -/
theorem ofFn_getD_eq_append_replicate {T : ℕ} {w : List Bool} (hw : w.length ≤ T) :
    List.ofFn (fun i : Fin T => w.getD i.val false) =
      w ++ List.replicate (T - w.length) false := by
  refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ => ?_
  simp only [List.getElem_ofFn, List.getD_eq_getElem?_getD]
  by_cases hlt : i < w.length
  · rw [List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_append_left hlt]
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none,
      List.getElem_append_right (Nat.le_of_not_lt hlt), List.getElem_replicate]

/-- Reading `getD` back out of `List.ofFn u` recovers `List.ofFn u`. -/
theorem ofFn_getD_ofFn {T : ℕ} (u : Fin T → Bool) :
    List.ofFn (fun i : Fin T => (List.ofFn u).getD i.val false) = List.ofFn u := by
  refine List.ext_getElem (by simp) fun i _ _ => ?_
  simp [List.getD_eq_getElem?_getD]

end Turing.MultiTapePTM
