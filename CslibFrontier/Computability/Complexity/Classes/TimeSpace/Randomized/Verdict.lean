/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Encoding.Delimit
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Nondeterministic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Closed
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.OrElse
import Mathlib.Tactic.IntervalCases

/-!
# Space-preserving verdict negation and delimited-pair projection

Machine-level combinators on native fair-coin multi-tape Turing machines (`Turing.MultiTapePTM`)
preserving work-tape space bounds:

* `Turing.MultiTapePTM.flipVerdict`: exact space- and time-preserving `[true]`/`[false]` verdict
  negation, tracking `Turing.OutputSummary` in finite control.
* `Turing.MultiTapePTM.onDelimitedFst`: runs a fair-coin machine directly on the framed first
  component `x` of `delimit x ++ w` in time `2 * t + 1` and exact work space `s` without copying
  `x` to a work tape.

Also provides shared closed-run step helpers (`Turing.MultiTapePTM.eval_runClosedConfigFrom_succ`,
`Turing.MultiTapePTM.step_withCoin_of_state`, `Turing.MultiTapePTM.step_withCoin_tapes_eq`) used by
the sibling `Amplification` and `StreamReplay` modules.

## Main definitions

* `Turing.MultiTapePTM.flipVerdict`: exact verdict negation.
* `Turing.MultiTapePTM.onDelimitedFst`: space-preserving execution on the first pair component.

## Main results

* `Turing.MultiTapePTM.runsInSpace_toNTM_flipVerdict`,
  `Turing.MultiTapePTM.runsInTime_toNTM_flipVerdict_iff`,
  `Turing.MultiTapePTM.eval_runClosed_flipVerdict_false`,
  `Turing.MultiTapePTM.le_eval_runClosed_flipVerdict_true`: exact resource and probability laws for
  `flipVerdict`.
* `Turing.MultiTapePTM.onDelimitedFst_runClosed`,
  `Turing.MultiTapePTM.runsInSpace_toNTM_onDelimitedFst`: time, distribution, and exact space laws
  for `onDelimitedFst`.
-/

public section

namespace Turing.MultiTapePTM

open Cslib Cslib.Probability MultiTapeMachine
open scoped ENNReal

section Helpers

variable {k : ℕ} {State : Type} {input : List Bool}

/-- One-step fair-coin expansion of a closed configuration distribution. -/
theorem eval_runClosedConfigFrom_succ (M : MultiTapePTM k Bool State) (fuel : ℕ)
    (cfg : Config k Bool State Empty input) :
    ProbComp.eval (M.runClosedConfigFrom (fuel + 1) cfg) =
      (PMF.uniformOfFintype Bool).bind fun bit =>
        ProbComp.eval (M.runClosedConfigFrom fuel ((M.withCoin bit).step cfg)) := by
  rw [eval_runClosedConfigFrom_eq_map_coins, BitString.uniformList_succ, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun bit => ?_)
  rw [eval_runClosedConfigFrom_eq_map_coins, PMF.map_comp]
  rfl

/-- Fixed-coin tape transition from a live control state. -/
theorem step_withCoin_of_state (M : MultiTapePTM k Bool State)
    {c : Config k Bool State Empty input} {q : State} (hs : c.tapes.state = some q) (bit : Bool) :
    ((M.withCoin bit).step c).tapes =
      (Action.emptyOracleEquiv
        (M.tr q c.tapes.inputSymbol c.tapes.workTapeSymbols Empty.elim bit)).apply c.tapes := by
  have hread : c.answerSymbols = Empty.elim := funext fun o => o.elim
  simp only [MultiTapeMachine.step, withCoin, hs, hread]
  cases M.tr q c.tapes.inputSymbol c.tapes.workTapeSymbols Empty.elim bit with
  | step a _ _ => rfl
  | query op _ => exact op.elim

/-- Fixed-coin step on tapes coincides with the deterministic view `toTM.step`. -/
theorem step_withCoin_tapes_eq (M : MultiTapePTM k Bool State) (bit : Bool)
    (c : Config k Bool State Empty input) :
    ((M.withCoin bit).step c).tapes = (M.withCoin bit).toTM.step c.tapes := by
  cases hs : c.tapes.state with
  | none => simp [MultiTapeMachine.step, hs]
  | some q =>
    rw [MultiTapeTM.step_of_state hs, step_withCoin_of_state M hs bit]
    cases htr : M.tr q c.tapes.inputSymbol c.tapes.workTapeSymbols Empty.elim bit with
    | query op _ => exact op.elim
    | step a _ _ =>
      have htm : (M.withCoin bit).toTM.tr q c.tapes.inputSymbol c.tapes.workTapeSymbols = a := by
        rw [← MultiTapeTM.tr_iff]
        simp [MultiTapeMachine.toTM, MultiTapeTM.ofTr, withCoin, htr]
      rw [htm]
      rfl

end Helpers

/-! ### Exact space- and time-preserving verdict negation (`flipVerdict`) -/

section FlipVerdict

variable {k : ℕ} {State : Type} {input : List Bool}

private def flipVerdictAction (o : Option Bool) (a : Turing.Action k Bool State) :
    Turing.Action k Bool (State × Option Bool) where
  inputTape := a.inputTape
  workTapes := a.workTapes
  output :=
    if a.state.isNone = true then
      some (decide ((OutputSummary.ofList (o.toList ++ a.output.toList)).toOption ≠ some true))
    else none
  state := a.state.map fun q =>
    (q, (OutputSummary.ofList (o.toList ++ a.output.toList)).toOption)

/-- **Exact verdict negation for a fair-coin decider**: runs `machine` on the same `k` work tapes
while tracking `Turing.OutputSummary` in the finite control state, emitting `[false]` on halting
when `machine` outputs `[true]` and `[true]` otherwise. Preserves work-tape space and halting
time identically. -/
def flipVerdict (machine : MultiTapePTM k Bool State) :
    MultiTapePTM k Bool (State × Option Bool) where
  initial := (machine.initial, none)
  tr q symbol work answer bit :=
    match machine.tr q.1 symbol work answer bit with
    | .step a querySymbol move => .step (flipVerdictAction q.2 a) querySymbol move
    | .query op _ => op.elim

private def flipVerdictEmbed (c : Cfg k Bool State input) :
    Cfg k Bool (State × Option Bool) input where
  state := c.state.map fun q => (q, (OutputSummary.ofList c.output).toOption)
  inputPos := c.inputPos
  workTapes := c.workTapes
  workTapePos := c.workTapePos
  output := if c.state.isNone = true then [decide (c.output ≠ [true])] else []

private theorem flipVerdictEmbed_initCfg (machine : MultiTapePTM k Bool State) :
    flipVerdictEmbed (machine.toNTM.initCfg input) = machine.flipVerdict.toNTM.initCfg input :=
  rfl

private theorem step_withCoin_flipVerdict (machine : MultiTapePTM k Bool State) (bit : Bool)
    (c : Cfg k Bool State input) :
    (machine.flipVerdict.withCoin bit).toTM.step (flipVerdictEmbed c) =
      flipVerdictEmbed ((machine.withCoin bit).toTM.step c) := by
  cases hs : c.state with
  | none =>
    rw [MultiTapeTM.step_of_halt (by simp [flipVerdictEmbed, hs]), MultiTapeTM.step_of_halt hs]
  | some q =>
    have hstate : (flipVerdictEmbed c).state =
        some (q, (OutputSummary.ofList c.output).toOption) := by simp [flipVerdictEmbed, hs]
    have hin : (flipVerdictEmbed c).inputSymbol = c.inputSymbol := rfl
    have hwork : (flipVerdictEmbed c).workTapeSymbols = c.workTapeSymbols := rfl
    rw [MultiTapeTM.step_of_state hstate, MultiTapeTM.step_of_state hs]
    cases htr : machine.tr q c.inputSymbol c.workTapeSymbols Empty.elim bit with
    | query op _ => exact op.elim
    | step a _ _ =>
      have htr1 : (machine.withCoin bit).toTM.tr q c.inputSymbol c.workTapeSymbols = a := by
        rw [← MultiTapeTM.tr_iff]
        simp [MultiTapeMachine.toTM, MultiTapeTM.ofTr, withCoin, htr]
      have htr2 : (machine.flipVerdict.withCoin bit).toTM.tr
            (q, (OutputSummary.ofList c.output).toOption)
            (flipVerdictEmbed c).inputSymbol (flipVerdictEmbed c).workTapeSymbols =
          flipVerdictAction (OutputSummary.ofList c.output).toOption a := by
        rw [← MultiTapeTM.tr_iff]
        simp [MultiTapeMachine.toTM, MultiTapeTM.ofTr, withCoin, flipVerdict, hin, hwork, htr]
      rw [htr1, htr2]
      refine Cfg.ext ?_ rfl rfl rfl ?_
      · simp only [flipVerdictAction, flipVerdictEmbed, Turing.Action.apply_state,
          Turing.Action.apply_output, OutputSummary.ofList_toOption_append]
      · simp only [flipVerdictAction, flipVerdictEmbed, Turing.Action.apply_output,
          Turing.Action.apply_state, hs, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
          List.nil_append, OutputSummary.ofList_toOption_append, ne_eq,
          OutputSummary.toOption_eq_some_true_iff, OutputSummary.ofList_eq_accept_iff]
        split_ifs <;> rfl

private theorem stepCoins_flipVerdict (machine : MultiTapePTM k Bool State) (coins : List Bool)
    (c : Cfg k Bool State input) :
    machine.flipVerdict.stepCoins coins (flipVerdictEmbed c) =
      flipVerdictEmbed (machine.stepCoins coins c) := by
  induction coins generalizing c with
  | nil => rfl
  | cons bit coins ih => rw [stepCoins_cons, stepCoins_cons, step_withCoin_flipVerdict, ih]

private theorem exists_runPath_of_flipVerdict (machine : MultiTapePTM k Bool State)
    (p : machine.flipVerdict.toNTM.RunPath input) {c : Cfg k Bool State input}
    (hhead : p.head = flipVerdictEmbed c) :
    ∃ q : machine.toNTM.RunPath input, q.head = c ∧ p.last = flipVerdictEmbed q.last ∧
      ∀ i, MultiTapeNTM.RunPath.visitedByTapeHead p i =
        MultiTapeNTM.RunPath.visitedByTapeHead q i := by
  induction p using RelSeries.inductionOn' with
  | singleton x =>
    subst hhead
    refine ⟨RelSeries.singleton _ c, rfl, rfl, fun i => ?_⟩
    ext z
    simp [MultiTapeNTM.RunPath.mem_visitedByTapeHead, RelSeries.mem_def, RelSeries.singleton,
      flipVerdictEmbed]
  | snoc p d hd ih =>
    obtain ⟨q, hqhead, hplast, hqvis⟩ := ih (by simpa using hhead)
    change machine.flipVerdict.toNTM.Step p.last d at hd
    rw [hplast, step_toNTM_iff] at hd
    obtain ⟨bit, rfl⟩ := hd
    refine ⟨q.snoc ((machine.withCoin bit).toTM.step q.last)
        ((machine.step_toNTM_iff).mpr ⟨bit, rfl⟩),
      by simpa using hqhead, by simpa using step_withCoin_flipVerdict machine bit q.last,
      fun i => ?_⟩
    rw [MultiTapeNTM.RunPath.visitedByTapeHead_snoc,
      MultiTapeNTM.RunPath.visitedByTapeHead_snoc, step_withCoin_flipVerdict, hqvis i]
    rfl

/-- **`flipVerdict` preserves space bounds identically.** -/
theorem runsInSpace_toNTM_flipVerdict (machine : MultiTapePTM k Bool State) {s : ℕ}
    (hs : machine.toNTM.RunsInSpace input s) :
    machine.flipVerdict.toNTM.RunsInSpace input s := fun p => by
  obtain ⟨q, hqhead, -, hqvis⟩ :=
    exists_runPath_of_flipVerdict machine p.toRunPath
      (p.head_eq.trans (flipVerdictEmbed_initCfg machine).symm)
  have hspace : MultiTapeNTM.RunPath.space p.toRunPath = MultiTapeNTM.RunPath.space q := by
    simp only [MultiTapeNTM.RunPath.space, MultiTapeNTM.RunPath.spaceUsedByTape, hqvis]
  rw [MultiTapeNTM.ComputationPath.space, hspace]
  exact hs ⟨q, hqhead⟩

/-- **`flipVerdict` preserves halting times identically.** -/
@[simp, scoped grind =]
theorem runsInTime_toNTM_flipVerdict_iff (machine : MultiTapePTM k Bool State) {t : ℕ} :
    machine.flipVerdict.toNTM.RunsInTime input t ↔ machine.toNTM.RunsInTime input t := by
  rw [runsInTime_iff_stepCoins, runsInTime_iff_stepCoins]
  refine forall_congr' fun coins => imp_congr_right fun _ => ?_
  rw [← flipVerdictEmbed_initCfg, stepCoins_flipVerdict]
  simp [Cfg.Halted, flipVerdictEmbed]

private theorem runClosedCoins_flipVerdict_of_halted (machine : MultiTapePTM k Bool State)
    {t : ℕ} (ht : machine.toNTM.RunsInTime input t) {coins : List Bool} (hlen : coins.length = t) :
    machine.flipVerdict.runClosedCoins coins input =
      [decide (machine.runClosedCoins coins input ≠ [true])] := by
  have hhalt := machine.halted_stepCoins ht hlen.ge
  rw [runClosedCoins, tapes_runClosedConfigFromCoins, ← initCfg_toNTM, ← flipVerdictEmbed_initCfg,
    stepCoins_flipVerdict]
  simp only [flipVerdictEmbed, show (machine.stepCoins coins (machine.toNTM.initCfg input)).state =
    none from hhalt, Option.isNone_none, ↓reduceIte, runClosedCoins, tapes_runClosedConfigFromCoins,
    ← initCfg_toNTM]

/-- Once every branch halts within `t` steps, `machine.flipVerdict` outputs `[false]` with the
exact probability that `machine` outputs `[true]`. -/
theorem eval_runClosed_flipVerdict_false (machine : MultiTapePTM k Bool State) {t : ℕ}
    (ht : machine.toNTM.RunsInTime input t) :
    ProbComp.eval (machine.flipVerdict.runClosed t input) [false] =
      ProbComp.eval (machine.runClosed t input) [true] := by
  classical
  rw [eval_runClosed_eq_map_coins, eval_runClosed_eq_map_coins,
    BitString.uniformList_map_apply, BitString.uniformList_map_apply]
  refine congrArg (fun n : ℕ => (n : ℝ≥0∞) / 2 ^ t) (congrArg Finset.card ?_)
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    runClosedCoins_flipVerdict_of_halted machine ht (List.length_ofFn (f := w)),
    List.cons.injEq, and_true, decide_eq_false_iff_not, not_not]

/-- Once every branch halts within `t` steps, `machine.flipVerdict` outputs `[true]` with
probability at least the probability that `machine` outputs `[false]`. -/
theorem le_eval_runClosed_flipVerdict_true (machine : MultiTapePTM k Bool State) {t : ℕ}
    (ht : machine.toNTM.RunsInTime input t) :
    ProbComp.eval (machine.runClosed t input) [false] ≤
      ProbComp.eval (machine.flipVerdict.runClosed t input) [true] := by
  classical
  rw [eval_runClosed_eq_map_coins, eval_runClosed_eq_map_coins,
    BitString.uniformList_map_apply, BitString.uniformList_map_apply]
  refine ENNReal.div_le_div_right (Nat.cast_le.mpr (Finset.card_le_card fun w hw => ?_)) _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    runClosedCoins_flipVerdict_of_halted machine ht (List.length_ofFn (f := w)),
    List.cons.injEq, and_true, decide_eq_true_eq] at hw ⊢
  rw [hw]
  decide

end FlipVerdict

/-! ### Reading a delimited first component without extra work space (`onDelimitedFst`) -/

section OnDelimitedFst

open MultiTapeNTM (RunPath)

variable {k : ℕ} {State : Type}

/-- Control states for `onDelimitedFst`. -/
inductive DelimState (State : Type) : Type
  | run (q : State)
  | atEnd (q : State)
  | stepRight (q : State)
  | stepLeft (q : State)
  deriving DecidableEq

instance [Finite State] : Finite (DelimState State) :=
  Finite.of_equiv (Fin 4 × State)
    { toFun
        | (⟨0, _⟩, q) => .run q
        | (⟨1, _⟩, q) => .atEnd q
        | (⟨2, _⟩, q) => .stepRight q
        | (⟨3, _⟩, q) => .stepLeft q
      invFun
        | .run q => (⟨0, by decide⟩, q)
        | .atEnd q => (⟨1, by decide⟩, q)
        | .stepRight q => (⟨2, by decide⟩, q)
        | .stepLeft q => (⟨3, by decide⟩, q)
      left_inv := fun ⟨⟨i, hi⟩, q⟩ => by interval_cases i <;> rfl
      right_inv := fun s => by cases s <;> rfl }

private abbrev delimIdle (d : SignType) (next : Option (DelimState State)) :
    MultiTapeMachine.Action k Bool (DelimState State) Empty :=
  .step ⟨d, fun _ => (none, 0), none, next⟩ Empty.elim Empty.elim

private abbrev delimLift (a : Turing.Action k Bool State) (d : SignType)
    (next : State → DelimState State) :
    MultiTapeMachine.Action k Bool (DelimState State) Empty :=
  .step ⟨d, a.workTapes, a.output, a.state.map next⟩ Empty.elim Empty.elim

private def runDelimAction (a : Turing.Action k Bool State) (sym : Option Bool) :
    MultiTapeMachine.Action k Bool (DelimState State) Empty :=
  match a.inputTape with
  | 1 => delimLift a 1 .stepRight
  | 0 => delimLift a 0 .run
  | -1 =>
    match sym with
    | none => delimLift a 0 .run
    | some _ => delimLift a (-1) .stepLeft

private theorem runDelimAction_zero {a : Turing.Action k Bool State} {sym : Option Bool}
    (ha : a.inputTape = 0) : runDelimAction a sym = delimLift a 0 .run := by
  simp [runDelimAction, ha]

private theorem runDelimAction_pos {a : Turing.Action k Bool State} {sym : Option Bool}
    (ha : a.inputTape = 1) : runDelimAction a sym = delimLift a 1 .stepRight := by
  simp [runDelimAction, ha]

private theorem runDelimAction_neg_none {a : Turing.Action k Bool State} {sym : Option Bool}
    (ha : a.inputTape = -1) (hs : sym = none) : runDelimAction a sym = delimLift a 0 .run := by
  simp [runDelimAction, ha, hs]

private theorem runDelimAction_neg_some {a : Turing.Action k Bool State} {sym : Option Bool}
    {b : Bool} (ha : a.inputTape = -1) (hs : sym = some b) :
    runDelimAction a sym = delimLift a (-1) .stepLeft := by
  simp [runDelimAction, ha, hs]

private def atEndDelimAction (a : Turing.Action k Bool State) :
    MultiTapeMachine.Action k Bool (DelimState State) Empty :=
  match a.inputTape with
  | -1 => delimLift a (-1) .run
  | 0 => delimLift a 0 .atEnd
  | 1 => delimLift a 0 .atEnd

private theorem atEndDelimAction_nonneg {a : Turing.Action k Bool State} (ha : a.inputTape ≠ -1) :
    atEndDelimAction a = delimLift a 0 .atEnd := by
  cases h : a.inputTape <;> simp_all [atEndDelimAction]

private theorem atEndDelimAction_neg {a : Turing.Action k Bool State} (ha : a.inputTape = -1) :
    atEndDelimAction a = delimLift a (-1) .run := by
  simp [atEndDelimAction, ha]

/-- Run `machine` directly on the framed first component `x` of `delimit x ++ w` using the same
`k` work tapes, time `2 * t + 1`, and exact work space `s`. -/
def onDelimitedFst (machine : MultiTapePTM k Bool State) :
    MultiTapePTM k Bool (DelimState State) where
  initial := .stepRight machine.initial
  tr state symbol work _ bit :=
    match state with
    | .run q =>
      runDelimAction (Action.emptyOracleEquiv (machine.tr q symbol work Empty.elim bit)) symbol
    | .atEnd q =>
      atEndDelimAction (Action.emptyOracleEquiv (machine.tr q none work Empty.elim bit))
    | .stepRight q =>
      match symbol with
      | some true => delimIdle 1 (some (.run q))
      | _ => delimIdle 0 (some (.atEnd q))
    | .stepLeft q => delimIdle (-1) (some (.run q))

private def delimPos (x w : List Bool) (p : Fin (x.length + 2)) :
    Fin ((Cslib.Encoding.delimit x ++ w).length + 2) :=
  ⟨if p.val = x.length + 1 then 2 * x.length + 1 else 2 * p.val, by
    simp only [List.length_append, Cslib.Encoding.length_delimit]
    split_ifs <;> omega⟩

private def delimCfg (w : List Bool) {x : List Bool} (c : Cfg k Bool State x) :
    Cfg k Bool (DelimState State) (Cslib.Encoding.delimit x ++ w) where
  state := c.state.map (if c.inputPos.val = x.length + 1 then .atEnd else .run)
  inputPos := delimPos x w c.inputPos
  workTapes := c.workTapes
  workTapePos := c.workTapePos
  output := c.output

private def delimConfig (w : List Bool) {x : List Bool}
    (cfg : Config k Bool State Empty x) :
    Config k Bool (DelimState State) Empty (Cslib.Encoding.delimit x ++ w) :=
  ⟨delimCfg w cfg.tapes, Empty.elim⟩

private theorem delimIdle_apply {y : List Bool} (d : SignType)
    (next : Option (DelimState State)) (c : Cfg k Bool (DelimState State) y) :
    (Action.emptyOracleEquiv (delimIdle d next)).apply c =
      ⟨next, moveInputPos c.inputPos d, c.workTapes, c.workTapePos, c.output⟩ :=
  Cfg.ext rfl rfl (by funext i z; simp [Turing.Action.apply_workTapes])
    (by funext i; simp [Turing.Action.apply_workTapePos]) (by simp [Turing.Action.apply_output])

private theorem delimCfg_inputSymbol (w : List Bool) {x : List Bool} (c : Cfg k Bool State x)
    (hend : c.inputPos.val ≠ x.length + 1) :
    (delimCfg w c).inputSymbol = c.inputSymbol := by
  rw [Cfg.inputSymbol_eq_inputAt, Cfg.inputSymbol_eq_inputAt, inputAt, inputAt]
  by_cases h0 : c.inputPos.val = 0
  · simp [delimCfg, delimPos, h0]
  · have hlt := c.inputPos.isLt
    have hidx : 2 * c.inputPos.val - 1 = 2 * (c.inputPos.val - 1) + 1 := by omega
    simp only [delimCfg, delimPos, hend, ↓reduceIte, Nat.mul_eq_zero, OfNat.ofNat_ne_zero,
      false_or, h0, hidx, List.getElem?_eq_getElem (by omega : c.inputPos.val - 1 < x.length)]
    exact (MultiTapeTM.getElem?_delimit_append x w (by omega)).2

private theorem step_stepRight (machine : MultiTapePTM k Bool State) (w : List Bool)
    {x : List Bool} (c : Cfg k Bool State x) (q : State) (hs : c.state = some q)
    (hpos : 0 < c.inputPos.val) (bit : Bool) :
    ((onDelimitedFst machine).withCoin bit).step
      ⟨⟨some (.stepRight q), ⟨2 * (c.inputPos.val - 1) + 1, by
          simp only [List.length_append, Cslib.Encoding.length_delimit]; omega⟩,
        c.workTapes, c.workTapePos, c.output⟩, Empty.elim⟩ = delimConfig w ⟨c, Empty.elim⟩ := by
  rw [Config.eq_iff_tapes_eq, step_withCoin_of_state _ rfl]
  by_cases hend : c.inputPos.val = x.length + 1
  · have hsym : (⟨some (.stepRight q), ⟨2 * (c.inputPos.val - 1) + 1, by
        simp only [List.length_append, Cslib.Encoding.length_delimit]; omega⟩,
        c.workTapes, c.workTapePos, c.output⟩ :
        Cfg k Bool (DelimState State) (Cslib.Encoding.delimit x ++ w)).inputSymbol =
        some false := by
      rw [Cfg.inputSymbol_eq_inputAt, inputAt]
      simp only [hend, Nat.add_sub_cancel, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      exact MultiTapeTM.getElem?_delimit_append_length x w
    simp only [onDelimitedFst, hsym, delimIdle_apply]
    exact Cfg.ext (by simp [delimConfig, delimCfg, hs, hend])
      (Fin.ext (by simp [delimConfig, delimCfg, delimPos, hend])) rfl rfl rfl
  · have hsym : (⟨some (.stepRight q), ⟨2 * (c.inputPos.val - 1) + 1, by
        simp only [List.length_append, Cslib.Encoding.length_delimit]; omega⟩,
        c.workTapes, c.workTapePos, c.output⟩ :
        Cfg k Bool (DelimState State) (Cslib.Encoding.delimit x ++ w)).inputSymbol = some true := by
      rw [Cfg.inputSymbol_eq_inputAt, inputAt]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel_right]
      exact (MultiTapeTM.getElem?_delimit_append x w (by omega)).1
    simp only [onDelimitedFst, hsym, delimIdle_apply]
    exact Cfg.ext (by simp [delimConfig, delimCfg, hs, hend])
      (Fin.ext (by
        simp only [MultiTapeTM.val_moveInputPos_pos, delimConfig, delimCfg, delimPos, hend,
          ↓reduceIte, List.length_append, Cslib.Encoding.length_delimit]
        omega)) rfl rfl rfl

private theorem step_stepLeft (machine : MultiTapePTM k Bool State) (w : List Bool)
    {x : List Bool} (c : Cfg k Bool State x) (q : State) (hs : c.state = some q)
    (hlt : c.inputPos.val < x.length + 1) (bit : Bool) :
    ((onDelimitedFst machine).withCoin bit).step
      ⟨⟨some (.stepLeft q), ⟨2 * c.inputPos.val + 1, by
          simp only [List.length_append, Cslib.Encoding.length_delimit]; omega⟩,
        c.workTapes, c.workTapePos, c.output⟩, Empty.elim⟩ = delimConfig w ⟨c, Empty.elim⟩ := by
  rw [Config.eq_iff_tapes_eq, step_withCoin_of_state _ rfl]
  simp only [onDelimitedFst, delimIdle_apply]
  exact Cfg.ext (by simp [delimConfig, delimCfg, hs, hlt.ne])
    (Fin.ext (by
      simp only [MultiTapeTM.val_moveInputPos_neg, delimConfig, delimCfg, delimPos, hlt.ne,
        ↓reduceIte]
      omega)) rfl rfl rfl

private theorem delimLift_direct (machine : MultiTapePTM k Bool State) (w : List Bool)
    {x : List Bool} {cfg : Config k Bool State Empty x} {q : State} (hs : cfg.tapes.state = some q)
    (bit : Bool) (d : SignType) (next : State → DelimState State)
    (hd₁ : (((onDelimitedFst machine).withCoin bit).step (delimConfig w cfg)).tapes =
      (Action.emptyOracleEquiv (delimLift
        (Action.emptyOracleEquiv (machine.tr q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          Empty.elim bit)) d next)).apply (delimCfg w cfg.tapes))
    (hnext : next = if ((machine.withCoin bit).step cfg).tapes.inputPos.val = x.length + 1
      then .atEnd else .run)
    (hpos : moveInputPos (delimPos x w cfg.tapes.inputPos) d =
      delimPos x w ((machine.withCoin bit).step cfg).tapes.inputPos) :
    ((onDelimitedFst machine).withCoin bit).step (delimConfig w cfg) =
      delimConfig w ((machine.withCoin bit).step cfg) := by
  have hm := step_withCoin_of_state machine hs bit
  rw [Config.eq_iff_tapes_eq, hd₁, Action.emptyOracleEquiv_step]
  refine Cfg.ext (by simp [delimConfig, delimCfg, hm, hnext]) hpos
    (by simp [delimConfig, delimCfg, hm]) (by simp [delimConfig, delimCfg, hm])
    (by simp [delimConfig, delimCfg, hm])

private theorem delimLift_twoStep (machine : MultiTapePTM k Bool State) (w : List Bool)
    {x : List Bool} {cfg : Config k Bool State Empty x} {q : State} (hs : cfg.tapes.state = some q)
    (bit : Bool) (d : SignType) (next : State → DelimState State)
    (hd₁ : (((onDelimitedFst machine).withCoin bit).step (delimConfig w cfg)).tapes =
      (Action.emptyOracleEquiv (delimLift
        (Action.emptyOracleEquiv (machine.tr q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          Empty.elim bit)) d next)).apply (delimCfg w cfg.tapes))
    (hcont : ∀ (q' : State),
      ((machine.withCoin bit).step cfg).tapes.state = some q' →
      ∀ b, ((onDelimitedFst machine).withCoin b).step
        ⟨⟨some (next q'), moveInputPos (delimPos x w cfg.tapes.inputPos) d,
          ((machine.withCoin bit).step cfg).tapes.workTapes,
          ((machine.withCoin bit).step cfg).tapes.workTapePos,
          ((machine.withCoin bit).step cfg).tapes.output⟩, Empty.elim⟩ =
        delimConfig w ((machine.withCoin bit).step cfg)) :
    let d₁ := ((onDelimitedFst machine).withCoin bit).step (delimConfig w cfg)
    let c' := (machine.withCoin bit).step cfg
    (c'.tapes.state = none ∧ d₁.tapes.state = none ∧ d₁.tapes.output = c'.tapes.output ∧
      d₁.tapes.workTapePos = c'.tapes.workTapePos) ∨
    (d₁.tapes.workTapePos = c'.tapes.workTapePos ∧
      ∀ b, ((onDelimitedFst machine).withCoin b).step d₁ = delimConfig w c') := by
  have hm := step_withCoin_of_state machine hs bit
  rw [Action.emptyOracleEquiv_step] at hd₁
  cases hst : (Action.emptyOracleEquiv (machine.tr q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
      Empty.elim bit)).state with
  | none =>
    exact Or.inl ⟨by simp [hm, hst], by simp [hd₁, hst], by simp [hd₁, hm, delimCfg],
      by simp [hd₁, hm, delimCfg]⟩
  | some q' =>
    refine Or.inr ⟨by simp [hd₁, hm, delimCfg], fun b => ?_⟩
    have hcfg : ((onDelimitedFst machine).withCoin bit).step (delimConfig w cfg) =
        ⟨⟨some (next q'), moveInputPos (delimPos x w cfg.tapes.inputPos) d,
          ((machine.withCoin bit).step cfg).tapes.workTapes,
          ((machine.withCoin bit).step cfg).tapes.workTapePos,
          ((machine.withCoin bit).step cfg).tapes.output⟩, Empty.elim⟩ := by
      rw [Config.eq_iff_tapes_eq, hd₁]
      exact Cfg.ext (by simp [hst]) rfl (by simp [hm, delimCfg]) (by simp [hm, delimCfg])
        (by simp [hm, delimCfg])
    rw [hcfg]
    exact hcont q' (by simp [hm, hst]) b

private theorem moveInputPos_delimPos_pos (x w : List Bool) {p p' : Fin (x.length + 2)}
    (hend : p.val ≠ x.length + 1) (hp' : p' = moveInputPos p 1) :
    moveInputPos (delimPos x w p) 1 =
      ⟨2 * (p'.val - 1) + 1, by
        simp only [List.length_append, Cslib.Encoding.length_delimit]; omega⟩ := Fin.ext (by
  subst hp'
  have := p.isLt
  simp only [MultiTapeTM.val_moveInputPos_pos, delimPos, hend, ↓reduceIte,
    List.length_append, Cslib.Encoding.length_delimit]
  omega)

private theorem moveInputPos_delimPos_neg (x w : List Bool) {p p' : Fin (x.length + 2)}
    (h0 : p.val ≠ 0) (hend : p.val ≠ x.length + 1) (hp' : p' = moveInputPos p (-1)) :
    moveInputPos (delimPos x w p) (-1) =
      ⟨2 * p'.val + 1, by
        subst hp'
        simp only [List.length_append, Cslib.Encoding.length_delimit,
          MultiTapeTM.val_moveInputPos_neg]
        omega⟩ := Fin.ext (by
  subst hp'
  have := p.isLt
  simp only [MultiTapeTM.val_moveInputPos_neg, delimPos, hend, ↓reduceIte]
  omega)

private theorem step_onDelimitedFst_run (machine : MultiTapePTM k Bool State) (w : List Bool)
    {x : List Bool} {cfg : Config k Bool State Empty x} {q : State} (hs : cfg.tapes.state = some q)
    (hend : cfg.tapes.inputPos.val ≠ x.length + 1) (bit : Bool) :
    (((onDelimitedFst machine).withCoin bit).step (delimConfig w cfg)).tapes =
      (Action.emptyOracleEquiv (runDelimAction (Action.emptyOracleEquiv
        (machine.tr q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols Empty.elim bit))
        cfg.tapes.inputSymbol)).apply (delimCfg w cfg.tapes) := by
  have hstep := step_withCoin_of_state (onDelimitedFst machine) (c := delimConfig w cfg)
    (q := .run q) (by simp [delimConfig, delimCfg, hs, hend]) bit
  have hsym := delimCfg_inputSymbol w cfg.tapes hend
  have hwork : (delimConfig w cfg).tapes.workTapeSymbols = cfg.tapes.workTapeSymbols := rfl
  conv_rhs at hstep => simp only [onDelimitedFst, delimConfig, hsym, hwork]
  exact hstep

private theorem step_onDelimitedFst_atEnd (machine : MultiTapePTM k Bool State) (w : List Bool)
    {x : List Bool} {cfg : Config k Bool State Empty x} {q : State} (hs : cfg.tapes.state = some q)
    (hend : cfg.tapes.inputPos.val = x.length + 1) (bit : Bool) :
    (((onDelimitedFst machine).withCoin bit).step (delimConfig w cfg)).tapes =
      (Action.emptyOracleEquiv (atEndDelimAction (Action.emptyOracleEquiv
        (machine.tr q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols Empty.elim bit)))).apply
        (delimCfg w cfg.tapes) := by
  have hsym : cfg.tapes.inputSymbol = none := by
    rw [Cfg.inputSymbol_eq_inputAt, inputAt]
    simp [hend]
  have hstep := step_withCoin_of_state (onDelimitedFst machine) (c := delimConfig w cfg)
    (q := .atEnd q) (by simp [delimConfig, delimCfg, hs, hend]) bit
  have hwork : (delimConfig w cfg).tapes.workTapeSymbols = cfg.tapes.workTapeSymbols := rfl
  conv_rhs at hstep =>
    simp only [onDelimitedFst, delimConfig, hwork]
    rw [← hsym]
  exact hstep

private theorem onDelimitedFst_oneStep (machine : MultiTapePTM k Bool State) (w : List Bool)
    {x : List Bool} {cfg : Config k Bool State Empty x} {q : State}
    (hs : cfg.tapes.state = some q) (bit : Bool) :
    let d₁ := ((onDelimitedFst machine).withCoin bit).step (delimConfig w cfg)
    let c' := (machine.withCoin bit).step cfg
    (c'.tapes.state = none ∧ d₁.tapes.state = none ∧ d₁.tapes.output = c'.tapes.output ∧
      d₁.tapes.workTapePos = c'.tapes.workTapePos) ∨
    d₁ = delimConfig w c' ∨
    (d₁.tapes.workTapePos = c'.tapes.workTapePos ∧
      ∀ b, ((onDelimitedFst machine).withCoin b).step d₁ = delimConfig w c') := by
  have hm := step_withCoin_of_state machine hs bit
  let act := Action.emptyOracleEquiv
    (machine.tr q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols Empty.elim bit)
  have hpos_m : ((machine.withCoin bit).step cfg).tapes.inputPos =
      moveInputPos cfg.tapes.inputPos act.inputTape := by rw [hm, Turing.Action.apply_inputPos]
  by_cases hend : cfg.tapes.inputPos.val = x.length + 1
  · have hhd := step_onDelimitedFst_atEnd machine w hs hend bit
    cases ha : act.inputTape with
    | zero | pos =>
      have hpos' : ((machine.withCoin bit).step cfg).tapes.inputPos.val = x.length + 1 := by
        simp [hpos_m, ha, hend, moveInputPos_zero, MultiTapeTM.val_moveInputPos_pos]
      exact Or.inr (Or.inl (delimLift_direct machine w hs bit 0 .atEnd
        (by rwa [atEndDelimAction_nonneg (a := act) (by simp [ha])] at hhd) (by simp [hpos'])
        (Fin.ext (by simp [moveInputPos_zero, delimPos, hend, hpos']))))
    | neg =>
      have hpos' : ((machine.withCoin bit).step cfg).tapes.inputPos.val = x.length := by
        simp [hpos_m, ha, SignType.neg_eq_neg_one, MultiTapeTM.val_moveInputPos_neg, hend]
      exact Or.inr (Or.inl (delimLift_direct machine w hs bit (-1) .run
        (by rwa [atEndDelimAction_neg ha] at hhd) (by simp [hpos']) (Fin.ext (by
          simp only [MultiTapeTM.val_moveInputPos_neg, delimPos, hend, hpos', ↓reduceIte,
            show x.length ≠ x.length + 1 by omega]
          omega))))
  · have hhd := step_onDelimitedFst_run machine w hs hend bit
    cases ha : act.inputTape with
    | zero =>
      exact Or.inr (Or.inl (delimLift_direct machine w hs bit 0 .run
        (by rwa [runDelimAction_zero ha] at hhd)
        (by simp [hpos_m, ha, moveInputPos_zero, hend]) (by simp [hpos_m, ha, moveInputPos_zero])))
    | pos =>
      have hpos' : ((machine.withCoin bit).step cfg).tapes.inputPos =
          moveInputPos cfg.tapes.inputPos 1 := by rw [hpos_m, ha, SignType.pos_eq_one]
      exact (delimLift_twoStep machine w hs bit 1 .stepRight (by rwa [runDelimAction_pos ha] at hhd)
        fun q' hq' b => by
          rw [moveInputPos_delimPos_pos x w hend hpos']
          exact step_stepRight machine w _ q' hq' (by
            have := cfg.tapes.inputPos.isLt
            rw [hpos', MultiTapeTM.val_moveInputPos_pos]
            omega) b).imp_right Or.inr
    | neg =>
      by_cases h0 : cfg.tapes.inputPos.val = 0
      · have hsym0 : cfg.tapes.inputSymbol = none := by
          simp [Cfg.inputSymbol_eq_inputAt, inputAt, h0]
        have hpos' : ((machine.withCoin bit).step cfg).tapes.inputPos.val = 0 := by
          simp [hpos_m, ha, SignType.neg_eq_neg_one, MultiTapeTM.val_moveInputPos_neg, h0]
        exact Or.inr (Or.inl (delimLift_direct machine w hs bit 0 .run
          (by rwa [runDelimAction_neg_none ha hsym0] at hhd)
          (by simp [hpos']) (Fin.ext (by simp [moveInputPos_zero, delimPos, h0, hpos']))))
      · have hsym_s : cfg.tapes.inputSymbol = some x[cfg.tapes.inputPos.val - 1] := by
          simp [Cfg.inputSymbol_eq_inputAt, inputAt, h0,
            List.getElem?_eq_getElem (by omega : cfg.tapes.inputPos.val - 1 < x.length)]
        have hpos' : ((machine.withCoin bit).step cfg).tapes.inputPos =
            moveInputPos cfg.tapes.inputPos (-1) := by rw [hpos_m, ha, SignType.neg_eq_neg_one]
        exact (delimLift_twoStep machine w hs bit (-1) .stepLeft
          (by rwa [runDelimAction_neg_some ha hsym_s] at hhd) fun q' hq' b => by
            rw [moveInputPos_delimPos_neg x w h0 hend hpos']
            exact step_stepLeft machine w _ q' hq' (by
              have := cfg.tapes.inputPos.isLt
              rw [hpos', MultiTapeTM.val_moveInputPos_neg]
              omega) b).imp_right Or.inr

private theorem onDelimitedFst_sim (machine : MultiTapePTM k Bool State) (w : List Bool)
    {x : List Bool} : ∀ (t f : ℕ) (cfg : Config k Bool State Empty x),
    2 * t ≤ f →
    (∀ fin ∈ (ProbComp.eval (machine.runClosedConfigFrom t cfg)).support,
      fin.tapes.state = none) →
    (∀ fin ∈ (ProbComp.eval ((onDelimitedFst machine).runClosedConfigFrom f
        (delimConfig w cfg))).support, fin.tapes.state = none) ∧
    (ProbComp.eval ((onDelimitedFst machine).runClosedConfigFrom f
        (delimConfig w cfg))).map (fun c => c.tapes.output) =
      (ProbComp.eval (machine.runClosedConfigFrom t cfg)).map (fun c => c.tapes.output) := by
  intro t
  induction t with
  | zero =>
    intro f cfg _ hhalt
    have hc : cfg.tapes.state = none := hhalt cfg (by simp [runClosedConfigFrom, runConfigFrom])
    have hd : (delimConfig w cfg).tapes.state = none := by simp [delimConfig, delimCfg, hc]
    rw [(onDelimitedFst machine).eval_runClosedConfigFrom_eq_of_halted (delimConfig w cfg)
      (Nat.zero_le f) (by simp [runClosedConfigFrom, runConfigFrom, hd])]
    simp [runClosedConfigFrom, runConfigFrom, delimConfig, delimCfg, hc]
  | succ t ih =>
    intro f cfg hf hhalt
    cases hs : cfg.tapes.state with
    | none =>
      have hd : (delimConfig w cfg).tapes.state = none := by simp [delimConfig, delimCfg, hs]
      rw [(onDelimitedFst machine).eval_runClosedConfigFrom_eq_of_halted (delimConfig w cfg)
          (Nat.zero_le f) (by simp [runClosedConfigFrom, runConfigFrom, hd]),
        machine.eval_runClosedConfigFrom_eq_of_halted cfg (Nat.zero_le (t + 1))
          (by simp [runClosedConfigFrom, runConfigFrom, hs])]
      simp [runClosedConfigFrom, runConfigFrom, delimConfig, delimCfg, hs]
    | some q =>
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      rw [eval_runClosedConfigFrom_succ, eval_runClosedConfigFrom_succ]
      have hper (bit : Bool) :
          (∀ fin ∈ (ProbComp.eval ((onDelimitedFst machine).runClosedConfigFrom f'
              (((onDelimitedFst machine).withCoin bit).step (delimConfig w cfg)))).support,
            fin.tapes.state = none) ∧
          (ProbComp.eval ((onDelimitedFst machine).runClosedConfigFrom f'
              (((onDelimitedFst machine).withCoin bit).step (delimConfig w cfg)))).map
              (fun c => c.tapes.output) =
            (ProbComp.eval (machine.runClosedConfigFrom t
              ((machine.withCoin bit).step cfg))).map (fun c => c.tapes.output) := by
        have hhalt' : ∀ fin ∈ (ProbComp.eval (machine.runClosedConfigFrom t
            ((machine.withCoin bit).step cfg))).support, fin.tapes.state = none := fun fin hfin =>
          hhalt fin (by
            rw [eval_runClosedConfigFrom_succ, PMF.mem_support_bind_iff]
            exact ⟨bit, by simp, hfin⟩)
        rcases onDelimitedFst_oneStep machine w hs bit with ⟨hc', hd', hout, -⟩ | heq | ⟨-, hnext⟩
        · rw [(onDelimitedFst machine).eval_runClosedConfigFrom_eq_of_halted _ (Nat.zero_le f')
              (by simp [runClosedConfigFrom, runConfigFrom, hd']),
            machine.eval_runClosedConfigFrom_eq_of_halted _ (Nat.zero_le t)
              (by simp [runClosedConfigFrom, runConfigFrom, hc'])]
          simp [runClosedConfigFrom, runConfigFrom, hd', hout]
        · rw [heq]
          exact ih f' _ (by omega) hhalt'
        · obtain ⟨f'', rfl⟩ : ∃ f'', f' = f'' + 1 := ⟨f' - 1, by omega⟩
          rw [eval_runClosedConfigFrom_succ_of_step _ hnext]
          exact ih f'' _ (by omega) hhalt'
      refine ⟨fun fin hfin => ?_, ?_⟩
      · rw [PMF.mem_support_bind_iff] at hfin
        obtain ⟨bit, -, hb⟩ := hfin
        exact (hper bit).1 fin hb
      · rw [PMF.map_bind, PMF.map_bind]
        exact congrArg (PMF.bind _) (funext fun bit => (hper bit).2)

private theorem step_onDelimitedFst_init (machine : MultiTapePTM k Bool State) (x w : List Bool)
    (bit : Bool) :
    ((onDelimitedFst machine).withCoin bit).step
        ((onDelimitedFst machine).initialConfig (Cslib.Encoding.delimit x ++ w)) =
      delimConfig w (machine.initialConfig x) := by
  have h1 : ((onDelimitedFst machine).initialConfig (Cslib.Encoding.delimit x ++ w)) =
      ⟨⟨some (.stepRight machine.initial),
        ⟨2 * ((machine.initialConfig x).tapes.inputPos.val - 1) + 1,
          by simp only [List.length_append, Cslib.Encoding.length_delimit]; omega⟩,
        (machine.initialConfig x).tapes.workTapes, (machine.initialConfig x).tapes.workTapePos,
        (machine.initialConfig x).tapes.output⟩, Empty.elim⟩ := by
    rw [Config.eq_iff_tapes_eq]
    refine Cfg.ext rfl (Fin.ext ?_) rfl rfl rfl
    simp [MultiTapeMachine.initialConfig, Cfg.init]
  rw [h1]
  exact step_stepRight machine w (machine.initialConfig x).tapes machine.initial rfl
    (by simp [MultiTapeMachine.initialConfig, Cfg.init]) bit

/-- Running `onDelimitedFst machine` on `delimit x ++ w` for `2 * t + 1` steps halts on every
branch and produces the exact output distribution of `machine` on `x` for `t` steps. -/
theorem onDelimitedFst_runClosed (machine : MultiTapePTM k Bool State) (x w : List Bool) {t : ℕ}
    (hhalt : ∀ fin ∈ (ProbComp.eval (machine.runClosedConfigFrom t
      (machine.initialConfig x))).support, fin.tapes.state = none) :
    (∀ fin ∈ (ProbComp.eval ((onDelimitedFst machine).runClosedConfigFrom (2 * t + 1)
        ((onDelimitedFst machine).initialConfig (Cslib.Encoding.delimit x ++ w)))).support,
      fin.tapes.state = none) ∧
    ProbComp.eval ((onDelimitedFst machine).runClosed (2 * t + 1)
        (Cslib.Encoding.delimit x ++ w)) =
      ProbComp.eval (machine.runClosed t x) := by
  rw [runClosed_eq_map, runClosed_eq_map, ProbComp.eval_map, ProbComp.eval_map,
    eval_runClosedConfigFrom_succ_of_step _ (step_onDelimitedFst_init machine x w)]
  exact onDelimitedFst_sim machine w t (2 * t) (machine.initialConfig x) le_rfl hhalt

private theorem exists_runPath_of_onDelimitedFst (machine : MultiTapePTM k Bool State)
    (x w : List Bool)
    (p : (onDelimitedFst machine).toNTM.RunPath (Cslib.Encoding.delimit x ++ w))
    (hhead : p.head = (onDelimitedFst machine).toNTM.initCfg (Cslib.Encoding.delimit x ++ w)) :
    ∃ q : machine.toNTM.ComputationPath x,
      (∀ i, RunPath.visitedByTapeHead p i ⊆ RunPath.visitedByTapeHead q.toRunPath i) ∧
      ((p.last = (onDelimitedFst machine).toNTM.initCfg (Cslib.Encoding.delimit x ++ w) ∧
          q.last = machine.toNTM.initCfg x) ∨
       p.last = delimCfg w q.last ∨ p.last.state = none ∨
       (p.last.workTapePos = q.last.workTapePos ∧
         ∀ b, ((onDelimitedFst machine).withCoin b).toTM.step p.last = delimCfg w q.last)) := by
  induction p using RelSeries.inductionOn' with
  | singleton c =>
    subst hhead
    exact ⟨⟨RelSeries.singleton _ (machine.toNTM.initCfg x), rfl⟩, fun i z hz => by
      simpa [RunPath.mem_visitedByTapeHead, RelSeries.mem_def, RelSeries.singleton,
        MultiTapeNTM.initCfg, Cfg.init] using hz, Or.inl ⟨rfl, rfl⟩⟩
  | snoc p d hd ih =>
    let M' := onDelimitedFst machine
    obtain ⟨q, hvis, hlast⟩ := ih (by simpa using hhead)
    have hsame (hc : d.workTapePos = p.last.workTapePos) (i : Fin k) :
        RunPath.visitedByTapeHead (p.snoc d hd) i ⊆ RunPath.visitedByTapeHead q.toRunPath i := by
      rw [RunPath.visitedByTapeHead_snoc, hc]
      exact Finset.insert_subset
        (hvis i ((RunPath.mem_visitedByTapeHead p).mpr ⟨p.last, p.last_mem, rfl⟩)) (hvis i)
    obtain ⟨bit, rfl⟩ := (M'.step_toNTM_iff).mp hd
    simp only [RelSeries.last_snoc]
    rcases hlast with ⟨hpi, hqi⟩ | hp | hst | ⟨hpos, hnext⟩
    · have hst : (M'.withCoin bit).toTM.step p.last = delimCfg w q.last := by
        simpa only [step_withCoin_tapes_eq, ← initCfg_toNTM, ← hpi, delimConfig, ← hqi] using
          congrArg Config.tapes (step_onDelimitedFst_init machine x w bit)
      exact ⟨q, hsame ((congrArg Cfg.workTapePos hst).trans
        (by simp [hpi, hqi, delimCfg, MultiTapeNTM.initCfg, Cfg.init])), Or.inr (Or.inl hst)⟩
    · cases hqs : q.last.state with
      | none =>
        have hst := MultiTapeTM.step_of_halt (tm := (M'.withCoin bit).toTM) (cfg := p.last)
          (by simp [hp, delimCfg, hqs])
        exact ⟨q, hsame (by rw [hst]), Or.inr (Or.inl (hst.trans hp))⟩
      | some st =>
        have hqstep : machine.toNTM.Step q.last _ := (machine.step_toNTM_iff).mpr ⟨bit, rfl⟩
        let q' : machine.toNTM.ComputationPath x :=
          ⟨q.toRunPath.snoc _ hqstep, by simpa using q.head_eq⟩
        have hstep_eq : (M'.withCoin bit).toTM.step p.last =
            ((M'.withCoin bit).step (delimConfig w ⟨q.last, Empty.elim⟩)).tapes :=
          (congrArg _ hp).trans (step_withCoin_tapes_eq M' bit ⟨delimCfg w q.last, Empty.elim⟩).symm
        have hq'last : q'.last = ((machine.withCoin bit).step ⟨q.last, Empty.elim⟩).tapes :=
          (RelSeries.last_snoc q.toRunPath _ hqstep).trans
            (step_withCoin_tapes_eq machine bit ⟨q.last, Empty.elim⟩).symm
        have hvis' (hwp : ((M'.withCoin bit).toTM.step p.last).workTapePos = q'.last.workTapePos)
            (i : Fin k) : RunPath.visitedByTapeHead (p.snoc _ hd) i ⊆
              RunPath.visitedByTapeHead q'.toRunPath i := by
          rw [RunPath.visitedByTapeHead_snoc, hwp]
          simpa [q', RunPath.visitedByTapeHead_snoc] using Finset.insert_subset_insert _ (hvis i)
        rcases onDelimitedFst_oneStep machine w (cfg := ⟨q.last, Empty.elim⟩) hqs bit with
          ⟨-, hdst, -, hwp⟩ | heq | ⟨hwp, hstep⟩
        · exact ⟨q', hvis' (by rw [hstep_eq, hq'last, hwp]),
            Or.inr (Or.inr (Or.inl (hstep_eq.symm ▸ hdst)))⟩
        · have heq' : (M'.withCoin bit).toTM.step p.last = delimCfg w q'.last :=
            hstep_eq.trans ((congrArg Config.tapes heq).trans (congrArg (delimCfg w) hq'last.symm))
          exact ⟨q', hvis' (congrArg Cfg.workTapePos heq'), Or.inr (Or.inl heq')⟩
        · exact ⟨q', hvis' (by rw [hstep_eq, hq'last, hwp]),
            Or.inr (Or.inr (Or.inr ⟨by rw [hstep_eq, hq'last, hwp], fun b =>
              (congrArg _ hstep_eq).trans ((step_withCoin_tapes_eq _ b _).symm.trans
                ((congrArg Config.tapes (hstep b)).trans (congrArg (delimCfg w) hq'last.symm)))⟩))⟩
    · exact ⟨q, hsame (by rw [MultiTapeTM.step_of_halt hst]),
        Or.inr (Or.inr (Or.inl (by rwa [MultiTapeTM.step_of_halt hst])))⟩
    · exact ⟨q, hsame ((congrArg Cfg.workTapePos (hnext bit)).trans hpos.symm),
        Or.inr (Or.inl (hnext bit))⟩

/-- **`onDelimitedFst` preserves work space identically.** -/
theorem runsInSpace_toNTM_onDelimitedFst (machine : MultiTapePTM k Bool State) (x w : List Bool)
    {s : ℕ} (hs : machine.toNTM.RunsInSpace x s) :
    (onDelimitedFst machine).toNTM.RunsInSpace (Cslib.Encoding.delimit x ++ w) s := fun p => by
  obtain ⟨q, hvis, -⟩ := exists_runPath_of_onDelimitedFst machine x w p.toRunPath p.head_eq
  exact (Finset.sum_le_sum (s := Finset.univ) fun i _ => Finset.card_le_card (hvis i)).trans (hs q)

end OnDelimitedFst

end Turing.MultiTapePTM
