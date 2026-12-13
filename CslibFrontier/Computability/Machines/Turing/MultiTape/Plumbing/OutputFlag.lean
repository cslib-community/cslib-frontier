/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Deterministic

/-!
# Recording an output predicate on a work tape

A deterministic adapter consumes the source machine's output and marks a stationary
work cell if any emitted symbol matches a predicate. The source control and tape
effects each take one step.
-/

namespace Turing.MultiTapeTM


variable {k : ℕ} {Symbol State : Type*} {input : List Symbol}

private def flagAction (test : Symbol → Bool) (mark : Symbol) (a : Action k Symbol State) :
    Action (k + 1) Symbol State where
  inputTape := a.inputTape
  workTapes := Fin.lastCases (if a.output.any test then some (some mark) else none, 0) a.workTapes
  output := none
  state := a.state

/-- Consume the emitted symbols in place of writing them to the output.
The fresh last tape is marked at its head whenever an emitted symbol passes `test`. -/
public noncomputable def flagOutput (tm : MultiTapeTM k Symbol State)
    (test : Symbol → Bool) (mark : Symbol) : MultiTapeTM (k + 1) Symbol State :=
  ofTr tm.q₀ fun q i w => flagAction test mark (tm.tr q i fun j => w j.castSucc)

/-- The output flag adapter starts in the source machine's initial state. -/
@[simp] public theorem flagOutput_q₀ (tm : MultiTapeTM k Symbol State)
    (test : Symbol → Bool) (mark : Symbol) : (tm.flagOutput test mark).q₀ = tm.q₀ := by
  simp only [flagOutput, q₀_ofTr]

/-- The configuration seen by the adapter. The last tape carries only the accumulated flag. -/
@[expose] public def flagOutputCfg (test : Symbol → Bool) (mark : Symbol)
    (c : Cfg k Symbol State input) : Cfg (k + 1) Symbol State input where
  state := c.state
  inputPos := c.inputPos
  workTapes := Fin.lastCases
    (Function.update (fun _ => none) 0 (if c.output.any test then some mark else none)) c.workTapes
  workTapePos := Fin.lastCases 0 c.workTapePos
  output := []

/-- The selected flag is nonblank exactly when a matching symbol has been emitted. -/
public theorem flagOutputCfg_symbols_last (test : Symbol → Bool) (mark : Symbol)
    (c : Cfg k Symbol State input) :
    (flagOutputCfg test mark c).workTapeSymbols (Fin.last k) =
      if c.output.any test then some mark else none := by
  simp only [Cfg.workTapeSymbols, flagOutputCfg, Fin.lastCases_last, Function.update_self]

private theorem flagAction_apply (test : Symbol → Bool) (mark : Symbol)
    (a : Action k Symbol State) (c : Cfg k Symbol State input) :
    (flagAction test mark a).apply (flagOutputCfg test mark c) =
      flagOutputCfg test mark (a.apply c) := by
  refine Cfg.ext rfl rfl (funext fun j => ?_) (funext fun j => ?_) rfl
  · induction j using Fin.lastCases with
    | last =>
      simp only [flagAction, Action.apply, flagOutputCfg, Fin.lastCases_last,
        List.any_append]
      cases a.output with
      | none => simp
      | some x => cases hx : test x <;> simp [hx, Function.update_idem]
    | cast j =>
      simp only [flagAction, Action.apply, flagOutputCfg, Fin.lastCases_castSucc]
  · induction j using Fin.lastCases with
    | last =>
      simp only [flagAction, Action.apply, flagOutputCfg, Fin.lastCases_last,
        SignType.coe_zero, add_zero]
    | cast j =>
      simp only [flagAction, Action.apply, flagOutputCfg, Fin.lastCases_castSucc]

private theorem step_flagOutput (tm : MultiTapeTM k Symbol State)
    (test : Symbol → Bool) (mark : Symbol) (c : Cfg k Symbol State input) :
    (tm.flagOutput test mark).step (flagOutputCfg test mark c) =
      flagOutputCfg test mark (tm.step c) := by
  cases h : c.state with
  | none => rw [step_of_halt h, step_of_halt (show (flagOutputCfg test mark c).state = none from h)]
  | some q =>
    have hw : (fun j => (flagOutputCfg test mark c).workTapeSymbols j.castSucc) =
        c.workTapeSymbols := by
      funext j
      simp only [Cfg.workTapeSymbols, flagOutputCfg, Fin.lastCases_castSucc]
    rw [step_of_state h,
      step_of_state (show (flagOutputCfg test mark c).state = some q from h),
      flagOutput, tr_ofTr, hw]
    exact flagAction_apply test mark _ c

/-- The output flag follows the entire run, with exactly the same clock. -/
public theorem runFrom_flagOutput (tm : MultiTapeTM k Symbol State)
    (test : Symbol → Bool) (mark : Symbol) (c : Cfg k Symbol State input) (t : ℕ) :
    (tm.flagOutput test mark).runFrom (flagOutputCfg test mark c) t =
      flagOutputCfg test mark (tm.runFrom c t) :=
  (Function.Semiconj.iterate_right (f := flagOutputCfg test mark)
    (fun p => (step_flagOutput tm test mark p).symm) t c).symm

end Turing.MultiTapeTM
