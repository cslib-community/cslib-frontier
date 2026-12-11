/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Deterministic

/-!
# Counted head motion on a read-only width tape

A fixed two-state machine first moves its heads by `enter`, then moves them by `stride` once
for each nonblank symbol scanned on tape `clock`. At the first blank it moves by `leave` and
halts. No transition changes a tape, the input head or the output. The native run has the stated
head positions at every marker and takes two transitions in addition to the marker count.
-/

public section

namespace Turing.MultiTapeTM

variable {k : ℕ} {Symbol : Type*} {input : List Symbol}

/-- A read-only marker scan with fixed entry, per-marker and exit motions. -/
@[expose] def countedMotion (clock : Fin k) (enter stride leave : Fin k → SignType) :
    MultiTapeTM k Symbol Bool :=
  let motion (δ : Fin k → SignType) (q : Option Bool) : Action k Symbol Bool :=
    ⟨0, fun i => (none, δ i), none, q⟩
  ofTr false fun q _ work =>
    if !q then motion enter (some true)
    else if (work clock).isSome then motion stride (some true) else motion leave none

namespace CountedMotion

variable (clock : Fin k) (enter stride leave : Fin k → SignType) (c : Cfg k Symbol Unit input)

/-- The head position after entering the scan and consuming `n` markers. -/
@[expose] def position (i : Fin k) (n : ℕ) : ℤ :=
  c.workTapePos i + (enter i : ℤ) + n * (stride i : ℤ)

private def progress (n : ℕ) : Cfg k Symbol Bool input :=
  ⟨some true, c.inputPos, c.workTapes, fun i => position enter stride c i n, c.output⟩

/-- The physical result after `n` markers and the terminal motion. -/
@[expose] def finish (n : ℕ) : Cfg k Symbol Unit input :=
  ⟨none, c.inputPos, c.workTapes, fun i => position enter stride c i n + (leave i : ℤ), c.output⟩

private theorem runFrom_progress (n : ℕ) (hn : ∀ j < n,
    c.workTapes clock (position enter stride c clock j) ≠ none) :
    (countedMotion clock enter stride leave).runFrom (c.withState (some false)) (n + 1) =
      progress enter stride c n := by
  induction n with
  | zero =>
    rw [runFrom_one, step_of_state (by rfl)]
    simp [countedMotion, Action.apply, progress, position, Cfg.withState]
  | succ n ih =>
    rw [runFrom_succ, ih (fun j hj => hn j (by omega)), step_of_state (by rfl)]
    have hs : ((progress enter stride c n).workTapeSymbols clock).isSome := by
      exact Option.isSome_iff_ne_none.mpr (hn n (by omega))
    simp only [countedMotion, tr_ofTr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hs]
    simp [Action.apply, progress, position, add_mul, add_assoc]

/-- The exact run and first halting time from arbitrary tapes and signed head positions. -/
theorem run (n : ℕ) (hn : ∀ j < n, c.workTapes clock (position enter stride c clock j) ≠ none)
    (he : c.workTapes clock (position enter stride c clock n) = none) :
    let tm := countedMotion clock enter stride leave
    tm.runFrom (c.withState (some false)) (n + 2) = (finish enter stride leave c n).withState none ∧
      tm.HaltsAt (c.withState (some false)) (n + 2) := by
  have hr : (countedMotion clock enter stride leave).runFrom (c.withState (some false)) (n + 2) =
      (finish enter stride leave c n).withState none := by
    rw [runFrom_succ, runFrom_progress clock enter stride leave c n hn, step_of_state (by rfl)]
    have hs : (progress enter stride c n).workTapeSymbols clock = none := he
    simp only [countedMotion, tr_ofTr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hs]
    simp [Action.apply, finish, progress, Cfg.withState]
  refine ⟨hr, hr ▸ rfl, ?_⟩
  intro j hj
  cases j with
  | zero => exact Option.some_ne_none _
  | succ j =>
    rw [runFrom_progress clock enter stride leave c j (fun i hi => hn i (by omega))]
    exact Option.some_ne_none _

/-- At any time a head is at its initial position, one of the marker positions or its final
position. The description includes runs continued past halting. -/
theorem workTapePos_runFrom (n : ℕ)
    (hn : ∀ j < n, c.workTapes clock (position enter stride c clock j) ≠ none)
    (he : c.workTapes clock (position enter stride c clock n) = none) (m : ℕ) (i : Fin k) :
    let tm := countedMotion clock enter stride leave
    let p := (tm.runFrom (c.withState (some false)) m).workTapePos i
    p = c.workTapePos i ∨ (∃ j ≤ n, p = position enter stride c i j) ∨
      p = (finish enter stride leave c n).workTapePos i := by
  cases m with
  | zero => exact Or.inl rfl
  | succ m =>
    by_cases hm : m ≤ n
    · right; left
      refine ⟨m, hm, ?_⟩
      rw [runFrom_progress clock enter stride leave c m (fun j hj => hn j (by omega))]
      rfl
    · right; right
      obtain ⟨hr, hh⟩ := run clock enter stride leave c n hn he
      rw [hh.runFrom_eq (by omega), hr]
      rfl

end CountedMotion

end Turing.MultiTapeTM
