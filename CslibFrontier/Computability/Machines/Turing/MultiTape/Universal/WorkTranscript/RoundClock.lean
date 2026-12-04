/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.RunsBetween
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Encoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Tactic.Step

/-!
# Finishing a timed transcript round

Advance the fuel head by one cell, then set the continuation and completion flags from
the new fuel cell, the row-validity flag and the tagged next state. A rejected row and
an exhausted budget with a live next state both leave the completion flag blank.
-/

namespace Turing.MultiTapeTM.Universal.WorkTranscriptRow

private def clockCell (valid next remaining : Option Bool) : Option Bool :=
  if valid.isSome && next.isSome && remaining.isSome then some true else none

private def completedCell (valid next : Option Bool) : Option Bool :=
  if valid.isSome && next.isNone then some true else none

/-- Advance tape 2 by one position, then read the arity flag, next state and remaining
fuel on tapes 0, 1 and 2. Write the continuation and completion cells on tapes 3 and 4. -/
public noncomputable def finishRoundClock : MultiTapeTM 5 Bool Bool :=
  ofTr false fun q _ symbols =>
    if q then
      { inputTape := 0
        workTapes := fun i =>
          (if i = 3 then some (clockCell (symbols 0) (symbols 1) (symbols 2))
            else if i = 4 then some (completedCell (symbols 0) (symbols 1)) else none, 0)
        output := none
        state := none }
    else
      { inputTape := 0
        workTapes := fun i => (none, if i = 2 then 1 else 0)
        output := none
        state := some true }

variable {input : List Bool}

private def incrementClockHead (c : Cfg 5 Bool Unit input) : Cfg 5 Bool Unit input :=
  { c with workTapePos := Function.update c.workTapePos 2 (c.workTapePos 2 + 1) }

/-- The two flag writes after advancing the fuel head. All other tape cells are preserved. -/
public def finishRoundClockCfg (c : Cfg 5 Bool Unit input) : Cfg 5 Bool Unit input :=
  let mid := incrementClockHead c
  let go := clockCell (c.workTapeSymbols 0) (c.workTapeSymbols 1) (mid.workTapeSymbols 2)
  let done := completedCell (c.workTapeSymbols 0) (c.workTapeSymbols 1)
  { mid with
    workTapes := Function.update (Function.update c.workTapes 3
      (Function.update (c.workTapes 3) (c.workTapePos 3) go)) 4
      (Function.update (c.workTapes 4) (c.workTapePos 4) done) }

/-- The clock reaches its specified endpoint after two native steps. -/
public theorem runsBetween_finishRoundClock (c : Cfg 5 Bool Unit input) :
    RunsBetween finishRoundClock c (finishRoundClockCfg c) 2 15 := by
  apply RunsBetween.of_runFrom
  change finishRoundClock.runFrom (c.withState (some false)) (1 + 1) = _
  rw [runFrom_add, runFrom_one, runFrom_one]
  have hfirst : finishRoundClock.step (c.withState (some false)) =
      (incrementClockHead c).withState (some true) := by
    tm_step [finishRoundClock, incrementClockHead]
  rw [hfirst]
  tm_step [finishRoundClock, finishRoundClockCfg, incrementClockHead]

/-- Under a unary clock, continuation needs a valid row, a live successor and fuel
for another round. Completion only needs a valid row whose successor has halted. -/
public theorem finishRoundClockCfg_flags (c : Cfg 5 Bool Unit input) (consumed fuel : ℕ)
    (htape : c.workTapes 2 = tapeOfList (encUnary fuel))
    (hpos : c.workTapePos 2 = (consumed : ℤ)) :
    let after := finishRoundClockCfg c
    after.workTapePos 2 = ((consumed + 1 : ℕ) : ℤ) ∧
    (after.workTapeSymbols 3 ≠ none ↔
      c.workTapeSymbols 0 ≠ none ∧ c.workTapeSymbols 1 ≠ none ∧ consumed + 1 < fuel) ∧
    (after.workTapeSymbols 4 ≠ none ↔ c.workTapeSymbols 0 ≠ none ∧ c.workTapeSymbols 1 = none) := by
  intro after
  have hr : (incrementClockHead c).workTapeSymbols 2 =
      if consumed + 1 < fuel then some true else none := by
    simp only [incrementClockHead, Cfg.workTapeSymbols, Function.update_self, hpos, htape]
    rw [← Nat.cast_one (R := ℤ), ← Nat.cast_add, tapeOfList_ofNat]
    simp [encUnary_apply, List.getElem?_replicate]
  have hc : after.workTapePos 2 = ((consumed + 1 : ℕ) : ℤ) := by
    simp only [after, finishRoundClockCfg, incrementClockHead, Function.update_self, hpos,
      Nat.cast_add, Nat.cast_one]
  refine ⟨hc, ?_, ?_⟩
  · have hs : after.workTapeSymbols 3 =
        clockCell (c.workTapeSymbols 0) (c.workTapeSymbols 1)
          ((incrementClockHead c).workTapeSymbols 2) := by
      simp only [after, finishRoundClockCfg, Cfg.workTapeSymbols, incrementClockHead,
        Function.update_of_ne (by decide : (3 : Fin 5) ≠ 4),
        Function.update_of_ne (by decide : (3 : Fin 5) ≠ 2), Function.update_self]
    rw [hs, hr]
    cases c.workTapeSymbols 0 <;> cases c.workTapeSymbols 1 <;>
      (by_cases h : consumed + 1 < fuel <;> simp [clockCell, h])
  · have hs : after.workTapeSymbols 4 =
        completedCell (c.workTapeSymbols 0) (c.workTapeSymbols 1) := by
      simp only [after, finishRoundClockCfg, Cfg.workTapeSymbols, incrementClockHead,
        Function.update_of_ne (by decide : (4 : Fin 5) ≠ 2), Function.update_self]
    rw [hs]
    cases c.workTapeSymbols 0 <;> cases c.workTapeSymbols 1 <;> simp [completedCell]

variable {K : ℕ}

/-- The clock phase's result when run on the five selected work tapes. -/
@[expose] public def finishRoundClockOn (clock : Fin 5 ↪ Fin K) (c : Cfg K Bool Unit input) :
    Cfg K Bool Unit input :=
  embed clock (finishRoundClockCfg (viewCfg clock c)) c.workTapes c.workTapePos

/-- The expected tape update does not alter the configuration's state field. -/
public theorem finishRoundClockOn_state (clock : Fin 5 ↪ Fin K) (c : Cfg K Bool Unit input) :
    (finishRoundClockOn clock c).state = c.state := by
  simp only [finishRoundClockOn, embed, finishRoundClockCfg, incrementClockHead, viewCfg]

/-- Native clocks on selected tapes leave the physical input cursor and external output alone. -/
public theorem finishRoundClockOn_io (clock : Fin 5 ↪ Fin K) (c : Cfg K Bool Unit input) :
    (finishRoundClockOn clock c).inputPos = c.inputPos ∧
      (finishRoundClockOn clock c).output = c.output :=
  ⟨rfl, rfl⟩

/-- Only the two external flags can change their tape contents. -/
public theorem finishRoundClockOn_workTape (clock : Fin 5 ↪ Fin K) (c : Cfg K Bool Unit input)
    (tape : Fin K) (hgo : tape ≠ clock 3) (hdone : tape ≠ clock 4) :
    (finishRoundClockOn clock c).workTapes tape = c.workTapes tape := by
  by_cases he : tape ∈ Set.range clock
  · obtain ⟨i, rfl⟩ := he
    have hg : i ≠ 3 := fun h => hgo (congrArg clock h)
    have hd : i ≠ 4 := fun h => hdone (congrArg clock h)
    simp only [finishRoundClockOn, embed_workTapes_embed, finishRoundClockCfg,
      Function.update_of_ne hg, Function.update_of_ne hd, viewCfg]
  · simp only [finishRoundClockOn, embed, partialInv_eq_none clock he]

/-- Only the unary fuel cursor moves. -/
public theorem finishRoundClockOn_workTapePos (clock : Fin 5 ↪ Fin K) (c : Cfg K Bool Unit input)
    (tape : Fin K) (hi : tape ≠ clock 2) :
    (finishRoundClockOn clock c).workTapePos tape = c.workTapePos tape := by
  by_cases he : tape ∈ Set.range clock
  · obtain ⟨i, rfl⟩ := he
    have hn : i ≠ 2 := fun h => hi (congrArg clock h)
    simp only [finishRoundClockOn, embed_workTapePos_embed, finishRoundClockCfg, incrementClockHead,
      Function.update_of_ne hn, viewCfg]
  · simp only [finishRoundClockOn, embed, partialInv_eq_none clock he]

end Turing.MultiTapeTM.Universal.WorkTranscriptRow
