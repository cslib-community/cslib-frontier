/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Execution
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.InputFromTape

/-!
# Count-preserving virtual input

The shared input redirection compiler reads its input from two work tapes.
Its List interpretation preserves every source occurrence, including duplicate
endpoints, with the same native clock.
-/

public section

namespace Turing.MultiTapeCTM

open Cslib MultiTapeMachine

variable {k : ℕ} {Symbol State : Type} {input outer : List Symbol}

/-- Input redirection maps each source transition occurrence once. -/
theorem Nonblocking.inputFromTape {machine : MultiTapeCTM k Symbol State}
    (h : machine.Nonblocking) : Nonblocking machine.inputFromTape := by
  intro state symbol work
  rw [MultiTapeMachine.inputFromTape_tr, List.map_eq_map]
  intro empty
  exact h state _ (fun i => work (i.castAdd 2)) (List.map_eq_nil_iff.mp empty)

/-- The redirected run is the List of source endpoints with the virtual input retained. -/
theorem runList_inputFromTape (machine : MultiTapeCTM k Symbol State) (mark : Symbol)
    (fuel : ℕ) (cfg : Config k Symbol State Empty input)
    (pos : Fin (outer.length + 2)) :
    runList machine.inputFromTape fuel (InputFromTape.config mark cfg outer pos).tapes =
      (machine.runList fuel cfg.tapes).map
        (fun final =>
          (InputFromTape.config mark (Config.emptyOracleEquiv.symm final) outer pos).tapes) := by
  have h := congrArg
    (OracleComp.interpret (fun n => List.ofFn (id : Fin n → Fin n)))
    (MultiTapeMachine.runConfigFrom_inputFromTape machine chooseOccurrence chooseOccurrence_map
      Empty.elim mark fuel cfg outer pos)
  have hm := congrArg (List.map Config.tapes) h
  simpa [interpret_runConfigFrom_eq_map_runList, OracleComp.interpret_map,
    List.map_map, Function.comp_def, Config.emptyOracleEquiv] using hm

/-- A nonblocking redirected run halts within the original all-branches clock. -/
theorem HaltsWithin.inputFromTape {machine : MultiTapeCTM k Symbol State}
    (hnon : machine.Nonblocking) (mark : Symbol) {fuel : ℕ}
    (cfg : Config k Symbol State Empty input) (pos : Fin (outer.length + 2))
    (h : machine.HaltsWithin fuel cfg.tapes) :
    HaltsWithin machine.inputFromTape fuel (InputFromTape.config mark cfg outer pos).tapes := by
  apply haltsWithin_of_halted _ hnon.inputFromTape.actions_ne_nil
  intro final hfinal
  rw [runList_inputFromTape] at hfinal
  obtain ⟨original, horiginal, rfl⟩ := List.mem_map.mp hfinal
  exact h.halted_of_mem_runList horiginal

/-- Redirecting the input retains all terminal counts, even when the clock is too short
for some branches to halt. -/
theorem branchCount_inputFromTape (machine : MultiTapeCTM k Symbol State) (mark : Symbol)
    (fuel : ℕ) (cfg : Config k Symbol State Empty input) (pos : Fin (outer.length + 2))
    (verdict : List Symbol → Bool) :
    branchCount machine.inputFromTape verdict fuel (InputFromTape.config mark cfg outer pos).tapes =
      machine.branchCount verdict fuel cfg.tapes := by
  rw [← countP_runList, runList_inputFromTape, List.countP_map]
  exact countP_runList machine verdict fuel cfg.tapes

end Turing.MultiTapeCTM
