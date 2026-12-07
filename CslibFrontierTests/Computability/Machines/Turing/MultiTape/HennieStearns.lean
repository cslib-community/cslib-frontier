/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Machines.Turing.MultiTape.HennieStearns

/-!
# Client tests for binary `HennieStearns` simulation

Verifies via ordinary `import` (no `import all`):
1. A concrete 3-work-tape binary machine `threeTapeFlipTM` that writes on its work tapes, moves
   its work heads, emits `[input.head? != some true]`, and halts in 1 step.
2. Direct client invocations of `exists_twoWorkTape_runFrom`,
   `exists_twoWorkTape_computesInTimeAndSpace`, and `exists_twoWorkTape_computesFunInTimeAndSpace`.
-/

public section

namespace CslibFrontierTests.Computability.Machines.Turing.MultiTape.HennieStearns

open _root_.Turing _root_.Turing.MultiTapeTM

/-- Concrete 1-state, 3-work-tape binary machine halting in 1 step with negated first-bit output. -/
private noncomputable def threeTapeFlipTM : MultiTapeTM 3 Bool Unit :=
  ofTr () fun _ s _ =>
    { state := none
      output := some (s != some true)
      inputTape := 0
      workTapes := fun i => (some (i == 0), 1) }

private theorem threeTapeFlipTM_step (input : List Bool) :
    threeTapeFlipTM.runFrom (threeTapeFlipTM.initCfg input) 1 =
      Cfg.mk none (threeTapeFlipTM.initCfg input).inputPos
        (fun i z => if z = 0 then some (i == 0) else none) (fun _ => 1)
        [input.head? != some true] := by
  rw [runFrom, Function.iterate_one, step_of_state (q := ()) rfl, threeTapeFlipTM, tr_ofTr]
  refine Cfg.ext rfl (by simp [Action.apply_inputPos])
    (funext fun i => funext fun z => by
      rw [Action.apply_workTapes_eq_ite]
      simp only [MultiTapeNTM.initCfg, Cfg.init, Option.getD_some]
      by_cases hz : z = 0 <;> simp [hz])
    (funext fun i => by simp [Action.apply_workTapePos, MultiTapeNTM.initCfg]) ?_
  simp only [Action.apply_output, MultiTapeNTM.initCfg, Cfg.inputSymbol_eq_inputAt, inputAt]
  simp [List.head?_eq_getElem?]

private theorem threeTapeFlipTM_computes (input : List Bool) :
    threeTapeFlipTM.ComputesInTimeAndSpace input [input.head? != some true] 1 6 := by
  have h1 := threeTapeFlipTM_step input
  have hhalt : (threeTapeFlipTM.runFrom (threeTapeFlipTM.initCfg input) 1).Halted := by
    rw [h1]
  have hout : (threeTapeFlipTM.runFrom (threeTapeFlipTM.initCfg input) 1).output =
      [input.head? != some true] := by
    rw [h1]
  refine ⟨⟨1, hhalt, hout⟩, runsInTime_of_halted hhalt, runsInSpace_of_halted hhalt ?_⟩
  have hsp := (MultiTapeNTM.RunPath.ofDeterministic threeTapeFlipTM
    (threeTapeFlipTM.initCfg input) 1).space_le_mul_time_add_one
  have htime : (MultiTapeNTM.RunPath.ofDeterministic threeTapeFlipTM
      (threeTapeFlipTM.initCfg input) 1).time = 1 := rfl
  omega

/-- Client check for `exists_twoWorkTape_runFrom` on empty and non-empty inputs. -/
theorem twoWorkTape_runFrom_witness :
    ∃ (State₂ : Type) (_ : Fintype State₂) (tm₂ : MultiTapeTM 2 Bool State₂) (C : ℕ),
      let T₂ := C * (2 * (Nat.log2 3 + 1))
      (tm₂.runFrom (tm₂.initCfg []) T₂).Halted ∧
      (tm₂.runFrom (tm₂.initCfg []) T₂).output = [true] ∧
      (tm₂.runFrom (tm₂.initCfg [true]) T₂).Halted ∧
      (tm₂.runFrom (tm₂.initCfg [true]) T₂).output = [false] := by
  obtain ⟨State₂, hfin, tm₂, C, hsim⟩ := exists_twoWorkTape_runFrom threeTapeFlipTM
  have h0 := hsim [] 1 (by rw [threeTapeFlipTM_step])
  have h1 := hsim [true] 1 (by rw [threeTapeFlipTM_step])
  rw [threeTapeFlipTM_step] at h0 h1
  exact ⟨State₂, hfin, tm₂, C, h0.1, h0.2, h1.1, h1.2⟩

/-- Client check for `exists_twoWorkTape_computesInTimeAndSpace`. -/
theorem twoWorkTape_computesInTimeAndSpace_witness :
    ∃ (State₂ : Type) (_ : Fintype State₂) (tm₂ : MultiTapeTM 2 Bool State₂) (C : ℕ),
      ∀ input : List Bool,
        tm₂.ComputesInTimeAndSpace input [input.head? != some true]
          (C * (2 * (Nat.log2 3 + 1))) (C * (2 * (Nat.log2 3 + 1))) :=
  let ⟨State₂, hfin, tm₂, C, hsim⟩ := exists_twoWorkTape_computesInTimeAndSpace threeTapeFlipTM
  ⟨State₂, hfin, tm₂, C, fun input => hsim (threeTapeFlipTM_computes input)⟩

/-- Singleton-list encoding of a bit for the `ComputesFunInTimeAndSpace` witness. -/
@[expose] def bitEnc : Bool ↪ List Bool :=
  ⟨fun b => [b], fun _ _ h => by simpa using h⟩

/-- Client check for `exists_twoWorkTape_computesFunInTimeAndSpace` on `Bool.not`. -/
theorem twoWorkTape_computesFunInTimeAndSpace_witness :
    ∃ (State₂ : Type) (_ : Fintype State₂) (tm₂ : MultiTapeTM 2 Bool State₂) (C : ℕ),
      tm₂.ComputesFunInTimeAndSpace bitEnc bitEnc Bool.not
        (fun _ => C * (2 * (Nat.log2 3 + 1))) (fun _ => C * (2 * (Nat.log2 3 + 1))) := by
  have hfun : threeTapeFlipTM.ComputesFunInTimeAndSpace bitEnc bitEnc Bool.not
      (fun _ => 1) (fun _ => 6) := by
    intro b
    cases b
    · change threeTapeFlipTM.ComputesInTimeAndSpace [false] [true] 1 6
      simpa [show (some false != some true) = true by decide] using
        threeTapeFlipTM_computes [false]
    · change threeTapeFlipTM.ComputesInTimeAndSpace [true] [false] 1 6
      simpa [show (some true != some true) = false by decide] using
        threeTapeFlipTM_computes [true]
  exact exists_twoWorkTape_computesFunInTimeAndSpace threeTapeFlipTM hfun

end CslibFrontierTests.Computability.Machines.Turing.MultiTape.HennieStearns
