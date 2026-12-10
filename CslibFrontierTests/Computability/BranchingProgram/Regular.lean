/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.BranchingProgram.ForbesKelleyPRG
import CslibFrontier.Computability.BranchingProgram.Regular

/-!
# Tests for regular/permutation ROBPs and Forbes–Kelley arbitrary-order PRG steps

Checks the strict separation between regular and permutation ROBPs (`constBitReg`), order
sensitivity of `ReadOnceProgram.evalPerm`, and concrete `fkStep`/`fkCompose` evaluations.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.BranchingProgram.Regular

open Cslib Cslib.BranchingPrograms

/-- A width-2, length-1 regular ROBP that is not a permutation ROBP. -/
def constBitReg : ReadOnceProgram 1 (Fin 2) Bool where
  start := 0
  step _ _ b := if b then 1 else 0
  accept v := v == 1

theorem constBitReg_regular_not_perm :
    constBitReg.IsRegular ∧ ¬ constBitReg.IsPermutation := by
  refine ⟨fun t v => ?_, fun hperm => ?_⟩
  · fin_cases t; fin_cases v <;> decide
  · have h := (hperm 0 false).1 (a₁ := (0 : Fin 2)) (a₂ := (1 : Fin 2)) rfl
    cases h

end CslibFrontierTests.Computability.BranchingProgram.Regular

namespace CslibFrontierTests.Computability.BranchingProgram.ForbesKelleyPRG

open Cslib Cslib.BranchingPrograms

/-- An order-sensitive width-2, length-3 ROBP: sets state to the input bit at step `0`, flips
state on `true` at step `1`, and accepts iff final state is `1` and step `2` reads `true`. -/
def orderSensitiveProg : ReadOnceProgram 3 (Fin 2) Bool where
  start := 0
  step i s b :=
    match i.val with
    | 0 => if b then 1 else 0
    | 1 => if b then 1 - s else s
    | _ => if s = 1 && b then 1 else 0
  accept s := s == 1

/-- Swapping coordinates `0` and `2` changes the output of `orderSensitiveProg` on `(true, true,
false)`, witnessing order-sensitivity of `ReadOnceProgram.evalPerm`. -/
theorem evalPerm_orderSensitive :
    orderSensitiveProg.eval (fun i => i.val < 2) = false ∧
      orderSensitiveProg.evalPerm (Equiv.swap (0 : Fin 3) 2) (fun i => i.val < 2) = true := by
  decide

/-- Concrete check of `fkStep` and 1-round `fkCompose`. -/
theorem fkStep_and_fkCompose_check :
    fkStep (fun i : Fin 2 => decide (i = 0)) (fun i : Fin 2 => decide (i = 1)) (fun _ => true) =
        (fun _ => true) ∧
      fkCompose 1 (fun (_ : Fin 1) (i : Fin 2) => decide (i = 0))
        (fun (_ : Fin 1) (i : Fin 2) => decide (i = 1)) (fun _ => true) = (fun _ => true) := by
  decide

end CslibFrontierTests.Computability.BranchingProgram.ForbesKelleyPRG
