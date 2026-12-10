/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module

import CslibFrontier.Computability.Complexity.Classes.Hierarchy.Time
import CslibFrontier.Computability.Machines.Turing.MultiTape.HeadCounters
import CslibFrontier.Foundations.Data.Nat.Bits.Halving

/-! Checked clients of the fixed-marker counter simulation: decrement, zero-test, and halting.
The countdown runs from a represented counter configuration, not from a length-encoded input.
-/

set_option linter.privateModule false

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.HeadCounter

private def countdown (_ : Unit) (_ : Option Bool) (zero : Fin 1 → Bool) : Instruction 1 Unit :=
  if zero 0 then ⟨0, fun _ => -1, some true, none⟩
  else ⟨0, fun _ => -1, none, some ()⟩

private theorem countdown_step_succ (input : List Bool) (n : ℕ) :
    (machine () countdown).step
      (cfg (some ()) (1 : Fin (input.length + 2)) (fun _ => n + 1) []) =
      cfg (some ()) 1 (fun _ => n) [] := by
  rw [step_cfg]
  simp [countdown, Nat.cast_add, SignType.cast]

private theorem countdown_step_zero (input : List Bool) :
    (machine () countdown).step
      (cfg (some ()) (1 : Fin (input.length + 2)) (fun _ => 0) []) =
      cfg none 1 (fun _ => 0) [true] := by
  rw [step_cfg]
  simp [countdown, SignType.cast]

-- Every natural counter value counts down and halts; the same one marker suffices throughout.
private theorem countdown_run (input : List Bool) (n : ℕ) :
    (machine () countdown).runFrom
      (cfg (some ()) (1 : Fin (input.length + 2)) (fun _ => n) []) (n + 1) =
      cfg none 1 (fun _ => 0) [true] := by
  induction n with
  | zero => exact countdown_step_zero input
  | succ n ih =>
    rw [show n + 1 + 1 = 1 + (n + 1) by omega, runFrom_add, runFrom_one,
      countdown_step_succ, ih]

example (input : List Bool) (n : ℕ) :
    let c := (machine () countdown).runFrom
      (cfg (some ()) (1 : Fin (input.length + 2)) (fun _ => n) []) (n + 1)
    c.Halted ∧ c.output = [true] ∧ ∀ i, c.workTapePos i = 0 := by
  dsimp only
  rw [countdown_run]
  simp [cfg]

-- The invariant applies to initialized executions and all times, not only to represented starts.
example (input : List Bool) (t : ℕ) (i : Fin 1) (z : ℤ) (hz : z ≠ 0) :
    ((machine () countdown).runFrom ((machine () countdown).initCfg input) t).workTapes i z =
      none := by
  by_contra h
  exact hz (run_support () countdown input t i z h)

/-! ### Clocked time-hierarchy diagonal checks -/

namespace CslibFrontierTests.HierarchyTheorems

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal

example : ((List.range 13).map fun i => Nat.halfBit ((· / 2)^[i] 13)).flatten =
    [true, false, true, true] := by
  rw [Nat.flatten_map_range_halfBit le_rfl]
  decide

example (J : ℕ → ℕ) : timeDiagonal J [] = false := rfl

private def answer (b : Bool) : MultiTapeTM 0 Bool Unit :=
  MultiTapeTM.ofTr () fun _ _ _ =>
    { inputTape := 0, workTapes := Fin.elim0, output := some b, state := none }

private theorem runFrom_answer (b : Bool) (x : List Bool) {t : ℕ} (ht : 1 ≤ t) :
    ((answer b).runFrom ((answer b).initCfg x) t).Halted ∧
      ((answer b).runFrom ((answer b).initCfg x) t).output = [b] := by
  have h1 : ((answer b).runFrom ((answer b).initCfg x) 1).state = none ∧
      ((answer b).runFrom ((answer b).initCfg x) 1).output = [b] := by
    change ((answer b).step _).state = none ∧ ((answer b).step _).output = [b]
    rw [MultiTapeTM.step_of_state (q := ()) rfl]
    simp [answer, Action.apply]
  rw [MultiTapeTM.runFrom_eq_of_halt _ _ ht h1.1]
  exact h1

private def unitNum : Unit ↪ ℕ := ⟨fun _ => 0, fun _ _ _ => rfl⟩

example (b : Bool) (J : ℕ → ℕ) (hJ : ∀ n, 1 ≤ J n) (pad : List Bool)
    (hpad : 2 ^ (eDesc (desc unitNum eBit (answer b))).length ≤ pad.length) :
    timeDiagonal J (delimit (eDesc (desc unitNum eBit (answer b))) ++ pad) = !b := by
  have hshort : Diagonal.shortDesc (delimit (eDesc (desc unitNum eBit (answer b))) ++ pad) := by
    rw [Diagonal.shortDesc, undelimit_delimit_append, List.length_append, length_delimit]
    exact decide_eq_true (by omega)
  obtain ⟨hhalt, hout⟩ := runFrom_answer b (delimit (eDesc (desc unitNum eBit (answer b))) ++ pad)
    (hJ (delimit (eDesc (desc unitNum eBit (answer b))) ++ pad).length)
  simp only [timeDiagonal, hshort, ↓reduceIte]
  exact clockedDiagonal_desc unitNum (answer b) pad J hhalt hout

end CslibFrontierTests.HierarchyTheorems
