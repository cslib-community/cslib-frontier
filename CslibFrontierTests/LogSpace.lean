/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Complexity.Classes.Space.Nondeterministic.DeterministicTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Streaming
import CslibFrontier.Tactic.LogSpace

/-! Logarithmic space regression witnesses: `logspace` tactic composition, a nondeterministic
machine with a looping branch, `coreCode` collision boundary, and BFS on concrete graphs. -/

namespace CslibFrontierTests.LogSpace

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### `logspace` tactic composition with a local certificate -/

private def oddOnes (word : List Bool) : Bool := word.foldl (fun b x => b ^^ x) false

private theorem computableInLogSpace_oddOnes : ComputableInLogSpace oddOnes encBits encBool := by
  obtain ⟨c, h, -⟩ := ComputableInO.foldl_bits_finite encBool (fun b x => b ^^ x) false
  exact ⟨_, c, h.mono (fun _ => le_rfl) fun _ =>
    by simpa using Nat.le_mul_of_pos_right c (Nat.succ_pos _)⟩

attribute [local program_certificate] computableInLogSpace_oddOnes

example :
    ComputableInLogSpace (fun w => !oddOnes w) encBits encBool ∧
    ComputableInLogSpace (oddOnes ∘ fun w : List Bool => w) encBits encBool := by
  constructor <;> logspace

/-! ### Nondeterministic looping branch and `coreCode` collision boundary -/

private def acceptAction : Action 0 Bool Bool :=
  { inputTape := 0, workTapes := Fin.elim0, output := some true, state := none }

private def loopAction : Action 0 Bool Bool :=
  { inputTape := 0, workTapes := Fin.elim0, output := none, state := some false }

private def loopOrAccept : MultiTapeNTM 0 Bool Bool where
  q₀ := false
  Tr q _ _ action := q = false ∧ (action = acceptAction ∨ action = loopAction)

private theorem accepts_loopOrAccept (input : List Bool) : loopOrAccept.Accepts input := by
  have hstep : loopOrAccept.Step (loopOrAccept.initCfg input)
      (acceptAction.apply (loopOrAccept.initCfg input)) := ⟨acceptAction, ⟨rfl, .inl rfl⟩, rfl⟩
  refine ⟨⟨(RelSeries.singleton _ _).cons (loopOrAccept.initCfg input) hstep, rfl⟩, ?_, ?_⟩ <;>
    simp [acceptAction]

private theorem recognizesInSpace_loopOrAccept :
    loopOrAccept.RecognizesInSpace encBits Set.univ
      fun a => 0 * (Nat.log2 (encBits a).length + 1) :=
  fun a => ⟨MultiTapeNTM.runsInSpace_zero_tapes _ _ _, by simpa using accepts_loopOrAccept a⟩

-- Breadth-first search ignores the looping branch and stops in time `2 ^ O(log₂ n)`.
example : ∃ c, (Set.univ : Set (List Bool)) ∈ DTIME encBits fun n => 2 ^ (c * (Nat.log2 n + 1)) :=
  (recognizesInSpace_loopOrAccept.mem_DTIME (s := fun n => 0 * (Nat.log2 n + 1))).imp
    fun _ h => DTIME_mono (fun _ => by simp) h

-- Initial views on distinct inputs of length 1 share `coreCode`, so the input hypothesis of
-- `coreCode_injective` cannot be dropped.
example : MultiTapeNTM.coreCode (loopOrAccept.initView [true]) =
      MultiTapeNTM.coreCode (loopOrAccept.initView [false]) ∧
    loopOrAccept.initView [true] ≠ loopOrAccept.initView [false] :=
  ⟨rfl, fun h => by
    simpa [MultiTapeNTM.initView, FiniteCfg.init] using congrArg FiniteCfg.input h⟩

/-! ### Breadth-first search on concrete graphs -/

private def pathSucc (n : ℕ) : List ℕ := if n < 3 then [n + 1] else []

example :
    Reachability.search pathSucc 2 0 = [0, 1, 2] ∧
    Reachability.search pathSucc 7 0 = [0, 1, 2, 3] ∧
    Reachability.search (fun n => [(n + 1) % 3]) 5 0 = [0, 1, 2] ∧
    Reachability.search (fun _ : ℕ => []) 4 7 = [7] := by
  decide

end CslibFrontierTests.LogSpace
