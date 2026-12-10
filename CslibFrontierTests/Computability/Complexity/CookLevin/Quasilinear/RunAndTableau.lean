/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.CookLevin.Correctness
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.RecordRun
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Sorted
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.WitnessLanguage

/-!
# Cook-Levin RecordRun, Sorted, WitnessLanguage, and RunTableau Tests

Consolidated concrete tests for step records, sorted tape reads, witness languages, and run
tableaux.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.Computability.Complexity.CookLevin.Quasilinear.RecordRun

open Cslib.Complexity.CookLevin.Quasilinear Turing

/-! ### The input head -/

/-- Moving left at the left end, and right at the right end of an input of length `3`, stays. -/
example : StepRecord.moveIn 3 0 .neg = 0 ∧ StepRecord.moveIn 3 4 .pos = 4 := by decide

/-- Moves inside the tape. -/
example : StepRecord.moveIn 3 2 .zero = 2 ∧ StepRecord.moveIn 3 2 .pos = 3 ∧
    StepRecord.moveIn 3 2 .neg = 1 := by decide

/-- The symbol under the input head: blank at position `0` and at `n + 1`. -/
example : StepRecord.inSym [true, false] 0 = none ∧ StepRecord.inSym [true, false] 1 = some true ∧
    StepRecord.inSym [true, false] 2 = some false ∧ StepRecord.inSym [true, false] 3 = none := by
  decide

/-- A sweeping input head of an input of length `3` is at position `t + 1` until it reaches the
right end. -/
example : (List.range 6).map (StepRecord.sweepPos 3) = [1, 2, 3, 4, 4, 4] := by decide

/-- At time `t` it reads bit `t` of the input, and a blank afterwards. -/
example : (List.range 3).map (fun t => StepRecord.inSym [true, false] (StepRecord.sweepPos 2 t)) =
    [some true, some false, none] := by
  decide

/-! ### The work tape -/

/-- A run of one work head that writes `true` and moves right at each step, from cell `0`. -/
def run (t : ℕ) : StepRecord 1 Unit where
  state := some ()
  inPos := 1
  pos _ := t
  reads _ := none
  out := .empty
  action := ⟨0, fun _ => (some (some true), 1), none, some ()⟩

/-- Cell `0` was written at step `0`; cell `1` at step `1`. -/
example : StepRecord.tapeAt run 0 2 0 = some true ∧
    StepRecord.tapeAt run 0 2 1 = some true := by decide

/-- A cell that no earlier step visited is blank, as is every cell before the first step. -/
example : StepRecord.tapeAt run 0 2 5 = none ∧ StepRecord.tapeAt run 0 0 0 = none ∧
    StepRecord.tapeAt run 0 1 1 = none := by decide

/-- A run whose head stays on cell `0`, writing `true` at step `0` and `false` afterwards. -/
def stay (t : ℕ) : StepRecord 1 Unit where
  state := some ()
  inPos := 1
  pos _ := 0
  reads _ := none
  out := .empty
  action := ⟨0, fun _ => (some (some (decide (t = 0))), 0), none, some ()⟩

/-- A later visit overwrites an earlier one. -/
example : StepRecord.tapeAt stay 0 1 0 = some true ∧ StepRecord.tapeAt stay 0 2 0 = some false := by
  decide

/-- A halted record is followed by itself. -/
example : StepRecord.Follows 3 ({ run 0 with state := none } : StepRecord 1 Unit)
    { run 0 with state := none } := ⟨rfl, rfl, rfl, rfl⟩

/-- A running record is followed by the record its action leads to: input head kept, work head
moved right, and the output view unchanged (the action of `run 0` writes no output symbol, so
pushing `none` preserves it). -/
example : StepRecord.Follows 3 (run 0) { run 1 with out := (run 0).out.push none } := by
  refine ⟨rfl, rfl, funext fun j => ?_, rfl⟩
  simp [run]

end CslibFrontierTests.Computability.Complexity.CookLevin.Quasilinear.RecordRun

namespace CslibFrontierTests.Computability.Complexity.CookLevin.Quasilinear.Sorted

open Cslib.Complexity.CookLevin.Quasilinear

/-- A run of four steps visiting cells `0, 1, 0, 1`; step `t` writes `true` exactly when `t = 0`. -/
def run (t : ℕ) : StepRecord 1 Unit where
  state := some ()
  inPos := 1
  pos _ := ((t % 2 : ℕ) : ℤ)
  reads _ := none
  out := .empty
  action := ⟨0, fun _ => (some (some (decide (t = 0))), 0), none, some ()⟩

/-- The position label of a time: its cell. -/
def label (t : ℕ) : ℕ := t % 2

/-- The sorted order of the times by the keys `t + 4 * label t`: `0, 2, 1, 3`. -/
def order : Equiv.Perm (Fin 4) := Equiv.swap 1 2

/-- The keys increase along `order`, and equal labels are exactly equal cells. -/
private theorem sorted_hyps :
    (∀ s < 4, ∀ t < 4, (run s).pos 0 = (run t).pos 0 ↔ label s = label t) ∧
    ∀ u (hu : u < 4), 0 < u →
      (order ⟨u - 1, by omega⟩ : ℕ) + 4 * label (order ⟨u - 1, by omega⟩) <
        order ⟨u, hu⟩ + 4 * label (order ⟨u, hu⟩) := by
  refine ⟨by decide, ?_⟩
  decide

/-- A repeated visit: time `2` reads cell `0`, which time `0` wrote (`true`). -/
example : StepRecord.tapeAt run 0 2 ((run 2).pos 0) = some true := by
  have h := StepRecord.tapeAt_of_sorted run 0 (M := 4) (by decide) order label
    sorted_hyps.1 sorted_hyps.2 ⟨2, by decide⟩
  rw [h]
  decide

/-- The first visit of cell `1`: the time before `1` in the sorted order is `2`, which visits
the other cell, so time `1` reads a blank. -/
example : StepRecord.tapeAt run 0 1 ((run 1).pos 0) = none := by
  have h := StepRecord.tapeAt_of_sorted run 0 (M := 4) (by decide) order label
    sorted_hyps.1 sorted_hyps.2 ⟨1, by decide⟩
  rw [h]
  decide

/-- The repeated visit of cell `1`: time `3` reads what time `1` wrote (`false`). -/
example : StepRecord.tapeAt run 0 3 ((run 3).pos 0) = some false := by
  have h := StepRecord.tapeAt_of_sorted run 0 (M := 4) (by decide) order label
    sorted_hyps.1 sorted_hyps.2 ⟨3, by decide⟩
  rw [h]
  decide

end CslibFrontierTests.Computability.Complexity.CookLevin.Quasilinear.Sorted

namespace CslibFrontierTests.Computability.Complexity.CookLevin.Quasilinear.WitnessLanguage

open Cslib Cslib.Complexity Cslib.Complexity.CookLevin.Quasilinear Cslib.Logic.PL
  Turing.MultiTapeTM

/-- The reduction of the language of all words to the 3-CNF `v ∨ v ∨ v` on one variable. -/
def forcingReduction : PolySuccinctReduction (Set.univ : Set (List Bool)) where
  addressBits _ := 0
  variableBits _ := 1
  clause _ := [(0, true), (0, true), (0, true)]
  slack := 1
  addressBits_polyTime := ComputableInPolyTime.const 0
  variableBits_polyTime := ComputableInPolyTime.const 1
  clause_polyTime := ComputableInPolyTime.const _
  length_clause _ _ := rfl
  clause_lt _ _ l hl := by
    obtain rfl : l = (0, true) := by simpa using hl
    decide
  addressBits_le _ := Nat.zero_le _
  variableBits_le x := by omega
  mem_iff _ := iff_of_true (Set.mem_univ _) ⟨fun _ => true, by decide⟩

/-- The formula of the instance `[true]` forces its variable `0`, so the word
`delimit [true] ++ [false]`, which asks for the variable numbered `0`, is in the witness
language. -/
example : delimit [true] ++ [false] ∈ forcingReduction.witnessLanguage := by
  refine (forcingReduction.delimit_append_mem_witnessLanguage_iff [true]
    (fun _ : Fin 1 => false)).2 ?_
  have hsat : forcingReduction.formula [true] ∈ SAT :=
    mem_SAT.2 ((forcingReduction.mem_iff [true]).1 (Set.mem_univ _))
  have h := (CNF.eval_eq_true_iff _ _).1 (SAT.eval_witnessBit hsat)
    [(0, true), (0, true), (0, true)] (by decide)
  obtain ⟨l, hl, hv⟩ := (Clause.eval_eq_true_iff _ _).1 h
  obtain rfl : l = (0, true) := by simpa using hl
  exact hv

end CslibFrontierTests.Computability.Complexity.CookLevin.Quasilinear.WitnessLanguage

namespace CslibFrontierTests.Computability.Complexity.CookLevin.RunTableau

open Turing.MultiTapeTM Cslib.Complexity.CookLevin

/-- Halts on the first step, having output the bit `b`. -/
private def emit (b : Bool) : Turing.MultiTapeTM 0 Bool Unit :=
  ofTr () fun _ _ _ => ⟨0, Fin.elim0, some b, none⟩

/-- The run of `emit b` on the empty input has halted after one step, with output `[b]`. -/
private theorem run_emit (b : Bool) :
    ((emit b).runFrom ((emit b).initCfg ([] ++ [])) 1).state = none ∧
      ((emit b).runFrom ((emit b).initCfg ([] ++ [])) 1).output = [b] := by
  have h : ((emit b).initCfg ([] ++ [])).state = some () := rfl
  change ((emit b).step ((emit b).initCfg ([] ++ []))).state = none ∧
    ((emit b).step ((emit b).initCfg ([] ++ []))).output = [b]
  rw [step_of_state h]
  simp [Turing.Action.apply, emit]

-- The rejecting run (output `[false]`) satisfies the run tableau: it has no acceptance clauses ...
example : (runTableau (emit false) [] 0 1).eval (runAssignment (emit false) [] []) = true :=
  eval_runTableau_runAssignment rfl

-- ... but its assignment fails the full tableau, because its output is not `[true]`.
example : (tableau (emit false) [] 0 1).eval (runAssignment (emit false) [] []) = false := by
  refine Bool.eq_false_iff.2 fun h => ?_
  have h' := (exists_eval_tableau_iff (tm := emit false) (u := []) (T := 1) (z := [])).1
    ⟨_, rfl, h⟩
  rw [(run_emit false).2] at h'
  exact absurd h'.2 (by decide)

-- No assignment at all satisfies the full tableau of the rejecting machine.
example : ¬ (tableau (emit false) [] 0 1).Satisfiable := by
  rw [tableau_satisfiable_iff]
  rintro ⟨w, hw, -, hout⟩
  obtain rfl : w = [] := List.length_eq_zero_iff.1 hw
  rw [(run_emit false).2] at hout
  exact absurd hout (by decide)

-- The accepting machine's run satisfies both.
example : (runTableau (emit true) [] 0 1).eval (runAssignment (emit true) [] []) = true ∧
    (tableau (emit true) [] 0 1).eval (runAssignment (emit true) [] []) = true :=
  ⟨eval_runTableau_runAssignment rfl,
    eval_tableau_runAssignment rfl (run_emit true).1 (run_emit true).2⟩

end CslibFrontierTests.Computability.Complexity.CookLevin.RunTableau
