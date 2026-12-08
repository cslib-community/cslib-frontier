/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.EXP.TruthTableHierarchy
import CslibFrontier.Computability.Complexity.Problems.BoundedHalting

/-!
# Tests for bounded truth-table non-sparseness and the completeness hierarchy on `E` and `EXP`

Exercises every public theorem of
`CslibFrontier.Computability.Complexity.Classes.EXP.TruthTableHierarchy` on concrete witnesses.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.EXP.TruthTableHierarchy

open Cslib.Complexity Turing.MultiTapeTM

/-- Homer–Kurtz–Royer recovers many-one hardness of `BoundedHalting` from its `1`-truth-table
hardness on `E`. -/
example : PolyTimeHard @E encBits BoundedHalting :=
  PolyTimeKTruthTableHard.polyTimeHard_of_E
    (fun _ enc L hL => (BoundedHalting.polyTimeHard_E enc L hL).polyTimeKTruthTableReducible_one)

/-- Homer–Kurtz–Royer recovers many-one hardness of `BoundedHalting` from its `1`-truth-table
hardness on `EXP`. -/
example : PolyTimeHard @EXP encBits BoundedHalting :=
  PolyTimeKTruthTableHard.polyTimeHard_of_EXP
    (fun _ enc L hL => (BoundedHalting.polyTimeHard_EXP enc L hL).polyTimeKTruthTableReducible_one)

/-- `BoundedHalting` is not sparse via `PolyTimeBTTHard` on `E` and `EXP`. -/
example : BoundedHalting ∉ SPARSE encBits :=
  PolyTimeBTTHard.not_mem_SPARSE_of_E
    (fun _ enc L hL => (BoundedHalting.polyTimeHard_E enc L hL).polyTimeBTTReducible)

example : BoundedHalting ∉ SPARSE encBits :=
  PolyTimeBTTHard.not_mem_SPARSE_of_EXP
    (fun _ enc L hL => (BoundedHalting.polyTimeHard_EXP enc L hL).polyTimeBTTReducible)

/-- The single `D ∈ E` witness does not `≤ᵖ_{btt}`-reduce to the unary language
`{w | ∀ b ∈ w, b = true}` (which is sparse). -/
example : ∃ D ∈ E encBits,
    ¬ PolyTimeBTTReducible encBits encBits D {w : List Bool | ∀ b ∈ w, b = true} := by
  obtain ⟨D, hDE, hnot⟩ := exists_mem_E_forall_sparse_not_polyTimeBTTReducible
  exact ⟨D, hDE, hnot encBits _ (mem_SPARSE_of_unary fun _ h => h)⟩

/-- Strict separation at `k = 1` (`≤ᵖ_{2-tt}`-complete for `E` and `EXP`, yet not `≤ᵖ_{1-tt}`-hard
and hence not `≤ᵖₘ`-hard) and at `k = 2`. -/
example : ∃ A : Set (List Bool),
    PolyTimeKTruthTableComplete 2 @E encBits A ∧
    PolyTimeKTruthTableComplete 2 @EXP encBits A ∧
    ¬ PolyTimeKTruthTableHard 1 @E encBits A ∧
    ¬ PolyTimeHard @E encBits A := by
  obtain ⟨A, hE, hEXP, hnot1, _⟩ := exists_mem_E_kTruthTableComplete_not_prev 1
  exact ⟨A, hE, hEXP, hnot1,
    fun hm => hnot1 fun _ enc L hL => (hm enc L hL).polyTimeKTruthTableReducible_one⟩

example : ∃ A : Set (List Bool),
    PolyTimeKTruthTableComplete 3 @E encBits A ∧
    ¬ PolyTimeKTruthTableHard 2 @EXP encBits A := by
  obtain ⟨A, hE, _, _, hnot2⟩ := exists_mem_E_kTruthTableComplete_not_prev 2
  exact ⟨A, hE, hnot2⟩

/-- `≤ᵖ_{tt}`-complete not `≤ᵖ_{btt}`-hard, and `≤ᵖ_T`-complete not `≤ᵖ_{tt}`-hard. -/
example : ∃ A : Set (List Bool),
    PolyTimeTruthTableComplete @E encBits A ∧ ¬ PolyTimeBTTHard @EXP encBits A := by
  obtain ⟨A, hE, _, _, hnot⟩ := exists_mem_E_truthTableComplete_not_bttHard
  exact ⟨A, hE, hnot⟩

example : ∃ A : Set (List Bool),
    PolyTimeTuringComplete @EXP encBits A ∧ ¬ PolyTimeTruthTableHard @E encBits A := by
  obtain ⟨A, _, hEXP, hnot, _⟩ := exists_mem_E_turingComplete_not_truthTableHard
  exact ⟨A, hEXP, hnot⟩

end CslibFrontierTests.Computability.Complexity.Classes.EXP.TruthTableHierarchy
