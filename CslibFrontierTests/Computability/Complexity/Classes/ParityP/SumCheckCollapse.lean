/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.ParityP.SumCheckCollapse
import CslibFrontier.Tactic.PolyTime

/-!
# Client checks for LFKN sum-check collapses (`ParityP.SumCheckCollapse`)

Strict `module` client checks providing non-trivial witnesses for `union_mem_MA`, `ModEXP`, and
`ParityEXP`.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.ParityP.SumCheckCollapse

open Cslib.Circuits.Boolean Cslib.Complexity Turing.MultiTapeTM

/-- Non-trivial concrete `MA` union closure witness on two distinct decidable languages. -/
example :
    ({w : List Bool | w.length % 2 = 1} ∪ {w : List Bool | w.length % 3 = 0}) ∈
      MA encBits := by
  have h1 : {w : List Bool | w.length % 2 = 1} ∈ MA encBits :=
    NP_subset_MA (P_subset_NP ⟨fun w => decide (w.length % 2 = 1), by polytime, fun _ => by simp⟩)
  have h2 : {w : List Bool | w.length % 3 = 0} ∈ MA encBits :=
    NP_subset_MA (P_subset_NP ⟨fun w => decide (w.length % 3 = 0), by polytime, fun _ => by simp⟩)
  exact union_mem_MA h1 h2

/-- Non-trivial concrete membership witness in `ParityEXP` and `ModEXP 2`. -/
example :
    {w : List Bool | w.length % 2 = 1} ∈ ModEXP 2 encBits ∧
    {w : List Bool | w.length % 2 = 1} ∈ ParityEXP encBits := by
  have hP : {w : List Bool | w.length % 2 = 1} ∈ P encBits :=
    ⟨fun w => decide (w.length % 2 = 1), by polytime, fun _ => by simp⟩
  have hPar : {w : List Bool | w.length % 2 = 1} ∈ ParityEXP encBits :=
    ParityP_subset_ParityEXP (P_subset_ParityP hP)
  exact ⟨ModEXP_two.symm ▸ hPar, hPar⟩

end CslibFrontierTests.Computability.Complexity.Classes.ParityP.SumCheckCollapse
