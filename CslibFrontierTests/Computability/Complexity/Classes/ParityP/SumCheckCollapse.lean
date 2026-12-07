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
`ParityEXP`, together with type-level checks of the `ModP k`, `ParityP`, `PH = MA`, and exponential
padding collapse theorems.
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

/-- Concrete instantiations of all-modulus `ModP k`, `ModSAT k`, `⊕P`, `PH = MA`, and `ModEXP`
padding collapses. -/
example (hMod6 : ModP 6 encBits ⊆ PPolyOn encBits)
    (hMod3 : ModP 3 encBits ⊆ PPolyOn encBits)
    (hParity : ParityP encBits ⊆ PPolyOn encBits)
    (hModE6 : ModEXP 6 encBits ⊆ PPolyOn encBits)
    (hParE : ParityEXP encBits ⊆ PPolyOn encBits) :
    ModP 6 encUnary ⊆ MA encUnary ∧
    ModSAT 3 ∈ MA encCNF ∧
    ParityP encUnary ⊆ MA encUnary ∧
    PH encUnary = MA encUnary ∧
    ModEXP 6 encBits ⊆ MAEXP encBits ∧
    ParityEXP encBits ⊆ MAEXP encBits :=
  ⟨ModP_subset_MA_of_ModP_subset_PPolyOn hMod6,
   ModSAT_mem_MA_of_ModP_subset_PPolyOn hMod3,
   ParityP_subset_MA_of_ParityP_subset_PPolyOn hParity,
   PH_eq_MA_of_ParityP_subset_PPolyOn hParity,
   ModEXP_subset_MAEXP_of_ModEXP_subset_PPolyOn hModE6,
   ParityEXP_subset_MAEXP_of_ParityEXP_subset_PPolyOn hParE⟩

end CslibFrontierTests.Computability.Complexity.Classes.ParityP.SumCheckCollapse
