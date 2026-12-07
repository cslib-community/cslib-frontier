/-
Copyright (c) 2026 Sam Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Classes.ParityP.SumCheckCollapse
import Mathlib.Data.Nat.Prime.Basic

/-!
# Client checks for LFKN sum-check collapses (`ParityP.SumCheckCollapse`)

Strict `module` client checks exercising the extension-field arithmetic helpers, `MA` union
closure, all-modulus `ModP k` / `⊕P` collapses, the `PH = MA` collapse, and exponential modular
counting padding (`ModEXP`, `ParityEXP`).
-/

public section

namespace CslibFrontierTests.Computability.Complexity.Classes.ParityP.SumCheckCollapse

open Cslib.Circuits.Boolean Cslib.Complexity Turing.MultiTapeTM

/-- Base-`2` digit expansion and irreducible degree-`2` modulus witness over `ZMod 2`. -/
theorem basePDigits_and_irreducible_witness :
    ModSumCheck.basePDigits 2 3 5 = [1, 0, 1] ∧
    (ModSumCheck.leastIrreducibleMonicP 2 (2 ^ 2) 2).length = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨rfl, (ModSumCheck.leastIrreducibleMonicP_spec (p := 2) (w := 2) (by omega)).1⟩

/-- Concrete `MA` union closure witness on `∅` and `Set.univ`. -/
theorem union_mem_MA_witness :
    ((∅ : Set (List Bool)) ∪ Set.univ) ∈ MA encBits :=
  union_mem_MA (NP_subset_MA (P_subset_NP empty_mem_P)) (NP_subset_MA (P_subset_NP univ_mem_P))

/-- Concrete instantiations of all-modulus `ModP k`, `ModSAT k`, `⊕P`, and `PH = MA` collapses. -/
theorem modP_and_PH_collapse_checks
    (hMod6 : ModP 6 encBits ⊆ PPolyOn encBits)
    (hMod3 : ModP 3 encBits ⊆ PPolyOn encBits)
    (hParity : ParityP encBits ⊆ PPolyOn encBits) :
    ModP 6 encUnary ⊆ MA encUnary ∧
    ModSAT 3 ∈ MA encCNF ∧
    ParityP encUnary ⊆ MA encUnary ∧
    PH encUnary = MA encUnary :=
  ⟨ModP_subset_MA_of_ModP_subset_PPolyOn hMod6,
   ModSAT_mem_MA_of_ModP_subset_PPolyOn hMod3,
   ParityP_subset_MA_of_ParityP_subset_PPolyOn hParity,
   PH_eq_MA_of_ParityP_subset_PPolyOn hParity⟩

/-- Exponential modular counting identities, inclusions, and padding collapses. -/
theorem modEXP_and_parityEXP_checks
    (hModP3 : ModP 3 encBits ⊆ MA encBits)
    (hModE6 : ModEXP 6 encBits ⊆ PPolyOn encBits)
    (hParE : ParityEXP encBits ⊆ PPolyOn encBits) :
    ModEXP 2 encBits = ParityEXP encBits ∧
    (∅ : Set (List Bool)) ∈ ParityEXP encBits ∧
    ModEXP 3 encBits ⊆ MAEXP encBits ∧
    ModEXP 6 encBits ⊆ MAEXP encBits ∧
    ParityEXP encBits ⊆ MAEXP encBits :=
  ⟨ModEXP_two,
   ParityP_subset_ParityEXP (P_subset_ParityP empty_mem_P),
   ModEXP_subset_MAEXP_of_ModP_subset_MA 3 hModP3,
   ModEXP_subset_MAEXP_of_ModEXP_subset_PPolyOn hModE6,
   ParityEXP_subset_MAEXP_of_ParityEXP_subset_PPolyOn hParE⟩

end CslibFrontierTests.Computability.Complexity.Classes.ParityP.SumCheckCollapse
