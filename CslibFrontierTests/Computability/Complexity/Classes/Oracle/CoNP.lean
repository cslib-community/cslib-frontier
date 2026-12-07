/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Classes.Oracle.CoNP

/-!
# Tests for `CslibFrontier.Computability.Complexity.Classes.Oracle.CoNP`

Strict `module` tests exercising `coNPWithOracle`, the `TQBF` collapse, and the Baker–Gill–Solovay
separation witnesses.
-/

public section

namespace CslibFrontierTests.Computability.Complexity.Classes.Oracle.CoNP

open Cslib.Complexity _root_.Turing.MultiTapeTM

example (A : Set (List Bool)) : (∅ : Set (List Bool)) ∈ coNPWithOracle A encBits :=
  PWithOracle_subset_coNPWithOracle A encBits (P_subset_PWithOracle A encBits empty_mem_P)

example (A : Set (List Bool)) : (Set.univ : Set (List Bool)) ∈ coNPWithOracle A encBits := by
  rw [← Set.compl_empty, compl_mem_coNPWithOracle]
  exact NP_subset_NPWithOracle A encBits (P_subset_NP empty_mem_P)

example : (∅ : Set (List Bool)) ∈ coNP encBits := by
  rw [← coNPWithOracle_empty encBits]
  exact PWithOracle_subset_coNPWithOracle ∅ encBits (P_subset_PWithOracle ∅ encBits empty_mem_P)

example (L : Set (List Bool)) (hL : L ∈ PSPACE encBits) :
    L ∈ coNPWithOracle (encQBF '' TQBF) encBits := by
  rwa [coNPWithOracle_eq_PSPACE image_TQBF_pspaceComplete encBits]

example (L : Set (Cslib.Logic.PL.QBF ℕ)) (hL : L ∈ NPWithOracle (encQBF '' TQBF) encQBF) :
    Lᶜ ∈ NPWithOracle (encQBF '' TQBF) encQBF := by
  rw [NPWithOracle_image_TQBF_eq_coNPWithOracle encQBF, mem_coNPWithOracle] at hL
  exact hL

example :
    ∃ A B : Set (List Bool),
      NPWithOracle A encBits = coNPWithOracle A encBits ∧
      unaryLengthLanguage B ∈ NPWithOracle B encBits ∧
      unaryLengthLanguage B ∉ coNPWithOracle B encBits := by
  obtain ⟨A, hA⟩ := baker_gill_solovay_coNP.1
  obtain ⟨B, hB⟩ := exists_unaryLengthLanguage_notMem_coNPWithOracle
  exact ⟨A, B, hA, unaryLengthLanguage_mem_NPWithOracle B, hB⟩

end CslibFrontierTests.Computability.Complexity.Classes.Oracle.CoNP
