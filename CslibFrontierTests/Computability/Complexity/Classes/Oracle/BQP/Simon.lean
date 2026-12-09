/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.Simon

/-!
# Tests for `Oracle.BQP.Simon`

Concrete witnesses exercising `simonLanguage` on positive and negative oracles, the non-emptiness
of the separating language in `BQP^B \ BPP^B`, and the two-sided relativization barrier refuting
both universal collapse and universal separation across all oracles.
-/

namespace CslibFrontierTests.OracleBQPSimon

open Cslib.Complexity Turing.MultiTapeTM

-- The empty oracle induces the constant-zero Simon function (`s = 1`, non-injective) at `n = 1`,
-- so `[true] ∈ simonLanguage ∅`, while `[] ∉ simonLanguage ∅`.
example : [true] ∈ simonLanguage ∅ ∧ ([] : List Bool) ∉ simonLanguage ∅ := by
  refine ⟨⟨fun b hb => by simpa using hb, by decide, ?_⟩, fun h => by simp [simonLanguage] at h⟩
  intro hinj
  have h := hinj (a₁ := fun _ => false) (a₂ := fun _ => true) (by
    funext j
    simp [oracleSimonFun])
  exact Bool.false_ne_true (congrFun h ⟨0, by decide⟩)

-- The witness oracle from `exists_isSimonOracle_simonLanguage_notMem_BPPWithOracle` separates
-- `simonLanguage B` between `BQP^B` and `BPP^B` (and hence `P^B`).
example : ∃ B : Set (List Bool),
    simonLanguage B ∈ BQPWithOracle B encBits ∧
    simonLanguage B ∉ BPPWithOracle B encBits ∧
    simonLanguage B ∉ PWithOracle B encBits := by
  obtain ⟨B, hB, hnotBPP⟩ := exists_isSimonOracle_simonLanguage_notMem_BPPWithOracle
  exact ⟨B, simonLanguage_mem_BQPWithOracle hB, hnotBPP,
    fun hP => hnotBPP (PWithOracle_subset_BPPWithOracle B encBits hP)⟩

-- The two-sided relativization barrier refutes both universal collapse and universal separation
-- across all oracles.
example :
    (¬ ∀ A : Set (List Bool), BPPWithOracle A encBits = BQPWithOracle A encBits) ∧
    (¬ ∀ B : Set (List Bool), BPPWithOracle B encBits ⊂ BQPWithOracle B encBits) := by
  obtain ⟨⟨A, hEq⟩, ⟨B, hSub⟩⟩ := simon_relativization_barrier
  exact ⟨fun hall => hSub.ne (hall B), fun hall => (hall A).ne hEq⟩

end CslibFrontierTests.OracleBQPSimon
