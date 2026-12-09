/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.RowSampleRank
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for Field-Independent Random Row-Sample Rank Lemma

Concrete witness checks for
`CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.RowSampleRank` under a strict `module`
import.
-/

namespace CslibFrontierTests.Computability.Circuit.Linear.MatroidGirthLB.RowSampleRank

open Cslib.Circuits.Linear.MatroidGirthLB

/-- Hamming weight helpers and `matroidGirth_le_add_one`
checked on concrete instances over `ZMod 2`. -/
example :
    hammingWeight (Pi.single (0 : Fin 2) (1 : ZMod 2)) = 1 ∧
      hammingWeight (fun _ : Fin 2 => (1 : ZMod 2)) ≤ 2 := by
  refine ⟨hammingWeight_single 0, ?_⟩
  exact hammingWeight_le_card (fun _ => 1)

/-- `matroidGirth_le_add_one` holds for a sample matrix over `ZMod 2`. -/
example :
    let M : Matrix (Fin 2) (Fin 2) (ZMod 2) := ![![1, 0], ![0, 1]]
    matroidGirth M ≤ 2 + 1 := by
  intro M
  exact matroidGirth_le_add_one (by decide) M

end CslibFrontierTests.Computability.Circuit.Linear.MatroidGirthLB.RowSampleRank
