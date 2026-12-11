/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Problems.USTCON.AdviceLogSpace

/-!
# Concrete parameter and membership checks for `USTCON.AdviceLogSpace`

Exercises concrete advice-schedule parameters (`utsDeg`, `utsAdviceLen`) and verifies that the
encoded `USTCON` language placed in `LWithAdvice utsAdviceLen` and `LPoly` distinguishes concrete
positive (`edgeTwo`) and negative (`emptyTwo`) instances.
-/

namespace CslibFrontierTests.USTCON.AdviceLogSpace

open Cslib.Complexity

/-- Concrete advice-schedule values at `m = 0` and `m = 10` (the encoded length of `edgeTwo`). -/
example :
    utsDeg 0 = 2 ∧ utsDeg 10 = 5 ∧ 0 < utsAdviceLen 10 := by
  have hsq0 : Nat.sqrt 0 = 0 := Nat.sqrt_zero
  have hsq10 : Nat.sqrt 10 = 3 := by
    refine le_antisymm ?_ (Nat.le_sqrt.mpr (by decide))
    exact Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by decide))
  refine ⟨by simp [utsDeg, hsq0], by simp [utsDeg, hsq10], ?_⟩
  unfold utsAdviceLen utsDeg
  positivity

/-- The encoded language `encUSTCON '' USTCON` contains `encUSTCON edgeTwo` and excludes
`encUSTCON emptyTwo`, witnessing that `USTCON_mem_LWithAdvice_of_universalTraversal` is
non-trivial. -/
example :
    encUSTCON USTCONInstance.edgeTwo ∈ encUSTCON '' USTCON ∧
      encUSTCON USTCONInstance.emptyTwo ∉ encUSTCON '' USTCON ∧
      encUSTCON '' USTCON ∈ LWithAdvice utsAdviceLen := by
  refine ⟨⟨_, USTCONInstance.edgeTwo_mem_USTCON, rfl⟩, ?_,
    USTCON_mem_LWithAdvice_of_universalTraversal⟩
  rintro ⟨I, hI, hEq⟩
  exact USTCONInstance.emptyTwo_notMem_USTCON (encUSTCON.injective hEq ▸ hI)

end CslibFrontierTests.USTCON.AdviceLogSpace
