/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.VNPComplete
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum

/-!
# Client Tests for Valiant's `VNP`-Completeness of the Permanent

Concrete instantiations of `permFamily_isVNPComplete` over characteristic `0` (`ℚ`) and odd prime
characteristic (`ZMod 3`), of `permFamily_isVNPComplete_of_two_mul_eq_one` over the non-field
commutative ring `ZMod 9` (`2 * 5 = 1`), of `IsVNPComplete.mem_VP_iff`, and of the characteristic-2
boundary over `ZMod 2` where `2` is not invertible and `permFamily` coincides with `detFamily`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Arithmetic.Permanent.VNPComplete

open Cslib.Circuits.Arithmetic

/-- Concrete `VNP`-completeness and `VP` equivalence over `ℚ` (characteristic `0`). -/
example :
    IsVNPComplete (permFamily ℚ) ∧ (permFamily ℚ ∈ VP ℚ ↔ VNP ℚ ⊆ VP ℚ) :=
  let h := permFamily_isVNPComplete (K := ℚ) (by norm_num)
  ⟨h, h.mem_VP_iff⟩

/-- Concrete `VNP`-completeness and `VP` equivalence over `ZMod 3` (odd prime field). -/
example :
    IsVNPComplete (permFamily (ZMod 3)) ∧
      (permFamily (ZMod 3) ∈ VP (ZMod 3) ↔ VNP (ZMod 3) ⊆ VP (ZMod 3)) :=
  let h := permFamily_isVNPComplete (K := ZMod 3) (by decide)
  ⟨h, h.mem_VP_iff⟩

/-- Concrete ring-level `VNP`-completeness over the non-field `ZMod 9` (`2 * 5 = 1`). -/
example :
    IsVNPComplete (permFamily (ZMod 9)) ∧
      (permFamily (ZMod 9) ∈ VP (ZMod 9) ↔ VNP (ZMod 9) ⊆ VP (ZMod 9)) :=
  let h := permFamily_isVNPComplete_of_two_mul_eq_one (K := ZMod 9) (half := 5) (by decide)
  ⟨h, h.mem_VP_iff⟩

/-- Characteristic-2 boundary: `2` has no inverse in `ZMod 2` and `permFamily (ZMod 2)` equals
`detFamily (ZMod 2)` (`permanent = det` in characteristic `2`). -/
example :
    (¬ ∃ half : ZMod 2, 2 * half = 1) ∧ permFamily (ZMod 2) = detFamily (ZMod 2) := by
  refine ⟨by decide, ?_⟩
  cases h : permFamily (ZMod 2)
  cases h' : detFamily (ZMod 2)
  have hpoly : ∀ n, (genericMatrix (ZMod 2) n).permanent = (genericMatrix (ZMod 2) n).det := by
    intro n
    rw [Matrix.permanent, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
    · simp [hs]
    · simp only [hs, Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_zsmul]
      ext m
      simp [CharTwo.neg_eq]
  rw [← h, ← h']
  dsimp only [permFamily, detFamily]
  congr 1
  funext n
  exact hpoly n

end CslibFrontierTests.Computability.Circuit.Arithmetic.Permanent.VNPComplete
