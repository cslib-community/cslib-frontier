/-
Copyright (c) 2026 Nissan Hajaj, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nissan Hajaj, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.Formula.ParityComposition

/-!
# Client tests for `CslibFrontier.Computability.Circuit.Boolean.Formula.ParityComposition`

Concrete non-vacuity and boundary witnesses exercising parity-block projection under partial
assignments, the universal balanced-DNF depth bound, and pure-`ℕ` Paterson–Zwick parity-block
composition.
-/

namespace CslibFrontierTests.Computability.Circuit.Boolean.Formula.ParityComposition

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Finset
open scoped Cslib.Circuits

/-- Non-trivial partial assignment fixing one bit per block to `true` still projects `formulaSize`
and `formulaDepth` from `(f ⋄ parity 2) ∘ ρ.fill` to `f`. -/
example (f : BooleanFunction 2) :
    let ρ : PartialAssignment (Fin (2 * 2)) :=
      fun u => if (finProdFinEquiv.symm u).2 = 0 then some true else none
    formulaSize f ≤ formulaSize ((f ⋄ parity 2) ∘ ρ.fill) ∧
      formulaDepth f ≤ formulaDepth ((f ⋄ parity 2) ∘ ρ.fill) := by
  intro ρ
  have hfree : ∀ j : Fin 2, (ρ.free ∩ BitString.blockBits 2 j).Nonempty := fun j =>
    ⟨finProdFinEquiv (j, 1), mem_inter.mpr
      ⟨PartialAssignment.mem_free.mpr (by simp [ρ]),
        BitString.mem_blockBits.mpr (by simp)⟩⟩
  exact ⟨formulaSize_le_of_parityBlock_nonempty hfree,
    formulaDepth_le_of_parityBlock_nonempty hfree⟩

/-- Concrete universal balanced-DNF depth upper bound on `4` bits: `D(parity 4) ≤ 6`. -/
example : formulaDepth (parity 4) ≤ 6 :=
  (formulaDepth_le_add_clog (parity 4)).trans (by decide)

/-- Concrete pure-`ℕ` Paterson–Zwick (`Γ = 25 / 16`) size and depth composition at `m = 2`,
`r = 2`, `s = 2` (`k = 4`). -/
example :
    (175 * formulaSize (parity 2) - 126) ^ 16 * 4 ^ 25 ≤
        (400 * formulaSize (parity 2 ⋄ parity 4)) ^ 16 * 2 ^ 25 ∧
      32 * Nat.clog 2 (formulaSize (parity 2)) + 25 * formulaDepth (parity (2 ^ 2)) ≤
        32 * formulaDepth (parity 2 ⋄ parity (2 ^ 2)) + 50 * Nat.clog 2 2 + 130 := by
  have hsurj : Function.Surjective (parity 2) := by
    rintro (_ | _)
    · exact ⟨![false, false], by decide⟩
    · exact ⟨![true, false], by decide⟩
  exact ⟨formulaSize_sub_pow_sixteen_mul_pow_le_blockCompose_parity (by decide)
      (by decide) (parity 2),
    pz_depth_le_blockCompose_parity_two_pow (by decide) (by decide) hsurj⟩

end CslibFrontierTests.Computability.Circuit.Boolean.Formula.ParityComposition
