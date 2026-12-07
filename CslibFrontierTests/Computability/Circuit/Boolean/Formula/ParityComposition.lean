/-
Copyright (c) 2026 Nissan Hajaj, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nissan Hajaj, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.Formula.ParityComposition
import Mathlib.Tactic.Linarith

/-!
# Client tests for `CslibFrontier.Computability.Circuit.Boolean.Formula.ParityComposition`

Concrete non-vacuity and boundary witnesses exercising parity-block projection under partial
assignments, the universal balanced-DNF depth bound, pure-`ℕ` Paterson–Zwick parity-block
composition, and Håstad parity-block size and depth composition.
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
  exact ⟨formulaSize_sub_pow_sixteen_mul_pow_le_blockCompose_parity (by decide) (by decide)
      (by decide) (by decide) (parity 2),
    pz_depth_le_blockCompose_parity_two_pow (by decide) (by decide) (by decide) (by decide) hsurj⟩

/-- Concrete instantiation of the Håstad (`Γ = 2 - δ`) parity-block size and depth composition
theorems at `δ = 1 / 2`, `m = 2`, `k = 2 ^ 3 = 8`. -/
example :
    (∃ C : ℝ, 0 < C ∧
      (formulaSize (parity 2) : ℝ) ≤
        2 * C * (Real.log (2 * (2 : ℝ)) / (8 : ℝ)) ^ ((2 : ℝ) - (1 / 2 : ℝ)) *
          (formulaSize (parity 2 ⋄ parity 8) : ℝ) + 6) ∧
    (∃ C : ℝ, 0 < C ∧
      (formulaDepth (parity 2) : ℝ) / 4 +
          (1 - (1 / 2 : ℝ) / 2) * (formulaDepth (parity (2 ^ 3)) : ℝ) ≤
        (formulaDepth (parity 2 ⋄ parity (2 ^ 3)) : ℝ) +
          ((2 : ℝ) - (1 / 2 : ℝ)) * Real.logb 2 (Real.log (2 * (2 : ℝ))) + C) ∧
    (∃ (C : ℝ) (M₀ : ℕ), 0 < C ∧ ∀ m ≥ M₀, ∃ f : BooleanFunction m,
      2 ^ m < 3 * m * formulaSize f ∧ m ≤ formulaDepth f + Nat.clog 2 (3 * m)) := by
  have hsurj : Function.Surjective (parity 2) := by
    rintro (_ | _)
    · exact ⟨![false, false], by decide⟩
    · exact ⟨![true, false], by decide⟩
  have hlog4 : Real.log 4 ≤ 3 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    linarith
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨C, hC, hbound⟩ := formulaSize_blockCompose_parity_of_hastad (δ := 1 / 2) (by norm_num)
    refine ⟨C, hC, ?_⟩
    have hp : Real.log (2 * ((2 : ℕ) : ℝ)) / ((8 : ℕ) : ℝ) ≤ 1 / 2 := by
      rw [show 2 * ((2 : ℕ) : ℝ) = 4 by norm_num, show ((8 : ℕ) : ℝ) = 8 by norm_num,
        div_le_iff₀ (by norm_num)]
      linarith
    simpa only [Nat.cast_ofNat] using hbound (by decide) (by decide) hp (parity 2)
  · obtain ⟨C, hC, hbound⟩ :=
      hastad_depth_blockCompose_parity_two_pow (δ := 1 / 2) (by norm_num) (by norm_num)
    refine ⟨C, hC, ?_⟩
    have hs : 2 * Real.log (2 * ((2 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (3 : ℕ) := by
      rw [show 2 * ((2 : ℕ) : ℝ) = 4 by norm_num, show (2 : ℝ) ^ (3 : ℕ) = 8 by norm_num]
      linarith
    simpa only [Nat.cast_ofNat] using hbound (by decide) hsurj 3 hs
  · obtain ⟨C, M₀, hC, hhard⟩ :=
      exists_hard_function_hastad_depth_blockCompose_parity (δ := 1 / 2) (by norm_num)
    refine ⟨C, M₀, hC, fun m hm => ?_⟩
    obtain ⟨f, hsz, hdp, -⟩ := hhard m hm
    exact ⟨f, hsz, hdp⟩

end CslibFrontierTests.Computability.Circuit.Boolean.Formula.ParityComposition
