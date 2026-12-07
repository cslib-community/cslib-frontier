/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.AC0ShortPointList.LowerBound

/-!
# Tests for `AC0ShortPointList.LowerBound`

Concrete checks exercising `goldreichTal`, `exists_two_rpow_le_size_goldreichTal_depthWith`,
`exists_two_rpow_le_size_goldreichTal_depth`, and `goldreichTal_notMem_AC0`.
-/

public section

namespace Cslib.Tests.Circuits.Boolean.AC0ShortPointList.LowerBound

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.AC0ShortPointList

-- Concrete depth-1, size-1 unbounded fan-in circuit computing `goldreichTal 4`:
-- since `4 / 4 = 1`, `goldreichTal 4 x = (x 2 && x 0 && x 1)`.
example :
    let C : Circuit Unbounded.signature 4 1 := Circuit.oneGate (.and 3) ![0, 1, 2]
    C.size = 1 ∧ C.depth = 1 ∧ C.Computes Unbounded.interpretation (single (goldreichTal 4)) := by
  intro C
  refine ⟨rfl, rfl, fun x => funext fun i => ?_⟩
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  have hx : ∀ y : BitString 4, C.eval Unbounded.interpretation y 0 = goldreichTal 4 y := by
    intro y
    rw [Circuit.eval_oneGate]
    revert y
    decide
  exact hx x

-- Concrete `n = 8` evaluation (`a = 2`) where two `1`-terms cancel mod 2.
example :
    goldreichTal 8 ![true, true, true, false, true, true, false, false] = false ∧
    goldreichTal 8 ![true, true, true, false, true, false, false, false] = true := by
  decide

example :
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        ∀ C : Circuit Unbounded.signature n 1,
          C.depthWith Unbounded.andOrCost ≤ 3 →
          C.Computes Unbounded.interpretation (single (goldreichTal n)) →
          (2 : ℝ) ^ (c * ((n : ℝ) * Real.log (n : ℝ)) ^ (((3 - 1 : ℕ) : ℝ)⁻¹)) ≤
            (C.size : ℝ) :=
  exists_two_rpow_le_size_goldreichTal_depthWith (d := 3) (by omega)

example :
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        ∀ C : Circuit Unbounded.signature n 1,
          C.depth ≤ 3 →
          C.Computes Unbounded.interpretation (single (goldreichTal n)) →
          (2 : ℝ) ^ (c * ((n : ℝ) * Real.log (n : ℝ)) ^ (((3 - 1 : ℕ) : ℝ)⁻¹)) ≤
            (C.size : ℝ) :=
  exists_two_rpow_le_size_goldreichTal_depth (d := 3) (by omega)

example :
    [true, true, true, false] ∈ Language.ofSlices goldreichTal ∧
    [true, true, false, false] ∉ Language.ofSlices goldreichTal ∧
    Language.ofSlices goldreichTal ∉ AC0 :=
  ⟨by rw [Language.mem_ofSlices]; decide,
   by rw [Language.mem_ofSlices]; decide,
   goldreichTal_notMem_AC0⟩

end Cslib.Tests.Circuits.Boolean.AC0ShortPointList.LowerBound
