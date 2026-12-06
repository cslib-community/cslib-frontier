/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

import CslibFrontier.Computability.LogSpaceDerandomization.RowCompression.ClampedRow
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

/-! # Clamping a compressed row at retained and default positions -/

namespace CslibFrontierTests.RowCompressionClamp

open Finset Cslib.RowCompression

-- A default above the range is capped and an omitted position follows it. The two
-- stored coordinates can be clipped on opposite sides.
example :
    let a : State (Fin 2) := ⟨6, ![![10, -8], defaultEntry 6]⟩
    (clampState 4 a).defaultValue = 4 ∧
      (clampState 4 a).row 1 = defaultEntry (clampState 4 a).defaultValue ∧
      (clampState 4 a).row 0 0 = 4 ∧ (clampState 4 a).row 0 1 = -4 := by
  intro a
  refine ⟨?_, clampState_row_eq_default (by norm_num) (by norm_num [a]) rfl, ?_⟩ <;>
    norm_num [clampState, a]

-- The first compression preserves a retained entry of size ten. Clamping caps it
-- at five and leaves the new default three.
example :
    let Δ : ℕ → Fin 1 → Fin 2 → ℝ := fun _ _ => ![10, 0]
    let c := clampedIterate univ (fun _ => 2) (fun _ => 1) (fun _ => 1)
      (fun _ => 5) Δ ⟨0, 0⟩ 1
    c.defaultValue = 3 ∧ c.row 0 0 = 5 := by
  intro Δ c
  constructor
  · norm_num [c, clampedIterate, clampState, advance, Δ, newDefault, threshold, kthLargest,
      entrySize, Fin.univ_succ, filter_insert, filter_singleton]
  · norm_num [c, clampedIterate, clampState, advance, Δ, newDefault, threshold, kthLargest,
      entrySize, update, updateEntry, radius, defaultEntry, Fin.univ_succ, filter_insert,
      filter_singleton]

end CslibFrontierTests.RowCompressionClamp
