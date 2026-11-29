/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/
import CslibFrontier.Algorithms.Lean.EditDistance.HammingEmbedding
import CslibFrontier.Algorithms.Lean.EditDistance.PatternMatching

open Cslib.Algorithms.Lean.EditDistance

/-! Ordinary-import boundary regressions for `padEditEmbed` and `patternDist`. -/

/-- Equal-length Boolean inputs containing the separator `false` still have Hamming distance
preserved by `padEditEmbed`. -/
example :
    editDist Costs.unit (padEditEmbed false [false, true]) (padEditEmbed false [false, false]) =
      listHammingDist [false, true] [false, false] :=
  editDist_padEditEmbed_eq false (by rfl)

/-- Pattern `[1, 2]` matches strictly inside text `[0, 1, 2, 0]`. -/
example : patternDist [1, 2] [0, 1, 2, 0] = 0 := by
  decide
