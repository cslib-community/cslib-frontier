/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Kolmogorov.BipartiteMatcher

/-! # Tests for `CslibFrontier.Computability.Kolmogorov.BipartiteMatcher` -/

public section

namespace CslibFrontierTests.Computability.Kolmogorov.BipartiteMatcher

open Cslib Cslib.Kolmogorov

/-- Concrete evaluation of `greedyLayerMatch` and `encodeMatchedLabel`: when two inputs collide on
their first edge `s = 0` (`g 0 0 = g 0 1 = 0`) and separate on `s = 1` (`g 1 1 = 1`), the online
greedy matcher assigns `0` to `(0, 0)` and `1` to `(1, 1)` with empty overflow, and their labels at
layer `0` of a `2`-layer matcher have distinct `5`-bit encodings `1` and `2` in `[0, 32)`. -/
example :
    let g : Fin 2 → Fin 3 → Fin 2 := fun s x => if s = 0 then 0 else ⟨x.val % 2, by omega⟩
    greedyLayerMatch g [0, 1, 2] = ([(0, 0, 0), (1, 1, 1)], [2]) ∧
      encodeMatchedLabel (k := 2) (.atLayer 0 0) = 1 ∧
      encodeMatchedLabel (k := 2) (.atLayer 0 1) = 2 ∧
      encodeMatchedLabel (k := 2) (.atLayer 1 0) = 9 ∧
      encodeMatchedLabel (k := 2) .overflow = 0 := by
  decide

end CslibFrontierTests.Computability.Kolmogorov.BipartiteMatcher
