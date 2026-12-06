/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.QueryComplexity.FractionalBlockSensitivity

/-!
# Tests for fractional block sensitivity and marginal stability

Two boundary witnesses for the deviations from the source recorded in the module docstring: the
tolerance `ε = ⊤`, which the source excludes, and the empty block, which the source excludes and
the definition admits with weight zero.
-/

public section

namespace CslibFrontierTests.FractionalBlockSensitivity

open Cslib Cslib.BitString Cslib.QueryComplexity
open scoped ENNReal NNReal

/-- The boundary `ε = ⊤`: every distribution is then in `D_ε(z)`, so `0`-stability says that no
distribution changes the value. This fails if `⊤` were excluded from the tolerances, or if
`0 * ⊤` did not bound the probability by `0`. -/
example {n : ℕ} {f : BooleanFunction n} {z : BitString n} (h : IsMarginallyStableAt 0 f z)
    (p : PMF (BitString n)) : p.toOuterMeasure {z' | f z' ≠ f z} = 0 := by
  have := h ⊤ p fun _ => le_top
  simpa using this

/-- The empty block: with one coordinate the empty block is among the blocks, and the first
coordinate has `fbs = 1` at every point. This fails if the empty block could carry weight, since
the supremum would then be unbounded and its value would not be `1`. -/
example (z : BitString 1) : fractionalBlockSensitivityAt (fun x : BitString 1 => x 0) z = 1 := by
  refine le_antisymm (by simpa using fractionalBlockSensitivityAt_le_card _ z)
    (one_le_fractionalBlockSensitivityAt (B := {0}) ?_)
  simp [IsSensitiveBlock]

end CslibFrontierTests.FractionalBlockSensitivity
