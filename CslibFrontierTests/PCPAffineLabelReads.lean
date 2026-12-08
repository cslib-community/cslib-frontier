/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: local-only (tests)

-- The executable example unfolds the affine address calculation.
import all CslibFrontier.Computability.PCP.AffineLabelReads

/-! A checked example of ordered affine requests and capped word replies. -/

-- This module only supplies regression tests.
set_option linter.privateModule false

namespace CslibFrontierTests.PCPAffineLabelReads

open Cslib PCP

-- Over the modulus X² + X + 1, read X · X and X + (X + 1) in order.
-- The oracle echoes each true-channel request with an extra bit, which the reader drops.
example :
    (readAffineLabels true
        [⟨[false, true], []⟩, ⟨[true], [true, true]⟩] [true, true] [false, true]).run
        (fun (channel, addr) => pure (if channel then addr ++ [true] else [])) =
      pure [[true, true], [true, false]] := by
  rw [run_readAffineLabels]
  rfl

end CslibFrontierTests.PCPAffineLabelReads
