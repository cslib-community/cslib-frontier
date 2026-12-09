/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests for JensenShannonInfo)

import CslibFrontier.Probability.JensenShannonInfo

namespace CslibFrontierTests.Probability.JensenShannonInfo

open Cslib.Probability.PMF

/-- Squared Hellinger distance between pure `true` and pure `false` is bounded by their `jsDiv`. -/
example : hellingerSq (PMF.pure true) (PMF.pure false) ≤ jsDiv (PMF.pure true) (PMF.pure false) :=
  hellingerSq_le_jsDiv (PMF.pure true) (PMF.pure false)

end CslibFrontierTests.Probability.JensenShannonInfo
