/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.ProjectionGameNorm

/-! Regression tests for ProjectionGameNorm. -/

namespace CslibFrontierTests.ProjectionGameNorm

open Cslib.PCP ProjectionGame

example {V AV : Type} [Fintype V] [Fintype AV] (g : V × AV → ℝ) : 0 ≤ norm22 g :=
  norm22_nonneg g

example {U V E AU AV : Type} [Fintype U] [Fintype V] [Fintype E] [Fintype AU] [Fintype AV]
    [DecidableEq AV] (G : ProjectionGame U V E AU AV) (f : U → AU) (g₀ : V → AV) :
    0 ≤ G.winFrac f g₀ :=
  winFrac_nonneg G f g₀

example {U V E AU AV : Type} [Fintype U] [Fintype V] [Fintype E] [Fintype AU] [Fintype AV]
    [Nonempty E] [DecidableEq U] [DecidableEq V] [DecidableEq AV]
    [Nonempty AU] [Nonempty AV] (G : ProjectionGame U V E AU AV) : G.val ≤ 1 :=
  val_le_one G

end CslibFrontierTests.ProjectionGameNorm
