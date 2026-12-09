/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Init
import CslibFrontier.Computability.PCP.ProjectionGameNorm

/-! Regression tests for ProjectionGameNorm. -/

namespace CslibFrontierTests.ProjectionGameNorm

open Cslib.PCP ProjectionGame

example :
    norm22 (fun _ : Unit × Unit => (0 : ℝ)) = 0 := by
  simp [norm22, norm22Sq]

example :
    ({ src := fun _ => (), dst := fun _ => (), proj := fun _ _ => () } :
      ProjectionGame Unit Unit Unit Unit Unit).winFrac (fun _ => ()) (fun _ => ()) = 1 := by
  simp [winFrac]

example :
    ({ src := fun _ => (), dst := fun _ => (), proj := fun _ _ => () } :
      ProjectionGame Unit Unit Unit Unit Unit).val ≤ 1 :=
  val_le_one _

end CslibFrontierTests.ProjectionGameNorm
