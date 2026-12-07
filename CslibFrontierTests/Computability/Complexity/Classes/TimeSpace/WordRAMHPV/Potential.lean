/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Potential

/-!
# Tests for Word-RAM HPV Potential
-/

open Cslib.WordRAM.HPV

example : hpvGTilde 256 ≤ 256 := by
  norm_num [hpvGTilde]

example : hpvGTilde 10 ≤ 10 := by
  norm_num [hpvGTilde]
