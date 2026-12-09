/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.BasisSpace

/-!
# Tests for Word-RAM HPV Basis Space
-/

open Cslib.WordRAM Cslib.WordRAM.HPV

example : interpChecked Basis.standard 8 (.bin BinOp.add) [5, 10] = some 15 := by
  rfl

example : interpChecked Basis.standard 8 StandardOp.width [] = some 8 := by
  rfl
