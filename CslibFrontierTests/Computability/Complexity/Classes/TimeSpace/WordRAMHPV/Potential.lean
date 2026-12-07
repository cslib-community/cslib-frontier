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

example : hpvGTilde (-8) ≤ hpvGTilde 10 :=
  hpvGTilde_mono (by norm_num)

example : hpvGTilde 256 ≤ 256 := by
  norm_num [hpvGTilde]

example : 100 + hpvPhi 500 + 2 ≤ hpvPhi 1000 ∨ hpvPhi 400 + hpvPhi 500 + 2 ≤ hpvPhi 1000 :=
  hpvPhi_split (E := 1000) (E₁ := 400) (E₂ := 500) (M := 100) (by decide) (by decide)

example : 400 + hpvPhi 500 + 2 ≤ hpvPhi 1000 ∨ hpvPhi 600 + hpvPhi 0 + 2 ≤ hpvPhi 1000 :=
  hpvPhi_split (E := 1000) (E₁ := 600) (E₂ := 0) (M := 400) (by decide) (by decide)

example : hpvPhi 1000 ≤ hpvBudgetMax 1000 :=
  hpvPhi_le_hpvBudgetMax le_rfl
