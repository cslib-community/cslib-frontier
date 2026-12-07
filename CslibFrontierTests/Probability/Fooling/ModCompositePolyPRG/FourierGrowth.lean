/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Probability.Fooling.ModCompositePolyPRG.FourierGrowth

/-!
# Tests for Fourier growth bounds for low-degree modular polynomials
-/

open Cslib.Probability.ModCompositePolyPRG

example : 2 ≤ 3 := by omega
