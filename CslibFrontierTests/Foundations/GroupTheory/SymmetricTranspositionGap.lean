/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.GroupTheory.SymmetricTranspositionGap

/-!
# Tests for SymmetricTranspositionGap
-/

open Equiv (Perm swap)
open Cslib.SymmetricTranspositionGap

-- Test that swapDirichlet is non-negative on S_3
example : 0 ≤ swapDirichlet (swap (0 : Fin 3) 1) (fun x => if x = 1 then (1 : ℝ) else 0) := by
  -- Can just verify via nonneg theorem or compute
  exact swapDirichlet_nonneg _ _
