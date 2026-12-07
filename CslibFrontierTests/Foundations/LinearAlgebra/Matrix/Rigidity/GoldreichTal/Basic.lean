/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.GoldreichTal.Basic

import Mathlib.Data.ZMod.Basic

/-!
# Tests for Goldreich-Tal Matrix Rigidity Primitives

Checked instances: signBit values, vector inner products, and probability distribution predicates.
-/

namespace CslibFrontierTests.GoldreichTalBasic

open Cslib.GoldreichTalRigidity

example : signBit 0 = 1 := by
  rfl

example : signBit 1 = -1 := by
  rfl

example : vecInner (fun _ : Fin 2 => (1 : ZMod 2)) (fun _ => 1) = 0 := by
  decide

example : IsProbDist (fun _ : Fin 1 => (1 : ℝ)) := by
  constructor
  · intro i
    fin_cases i
    norm_num
  · simp

end CslibFrontierTests.GoldreichTalBasic
