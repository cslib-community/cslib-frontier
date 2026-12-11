/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.PolyTime.Int.DotProduct
import CslibFrontier.Foundations.Data.ZMod.DotProduct
import CslibFrontier.Crypto.Protocols.SigmaProtocol.Lyubashevsky.Signature.Efficient

/-! Concrete padding, truncation, large-integer, and protocol-client checks for list dot
products. -/

namespace CslibFrontierTests.ListDotProduct

open Cslib Turing.MultiTapeTM Mathlib.Tactic.Matrix
open Cslib.Crypto.Protocols.SigmaProtocol

/-- Missing entries are zero; excess entries do not contribute. -/
example : ListMatrix.dotProduct 3 ([2, -3] : List ℤ) [4] = 8 := by
  rw [ListMatrix.dotProduct_eq_sum_map_range]
  decide

example : ListMatrix.dotProduct 1 ([2, -3] : List ℤ) [4, 100] = 8 := by
  rw [ListMatrix.dotProduct_eq_sum_map_range]
  decide

example : ListMatrix.dotProduct 1 ([2 ^ 64] : List ℤ) [-(2 ^ 64)] = -(2 ^ 128) := by
  rw [ListMatrix.dotProduct_eq_sum_map_range]
  norm_num

/-- Both outcomes of the existing modular equation checker survive the migration. -/
example : lyubashevskyVerifyEqList 1 2 1 7 [[2, 3]] [[1]] [0] [2, 1] [false] = true := by
  simp only [lyubashevskyVerifyEqList, ListMatrix.dotProduct_eq_sum_map_range]
  decide

example : lyubashevskyVerifyEqList 1 2 1 7 [[2, 3]] [[1]] [0] [2, 2] [false] = false := by
  simp only [lyubashevskyVerifyEqList, ListMatrix.dotProduct_eq_sum_map_range]
  decide

/-- The actual native signer still emits the same commitment bytes. -/
example : lyubashevskySignCommitment
    (⟨{ n := 1, m := 2, k := 1, width := 6, q := 7, γ := 2, β := 1 },
      [], [[2, 3]], []⟩, [2, 1]) =
      encList encIntBin [0] := by
  simp only [lyubashevskySignCommitment, ListMatrix.dotProduct_eq_sum_map_range]
  decide

end CslibFrontierTests.ListDotProduct
