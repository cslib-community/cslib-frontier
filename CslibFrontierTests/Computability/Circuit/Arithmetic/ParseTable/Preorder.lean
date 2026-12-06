/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.Preorder

/-! Check that the verifier respects left-to-right child order in a complete record stream. -/

open Cslib.Circuits.Arithmetic.ParseTable

example :
    let root : Param 1 1 2 := .inr (1, 2, 1, 0, 1)
    let leftLeaf : Param 1 1 2 := .inl (0, 0)
    let rightLeaf : Param 1 1 2 := .inl (1, 0)
    scan [⟨2, 1⟩] [root, leftLeaf, rightLeaf] = some [] ∧
      scan [⟨2, 1⟩] [root, rightLeaf, leftLeaf] = none := by
  decide
