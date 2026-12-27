/-
Copyright (c) 2026 Samuel Schlesinger, Maya Kaczorowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Maya Kaczorowski
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Data/Fin/Tuple/Basic.lean`)

public import CslibFrontier.Init
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Dropping the first entry of a `snoc`

Appending an entry at the end commutes with dropping the first entry. The lemma and its proof
come from `CslibFrontier/Foundations/Combinatorics/ShiftColoring.lean`, where they were private.

## Main results

* `Cslib.ForMathlib.Fin.tail_snoc`: `Fin.tail (Fin.snoc y z) = Fin.snoc (Fin.tail y) z`.
-/

public section

namespace Cslib.ForMathlib.Fin

/-- Dropping the first entry commutes with appending an entry at the end. -/
theorem tail_snoc {α : Sort*} {n : ℕ} (y : Fin (n + 1) → α) (z : α) :
    Fin.tail (Fin.snoc y z : Fin (n + 2) → α) = Fin.snoc (Fin.tail y) z := by
  funext i
  induction i using Fin.lastCases with
  | last => simp only [Fin.tail, Fin.succ_last, Fin.snoc_last]
  | cast j => simp only [Fin.tail, Fin.succ_castSucc, Fin.snoc_castSucc]

end Cslib.ForMathlib.Fin
