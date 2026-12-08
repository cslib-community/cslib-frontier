/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Data.Code.ReedSolomon
import Mathlib.Algebra.Field.ZMod

/-! A checked degree-cutoff transfer over a five-point Reed–Solomon code. -/

-- This module only supplies regression tests.
set_option linter.privateModule false

namespace CslibFrontierTests.Code

open Cslib Cslib.Code Polynomial

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def points5 : Fin 5 → ZMod 5 := fun i => (i : ℕ)

private theorem points5_injective : Function.Injective points5 := by decide

private theorem points5_mem_reedSolomon : points5 ∈ reedSolomon points5 2 := by
  simpa only [eval_X] using eval_mem_reedSolomon points5
    (p := X) (k := 2) (by rw [degree_X]; decide)

-- One corrupted coordinate contributes one error in each word. With cutoff two and
-- multiplier X, this uses the full agreement budget to recover cutoff one.
example : (fun _ : Fin 5 => (1 : ZMod 5)) ∈ reedSolomon points5 1 := by
  let received (i : Fin 5) : ZMod 5 := if i = 1 then 2 else 1
  have hu : (fun _ : Fin 5 => (1 : ZMod 5)) ∈ reedSolomon points5 2 := by
    simpa only [eval_one] using eval_mem_reedSolomon points5
      (p := 1) (k := 2) (by rw [degree_one]; decide)
  have herror : hammingDist received (fun _ => 1) = 1 ∧
      hammingDist (fun i => points5 i * received i) points5 = 1 := by decide
  have hsize : hammingDist received (fun _ => 1) +
      hammingDist (fun i => (X : (ZMod 5)[X]).eval (points5 i) * received i) points5 +
        (2 + (X : (ZMod 5)[X]).natDegree) ≤ Fintype.card (Fin 5) := by
    rw [natDegree_X, herror.1, Fintype.card_fin]
    simp only [eval_X, herror.2, le_refl]
  simpa only [natDegree_X] using
    mem_reedSolomon_of_close_mul_eval points5_injective (g := X) hu points5_mem_reedSolomon hsize

-- Multiplying by zero leaves the cutoff unchanged, including for a nonconstant codeword.
example : points5 ∈ reedSolomon points5 (2 - (0 : (ZMod 5)[X]).natDegree) := by
  apply mem_reedSolomon_of_close_mul_eval points5_injective (g := 0) (w := points5)
    points5_mem_reedSolomon (zero_mem (reedSolomon points5 2))
  simp only [eval_zero, zero_mul, hammingDist_self, natDegree_zero, Nat.add_zero,
    Nat.zero_add, Fintype.card_fin]
  decide

end CslibFrontierTests.Code
