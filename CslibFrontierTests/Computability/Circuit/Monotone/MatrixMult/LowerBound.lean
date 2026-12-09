/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Monotone.MatrixMult.LowerBound

/-!
# Client tests for monotone Boolean matrix multiplication lower bounds

Verifies concrete non-symmetric `2 × 3 × 2` Boolean matrix product evaluation, exact rectangular
and square complexity instantiations, and the `p = 0` boundary for
`CslibFrontier.Computability.Circuit.Monotone.MatrixMult.{Basic, LowerBound}`.
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Monotone.MatrixMult

open Cslib.Circuits
open Cslib.Circuits.Monotone
open Cslib.Circuits.Monotone.MatrixMult

/-! ### Concrete non-symmetric `2 × 3 × 2` evaluation witness -/

/-- Non-symmetric `2 × 3` Boolean test matrix `A`. -/
@[expose] def sampleA : Fin 2 → Fin 3 → Bool
  | 0, 0 => true
  | 0, 1 => false
  | 0, 2 => false
  | 1, 0 => false
  | 1, 1 => true
  | 1, 2 => false

/-- Non-symmetric `3 × 2` Boolean test matrix `B`. -/
@[expose] def sampleB : Fin 3 → Fin 2 → Bool
  | 0, 0 => false
  | 0, 1 => true
  | 1, 0 => true
  | 1, 1 => false
  | 2, 0 => true
  | 2, 1 => true

/-- Packed input vector for `(sampleA, sampleB)`. -/
@[expose] def sampleInput : Fin (2 * 3 + 3 * 2) → Bool :=
  mkBoolMatMulInput sampleA sampleB

example : boolMatMulFn 2 3 2 sampleInput (outIdx 2 2 0 0) = false := by
  decide

example : boolMatMulFn 2 3 2 sampleInput (outIdx 2 2 0 1) = true := by
  decide

example : boolMatMulFn 2 3 2 sampleInput (outIdx 2 2 1 0) = true := by
  decide

example : boolMatMulFn 2 3 2 sampleInput (outIdx 2 2 1 1) = false := by
  decide

example : (boolMatMulCircuit 2 3 2 (by decide)).eval interpretation sampleInput
    (outIdx 2 2 0 0) = false := by
  rw [boolMatMulCircuit_computes]
  decide

example : (boolMatMulCircuit 2 3 2 (by decide)).eval interpretation sampleInput
    (outIdx 2 2 0 1) = true := by
  rw [boolMatMulCircuit_computes]
  decide

example : (boolMatMulCircuit 2 3 2 (by decide)).eval interpretation sampleInput
    (outIdx 2 2 1 0) = true := by
  rw [boolMatMulCircuit_computes]
  decide

example : (boolMatMulCircuit 2 3 2 (by decide)).eval interpretation sampleInput
    (outIdx 2 2 1 1) = false := by
  rw [boolMatMulCircuit_computes]
  decide

/-! ### Concrete rectangular (`2 × 3 × 2`) and square (`3 × 3`) complexity instantiations -/

example : (boolMatMulCircuit 2 3 2 (by decide)).program.cost andCost = 12 := by
  rw [boolMatMulCircuit_andCost]

example : (boolMatMulCircuit 2 3 2 (by decide)).program.cost orCost = 8 := by
  rw [boolMatMulCircuit_orCost]

example : (boolMatMulCircuit 2 3 2 (by decide)).size = 20 := by
  rw [boolMatMulCircuit_size]

example : ecomplexity interpretation (boolMatMulFn 2 3 2) = (20 : ℕ) := by
  simpa using ecomplexity_boolMatMulFn 2 3 2 (by decide)

example : ecomplexity interpretation (boolMatMulFn 3 3 3) = (45 : ℕ) := by
  simpa using ecomplexity_boolMatMulFn_square 3 (by decide)

example (C : Circuit signature (3 * 3 + 3 * 3) (3 * 3))
    (hC : C.Computes interpretation (boolMatMulFn 3 3 3)) :
    27 ≤ C.program.cost andCost ∧ 18 ≤ C.program.cost orCost ∧
      45 ≤ C.program.cost binaryCost ∧ 45 ≤ C.size :=
  ⟨le_andCost_of_computes_boolMatMul C hC,
   le_orCost_of_computes_boolMatMul C hC,
   le_binaryCost_of_computes_boolMatMul C hC,
   le_size_of_computes_boolMatMul C hC⟩

example (C : Circuit signature (2 * 0 + 0 * 2) (2 * 2))
    (hC : C.Computes interpretation (boolMatMulFn 2 0 2)) :
    0 ≤ C.program.cost binaryCost ∧ 0 ≤ C.size :=
  ⟨le_binaryCost_of_computes_boolMatMul C hC, le_size_of_computes_boolMatMul C hC⟩

end CslibFrontierTests.Computability.Circuit.Monotone.MatrixMult
