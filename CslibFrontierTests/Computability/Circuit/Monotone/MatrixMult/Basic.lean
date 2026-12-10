/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Monotone.MatrixMult.Basic

/-!
# Tests for monotone Boolean matrix multiplication (schoolbook upper bound)

Concrete asymmetric (`m = 2, p = 3, q = 1`, so `m ≠ q`) boundary witnesses exercising
`boolMatMulFn`, `boolMatMulCircuit`, `Circuit.eval_mono`, and exact AND/OR gate counts.
-/

namespace CslibFrontierTests.Computability.Circuit.Monotone.MatrixMult.Basic

open Cslib.Circuits Cslib.Circuits.Monotone
open Cslib.Circuits.Monotone.MatrixMult

/-- Asymmetric `2 × 3 × 1` (`m ≠ q`) evaluation witness: `boolMatMulCircuit` matches `boolMatMulFn`
and distinguishes rows `0` (`true`, via `k = 1`) and `1` (`false`), catching transposed index
conventions. -/
example :
    let matA : Fin 2 → Fin 3 → Bool := ![![false, true, false], ![true, false, false]]
    let matB : Fin 3 → Fin 1 → Bool := ![![false], ![true], ![true]]
    let x := mkBoolMatMulInput matA matB
    (boolMatMulCircuit 2 3 1 (by decide)).eval interpretation x (outIdx 2 1 0 0) = true ∧
      (boolMatMulCircuit 2 3 1 (by decide)).eval interpretation x (outIdx 2 1 1 0) = false := by
  intro matA matB x
  have hcomp := boolMatMulCircuit_computes 2 3 1 (by decide) x
  have h0 : boolMatMulFn 2 3 1 x (outIdx 2 1 0 0) = true := by decide
  have h1 : boolMatMulFn 2 3 1 x (outIdx 2 1 1 0) = false := by decide
  exact ⟨by rw [hcomp, h0], by rw [hcomp, h1]⟩

/-- Exact schoolbook gate counts and complexity bound for asymmetric `2 × 3 × 1` (`m ≠ q`, `p = 3`):
`size = 10`, `andCost = 6`, `orCost = 4`, `binaryCost = 10`, and `ecomplexity ≤ 10`. -/
example :
    (boolMatMulCircuit 2 3 1 (by decide)).size = 10 ∧
      (boolMatMulCircuit 2 3 1 (by decide)).program.cost andCost = 6 ∧
      (boolMatMulCircuit 2 3 1 (by decide)).program.cost orCost = 4 ∧
      (boolMatMulCircuit 2 3 1 (by decide)).program.cost binaryCost = 10 ∧
      ecomplexity interpretation (boolMatMulFn 2 3 1) ≤ (10 : ℕ) :=
  ⟨boolMatMulCircuit_size 2 3 1 (by decide),
   boolMatMulCircuit_andCost 2 3 1 (by decide),
   boolMatMulCircuit_orCost 2 3 1 (by decide),
   boolMatMulCircuit_binaryCost 2 3 1 (by decide),
   ecomplexity_boolMatMulFn_le 2 3 1 (by decide)⟩

/-- Monotonicity check via `Circuit.eval_mono` on `boolMatMulCircuit 2 3 1`: turning on entry
`B_{0, 0}` cannot decrease any output coordinate. -/
example :
    let matA : Fin 2 → Fin 3 → Bool := ![![false, true, false], ![true, false, false]]
    let matB : Fin 3 → Fin 1 → Bool := ![![false], ![true], ![true]]
    let matB' : Fin 3 → Fin 1 → Bool := ![![true], ![true], ![true]]
    mkBoolMatMulInput matA matB ≤ mkBoolMatMulInput matA matB' ∧
      (boolMatMulCircuit 2 3 1 (by decide)).eval interpretation (mkBoolMatMulInput matA matB) ≤
        (boolMatMulCircuit 2 3 1 (by decide)).eval interpretation
          (mkBoolMatMulInput matA matB') := by
  intro matA matB matB'
  have hle : mkBoolMatMulInput matA matB ≤ mkBoolMatMulInput matA matB' := by decide
  exact ⟨hle, Circuit.eval_mono _ hle⟩

end CslibFrontierTests.Computability.Circuit.Monotone.MatrixMult.Basic
