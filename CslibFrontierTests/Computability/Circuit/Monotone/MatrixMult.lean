/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Monotone.MatrixMult.LowerBound

/-!
# Tests for monotone Boolean matrix multiplication

Asymmetric `2 × 3 × 1` evaluation and monotonicity witness (catching transposed index conventions)
together with exact rectangular (`2 × 3 × 2`) and square (`3 × 3`) monotone complexity checks.
-/

namespace CslibFrontierTests.Computability.Circuit.Monotone.MatrixMult

open Cslib.Circuits Cslib.Circuits.Monotone Cslib.Circuits.Monotone.MatrixMult

example :
    let matA : Fin 2 → Fin 3 → Bool := ![![false, true, false], ![true, false, false]]
    let matB : Fin 3 → Fin 1 → Bool := ![![false], ![true], ![true]]
    let matB' : Fin 3 → Fin 1 → Bool := ![![true], ![true], ![true]]
    let x := mkBoolMatMulInput matA matB
    (boolMatMulCircuit 2 3 1 (by decide)).eval interpretation x (outIdx 2 1 0 0) = true ∧
      (boolMatMulCircuit 2 3 1 (by decide)).eval interpretation x (outIdx 2 1 1 0) = false ∧
      (boolMatMulCircuit 2 3 1 (by decide)).size = 10 ∧
      (boolMatMulCircuit 2 3 1 (by decide)).eval interpretation x ≤
        (boolMatMulCircuit 2 3 1 (by decide)).eval interpretation
          (mkBoolMatMulInput matA matB') := by
  intro matA matB matB' x
  have hcomp := boolMatMulCircuit_computes 2 3 1 (by decide) x
  have hle : x ≤ mkBoolMatMulInput matA matB' := by decide
  exact ⟨by rw [hcomp]; decide, by rw [hcomp]; decide,
    boolMatMulCircuit_size 2 3 1 (by decide), Circuit.eval_mono _ hle⟩

example :
    ecomplexity interpretation (boolMatMulFn 2 3 2) = (20 : ℕ) ∧
      ecomplexity interpretation (boolMatMulFn 3 3 3) = (45 : ℕ) :=
  ⟨by simpa using ecomplexity_boolMatMulFn 2 3 2 (by decide),
    by simpa using ecomplexity_boolMatMulFn_square 3 (by decide)⟩

end CslibFrontierTests.Computability.Circuit.Monotone.MatrixMult
