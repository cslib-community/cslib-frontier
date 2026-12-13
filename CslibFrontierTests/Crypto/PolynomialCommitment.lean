/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.PolynomialCommitment.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

/-!
# Concrete tests for polynomial commitments, evaluation batching, and the Ligero matrix-code IOP

Exercises `PolyCommitScheme.direct`, random-linear-combination evaluation batching
(`toOuterMeasure_batchEval_eq`), and the Ligero matrix-code IOP checks (`ligeroColumnCheck`,
`ligeroEvalCheck`, `toOuterMeasure_ligeroRowComb_eq`) over `ZMod 5`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.PolynomialCommitment

open Cslib Cslib.Crypto.Protocols Cslib.Probability
open scoped BigOperators ENNReal Matrix

private instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- A concrete linear polynomial `2 * X + 1` over `ZMod 5` opens and verifies at `z = 3`, while
a wrong value `y = 4` is rejected. -/
example :
    let S := PolyCommitScheme.direct (ZMod 5) 2
    let p : Polynomial (ZMod 5) := Polynomial.C 2 * Polynomial.X + Polynomial.C 1
    S.verifyEval (S.commit p ()) 3 (S.eval p 3) (S.openEval p () 3).proof = true ∧
      S.verifyEval (S.commit p ()) 3 4 () = false := by
  refine ⟨?_, ?_⟩
  · apply PolyCommitScheme.direct_evalComplete (ZMod 5) 2
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  · simp only [PolyCommitScheme.direct, decide_eq_false_iff_not, not_and, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    intro _
    decide

/-- Two evaluation functions `Fin 2 → ZMod 5 → ZMod 5` where the first claimed evaluation at `z = 2`
is wrong (`(2 : ZMod 5) ≠ 3`): a uniform linear combination `r : Fin 2 → ZMod 5` agrees with the
false claim with probability *exactly* `1 / 5`. -/
example :
    let eval : (ZMod 5 → ZMod 5) → ZMod 5 → ZMod 5 := fun f z => f z
    let p : Fin 2 → (ZMod 5 → ZMod 5) := ![fun z => z, fun z => z + 1]
    let y : Fin 2 → ZMod 5 := ![3, 3]
    (PMF.uniformOfFintype (Fin 2 → ZMod 5)).toOuterMeasure
        {r | ∑ i : Fin 2, r i * eval (p i) 2 = ∑ i : Fin 2, r i * y i} =
      1 / 5 := by
  intro eval p y
  have hne : eval (p 0) 2 ≠ y 0 := by decide
  have h := toOuterMeasure_batchEval_eq eval p 2 y hne
  simpa [ZMod.card] using h

/-! ### Concrete Ligero matrix-code IOP checks over `ZMod 5` -/

private def testU : Matrix (Fin 2) (Fin 2) (ZMod 5) := !![1, 2; 3, 4]
private def testG : Matrix (Fin 2) (Fin 3) (ZMod 5) := !![1, 0, 1; 0, 1, 1]
private def testR : Fin 2 → ZMod 5 := ![2, 1]
private def testC : Fin 2 → ZMod 5 := ![1, 3]

example :
    (∀ j : Fin 3,
      ligeroColumnCheck testG (testU * testG) testR (ligeroRowComb testR testU) j = true) ∧
    (∀ j : Fin 3,
      ligeroEvalCheck testG (testU * testG) testR testC (ligeroEval testU testR testC)
        (ligeroRowComb testR testU) j = true) := by
  decide

private def badM : Matrix (Fin 2) (Fin 3) (ZMod 5) :=
  Matrix.of fun i j => if i = 0 ∧ j = 0 then (testU * testG) 0 0 + 1 else (testU * testG) i j

/-- Corrupting entry `(0, 0)` of `testU * testG` over `ZMod 5` is caught at column `0` by a uniform
challenge `r : Fin 2 → ZMod 5` except with probability *exactly* `1 / 5`. -/
example :
    (PMF.uniformOfFintype (Fin 2 → ZMod 5)).toOuterMeasure
        {r | (r ᵥ* badM) 0 = (ligeroRowComb r testU ᵥ* testG) 0} =
      1 / 5 := by
  have hne : badM 0 0 ≠ ((testU 0) ᵥ* testG) 0 := by decide
  have h := toOuterMeasure_ligeroRowComb_eq testG badM testU hne
  simpa [ZMod.card] using h

end CslibFrontierTests.Crypto.PolynomialCommitment
