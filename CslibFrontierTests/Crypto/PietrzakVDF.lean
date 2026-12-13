/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (test suite)

public import CslibFrontier.Crypto.Protocols.PietrzakVDF
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Units

/-!
# Tests for Pietrzak Recursive Halving VDF: Algebraic Completeness and Fork Extraction

Executable `decide` checks (zero `native_decide`) and per-round fork extraction tests for
`CslibFrontier.Crypto.Protocols.PietrzakVDF`:

1. **Concrete evaluation, iterative squaring, and completeness (`(ZMod 23)ˣ`, `(ZMod 15)ˣ`):**
   `iterSquare` matches `eval` and `verify` accepts `prove k x r` for `k = 0, 1, 2`
   (`T = 1, 2, 4` squarings).
2. **Concrete low-order forgery and extraction (`u = -1` of order `2` in `(ZMod 23)ˣ`):**
   for `y = (-1) * eval g23 4` (`≠ eval g23 4`), dishonest midpoint `μ = (-1) * eval g23 2` fools
   odd challenges (`r₀ = 1, 3` with `r₁ = 5`) across `k = 2` rounds, and `halving_lowOrder_of_fork`
   and `exists_lowOrder_of_fork` extract `u ≠ 1` with `u ^ 2 = 1`.
3. **Negative honest-midpoint boundary:**
   `verify 1 ⟨g23, h23⟩ ![r] ![eval g23 1]` fails at `r = 1, 2, 3` when `y ≠ eval g23 2`.
-/

namespace CslibFrontierTests.Crypto.PietrzakVDF

open Cslib.Crypto.Protocols.PietrzakVDF

public section

/-- Generator `2 : (ZMod 23)ˣ` (`2 * 12 ≡ 1 mod 23`, generating the order-`11` subgroup). -/
@[expose] def g23 : (ZMod 23)ˣ := ⟨2, 12, by decide, by decide⟩

/-- Element `3 : (ZMod 23)ˣ` (`3 * 8 ≡ 1 mod 23`) used as a wrong output witness. -/
@[expose] def h23 : (ZMod 23)ˣ := ⟨3, 8, by decide, by decide⟩

/-- Element `2 : (ZMod 15)ˣ` (`2 * 8 ≡ 1 mod 15`, order `4`). -/
@[expose] def g15 : (ZMod 15)ˣ := ⟨2, 8, by decide, by decide⟩

/-- Negative-identity element `-1 : (ZMod 23)ˣ` of order `2`. -/
@[expose] def negOne23 : (ZMod 23)ˣ := -1

/-- Concrete `iterSquare` matches `eval`, and computable `verify` accepts `prove` for
`k = 0, 1, 2` in both `(ZMod 23)ˣ` and `(ZMod 15)ˣ`. -/
example :
    iterSquare g23 1 = eval g23 1 ∧
      iterSquare g23 2 = eval g23 2 ∧
      iterSquare g23 4 = eval g23 4 ∧
      verify 0 ⟨g23, eval g23 (2 ^ 0)⟩ Fin.elim0 (prove 0 g23 Fin.elim0) ∧
      verify 1 ⟨g23, eval g23 (2 ^ 1)⟩ ![3] (prove 1 g23 ![3]) ∧
      verify 2 ⟨g23, eval g23 (2 ^ 2)⟩ ![3, 5] (prove 2 g23 ![3, 5]) ∧
      verify 0 ⟨g15, eval g15 (2 ^ 0)⟩ Fin.elim0 (prove 0 g15 Fin.elim0) ∧
      verify 1 ⟨g15, eval g15 (2 ^ 1)⟩ ![3] (prove 1 g15 ![3]) ∧
      verify 2 ⟨g15, eval g15 (2 ^ 2)⟩ ![3, 5] (prove 2 g15 ![3, 5]) := by
  decide

/-- False 2-round claim in `(ZMod 23)ˣ` with output flipped by `-1 : (ZMod 23)ˣ`. -/
@[expose] def forgedInst23 : VdfInstance (ZMod 23)ˣ :=
  ⟨g23, negOne23 * eval g23 (2 ^ 2)⟩

/-- Dishonest round-0 midpoint `-eval g23 2` paired with an honest continuation after folding at
challenge `r₀ = 1`. -/
@[expose] def forgedProof23 : Fin 2 → (ZMod 23)ˣ :=
  Fin.cases (negOne23 * eval g23 2)
    (prove 1 (g23 ^ 1 * (negOne23 * eval g23 2)) ![5])

/-- Concrete low-order forgery in `(ZMod 23)ˣ`: `forgedInst23.y ≠ eval g23 4`, yet `verify`
accepts `forgedProof23` at `![1, 5]`, and the dishonest midpoint `-eval g23 2` passes the folded
claim at both `r₀ = 1` and `r₀ = 3` because `u = -1` satisfies `u ≠ 1` and `u ^ 2 = 1`. -/
example :
    forgedInst23.y ≠ eval forgedInst23.x (2 ^ 2) ∧
      verify 2 forgedInst23 ![1, 5] forgedProof23 ∧
      (foldInstance forgedInst23 (forgedProof23 0) 1).y =
        eval (foldInstance forgedInst23 (forgedProof23 0) 1).x (2 ^ 1) ∧
      (foldInstance forgedInst23 (forgedProof23 0) 3).y =
        eval (foldInstance forgedInst23 (forgedProof23 0) 3).x (2 ^ 1) ∧
      negOne23 ≠ 1 ∧
      negOne23 ^ (3 - 1) = 1 := by
  decide

/-- Single-step fork extraction and multi-round `exists_lowOrder_of_fork` instantiation on
`(forgedInst23, forgedProof23)`: extracts `j = 0`, `u = -1 ≠ 1`, and `u ^ 2 = 1`. -/
theorem concrete23_forged_lowOrder_extraction :
    let u := forgedProof23 0 * (eval forgedInst23.x 2)⁻¹
    u = negOne23 ∧
      u ≠ 1 ∧
      u ^ (3 - 1) = 1 ∧
      ∃ j : Fin 2,
        let instJ := stepInstance 2 forgedInst23 ![1, 5] forgedProof23 j.castSucc
        let uj := forgedProof23 j * (eval instJ.x (2 ^ (2 - 1 - j.val)))⁻¹
        uj ≠ 1 ∧ uj ^ Int.natAbs ((3 : ℤ) - (![1, 5] : Fin 2 → ℕ) j) = 1 := by
  have hver : verify 2 forgedInst23 ![1, 5] forgedProof23 := by decide
  have hne : forgedInst23.y ≠ eval forgedInst23.x (2 ^ 2) := by decide
  have hsound := halving_lowOrder_of_fork forgedInst23 2 (by decide) (by decide : 1 < 3)
    (by decide : (foldInstance forgedInst23 (forgedProof23 0) 1).y =
      eval (foldInstance forgedInst23 (forgedProof23 0) 1).x 2)
    (by decide : (foldInstance forgedInst23 (forgedProof23 0) 3).y =
      eval (foldInstance forgedInst23 (forgedProof23 0) 3).x 2)
  have hu_eq : forgedProof23 0 * (eval forgedInst23.x 2)⁻¹ = negOne23 := by decide
  obtain ⟨j, huj_ne, huj_fork⟩ := exists_lowOrder_of_fork 2 forgedInst23 ![1, 5] forgedProof23
    hver hne
  refine ⟨hu_eq, hsound.right.left, hsound.right.right, j, huj_ne, ?_⟩
  by_cases hj0 : j = 0
  · subst hj0
    exact huj_fork 3 (by decide) (by decide)
  · have hj1 : j = 1 := by
      have hval : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
      exact Fin.ext (by have := j.isLt; omega)
    subst hj1
    exact False.elim (huj_ne (by decide))

/-- Negative boundary witness: when `y ≠ eval g23 2` and the midpoint is honest (`eval g23 1`),
challenges `1, 2, 3` all fail `verify`. -/
theorem honest_mid_blocks_forged_output :
    ¬ verify 1 ⟨g23, h23⟩ ![1] ![eval g23 1] ∧
      ¬ verify 1 ⟨g23, h23⟩ ![2] ![eval g23 1] ∧
      ¬ verify 1 ⟨g23, h23⟩ ![3] ![eval g23 1] := by
  decide

end

end CslibFrontierTests.Crypto.PietrzakVDF
