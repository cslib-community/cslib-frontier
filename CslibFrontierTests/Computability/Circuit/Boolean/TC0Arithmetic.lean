/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.TC0.IteratedAddition
public import CslibFrontier.Computability.Circuit.Boolean.TC0.IteratedProduct
import Mathlib.Data.Nat.Sqrt

/-!
# Tests for constant-depth `TC⁰` iterated addition and multiplication circuits

Checked boundary instances (`m = 0`, `L = 0`, zero factors, multi-bit variable inputs) and
downstream `TC0` membership instantiations for `iteratedAddCircuit`, `iteratedProdCircuit`,
`iteratedAdd_bit_mem_TC0`, and `iteratedProd_bit_mem_TC0`.
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Boolean.TC0Arithmetic

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.TC0

/-! ### Empty-count and zero-width boundaries -/

example (x : BitString (0 * 3)) :
    (BitString.equivFin (iterAddOutW 0 3)
      ((iteratedAddCircuit 0 3).eval Threshold.interpretation x) : ℕ) = 0 := by
  rw [val_eval_iteratedAddCircuit]
  simp

example (x : BitString (0 * 3)) :
    (BitString.equivFin (0 * 3 + 1)
      ((iteratedProdCircuit 0 3).eval Threshold.interpretation x) : ℕ) = 1 := by
  rw [val_eval_iteratedProdCircuit]
  simp

example (x : BitString (3 * 0)) :
    (BitString.equivFin (iterAddOutW 3 0)
      ((iteratedAddCircuit 3 0).eval Threshold.interpretation x) : ℕ) = 0 := by
  rw [val_eval_iteratedAddCircuit]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hlt := (BitString.equivFin 0 fun j => x (finProdFinEquiv (i, j))).isLt
  omega

example (x : BitString (3 * 0)) :
    (BitString.equivFin (3 * 0 + 1)
      ((iteratedProdCircuit 3 0).eval Threshold.interpretation x) : ℕ) = 0 := by
  rw [val_eval_iteratedProdCircuit]
  refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 3)) ?_
  have hlt := (BitString.equivFin 0 fun j => x (finProdFinEquiv (0, j))).isLt
  omega

/-! ### Multi-bit variable inputs (`m = 3, L = 2`) -/

/-- Three 2-bit LSB-first numbers `[3, 2, 3]` packed in row-major order (`true, true, false, true,
true, true`). -/
def sample323 : BitString (3 * 2) :=
  ![true, true, false, true, true, true]

/-- Three 2-bit LSB-first numbers `[3, 0, 2]` including a zero factor. -/
def sample302 : BitString (3 * 2) :=
  ![true, true, false, false, false, true]

example :
    (BitString.equivFin (iterAddOutW 3 2)
      ((iteratedAddCircuit 3 2).eval Threshold.interpretation sample323) : ℕ) = 8 := by
  rw [val_eval_iteratedAddCircuit]
  simp only [Fin.sum_univ_three, BitString.val_equivFin_eq_sum, Fin.sum_univ_two, sample323]
  decide

example :
    (BitString.equivFin (3 * 2 + 1)
      ((iteratedProdCircuit 3 2).eval Threshold.interpretation sample323) : ℕ) = 18 := by
  rw [val_eval_iteratedProdCircuit]
  simp only [Fin.prod_univ_three, BitString.val_equivFin_eq_sum, Fin.sum_univ_two, sample323]
  decide

example :
    (BitString.equivFin (3 * 2 + 1)
      ((iteratedProdCircuit 3 2).eval Threshold.interpretation sample302) : ℕ) = 0 := by
  rw [val_eval_iteratedProdCircuit]
  simp only [Fin.prod_univ_three, BitString.val_equivFin_eq_sum, Fin.sum_univ_two, sample302]
  decide

/-! ### Resource bounds and `TC⁰` language membership -/

example : (iteratedAddCircuit 4 8).depth ≤ 10 ∧ 8 ≤ iterAddOutW 4 8 ∧
    iterAddOutW 4 8 ≤ 8 + 4 * (4 + 1) + 1 :=
  ⟨depth_iteratedAddCircuit_le 4 8, le_iterAddOutW 4 8, iterAddOutW_le 4 8⟩

example : (iteratedProdCircuit 4 8).depth ≤ 28 ∧
    (iteratedProdCircuit 4 8).size ≤ 4000 * (7 * (4 * 8 + 4 + 8 + 2) ^ 2) ^ 9 ∧
    (iteratedProdCircuit 4 8).FanInAtMost (17 * (7 * (4 * 8 + 4 + 8 + 2) ^ 2) ^ 4) :=
  ⟨depth_iteratedProdCircuit_le 4 8, size_iteratedProdCircuit_le 4 8,
    fanInAtMost_iteratedProdCircuit 4 8⟩

example :
    Language.ofSlices (fun n (x : BitString n) =>
      Nat.testBit (∑ i : Fin (Nat.sqrt n),
        (BitString.equivFin (Nat.sqrt n) fun k =>
          x ⟨(finProdFinEquiv (i, k)).val,
            lt_of_lt_of_le (finProdFinEquiv (i, k)).isLt (Nat.sqrt_le n)⟩ : ℕ)) n) ∈ TC0 :=
  iteratedAdd_bit_mem_TC0 Nat.sqrt_le id

example :
    Language.ofSlices (fun n (x : BitString n) =>
      Nat.testBit (∏ i : Fin (Nat.sqrt n),
        (BitString.equivFin (Nat.sqrt n) fun k =>
          x ⟨(finProdFinEquiv (i, k)).val,
            lt_of_lt_of_le (finProdFinEquiv (i, k)).isLt (Nat.sqrt_le n)⟩ : ℕ)) n) ∈ TC0 :=
  iteratedProd_bit_mem_TC0 Nat.sqrt_le id

end CslibFrontierTests.Computability.Circuit.Boolean.TC0Arithmetic
