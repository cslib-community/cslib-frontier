/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.AC0FourierL1
import CslibFrontier.Computability.Circuit.Boolean.AC0
import Mathlib.Tactic.NormNum

/-!
# Tests for level-2 Fourier `ℓ₁` bounds and shifted Hessian bounds for `AC⁰`

Concrete checks for `Cslib.DecisionTree.fourierLevelL1_signVal_le_choose`,
`Cslib.BitString.multilinearExt_signVal`, `Cslib.BitString.multilinearExt_add`,
`Cslib.Circuits.Boolean.Unbounded.fourierLevelL1_two_le_of_computes`, and
`Cslib.Circuits.Boolean.Unbounded.sum_abs_shiftedCoeff_two_le_of_computes`.
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Boolean.AC0FourierL1

open Finset Cslib Cslib.BitString Cslib.DecisionTree Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.Unbounded
open scoped BigOperators

/-- A depth-2 decision tree computing the 2-bit AND satisfies the level-1 `ℓ₁` bound `≤ 2`. -/
example :
    fourierLevelL1 (fun x : BitString 2 => signVal (x 0 && x 1)) 1 ≤ 2 := by
  let t : DecisionTree (Fin 2) Bool :=
    .node 0 (.leaf false) (.node 1 (.leaf false) (.leaf true))
  have ht : ∀ x, t.eval x = (x 0 && x 1) := fun x => by
    cases h0 : x 0 <;> cases h1 : x 1 <;> simp [t, h0, h1]
  have hdepth : t.depth ≤ 2 := by decide
  simpa only [ht] using
    (fourierLevelL1_signVal_le_choose t 1).trans
      (by exact_mod_cast Nat.choose_le_choose 1 hdepth)

/-- The multilinear extension agrees with `signVal` on the cube and obeys the shift identity. -/
example (x : BitString 2) (z w : Fin 2 → ℝ) :
    multilinearExt (fun y => signVal (y 0 && y 1)) (fun i => signVal (x i)) =
      signVal (x 0 && x 1) ∧
    multilinearExt (fun y => signVal (y 0 && y 1)) (z + w) =
      ∑ S : Finset (Fin 2),
        shiftedCoeff (fun y => signVal (y 0 && y 1)) z S * ∏ i ∈ S, w i :=
  ⟨multilinearExt_signVal _ x, multilinearExt_add _ z w⟩

/-- Non-trivial parameter regime check of `fourierLevelL1_two_le_of_computes` on a 1-gate circuit
at `M = 24050, d = 1, S = 1, s = 30`, where `ac0L1TwoBound 24050 1 1 30 < (24050).choose 2`
(strictly tighter than the trivial bound `fourierLevelL1_le_choose_card`). -/
example :
    fourierLevelL1 (fun _ : BitString 24050 => signVal false) 2 ≤ ac0L1TwoBound 24050 1 1 30 ∧
    ac0L1TwoBound 24050 1 1 30 < ((24050 : ℕ).choose 2 : ℝ) := by
  let C : Circuit Unbounded.signature 24050 1 := constCircuit (.id _) false
  have hC : C.Computes Unbounded.interpretation (single fun _ => false) := fun x =>
    funext fun j => by simp [C, single]
  have hℓ : 2 ≤ 24050 / (16 * 30 + 1) ^ 1 := by norm_num
  refine ⟨fourierLevelL1_two_le_of_computes hC (depth_constCircuit_le false)
    (size_constCircuit false).le (by norm_num) hℓ, ?_⟩
  simp only [ac0L1TwoBound, Nat.choose_two_right]
  norm_num

/-- Non-trivial parameter regime check of `sum_abs_shiftedCoeff_two_le_of_computes` on a 1-gate
circuit at `M = 76992120, d = 1, S = 1, s = 50`, where
`4 * ac0L1TwoBound 76992120 2 3 50 < (76992120).choose 2` (strictly tighter than the trivial
`4 * M.choose 2` bound from `abs_shiftedCoeff_le_two_pow`). -/
example :
    (∑ T : Finset (Fin 76992120) with #T = 2,
      |shiftedCoeff (fun _ : BitString 76992120 => signVal false) 0 T| ≤
        4 * ac0L1TwoBound 76992120 2 3 50) ∧
    4 * ac0L1TwoBound 76992120 2 3 50 < ((76992120 : ℕ).choose 2 : ℝ) := by
  let C : Circuit Unbounded.signature 76992120 1 := constCircuit (.id _) false
  have hC : C.Computes Unbounded.interpretation (single fun _ => false) := fun x =>
    funext fun j => by simp [C, single]
  have hℓ : 2 ≤ 76992120 / (16 * 50 + 1) ^ (1 + 1) := by norm_num
  refine ⟨sum_abs_shiftedCoeff_two_le_of_computes (z := (0 : Fin 76992120 → ℝ)) hC
    (depth_constCircuit_le false) (size_constCircuit false).le (by norm_num) hℓ
    (fun _ => by norm_num), ?_⟩
  simp only [ac0L1TwoBound, Nat.choose_two_right]
  norm_num

end CslibFrontierTests.Computability.Circuit.Boolean.AC0FourierL1
