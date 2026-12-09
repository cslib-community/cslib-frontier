/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Primitives.PRG.WeightedRichardson
import CslibFrontier.Foundations.Data.Finset.Expect

/-!
# Tests for weighted pseudorandom generators and Richardson–INW error reduction

Exercises `WeightedPRG`, `runInterval`, `subProgram`, `padProgram`,
`WeightedPRG.sum_abs_intervalMatrix_sub_le`, `exists_richardsonINW_error_reduction`, and
`exists_nisanRichardson_wprg` on concrete length-2 width-2 Boolean ROBP instances.
-/

public section

namespace CslibFrontierTests.Crypto.Primitives.PRG.WeightedRichardson

open Cslib Cslib.BitString Cslib.BranchingPrograms Cslib.Crypto.PRG Matrix

/-- Concrete 2-bit parity read-once branching program of width `2`. -/
@[expose] def twoBitParity : ReadOnceProgram 2 (Fin 2) Bool where
  start := 0
  step _ u b := if b then 1 - u else u
  accept u := decide (u = 1)

/-- The uniform generator on `BitString 2` viewed as a unit-weight `WeightedPRG`. -/
@[expose] def unifWPRG2 : WeightedPRG (BitString 2) Bool 2 :=
  WeightedPRG.ofGenerator id

theorem l1Weight_unifWPRG2 : unifWPRG2.l1Weight = 1 :=
  WeightedPRG.l1Weight_ofGenerator id

theorem foolsProgram_unifWPRG2 {S : Type*} (P : ReadOnceProgram 2 S Bool) :
    unifWPRG2.FoolsProgram P 0 := by
  dsimp only [WeightedPRG.FoolsProgram, WeightedPRG.evalExpect, WeightedPRG.expect, unifWPRG2,
    WeightedPRG.ofGenerator]
  simp only [one_mul, id_eq, sub_self, abs_zero, le_refl]

theorem runInterval_twoBitParity_eval :
    runInterval twoBitParity 0 1 0 (fun _ => true) = 1 ∧
      runInterval twoBitParity 0 2 0 (fun _ => true) = 0 ∧
      (subProgram twoBitParity 0 1 0 twoBitParity.accept).finalState (fun _ => true) = 1 ∧
      (padProgram 3 twoBitParity).eval (fun _ => true) = false :=
  ⟨rfl, rfl, rfl, rfl⟩

example (s : Fin 2) :
    ∑ t, |unifWPRG2.intervalMatrix twoBitParity 0 1 s t -
      intervalProd (stepMatrix twoBitParity) 0 1 s t| ≤ 2 * 0 :=
  unifWPRG2.sum_abs_intervalMatrix_sub_le twoBitParity foolsProgram_unifWPRG2
    (by decide) (by decide) s

example :
    ∃ τ : CayleyTower 4 (2 * (1 + 2 * (Nat.clog 2 3 + 0 + 1) + 1 +
        Nat.clog 2 3 + Nat.clog 2 6 + 6)) 1,
      (unifWPRG2.richardsonINW (by decide : 2 ≤ 2 ^ 1) τ).FoolsWidth 2 ((2 : ℝ) ^ 1)⁻¹ := by
  obtain ⟨τ, _, _, _, _, hfool⟩ :=
    exists_richardsonINW_error_reduction (L := 2) (w := 2) (t := 1) (bW := 0)
      (by decide) (by decide) unifWPRG2 (le_refl 0)
      (fun _ => by simp only [unifWPRG2, WeightedPRG.ofGenerator, abs_one, pow_zero, le_refl])
      (fun _ _ _ P => foolsProgram_unifWPRG2 P) (by norm_num)
  exact ⟨τ, hfool⟩

example :
    let s₀ := 2 * (3 * Nat.clog 2 2 + Nat.clog 2 2 + 4) +
      Nat.clog 2 2 * (3 * (2 * (3 * Nat.clog 2 2 + Nat.clog 2 2 + 4)) - 1)
    let k := (1 + 1) / Nat.log2 (2 * (2 + 1)) + 1
    let d := Nat.clog 2 k
    let m := 2 * (1 + k * (Nat.clog 2 (2 + 1) + 1) + d +
      Nat.clog 2 (2 + 1) + Nat.clog 2 (s₀ + 4) + 6)
    ∃ τ : CayleyTower (s₀ + 2) m d,
      ((nisanBaseWPRG 2 2).richardsonINW (Nat.le_pow_clog (by decide : 1 < 2) k) τ).FoolsWidth 2
        ((2 : ℝ) ^ 1)⁻¹ := by
  obtain ⟨τ, _, _, _, _, hfool⟩ :=
    exists_nisanRichardson_wprg (L := 2) (w := 2) (t := 1) (by decide) (by decide)
  exact ⟨τ, hfool⟩

/-- Concrete signed-weight WPRG on 2 seeds demonstrating negative weights (`l1Weight = 3 / 2`)
and expectation `evalExpect twoBitParity = 1` (error `1 / 2` against the uniform acceptance
probability `1 / 2` of `twoBitParity`). -/
@[expose] def signedWPRG2 : WeightedPRG Bool Bool 2 where
  gen b := fun i => if i = 0 then b else false
  weight b := if b then 2 else -1

example : signedWPRG2.l1Weight = 3 / 2 ∧ signedWPRG2.evalExpect twoBitParity = 1 := by
  constructor
  · simp only [WeightedPRG.l1Weight, signedWPRG2, Fintype.expect_bool, ↓reduceIte,
      Bool.false_eq_true]
    norm_num
  · simp only [WeightedPRG.evalExpect, WeightedPRG.expect, Fintype.expect_bool, signedWPRG2,
      ↓reduceIte, Bool.false_eq_true]
    have ht : twoBitParity.eval (fun i : Fin 2 => if i = 0 then true else false) = true := rfl
    have hf : twoBitParity.eval (fun i : Fin 2 => if i = 0 then false else false) = false := rfl
    simp only [ht, hf, ↓reduceIte, Bool.false_eq_true]
    norm_num

end CslibFrontierTests.Crypto.Primitives.PRG.WeightedRichardson
