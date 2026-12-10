/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PropertyTesting.Monotonicity.DirectedTalagrand
import CslibFrontier.Foundations.BooleanAnalysis.OneSidedSensitivity
import CslibFrontier.Foundations.BooleanAnalysis.Variance
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Concrete evaluated non-triviality checks for `DirectedTalagrand` and `OneSidedSensitivity`

Evaluates:
* `relDistMonotone_le_three_hundred_twenty_mul_expect_sqrt_violatedEdges` on 1-bit antitone
  negation (`relDistMonotone f = 1 / 2`, `𝔼[√(sens⁻_f)] = 1 / 2`),
* `relDistMonotone_bipartite_eq` on `w (Sum.inl 0) && !w (Sum.inr 0)` (`relDistMonotone = 1 / 4`),
* `expect_sub_expect_sq_signVal_le_thirty_two_mul_expect_sqrt_oneSided` on 2-bit conjunction
  (`Var[F] = 3 / 4`, `𝔼[√(sens^{1→0}_f)] = √2 / 4`).
-/

namespace CslibFrontierTests.DirectedTalagrand

open Cslib.BitString Finset
open scoped BigOperators

/-- Concrete evaluated non-triviality check for the directed Talagrand inequality on 1-bit
antitone negation: `relDistMonotone f = 1 / 2`, `𝔼[√(sens⁻_f)] = 1 / 2`, and
`0 < 1 / 2 ≤ 320 * (1 / 2)`. -/
example :
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 320 * (1 / 2) := by
  let f : (Fin 1 → Bool) → Bool := fun x => !x 0
  have hdist : relDistMonotone f = 1 / 2 := by
    refine le_antisymm ?_ ?_
    · have hle := (le_relDistMonotone_iff (f := f)).mp le_rfl (fun _ => false)
        (fun _ _ _ => le_rfl)
      have hhd : hammingDist f (fun _ => false) = 1 := by decide
      rw [hhd] at hle
      simpa using hle
    · refine le_relDistMonotone_iff.mpr fun g hg => ?_
      have hhd : 1 ≤ hammingDist f g := by
        have hle := hg (a := fun _ => false) (b := fun _ => true) (fun _ => Bool.false_le _)
        by_contra hlt
        have h0 : hammingDist f g = 0 := by omega
        have heq : f = g := hammingDist_eq_zero.mp h0
        have h1 : true ≤ false := by
          simpa [← heq, f] using hle
        exact Bool.noConfusion (Bool.le_iff_imp.mp h1 rfl)
      have hcast : (1 : ℝ) ≤ (hammingDist f g : ℝ) := by exact_mod_cast hhd
      have h2 : (2 ^ Fintype.card (Fin 1) : ℝ) = 2 := by norm_num
      rw [h2]
      linarith
  have hsens :
      (𝔼 x : Fin 1 → Bool, Real.sqrt (#{i : Fin 1 | x ∈ violatedEdges f i} : ℝ)) = 1 / 2 := by
    rw [Fintype.expect_eq_sum_div_card]
    have hcard : (Fintype.card (Fin 1 → Bool) : ℝ) = 2 := by norm_num
    rw [hcard]
    have hsum :
        (∑ x : Fin 1 → Bool, Real.sqrt (#{i : Fin 1 | x ∈ violatedEdges f i} : ℝ)) = 1 := by
      have hpt (x : Fin 1 → Bool) :
          #{i : Fin 1 | x ∈ violatedEdges f i} = if x 0 = false then 1 else 0 := by
        cases h0 : x 0
        · have hall : ∀ i : Fin 1, x ∈ violatedEdges f i := fun i => by
            fin_cases i
            simp [f, violatedEdges, h0]
          simp [hall]
        · have hnone : ∀ i : Fin 1, x ∉ violatedEdges f i := fun i => by
            fin_cases i
            simp [f, violatedEdges, h0]
          simp [hnone]
      simp_rw [hpt]
      have hite (x : Fin 1 → Bool) :
          Real.sqrt ((if x 0 = false then (1 : ℕ) else 0 : ℕ) : ℝ) =
            if x 0 = false then 1 else 0 := by
        cases h0 : x 0 <;> simp
      simp_rw [hite]
      have hcnt : #{x : Fin 1 → Bool | x 0 = false} = 1 := by decide
      rw [sum_boole, hcnt]
      norm_num
    rw [hsum]
  have hbound := relDistMonotone_le_three_hundred_twenty_mul_expect_sqrt_violatedEdges f
  rw [hdist, hsens] at hbound
  exact ⟨by norm_num, hbound⟩

/-- Concrete evaluation of `relDistMonotone_bipartite_eq` on `Fin 1 ⊕ Fin 1`:
`w (Sum.inl 0) && !w (Sum.inr 0)` has `relDistMonotone = 1 / 4`. -/
example :
    relDistMonotone (fun w : Fin 1 ⊕ Fin 1 → Bool => w (Sum.inl 0) && !w (Sum.inr 0)) = 1 / 4 := by
  rw [relDistMonotone_bipartite_eq
    (f := fun w : Fin 1 ⊕ Fin 1 → Bool => w (Sum.inl 0) && !w (Sum.inr 0))
    (fun y x₁ x₂ hx => by
      have h0 : x₁ 0 ≤ x₂ 0 := hx 0
      cases h1 : x₁ 0 <;> cases h2 : x₂ 0 <;> cases y 0 <;> simp_all [Bool.le_iff_imp])
    (fun x y₁ y₂ hy => by
      have h0 : y₁ 0 ≤ y₂ 0 := hy 0
      cases x 0 <;> cases h1 : y₁ 0 <;> cases h2 : y₂ 0 <;> simp_all [Bool.le_iff_imp])]
  rw [Fintype.expect_eq_sum_div_card]
  have hcard : (Fintype.card (Fin 1 → Bool) : ℝ) = 2 := by norm_num
  have h2 : (2 ^ Fintype.card (Fin 1) : ℝ) = 2 := by norm_num
  rw [hcard, h2]
  have hpt (x : Fin 1 → Bool) :
      min ((hammingDist (fun y : Fin 1 → Bool => x 0 && !y 0) (fun _ => false) : ℝ) / 2)
          ((hammingDist (fun y : Fin 1 → Bool => x 0 && !y 0) (fun _ => true) : ℝ) / 2) =
        if x 0 = true then 1 / 2 else 0 := by
    cases h0 : x 0
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hf : hammingDist (fun _ : Fin 1 → Bool => false) (fun _ => false) = 0 := by decide
      have ht : hammingDist (fun _ : Fin 1 → Bool => false) (fun _ => true) = 2 := by decide
      rw [hf, ht]
      norm_num
    · simp only [Bool.true_and]
      have hf : hammingDist (fun y : Fin 1 → Bool => !y 0) (fun _ => false) = 1 := by decide
      have ht : hammingDist (fun y : Fin 1 → Bool => !y 0) (fun _ => true) = 1 := by decide
      rw [hf, ht]
      norm_num
  simp only [Sum.elim_inl, Sum.elim_inr]
  simp_rw [hpt]
  have hcnt : #{x : Fin 1 → Bool | x 0 = true} = 1 := by decide
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, hcnt]
  norm_num

/-- Concrete evaluated non-triviality check for the one-sided undirected Talagrand inequality on
2-bit conjunction: `Var[F] = 3 / 4`, `𝔼[√(sens^{1→0}_f)] = √2 / 4`, and
`0 < 3 / 4 ≤ 32 * (√2 / 4)`. -/
example :
    (0 : ℝ) < 3 / 4 ∧ (3 / 4 : ℝ) ≤ 32 * (Real.sqrt 2 / 4) := by
  let f : (Fin 2 → Bool) → Bool := fun x => x 0 && x 1
  have hmean : (𝔼 x : Fin 2 → Bool, signVal (f x)) = 1 / 2 := by
    rw [Fintype.expect_eq_sum_div_card]
    have hcard : (Fintype.card (Fin 2 → Bool) : ℝ) = 4 := by norm_num
    have hpt (x : Fin 2 → Bool) :
        signVal (f x) = if x 0 = true ∧ x 1 = true then (-1 : ℝ) else 1 := by
      cases h0 : x 0 <;> cases h1 : x 1 <;> simp [f, h0, h1, signVal]
    simp_rw [hpt]
    have ht : #{x : Fin 2 → Bool | x 0 = true ∧ x 1 = true} = 1 := by decide
    have hf : #{x : Fin 2 → Bool | ¬(x 0 = true ∧ x 1 = true)} = 3 := by decide
    rw [hcard, sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, ht, hf]
    norm_num
  have hvar :
      (𝔼 x : Fin 2 → Bool, (signVal (f x) - 𝔼 y : Fin 2 → Bool, signVal (f y)) ^ 2) = 3 / 4 := by
    rw [expect_sub_expect_sq_signVal, hmean]
    norm_num
  have hsens :
      (𝔼 x : Fin 2 → Bool,
        Real.sqrt (#{i : Fin 2 | f x = true ∧ f (Function.update x i (!x i)) = false} : ℝ)) =
        Real.sqrt 2 / 4 := by
    rw [Fintype.expect_eq_sum_div_card]
    have hcard : (Fintype.card (Fin 2 → Bool) : ℝ) = 4 := by norm_num
    have hpt (x : Fin 2 → Bool) :
        Real.sqrt (#{i : Fin 2 | f x = true ∧ f (Function.update x i (!x i)) = false} : ℝ) =
          if x 0 = true ∧ x 1 = true then Real.sqrt 2 else 0 := by
      cases h0 : x 0 <;> cases h1 : x 1
      · simp [f, h0, h1]
      · simp [f, h0, h1]
      · simp [f, h0, h1]
      · have h2 : #{i : Fin 2 | f x = true ∧ f (Function.update x i (!x i)) = false} = 2 := by
          have hall : ∀ i : Fin 2, f x = true ∧ f (Function.update x i (!x i)) = false := by
            intro i
            fin_cases i <;> simp [f, h0, h1]
          simp [hall, f, h0, h1]
        simp only [h2, and_self, ite_true, Nat.cast_ofNat]
    simp_rw [hpt]
    have ht : #{x : Fin 2 → Bool | x 0 = true ∧ x 1 = true} = 1 := by decide
    rw [hcard, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, ht]
    norm_num
  have hbound := expect_sub_expect_sq_signVal_le_thirty_two_mul_expect_sqrt_oneSided f
  rw [hvar, hsens] at hbound
  exact ⟨by norm_num, hbound⟩

end CslibFrontierTests.DirectedTalagrand
