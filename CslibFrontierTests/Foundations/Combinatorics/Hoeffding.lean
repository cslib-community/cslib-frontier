/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.Combinatorics.BinomialTail
import CslibFrontier.Foundations.Combinatorics.Hoeffding
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Positive-denominator boundary checks for `Hoeffding` and `BinomialTail`

Exercises all seven guarded concentration theorems in
`CslibFrontier.Foundations.Combinatorics.Hoeffding` at the minimal positive denominator
(`Fin 1`, unit weight `1`, singleton set `{0}`) and all four guarded theorems in
`CslibFrontier.Foundations.Combinatorics.BinomialTail` at `Q = 1`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.Combinatorics.Hoeffding

open Cslib Cslib.BitString Cslib.Probability Finset Real
open scoped BigOperators

private theorem hasBoundedDifferences_bit :
    HasBoundedDifferences (α := fun _ : Fin 1 => Bool)
      (fun x => ((x 0).toNat : ℝ)) (fun _ => 1) := by
  intro x i b
  fin_cases i
  cases h1 : x 0 <;> cases b <;> simp [Function.update, h1]

example :
    (#{x : Fin 1 → Bool | (𝔼 y : Fin 1 → Bool, ((y 0).toNat : ℝ)) + 1 / 2 ≤ ((x 0).toNat : ℝ)} :
        ℝ) ≤ 2 ^ Fintype.card (Fin 1) * exp (-(2 * (1 / 2) ^ 2 / ∑ _i : Fin 1, (1 : ℝ) ^ 2)) :=
  card_filter_expect_add_le_le hasBoundedDifferences_bit (by norm_num) (by norm_num)

example :
    (#{x : Fin 1 → Bool | (1 / 2 : ℝ) ≤ ∑ i : Fin 1, (1 : ℝ) * (((x i).toNat : ℝ) - 1 / 2)} : ℝ) ≤
      2 ^ Fintype.card (Fin 1) * exp (-(2 * (1 / 2) ^ 2 / ∑ _i : Fin 1, (1 : ℝ) ^ 2)) :=
  card_filter_le_sum_mul_sub_half_le (fun _ : Fin 1 => (1 : ℝ)) (by norm_num) (by norm_num)

example :
    (#{x : Fin 1 → Bool | (1 / 2 : ℝ) ≤
        |∑ i : Fin 1, (1 : ℝ) * (((x i).toNat : ℝ) - 1 / 2)|} : ℝ) ≤
      2 * 2 ^ Fintype.card (Fin 1) *
        exp (-(2 * (1 / 2) ^ 2 / ∑ _i : Fin 1, (1 : ℝ) ^ 2)) :=
  card_filter_le_abs_sum_mul_sub_half_le_of_abs_le (fun _ : Fin 1 => (1 : ℝ))
    (fun _ : Fin 1 => (1 : ℝ)) (fun _ => by norm_num) (by norm_num) (by norm_num)

example :
    (#{x : Fin 1 → Bool | (1 / 2 : ℝ) ≤
        |∑ i : Fin 1, (1 : ℝ) * (((x i).toNat : ℝ) - 1 / 2)|} : ℝ) ≤
      2 * 2 ^ Fintype.card (Fin 1) *
        exp (-(2 * (1 / 2) ^ 2 / ∑ _i : Fin 1, (1 : ℝ) ^ 2)) :=
  card_filter_le_abs_sum_mul_sub_half_le (fun _ : Fin 1 => (1 : ℝ)) (by norm_num) (by norm_num)

example :
    (#{x : Fin 1 → Bool | (1 : ℝ) ≤ |∑ i : Fin 1, (1 : ℝ) * signVal (x i)|} : ℝ) ≤
      2 * 2 ^ Fintype.card (Fin 1) *
        exp (-(1 ^ 2 / (2 * ∑ _i : Fin 1, (1 : ℝ) ^ 2))) :=
  card_filter_le_abs_sum_mul_signVal_le (fun _ : Fin 1 => (1 : ℝ)) (by norm_num) (by norm_num)

example :
    (#{x : Fin 1 → Bool | (1 / 2 : ℝ) ≤
        (#{i ∈ ({0} : Finset (Fin 1)) | x i = true} : ℝ) - #({0} : Finset (Fin 1)) / 2} : ℝ) ≤
      2 ^ Fintype.card (Fin 1) * exp (-(2 * (1 / 2) ^ 2 / #({0} : Finset (Fin 1)))) :=
  card_filter_le_card_filter_sub_half_le ({0} : Finset (Fin 1)) (by decide) true (by norm_num)

example :
    (#{x : Fin 1 → Bool | (1 / 2 : ℝ) ≤
        |(#{i ∈ ({0} : Finset (Fin 1)) | x i = true} : ℝ) - #({0} : Finset (Fin 1)) / 2|} : ℝ) ≤
      2 * 2 ^ Fintype.card (Fin 1) * exp (-(2 * (1 / 2) ^ 2 / #({0} : Finset (Fin 1)))) :=
  card_filter_le_abs_card_filter_sub_half_le ({0} : Finset (Fin 1)) (by decide) (by norm_num)

-- Minimal positive-denominator boundary `Q = 1` checks for all four `BinomialTail` forms.
example :
    (∑ k ∈ range 2 with (1 / 2 : ℝ) ≤ ((k : ℕ) : ℝ) - (1 : ℕ) * (1 / 2 : ℝ),
      ((1 : ℕ).choose k : ℝ) * (1 / 2) ^ k * (1 - 1 / 2) ^ (1 - k)) ≤
      Real.exp (-2 * (1 / 2) ^ 2 / (1 : ℕ)) :=
  sum_filter_le_sub_choose_mul_pow_le 1 (by decide) (by norm_num) (by norm_num) (by norm_num)

example :
    (∑ k ∈ range 2 with (1 / 2 : ℝ) ≤ (1 : ℕ) * (1 / 2 : ℝ) - ((k : ℕ) : ℝ),
      ((1 : ℕ).choose k : ℝ) * (1 / 2) ^ k * (1 - 1 / 2) ^ (1 - k)) ≤
      Real.exp (-2 * (1 / 2) ^ 2 / (1 : ℕ)) :=
  sum_filter_le_mul_sub_choose_mul_pow_le 1 (by decide) (by norm_num) (by norm_num) (by norm_num)

example :
    (∑ k ∈ range 2 with (1 / 2 : ℝ) ≤ |((k : ℕ) : ℝ) - (1 : ℕ) * (1 / 2 : ℝ)|,
      ((1 : ℕ).choose k : ℝ) * (1 / 2) ^ k * (1 - 1 / 2) ^ (1 - k)) ≤
      2 * Real.exp (-2 * (1 / 2) ^ 2 / (1 : ℕ)) :=
  sum_filter_le_abs_sub_choose_mul_pow_le 1 (by decide) (by norm_num) (by norm_num) (by norm_num)

example :
    (∑ k ∈ range 2 with k ∉ (range 2 : Finset ℕ),
      ((1 : ℕ).choose k : ℝ) * (1 / 2) ^ k * (1 - 1 / 2) ^ (1 - k)) ≤
      2 * Real.exp (-2 * (1 / 2) ^ 2 / (1 : ℕ)) :=
  sum_filter_notMem_choose_mul_pow_le 1 (by decide) (range 2) (p := 1 / 2) (t := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) fun _ hk _ => hk

end CslibFrontierTests.Foundations.Combinatorics.Hoeffding
