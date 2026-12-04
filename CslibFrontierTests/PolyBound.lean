/-
Copyright (c) 2026 Aviv Bar Natan, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan, Christian Reitwiessner
-/

import CslibFrontier.Foundations.Analysis.Asymptotics.PolyBound
import Cslib.Foundations.Data.Nat.PolynomialBound
import Mathlib.Tactic.Linarith

/-! Checks for `Cslib.PolyBound` on the base `n + 2` over `ℕ`: a bound assembled with the
calculus, the failure of the exponential `2 ^ n`, and the agreement with
`Cslib.PolynomiallyBounded` stated in the module documentation. -/

namespace CslibFrontierTests.PolyBound

open Cslib

theorem two_le_add_two (n : ℕ) : 2 ≤ n + 2 := Nat.le_add_left 2 n

/-- A bound assembled from the closure rules: a sum of `n + 1` terms, each a square below
`(n + 1) ^ 2`, plus a rounded-up logarithmic term. -/
example : PolyBound (· + 2) fun n => (∑ j ∈ Finset.range (n + 1), j ^ 2) +
    2 ^ Nat.clog 2 (n * Nat.log 2 n) := by
  have hn : PolyBound (· + 2) fun n => n := .of_le two_le_add_two fun n => Nat.le_add_right n 2
  refine .add (.sum_of_card (b := fun n => n ^ 2) ?_ (hn.pow 2) fun n j hj => ?_)
    (hn.mul (hn.log 2)).two_pow_clog
  · simpa using hn.add (.const two_le_add_two 1)
  · exact Nat.pow_le_pow_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) 2

/-- The exponential `2 ^ n` is not polynomially bounded in `n + 2`. -/
example : ¬ PolyBound (· + 2) fun n => 2 ^ n := by
  rintro ⟨-, k, hk⟩
  have hm : 2 * k + 3 < 2 ^ (2 * k + 3) := Nat.lt_two_pow_self
  have h2 : 2 ≤ 2 ^ (2 * (2 * k + 3)) := Nat.le_self_pow (by omega) 2
  have h := hk (2 ^ (2 * (2 * k + 3)) - 2)
  rw [Nat.sub_add_cancel h2, ← pow_mul] at h
  have h' := (Nat.pow_le_pow_iff_right (by omega)).mp h
  rw [pow_mul'] at h'
  have hsq := Nat.pow_le_pow_left hm 2
  generalize 2 ^ (2 * k + 3) = x at hsq h'
  have hx : 2 ≤ x ^ 2 := le_trans (by nlinarith) hsq
  have h'' : x ^ 2 ≤ 2 * (2 * k + 3) * k + 2 := by omega
  nlinarith

/-- On `ℕ` with the base `n + 2`, `PolyBound` is `Cslib.PolynomiallyBounded`. -/
example (f : ℕ → ℕ) : PolynomiallyBounded f ↔ PolyBound (· + 2) f := by
  rw [polynomiallyBounded_iff_le]
  constructor
  · rintro ⟨c, d, hf⟩
    exact .of_le_mul_pow two_le_add_two c d fun n =>
      (hf n).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.le_succ _) d))
  · rintro ⟨-, k, hk⟩
    refine ⟨2 ^ k, k, fun n => (hk n).trans ?_⟩
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by omega) k

end CslibFrontierTests.PolyBound
