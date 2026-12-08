/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Tactic.SumRing
import Mathlib.Basic.Real.Basic

/-! # Tests for `sum_ring` -/

set_option linter.privateModule false

namespace CslibFrontierTests.SumRing

open Finset

-- 1. Linear factor distribution (`mul_sum` / `sum_mul`) and ring rearrangement
example {ι : Type*} (s : Finset ι) (c : ℝ) (f g : ι → ℝ) :
    c * ∑ i ∈ s, f i * g i = ∑ i ∈ s, g i * (c * f i) := by
  sum_ring

-- 2. Nested product of sums with `sum_comm` (3-deep and 6-deep over `CommSemiring`)
example {ι : Type*} [Fintype ι] {d : ℕ} (c : ι → ℚ) (u : ι → Fin d → ℚ) :
    ∑ j : Fin d, (∑ a : ι, c a * u a j) * (∑ b : ι, c b * u b j) =
      ∑ a : ι, c a * ∑ b : ι, (∑ j : Fin d, u a j * u b j) * c b := by
  sum_ring

example {R : Type*} [CommSemiring R] {X' X'' Y' Y'' Z' Z'' : Type*}
    [Fintype X'] [Fintype Y'] [Fintype Z'] [Fintype X''] [Fintype Y''] [Fintype Z'']
    (α : X' → R) (β : Y' → R) (γ : Z' → R) (α' : X'' → X' → R) (β' : Y'' → Y' → R)
    (γ' : Z' → Z'' → R) (U : X'' → Y'' → Z'' → R) :
    ∑ x' : X', ∑ y' : Y', ∑ z' : Z', α x' * β y' * γ z' *
      (∑ x'' : X'', ∑ y'' : Y'', ∑ z'' : Z'',
        α' x'' x' * β' y'' y' * γ' z' z'' * U x'' y'' z'') =
    ∑ x'' : X'', ∑ y'' : Y'', ∑ z'' : Z'',
      (∑ x' : X', α' x'' x' * α x') * (∑ y' : Y', β' y'' y' * β y') *
        (∑ z' : Z', γ z' * γ' z' z'') * U x'' y'' z'' := by
  sum_ring

-- 3. Mixed-depth distribution, same-tower subtraction merging, and non-sum cancellation
example {α : Type*} {n : ℕ} (T : Finset α) (P : α → ℝ) (w₀ : ℝ) (w : Fin n → ℝ)
    (I : α → Fin n → ℝ) :
    ∑ y ∈ T, P y * (w₀ + ∑ i : Fin n, w i * I y i) =
      w₀ * (∑ y ∈ T, P y) + ∑ i : Fin n, w i * ∑ y ∈ T, P y * I y i := by
  sum_ring

example {N : ℕ} (u v : Fin N → ℝ) :
    (∑ j : Fin N, (u j + v j) ^ 2) - (∑ j : Fin N, (u j - v j) ^ 2) =
      4 * ∑ j : Fin N, u j * v j := by
  sum_ring

example {R α : Type*} [CommRing R] [Fintype α] (M : α → R) (x x₀ : α → R) (v : R) :
    (∑ i : α, M i * (x i - x₀ i)) =
      ((∑ i : α, M i * x i) + v) - ((∑ i : α, M i * x₀ i) + v) := by
  sum_ring

-- 4. Constant inner sums (`sum_const`), squared sums (`sq`), and `[args]` unfolding
example {w : ℕ} (q : Fin w → ℝ) :
    ∑ i : Fin w, ∑ j : Fin w, (q i + q j - 2 * q i * q j) =
      2 * (w : ℝ) * (∑ i : Fin w, q i) - 2 * (∑ i : Fin w, q i) ^ 2 := by
  sum_ring [Fintype.card_fin]

-- 5. Division (`sum_div`), modules (`smul_sum` / `sum_smul`), unary `-`, zero towers, `ℕ`
example {ι : Type*} (s : Finset ι) (f g : ι → ℝ) (c : ℝ) :
    ((∑ i ∈ s, f i) + (∑ i ∈ s, g i)) / c = ∑ i ∈ s, (f i + g i) / c := by
  sum_ring

example {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] (s : Finset ι)
    (c : R) (f g : ι → M) (a : ι → R) (v : M) :
    c • (∑ i ∈ s, (f i + g i)) = (∑ i ∈ s, c • f i) + (∑ i ∈ s, c • g i) ∧
      (∑ i ∈ s, a i) • v = ∑ i ∈ s, a i • v :=
  ⟨by sum_ring, by sum_ring⟩

example {ι : Type*} (s : Finset ι) (f : ι → ι → ℤ) (g h : ι → ℝ) (c : ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, f i j = ∑ j ∈ s, ∑ i ∈ s, f i j) ∧
      (c - ∑ i ∈ s, g i = c + ∑ i ∈ s, (-g i)) ∧
      (c + (∑ i ∈ s, (g i + h i)) - (∑ i ∈ s, g i) - (∑ i ∈ s, h i) = c) :=
  ⟨by sum_ring, by sum_ring, by sum_ring⟩

example {ι κ : Type*} (s : Finset ι) (t : Finset κ) (f : ι → ℕ) (g : κ → ℕ) :
    (∑ i ∈ s, f i) * (∑ j ∈ t, g j) = ∑ j ∈ t, ∑ i ∈ s, g j * f i := by
  sum_ring

-- 6. Equal-domain 3-cycle (`S_3`), dependent inner domain, and `abbrev` binder normalization
private abbrev Bits (n : ℕ) := Fin n → Bool

example {ι κ : Type*} (s : Finset ι) (t : ι → Finset κ) (u : Finset ℕ)
    (f : ι → ι → ι → ℝ) (g : ι → κ → ℕ → ℝ) :
    (∑ x ∈ s, ∑ y ∈ s, ∑ z ∈ s, f x y z = ∑ y ∈ s, ∑ z ∈ s, ∑ x ∈ s, f x y z) ∧
      (∑ i ∈ s, ∑ j ∈ t i, ∑ k ∈ u, g i j k = ∑ k ∈ u, ∑ i ∈ s, ∑ j ∈ t i, g i j k) :=
  ⟨by sum_ring, by sum_ring⟩

example {n : ℕ} (f : (Fin n → Bool) → Finset (Fin n) → ℝ) :
    ∑ x : Bits n, ∑ S : Finset (Fin n), f x S =
      ∑ S : Finset (Fin n), ∑ x : Fin n → Bool, f x S := by
  sum_ring

-- 7. Clean rejection of non-sum and non-equality goals
example (a b : ℝ) (s : Finset ℕ) : a + b = b + a ∧ (∑ i ∈ s, i) ≤ ∑ i ∈ s, i := by
  constructor
  · fail_if_success sum_ring
    ring
  · fail_if_success sum_ring
    exact le_rfl

end CslibFrontierTests.SumRing
