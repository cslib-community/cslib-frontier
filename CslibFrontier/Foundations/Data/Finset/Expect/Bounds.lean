/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Pointwise and interval bounds for finite averages

A uniform average belongs to any closed interval containing all the values.
For nonnegative summands each value is bounded in terms of the average.
-/

public section

namespace Cslib

open Finset
open scoped BigOperators

variable {α : Type*} [Fintype α]

/-- Uniform averaging preserves membership in a closed interval. -/
theorem expect_mem_Icc [Nonempty α] {f : α → ℝ} {a b : ℝ}
    (hf : ∀ x, f x ∈ Set.Icc a b) : (𝔼 x, f x) ∈ Set.Icc a b :=
  ⟨le_expect univ_nonempty fun x _ => (hf x).1, expect_le univ_nonempty fun x _ => (hf x).2⟩

/-- A single summand is at most the population size times the mean. -/
theorem le_card_mul_expect (f : α → ℝ) (hf : ∀ i, 0 ≤ f i) (i : α) :
    f i ≤ Fintype.card α * (𝔼 j, f j) := by
  rw [Fintype.card_mul_expect]
  exact single_le_sum (fun j _ => hf j) (mem_univ _)

end Cslib
