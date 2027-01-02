/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Two-stage tests with one-sided flags

A fresh uniform label is observed at each launch. On a left finish only the first law
can emit a flag, with common probability `exp (-B * x i)`. On a right finish the second
law has common probability `exp (-B * y i)`. A flag identifies its law. Thus every label
string has just one path on which a decision remains, and its two conditional masses
are the exponentials of the two negative total charges.

The policy specifies finishes on this common path alone. A serial policy sees labels
through the current launch. An unrestricted policy may choose after all launches.
The formulas are algebraic for arbitrary real charges. Their probability interpretation
requires nonnegative charges and scale. This is an original finite testing model.

## Main definitions

* `IsSerial` specifies the information available at each finish.
* `errorSum` is the minimum sum of errors after fixing the finish policy.
-/

public section

namespace Cslib.Probability.InteractiveTesting

open scoped BigOperators

variable {ι : Type*} {n : ℕ}

/-- Each finish can use the current and previous labels, but cannot see future labels. -/
@[expose] def IsSerial (π : (Fin n → ι) → Fin n → Bool) : Prop :=
  ∀ (s t : Fin n → ι) (i : Fin n), (∀ j ≤ i, s j = t j) → π s i = π t i

/-- Cumulative left charge, incurred exactly at the `true` decisions. -/
@[expose] noncomputable def leftSum (x : ι → ℝ) (s : Fin n → ι) (a : Fin n → Bool) : ℝ :=
  ∑ i, if a i then x (s i) else 0

/-- Cumulative right charge, incurred exactly at the `false` decisions. -/
@[expose] noncomputable def rightSum (y : ι → ℝ) (s : Fin n → ι) (a : Fin n → Bool) : ℝ :=
  ∑ i, if a i then 0 else y (s i)

/-- Expected smaller common mass for independent uniform labels. The maximum of the
two total charges gives the smaller exponential for nonnegative scale. -/
@[expose] noncomputable def errorSum [Fintype ι] (B : ℝ) (x y : ι → ℝ)
    (π : (Fin n → ι) → Fin n → Bool) : ℝ :=
  𝔼 s, Real.exp (-B * max (leftSum x s (π s)) (rightSum y s (π s)))

/-- The tail of a serial policy stays serial when the first label is fixed. -/
theorem IsSerial.tail {π : (Fin (n + 1) → ι) → Fin (n + 1) → Bool}
    (hπ : IsSerial π) (a : ι) :
    IsSerial (fun s : Fin n → ι => fun i => π (Fin.cons a s) i.succ) := by
  intro s t i h
  apply hπ
  intro j hj
  cases j using Fin.cases with
  | zero => simp
  | succ j => simpa only [Fin.cons_succ] using h j (Fin.succ_le_succ_iff.mp hj)

/-- Fixing the first label determines the first finish, for every possible continuation. -/
theorem IsSerial.head {π : (Fin (n + 1) → ι) → Fin (n + 1) → Bool}
    (hπ : IsSerial π) (a : ι) (s : Fin n → ι) :
    π (Fin.cons a s) 0 = π (fun _ => a) 0 := by
  apply hπ
  intro j hj
  have h : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero hj)
  simp [h]

/-- Even a randomized terminal decision cannot improve on the smaller common mass.
Here `d s` is the chance of reporting the second law after no flag has occurred.
Choosing it by comparison of the two accumulated charges attains the minimum. -/
theorem isLeast_errorSum [Fintype ι] {B : ℝ} (hB : 0 ≤ B) (x y : ι → ℝ)
    (π : (Fin n → ι) → Fin n → Bool) :
    IsLeast {e : ℝ | ∃ d : (Fin n → ι) → ℝ, (∀ s, d s ∈ Set.Icc (0 : ℝ) 1) ∧
      e = 𝔼 s, (d s * Real.exp (-B * leftSum x s (π s)) +
        (1 - d s) * Real.exp (-B * rightSum y s (π s)))} (errorSum B x y π) := by
  constructor
  · refine ⟨fun s => if rightSum y s (π s) ≤ leftSum x s (π s) then 1 else 0, ?_, ?_⟩
    · intro s
      dsimp only
      split <;> simp
    · apply Finset.expect_congr rfl
      intro s _
      dsimp only
      split
      · rename_i h
        simp [max_eq_left h]
      · rename_i h
        simp [max_eq_right (le_of_not_ge h)]
  · rintro _ ⟨d, hd, rfl⟩
    apply Finset.expect_le_expect
    intro s _
    have h₁ := Real.exp_monotone (mul_le_mul_of_nonpos_left
      (le_max_left (leftSum x s (π s)) (rightSum y s (π s))) (neg_nonpos.mpr hB))
    have h₂ := Real.exp_monotone (mul_le_mul_of_nonpos_left
      (le_max_right (leftSum x s (π s)) (rightSum y s (π s))) (neg_nonpos.mpr hB))
    obtain ⟨he, hf⟩ := hd s
    linarith only [mul_le_mul_of_nonneg_left h₁ he,
      mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hf)]

end Cslib.Probability.InteractiveTesting
