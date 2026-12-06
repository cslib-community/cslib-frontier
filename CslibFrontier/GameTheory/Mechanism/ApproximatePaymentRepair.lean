/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Foundations.Order.BoundedPotential.ApproximateProduct
import Mathlib.Tactic.Linarith

/-!
# Separable payment repair under approximate incentive compatibility

Fix one agent with two independent type coordinates, an additive allocation value, and an
additive baseline payment. If a possibly coupled payment is within `δ` of the baseline and
satisfies incentive compatibility up to `ε`, then there are component payments within `δ`
of their respective baselines. Their nonnegative incentive errors sum to `ε`. Consequently
the sum of these payments has the original incentive error and is within `2 * δ` of the
joint baseline.

The generic bounded-potential theorem constructs the error split from path obstructions.
Self-report comparisons make both component errors nonnegative in the mechanism setting.
No finiteness, compactness, or boundedness of the baseline functions is required. The
construction is an existence theorem using real suprema.

## Main results

* `Mechanism.exists_approximate_product_payment_split`: nonnegative error allocation and
  bounded component payments, with the factor-two bound on their sum.
-/

public section

namespace Cslib.GameTheory.Mechanism

/-- A coupled approximate-IC payment within `δ` of an additive baseline admits a separable
replacement within `2 * δ`. More precisely, each component payment changes by at most `δ`,
and its nonnegative incentive error contributes to an exact split of the original `ε`.

Here `u₁ t r` is true type `t`'s value for the fixed allocation chosen on report `r`,
and similarly for `u₂`. Summing the two component incentive inequalities gives joint
approximate incentive compatibility with the original error `ε`. The competing payment
`q` may couple the coordinates arbitrarily. -/
theorem exists_approximate_product_payment_split {T S : Type*} [Nonempty T] [Nonempty S]
    {u₁ : T → T → ℝ} {u₂ : S → S → ℝ} {p₁ : T → ℝ} {p₂ : S → ℝ}
    {q : T × S → ℝ} {δ ε : ℝ}
    (hic : ∀ t r, u₁ t.1 r.1 + u₂ t.2 r.2 - q r ≤
      u₁ t.1 t.1 + u₂ t.2 t.2 - q t + ε)
    (hb : ∀ t, |q t - (p₁ t.1 + p₂ t.2)| ≤ δ) :
    ∃ (ε₁ ε₂ : ℝ) (q₁ : T → ℝ) (q₂ : S → ℝ),
      0 ≤ ε₁ ∧ 0 ≤ ε₂ ∧ ε₁ + ε₂ = ε ∧
      (∀ t, |q₁ t - p₁ t| ≤ δ) ∧
      (∀ t, |q₂ t - p₂ t| ≤ δ) ∧
      (∀ t r, u₁ t r - q₁ r ≤ u₁ t t - q₁ t + ε₁) ∧
      (∀ t r, u₂ t r - q₂ r ≤ u₂ t t - q₂ t + ε₂) ∧
      ∀ t : T × S, |q₁ t.1 + q₂ t.2 - (p₁ t.1 + p₂ t.2)| ≤ 2 * δ := by
  have he : ∀ t r : T × S,
      (u₁ t.1 r.1 - u₁ t.1 t.1) + (u₂ t.2 r.2 - u₂ t.2 t.2) ≤
        q r - q t + ε := by
    intro t r
    linarith [hic t r]
  obtain ⟨ε₁, ε₂, q₁, q₂, hs, hb₁, hb₂, he₁, he₂⟩ :=
    Cslib.BoundedPotential.exists_approximate_components
      (w₁ := fun t r => u₁ t r - u₁ t t)
      (w₂ := fun t r => u₂ t r - u₂ t t) hb he
  obtain ⟨t₀⟩ := ‹Nonempty T›
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have hε₁ : 0 ≤ ε₁ := by simpa only [sub_self, zero_add] using he₁ t₀ t₀
  have hε₂ : 0 ≤ ε₂ := by simpa only [sub_self, zero_add] using he₂ s₀ s₀
  refine ⟨ε₁, ε₂, q₁, q₂, hε₁, hε₂, hs, hb₁, hb₂, ?_, ?_, ?_⟩
  · intro t r
    linarith [he₁ t r]
  · intro t r
    linarith [he₂ t r]
  · intro t
    obtain ⟨hl₁, hu₁⟩ := abs_le.mp (hb₁ t.1)
    obtain ⟨hl₂, hu₂⟩ := abs_le.mp (hb₂ t.2)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end Cslib.GameTheory.Mechanism
