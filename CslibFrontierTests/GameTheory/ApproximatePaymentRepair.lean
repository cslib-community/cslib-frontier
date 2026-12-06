/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Foundations.Order.BoundedPotential.ApproximateProduct
import CslibFrontier.GameTheory.Mechanism.ApproximatePaymentRepair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Cslib.BoundedPotential Cslib.GameTheory.Mechanism

-- Without zero diagonals, the necessary component errors can be negative.
-- The joint error here forces the split to be exactly (-5, -7).
example : ∃ ε₁ ε₂ : ℝ, ε₁ = -5 ∧ ε₂ = -7 := by
  obtain ⟨ε₁, ε₂, q₁, q₂, hs, _, _, he₁, he₂⟩ :=
    exists_approximate_components
      (w₁ := fun _ _ : Unit => (-5 : ℝ))
      (w₂ := fun _ _ : Unit => (-7 : ℝ))
      (p₁ := fun _ => 0) (p₂ := fun _ => 0) (q := fun _ => 0)
      (δ := 0) (ε := -12)
      (by intro x; norm_num)
      (by intro x y; norm_num)
  have h₁ := he₁ () ()
  have h₂ := he₂ () ()
  refine ⟨ε₁, ε₂, ?_, ?_⟩ <;> linarith

-- The sum-repair theorem allows an empty coordinate even with a negative budget
-- and a positive self-loop on the other coordinate.
example :
    ∃ (q₁ : Empty → ℝ) (q₂ : Unit → ℝ),
      (∀ x : Empty × Unit, |q₁ x.1 + q₂ x.2| ≤ -2) ∧
      ∀ x y : Empty × Unit, (1 : ℝ) ≤
        (q₁ y.1 + q₂ y.2) - (q₁ x.1 + q₂ x.2) - 10 := by
  simpa only [zero_add, add_zero, sub_zero, sub_eq_add_neg, neg_zero, mul_neg, mul_one] using
    (exists_separable_approximate_repair
      (w₁ := fun _ _ : Empty => (0 : ℝ))
      (w₂ := fun _ _ : Unit => (1 : ℝ))
      (p₁ := fun _ => 0) (p₂ := fun _ => 0) (q := fun _ => 0)
      (δ := -1) (ε := -10)
      (fun x => isEmptyElim x.1) (fun x _ => isEmptyElim x.1))

-- Two incompatible binary allocation tables require one unit of error each.
-- A zero payment budget forces the mechanism adapter to recover that exact split.
example : ∃ ε₁ ε₂ : ℝ, ε₁ = 1 ∧ ε₂ = 1 := by
  let u (t r : Bool) : ℝ := if t = r then 0 else 1
  obtain ⟨ε₁, ε₂, q₁, q₂, _, _, hs, hb₁, hb₂, he₁, he₂, _⟩ :=
    exists_approximate_product_payment_split
      (u₁ := u) (u₂ := u) (p₁ := fun _ => 0) (p₂ := fun _ => 0)
      (q := fun _ => 0) (δ := 0) (ε := 2)
      (by intro t r; dsimp only [u]; split_ifs <;> norm_num)
      (by intro t; norm_num)
  have hq₁ (t : Bool) : q₁ t = 0 := by
    obtain ⟨hl, hu⟩ := abs_le.mp (hb₁ t)
    linarith
  have hq₂ (t : Bool) : q₂ t = 0 := by
    obtain ⟨hl, hu⟩ := abs_le.mp (hb₂ t)
    linarith
  have h₁ := he₁ false true
  have h₂ := he₂ false true
  norm_num [u, hq₁, hq₂] at h₁ h₂
  refine ⟨ε₁, ε₂, ?_, ?_⟩ <;> linarith
