/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Mechanism.ApproximateSeparation
import Mathlib.Tactic.NormNum

/-!
# Boundary checks for the approximate-payment separation family

The smallest strict example has four first-coordinate types and three second-coordinate types.
These checks distinguish its zero intermediate edge, costly reverse edge and zero diagonal,
then compare the full classes of joint and additive payments at the same budget.
-/

open Cslib.GameTheory.Mechanism.ApproximateSeparation

example : firstValue 2 2 (1 : Fin 4) (2 : Fin 4) = 0 := by
  norm_num [firstValue]

example : firstValue 2 2 (2 : Fin 4) (1 : Fin 4) = -6 := by
  norm_num [firstValue]

example (i : Fin 4) : firstValue 2 2 i i = 0 := by
  simp [firstValue]

example :
    ∃ q : Fin 4 × Fin 3 → ℝ,
      (∀ t r, firstValue 2 2 t.1 r.1 + secondValue 2 2 t.2 r.2 - q r ≤ -q t + 2) ∧
      ∀ t, |q t| ≤ 1 := by
  exact (exists_joint_payment_iff 2 (by decide) (by norm_num)).2 (by norm_num)

example :
    ¬ ∃ (a : Fin 4 → ℝ) (b : Fin 3 → ℝ),
      (∀ t r : Fin 4 × Fin 3,
        firstValue 2 2 t.1 r.1 + secondValue 2 2 t.2 r.2 - (a r.1 + b r.2) ≤
          -(a t.1 + b t.2) + 2) ∧
      ∀ t : Fin 4 × Fin 3, |a t.1 + b t.2| ≤ 1 := by
  rintro ⟨a, b, hic, hb⟩
  have h := (exists_additive_payment_iff 2 (by decide) (c := 1) (δ := 1) zero_le_one).1
    ⟨a, b, by simpa only [Nat.cast_ofNat, mul_one] using hic, hb⟩
  norm_num at h

example :
    ∃ (a : Fin 4 → ℝ) (b : Fin 3 → ℝ),
      (∀ t r : Fin 4 × Fin 3,
        firstValue 2 2 t.1 r.1 + secondValue 2 2 t.2 r.2 - (a r.1 + b r.2) ≤
          -(a t.1 + b t.2) + 2) ∧
      ∀ t : Fin 4 × Fin 3, |a t.1 + b t.2| ≤ 3 / 2 := by
  have h := (exists_additive_payment_iff 2 (by decide) (c := 1) (δ := 3 / 2)
    zero_le_one).2 (by norm_num)
  simpa only [Nat.cast_ofNat, mul_one] using h
