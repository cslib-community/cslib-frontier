/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.Data.Rat.Height
import Mathlib.Tactic.NormNum

set_option linter.privateModule false

/-!
# Tests for `CslibFrontier.Foundations.Data.Rat.Height`

Concrete boundary and behavioral witnesses under plain `import` (no `import all`) covering:
- `Rat.divInt` reduction and sign bits at `b = 0`, `a = 0`, and all four nonzero sign quadrants,
- numerator and denominator bounds for `Rat.divInt`, `+`, `*`, `⁻¹` (including `0⁻¹ = 0`), and
  integer-cast quotients `(m : ℚ) / n` (including `n = 0` and implicit `{n}`),
- `Cslib.RatHeight.height` definitional contract (`rfl`), concrete values (`height 0 = 1`,
  `height (-3 / 5) = 5`), inversion invariance, and arithmetic height bounds,
- standard-axiom guards via `#print axioms`.
-/

namespace CslibFrontierTests.Foundations.Data.Rat.Height

open Cslib.RatHeight

/-! ### Definitional contract and concrete height values -/

example (q : ℚ) : height q = max q.num.natAbs q.den := rfl

example : height (0 : ℚ) = 1 ∧ height (-3 / 5 : ℚ) = 5 ∧ height (7 / 4 : ℚ) = 7 := by
  have h1n : ((-3 : ℤ) / (5 : ℤ) : ℚ).num = -3 :=
    Rat.num_div_eq_of_coprime (by decide) (by decide)
  have h1d : (((-3 : ℤ) / (5 : ℤ) : ℚ).den : ℤ) = 5 :=
    Rat.den_div_eq_of_coprime (by decide) (by decide)
  have h2n : ((7 : ℤ) / (4 : ℤ) : ℚ).num = 7 :=
    Rat.num_div_eq_of_coprime (by decide) (by decide)
  have h2d : (((7 : ℤ) / (4 : ℤ) : ℚ).den : ℤ) = 4 :=
    Rat.den_div_eq_of_coprime (by decide) (by decide)
  refine ⟨rfl, ?_, ?_⟩
  · have h1d' : ((-3 : ℤ) / (5 : ℤ) : ℚ).den = 5 := Int.ofNat.inj h1d
    rw [show (-3 / 5 : ℚ) = ((-3 : ℤ) / (5 : ℤ) : ℚ) by norm_num, height_def, h1n, h1d']
    rfl
  · have h2d' : ((7 : ℤ) / (4 : ℤ) : ℚ).den = 4 := Int.ofNat.inj h2d
    rw [show (7 / 4 : ℚ) = ((7 : ℤ) / (4 : ℤ) : ℚ) by norm_num, height_def, h2n, h2d']
    rfl

example : height (-3 / 5 : ℚ) = max (-3 / 5 : ℚ).num.natAbs (-3 / 5 : ℚ).den :=
  height_def (-3 / 5 : ℚ)

example : (-3 / 5 : ℚ).num.natAbs ≤ height (-3 / 5 : ℚ) ∧
    (-3 / 5 : ℚ).den ≤ height (-3 / 5 : ℚ) :=
  ⟨natAbs_num_le_height (-3 / 5 : ℚ), den_le_height (-3 / 5 : ℚ)⟩

/-! ### `Rat.divInt` magnitude, bounds, and sign bits -/

example :
    (Rat.divInt (-6) 4).num.natAbs = 3 ∧
      (Rat.divInt 6 (-4)).num.natAbs = 3 ∧
      (Rat.divInt (-6) (-4)).num.natAbs = 3 ∧
      (Rat.divInt 0 5).num.natAbs = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [natAbs_num_divInt_of_ne_zero (-6) 4 (by decide)]
    decide
  · rw [natAbs_num_divInt_of_ne_zero 6 (-4) (by decide)]
    decide
  · rw [natAbs_num_divInt_of_ne_zero (-6) (-4) (by decide)]
    decide
  · rw [natAbs_num_divInt_of_ne_zero 0 5 (by decide)]
    decide

example :
    (Rat.divInt (-7) 0).num.natAbs = 0 ∧
      (Rat.divInt 0 0).num.natAbs = 0 ∧
      (Rat.divInt (-10) 15).num.natAbs = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [natAbs_num_divInt (-7) 0]
    decide
  · rw [natAbs_num_divInt 0 0]
    decide
  · rw [natAbs_num_divInt (-10) 15]
    decide

example :
    (Rat.divInt (-6) 4).num.natAbs ≤ (-6 : ℤ).natAbs ∧
      (Rat.divInt (-6) 4).den ≤ (4 : ℤ).natAbs ∧
      (Rat.divInt 0 (-9)).num.natAbs ≤ (0 : ℤ).natAbs ∧
      (Rat.divInt 0 (-9)).den ≤ (-9 : ℤ).natAbs :=
  ⟨natAbs_num_divInt_le (-6) 4 (by decide),
    den_divInt_le (-6) 4 (by decide),
    natAbs_num_divInt_le 0 (-9) (by decide),
    den_divInt_le 0 (-9) (by decide)⟩

example :
    decide ((Rat.divInt (-6) 4).num < 0) = true ∧
      decide ((Rat.divInt 6 (-4)).num < 0) = true ∧
      decide ((Rat.divInt (-6) (-4)).num < 0) = false ∧
      decide ((Rat.divInt 6 4).num < 0) = false ∧
      decide ((Rat.divInt 0 (-4)).num < 0) = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [decide_num_divInt_lt_zero_of_ne_zero (-6) 4 (by decide)]
    decide
  · rw [decide_num_divInt_lt_zero_of_ne_zero 6 (-4) (by decide)]
    decide
  · rw [decide_num_divInt_lt_zero_of_ne_zero (-6) (-4) (by decide)]
    decide
  · rw [decide_num_divInt_lt_zero_of_ne_zero 6 4 (by decide)]
    decide
  · rw [decide_num_divInt_lt_zero_of_ne_zero 0 (-4) (by decide)]
    decide

example :
    decide ((Rat.divInt (-6) 0).num < 0) = false ∧
      decide ((Rat.divInt 0 0).num < 0) = false ∧
      decide ((Rat.divInt 6 (-4)).num < 0) = true := by
  refine ⟨?_, ?_, ?_⟩
  · rw [decide_num_divInt_lt_zero (-6) 0]
    decide
  · rw [decide_num_divInt_lt_zero 0 0]
    decide
  · rw [decide_num_divInt_lt_zero 6 (-4)]
    decide

/-! ### Component bounds for arithmetic operations and `0⁻¹`, `(m : ℚ) / 0` -/

example :
    ((1 / 2 : ℚ) + (-3 / 4 : ℚ)).num.natAbs ≤
        (1 / 2 : ℚ).num.natAbs * (-3 / 4 : ℚ).den + (-3 / 4 : ℚ).num.natAbs * (1 / 2 : ℚ).den ∧
      ((1 / 2 : ℚ) + (-3 / 4 : ℚ)).den ≤ (1 / 2 : ℚ).den * (-3 / 4 : ℚ).den :=
  ⟨natAbs_num_add_le (1 / 2 : ℚ) (-3 / 4 : ℚ), den_add_le (1 / 2 : ℚ) (-3 / 4 : ℚ)⟩

example :
    ((-2 / 3 : ℚ) * (9 / 4 : ℚ)).num.natAbs ≤
        (-2 / 3 : ℚ).num.natAbs * (9 / 4 : ℚ).num.natAbs ∧
      ((-2 / 3 : ℚ) * (9 / 4 : ℚ)).den ≤ (-2 / 3 : ℚ).den * (9 / 4 : ℚ).den :=
  ⟨natAbs_num_mul_le (-2 / 3 : ℚ) (9 / 4 : ℚ), den_mul_le (-2 / 3 : ℚ) (9 / 4 : ℚ)⟩

example :
    (0 : ℚ)⁻¹.num.natAbs ≤ (0 : ℚ).den ∧
      (0 : ℚ)⁻¹.den ≤ max (0 : ℚ).num.natAbs 1 ∧
      (-3 / 5 : ℚ)⁻¹.num.natAbs ≤ (-3 / 5 : ℚ).den ∧
      (-3 / 5 : ℚ)⁻¹.den ≤ max (-3 / 5 : ℚ).num.natAbs 1 :=
  ⟨natAbs_num_inv_le 0, den_inv_le 0,
    natAbs_num_inv_le (-3 / 5 : ℚ), den_inv_le (-3 / 5 : ℚ)⟩

example :
    (((-7 : ℤ) : ℚ) / (0 : ℤ)).num.natAbs ≤ (-7 : ℤ).natAbs ∧
      (((-6 : ℤ) : ℚ) / (4 : ℤ)).num.natAbs ≤ (-6 : ℤ).natAbs ∧
      (((-6 : ℤ) : ℚ) / (4 : ℤ)).den ≤ (4 : ℤ).natAbs :=
  ⟨natAbs_num_intCast_div_le (-7) 0,
    natAbs_num_intCast_div_le (-6) 4,
    den_intCast_div_le (-6) (by decide : (4 : ℤ) ≠ 0)⟩

/-! ### Multiplicative height bounds -/

example :
    height (-3 / 5 : ℚ)⁻¹ = height (-3 / 5 : ℚ) ∧
      height (Rat.divInt (-10) 6) ≤ max (-10 : ℤ).natAbs (6 : ℤ).natAbs ∧
      height ((2 / 3 : ℚ) * (-3 / 5 : ℚ)) ≤ height (2 / 3 : ℚ) * height (-3 / 5 : ℚ) ∧
      height ((-3 / 5 : ℚ) / (2 / 3 : ℚ)) ≤ height (-3 / 5 : ℚ) * height (2 / 3 : ℚ) ∧
      height ((-3 / 5 : ℚ) / 0) ≤ height (-3 / 5 : ℚ) * height (0 : ℚ) ∧
      height ((1 / 2 : ℚ) + (-3 / 5 : ℚ)) ≤ 2 * height (1 / 2 : ℚ) * height (-3 / 5 : ℚ) :=
  ⟨height_inv (by norm_num),
    height_divInt_le (-10) 6 (by decide),
    height_mul_le (2 / 3 : ℚ) (-3 / 5 : ℚ),
    height_div_le (-3 / 5 : ℚ) (2 / 3 : ℚ),
    height_div_le (-3 / 5 : ℚ) 0,
    height_add_le (1 / 2 : ℚ) (-3 / 5 : ℚ)⟩

/-! ### Axiom guards -/

/-- info: 'Cslib.RatHeight.natAbs_num_divInt_of_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.RatHeight.natAbs_num_divInt_of_ne_zero

/-- info: 'Cslib.RatHeight.decide_num_divInt_lt_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.RatHeight.decide_num_divInt_lt_zero

/-- info: 'Cslib.RatHeight.height_inv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.RatHeight.height_inv

/-- info: 'Cslib.RatHeight.height_add_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.RatHeight.height_add_le

end CslibFrontierTests.Foundations.Data.Rat.Height
