/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.Electrical.NoiseBudget

/-!
# Tests for the band-by-band noise budget

The three outcomes of `Cslib.Electrical.rowVerdict` on small examples:

* `flicker_proved`: a flicker source `S ≤ 10⁻¹⁶ (1 + 1000 / f)` through the low-pass
  `1 / (1 + s / 600)` (pole near `95 Hz`) on `1 kHz ≤ |f| ≤ 10 kHz`, with `‖H‖² ≤ 1/100` there,
  meets the limit `3 · 10⁻¹⁸`: the certified envelope peaks at `2 · 10⁻¹⁸` at `1 kHz`;
* `unit_exceeds`: the review example of #11254, `H = 1` and the envelope `S ≤ 1` against the
  limit `1/2`. The verdict is `exceeds 1`, not a violation: `S = 0` is admitted and meets the
  limit (`zero_meets_limit`);
* `unit_violated`: the same row with the floor `S ≥ 1` on the band and the lower gain bound
  `‖H‖² ≥ 1/2` is refuted: the density exceeds `1/4` at `f = 1`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.NoiseBudget

open Set Polynomial Cslib.LinearAlgebra Cslib.RealRoot Cslib.Electrical

/-! ### A flicker source through a low-pass -/

/-- The band `1 kHz ≤ |f| ≤ 10 kHz`. -/
def bandK : FreqBand := ⟨1000, some 10000⟩

/-- A flicker source `S ≤ 10⁻¹⁶ (1 + 1000 / f)` for `|f| ≥ 1 Hz`, through `1 / (1 + s / 600)`. -/
def flicker : ShapedSource where
  tf := ⟨[[1]], [[1, 1 / 600]]⟩
  upper := ⟨[⟨⟨1, none⟩, [1 / 10 ^ 16, 1 / 10 ^ 13]⟩]⟩
  floors := []

/-- The row `portPSD ≤ 3 · 10⁻¹⁸` on `bandK`, with `‖H‖² ≤ 1/100` there. -/
def flickerRow : BudgetRow 1 :=
  ⟨bandK, 3 / 10 ^ 18, fun _ => ⟨0, 1 / 100, .leaf, .leaf⟩, none⟩

theorem flicker_check : rowVerdict (fun _ => flicker) 0 1 flickerRow = .proved := by
  decide +kernel

/-- **The flicker row is proved**: every density admitted by the flicker envelope, through
`1 / (1 + s / 600)`, has an output density at most `3 · 10⁻¹⁸` on `1 kHz ≤ |f| ≤ 10 kHz`. -/
theorem flicker_proved {S : Fin 1 → ℝ → ℝ} (hS : ∀ k, flicker.Admits (S k)) :
    ∀ f, bandK.Mem f →
      portPSD (fun _ => flicker.tf.eval 0) S f ≤ ((3 / 10 ^ 18 : ℚ) : ℝ) := by
  have := rowVerdict_holds (src := fun _ => flicker) (k₁ := 0) (k₂ := 1) flickerRow hS
    (κ := 0) (by norm_num) (fun _ _ _ => rfl)
  rwa [flicker_check] at this

/-! ### The review example -/

/-- The band `1 ≤ |f| ≤ 10`. -/
def band1 : FreqBand := ⟨1, some 10⟩

/-- A source with `H = 1` and the envelope `S ≤ 1`, without floors. -/
def unitUp : ShapedSource := ⟨⟨[[1]], [[1]]⟩, ⟨[⟨⟨0, none⟩, [1]⟩]⟩, []⟩

/-- A source with `H = 1`, the envelope `S ≤ 1` and the floor `S ≥ 1` on `band1`. -/
def unit : ShapedSource where
  tf := ⟨[[1]], [[1]]⟩
  upper := ⟨[⟨⟨0, none⟩, [1]⟩]⟩
  floors := [⟨band1, 1⟩]

/-- The row `portPSD ≤ 1/2` on `band1`, upper data only (`‖H‖² ≤ 2`). -/
def unitRow : BudgetRow 1 := ⟨band1, 1 / 2, fun _ => ⟨0, 2, .leaf, .leaf⟩, none⟩

theorem unit_check : rowVerdict (fun _ => unitUp) 0 1 unitRow = .exceeds 1 := by
  decide +kernel

/-- **The certified envelope exceeds the limit**, which is all that `exceeds 1` says. -/
theorem unit_exceeds {S : Fin 1 → ℝ → ℝ} (hS : ∀ k, unitUp.Admits (S k)) :
    ((1 / 2 : ℚ) : ℝ) < shapedEnvelope (fun _ => unitUp) unitRow.upper 1 := by
  have := rowVerdict_holds (src := fun _ => unitUp) (k₁ := 0) (k₂ := 1) unitRow hS (κ := 0)
    (by norm_num) (fun _ _ _ => rfl)
  rw [unit_check] at this
  exact_mod_cast this.2.2

/-- The density `0` is admitted by `unitUp` and meets the limit `1/2`: `exceeds` is not a
violation. -/
theorem zero_meets_limit :
    (∀ k : Fin 1, unitUp.Admits ((fun _ _ => 0 : Fin 1 → ℝ → ℝ) k)) ∧
      ∀ f, portPSD (fun _ : Fin 1 => unitUp.tf.eval 0) (fun _ _ => 0) f ≤ ((1 / 2 : ℚ) : ℝ) := by
  refine ⟨fun _ => ⟨fun _ => le_rfl, fun p hp f _ => ?_, by simp [unitUp]⟩, fun f => ?_⟩
  · simp only [unitUp, List.mem_singleton] at hp
    subst hp
    simp [envVal, ofCoeffList_cons]
  · norm_num [portPSD]

/-- The row `portPSD ≤ 1/4` on `band1`, with the lower data `‖H‖² ≥ 1/2` and the floor. -/
def unitRowLow : BudgetRow 1 :=
  ⟨band1, 1 / 4, fun _ => ⟨0, 2, .leaf, .leaf⟩, some fun _ => ⟨0, 1 / 2, .leaf, .leaf⟩⟩

theorem unitLow_check : rowVerdict (fun _ => unit) 0 1 unitRowLow = .violated 1 := by
  decide +kernel

/-- **The row is refuted**: every density admitted by `unit` exceeds `1/4` at `f = 1`. -/
theorem unit_violated {S : Fin 1 → ℝ → ℝ} (hS : ∀ k, unit.Admits (S k)) :
    ((1 / 4 : ℚ) : ℝ) < portPSD (fun _ => unit.tf.eval 0) S 1 := by
  have := rowVerdict_holds (src := fun _ => unit) (k₁ := 0) (k₂ := 1) unitRowLow hS (κ := 0)
    (by norm_num) (fun _ _ _ => rfl)
  rw [unitLow_check] at this
  exact_mod_cast this.2

end CslibFrontierTests.NoiseBudget
