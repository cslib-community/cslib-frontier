/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.SensitivitySeparation.Internal.Construction
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Computability.QueryComplexity.SensitivitySeparation.Internal.Iterates
import CslibFrontier.Computability.QueryComplexity.SensitivitySeparation.Internal.Labeling
import CslibFrontier.Tactic.RealLog
import Mathlib.Tactic.Positivity

/-!
# Superquadratic sensitivity separation: constructed seed

Instantiates the construction with concrete parameters: the regular cyclic tournament on
`2 * M ^ 2 + 1` vertices, `r = Nat.ceil (Real.sqrt M)` labels, and a good labeling coming from the
union bound. Under `1 ≤ d` and `9 ^ (d + 1) ≤ M`, `max r 16 ≤ 2 * Real.sqrt M` implies the budget
`max r 16 / M * 3 ^ (d + 1) ≤ 2`, yielding a nonconstant Boolean function vanishing at the
all-false input with sensitivity at most `2 * (d + 2) * M ^ (d + 1)` and block sensitivity at the
all-false input at least `M ^ 2 * (2 * M ^ 2 + 1) ^ d`.

## Main results

* `exists_constructed_seed`: a nonconstant seed function with sensitivity at most
  `2 * (d + 2) * M ^ (d + 1)` and block sensitivity at least `M ^ 2 * (2 * M ^ 2 + 1) ^ d` at the
  all-false input.

## References

* Adapted from OpenAI's formalization [OpenAI2026Sensitivity] at revision
  adc7f1241b42e322a6451854ab7e4b4c146bf78a (files
  lean/OAI/Combinatorics/Sensitivity/ParameterBounds.lean and
  lean/OAI/Combinatorics/Sensitivity/ConstructedSeed.lean), via the complexitylib port
  [Schlesinger2026Sensitivity] at revision add0aca8ee0d71e68969f2cb45cf91554a50f787.
-/

public section

namespace Cslib.QueryComplexity.SensitivitySeparation.Internal

/-- If `1 ≤ d` and `9 ^ (d + 1) ≤ M`, then `81 ≤ M`. -/
private theorem parameter_ge_eighty_one {d M : ℕ} (hd : 1 ≤ d) (hM : 9 ^ (d + 1) ≤ M) :
    81 ≤ M := by
  have hp : (9 : ℕ) ^ 2 ≤ 9 ^ (d + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  exact le_trans (by decide) (hp.trans hM)

/-- For `81 ≤ M`, `max (Nat.ceil (Real.sqrt M)) 16 ≤ 2 * Real.sqrt M` in `ℝ`. -/
private theorem ceil_sqrt_max_le_two_sqrt {M : ℕ} (hM : 81 ≤ M) :
    (max (Nat.ceil (Real.sqrt (M : ℝ))) 16 : ℕ) ≤ 2 * Real.sqrt (M : ℝ) := by
  have hs : (9 : ℝ) ≤ Real.sqrt (M : ℝ) :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast (show 9 ^ 2 ≤ M by omega))
  have hc := Nat.ceil_lt_add_one (Real.sqrt_nonneg (M : ℝ))
  rw [Nat.cast_max, Nat.cast_ofNat]
  exact max_le (by linarith) (by linarith)

/-- If `1 ≤ d` and `9 ^ (d + 1) ≤ M`, then `max (Nat.ceil (Real.sqrt M)) 16 / M * 3 ^ (d + 1) ≤ 2`
in `ℝ`. -/
private theorem parameter_epsilon_budget {d M : ℕ} (hd : 1 ≤ d) (hM : 9 ^ (d + 1) ≤ M) :
    ((max (Nat.ceil (Real.sqrt (M : ℝ))) 16 : ℕ) : ℝ) / M * 3 ^ (d + 1) ≤ 2 := by
  have h81 := parameter_ge_eighty_one hd hM
  have hpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hM' : (9 : ℝ) ^ (d + 1) ≤ M := by exact_mod_cast hM
  real_log [ceil_sqrt_max_le_two_sqrt h81, hM']

/-- For `0 < M`, the number of labels `Nat.ceil (Real.sqrt M)` is positive. -/
private theorem construction_label_count_pos {M : ℕ} (hM : 0 < M) :
    0 < Nat.ceil (Real.sqrt (M : ℝ)) :=
  Nat.ceil_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hM))

/-- For `1 ≤ d` and `9 ^ (d + 1) ≤ M` there is a nonconstant Boolean function `f` on
`constructionDimension d M (Nat.ceil (Real.sqrt M)) > 0` variables with
`f (fun _ => false) = false`, `sensitivity f ≤ 2 * (d + 2) * M ^ (d + 1)` and
`M ^ 2 * (2 * M ^ 2 + 1) ^ d ≤ blockSensitivityAt f (fun _ => false)`. -/
theorem exists_constructed_seed (d M : ℕ) (hd : 1 ≤ d) (hM : 9 ^ (d + 1) ≤ M) :
    ∃ f : (Fin (constructionDimension d M (Nat.ceil (Real.sqrt (M : ℝ)))) → Bool) → Bool,
      0 < constructionDimension d M (Nat.ceil (Real.sqrt (M : ℝ))) ∧
      f (fun _ => false) = false ∧ (∃ x y, f x ≠ f y) ∧
      sensitivity f ≤ 2 * (d + 2) * M ^ (d + 1) ∧
      M ^ 2 * (2 * M ^ 2 + 1) ^ d ≤ blockSensitivityAt f (fun _ => false) := by
  have h81 := parameter_ge_eighty_one hd hM
  have hMp : 0 < M := by omega
  have hr := construction_label_count_pos hMp
  obtain ⟨A⟩ := regular_goodLabeling_exists (Nat.le_trans (by decide) h81)
  let f := finalWitness d (regularCyclicTournament M) A
  have hb := finalWitness_blockSensitivity d (regularCyclicTournament M) A hr
  have hbp : 0 < M ^ 2 * (2 * M ^ 2 + 1) ^ d := by positivity
  exact ⟨f, constructionDimension_pos hMp hr, finalWitness_zero d _ A hr,
    nonconstant_of_blockSensitivityAt_pos f _ (hbp.trans_le hb),
    finalWitness_sensitivity d _ A hMp hr (parameter_epsilon_budget hd hM), hb⟩

end Cslib.QueryComplexity.SensitivitySeparation.Internal
