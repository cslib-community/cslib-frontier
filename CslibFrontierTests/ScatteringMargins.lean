/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.Electrical.ScatteringMargins

/-! # Margin checks on synthetic `DB` and `MA` two-port points

Tests of `CslibFrontier.Languages.Electrical.PolarEnclosure` and
`CslibFrontier.Languages.Electrical.ScatteringMargins`. Every point below was written for this
test as a Touchstone `DB` or `MA` value pair (magnitude in dB or linear, angle in degrees); none
is a measurement or comes from a vendor or LibreVNA file. The two-port order is the matrix
order, `S₁₁ S₁₂ / S₂₁ S₂₂`. Every verdict is a `decide +kernel` evaluation.

* `padPoint` (`DB`): a matched 6 dB pad, `S₁₁ = -25 dB ∠ 120°`, `S₂₁ = S₁₂ = -6.0206 dB ∠ -30°`,
  `S₂₂ = -25 dB ∠ 115°`. Passive with a wide margin, and reciprocal within `10⁻⁹`; exact
  reciprocity (`ε = 0`) is `undecided` at any precision, since the disks have positive radius.
* `skirtPoint` (`DB`): `S₁₁ = S₂₂ = -0.5 dB ∠ 10°`, `S₂₁ = S₁₂ = -1 dB ∠ 80°`, with
  `|S₁₁|² + |S₂₁|² ≈ 1.69`: not passive, with the witness `(1, 0)`.
* `nearPoint` (`DB`): `S₁₁ = S₂₂ = -3.0188 dB ∠ 40°`, `S₂₁ = S₁₂ = -3 dB ∠ -50°`, whose
  largest singular value exceeds `1` by about `1.05 × 10⁻⁴`. The default precision finds the
  failure; a coarse precision (6 terms, grid `10⁻⁶`) leaves it `undecided`.
* `losslessPoint` (`MA`): `e^{iπ/6} [[0.6, 0.8 i], [0.8 i, 0.6]]`, written as
  `0.6 ∠ 30°` and `0.8 ∠ 120°`, which is exactly unitary. Passivity (`g = 1`) is on the
  boundary and stays `undecided`; `‖S v‖ ≤ 1.001 ‖v‖` and `‖S v‖ ≥ 0.999 ‖v‖` both pass, so the
  point is lossless within `0.1 %`. `S₂₁` is written as `0.8 ∠ -240°`, the same value as `S₁₂`.
* `asymDisks`: the asymmetric center `C = [[1, 1], [0, 0]]` with radius `0`, at the boundary of
  the two-port closed form (`H = 1 - Cᴴ C` has zero diagonal). With `‖v‖² = 5/4`, the candidate
  `(1/2, 1)` has `‖C v‖² = 9/4` and refutes `g = 1`, while `(-1/2, 1)` has `‖C v‖² = 1/4` and would
  not; the oracle returns the first. Reciprocity at `ε = 0` fails for the pair `(0, 1)`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.ScatteringMargins

open Cslib.Electrical Complex Matrix
open Cslib.LinearAlgebra (toComplex gaussVec)

/-- The exact `DB` meaning of a value pair. -/
noncomputable def dbValue (e : ℚ × ℚ) : ℂ :=
  (((10 : ℝ) ^ ((e.1 : ℝ) / 20) : ℝ) : ℂ) * cexp ((((e.2 : ℝ) * Real.pi / 180 : ℝ)) * I)

/-- The exact `MA` meaning of a value pair. -/
noncomputable def maValue (e : ℚ × ℚ) : ℂ :=
  (e.1 : ℂ) * cexp ((((e.2 : ℝ) * Real.pi / 180 : ℝ)) * I)

/-- The disks of a `DB` point. -/
def dbDisks (p : Precision) (P : Matrix (Fin 2) (Fin 2) (ℚ × ℚ)) :
    Matrix (Fin 2) (Fin 2) RatDisk :=
  P.map fun e => dbDisk p e.1 e.2

/-- The disks of an `MA` point. -/
def maDisks (p : Precision) (P : Matrix (Fin 2) (Fin 2) (ℚ × ℚ)) :
    Matrix (Fin 2) (Fin 2) RatDisk :=
  P.map fun e => maDisk p e.1 e.2

theorem dbDisks_contains (p : Precision) (P : Matrix (Fin 2) (Fin 2) (ℚ × ℚ)) :
    ∀ i j, (dbDisks p P i j).Contains (P.map dbValue i j) :=
  fun i j => dbDisk_contains p (P i j).1 (P i j).2

theorem maDisks_contains (p : Precision) (P : Matrix (Fin 2) (Fin 2) (ℚ × ℚ)) :
    ∀ i j, (maDisks p P i j).Contains (P.map maValue i j) :=
  fun i j => maDisk_contains p (P i j).1 (P i j).2

/-! ### Single values -/

/-- `cos 60° = 1/2` within `10⁻¹⁹`. -/
example : |Real.cos ((60 : ℚ) * Real.pi / 180) - 1 / 2| ≤ 1 / 10 ^ 19 := by
  have h := abs_cos_sub_le Precision.default 60
  have hc : |(angleDisk Precision.default 60).center.re - 1 / 2| +
      (angleDisk Precision.default 60).radius ≤ 1 / 10 ^ 19 := by decide +kernel
  have hc' : |((angleDisk Precision.default 60).center.re : ℝ) - 1 / 2| +
      ((angleDisk Precision.default 60).radius : ℝ) ≤ 1 / 10 ^ 19 := by
    have := (Rat.cast_le (K := ℝ)).2 hc
    push_cast at this
    exact this
  calc _ ≤ |Real.cos ((60 : ℚ) * Real.pi / 180) - (angleDisk Precision.default 60).center.re| +
        |((angleDisk Precision.default 60).center.re : ℝ) - 1 / 2| := abs_sub_le _ _ _
    _ ≤ _ := by linarith

/-- `10^{-6.0206/20} = 1/2` within `10⁻⁵`. -/
example : |(10 : ℝ) ^ (((-60206 / 10000 : ℚ) : ℝ) / 20) - 1 / 2| ≤ 1 / 10 ^ 5 := by
  have h := dbMagnitude_mem Precision.default (-60206 / 10000)
  have hc : 1 / 2 - 1 / 10 ^ 5 ≤ (dbMagnitude Precision.default (-60206 / 10000)).lo ∧
      (dbMagnitude Precision.default (-60206 / 10000)).hi ≤ 1 / 2 + 1 / 10 ^ 5 := by
    decide +kernel
  have h1 : (1 / 2 - 1 / 10 ^ 5 : ℝ) ≤ (dbMagnitude Precision.default (-60206 / 10000)).lo := by
    have := (Rat.cast_le (K := ℝ)).2 hc.1
    push_cast at this
    exact this
  have h2 : ((dbMagnitude Precision.default (-60206 / 10000)).hi : ℝ) ≤ 1 / 2 + 1 / 10 ^ 5 := by
    have := (Rat.cast_le (K := ℝ)).2 hc.2
    push_cast at this
    exact this
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

/-! ### The data -/

/-- A matched 6 dB pad (`DB`). -/
def padPoint : Matrix (Fin 2) (Fin 2) (ℚ × ℚ) :=
  !![(-25, 120), (-60206 / 10000, -30); (-60206 / 10000, -30), (-25, 115)]

/-- A non-passive skirt point (`DB`). -/
def skirtPoint : Matrix (Fin 2) (Fin 2) (ℚ × ℚ) :=
  !![(-1 / 2, 10), (-1, 80); (-1, 80), (-1 / 2, 10)]

/-- A point that fails passivity by about `10⁻⁴` (`DB`). -/
def nearPoint : Matrix (Fin 2) (Fin 2) (ℚ × ℚ) :=
  !![(-30188 / 10000, 40), (-3, -50); (-3, -50), (-30188 / 10000, 40)]

/-- An exactly unitary point (`MA`); `S₂₁` is written with the angle `-240°`. -/
def losslessPoint : Matrix (Fin 2) (Fin 2) (ℚ × ℚ) :=
  !![(3 / 5, 30), (4 / 5, 120); (4 / 5, -240), (3 / 5, 30)]

/-- A coarse precision: 6 terms, grid `10⁻⁶`. -/
def coarse : Precision := ⟨6, 10 ^ 6, by decide, by decide⟩

/-! ### The pad passes -/

theorem pad_pass : gainLeMargin GainOracle.twoPort 1 (dbDisks .default padPoint) = .pass := by
  decide +kernel

/-- The exact pad is passive. -/
example (v : Fin 2 → ℂ) :
    ‖WithLp.toLp 2 (padPoint.map dbValue *ᵥ v)‖ ≤ (1 : ℚ) * ‖WithLp.toLp 2 v‖ :=
  norm_mulVec_le_of_gainLeMargin (dbDisks_contains _ _) pad_pass v

theorem pad_reciprocal : reciprocityReport (1 / 10 ^ 9) (dbDisks .default padPoint) = [] := by
  decide +kernel

/-- The exact pad is reciprocal within `10⁻⁹`. -/
example (i j : Fin 2) :
    ‖padPoint.map dbValue i j - padPoint.map dbValue j i‖ ≤ ((1 / 10 ^ 9 : ℚ) : ℝ) :=
  norm_sub_le_of_reciprocityReport_eq_nil (by norm_num) (dbDisks_contains _ _) pad_reciprocal i j

/-- Exact reciprocity is undecided at any precision: the disks have positive radius. -/
example : reciprocityReport 0 (dbDisks .default padPoint) = [⟨0, 1, .undecided⟩] := by
  decide +kernel

/-! ### The skirt fails -/

theorem skirt_fail :
    gainLeMargin GainOracle.twoPort 1 (dbDisks .default skirtPoint) = .fail [1, 0] := by
  decide +kernel

/-- The exact skirt point amplifies the vector `(1, 0)`. -/
example : (1 : ℚ) * ‖WithLp.toLp 2 (⇑toComplex ∘ gaussVec (n := 2) [1, 0])‖ <
    ‖WithLp.toLp 2 (skirtPoint.map dbValue *ᵥ
      (⇑toComplex ∘ gaussVec (n := 2) [1, 0]))‖ :=
  lt_norm_mulVec_of_gainLeMargin (dbDisks_contains _ _) skirt_fail

/-! ### A narrow failure: decided at the default precision, not at a coarse one -/

theorem near_fail : (gainLeMargin GainOracle.twoPort 1 (dbDisks .default nearPoint)).isFail =
    true := by
  decide +kernel

example : gainLeMargin GainOracle.twoPort 1 (dbDisks coarse nearPoint) = .undecided := by
  decide +kernel

/-! ### The lossless point -/

example : gainLeMargin GainOracle.twoPort 1 (maDisks .default losslessPoint) = .undecided := by
  decide +kernel

theorem lossless_le :
    gainLeMargin GainOracle.twoPort (1001 / 1000) (maDisks .default losslessPoint) = .pass := by
  decide +kernel

theorem lossless_ge :
    gainGeMargin GainOracle.twoPort (999 / 1000) (maDisks .default losslessPoint) = .pass := by
  decide +kernel

/-- The exact lossless point is lossless within `0.1 %`. -/
example (v : Fin 2 → ℂ) :
    ((999 / 1000 : ℚ) : ℝ) * ‖WithLp.toLp 2 v‖ ≤ ‖WithLp.toLp 2 (losslessPoint.map maValue *ᵥ v)‖ ∧
      ‖WithLp.toLp 2 (losslessPoint.map maValue *ᵥ v)‖ ≤ ((1001 / 1000 : ℚ) : ℝ) *
        ‖WithLp.toLp 2 v‖ :=
  ⟨le_norm_mulVec_of_gainGeMargin (maDisks_contains _ _) lossless_ge v,
    norm_mulVec_le_of_gainLeMargin (maDisks_contains _ _) lossless_le v⟩

/-- `0.8 ∠ 120°` and `0.8 ∠ -240°` are the same value, within `10⁻¹⁵`. -/
example : reciprocityReport (1 / 10 ^ 15) (maDisks .default losslessPoint) = [] := by
  decide +kernel

/-! ### A one-port -/

/-- A `DB` one-port reflection `-0.1 dB ∠ 170°` is passive, and `0.1 dB ∠ 170°` is not. -/
example : gainLeMargin GainOracle.onePort 1 (!![dbDisk .default (-1 / 10) 170]) = .pass ∧
    gainLeMargin GainOracle.onePort 1 (!![dbDisk .default (1 / 10) 170]) = .fail [1] := by
  decide +kernel

/-! ### An asymmetric matrix at the zero-diagonal boundary -/

/-- The center `[[1, 1], [0, 0]]`, with radius `0`. -/
def asymDisks : Matrix (Fin 2) (Fin 2) RatDisk :=
  !![⟨1, 0⟩, ⟨1, 0⟩; ⟨0, 0⟩, ⟨0, 0⟩]

/-- The exact matrix of `asymDisks`. -/
noncomputable def asymMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  (asymDisks.map RatDisk.center).map toComplex

theorem asymDisks_contains : ∀ i j, (asymDisks i j).Contains (asymMatrix i j) := by
  intro i j
  simp only [RatDisk.Contains, asymMatrix, Matrix.map_apply, sub_self, norm_zero]
  fin_cases i <;> fin_cases j <;> simp [asymDisks]

/-- The two candidates against `g = 1`: `(1/2, 1)` gives `9/4 > 5/4`, `(-1/2, 1)` gives `1/4`. -/
example :
    let C := asymDisks.map RatDisk.center
    let v₁ : List (QuadraticAlgebra ℚ (-1) 0) := [⟨1 / 2, 0⟩, 1]
    let v₂ : List (QuadraticAlgebra ℚ (-1) 0) := [⟨-1 / 2, 0⟩, 1]
    gaussNormSq (gaussVec (n := 2) v₁) = 5 / 4 ∧
      gaussNormSq (C *ᵥ gaussVec (n := 2) v₁) = 9 / 4 ∧
      gaussNormSq (gaussVec (n := 2) v₂) = 5 / 4 ∧
      gaussNormSq (C *ᵥ gaussVec (n := 2) v₂) = 1 / 4 := by
  decide +kernel

theorem asym_fail : gainLeMargin GainOracle.twoPort 1 asymDisks = .fail [⟨1 / 2, 0⟩, 1] := by
  decide +kernel

/-- The exact matrix amplifies `(1/2, 1)`. -/
example : (1 : ℚ) * ‖WithLp.toLp 2 (⇑toComplex ∘
      gaussVec (n := 2) [⟨1 / 2, 0⟩, 1])‖ <
    ‖WithLp.toLp 2 (asymMatrix *ᵥ (⇑toComplex ∘
      gaussVec (n := 2) [⟨1 / 2, 0⟩, 1]))‖ :=
  lt_norm_mulVec_of_gainLeMargin asymDisks_contains asym_fail

theorem asym_beyond : reciprocityPair 0 asymDisks 0 1 = .beyond := by
  decide +kernel

/-- The exact matrix is not reciprocal: `0 < ‖S₁₂ - S₂₁‖`, from the entries `(0, 1)` and `(1, 0)`
only. -/
example : ((0 : ℚ) : ℝ) < ‖asymMatrix 0 1 - asymMatrix 1 0‖ :=
  lt_norm_sub_of_reciprocityPair (asymDisks_contains 0 1) (asymDisks_contains 1 0) asym_beyond

end CslibFrontierTests.ScatteringMargins
