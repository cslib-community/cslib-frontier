/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Automata.Weighted.OmegaContinuous
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Tactic.NormNum

/-!
# Tests for ω-continuous semirings, full Kleene star, and normalized `ε`-automata

Exercises `Cslib.Automata.Weighted` under full-star semantics:

1. Over `ℕ∞`, `Series.fullStar Series.one [] = ⊤` (`∞`), separating full star from proper star
   `Series.kstar Series.one [] = 1`.
2. Over `ℕ∞`, non-proper `(Series.one + Series.letter true)` has `fullStar` equal to `⊤` at both
   `[]` and `[true]`.
3. Over `ℝ≥0∞`, `Series.fullStar ((1 / 2) • Series.one) [] = 2`.
4. Over `ℕ∞` and `ℝ≥0∞`, `EpsRep` with nontrivial `ε`-cycles computes `matrixFullStar` of `muNil`.
5. `Rep.normalizeWithNil` realizes non-proper `Rep` everywhere, including at `ε` (`[]`), in
   contrast with `Rep.normalize`.
6. Over `BoolSemiring`, `Series.fullStar` matches `Language.kstar` under `Series.supportLang`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Automata.WeightedFullStar

open Cslib.Automata.Weighted Matrix
open scoped Computability ENNReal

private theorem sum_unit {α : Type*} [AddCommMonoid α] (f : Unit → α) :
    ∑ x : Unit, f x = f () :=
  Finset.sum_eq_single () (fun x _ hx => absurd (Subsingleton.elim x ()) hx)
    (fun h => absurd (Finset.mem_univ ()) h)

/-- Over `ℕ∞`, full star of `Series.one` at `ε` is `⊤` (`∞`), whereas proper star gives `1`. -/
example :
    Series.fullStar (Series.one : Series ℕ∞ Bool) [] = ⊤ ∧
      Series.kstar (Series.one : Series ℕ∞ Bool) [] = 1 ∧
      Series.fullStar (Series.one : Series ℕ∞ Bool) [] ≠
        Series.kstar (Series.one : Series ℕ∞ Bool) [] := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Series.fullStar_nil]
    exact scalarStar_enat_one
  · exact Series.kstar_nil _
  · rw [Series.fullStar_nil, scalarStar_enat_one, Series.kstar_nil]
    exact ENat.top_ne_one

/-- Over `ℕ∞`, `(1 + a)*` evaluates to `⊤` at both `ε` and `[true]`. -/
example :
    let f : Series ℕ∞ Bool := Series.one + Series.letter true
    Series.fullStar f [] = ⊤ ∧ Series.fullStar f [true] = ⊤ := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [Series.fullStar_nil]
    have hnil : (Series.one + Series.letter true : Series ℕ∞ Bool) [] = 1 := by
      simp [Series.one, Series.letter]
    rw [hnil]
    exact scalarStar_enat_one
  · rw [Series.fullStar_eq_mul_kstar]
    have hnil : (Series.one + Series.letter true : Series ℕ∞ Bool) [] = 1 := by
      simp [Series.one, Series.letter]
    rw [hnil, scalarStar_enat_one, Series.smul_mul, Series.one_mul, Pi.smul_apply, smul_eq_mul,
      Series.kstar_cons, List.length_nil, zero_add, Finset.sum_range_one, List.take_zero,
      List.drop_zero, Series.kstar_nil, mul_one, Series.mul_const_one]
    have htrue : Series.ne (Series.one + Series.letter true : Series ℕ∞ Bool) [true] = 1 := by
      simp only [Series.ne, List.cons_ne_nil, ↓reduceIte, Pi.add_apply, Series.one, Series.letter]
      rw [zero_add]
    rw [htrue, one_mul, ENat.top_mul ENat.top_ne_zero]

private theorem scalarStar_ennreal_half : scalarStar ((1 / 2 : ℝ≥0∞)) = 2 := by
  set s := scalarStar (1 / 2 : ℝ≥0∞)
  have hhalf_left : (1 / 2 : ℝ≥0∞) * 2 = 1 := by
    rw [one_div]
    exact ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofNat_ne_top
  have hle : s ≤ 2 :=
    simpa only [mul_one] using
      scalarStar_mul_le_of_mul_add_le (a := (1 / 2 : ℝ≥0∞)) (b := 1) (x := 2)
        (by rw [hhalf_left, one_add_one_eq_two])
  have hfix : 1 + (1 / 2 : ℝ≥0∞) * s = s := one_add_mul_scalarStar _
  have hmul : 2 + s = s + s := by
    have h2 : 2 * (1 + (1 / 2 : ℝ≥0∞) * s) = 2 * s := congrArg (2 * ·) hfix
    rw [mul_add, mul_one, ← mul_assoc] at h2
    have hhalf : (2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) = 1 := by
      rw [one_div]
      exact ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top
    rw [hhalf, one_mul, two_mul] at h2
    exact h2
  have hs_ne : s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofNat_ne_top hle
  exact ((ENNReal.add_left_inj hs_ne).1 hmul).symm

/-- Over `ℝ≥0∞`, `Series.fullStar ((1 / 2) • Series.one) [] = 2`. -/
example : Series.fullStar ((1 / 2 : ℝ≥0∞) • Series.one : Series ℝ≥0∞ Bool) [] = 2 := by
  rw [Series.fullStar_nil]
  have hnil : ((1 / 2 : ℝ≥0∞) • Series.one : Series ℝ≥0∞ Bool) [] = 1 / 2 := by
    simp only [Pi.smul_apply, Series.one, ↓reduceIte, smul_eq_mul, mul_one]
  rw [hnil]
  exact scalarStar_ennreal_half

/-- A 1-state `EpsRep` with a unit `ε`-loop over `ℕ∞` produces `⊤` at `ε`. -/
example :
    let r : EpsRep ℕ∞ Bool Unit := ⟨1, 1, fun _ => 0, 1⟩
    r.series [] = ⊤ := by
  dsimp only
  rw [EpsRep.series_eq_elimEps, Rep.series, Rep.tail]
  dsimp only [EpsRep.elimEps]
  have hstar : matrixFullStar (1 : Matrix Unit Unit ℕ∞) () () = ⊤ := by
    rw [matrixFullStar, Matrix.of_apply]
    have heq : (fun n : ℕ => ((1 : Matrix Unit Unit ℕ∞) ^ n) () ()) = fun n => (1 : ℕ∞) ^ n :=
      funext fun n => by simp only [one_pow, Matrix.one_apply_eq]
    rw [heq]
    exact scalarStar_enat_one
  simp only [dotProduct, Matrix.vecMul, sum_unit, Pi.one_apply, mul_one, one_mul, hstar]

/-- A 1-state `EpsRep` with a `(1 / 2)` `ε`-loop over `ℝ≥0∞` produces `2` at `ε`. -/
example :
    let r : EpsRep ℝ≥0∞ Bool Unit := ⟨1, Matrix.of fun _ _ => (1 / 2 : ℝ≥0∞), fun _ => 0, 1⟩
    r.series [] = 2 := by
  dsimp only
  rw [EpsRep.series_eq_elimEps, Rep.series, Rep.tail]
  dsimp only [EpsRep.elimEps]
  have hpow (n : ℕ) :
      ((Matrix.of fun (_ _ : Unit) => (1 / 2 : ℝ≥0∞)) ^ n) () () = (1 / 2 : ℝ≥0∞) ^ n := by
    induction n with
    | zero => simp only [pow_zero, Matrix.one_apply_eq]
    | succ n ih =>
      simp only [pow_succ, Matrix.mul_apply, sum_unit, Matrix.of_apply, ih]
  have hstar : matrixFullStar (Matrix.of fun (_ _ : Unit) => (1 / 2 : ℝ≥0∞)) () () = 2 := by
    rw [matrixFullStar, Matrix.of_apply]
    have heq :
        (fun n : ℕ => ((Matrix.of fun (_ _ : Unit) => (1 / 2 : ℝ≥0∞)) ^ n) () ()) =
          fun n => (1 / 2 : ℝ≥0∞) ^ n := funext hpow
    rw [heq]
    exact scalarStar_ennreal_half
  simp only [dotProduct, Matrix.vecMul, sum_unit, Pi.one_apply, mul_one, one_mul, hstar]

/-- `Rep.normalizeWithNil` is normalized and matches a non-proper `Rep` at `ε` and nonempty words,
unlike `Rep.normalize`, which returns `0` at `ε`. -/
example :
    let r : Rep ℕ∞ Bool Unit :=
      ⟨fun _ => 2, fun b => if b then Matrix.of fun _ _ => 3 else 0, fun _ => 5⟩
    r.normalizeWithNil.IsNormalized none (some none) ∧
      r.normalizeWithNil.series [] = 10 ∧
      r.normalizeWithNil.series [true] = 30 ∧
      r.normalizeWithNil.series [false] = 0 ∧
      r.normalize.series [] = 0 := by
  dsimp only
  refine ⟨Rep.normalizeWithNil_isNormalized _, ?_, ?_, ?_, ?_⟩
  · rw [Rep.normalizeWithNil_series]
    simp only [Rep.series, Rep.tail, dotProduct, sum_unit]
    have h2 : ((2 : ℕ) : ℕ∞) = 2 := Nat.cast_ofNat
    have h5 : ((5 : ℕ) : ℕ∞) = 5 := Nat.cast_ofNat
    have h10 : ((10 : ℕ) : ℕ∞) = 10 := Nat.cast_ofNat
    rw [← h2, ← h5, ← h10, ← Nat.cast_mul]
  · rw [Rep.normalizeWithNil_series]
    simp only [Rep.series, Rep.tail, dotProduct, Matrix.mulVec, sum_unit]
    rw [if_pos rfl, Matrix.of_apply]
    have h2 : ((2 : ℕ) : ℕ∞) = 2 := Nat.cast_ofNat
    have h3 : ((3 : ℕ) : ℕ∞) = 3 := Nat.cast_ofNat
    have h5 : ((5 : ℕ) : ℕ∞) = 5 := Nat.cast_ofNat
    have h30 : ((30 : ℕ) : ℕ∞) = 30 := Nat.cast_ofNat
    rw [← h2, ← h3, ← h5, ← h30, ← Nat.cast_mul, ← Nat.cast_mul]
  · rw [Rep.normalizeWithNil_series]
    simp only [Rep.series, Rep.tail, dotProduct, Matrix.mulVec, sum_unit]
    rw [if_neg Bool.false_ne_true, Matrix.zero_apply, mul_zero, mul_zero]
  · rw [Rep.normalize_series]
    simp only [Series.ne, ↓reduceIte]

/-- Over `BoolSemiring`, `Series.fullStar` agrees with Mathlib's `Language` Kleene star. -/
example (f : Series BoolSemiring Bool) :
    Series.supportLang (Series.fullStar f) = (Series.supportLang f)∗ := by
  rw [Series.fullStar_boolSemiring, Series.supportLang_kstar]

end CslibFrontierTests.Computability.Automata.WeightedFullStar
