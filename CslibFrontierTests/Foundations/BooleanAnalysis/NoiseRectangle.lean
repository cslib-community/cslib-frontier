/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.BooleanAnalysis.NoiseRectangle

/-!
# Tests for Hypercontractive Rectangle Noise Correlation

Concrete non-vacuity and automation witnesses for
`CslibFrontier.Foundations.BooleanAnalysis.NoiseRectangle`:

* Two half-cube sets `H₀ = {x : Fin 2 → Bool | x 0 = false}` and
  `H₁ = {x : Fin 2 → Bool | x 0 = true}` of exact density `1 / 2`, forming a 4-rectangle
  partition `(H₀ × H₀, H₀ × H₁, H₁ × H₀, H₁ × H₁)` of `(Fin 2 → Bool) × (Fin 2 → Bool)`.
* Exact evaluation `rectNoiseCorr (1 / 2) H₀ H₀ = 3 / 8` and `rectNoiseCorr (-1 / 2) H₀ H₀ = 1 / 8`
  vs `rectUnifProd H₀ H₀ = 1 / 4`, witnessing the independent-mask coupling identity
  (`rectNoiseCorr_eq_bernoulliAverage_combine`), the single-rectangle hypercontractive deviation
  bounds (`abs_rectNoiseCorr_sub_rectUnifProd_le`, `abs_rectNoiseCorr_sub_rectUnifProd_le_abs`),
  the entropy-weighted large-rectangle bound (`rectNoiseCorr_dev_le_negMulLog`), and the general
  rectangle-partition noise-correlation theorem (`rectPartitionNoiseCorr_bound`) both at
  `ρ = ±1 / 2` and in the genuinely nontrivial `< 1` regime `|ρ| * (d + 1) < 1 / 16`
  (`d = 2`, `ρ = ±1 / 64`, bound `3 / 4 < 1`).
* Automation witnesses (`witness_simp_api` and `witness_grind_api`) actively exercising every
  exported `@[simp]`, `@[scoped grind =]`, and `scoped grind_pattern` rule under
  `open scoped Cslib.BooleanAnalysis.NoiseRectangle`.
-/

public section

noncomputable section

open Finset Cslib.BitString Cslib.BooleanAnalysis.NoiseRectangle
open scoped BigOperators Cslib.BooleanAnalysis.NoiseRectangle

namespace Cslib.Tests.NoiseRectangle

/-! ### Concrete 4-rectangle partition of `(Fin 2 → Bool) × (Fin 2 → Bool)` -/

/-- Half-cube of `Fin 2 → Bool` with first bit `false`. -/
@[expose] def halfZero : Finset (Fin 2 → Bool) :=
  Finset.univ.filter fun x => x 0 = false

/-- Half-cube of `Fin 2 → Bool` with first bit `true`. -/
@[expose] def halfOne : Finset (Fin 2 → Bool) :=
  Finset.univ.filter fun x => x 0 = true

/-- Left side of the 4-rectangle partition indexed by `Fin 4`. -/
@[expose] def partA : Fin 4 → Finset (Fin 2 → Bool)
  | ⟨0, _⟩ => halfZero
  | ⟨1, _⟩ => halfZero
  | ⟨2, _⟩ => halfOne
  | ⟨3, _⟩ => halfOne

/-- Right side of the 4-rectangle partition indexed by `Fin 4`. -/
@[expose] def partB : Fin 4 → Finset (Fin 2 → Bool)
  | ⟨0, _⟩ => halfZero
  | ⟨1, _⟩ => halfOne
  | ⟨2, _⟩ => halfZero
  | ⟨3, _⟩ => halfOne

/-- Exact density `setDens halfZero = 1 / 2`. -/
theorem setDens_halfZero : setDens halfZero = 1 / 2 := by
  have hcard : halfZero.card = 2 := by decide
  simp only [setDens, hcard, Fintype.card_fin]
  norm_num

/-- Exact density `setDens halfOne = 1 / 2`. -/
theorem setDens_halfOne : setDens halfOne = 1 / 2 := by
  have hcard : halfOne.card = 2 := by decide
  simp only [setDens, hcard, Fintype.card_fin]
  norm_num

/-- The 4 rectangles `partA j ×ˢ partB j` are pairwise disjoint. -/
theorem pairwise_disjoint_part :
    Pairwise fun i j : Fin 4 => Disjoint (partA i ×ˢ partB i) (partA j ×ˢ partB j) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij <;>
    simp only [partA, partB, Finset.disjoint_left, Finset.mem_product, halfZero, halfOne,
      Finset.mem_filter, Finset.mem_univ, true_and] <;>
    intro p hp1 hp2 <;>
    first
    | exact Bool.false_ne_true (hp1.1.symm.trans hp2.1)
    | exact Bool.false_ne_true (hp2.1.symm.trans hp1.1)
    | exact Bool.false_ne_true (hp1.2.symm.trans hp2.2)
    | exact Bool.false_ne_true (hp2.2.symm.trans hp1.2)

/-- Exact `ρ`-correlated expectation on `halfZero × halfZero` equals `(1 + ρ) / 4`. -/
theorem rectNoiseCorr_halfZero (ρ : ℝ) : rectNoiseCorr ρ halfZero halfZero = (1 + ρ) / 4 := by
  have hind (x : Fin 2 → Bool) : indFun halfZero x = (1 + chi ℝ ({0} : Finset (Fin 2)) x) / 2 := by
    simp only [indFun, halfZero, Finset.mem_filter, Finset.mem_univ, true_and, chi_singleton]
    cases x 0 <;> norm_num [signVal]
  have hf : indFun halfZero = fun x => (1 / 2 : ℝ) * chi ℝ ∅ x + (1 / 2 : ℝ) * chi ℝ {0} x := by
    funext x
    rw [hind x, chi_empty]
    ring
  have hcoeff (S : Finset (Fin 2)) :
      fourierCoeff (indFun halfZero) S =
        if S = ∅ then (1 / 2 : ℝ) else if S = {0} then 1 / 2 else 0 := by
    rw [hf, fourierCoeff_add, fourierCoeff_const_mul, fourierCoeff_const_mul,
      fourierCoeff_chi, fourierCoeff_chi]
    by_cases h1 : S = ∅
    · subst h1
      simp only [ite_true, show ({0} : Finset (Fin 2)) ≠ ∅ by decide, ite_false,
        mul_one, mul_zero, add_zero]
    · by_cases h2 : S = {0}
      · subst h2
        simp only [h1, show (∅ : Finset (Fin 2)) ≠ {0} by decide, ite_false, ite_true,
          mul_zero, mul_one, zero_add]
      · simp only [h1, h2, eq_comm, ite_false, mul_zero, add_zero]
  rw [rectNoiseCorr, expect_mul_noiseOp_eq_sum]
  have hsum :
      ∑ S : Finset (Fin 2), ρ ^ #S * (fourierCoeff (indFun halfZero) S *
          fourierCoeff (indFun halfZero) S) =
        ∑ S ∈ ({∅, ({0} : Finset (Fin 2))} : Finset (Finset (Fin 2))),
          ρ ^ #S * (fourierCoeff (indFun halfZero) S * fourierCoeff (indFun halfZero) S) := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun S _ hS => ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hS
    rw [hcoeff S, ite_eq_right hS.1, ite_eq_right hS.2, mul_zero, mul_zero]
  rw [hsum, Finset.sum_pair (by decide : (∅ : Finset (Fin 2)) ≠ {0})]
  simp only [hcoeff, ite_true, show ({0} : Finset (Fin 2)) ≠ ∅ by decide, ite_false,
    Finset.card_empty, Finset.card_singleton, pow_zero, pow_one]
  ring

/-- Diagonal leaf subfamily `{0, 3}` of the 4-rectangle partition. -/
@[expose] def diagLeaves : Finset (Fin 4) := {0, 3}

/-- Concrete non-vacuity witness exercising exact `rectNoiseCorr (1 / 2) halfZero halfZero = 3 / 8`,
the independent-mask identity at `ρ = 1 / 2`, single-rectangle hypercontractive deviation, and
the 4-rectangle partition noise-correlation theorem at `ρ = 1 / 2` and `ρ = -1 / 2`. -/
theorem witness_concrete_rectangles :
    rectNoiseCorr (1 / 2) halfZero halfZero = 3 / 8 ∧
    rectUnifProd halfZero halfZero = 1 / 4 ∧
    rectNoiseCorr (1 / 2) halfZero halfZero =
      bernoulliAverage (1 / 2) (fun M : Fin 2 → Bool =>
        𝔼 w : {i : Fin 2 // i ∈ maskSet M} → Bool,
          𝔼 x' : {i : Fin 2 // i ∉ maskSet M} → Bool,
            𝔼 y' : {i : Fin 2 // i ∉ maskSet M} → Bool,
              indFun halfZero (combineMask (maskSet M) w x') *
                indFun halfZero (combineMask (maskSet M) w y')) ∧
    |rectNoiseCorr (1 / 2) halfZero halfZero - rectUnifProd halfZero halfZero| ≤
      Real.sqrt (setDens halfZero ^ (2 / (1 + (1 / 2 : ℝ))) - setDens halfZero ^ 2) *
        Real.sqrt (setDens halfZero ^ (2 / (1 + (1 / 2 : ℝ))) - setDens halfZero ^ 2) ∧
    |∑ j ∈ diagLeaves, rectNoiseCorr (1 / 2) (partA j) (partB j) -
      ∑ j ∈ diagLeaves, rectUnifProd (partA j) (partB j)| ≤ 16 * |(1 / 2 : ℝ)| * ((2 : ℕ) + 1 : ℝ) ∧
    |∑ j ∈ diagLeaves, rectNoiseCorr (-1 / 2) (partA j) (partB j) -
      ∑ j ∈ diagLeaves, rectUnifProd (partA j) (partB j)| ≤
      16 * |(-1 / 2 : ℝ)| * ((2 : ℕ) + 1 : ℝ) := by
  have h1 : rectNoiseCorr (1 / 2) halfZero halfZero = 3 / 8 := by
    rw [rectNoiseCorr_halfZero]
    norm_num
  have h2 : rectUnifProd halfZero halfZero = 1 / 4 := by
    rw [rectUnifProd, setDens_halfZero]
    norm_num
  have h3 := rectNoiseCorr_eq_bernoulliAverage_combine (1 / 2 : ℝ) halfZero halfZero
  have h4 := abs_rectNoiseCorr_sub_rectUnifProd_le (ρ := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) halfZero halfZero
  have h5 := rectPartitionNoiseCorr_bound (L := 4) (d := 2) (ρ := (1 / 2 : ℝ))
    (by decide) partA partB pairwise_disjoint_part diagLeaves ⟨by norm_num, by norm_num⟩
  have h6 := rectPartitionNoiseCorr_bound (L := 4) (d := 2) (ρ := (-1 / 2 : ℝ))
    (by decide) partA partB pairwise_disjoint_part diagLeaves ⟨by norm_num, by norm_num⟩
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- Concrete non-vacuity witnesses for negative-`ρ` hypercontractivity
(`abs_rectNoiseCorr_sub_rectUnifProd_le_abs` at `ρ = -1 / 2`), the entropy-weighted bound
(`rectNoiseCorr_dev_le_negMulLog` at `d = 2, ρ = 1 / 64`), and the genuinely nontrivial `< 1`
regime of `rectPartitionNoiseCorr_bound` (`|ρ| * (d + 1) = 3 / 64 < 1 / 16` at `d = 2, ρ = ±1 / 64`,
yielding upper bound `3 / 4 < 1`). -/
theorem witness_nontrivial_regime :
    rectNoiseCorr (-1 / 2) halfZero halfZero = 1 / 8 ∧
    |rectNoiseCorr (-1 / 2) halfZero halfZero - rectUnifProd halfZero halfZero| ≤
      Real.sqrt (setDens halfZero ^ (2 / (1 + |(-1 / 2 : ℝ)|)) - setDens halfZero ^ 2) *
        Real.sqrt (setDens halfZero ^ (2 / (1 + |(-1 / 2 : ℝ)|)) - setDens halfZero ^ 2) ∧
    |rectNoiseCorr (1 / 64) halfZero halfZero - rectUnifProd halfZero halfZero| ≤
      2 * |(1 / 64 : ℝ)| * Real.negMulLog (setDens halfZero * setDens halfZero) ∧
    |∑ j ∈ diagLeaves, rectNoiseCorr (1 / 64) (partA j) (partB j) -
      ∑ j ∈ diagLeaves, rectUnifProd (partA j) (partB j)| ≤ 3 / 4 ∧
    |∑ j ∈ diagLeaves, rectNoiseCorr (-1 / 64) (partA j) (partB j) -
      ∑ j ∈ diagLeaves, rectUnifProd (partA j) (partB j)| ≤ 3 / 4 := by
  have hneg : rectNoiseCorr (-1 / 2) halfZero halfZero = 1 / 8 := by
    rw [rectNoiseCorr_halfZero]
    norm_num
  have habs := abs_rectNoiseCorr_sub_rectUnifProd_le_abs (ρ := (-1 / 2 : ℝ))
    (by norm_num) halfZero halfZero
  have hlarge :
      (|(1 / 64 : ℝ)| / (2 : ℝ) ^ (2 : ℕ)) ^ 2 ≤ setDens halfZero * setDens halfZero := by
    rw [setDens_halfZero]
    norm_num
  have hnegml := rectNoiseCorr_dev_le_negMulLog (ρ := (1 / 64 : ℝ)) (d := 2)
    (by norm_num) (by norm_num) halfZero halfZero hlarge
  have hpos64 :
      |∑ j ∈ diagLeaves, rectNoiseCorr (1 / 64) (partA j) (partB j) -
        ∑ j ∈ diagLeaves, rectUnifProd (partA j) (partB j)| ≤ 3 / 4 := by
    have h := rectPartitionNoiseCorr_bound (L := 4) (d := 2) (ρ := (1 / 64 : ℝ))
      (by decide) partA partB pairwise_disjoint_part diagLeaves ⟨by norm_num, by norm_num⟩
    have hrhs : 16 * |(1 / 64 : ℝ)| * ((2 : ℕ) + 1 : ℝ) = 3 / 4 := by norm_num
    exact hrhs ▸ h
  have hneg64 :
      |∑ j ∈ diagLeaves, rectNoiseCorr (-1 / 64) (partA j) (partB j) -
        ∑ j ∈ diagLeaves, rectUnifProd (partA j) (partB j)| ≤ 3 / 4 := by
    have h := rectPartitionNoiseCorr_bound (L := 4) (d := 2) (ρ := (-1 / 64 : ℝ))
      (by decide) partA partB pairwise_disjoint_part diagLeaves ⟨by norm_num, by norm_num⟩
    have hrhs : 16 * |(-1 / 64 : ℝ)| * ((2 : ℕ) + 1 : ℝ) = 3 / 4 := by norm_num
    exact hrhs ▸ h
  exact ⟨hneg, habs, hnegml, hpos64, hneg64⟩

/-! ### Automation API witnesses (`simp` and `scoped grind`) -/

/-- Exercises every exported `@[simp]` normal-form lemma in
`Cslib.BooleanAnalysis.NoiseRectangle`. -/
theorem witness_simp_api {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : ℝ)
    (A B : Finset (ι → Bool)) (x : ι → Bool) (M : ι → Bool) (i : ι) :
    indFun (∅ : Finset (ι → Bool)) x = 0 ∧
    indFun (Finset.univ : Finset (ι → Bool)) x = 1 ∧
    setDens (∅ : Finset (ι → Bool)) = 0 ∧
    setDens (Finset.univ : Finset (ι → Bool)) = 1 ∧
    (i ∈ maskSet M ↔ M i = true) ∧
    rectUnifProd ∅ B = 0 ∧
    rectUnifProd A ∅ = 0 ∧
    rectUnifProd Finset.univ B = setDens B ∧
    rectUnifProd A Finset.univ = setDens A ∧
    rectNoiseCorr 0 A B = rectUnifProd A B ∧
    rectNoiseCorr 1 A B = setDens (A ∩ B) ∧
    rectNoiseCorr ρ ∅ B = 0 ∧
    rectNoiseCorr ρ A ∅ = 0 ∧
    rectNoiseCorr ρ Finset.univ B = setDens B ∧
    rectNoiseCorr ρ A Finset.univ = setDens A := by
  refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
    by simp, by simp, by simp, by simp, by simp, by simp⟩

/-- Exercises every exported `scoped grind` equation and `scoped grind_pattern` in
`Cslib.BooleanAnalysis.NoiseRectangle`. -/
theorem witness_grind_api {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : ℝ)
    (A B : Finset (ι → Bool)) (x : ι → Bool) (M : ι → Bool) (i : ι) :
    indFun (∅ : Finset (ι → Bool)) x = 0 ∧
    indFun (Finset.univ : Finset (ι → Bool)) x = 1 ∧
    setDens (∅ : Finset (ι → Bool)) = 0 ∧
    setDens (Finset.univ : Finset (ι → Bool)) = 1 ∧
    (i ∈ maskSet M ↔ M i = true) ∧
    0 ≤ setDens A ∧
    setDens A ≤ 1 ∧
    rectUnifProd A B = rectUnifProd B A ∧
    rectUnifProd ∅ B = 0 ∧
    rectUnifProd A ∅ = 0 ∧
    rectUnifProd Finset.univ B = setDens B ∧
    rectUnifProd A Finset.univ = setDens A ∧
    rectNoiseCorr ρ A B = rectNoiseCorr ρ B A ∧
    rectNoiseCorr 0 A B = rectUnifProd A B ∧
    rectNoiseCorr 1 A B = setDens (A ∩ B) ∧
    rectNoiseCorr ρ ∅ B = 0 ∧
    rectNoiseCorr ρ A ∅ = 0 ∧
    rectNoiseCorr ρ Finset.univ B = setDens B ∧
    rectNoiseCorr ρ A Finset.univ = setDens A := by
  have h1 : indFun (∅ : Finset (ι → Bool)) x = 0 := by grind
  have h2 : indFun (Finset.univ : Finset (ι → Bool)) x = 1 := by grind
  have h3 : setDens (∅ : Finset (ι → Bool)) = 0 := by grind
  have h4 : setDens (Finset.univ : Finset (ι → Bool)) = 1 := by grind
  have h5 : (i ∈ maskSet M ↔ M i = true) := by grind
  have h6 : 0 ≤ setDens A := by grind
  have h7 : setDens A ≤ 1 := by grind
  have h8 : rectUnifProd A B = rectUnifProd B A := by grind
  have h9 : rectUnifProd ∅ B = 0 := by grind
  have h10 : rectUnifProd A ∅ = 0 := by grind
  have h11 : rectUnifProd Finset.univ B = setDens B := by grind
  have h12 : rectUnifProd A Finset.univ = setDens A := by grind
  have h13 : rectNoiseCorr ρ A B = rectNoiseCorr ρ B A := by grind
  have h14 : rectNoiseCorr 0 A B = rectUnifProd A B := by grind
  have h15 : rectNoiseCorr 1 A B = setDens (A ∩ B) := by grind
  have h16 : rectNoiseCorr ρ ∅ B = 0 := by grind
  have h17 : rectNoiseCorr ρ A ∅ = 0 := by grind
  have h18 : rectNoiseCorr ρ Finset.univ B = setDens B := by grind
  have h19 : rectNoiseCorr ρ A Finset.univ = setDens A := by grind
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩

end Cslib.Tests.NoiseRectangle
