/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Probability.BernsteinUniform
public import CslibFrontier.Probability.FDivergence
-- `stdFDiv` is not `@[expose]`, so `import all` is used solely to prove the full-generality
-- sharpness finding `stdFDiv_mono_gen_without_isStdFDivGen_right` on arbitrary (possibly infinite)
-- discrete types `X`.
import all CslibFrontier.Probability.FDivergence
import CslibFrontier.Probability.FDivergence.Perspective
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hypothesis-Tightness Counterexamples: Probability Bounds

Kernel-checked necessity counterexamples and sharpness findings for the flagship probability
theorems in:

* `CslibFrontier.Probability.BernsteinUniform` (`ProbabilityTheory.card_filter_sum_ge_le_bernstein`)
* `CslibFrontier.Probability.FDivergence` (`Cslib.Probability.PMF.stdFDiv_mono_gen`)

## Mapping from flagship theorems to counterexamples & sharpness findings

* `ProbabilityTheory.card_filter_sum_ge_le_bernstein`:
  * Drop `hmean : ∀ i, 𝔼 g, f i g ≤ 0`: `bernstein_drop_mean_nonpos` (constant `1` on `Fin 1`).
  * Drop `hupper : ∀ i g, f i g ≤ b`: `bernstein_drop_upper_bound` (zero-mean spike on `Fin 5`
    with `b = 0`, `s2 = 4`, `ε = 4`).
  * Drop `hvar : ∀ i, 𝔼 g, f i g ^ 2 ≤ s2 i`: `bernstein_drop_var_bound` (Rademacher `±1` on `Bool`
    with `s2 = 0`, `b = 1`, `ε = 1`).
  * Drop `hε : 0 ≤ ε`: `bernstein_drop_eps_nonneg` (`f = 0`, `b = 0`, `s2 = 1`, `ε = -1`).
  * Sharpness finding for `hb : 0 ≤ b` and `hσ : ∀ i, 0 ≤ s2 i`:
    `bernstein_without_b_and_s2_nonneg` proves both are genuinely redundant (`0 ≤ s2 i` follows
    from `0 ≤ 𝔼 f^2 ≤ s2`, and `b < 0` forces `∑ i, f i (θ i) < 0 ≤ ε` on nonempty `ι` and exact
    equality/zero on empty `ι`).
* `Cslib.Probability.PMF.stdFDiv_mono_gen`:
  * Drop `hf : IsStdFDivGen f`: `stdFDiv_mono_gen_drop_isStdFDivGen_left`
    (`f t = if t = 1 then -1 else 0`, `g = 0`, `c = 1`, disjoint point masses on `Bool`).
  * Drop `hfg : ∀ t, 0 < t → f t ≤ c * g t`: `stdFDiv_mono_gen_drop_pointwise`
    (`f = 2 * tvGen`, `g = tvGen`, `c = 1`, disjoint point masses on `Bool`).
  * Sharpness finding for `hc : 0 ≤ c`: `stdFDiv_mono_gen_without_c_nonneg` proves `hc` is
    genuinely redundant (`c < 0` squeezes convex `f, g` between supporting lines at `1`, forcing
    both to be affine through `(1, 0)` and hence `stdFDiv f = stdFDiv g = 0`).
  * Sharpness finding for `hg : IsStdFDivGen g`: `stdFDiv_mono_gen_without_isStdFDivGen_right`
    proves `hg` is genuinely redundant (`stdFDivTerm f ≤ c * stdFDivTerm g` still holds at both
    boundary limits via `tendsto_fDivZeroLim`/`tendsto_fDivRecSlope`, and `f`'s supporting line
    keeps the negative part of `g` summable).
-/

set_option linter.privateModule false

public section

namespace CslibFrontierTests.HypothesisTightness

open Finset Real
open scoped BigOperators ENNReal

/-! ### Bernstein's inequality for uniform tuples (`BernsteinUniform.lean`) -/

/-- Necessity of `hmean : ∀ i, 𝔼 g, f i g ≤ 0` in
`ProbabilityTheory.card_filter_sum_ge_le_bernstein`: for constant `f _ _ = 1`, `b = 1`, `s2 _ = 1`,
and `ε = 1` on `Fin 1 → Fin 1`, all other hypotheses hold while `1 > exp (-3 / 8) * 1`. -/
theorem bernstein_drop_mean_nonpos :
    ∃ (f : Fin 1 → Fin 1 → ℝ) (b ε : ℝ) (s2 : Fin 1 → ℝ),
      0 ≤ b ∧ (∀ i, 0 ≤ s2 i) ∧ 0 ≤ ε ∧ (∀ i g, f i g ≤ b) ∧
      (∀ i, 𝔼 g, f i g ^ 2 ≤ s2 i) ∧ ¬ (∀ i, 𝔼 g, f i g ≤ 0) ∧
      ¬ ((#{θ : Fin 1 → Fin 1 | ε ≤ ∑ i, f i (θ i)} : ℝ) ≤
          exp (-ε ^ 2 / (2 * ((∑ i, s2 i) + b * ε / 3))) * Fintype.card (Fin 1 → Fin 1)) := by
  let f : Fin 1 → Fin 1 → ℝ := fun _ _ => 1
  let s2 : Fin 1 → ℝ := fun _ => 1
  refine ⟨f, 1, 1, s2, zero_le_one, fun _ => zero_le_one, zero_le_one, fun _ _ => le_rfl,
    fun _ => by simp only [f, s2, Finset.expect_const, Finset.univ_nonempty, one_pow, le_refl],
    fun hm => by
      have h0 := hm 0
      simp only [f, Finset.expect_const, Finset.univ_nonempty] at h0
      linarith, ?_⟩
  have hcard : #{θ : Fin 1 → Fin 1 | (1 : ℝ) ≤ ∑ i, f i (θ i)} = 1 := by
    have hfilt : (Finset.univ.filter fun θ : Fin 1 → Fin 1 => (1 : ℝ) ≤ ∑ i, f i (θ i)) =
        Finset.univ := by
      ext θ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, Fin.sum_univ_one, le_refl]
    rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, one_pow]
  rw [hcard, Fintype.card_fun, Fintype.card_fin]
  simp only [s2, Fin.sum_univ_one, Nat.cast_one, one_pow, mul_one]
  have hexp : exp (-1 / (2 * (1 + 1 * 1 / 3))) < 1 :=
    Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

/-- Necessity of `hupper : ∀ i g, f i g ≤ b` in
`ProbabilityTheory.card_filter_sum_ge_le_bernstein`: on `Fin 1 → Fin 5`, the zero-mean skewed
variable taking `4` at `0` and `-1` elsewhere has variance `4` (`s2 = 4`, `b = 0`, `ε = 4`), giving
tail count `1 > exp (-2) * 5`. -/
theorem bernstein_drop_upper_bound :
    ∃ (f : Fin 1 → Fin 5 → ℝ) (b ε : ℝ) (s2 : Fin 1 → ℝ),
      0 ≤ b ∧ (∀ i, 0 ≤ s2 i) ∧ 0 ≤ ε ∧ (∀ i, 𝔼 g, f i g ≤ 0) ∧
      (∀ i, 𝔼 g, f i g ^ 2 ≤ s2 i) ∧ ¬ (∀ i g, f i g ≤ b) ∧
      ¬ ((#{θ : Fin 1 → Fin 5 | ε ≤ ∑ i, f i (θ i)} : ℝ) ≤
          exp (-ε ^ 2 / (2 * ((∑ i, s2 i) + b * ε / 3))) * Fintype.card (Fin 1 → Fin 5)) := by
  let f : Fin 1 → Fin 5 → ℝ := fun _ g => if g = 0 then 4 else -1
  let s2 : Fin 1 → ℝ := fun _ => 4
  have hmean : ∀ i, 𝔼 g, f i g ≤ 0 := fun _ => by
    rw [Finset.expect_eq_sum_div_card]
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_five, f]
    norm_num
  have hvar : ∀ i, 𝔼 g, f i g ^ 2 ≤ s2 i := fun _ => by
    rw [Finset.expect_eq_sum_div_card]
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_five, f, s2]
    norm_num
  refine ⟨f, 0, 4, s2, le_rfl, fun _ => by norm_num [s2], by norm_num, hmean, hvar,
    fun hu => by
      have h0 := hu 0 0
      simp only [f, ↓reduceIte] at h0
      linarith, ?_⟩
  have hcard : #{θ : Fin 1 → Fin 5 | (4 : ℝ) ≤ ∑ i, f i (θ i)} = 1 := by
    have hfilt : (Finset.univ.filter fun θ : Fin 1 → Fin 5 => (4 : ℝ) ≤ ∑ i, f i (θ i)) =
        {fun _ => 0} := by
      ext θ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.sum_univ_one, f]
      constructor
      · intro h
        by_cases h0 : θ 0 = 0
        · funext i
          fin_cases i
          exact h0
        · simp only [h0, ↓reduceIte] at h
          linarith
      · rintro rfl
        simp only [↓reduceIte, le_refl]
    rw [hfilt, Finset.card_singleton]
  rw [hcard, Fintype.card_fun]
  simp only [s2, Fin.sum_univ_one, Fintype.card_fin, pow_one, Nat.cast_one, Nat.cast_ofNat]
  have he : (5 / 2 : ℝ) < exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he2 : (5 : ℝ) < exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  have hlt : exp (-4 ^ 2 / (2 * (4 + 0 * 4 / 3))) * 5 < 1 := by
    rw [show (-4 ^ 2 / (2 * (4 + 0 * 4 / 3)) : ℝ) = -2 by norm_num, Real.exp_neg,
      inv_mul_lt_iff₀ (Real.exp_pos 2), mul_one]
    exact he2
  linarith

/-- Necessity of `hvar : ∀ i, 𝔼 g, f i g ^ 2 ≤ s2 i` in
`ProbabilityTheory.card_filter_sum_ge_le_bernstein`: for a Rademacher `±1` coordinate on
`Fin 1 → Bool` with `b = 1`, `s2 = 0`, and `ε = 1`, all other hypotheses hold while
`1 > exp (-3 / 2) * 2`. -/
theorem bernstein_drop_var_bound :
    ∃ (f : Fin 1 → Bool → ℝ) (b ε : ℝ) (s2 : Fin 1 → ℝ),
      0 ≤ b ∧ (∀ i, 0 ≤ s2 i) ∧ 0 ≤ ε ∧ (∀ i, 𝔼 g, f i g ≤ 0) ∧
      (∀ i g, f i g ≤ b) ∧ ¬ (∀ i, 𝔼 g, f i g ^ 2 ≤ s2 i) ∧
      ¬ ((#{θ : Fin 1 → Bool | ε ≤ ∑ i, f i (θ i)} : ℝ) ≤
          exp (-ε ^ 2 / (2 * ((∑ i, s2 i) + b * ε / 3))) * Fintype.card (Fin 1 → Bool)) := by
  let f : Fin 1 → Bool → ℝ := fun _ g => if g then 1 else -1
  let s2 : Fin 1 → ℝ := fun _ => 0
  have hmean : ∀ i, 𝔼 g, f i g ≤ 0 := fun _ => by
    rw [Finset.expect_eq_sum_div_card]
    simp only [Finset.card_univ, Fintype.card_bool, Nat.cast_ofNat, Fintype.sum_bool, f]
    norm_num
  refine ⟨f, 1, 1, s2, zero_le_one, fun _ => le_rfl, zero_le_one, hmean,
    fun _ g => by cases g <;> norm_num [f],
    fun hv => by
      have h0 := hv 0
      rw [Finset.expect_eq_sum_div_card] at h0
      simp only [Finset.card_univ, Fintype.card_bool, Nat.cast_ofNat, Fintype.sum_bool, f, s2] at h0
      norm_num at h0, ?_⟩
  have hcard : #{θ : Fin 1 → Bool | (1 : ℝ) ≤ ∑ i, f i (θ i)} = 1 := by
    have hfilt : (Finset.univ.filter fun θ : Fin 1 → Bool => (1 : ℝ) ≤ ∑ i, f i (θ i)) =
        {fun _ => true} := by
      ext θ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.sum_univ_one, f]
      constructor
      · intro h
        cases h0 : θ 0
        · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
          linarith
        · funext i
          fin_cases i
          exact h0
      · rintro rfl
        simp only [↓reduceIte, le_refl]
    rw [hfilt, Finset.card_singleton]
  rw [hcard, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  simp only [s2, Fin.sum_univ_one, Nat.cast_one, pow_one, Nat.cast_ofNat]
  have he : (2 : ℝ) < exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he3 : (4 : ℝ) < exp 3 := by
    rw [show (3 : ℝ) = 1 + (1 + 1) by norm_num, Real.exp_add, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  have hlt : exp (-1 ^ 2 / (2 * (0 + 1 * 1 / 3))) * 2 < 1 := by
    rw [show (-1 ^ 2 / (2 * (0 + 1 * 1 / 3)) : ℝ) = -(3 / 2) by norm_num, Real.exp_neg,
      inv_mul_lt_iff₀ (Real.exp_pos (3 / 2)), mul_one]
    have hsq : exp (3 / 2) * exp (3 / 2) = exp 3 := by
      rw [← Real.exp_add]
      norm_num
    nlinarith [Real.exp_pos (3 / 2)]
  linarith

/-- Necessity of `hε : 0 ≤ ε` in `ProbabilityTheory.card_filter_sum_ge_le_bernstein`: for `f = 0`,
`b = 0`, `s2 = 1`, and `ε = -1` on `Fin 1 → Fin 1`, all other hypotheses hold while
`1 > exp (-1 / 2) * 1`. -/
theorem bernstein_drop_eps_nonneg :
    ∃ (f : Fin 1 → Fin 1 → ℝ) (b ε : ℝ) (s2 : Fin 1 → ℝ),
      0 ≤ b ∧ (∀ i, 0 ≤ s2 i) ∧ (∀ i, 𝔼 g, f i g ≤ 0) ∧ (∀ i g, f i g ≤ b) ∧
      (∀ i, 𝔼 g, f i g ^ 2 ≤ s2 i) ∧ ¬ (0 ≤ ε) ∧
      ¬ ((#{θ : Fin 1 → Fin 1 | ε ≤ ∑ i, f i (θ i)} : ℝ) ≤
          exp (-ε ^ 2 / (2 * ((∑ i, s2 i) + b * ε / 3))) * Fintype.card (Fin 1 → Fin 1)) := by
  let f : Fin 1 → Fin 1 → ℝ := fun _ _ => 0
  let s2 : Fin 1 → ℝ := fun _ => 1
  refine ⟨f, 0, -1, s2, le_rfl, fun _ => zero_le_one,
    fun _ => by simp only [f, Finset.expect_const, Finset.univ_nonempty, le_refl],
    fun _ _ => le_rfl,
    fun _ => by simp only [f, s2, Finset.expect_const, Finset.univ_nonempty, sq, mul_zero,
      zero_le_one],
    by norm_num, ?_⟩
  have hcard : #{θ : Fin 1 → Fin 1 | (-1 : ℝ) ≤ ∑ i, f i (θ i)} = 1 := by
    have hfilt : (Finset.univ.filter fun θ : Fin 1 → Fin 1 => (-1 : ℝ) ≤ ∑ i, f i (θ i)) =
        Finset.univ := by
      ext θ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, Fin.sum_univ_one]
      norm_num
    rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, one_pow]
  rw [hcard, Fintype.card_fun, Fintype.card_fin]
  simp only [s2, Fin.sum_univ_one, Nat.cast_one, one_pow, mul_one]
  have hexp : exp (-(-1) ^ 2 / (2 * (1 + 0 * -1 / 3))) < 1 :=
    Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

/-- Sharpness finding: both `hb : 0 ≤ b` and `hσ : ∀ i, 0 ≤ s2 i` in
`ProbabilityTheory.card_filter_sum_ge_le_bernstein` are genuinely redundant. `0 ≤ s2 i` follows
directly from `0 ≤ 𝔼 g, f i g ^ 2 ≤ s2 i`; if `b < 0`, then on nonempty `ι` every tuple has sum
`≤ |ι| * b < 0 ≤ ε` so the LHS is `0`, while on empty `ι` the sum is `0` and the bound holds for
both `ε = 0` (`1 ≤ 1`) and `ε > 0` (`0 ≤ RHS`). -/
theorem bernstein_without_b_and_s2_nonneg {ι G : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    [Fintype G] [Nonempty G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
    (f : ι → G → ℝ) {b ε : ℝ} {s2 : ι → ℝ}
    (hε : 0 ≤ ε) (hmean : ∀ i, 𝔼 g, f i g ≤ 0)
    (hupper : ∀ i g, f i g ≤ b) (hvar : ∀ i, 𝔼 g, f i g ^ 2 ≤ s2 i) :
    (#{θ : ι → G | ε ≤ ∑ i, f i (θ i)} : ℝ) ≤
      exp (-ε ^ 2 / (2 * ((∑ i, s2 i) + b * ε / 3))) * Fintype.card (ι → G) := by
  have hσ : ∀ i, 0 ≤ s2 i := fun i =>
    (Finset.expect_nonneg fun g _ => sq_nonneg (f i g)).trans (hvar i)
  rcases le_or_gt 0 b with hb | hb
  · exact ProbabilityTheory.card_filter_sum_ge_le_bernstein f hb hσ hε hmean hupper hvar
  · rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
    · rcases hε.eq_or_lt with rfl | hε_pos
      · simp only [zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero, one_mul]
        exact_mod_cast (Finset.card_filter_le Finset.univ _)
      · have hemp : (Finset.univ.filter fun θ : ι → G => ε ≤ ∑ i, f i (θ i)) = ∅ := by
          ext θ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
            Finset.univ_eq_empty, Finset.sum_empty, not_le]
          exact hε_pos
        rw [hemp, Finset.card_empty, Nat.cast_zero]
        positivity
    · have hemp : (Finset.univ.filter fun θ : ι → G => ε ≤ ∑ i, f i (θ i)) = ∅ := by
        ext θ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_le]
        have hsum : ∑ i : ι, f i (θ i) ≤ (Fintype.card ι : ℝ) * b := by
          calc ∑ i : ι, f i (θ i)
              ≤ ∑ _i : ι, b := Finset.sum_le_sum fun i _ => hupper i (θ i)
            _ = (Fintype.card ι : ℝ) * b := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
        nlinarith
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      positivity

/-! ### Standard Csiszár `f`-divergence monotonicity (`FDivergence.lean`) -/

open Cslib.Probability.PMF

private lemma isStdFDivGen_zero : IsStdFDivGen (fun _ : ℝ => (0 : ℝ)) where
  convexOn := convexOn_const 0 (convex_Ioi 0)
  map_one := rfl

private lemma isStdFDivGen_tvGen : IsStdFDivGen tvGen where
  convexOn := isFDivGen_tvGen.convexOn.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)
  map_one := by simp only [tvGen, sub_self, abs_zero, zero_div]

private lemma fDivZeroLim_tvGen : fDivZeroLim tvGen = ((1 / 2 : ℝ) : EReal) := by
  refine fDivZeroLim_eq_of_tendsto isStdFDivGen_tvGen.convexOn ?_
  refine EReal.tendsto_coe.mpr ?_
  have hc : Continuous tvGen := ((continuous_id.sub continuous_const).abs).div_const 2
  have ht := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simpa only [tvGen, zero_sub, abs_neg, abs_one] using ht

private lemma fDivRecSlope_tvGen : fDivRecSlope tvGen = ((1 / 2 : ℝ) : EReal) := by
  refine fDivRecSlope_eq_of_tendsto isStdFDivGen_tvGen.convexOn ?_
  refine EReal.tendsto_coe.mpr ?_
  have h1 : Filter.Tendsto (fun t : ℝ => (1 - 1 / t) / 2) Filter.atTop
      (nhds ((1 - 0) / 2)) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop Filter.tendsto_id)).div_const 2
  rw [sub_zero] at h1
  refine h1.congr' ((Filter.eventually_gt_atTop (1 : ℝ)).mono fun t ht => ?_)
  have ht0 : 0 < t := zero_lt_one.trans ht
  simp only [tvGen, abs_of_pos (sub_pos.mpr ht)]
  field_simp [ht0.ne']

/-- Necessity of `hf : IsStdFDivGen f` in `stdFDiv_mono_gen`: taking
`f t = if t = 1 then -1 else 0`, `g = 0`, and `c = 1`, we have `IsStdFDivGen g`, `0 ≤ c`, and
`∀ t > 0, f t ≤ c * g t`, yet on disjoint point masses `PMF.pure true` and `PMF.pure false` we get
`stdFDiv f p q = ⊤ > 0`. -/
theorem stdFDiv_mono_gen_drop_isStdFDivGen_left :
    ∃ (f g : ℝ → ℝ) (c : ℝ) (p q : _root_.PMF Bool),
      IsStdFDivGen g ∧ 0 ≤ c ∧ (∀ t, 0 < t → f t ≤ c * g t) ∧ ¬ IsStdFDivGen f ∧
      ¬ (stdFDiv f p q ≤ (c : EReal) * stdFDiv g p q) := by
  let f : ℝ → ℝ := fun t => if t = 1 then -1 else 0
  let g : ℝ → ℝ := fun _ => 0
  let p : _root_.PMF Bool := _root_.PMF.pure true
  let q : _root_.PMF Bool := _root_.PMF.pure false
  have hf_rec : fDivRecSlope f = ⊤ := by
    rw [fDivRecSlope]
    match hS : (⨆ t : Set.Ioi (1 : ℝ), (((f t.val - f 1) / (t.val - 1) : ℝ) : EReal)) with
    | ⊤ => rfl
    | ⊥ =>
      have hle := le_iSup (fun t : Set.Ioi (1 : ℝ) => (((f t.val - f 1) / (t.val - 1) : ℝ) : EReal))
        ⟨2, one_lt_two⟩
      rw [hS] at hle
      exact absurd hle (not_le.mpr (EReal.bot_lt_coe _))
    | (r : ℝ) =>
      let M : ℝ := max r 0 + 1
      have hM_pos : 0 < M := by positivity
      have ht1 : (1 : ℝ) < 1 + 1 / M := by linarith [one_div_pos.mpr hM_pos]
      have hne : (1 + 1 / M : ℝ) ≠ 1 := ht1.ne'
      have hle := le_iSup (fun t : Set.Ioi (1 : ℝ) => (((f t.val - f 1) / (t.val - 1) : ℝ) : EReal))
        ⟨1 + 1 / M, ht1⟩
      rw [hS] at hle
      have hval : (f (1 + 1 / M) - f 1) / ((1 + 1 / M) - 1) = M := by
        simp only [f, hne, ↓reduceIte, add_sub_cancel_left]
        field_simp [hM_pos.ne']
        norm_num
      rw [hval] at hle
      have hrM : M ≤ r := EReal.coe_le_coe_iff.mp hle
      linarith [le_max_left r 0]
  have hg_div : stdFDiv g p q = 0 := by
    rw [stdFDiv_eq_sum]
    have h0 : fDivZeroLim g = 0 :=
      fDivZeroLim_eq_of_tendsto isStdFDivGen_zero.convexOn
        (EReal.tendsto_coe.mpr tendsto_const_nhds)
    have hr : fDivRecSlope g = 0 :=
      fDivRecSlope_eq_of_tendsto isStdFDivGen_zero.convexOn
        (by simpa only [g, zero_div, EReal.coe_zero] using
          (EReal.tendsto_coe.mpr (tendsto_const_nhds : Filter.Tendsto (fun _ : ℝ => (0 : ℝ))
            Filter.atTop (nhds 0))))
    simp only [Fintype.sum_bool, p, q, _root_.PMF.pure_apply, ↓reduceIte, Bool.false_eq_true,
      Bool.true_eq_false, stdFDivTerm_zero_right _ one_ne_zero,
      stdFDivTerm_zero_left _ one_ne_zero, hr, h0, mul_zero, add_zero]
  have hf_div : stdFDiv f p q = ⊤ := by
    rw [stdFDiv_eq_sum, Fintype.sum_bool]
    simp only [p, q, _root_.PMF.pure_apply, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
      stdFDivTerm_zero_right _ one_ne_zero, stdFDivTerm_zero_left _ one_ne_zero, hf_rec]
    rw [EReal.coe_ennreal_one, one_mul, one_mul, EReal.top_add_of_ne_bot (fDivZeroLim_ne_bot f)]
  refine ⟨f, g, 1, p, q, isStdFDivGen_zero, zero_le_one,
    fun t _ => by by_cases h : t = 1 <;> simp only [f, g, h, ↓reduceIte, mul_zero] <;> norm_num,
    fun hf => by have := hf.map_one; simp only [f, ↓reduceIte] at this; norm_num at this, ?_⟩
  rw [hf_div, hg_div, mul_zero]
  exact not_le.mpr (EReal.coe_lt_top 0)

/-- Necessity of `hfg : ∀ t, 0 < t → f t ≤ c * g t` in `stdFDiv_mono_gen`: taking `f = 2 * tvGen`,
`g = tvGen`, and `c = 1`, both are standard generators and `0 ≤ c`, yet on disjoint point masses on
`Bool` we get `stdFDiv f p q = 2 > 1 = 1 * stdFDiv g p q`. -/
theorem stdFDiv_mono_gen_drop_pointwise :
    ∃ (f g : ℝ → ℝ) (c : ℝ) (p q : _root_.PMF Bool),
      IsStdFDivGen f ∧ IsStdFDivGen g ∧ 0 ≤ c ∧ ¬ (∀ t, 0 < t → f t ≤ c * g t) ∧
      ¬ (stdFDiv f p q ≤ (c : EReal) * stdFDiv g p q) := by
  let f : ℝ → ℝ := fun t => 2 * tvGen t
  let g : ℝ → ℝ := tvGen
  let p : _root_.PMF Bool := _root_.PMF.pure true
  let q : _root_.PMF Bool := _root_.PMF.pure false
  have hf : IsStdFDivGen f :=
    { convexOn := isStdFDivGen_tvGen.convexOn.smul (by norm_num : (0 : ℝ) ≤ 2)
      map_one := by simp only [f, isStdFDivGen_tvGen.map_one, mul_zero] }
  have hdisj : Disjoint p.support q.support := by
    rw [Set.disjoint_left]
    intro x hx hy
    simp only [p, q, _root_.PMF.support_pure, Set.mem_singleton_iff] at hx hy
    rw [hx] at hy
    exact Bool.noConfusion hy
  have hf0 : fDivZeroLim f = (1 : EReal) := by
    refine fDivZeroLim_eq_of_tendsto hf.convexOn ?_
    have h := (tendsto_fDivZeroLim isStdFDivGen_tvGen.convexOn)
    rw [fDivZeroLim_tvGen] at h
    have hr := (EReal.tendsto_coe.mp h).const_mul 2
    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num] at hr
    exact EReal.tendsto_coe.mpr hr
  have hfr : fDivRecSlope f = (1 : EReal) := by
    refine fDivRecSlope_eq_of_tendsto hf.convexOn ?_
    have h := tendsto_fDivRecSlope isStdFDivGen_tvGen.convexOn
    rw [fDivRecSlope_tvGen] at h
    have hr := (EReal.tendsto_coe.mp h).const_mul 2
    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num] at hr
    refine (EReal.tendsto_coe.mpr hr).congr fun t => ?_
    simp only [f, mul_div_assoc]
  have hfpq : stdFDiv f p q = (2 : EReal) := by
    rw [stdFDiv_of_disjoint hf hdisj, hf0, hfr]
    norm_num
  have hgpq : stdFDiv g p q = (1 : EReal) := by
    rw [stdFDiv_of_disjoint isStdFDivGen_tvGen hdisj, fDivZeroLim_tvGen, fDivRecSlope_tvGen,
      ← EReal.coe_add]
    norm_num
  refine ⟨f, g, 1, p, q, hf, isStdFDivGen_tvGen, zero_le_one, fun hfg => ?_, ?_⟩
  · have h2 := hfg 2 (by norm_num)
    simp only [f, g, tvGen, one_mul] at h2
    norm_num at h2
  · rw [hfpq, hgpq, EReal.coe_one, one_mul]
    exact not_le.mpr (by norm_num)

private lemma stdFDiv_eq_zero_of_eq_linear {X : Type*} {f : ℝ → ℝ} (hf : IsStdFDivGen f) {m : ℝ}
    (hfeq : ∀ t, 0 < t → f t = m * (t - 1)) (p q : _root_.PMF X) :
    stdFDiv f p q = 0 := by
  have hle := stdFDiv_mono_gen (hf.add_linear (-m)) isStdFDivGen_zero le_rfl
    (fun t ht => by rw [hfeq t ht]; linarith) p q
  rw [stdFDiv_add_linear hf (-m) p q, EReal.coe_zero, zero_mul] at hle
  exact le_antisymm hle (stdFDiv_nonneg hf p q)

/-- Sharpness finding: `hc : 0 ≤ c` in `stdFDiv_mono_gen` is genuinely redundant. If `c < 0`,
supporting lines `m_f (t - 1) ≤ f t` and `m_g (t - 1) ≤ g t` at `t = 1` yield
`m_f (t - 1) ≤ f t ≤ c g t ≤ (c m_g) (t - 1)` for all `t > 0`, which forces `m_f = c m_g` (testing
`t = 2` and `t = 1/2`), so both `f` and `g` are affine on `(0, ∞)` and `stdFDiv f = stdFDiv g = 0`.
-/
theorem stdFDiv_mono_gen_without_c_nonneg {X : Type*} {f g : ℝ → ℝ}
    (hf : IsStdFDivGen f) (hg : IsStdFDivGen g) {c : ℝ}
    (hfg : ∀ t, 0 < t → f t ≤ c * g t) (p q : _root_.PMF X) :
    stdFDiv f p q ≤ (c : EReal) * stdFDiv g p q := by
  rcases le_or_gt 0 c with hc | hc
  · exact stdFDiv_mono_gen hf hg hc hfg p q
  · let mf : ℝ := derivWithin f (Set.Ioi 1) 1
    let mg : ℝ := derivWithin g (Set.Ioi 1) 1
    have hmf : ∀ t, 0 < t → mf * (t - 1) ≤ f t := fun t ht => by
      simpa only [hf.map_one, zero_add] using subgradient_Ioi hf.convexOn zero_lt_one t ht
    have hmg : ∀ t, 0 < t → mg * (t - 1) ≤ g t := fun t ht => by
      simpa only [hg.map_one, zero_add] using subgradient_Ioi hg.convexOn zero_lt_one t ht
    have hsq : ∀ t, 0 < t → mf * (t - 1) ≤ c * mg * (t - 1) := fun t ht => by
      have h1 := hmf t ht
      have h2 := hfg t ht
      have h3 := mul_le_mul_of_nonpos_left (hmg t ht) hc.le
      linarith
    have hmeq : mf = c * mg := by
      have h2 := hsq 2 (by norm_num)
      have hh := hsq (1 / 2) (by norm_num)
      linarith
    have hfeq : ∀ t, 0 < t → f t = mf * (t - 1) := fun t ht => by
      have h1 := hmf t ht
      have h2 := hfg t ht
      have h3 := mul_le_mul_of_nonpos_left (hmg t ht) hc.le
      rw [hmeq] at h1 ⊢
      linarith
    have hgeq : ∀ t, 0 < t → g t = mg * (t - 1) := fun t ht => by
      have h1 := hmf t ht
      have h2 := hfg t ht
      have h4 : c * g t ≤ c * (mg * (t - 1)) := mul_le_mul_of_nonpos_left (hmg t ht) hc.le
      rw [hmeq] at h1
      have h5 : c * g t = c * (mg * (t - 1)) := by linarith
      exact mul_left_cancel₀ hc.ne h5
    rw [stdFDiv_eq_zero_of_eq_linear hf hfeq p q, stdFDiv_eq_zero_of_eq_linear hg hgeq p q,
      mul_zero]

private lemma fDivZeroLim_le_mul_of_le {f g : ℝ → ℝ} (hf : IsStdFDivGen f) {c : ℝ} (hc : 0 < c)
    (hfg : ∀ t, 0 < t → f t ≤ c * g t) :
    fDivZeroLim f ≤ (c : EReal) * fDivZeroLim g := by
  have hpt : ∀ t : Set.Ioo (0 : ℝ) 1,
      (((f t.val - c * t.val * g 1) / (1 - t.val) : ℝ) : EReal) ≤
        (c : EReal) * fDivZeroLim g := fun t => by
    have h1t : 0 < 1 - t.val := sub_pos.mpr t.property.2
    have hle_g : (((g t.val - t.val * g 1) / (1 - t.val) : ℝ) : EReal) ≤ fDivZeroLim g := by
      rw [fDivZeroLim]
      have halg : (g t.val - t.val * g 1) / (1 - t.val) = g 1 + (g t.val - g 1) / (1 - t.val) := by
        field_simp [h1t.ne']
        ring
      rw [halg, EReal.coe_add]
      exact add_le_add_right
        (le_iSup (fun s : Set.Ioo (0 : ℝ) 1 => (((g s.val - g 1) / (1 - s.val) : ℝ) : EReal)) t)
        (g 1 : EReal)
    have hmul := mul_le_mul_of_nonneg_left hle_g (EReal.coe_nonneg.mpr hc.le)
    rw [← EReal.coe_mul] at hmul
    refine (EReal.coe_le_coe_iff.mpr ?_).trans hmul
    rw [mul_div_assoc', div_le_div_iff_of_pos_right h1t]
    linarith [hfg t.val t.property.1]
  match hL : fDivZeroLim f with
  | ⊥ => exact bot_le
  | (L : ℝ) =>
    have htf0 := tendsto_fDivZeroLim hf.convexOn
    rw [hL] at htf0
    have htf : Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds L) :=
      EReal.tendsto_coe.mp htf0
    have hnum : Filter.Tendsto (fun t : ℝ => f t - c * t * g 1)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (L - c * 0 * g 1)) :=
      htf.sub (((continuous_const.mul continuous_id).mul continuous_const).continuousAt.tendsto
        |>.mono_left nhdsWithin_le_nhds)
    have hden : Filter.Tendsto (fun t : ℝ => 1 - t) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 - 0)) :=
      (continuous_const.sub continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hq := hnum.div hden (by norm_num)
    simp only [mul_zero, zero_mul, sub_zero, div_one] at hq
    exact le_of_tendsto (EReal.tendsto_coe.mpr hq)
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht => hpt ⟨t, ht⟩)
  | ⊤ =>
    have htf0 := tendsto_fDivZeroLim hf.convexOn
    rw [hL] at htf0
    have htop := EReal.tendsto_nhds_top_iff_real.mp htf0
    match hS : (c : EReal) * fDivZeroLim g with
    | ⊤ => exact le_rfl
    | ⊥ =>
      have hle := hpt ⟨1 / 2, by norm_num, by norm_num⟩
      rw [hS] at hle
      exact absurd hle (not_le.mpr (EReal.bot_lt_coe _))
    | (r : ℝ) =>
      let M : ℝ := max r 0 + 1
      let B : ℝ := M + |c * g 1| + 1
      have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          (B : EReal) < (f t : EReal) ∧ t ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
        (htop B).and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))
      obtain ⟨t, htB, ht0, ht_half⟩ := hev.exists
      have htB' : B < f t := EReal.coe_lt_coe_iff.mp htB
      have ht1 : t < 1 := by linarith
      have h1t : 0 < 1 - t := by linarith
      have hle_M : M ≤ (f t - c * t * g 1) / (1 - t) := by
        rw [le_div_iff₀ h1t]
        have habs : c * t * g 1 ≤ |c * g 1| := by
          have h1 : c * t * g 1 ≤ |c * t * g 1| := le_abs_self _
          have h2 : |c * t * g 1| = t * |c * g 1| := by
            rw [show c * t * g 1 = t * (c * g 1) by ring, abs_mul, abs_of_pos ht0]
          have h3 : t * |c * g 1| ≤ 1 * |c * g 1| :=
            mul_le_mul_of_nonneg_right ht1.le (abs_nonneg _)
          linarith
        have hM_nn : 0 ≤ M := by positivity
        nlinarith
      have hle := (EReal.coe_le_coe_iff.mpr hle_M).trans (hpt ⟨t, ht0, ht1⟩)
      rw [hS] at hle
      have hrM : M ≤ r := EReal.coe_le_coe_iff.mp hle
      linarith [le_max_left r 0]

private lemma fDivRecSlope_le_mul_of_le {f g : ℝ → ℝ} (hf : IsStdFDivGen f) {c : ℝ} (hc : 0 < c)
    (hfg : ∀ t, 0 < t → f t ≤ c * g t) :
    fDivRecSlope f ≤ (c : EReal) * fDivRecSlope g := by
  have hpt : ∀ t : Set.Ioi (1 : ℝ),
      (((f t.val - c * g 1) / (t.val - 1) : ℝ) : EReal) ≤
        (c : EReal) * fDivRecSlope g := fun t => by
    have h1t : 0 < t.val - 1 := sub_pos.mpr t.property
    have hle_g : (((g t.val - g 1) / (t.val - 1) : ℝ) : EReal) ≤ fDivRecSlope g :=
      le_iSup (fun s : Set.Ioi (1 : ℝ) => (((g s.val - g 1) / (s.val - 1) : ℝ) : EReal)) t
    have hmul := mul_le_mul_of_nonneg_left hle_g (EReal.coe_nonneg.mpr hc.le)
    rw [← EReal.coe_mul] at hmul
    refine (EReal.coe_le_coe_iff.mpr ?_).trans hmul
    rw [mul_div_assoc', div_le_div_iff_of_pos_right h1t]
    linarith [hfg t.val (zero_lt_one.trans t.property)]
  match hL : fDivRecSlope f with
  | ⊥ => exact bot_le
  | (L : ℝ) =>
    have htf0 := tendsto_fDivRecSlope hf.convexOn
    rw [hL] at htf0
    have htf : Filter.Tendsto (fun t : ℝ => f t / t) Filter.atTop (nhds L) :=
      EReal.tendsto_coe.mp htf0
    have hratio : Filter.Tendsto (fun t : ℝ => 1 - 1 / t) Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop Filter.tendsto_id)
    rw [sub_zero] at hratio
    have htail : Filter.Tendsto (fun t : ℝ => c * g 1 / (t - 1)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right Filter.atTop (-1) Filter.tendsto_id)
    have hcomb := (htf.div hratio one_ne_zero).sub htail
    rw [div_one, sub_zero] at hcomb
    have hcomb' : Filter.Tendsto (fun t : ℝ => (f t - c * g 1) / (t - 1)) Filter.atTop (nhds L) :=
      hcomb.congr' ((Filter.eventually_gt_atTop (1 : ℝ)).mono fun t ht => by
        dsimp only [Pi.div_apply, Pi.sub_apply]
        have ht0 : t ≠ 0 := (zero_lt_one.trans ht).ne'
        have ht1 : t - 1 ≠ 0 := (sub_pos.mpr ht).ne'
        field_simp [ht0, ht1])
    exact le_of_tendsto (EReal.tendsto_coe.mpr hcomb')
      ((Filter.eventually_gt_atTop (1 : ℝ)).mono fun t ht => hpt ⟨t, ht⟩)
  | ⊤ =>
    have htf0 := tendsto_fDivRecSlope hf.convexOn
    rw [hL] at htf0
    have htop := EReal.tendsto_nhds_top_iff_real.mp htf0
    match hS : (c : EReal) * fDivRecSlope g with
    | ⊤ => exact le_rfl
    | ⊥ =>
      have hle := hpt ⟨2, one_lt_two⟩
      rw [hS] at hle
      exact absurd hle (not_le.mpr (EReal.bot_lt_coe _))
    | (r : ℝ) =>
      let M : ℝ := max r 0 + 1
      let B : ℝ := M + |c * g 1| + 1
      have hev : ∀ᶠ t in Filter.atTop, (B : EReal) < ((f t / t : ℝ) : EReal) ∧ 2 < t :=
        (htop B).and (Filter.eventually_gt_atTop (2 : ℝ))
      obtain ⟨t, htB, ht2⟩ := hev.exists
      have htB' : B < f t / t := EReal.coe_lt_coe_iff.mp htB
      have ht0 : 0 < t := by linarith
      have ht1 : 1 < t := by linarith
      have h1t : 0 < t - 1 := by linarith
      have hft : B * t < f t := (lt_div_iff₀ ht0).mp htB'
      have hle_M : M ≤ (f t - c * g 1) / (t - 1) := by
        rw [le_div_iff₀ h1t]
        have habs : c * g 1 ≤ |c * g 1| := le_abs_self _
        have hM_nn : 0 ≤ M := by positivity
        nlinarith [abs_nonneg (c * g 1)]
      have hle := (EReal.coe_le_coe_iff.mpr hle_M).trans (hpt ⟨t, ht1⟩)
      rw [hS] at hle
      have hrM : M ≤ r := EReal.coe_le_coe_iff.mp hle
      linarith [le_max_left r 0]

/-- Sharpness finding: `hg : IsStdFDivGen g` in `stdFDiv_mono_gen` is genuinely redundant.
At `c = 0`, `hf` and `hfg` force `f = 0` on `(0, ∞)` hence `stdFDiv f = 0`; for `c > 0`, both
boundary limits satisfy `fDivZeroLim f ≤ c * fDivZeroLim g` and
`fDivRecSlope f ≤ c * fDivRecSlope g`, giving pointwise `stdFDivTerm f ≤ c * stdFDivTerm g`, while
`f`'s supporting line bounds the negative part sum of both `f` and `g` away from `⊤`. -/
theorem stdFDiv_mono_gen_without_isStdFDivGen_right {X : Type*} {f g : ℝ → ℝ}
    (hf : IsStdFDivGen f) {c : ℝ} (hc : 0 ≤ c) (hfg : ∀ t, 0 < t → f t ≤ c * g t)
    (p q : _root_.PMF X) :
    stdFDiv f p q ≤ (c : EReal) * stdFDiv g p q := by
  let m : ℝ := derivWithin f (Set.Ioi 1) 1
  have hm : ∀ t, 0 < t → m * (t - 1) ≤ f t := fun t ht => by
    simpa only [hf.map_one, zero_add] using subgradient_Ioi hf.convexOn zero_lt_one t ht
  rcases hc.eq_or_lt with rfl | hc_pos
  · have hm0 : m = 0 := by
      have h2 := (hm 2 (by norm_num)).trans (by simpa only [zero_mul] using hfg 2 (by norm_num))
      have hh := (hm (1 / 2) (by norm_num)).trans
        (by simpa only [zero_mul] using hfg (1 / 2) (by norm_num))
      linarith
    have hfeq : ∀ t, 0 < t → f t = 0 * (t - 1) := fun t ht =>
      le_antisymm (by simpa only [zero_mul] using hfg t ht) (by simpa only [hm0] using hm t ht)
    rw [stdFDiv_eq_zero_of_eq_linear hf hfeq p q, EReal.coe_zero, zero_mul]
  · have h0_le := fDivZeroLim_le_mul_of_le hf hc_pos hfg
    have hr_le := fDivRecSlope_le_mul_of_le hf hc_pos hfg
    have hc_coe : (c : EReal) = (ENNReal.ofReal c : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left hc_pos.le]
    have hterm_le : ∀ x : X,
        stdFDivTerm f (p x) (q x) ≤ (c : EReal) * stdFDivTerm g (p x) (q x) := fun x => by
      rcases eq_or_ne (q x) 0 with hqx | hqx
      · rcases eq_or_ne (p x) 0 with hpx | hpx
        · simp only [hqx, hpx, stdFDivTerm_zero_zero, mul_zero, le_refl]
        · rw [hqx, stdFDivTerm_zero_right f hpx, stdFDivTerm_zero_right g hpx, mul_left_comm]
          exact mul_le_mul_of_nonneg_left hr_le (EReal.coe_ennreal_nonneg _)
      · rcases eq_or_ne (p x) 0 with hpx | hpx
        · rw [hpx, stdFDivTerm_zero_left f hqx, stdFDivTerm_zero_left g hqx, mul_left_comm]
          exact mul_le_mul_of_nonneg_left h0_le (EReal.coe_ennreal_nonneg _)
        · rw [stdFDivTerm_of_ne_zero f hpx hqx, stdFDivTerm_of_ne_zero g hpx hqx, mul_left_comm,
            ← EReal.coe_mul]
          exact mul_le_mul_of_nonneg_left
            (EReal.coe_le_coe_iff.mpr (hfg _ (div_pos (ENNReal.toReal_pos hpx (p.apply_ne_top x))
              (ENNReal.toReal_pos hqx (q.apply_ne_top x)))))
            (EReal.coe_ennreal_nonneg _)
    have hpos_pt : ∀ x : X,
        (stdFDivTerm f (p x) (q x)).toENNReal ≤
          ENNReal.ofReal c * (stdFDivTerm g (p x) (q x)).toENNReal := fun x => by
      have h1 := EReal.toENNReal_le_toENNReal (hterm_le x)
      rw [hc_coe, EReal.toENNReal_mul (EReal.coe_ennreal_nonneg _), EReal.toENNReal_coe] at h1
      exact h1
    have hneg_pt : ∀ x : X,
        ENNReal.ofReal c * (-stdFDivTerm g (p x) (q x)).toENNReal ≤
          (-stdFDivTerm f (p x) (q x)).toENNReal := fun x => by
      have h1 : -((c : EReal) * stdFDivTerm g (p x) (q x)) ≤ -stdFDivTerm f (p x) (q x) :=
        EReal.neg_le_neg_iff.mpr (hterm_le x)
      have hmul_neg : -((c : EReal) * stdFDivTerm g (p x) (q x)) =
          (c : EReal) * (-stdFDivTerm g (p x) (q x)) := by
        match stdFDivTerm g (p x) (q x) with
        | ⊥ =>
          rw [EReal.mul_bot_of_pos (EReal.coe_pos.mpr hc_pos), EReal.neg_bot,
            EReal.mul_top_of_pos (EReal.coe_pos.mpr hc_pos)]
        | ⊤ =>
          rw [EReal.mul_top_of_pos (EReal.coe_pos.mpr hc_pos), EReal.neg_top,
            EReal.mul_bot_of_pos (EReal.coe_pos.mpr hc_pos)]
        | (r : ℝ) =>
          rw [← EReal.coe_mul, ← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_mul, mul_neg]
      rw [hmul_neg, hc_coe] at h1
      have h2 := EReal.toENNReal_le_toENNReal h1
      rwa [EReal.toENNReal_mul (EReal.coe_ennreal_nonneg _), EReal.toENNReal_coe] at h2
    have hpos_sum : (∑' x, (stdFDivTerm f (p x) (q x)).toENNReal) ≤
        ENNReal.ofReal c * ∑' x, (stdFDivTerm g (p x) (q x)).toENNReal := by
      rw [← ENNReal.tsum_mul_left]
      exact tsum_le_tsum hpos_pt
    have hneg_sum : ENNReal.ofReal c * (∑' x, (-stdFDivTerm g (p x) (q x)).toENNReal) ≤
        ∑' x, (-stdFDivTerm f (p x) (q x)).toENNReal := by
      rw [← ENNReal.tsum_mul_left]
      exact tsum_le_tsum hneg_pt
    have hneg_f_fin : (∑' x, (-stdFDivTerm f (p x) (q x)).toENNReal) ≠ ⊤ := by
      have h0m : ((-m : ℝ) : EReal) ≤ fDivZeroLim f := by
        have hlin : Filter.Tendsto (fun t : ℝ => ((m * (t - 1) : ℝ) : EReal))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds ((-m : ℝ) : EReal)) := by
          refine EReal.tendsto_coe.mpr ?_
          have hc_lin : Continuous (fun t : ℝ => m * (t - 1)) :=
            (continuous_id.sub continuous_const).const_mul m
          have h := (hc_lin.continuousAt (x := (0 : ℝ))).tendsto.mono_left
            (nhdsWithin_le_nhds (s := Set.Ioi 0))
          simpa only [zero_sub, mul_neg, mul_one] using h
        exact le_of_tendsto_of_tendsto hlin (tendsto_fDivZeroLim hf.convexOn)
          (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht =>
            EReal.coe_le_coe_iff.mpr (hm t ht))
      have hrm : (m : EReal) ≤ fDivRecSlope f := by
        have hlin : Filter.Tendsto (fun t : ℝ => (((m * (t - 1) / t : ℝ) : EReal)))
            Filter.atTop (nhds (m : EReal)) := by
          refine EReal.tendsto_coe.mpr ?_
          have h1 : Filter.Tendsto (fun t : ℝ => m - m / t) Filter.atTop (nhds (m - 0)) :=
            tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop Filter.tendsto_id)
          rw [sub_zero] at h1
          exact h1.congr' ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun t ht => by
            field_simp [ht.ne'])
        exact le_of_tendsto_of_tendsto hlin (tendsto_fDivRecSlope hf.convexOn)
          ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun t ht =>
            EReal.coe_le_coe_iff.mpr (div_le_div_of_nonneg_right (hm t ht) ht.le))
      have hpt_bd : ∀ x : X, (-stdFDivTerm f (p x) (q x)).toENNReal ≤
          ENNReal.ofReal |m| * (p x + q x) := fun x => by
        have hterm_ge : (-(ENNReal.ofReal |m| * (p x + q x) : ℝ≥0∞) : EReal) ≤
            stdFDivTerm f (p x) (q x) := by
          have hfin : ENNReal.ofReal |m| * (p x + q x) ≠ ⊤ :=
            ENNReal.mul_ne_top ENNReal.ofReal_ne_top
              (ENNReal.add_ne_top.mpr ⟨p.apply_ne_top x, q.apply_ne_top x⟩)
          rw [← EReal.coe_ennreal_toReal hfin, ENNReal.toReal_mul,
            ENNReal.toReal_ofReal (abs_nonneg m),
            ENNReal.toReal_add (p.apply_ne_top x) (q.apply_ne_top x), ← EReal.coe_neg]
          rcases eq_or_ne (q x) 0 with hqx | hqx
          · rcases eq_or_ne (p x) 0 with hpx | hpx
            · simp only [hqx, hpx, stdFDivTerm_zero_zero, ENNReal.toReal_zero, add_zero, mul_zero,
                neg_zero, EReal.coe_zero, le_refl]
            · rw [hqx, stdFDivTerm_zero_right f hpx, ENNReal.toReal_zero, add_zero]
              calc ((-(|m| * (p x).toReal) : ℝ) : EReal)
                  ≤ ((m * (p x).toReal : ℝ) : EReal) :=
                    EReal.coe_le_coe_iff.mpr (by
                      have := neg_abs_le m
                      nlinarith [ENNReal.toReal_nonneg (a := p x)])
                _ = (p x : EReal) * (m : EReal) := by
                    rw [← EReal.coe_ennreal_toReal (p.apply_ne_top x), ← EReal.coe_mul, mul_comm]
                _ ≤ (p x : EReal) * fDivRecSlope f :=
                    mul_le_mul_of_nonneg_left hrm (EReal.coe_ennreal_nonneg _)
          · rcases eq_or_ne (p x) 0 with hpx | hpx
            · rw [hpx, stdFDivTerm_zero_left f hqx, ENNReal.toReal_zero, zero_add]
              calc ((-(|m| * (q x).toReal) : ℝ) : EReal)
                  ≤ (((-m) * (q x).toReal : ℝ) : EReal) :=
                    EReal.coe_le_coe_iff.mpr (by
                      have := le_abs_self m
                      nlinarith [ENNReal.toReal_nonneg (a := q x)])
                _ = (q x : EReal) * ((-m : ℝ) : EReal) := by
                    rw [← EReal.coe_ennreal_toReal (q.apply_ne_top x), ← EReal.coe_mul, mul_comm]
                _ ≤ (q x : EReal) * fDivZeroLim f :=
                    mul_le_mul_of_nonneg_left h0m (EReal.coe_ennreal_nonneg _)
            · rw [stdFDivTerm_of_ne_zero f hpx hqx,
                ← EReal.coe_ennreal_toReal (q.apply_ne_top x), ← EReal.coe_mul]
              refine EReal.coe_le_coe_iff.mpr ?_
              have hp_pos : 0 < (p x).toReal := ENNReal.toReal_pos hpx (p.apply_ne_top x)
              have hq_pos : 0 < (q x).toReal := ENNReal.toReal_pos hqx (q.apply_ne_top x)
              have h1 := mul_le_mul_of_nonneg_left (hm _ (div_pos hp_pos hq_pos)) hq_pos.le
              have h2 : (q x).toReal * (m * ((p x).toReal / (q x).toReal - 1)) =
                  m * ((p x).toReal - (q x).toReal) := by
                field_simp [hq_pos.ne']
              have h3 : -(|m| * ((p x).toReal + (q x).toReal)) ≤
                  m * ((p x).toReal - (q x).toReal) := by
                have := neg_abs_le m
                have := le_abs_self m
                nlinarith
              linarith
        have hneg_le : -stdFDivTerm f (p x) (q x) ≤
            ((ENNReal.ofReal |m| * (p x + q x) : ℝ≥0∞) : EReal) := by
          have := EReal.neg_le_neg_iff.mpr hterm_ge
          rwa [neg_neg] at this
        simpa only [EReal.toENNReal_coe] using EReal.toENNReal_le_toENNReal hneg_le
      have htsum_bd : (∑' x, ENNReal.ofReal |m| * (p x + q x)) ≠ ⊤ := by
        rw [ENNReal.tsum_mul_left, tsum_add, p.tsum_coe, q.tsum_coe]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num)
      exact ne_top_of_le_ne_top htsum_bd (tsum_le_tsum hpt_bd)
    have hneg_g_fin : (∑' x, (-stdFDivTerm g (p x) (q x)).toENNReal) ≠ ⊤ := by
      intro htop
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne'] at hneg_sum
      exact hneg_f_fin (top_le_iff.mp hneg_sum)
    unfold stdFDiv
    rw [hc_coe]
    rcases eq_or_ne (∑' x, (stdFDivTerm g (p x) (q x)).toENNReal) ⊤ with hgt | hgf
    · rw [hgt, EReal.coe_ennreal_top, ← EReal.coe_ennreal_toReal hneg_g_fin, EReal.top_sub_coe,
        EReal.mul_top_of_pos (EReal.coe_ennreal_pos.mpr (ENNReal.ofReal_pos.mpr hc_pos))]
      exact le_top
    · have hpf : (∑' x, (stdFDivTerm f (p x) (q x)).toENNReal) ≠ ⊤ :=
        ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgf) hpos_sum
      rw [← EReal.coe_ennreal_toReal hpf, ← EReal.coe_ennreal_toReal hneg_f_fin,
        ← EReal.coe_ennreal_toReal hgf, ← EReal.coe_ennreal_toReal hneg_g_fin,
        ← EReal.coe_ennreal_toReal ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hc_pos.le, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_mul]
      refine EReal.coe_le_coe_iff.mpr ?_
      have hpos_r : (∑' x, (stdFDivTerm f (p x) (q x)).toENNReal).toReal ≤
          c * (∑' x, (stdFDivTerm g (p x) (q x)).toENNReal).toReal := by
        have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgf) hpos_sum
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_pos.le] at this
      have hneg_r : c * (∑' x, (-stdFDivTerm g (p x) (q x)).toENNReal).toReal ≤
          (∑' x, (-stdFDivTerm f (p x) (q x)).toENNReal).toReal := by
        have := ENNReal.toReal_mono hneg_f_fin hneg_sum
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_pos.le] at this
      linarith

end CslibFrontierTests.HypothesisTightness
