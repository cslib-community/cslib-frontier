/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Privacy.DifferentialPrivacy.FloatingPointSafety
public import CslibFrontier.Privacy.DifferentialPrivacy.Laplace
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Perturbed-grid clamped Laplace snapping mechanism

This module formalizes a library-original perturbed-grid clamped Laplace snapping mechanism over
exact continuous `laplaceMeasure 0 σ` noise plus any monotone approximate adder `fpAdd` satisfying
a compact-box error bound `|fpAdd w z - (w + z)| ≤ γ < Λ / 2` on `|w + z| ≤ (M + 1) Λ`:

* `clampReal`, `snapIdx`, `snappingIdxPMF`, `snappingPMF`, `snappingMechanism`, and
  `snappingMeasurement`: clamps `q x` to `[-M Λ, M Λ]`, applies `fpAdd` against
  `laplaceMeasure 0 σ`, and snaps onto the finite uniform grid `{k Λ | -M ≤ k ≤ M}` as a
  finite-support `PMF ℝ` and OpenDP `pureDPMeasure` `Measurement`.
* `differentiallyPrivate_snappingMechanism`: exact pure
  `((Δ + 2 γ) / σ + log ((Λ + 2 γ) / (Λ - 2 γ)), 0)`-differential privacy via affine cell
  change-of-variables, specializing to exact `Δ / σ` at `γ = 0`
  (`differentiallyPrivate_snappingMechanism_exact`) and to IEEE-754 `k`-bit rounded-noise
  floating-point addition `fun w z => roundFP (w + roundFP z)` for `3 * M + 3 < 2^k`
  (`differentiallyPrivate_snappingMechanism_binFloat`).
* `snappingMechanism_accuracy`: tail bound
  `Pr[|snap(x) - q x| > r + γ + Λ / 2] ≤ exp (-r / σ)` for `|q x| ≤ M Λ` and every `r : ℝ`.

**Scope and model disclosures:** Motivated by classical snapping mechanisms in the floating-point
differential privacy literature, this is a library-original formulation with three explicit
deviations: classical snapping samples floating-point `λ ⊗ ln(U*)` noise, fixes `Λ` to the smallest
power of `2` at least `λ`, and re-clamps the snapped output, whereas here the pre-rounding noise is
exact continuous `laplaceMeasure 0 σ`, `Λ > 0` is arbitrary, and the integer grid index is clamped
to `[-M, M]`. Note also that any approximate adder factoring through exact real addition `w + z`
(such as `fun w z => roundFP (w + z)`) already achieves pure `(Δ / σ, 0)`-DP by deterministic
post-processing of the clamped Laplace mechanism; the non-trivial regime addressed here is adders
that do not factor through `w + z`, such as float-rounded noise followed by float addition
`fun w z => roundFP (w + roundFP z)`. This module does not formalize finite-bit sampling of `ln(U)`
or IEEE-754 hardware `Float` instructions, and does not claim numbered theorem correspondence to
uninspected snapping-mechanism papers.

## Main definitions

* `Cslib.Privacy.clampReal`, `Cslib.Privacy.snapIdx`: symmetric clamping and uniform-grid index
  snapping.
* `Cslib.Privacy.snappingIdxPMF`, `Cslib.Privacy.snappingPMF`, `Cslib.Privacy.snappingMechanism`,
  `Cslib.Privacy.snappingMeasurement`: perturbed-grid clamped Laplace snapping laws and OpenDP
  `Measurement`.

## Main results

* `Cslib.Privacy.snappingIdxPMF_apply`, `Cslib.Privacy.snappingIdxPMF_support_subset`,
  `Cslib.Privacy.snappingIdxPMF_apply_le`, `Cslib.Privacy.snappingPMF_eq_map`,
  `Cslib.Privacy.snappingPMF_apply_mul`, `Cslib.Privacy.snappingPMF_support_subset`: mass, support,
  and pointwise ratio laws for the snapped grid distribution.
* `Cslib.Privacy.differentiallyPrivate_snappingMechanism`,
  `Cslib.Privacy.differentiallyPrivate_snappingMechanism_exact`,
  `Cslib.Privacy.differentiallyPrivate_snappingMechanism_binFloat`: pure differential privacy under
  monotone compact-box, exact, and `k`-bit rounded-noise floating-point addition.
* `Cslib.Privacy.snappingMechanism_accuracy`: accuracy tail bound for every `r : ℝ`.
-/

open MeasureTheory Set
open scoped ENNReal

public section

namespace Cslib.Privacy

section Snapping

/-- Symmetric clamping to `[-B, B]`. -/
@[expose] def clampReal (B x : ℝ) : ℝ :=
  max (-B) (min B x)

/-- Snapped integer grid index in `[-M, M]`: rounds `x / Λ` to the nearest integer and clamps the
index to `[-M, M]`. -/
@[expose] noncomputable def snapIdx (M : ℕ) (Λ x : ℝ) : ℤ :=
  max (-(M : ℤ)) (min (M : ℤ) (round (x / Λ)))

private theorem round_monotone : Monotone (round : ℝ → ℤ) := fun _ _ hab => by
  rw [round_eq, round_eq]
  exact Int.floor_mono (by linarith)

private theorem snapIdx_monotone (M : ℕ) {Λ : ℝ} (hΛ : 0 < Λ) : Monotone (snapIdx M Λ) :=
  fun _ _ hab => max_le_max_left _
    (min_le_min_left _ (round_monotone (div_le_div_of_nonneg_right hab hΛ.le)))

private theorem snapIdx_mem_Icc (M : ℕ) (Λ x : ℝ) :
    snapIdx M Λ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
  rw [Finset.mem_Icc]
  exact ⟨le_max_left _ _, max_le (by omega) (min_le_left _ _)⟩

private theorem clampReal_abs_le {B : ℝ} (hB : 0 ≤ B) (x : ℝ) : |clampReal B x| ≤ B := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem clampReal_sub_le (B x y : ℝ) :
    |clampReal B x - clampReal B y| ≤ |x - y| := by
  simp only [clampReal]
  have hmin : |min B x - min B y| ≤ |x - y| := by
    rcases le_total B x with hx | hx <;> rcases le_total B y with hy | hy <;>
      simp [hx, hy, abs_le] <;>
      constructor <;>
      linarith [le_abs_self (x - y), neg_le_abs (x - y)]
  rcases le_total (-B) (min B x) with hx | hx <;> rcases le_total (-B) (min B y) with hy | hy
  · simp [max_eq_right hx, max_eq_right hy, hmin]
  · rw [max_eq_right hx, max_eq_left hy, abs_of_nonneg (by linarith)]
    linarith [le_abs_self (min B x - min B y)]
  · rw [max_eq_left hx, max_eq_right hy, abs_of_nonpos (by linarith), neg_sub]
    linarith [neg_le_abs (min B x - min B y)]
  · simp [max_eq_left hx, max_eq_left hy]

private theorem clampReal_eq_self {B x : ℝ} (hx : |x| ≤ B) : clampReal B x = x := by
  rw [abs_le] at hx
  simp [clampReal, min_eq_right hx.2, max_eq_right hx.1]

private theorem snappingIdxPMF_hasSum (M : ℕ) {Λ σ : ℝ} (hΛ : 0 < Λ)
    (add : ℝ → ℝ) (hmono : Monotone add) :
    HasSum (fun k : ℤ => laplaceMeasure 0 σ {z : ℝ | snapIdx M Λ (add z) = k}) 1 := by
  have hmeas : ∀ k : ℤ, MeasurableSet {z : ℝ | snapIdx M Λ (add z) = k} := fun k =>
    ((snapIdx_monotone M hΛ).comp hmono).measurable (MeasurableSet.singleton k)
  have hsupp : ∀ k : ℤ, k ∉ Finset.Icc (-(M : ℤ)) (M : ℤ) →
      laplaceMeasure 0 σ {z : ℝ | snapIdx M Λ (add z) = k} = 0 := fun k hk => by
    have hempty : {z : ℝ | snapIdx M Λ (add z) = k} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      fun z h => hk (h ▸ snapIdx_mem_Icc M Λ (add z))
    rw [hempty, measure_empty]
  rw [CompleteLattice.summable.hasSum_iff, tsum_eq_sum hsupp]
  have hdisj : Set.PairwiseDisjoint (Finset.Icc (-(M : ℤ)) (M : ℤ) : Set ℤ)
      fun k => {z : ℝ | snapIdx M Λ (add z) = k} := fun k₁ _ k₂ _ hne =>
    Set.disjoint_left.mpr fun z h1 h2 => hne (h1.symm.trans h2)
  rw [← measure_biUnion_finset hdisj fun k _ => hmeas k]
  have huniv : (⋃ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), {z : ℝ | snapIdx M Λ (add z) = k}) =
      Set.univ := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨snapIdx M Λ (add z), snapIdx_mem_Icc M Λ (add z), rfl⟩
  rw [huniv, measure_univ]

/-- Finite-support integer grid-index law induced by pushing `laplaceMeasure 0 σ` through
`snapIdx M Λ ∘ add`. -/
noncomputable def snappingIdxPMF (M : ℕ) (Λ σ : ℝ) (hΛ : 0 < Λ) (_hσ : 0 < σ)
    (add : ℝ → ℝ) (hmono : Monotone add) : PMF ℤ :=
  ⟨fun k => laplaceMeasure 0 σ {z : ℝ | snapIdx M Λ (add z) = k},
    snappingIdxPMF_hasSum M hΛ add hmono⟩

/-- Defining mass equation for `snappingIdxPMF`. -/
theorem snappingIdxPMF_apply (M : ℕ) (Λ σ : ℝ) (hΛ : 0 < Λ) (hσ : 0 < σ)
    (add : ℝ → ℝ) (hmono : Monotone add) (k : ℤ) :
    snappingIdxPMF M Λ σ hΛ hσ add hmono k =
      laplaceMeasure 0 σ {z : ℝ | snapIdx M Λ (add z) = k} := by
  rfl

/-- Support bound for `snappingIdxPMF`: every index with nonzero mass lies in `[-M, M]`. -/
theorem snappingIdxPMF_support_subset (M : ℕ) (Λ σ : ℝ) (hΛ : 0 < Λ) (hσ : 0 < σ)
    (add : ℝ → ℝ) (hmono : Monotone add) :
    (snappingIdxPMF M Λ σ hΛ hσ add hmono).support ⊆ (Finset.Icc (-(M : ℤ)) (M : ℤ) : Set ℤ) := by
  intro k hk
  by_contra hnot
  have hempty : {z : ℝ | snapIdx M Λ (add z) = k} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
    fun z h => hnot (h ▸ snapIdx_mem_Icc M Λ (add z))
  exact (PMF.mem_support_iff _ _).mp hk (by rw [snappingIdxPMF_apply, hempty, measure_empty])

/-- **Perturbed-grid clamped Laplace snapping distribution (`PMF ℝ`)**: pushes `snappingIdxPMF`
onto the uniform grid `k ↦ k · Λ`. -/
noncomputable def snappingPMF (M : ℕ) (Λ σ : ℝ) (hΛ : 0 < Λ) (hσ : 0 < σ)
    (add : ℝ → ℝ) (hmono : Monotone add) : PMF ℝ :=
  (snappingIdxPMF M Λ σ hΛ hσ add hmono).map (fun k : ℤ => (k : ℝ) * Λ)

/-- Defining pushforward equation for `snappingPMF`. -/
theorem snappingPMF_eq_map (M : ℕ) (Λ σ : ℝ) (hΛ : 0 < Λ) (hσ : 0 < σ)
    (add : ℝ → ℝ) (hmono : Monotone add) :
    snappingPMF M Λ σ hΛ hσ add hmono =
      (snappingIdxPMF M Λ σ hΛ hσ add hmono).map (fun k : ℤ => (k : ℝ) * Λ) := by
  rfl

/-- Mass of a grid point `k · Λ` under `snappingPMF`. -/
theorem snappingPMF_apply_mul (M : ℕ) (Λ σ : ℝ) (hΛ : 0 < Λ) (hσ : 0 < σ)
    (add : ℝ → ℝ) (hmono : Monotone add) (k : ℤ) :
    snappingPMF M Λ σ hΛ hσ add hmono ((k : ℝ) * Λ) =
      laplaceMeasure 0 σ {z : ℝ | snapIdx M Λ (add z) = k} := by
  rw [snappingPMF_eq_map]
  exact Probability.PMF.map_apply_eq_of_unique _ rfl fun k' _ hk' => by
    exact_mod_cast mul_right_cancel₀ hΛ.ne' hk'

/-- Support bound for `snappingPMF`: every output with nonzero mass lies on the finite uniform grid
`{(k : ℝ) * Λ | -M ≤ k ≤ M}`. -/
theorem snappingPMF_support_subset (M : ℕ) (Λ σ : ℝ) (hΛ : 0 < Λ) (hσ : 0 < σ)
    (add : ℝ → ℝ) (hmono : Monotone add) :
    (snappingPMF M Λ σ hΛ hσ add hmono).support ⊆
      (fun k : ℤ => (k : ℝ) * Λ) '' (Finset.Icc (-(M : ℤ)) (M : ℤ) : Set ℤ) := by
  rw [snappingPMF_eq_map, PMF.support_map]
  exact Set.image_mono (snappingIdxPMF_support_subset M Λ σ hΛ hσ add hmono)

/-- **Perturbed-grid clamped Laplace snapping mechanism** (`D → PMF ℝ`): clamps `q x` to
`[-M Λ, M Λ]`, perturbs with `fpAdd` against `laplaceMeasure 0 σ`, and snaps to `{k Λ | -M ≤ k ≤
M}`. -/
@[expose] noncomputable def snappingMechanism {D : Type*} (M : ℕ) (Λ σ : ℝ)
    (hΛ : 0 < Λ) (hσ : 0 < σ) (fpAdd : ℝ → ℝ → ℝ) (hmono : ∀ x, Monotone (fpAdd x))
    (q : D → ℝ) (x : D) : PMF ℝ :=
  snappingPMF M Λ σ hΛ hσ (fpAdd (clampReal (M * Λ) (q x))) (hmono _)

private theorem setLIntegral_Ioo_affine (f : ℝ → ℝ≥0∞) (hf : Measurable f) {a b : ℝ} (hab : a < b) :
    ∫⁻ x in Ioo a b, f x =
      ENNReal.ofReal (b - a) * ∫⁻ u in Ioo (0 : ℝ) 1, f ((b - a) * u + a) := by
  have hL : 0 < b - a := sub_pos.mpr hab
  have hmg : Measurable (fun x : ℝ => (Ioo a b).indicator f (x + a)) :=
    (hf.indicator measurableSet_Ioo).comp (measurable_add_const a)
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_add_right_eq_self _ a]
  conv_lhs =>
    rw [← Real.smul_map_volume_mul_left hL.ne', lintegral_smul_measure,
      lintegral_map hmg (measurable_const_mul (b - a))]
  rw [smul_eq_mul, abs_of_pos hL, ← lintegral_indicator measurableSet_Ioo]
  congr 1
  refine lintegral_congr fun u => ?_
  by_cases hu : u ∈ Ioo (0 : ℝ) 1
  · have hmem : (b - a) * u + a ∈ Ioo a b := ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
    simp [hu, hmem]
  · have hnmem : (b - a) * u + a ∉ Ioo a b := fun ⟨h1, h2⟩ => hu ⟨by nlinarith, by nlinarith⟩
    simp [hu, hnmem]

private theorem laplaceMeasure_Ioo_le_affine {σ δ : ℝ} (hσ : 0 < σ)
    {a₁ b₁ a₂ b₂ : ℝ} (h1 : a₁ < b₁) (h2 : a₂ < b₂)
    (ha : |a₁ - a₂| ≤ δ) (hb : |b₁ - b₂| ≤ δ) :
    laplaceMeasure 0 σ (Ioo a₁ b₁) ≤
      ENNReal.ofReal ((b₁ - a₁) / (b₂ - a₂) * Real.exp (δ / σ)) *
        laplaceMeasure 0 σ (Ioo a₂ b₂) := by
  rw [laplaceMeasure_of_pos _ hσ, withDensity_apply _ measurableSet_Ioo,
    withDensity_apply _ measurableSet_Ioo,
    setLIntegral_Ioo_affine _ (measurable_laplacePDF 0 σ) h1,
    setLIntegral_Ioo_affine _ (measurable_laplacePDF 0 σ) h2]
  have hpoint : ∀ u ∈ Ioo (0 : ℝ) 1,
      laplacePDF 0 σ ((b₁ - a₁) * u + a₁) ≤
        ENNReal.ofReal (Real.exp (δ / σ)) * laplacePDF 0 σ ((b₂ - a₂) * u + a₂) := by
    intro u ⟨hu0, hu1⟩
    set x₁ := (b₁ - a₁) * u + a₁
    set x₂ := (b₂ - a₂) * u + a₂
    have hdiff : |x₁ - x₂| ≤ δ := by
      have hrew : x₁ - x₂ = (1 - u) * (a₁ - a₂) + u * (b₁ - b₂) := by
        dsimp only [x₁, x₂]
        ring
      have habs := (abs_add_le ((1 - u) * (a₁ - a₂)) (u * (b₁ - b₂)))
      rw [← hrew, abs_mul, abs_mul, abs_of_pos (sub_pos.mpr hu1), abs_of_pos hu0] at habs
      nlinarith
    have hpdf := laplacePDF_le_exp_mul (μ₀ := 0) (μ₁ := x₁ - x₂) hσ
      (by simpa [abs_sub_comm] using hdiff) x₁
    rwa [show laplacePDF (x₁ - x₂) σ x₁ = laplacePDF 0 σ x₂ by
      simpa [show x₂ + (x₁ - x₂) = x₁ by ring] using laplacePDF_add (x₁ - x₂) σ x₂] at hpdf
  have hint : ∫⁻ u in Ioo (0 : ℝ) 1, laplacePDF 0 σ ((b₁ - a₁) * u + a₁) ≤
      ENNReal.ofReal (Real.exp (δ / σ)) *
        ∫⁻ u in Ioo (0 : ℝ) 1, laplacePDF 0 σ ((b₂ - a₂) * u + a₂) :=
    (setLIntegral_mono' measurableSet_Ioo hpoint).trans_eq
      (lintegral_const_mul _ ((measurable_laplacePDF 0 σ).comp
        ((measurable_const_mul _).add_const _)))
  have hfac : ENNReal.ofReal (b₁ - a₁) * ENNReal.ofReal (Real.exp (δ / σ)) =
      ENNReal.ofReal ((b₁ - a₁) / (b₂ - a₂) * Real.exp (δ / σ)) * ENNReal.ofReal (b₂ - a₂) := by
    rw [← ENNReal.ofReal_mul (sub_pos.mpr h1).le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hL2 : b₂ - a₂ ≠ 0 := (sub_pos.mpr h2).ne'
    field_simp
  refine (mul_le_mul_of_nonneg_left hint zero_le).trans_eq ?_
  rw [← mul_assoc, hfac, mul_assoc]

private theorem laplaceMeasure_translate_le {σ δ d : ℝ} (hσ : 0 < σ) (hd : |d| ≤ δ)
    {S T : Set ℝ} (hT : MeasurableSet T) (heq : (· + d) ⁻¹' T = S) :
    laplaceMeasure 0 σ S ≤
      ENNReal.ofReal (Real.exp (δ / σ)) * laplaceMeasure 0 σ T := by
  have hshift : laplaceMeasure 0 σ S = laplaceMeasure d σ T := by
    conv_rhs =>
      rw [laplaceMeasure_eq_map_add, Measure.map_apply (measurable_add_const _) hT, heq]
  rw [hshift]
  exact laplaceMeasure_apply_le hσ (by simpa using hd) T

private theorem laplaceMeasure_eq_of_ae_eq {σ : ℝ} (hσ : 0 < σ) {A E B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hae : A =ᵐ[volume] B)
    (h1 : A ⊆ E) (h2 : E ⊆ B) :
    laplaceMeasure 0 σ E = laplaceMeasure 0 σ A := by
  refine le_antisymm ((measure_mono h2).trans_eq ?_) (measure_mono h1)
  rw [laplaceMeasure_of_pos _ hσ, withDensity_apply _ hB, withDensity_apply _ hA]
  exact setLIntegral_congr hae.symm

private theorem fpAdd_threshold_bounds {M : ℕ} {Λ γ x : ℝ} (hΛ : 0 < Λ) (hγ0 : 0 ≤ γ)
    (hγ : 2 * γ < Λ) {fpAdd : ℝ → ℝ → ℝ} (hmono : Monotone (fpAdd x))
    (herr : ∀ z, |x + z| ≤ (M + 1) * Λ → |fpAdd x z - (x + z)| ≤ γ)
    {t : ℝ} (ht : |t| ≤ M * Λ + Λ / 2) :
    (∀ z, x + z < t - γ → fpAdd x z < t) ∧ (∀ z, t + γ < x + z → t < fpAdd x z) := by
  constructor
  · intro z hz
    by_cases hwin : |x + z| ≤ (M + 1) * Λ
    · linarith [(abs_le.mp (herr z hwin)).2]
    · have hneg : x + z < -((M + 1) * Λ) := by
        have : x + z < (M + 1) * Λ := by linarith [(abs_le.mp ht).2]
        rcases abs_cases (x + z) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
      set z₀ := -((M + 1) * Λ) - x
      have hz0 : |x + z₀| ≤ (M + 1) * Λ := by
        rw [show x + z₀ = -((M + 1) * Λ) by ring, abs_neg, abs_of_nonneg (by positivity)]
      have h1 : fpAdd x z ≤ fpAdd x z₀ := hmono (by linarith)
      have h2 := (abs_le.mp (herr z₀ hz0)).2
      linarith [show x + z₀ = -((M + 1) * Λ) by ring, (abs_le.mp ht).1]
  · intro z hz
    by_cases hwin : |x + z| ≤ (M + 1) * Λ
    · linarith [(abs_le.mp (herr z hwin)).1]
    · have hpos : (M + 1) * Λ < x + z := by
        have : -((M + 1) * Λ) < x + z := by linarith [(abs_le.mp ht).1]
        rcases abs_cases (x + z) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
      set z₀ := (M + 1) * Λ - x
      have hz0 : |x + z₀| ≤ (M + 1) * Λ := by
        rw [show x + z₀ = (M + 1) * Λ by ring, abs_of_nonneg (by positivity)]
      have h1 : fpAdd x z₀ ≤ fpAdd x z := hmono (by linarith)
      have h2 := (abs_le.mp (herr z₀ hz0)).1
      linarith [show x + z₀ = (M + 1) * Λ by ring, (abs_le.mp ht).2]

private theorem sInf_abs_sub_le_of_bounds {E : Set ℝ} {c γ u : ℝ} (hcu : c + γ < u)
    (hne : E.Nonempty) (hsub_in : Ioo (c + γ) u ⊆ E) (hsub_out : ∀ z ∈ E, c - γ ≤ z) :
    |sInf E - c| ≤ γ := by
  have hbdd : BddBelow E := ⟨c - γ, hsub_out⟩
  have hlo : c - γ ≤ sInf E := le_csInf hne hsub_out
  have hhi : sInf E ≤ c + γ := by
    by_contra h
    have hgt : c + γ < min (sInf E) u := lt_min (not_le.mp h) hcu
    have hw : (c + γ + min (sInf E) u) / 2 ∈ E :=
      hsub_in ⟨by linarith, by linarith [min_le_right (sInf E) u]⟩
    linarith [csInf_le hbdd hw, min_le_left (sInf E) u]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem sSup_abs_sub_le_of_bounds {E : Set ℝ} {c γ l : ℝ} (hlc : l < c - γ)
    (hne : E.Nonempty) (hsub_in : Ioo l (c - γ) ⊆ E) (hsub_out : ∀ z ∈ E, z ≤ c + γ) :
    |sSup E - c| ≤ γ := by
  have hbdd : BddAbove E := ⟨c + γ, hsub_out⟩
  have hhi : sSup E ≤ c + γ := csSup_le hne hsub_out
  have hlo : c - γ ≤ sSup E := by
    by_contra h
    have hlt : max (sSup E) l < c - γ := max_lt (not_le.mp h) hlc
    have hw : (max (sSup E) l + (c - γ)) / 2 ∈ E :=
      hsub_in ⟨by linarith [le_max_right (sSup E) l], by linarith⟩
    linarith [le_csSup hbdd hw, le_max_left (sSup E) l]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem snapCell_interior_endpoints {M : ℕ} {Λ γ x : ℝ} (hΛ : 0 < Λ) (hγ0 : 0 ≤ γ)
    (hγ : 2 * γ < Λ) {fpAdd : ℝ → ℝ → ℝ} (hmono : Monotone (fpAdd x))
    (herr : ∀ z, |x + z| ≤ (M + 1) * Λ → |fpAdd x z - (x + z)| ≤ γ)
    {k : ℤ} (hk1 : -(M : ℤ) < k) (hk2 : k < (M : ℤ)) :
    ∃ a b : ℝ,
      Ioo a b ⊆ {z : ℝ | snapIdx M Λ (fpAdd x z) = k} ∧
      {z : ℝ | snapIdx M Λ (fpAdd x z) = k} ⊆ Icc a b ∧
      |a - (((k : ℝ) - 1 / 2) * Λ - x)| ≤ γ ∧
      |b - (((k : ℝ) + 1 / 2) * Λ - x)| ≤ γ := by
  set E : Set ℝ := {z : ℝ | snapIdx M Λ (fpAdd x z) = k}
  obtain ⟨hLo_lt, hLo_gt⟩ := fpAdd_threshold_bounds hΛ hγ0 hγ hmono herr
    (t := ((k : ℝ) - 1 / 2) * Λ) (abs_le.mpr ⟨by cast_nlinarith [hk1], by cast_nlinarith [hk2]⟩)
  obtain ⟨hHi_lt, hHi_gt⟩ := fpAdd_threshold_bounds hΛ hγ0 hγ hmono herr
    (t := ((k : ℝ) + 1 / 2) * Λ) (abs_le.mpr ⟨by cast_nlinarith [hk1], by cast_nlinarith [hk2]⟩)
  have hsub_inner : Ioo (((k : ℝ) - 1 / 2) * Λ + γ - x) (((k : ℝ) + 1 / 2) * Λ - γ - x) ⊆ E :=
    fun z ⟨hz1, hz2⟩ => by
      have hr : round (fpAdd x z / Λ) = k := round_eq_iff.mpr
        ⟨(le_div_iff₀ hΛ).mpr (hLo_gt z (by linarith)).le,
          (div_lt_iff₀ hΛ).mpr (hHi_lt z (by linarith))⟩
      simp only [E, Set.mem_ofPred_eq, snapIdx, hr, min_eq_right hk2.le, max_eq_right hk1.le]
  have hsub_outer : E ⊆ Icc (((k : ℝ) - 1 / 2) * Λ - γ - x) (((k : ℝ) + 1 / 2) * Λ + γ - x) :=
    fun z hz => by
      have hr : round (fpAdd x z / Λ) = k := by
        have hsnap : max (-(M : ℤ)) (min (M : ℤ) (round (fpAdd x z / Λ))) = k := hz
        have hmin : min (M : ℤ) (round (fpAdd x z / Λ)) = k := by
          rcases max_choice (-(M : ℤ)) (min (M : ℤ) (round (fpAdd x z / Λ))) with h | h <;> omega
        rcases min_choice (M : ℤ) (round (fpAdd x z / Λ)) with h | h <;> omega
      have hmem := round_eq_iff.mp hr
      have hge : ((k : ℝ) - 1 / 2) * Λ ≤ fpAdd x z := (le_div_iff₀ hΛ).mp hmem.1
      have hlt : fpAdd x z < ((k : ℝ) + 1 / 2) * Λ := (div_lt_iff₀ hΛ).mp hmem.2
      refine ⟨?_, ?_⟩
      · by_contra h
        linarith [hLo_lt z (by linarith)]
      · by_contra h
        linarith [hHi_gt z (by linarith)]
  have hne : E.Nonempty := ⟨(k : ℝ) * Λ - x, hsub_inner ⟨by linarith, by linarith⟩⟩
  have hbdd_lo : BddBelow E := ⟨_, fun _ hz => (hsub_outer hz).1⟩
  have hbdd_hi : BddAbove E := ⟨_, fun _ hz => (hsub_outer hz).2⟩
  refine ⟨sInf E, sSup E, fun z ⟨hz1, hz2⟩ => ?_,
    fun _ hz => ⟨csInf_le hbdd_lo hz, le_csSup hbdd_hi hz⟩,
    sInf_abs_sub_le_of_bounds (u := ((k : ℝ) + 1 / 2) * Λ - γ - x) (by linarith) hne
      (by simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hsub_inner)
      (fun _ hz => by linarith [(hsub_outer hz).1]),
    sSup_abs_sub_le_of_bounds (l := ((k : ℝ) - 1 / 2) * Λ + γ - x) (by linarith) hne
      (by simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hsub_inner)
      (fun _ hz => by linarith [(hsub_outer hz).2])⟩
  obtain ⟨z₁, hz₁, hz₁_lt⟩ := (csInf_lt_iff hbdd_lo hne).mp hz1
  obtain ⟨z₂, hz₂, hz₂_gt⟩ := (lt_csSup_iff hbdd_hi hne).mp hz2
  have hcomp : Monotone (fun w => snapIdx M Λ (fpAdd x w)) := (snapIdx_monotone M hΛ).comp hmono
  exact le_antisymm ((hcomp hz₂_gt.le).trans_eq hz₂) (hz₁.symm.trans_le (hcomp hz₁_lt.le))

private theorem snapCell_top_endpoint {M : ℕ} (hM : 0 < M) {Λ γ x : ℝ} (hΛ : 0 < Λ) (hγ0 : 0 ≤ γ)
    (hγ : 2 * γ < Λ) {fpAdd : ℝ → ℝ → ℝ} (hmono : Monotone (fpAdd x))
    (herr : ∀ z, |x + z| ≤ (M + 1) * Λ → |fpAdd x z - (x + z)| ≤ γ) :
    ∃ a : ℝ,
      Ioi a ⊆ {z : ℝ | snapIdx M Λ (fpAdd x z) = (M : ℤ)} ∧
      {z : ℝ | snapIdx M Λ (fpAdd x z) = (M : ℤ)} ⊆ Ici a ∧
      |a - (((M : ℝ) - 1 / 2) * Λ - x)| ≤ γ := by
  set E : Set ℝ := {z : ℝ | snapIdx M Λ (fpAdd x z) = (M : ℤ)}
  set c : ℝ := ((M : ℝ) - 1 / 2) * Λ - x
  obtain ⟨hLo_lt, hLo_gt⟩ := fpAdd_threshold_bounds hΛ hγ0 hγ hmono herr
    (t := ((M : ℝ) - 1 / 2) * Λ) (abs_le.mpr ⟨by cast_nlinarith [hM], by cast_nlinarith [hM]⟩)
  have hsub_inner : Ioi (c + γ) ⊆ E := fun z hz => by
    have hz' : ((M : ℝ) - 1 / 2) * Λ - x + γ < z := hz
    have hf : ((M : ℝ) - 1 / 2) * Λ < fpAdd x z := hLo_gt z (by linarith)
    have hr : (M : ℤ) ≤ round (fpAdd x z / Λ) := by
      rw [round_eq]
      exact Int.le_floor.mpr (by exact_mod_cast (show (M : ℝ) ≤ fpAdd x z / Λ + 1 / 2 by
        linarith [(lt_div_iff₀ hΛ).mpr hf]))
    simp only [E, Set.mem_ofPred_eq, snapIdx, min_eq_left hr,
      max_eq_right (by omega : -(M : ℤ) ≤ M)]
  have hsub_outer : E ⊆ Ici (c - γ) := fun z hz => by
    have hr : (M : ℤ) ≤ round (fpAdd x z / Λ) := by
      have hsnap : max (-(M : ℤ)) (min (M : ℤ) (round (fpAdd x z / Λ))) = M := hz
      have hmin : min (M : ℤ) (round (fpAdd x z / Λ)) = M := by
        rcases max_choice (-(M : ℤ)) (min (M : ℤ) (round (fpAdd x z / Λ))) with h | h <;> omega
      exact min_eq_left_iff.mp hmin
    have hge : ((M : ℝ) - 1 / 2) * Λ ≤ fpAdd x z :=
      (le_div_iff₀ hΛ).mp (by cast_linarith [hr, round_le_add_half (fpAdd x z / Λ)])
    by_contra h
    have hlt : z < ((M : ℝ) - 1 / 2) * Λ - x - γ := Set.mem_Ici.not.mp h |> not_le.mp
    linarith [hLo_lt z (by linarith)]
  have hne : E.Nonempty := ⟨c + γ + 1, hsub_inner (by simp)⟩
  have hbdd : BddBelow E := ⟨c - γ, fun _ hz => hsub_outer hz⟩
  refine ⟨sInf E, fun z hz => ?_, fun _ hz => csInf_le hbdd hz,
    sInf_abs_sub_le_of_bounds (u := c + γ + 1) (by linarith) hne
      (fun z hz => hsub_inner hz.1) (fun _ hz => hsub_outer hz)⟩
  obtain ⟨z₁, hz₁, hz₁_lt⟩ := (csInf_lt_iff hbdd hne).mp hz
  have hcomp : Monotone (fun w => snapIdx M Λ (fpAdd x w)) := (snapIdx_monotone M hΛ).comp hmono
  exact le_antisymm (Finset.mem_Icc.mp (snapIdx_mem_Icc M Λ (fpAdd x z))).2
    (hz₁.symm.trans_le (hcomp hz₁_lt.le))

private theorem snapCell_bot_endpoint {M : ℕ} (hM : 0 < M) {Λ γ x : ℝ} (hΛ : 0 < Λ) (hγ0 : 0 ≤ γ)
    (hγ : 2 * γ < Λ) {fpAdd : ℝ → ℝ → ℝ} (hmono : Monotone (fpAdd x))
    (herr : ∀ z, |x + z| ≤ (M + 1) * Λ → |fpAdd x z - (x + z)| ≤ γ) :
    ∃ b : ℝ,
      Iio b ⊆ {z : ℝ | snapIdx M Λ (fpAdd x z) = -(M : ℤ)} ∧
      {z : ℝ | snapIdx M Λ (fpAdd x z) = -(M : ℤ)} ⊆ Iic b ∧
      |b - ((-(M : ℝ) + 1 / 2) * Λ - x)| ≤ γ := by
  set E : Set ℝ := {z : ℝ | snapIdx M Λ (fpAdd x z) = -(M : ℤ)}
  set c : ℝ := (-(M : ℝ) + 1 / 2) * Λ - x
  obtain ⟨hHi_lt, hHi_gt⟩ := fpAdd_threshold_bounds hΛ hγ0 hγ hmono herr
    (t := (-(M : ℝ) + 1 / 2) * Λ) (abs_le.mpr ⟨by cast_nlinarith [hM], by cast_nlinarith [hM]⟩)
  have hsub_inner : Iio (c - γ) ⊆ E := fun z hz => by
    have hz' : z < (-(M : ℝ) + 1 / 2) * Λ - x - γ := hz
    have hf : fpAdd x z < (-(M : ℝ) + 1 / 2) * Λ := hHi_lt z (by linarith)
    have hr : round (fpAdd x z / Λ) ≤ -(M : ℤ) := by
      have h1 : fpAdd x z / Λ < -(M : ℝ) + 1 / 2 := (div_lt_iff₀ hΛ).mpr hf
      rw [round_eq]
      have h3 : ⌊fpAdd x z / Λ + 1 / 2⌋ < (-(M : ℤ) + 1 : ℤ) := Int.floor_lt.mpr (by cast_linarith)
      omega
    simp only [E, Set.mem_ofPred_eq, snapIdx, min_eq_right (by omega : round (fpAdd x z / Λ) ≤ M),
      max_eq_left hr]
  have hsub_outer : E ⊆ Iic (c + γ) := fun z hz => by
    have hr : round (fpAdd x z / Λ) ≤ -(M : ℤ) := by
      have hmin : min (M : ℤ) (round (fpAdd x z / Λ)) ≤ -(M : ℤ) := max_eq_left_iff.mp hz
      rcases min_choice (M : ℤ) (round (fpAdd x z / Λ)) with h | h <;> omega
    have hle : fpAdd x z ≤ (-(M : ℝ) + 1 / 2) * Λ :=
      (div_le_iff₀ hΛ).mp (by cast_linarith [hr, sub_half_lt_round (fpAdd x z / Λ)])
    by_contra h
    have hgt : (-(M : ℝ) + 1 / 2) * Λ - x + γ < z := Set.mem_Iic.not.mp h |> not_le.mp
    linarith [hHi_gt z (by linarith)]
  have hne : E.Nonempty := ⟨c - γ - 1, hsub_inner (by simp)⟩
  have hbdd : BddAbove E := ⟨c + γ, fun _ hz => hsub_outer hz⟩
  refine ⟨sSup E, fun z hz => ?_, fun _ hz => le_csSup hbdd hz,
    sSup_abs_sub_le_of_bounds (l := c - γ - 1) (by linarith) hne
      (fun z hz => hsub_inner hz.2) (fun _ hz => hsub_outer hz)⟩
  obtain ⟨z₂, hz₂, hz₂_gt⟩ := (lt_csSup_iff hbdd hne).mp hz
  have hcomp : Monotone (fun w => snapIdx M Λ (fpAdd x w)) := (snapIdx_monotone M hΛ).comp hmono
  exact le_antisymm ((hcomp hz₂_gt.le).trans_eq hz₂)
    (Finset.mem_Icc.mp (snapIdx_mem_Icc M Λ (fpAdd x z))).1

private theorem endpoint_shift_le {a b c x y Δ γ : ℝ}
    (ha : |a - (c - x)| ≤ γ) (hb : |b - (c - y)| ≤ γ) (hxy : |x - y| ≤ Δ) :
    |a - b| ≤ Δ + 2 * γ := by
  calc |a - b| = |(a - (c - x)) - (b - (c - y)) - (x - y)| := by ring_nf
    _ ≤ |(a - (c - x)) - (b - (c - y))| + |x - y| := abs_sub _ _
    _ ≤ |a - (c - x)| + |b - (c - y)| + |x - y| := by
        gcongr
        exact abs_sub _ _
    _ ≤ Δ + 2 * γ := by linarith

/-- Pointwise probability-ratio bound for `snappingIdxPMF` under a monotone approximate adder
with compact-box error `≤ γ < Λ / 2`. -/
theorem snappingIdxPMF_apply_le {M : ℕ} {Λ σ Δ γ x y : ℝ}
    (hΛ : 0 < Λ) (hσ : 0 < σ) (hγ : 2 * γ < Λ)
    (hx : |x| ≤ M * Λ) (hy : |y| ≤ M * Λ) (hxy : |x - y| ≤ Δ)
    {fpAdd : ℝ → ℝ → ℝ} (hmono : ∀ w, Monotone (fpAdd w))
    (herr : ∀ w z, |w| ≤ M * Λ → |w + z| ≤ (M + 1) * Λ → |fpAdd w z - (w + z)| ≤ γ)
    (k : ℤ) :
    snappingIdxPMF M Λ σ hΛ hσ (fpAdd x) (hmono x) k ≤
      ENNReal.ofReal (Real.exp ((Δ + 2 * γ) / σ + Real.log ((Λ + 2 * γ) / (Λ - 2 * γ)))) *
        snappingIdxPMF M Λ σ hΛ hσ (fpAdd y) (hmono y) k := by
  have hγ0 : 0 ≤ γ := (abs_nonneg _).trans
    (herr 0 0 (by simpa using mul_nonneg (Nat.cast_nonneg M) hΛ.le)
      (by simpa using mul_nonneg (by positivity : (0 : ℝ) ≤ (M : ℝ) + 1) hΛ.le))
  have hΔ : 0 ≤ Δ := (abs_nonneg _).trans hxy
  have hratio_ge : 1 ≤ (Λ + 2 * γ) / (Λ - 2 * γ) := (one_le_div (by linarith)).mpr (by linarith)
  have hexp_eq : Real.exp ((Δ + 2 * γ) / σ + Real.log ((Λ + 2 * γ) / (Λ - 2 * γ))) =
      ((Λ + 2 * γ) / (Λ - 2 * γ)) * Real.exp ((Δ + 2 * γ) / σ) := by
    rw [Real.exp_add, Real.exp_log (lt_of_lt_of_le zero_lt_one hratio_ge), mul_comm]
  have hfac_ge : Real.exp ((Δ + 2 * γ) / σ) ≤
      Real.exp ((Δ + 2 * γ) / σ + Real.log ((Λ + 2 * γ) / (Λ - 2 * γ))) :=
    hexp_eq ▸ le_mul_of_one_le_left (Real.exp_pos _).le hratio_ge
  rw [snappingIdxPMF_apply, snappingIdxPMF_apply]
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · have hconst : ∀ w z, snapIdx 0 Λ (fpAdd w z) = 0 := fun w z =>
      le_antisymm (Finset.mem_Icc.mp (snapIdx_mem_Icc 0 Λ (fpAdd w z))).2
        (Finset.mem_Icc.mp (snapIdx_mem_Icc 0 Λ (fpAdd w z))).1
    simp only [hconst]
    exact le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.mpr
      (Real.one_le_exp (add_nonneg (by positivity) (Real.log_nonneg hratio_ge))))
  · by_cases hk_mem : k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ)
    · rw [Finset.mem_Icc] at hk_mem
      rcases eq_or_lt_of_le hk_mem.1 with rfl | hk_gt
      · obtain ⟨bx, hx1, hx2, hx_e⟩ := snapCell_bot_endpoint hM hΛ hγ0 hγ (hmono x) (herr x · hx)
        obtain ⟨by_, hy1, hy2, hy_e⟩ := snapCell_bot_endpoint hM hΛ hγ0 hγ (hmono y) (herr y · hy)
        rw [laplaceMeasure_eq_of_ae_eq hσ measurableSet_Iio measurableSet_Iic Iio_ae_eq_Iic hx1 hx2,
          laplaceMeasure_eq_of_ae_eq hσ measurableSet_Iio measurableSet_Iic Iio_ae_eq_Iic hy1 hy2]
        exact (laplaceMeasure_translate_le hσ (d := by_ - bx)
          (abs_sub_comm bx by_ ▸ endpoint_shift_le hx_e hy_e hxy) measurableSet_Iio
          (Set.ext fun z => by simp [Set.mem_Iio])).trans
          (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hfac_ge) zero_le)
      · rcases eq_or_lt_of_le hk_mem.2 with rfl | hk_lt
        · obtain ⟨ax, hx1, hx2, hx_e⟩ := snapCell_top_endpoint hM hΛ hγ0 hγ (hmono x) (herr x · hx)
          obtain ⟨ay, hy1, hy2, hy_e⟩ := snapCell_top_endpoint hM hΛ hγ0 hγ (hmono y) (herr y · hy)
          have hEq : ∀ {a : ℝ} {E : Set ℝ}, Ioi a ⊆ E → E ⊆ Ici a →
              laplaceMeasure 0 σ E = laplaceMeasure 0 σ (Ioi a) :=
            laplaceMeasure_eq_of_ae_eq hσ measurableSet_Ioi measurableSet_Ici Ioi_ae_eq_Ici
          rw [hEq hx1 hx2, hEq hy1 hy2]
          exact (laplaceMeasure_translate_le hσ (d := ay - ax)
            (abs_sub_comm ax ay ▸ endpoint_shift_le hx_e hy_e hxy) measurableSet_Ioi
            (Set.ext fun z => by simp [Set.mem_Ioi])).trans
            (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hfac_ge) zero_le)
        · obtain ⟨ax, bx, hx1, hx2, hax_e, hbx_e⟩ :=
            snapCell_interior_endpoints hΛ hγ0 hγ (hmono x) (herr x · hx) hk_gt hk_lt
          obtain ⟨ay, by_, hy1, hy2, hay_e, hby_e⟩ :=
            snapCell_interior_endpoints hΛ hγ0 hγ (hmono y) (herr y · hy) hk_gt hk_lt
          have hEq : ∀ {a b : ℝ} {E : Set ℝ}, Ioo a b ⊆ E → E ⊆ Icc a b →
              laplaceMeasure 0 σ E = laplaceMeasure 0 σ (Ioo a b) :=
            laplaceMeasure_eq_of_ae_eq hσ measurableSet_Ioo measurableSet_Icc Ioo_ae_eq_Icc
          rw [hEq hx1 hx2, hEq hy1 hy2]
          have hratio_le : (bx - ax) / (by_ - ay) ≤ (Λ + 2 * γ) / (Λ - 2 * γ) :=
            div_le_div₀ (by linarith [abs_le.mp hax_e, abs_le.mp hbx_e])
              (by linarith [abs_le.mp hax_e, abs_le.mp hbx_e])
              (by linarith [abs_le.mp hay_e, abs_le.mp hby_e])
              (by linarith [abs_le.mp hay_e, abs_le.mp hby_e])
          refine (laplaceMeasure_Ioo_le_affine hσ
            (by linarith [abs_le.mp hax_e, abs_le.mp hbx_e])
            (by linarith [abs_le.mp hay_e, abs_le.mp hby_e])
            (endpoint_shift_le hax_e hay_e hxy) (endpoint_shift_le hbx_e hby_e hxy)).trans ?_
          rw [hexp_eq]
          gcongr
    · have hempty : ∀ w, {z : ℝ | snapIdx M Λ (fpAdd w z) = k} = ∅ := fun w =>
        Set.eq_empty_iff_forall_notMem.mpr fun z h => hk_mem (h ▸ snapIdx_mem_Icc M Λ (fpAdd w z))
      simp [hempty]

/-- **Pure differential privacy of the perturbed-grid clamped Laplace snapping mechanism**:
for any monotone approximate adder `fpAdd` with compact-box error `≤ γ < Λ / 2` on
`|w + z| ≤ (M + 1) Λ` and any query `q` of sensitivity `Δ`, `snappingMechanism` is pure
`((Δ + 2 γ) / σ + log ((Λ + 2 γ) / (Λ - 2 γ)), 0)`-differentially private. Note that adders
factoring through exact real addition `w + z` already attain `(Δ / σ, 0)`-DP by post-processing;
this theorem covers general non-factoring monotone adders such as rounded-noise floating-point
addition `fun w z => roundFP (w + roundFP z)`. -/
theorem differentiallyPrivate_snappingMechanism {D : Type*} {Adj : D → D → Prop}
    (M : ℕ) {Λ σ Δ γ : ℝ} (hΛ : 0 < Λ) (hσ : 0 < σ) (hγ : 2 * γ < Λ)
    {fpAdd : ℝ → ℝ → ℝ} (hmono : ∀ w, Monotone (fpAdd w))
    (herr : ∀ w z, |w| ≤ M * Λ → |w + z| ≤ (M + 1) * Λ → |fpAdd w z - (w + z)| ≤ γ)
    {q : D → ℝ} (hq : Sensitivity Adj q Δ) :
    DifferentiallyPrivate Adj (snappingMechanism M Λ σ hΛ hσ fpAdd hmono q)
      ((Δ + 2 * γ) / σ + Real.log ((Λ + 2 * γ) / (Λ - 2 * γ))) 0 := by
  have hidx : DifferentiallyPrivate Adj
      (fun x => snappingIdxPMF M Λ σ hΛ hσ (fpAdd (clampReal (M * Λ) (q x))) (hmono _))
      ((Δ + 2 * γ) / σ + Real.log ((Λ + 2 * γ) / (Λ - 2 * γ))) 0 := by
    refine DifferentiallyPrivate.of_apply_le fun x y hxy k => ?_
    have hB : 0 ≤ (M : ℝ) * Λ := by positivity
    exact snappingIdxPMF_apply_le hΛ hσ hγ (clampReal_abs_le hB (q x))
      (clampReal_abs_le hB (q y)) ((clampReal_sub_le (M * Λ) (q x) (q y)).trans (hq hxy))
      hmono herr k
  exact hidx.map (fun k : ℤ => (k : ℝ) * Λ)

/-- **Exact-addition specialization (`γ = 0`)**: with exact real addition, `snappingMechanism`
preserves exact `(Δ / σ, 0)`-differential privacy. -/
theorem differentiallyPrivate_snappingMechanism_exact {D : Type*} {Adj : D → D → Prop}
    (M : ℕ) {Λ σ Δ : ℝ} (hΛ : 0 < Λ) (hσ : 0 < σ) {q : D → ℝ} (hq : Sensitivity Adj q Δ) :
    DifferentiallyPrivate Adj
      (snappingMechanism M Λ σ hΛ hσ (· + ·) (fun _ _ _ h => add_le_add le_rfl h) q)
      (Δ / σ) 0 := by
  have h := differentiallyPrivate_snappingMechanism M (γ := 0) hΛ hσ (by linarith)
    (fpAdd := (· + ·)) (fun _ _ _ h => add_le_add le_rfl h)
    (fun _ _ _ _ => by simp) hq
  simpa [div_self hΛ.ne'] using h

private theorem binFloat_roundNoiseAdd_err {k M : ℕ} (hM : 3 * M + 3 < 2 ^ k) {Λ : ℝ} (hΛ : 0 < Λ)
    {roundFP : ℝ → ℝ} (hround : ∀ t, IsNearestBinFloat k t (roundFP t))
    {w z : ℝ} (hw : |w| ≤ M * Λ) (hbox : |w + z| ≤ (M + 1) * Λ) :
    |roundFP (w + roundFP z) - (w + z)| ≤
      (2 : ℝ) ^ (-(k + 1 : ℤ)) * ((3 * M + 3 : ℝ) * Λ) := by
  set u : ℝ := (2 : ℝ) ^ (-(k + 1 : ℤ))
  have hu0 : 0 ≤ u := by positivity
  have hz : |z| ≤ (2 * M + 1 : ℝ) * Λ := by
    have htri : |z| ≤ |w + z| + |w| := by
      simpa [sub_eq_add_neg] using abs_sub (w + z) w
    linarith
  have hrz : |roundFP z - z| ≤ u * ((2 * M + 1 : ℝ) * Λ) :=
    (abs_sub_le_unitRoundoff_mul (hround z)).trans (mul_le_mul_of_nonneg_left hz hu0)
  have hsum : |w + roundFP z| ≤ ((M + 1 : ℝ) + u * (2 * M + 1 : ℝ)) * Λ := by
    have htri : |w + roundFP z| ≤ |w + z| + |roundFP z - z| := by
      rw [show w + roundFP z = (w + z) + (roundFP z - z) by ring]
      exact abs_add_le _ _
    linarith
  have hrsum : |roundFP (w + roundFP z) - (w + roundFP z)| ≤
      u * (((M + 1 : ℝ) + u * (2 * M + 1 : ℝ)) * Λ) :=
    (abs_sub_le_unitRoundoff_mul (hround (w + roundFP z))).trans
      (mul_le_mul_of_nonneg_left hsum hu0)
  have hu_small : u * (2 * M + 1 : ℝ) ≤ 1 := by
    have h2M : (2 * M + 1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
      have hnat : 2 * M + 1 ≤ 2 ^ (k + 1) := by
        have : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ k)
        omega
      exact_mod_cast hnat
    have hpow : u * (2 : ℝ) ^ (k + 1) = 1 := by
      dsimp only [u]
      rw [show -(k + 1 : ℤ) = -((k + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
      field_simp
    calc u * (2 * M + 1 : ℝ) ≤ u * (2 : ℝ) ^ (k + 1) :=
          mul_le_mul_of_nonneg_left h2M hu0
      _ = 1 := hpow
  have htri_all : |roundFP (w + roundFP z) - (w + z)| ≤
      |roundFP (w + roundFP z) - (w + roundFP z)| + |roundFP z - z| := by
    rw [show roundFP (w + roundFP z) - (w + z) =
      (roundFP (w + roundFP z) - (w + roundFP z)) + (roundFP z - z) by ring]
    exact abs_add_le _ _
  calc |roundFP (w + roundFP z) - (w + z)|
      ≤ u * (((M + 1 : ℝ) + u * (2 * M + 1 : ℝ)) * Λ) + u * ((2 * M + 1 : ℝ) * Λ) := by
          linarith
    _ = u * (((3 * M + 2 : ℝ) + u * (2 * M + 1 : ℝ)) * Λ) := by ring
    _ ≤ u * (((3 * M + 2 : ℝ) + 1) * Λ) := by gcongr
    _ = u * ((3 * M + 3 : ℝ) * Λ) := by ring

/-- **IEEE-754 `k`-bit rounded-noise floating-point specialization of `snappingMechanism`**: for any
nearest-float rounding operator `roundFP` (automatically monotone by `isNearestBinFloat_monotone`)
and clamp bound `3 * M + 3 < 2 ^ k`, snapping with the non-factoring floating-point adder
`fpAdd w z := roundFP (w + roundFP z)` (rounding the noise sample to a `k`-bit float before
floating-point addition, as in finite-precision additive-noise implementations) achieves pure
`((Δ + 2 γ) / σ + log ((Λ + 2 γ) / (Λ - 2 γ)), 0)`-DP with `γ = 2^{-(k + 1)} · (3 M + 3) · Λ`.
Unlike `fun w z => roundFP (w + z)`, this adder does not factor through exact real addition
`w + z`, so post-processing of the exact Laplace mechanism does not apply. -/
theorem differentiallyPrivate_snappingMechanism_binFloat {D : Type*} {Adj : D → D → Prop}
    {k M : ℕ} (hM : 3 * M + 3 < 2 ^ k) {Λ σ Δ : ℝ} (hΛ : 0 < Λ) (hσ : 0 < σ)
    {roundFP : ℝ → ℝ} (hround : ∀ t, IsNearestBinFloat k t (roundFP t))
    {q : D → ℝ} (hq : Sensitivity Adj q Δ) :
    let γ : ℝ := (2 : ℝ) ^ (-(k + 1 : ℤ)) * ((3 * M + 3 : ℝ) * Λ)
    DifferentiallyPrivate Adj
      (snappingMechanism M Λ σ hΛ hσ (fun w z => roundFP (w + roundFP z))
        (fun _ => (isNearestBinFloat_monotone hround).comp fun _ _ h =>
          add_le_add le_rfl (isNearestBinFloat_monotone hround h)) q)
      ((Δ + 2 * γ) / σ + Real.log ((Λ + 2 * γ) / (Λ - 2 * γ))) 0 := by
  intro γ
  have hγ : 2 * γ < Λ := by
    have hM' : (3 * M + 3 : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast hM
    have hpow : (2 : ℝ) * (2 : ℝ) ^ (-(k + 1 : ℤ)) * (2 : ℝ) ^ k = 1 := by
      rw [show -(k + 1 : ℤ) = -((k + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, pow_succ]
      field_simp
    have hpos2 : (0 : ℝ) < 2 * (2 : ℝ) ^ (-(k + 1 : ℤ)) := by positivity
    calc 2 * γ = (2 * (2 : ℝ) ^ (-(k + 1 : ℤ)) * (3 * M + 3 : ℝ)) * Λ := by
            dsimp only [γ]
            ring
      _ < (2 * (2 : ℝ) ^ (-(k + 1 : ℤ)) * (2 : ℝ) ^ k) * Λ := by gcongr
      _ = Λ := by rw [hpow, one_mul]
  exact differentiallyPrivate_snappingMechanism M (Λ := Λ) (σ := σ) (Δ := Δ) (γ := γ)
    hΛ hσ hγ (fpAdd := fun w z => roundFP (w + roundFP z))
    (fun _ => (isNearestBinFloat_monotone hround).comp fun _ _ h =>
      add_le_add le_rfl (isNearestBinFloat_monotone hround h))
    (fun _ _ hw hbox => binFloat_roundNoiseAdd_err hM hΛ hround hw hbox) hq

/-- **OpenDP `Measurement` for the perturbed-grid snapping mechanism**: maps `absDistMetric` to
`pureDPMeasure` with `privacyMap d = (d + 2 γ) / σ + log ((Λ + 2 γ) / (Λ - 2 γ))`, composing
directly with `approxTransformation` and `fpBoundedSumTransformation`. -/
@[expose] noncomputable def snappingMeasurement (M : ℕ) (Λ σ γ : ℝ)
    (hΛ : 0 < Λ) (hσ : 0 < σ) (hγ : 2 * γ < Λ)
    (fpAdd : ℝ → ℝ → ℝ) (hmono : ∀ w, Monotone (fpAdd w))
    (herr : ∀ w z, |w| ≤ M * Λ → |w + z| ≤ (M + 1) * Λ → |fpAdd w z - (w + z)| ≤ γ) :
    Measurement (β := ℝ) Set.univ absDistMetric pureDPMeasure.toPrivacyMeasure where
  eval := snappingMechanism M Λ σ hΛ hσ fpAdd hmono _root_.id
  privacyMap d := (d + 2 * γ) / σ + Real.log ((Λ + 2 * γ) / (Λ - 2 * γ))
  privacy d x y _ _ hxy S := by
    have hdp := differentiallyPrivate_snappingMechanism M hΛ hσ hγ hmono herr
      (Adj := fun a b : ℝ => |a - b| ≤ d) (q := _root_.id) fun _ _ h => h
    simpa only [add_zero] using hdp hxy S

private theorem snapIdx_abs_sub_le {M : ℕ} {Λ γ x z : ℝ} (hΛ : 0 < Λ) (hγ0 : 0 ≤ γ)
    (hγ : 2 * γ < Λ) (hx : |x| ≤ M * Λ) {fpAdd : ℝ → ℝ → ℝ} (hmono : Monotone (fpAdd x))
    (herr : ∀ w, |x + w| ≤ (M + 1) * Λ → |fpAdd x w - (x + w)| ≤ γ) :
    |(snapIdx M Λ (fpAdd x z) : ℝ) * Λ - x| ≤ |z| + γ + Λ / 2 := by
  by_cases hwin : |x + z| ≤ (M + 1) * Λ
  · have hclamp_snap : (snapIdx M Λ (fpAdd x z) : ℝ) * Λ =
        clampReal (M * Λ) ((round (fpAdd x z / Λ) : ℝ) * Λ) := by
      simp only [snapIdx, clampReal]
      rw [Int.cast_max, Int.cast_min, Int.cast_neg, Int.cast_natCast,
        max_mul_of_nonneg _ _ hΛ.le, min_mul_of_nonneg _ _ hΛ.le, neg_mul]
    rw [hclamp_snap]
    have h1 : |clampReal (M * Λ) ((round (fpAdd x z / Λ) : ℝ) * Λ) - x| ≤
        |(round (fpAdd x z / Λ) : ℝ) * Λ - x| := by
      simpa [clampReal_eq_self hx] using
        clampReal_sub_le (M * Λ) ((round (fpAdd x z / Λ) : ℝ) * Λ) x
    have h2 : |(round (fpAdd x z / Λ) : ℝ) * Λ - fpAdd x z| ≤ Λ / 2 := by
      have hrew : (round (fpAdd x z / Λ) : ℝ) * Λ - fpAdd x z =
          -((fpAdd x z / Λ - round (fpAdd x z / Λ)) * Λ) := by
        field_simp
        ring
      rw [hrew, abs_neg, abs_mul, abs_of_pos hΛ]
      nlinarith [abs_sub_round (fpAdd x z / Λ)]
    have htri : |(round (fpAdd x z / Λ) : ℝ) * Λ - x| ≤
        |(round (fpAdd x z / Λ) : ℝ) * Λ - fpAdd x z| + |fpAdd x z - (x + z)| + |z| := by
      have h1' : |(round (fpAdd x z / Λ) : ℝ) * Λ - x| ≤
          |(round (fpAdd x z / Λ) : ℝ) * Λ - fpAdd x z| + |(fpAdd x z - (x + z)) + z| := by
        rw [show (round (fpAdd x z / Λ) : ℝ) * Λ - x =
          ((round (fpAdd x z / Λ) : ℝ) * Λ - fpAdd x z) + ((fpAdd x z - (x + z)) + z) by ring]
        exact abs_add_le _ _
      linarith [abs_add_le (fpAdd x z - (x + z)) z]
    linarith [herr z hwin]
  · rcases lt_or_ge ((M + 1) * Λ) (x + z) with hhi | hlo
    · have hf := (fpAdd_threshold_bounds hΛ hγ0 hγ hmono herr (t := (M : ℝ) * Λ + Λ / 2)
        (by rw [abs_of_nonneg (by positivity)])).2 z (by linarith)
      have hge : (M : ℤ) ≤ round (fpAdd x z / Λ) := by
        rw [round_eq]
        exact Int.le_floor.mpr (by exact_mod_cast (show (M : ℝ) ≤ fpAdd x z / Λ + 1 / 2 by
          linarith [(lt_div_iff₀ hΛ).mpr (show ((M : ℝ) - 1 / 2) * Λ < fpAdd x z by linarith)]))
      have hsnap_eq : snapIdx M Λ (fpAdd x z) = M := by
        simp only [snapIdx, min_eq_left hge, max_eq_right (by omega : -(M : ℤ) ≤ M)]
      rw [hsnap_eq, Int.cast_natCast, abs_of_nonneg (by linarith [(abs_le.mp hx).2])]
      linarith [le_abs_self z]
    · have hneg : x + z < -((M + 1) * Λ) := by
        rcases abs_cases (x + z) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
      have hf := (fpAdd_threshold_bounds hΛ hγ0 hγ hmono herr (t := -((M : ℝ) * Λ + Λ / 2))
        (by rw [abs_neg, abs_of_nonneg (by positivity)])).1 z (by linarith)
      have hle : round (fpAdd x z / Λ) ≤ -(M : ℤ) := by
        have h1 : fpAdd x z / Λ < -(M : ℝ) - 1 / 2 := (div_lt_iff₀ hΛ).mpr (by linarith)
        rw [round_eq]
        have h2 : ⌊fpAdd x z / Λ + 1 / 2⌋ < (-(M : ℤ) + 1 : ℤ) :=
          Int.floor_lt.mpr (by cast_linarith)
        omega
      have hsnap_eq : snapIdx M Λ (fpAdd x z) = -(M : ℤ) := by
        simp only [snapIdx, min_eq_right (by omega : round (fpAdd x z / Λ) ≤ M), max_eq_left hle]
      rw [hsnap_eq, Int.cast_neg, Int.cast_natCast, neg_mul,
        abs_of_nonpos (by linarith [(abs_le.mp hx).1])]
      linarith [neg_le_abs z]

/-- **Accuracy tail bound for `snappingMechanism` (for every `r : ℝ`)**: for any clamped input
`|q x| ≤ M * Λ` and any threshold `r : ℝ`, the snapped output deviates from `q x` by more than
`r + γ + Λ / 2` with probability at most `exp (-r / σ)`. -/
theorem snappingMechanism_accuracy {D : Type*} (M : ℕ) {Λ σ γ : ℝ}
    (hΛ : 0 < Λ) (hσ : 0 < σ) (hγ : 2 * γ < Λ)
    {fpAdd : ℝ → ℝ → ℝ} (hmono : ∀ w, Monotone (fpAdd w))
    (herr : ∀ w z, |w| ≤ M * Λ → |w + z| ≤ (M + 1) * Λ → |fpAdd w z - (w + z)| ≤ γ)
    {q : D → ℝ} {x : D} (hx : |q x| ≤ M * Λ) (r : ℝ) :
    (snappingMechanism M Λ σ hΛ hσ fpAdd hmono q x).toOuterMeasure
        {y : ℝ | r + γ + Λ / 2 < |y - q x|} ≤
      ENNReal.ofReal (Real.exp (-r / σ)) := by
  have hγ0 : 0 ≤ γ := (abs_nonneg _).trans
    (herr 0 0 (by simpa using mul_nonneg (Nat.cast_nonneg M) hΛ.le)
      (by simpa using mul_nonneg (by positivity : (0 : ℝ) ≤ (M : ℝ) + 1) hΛ.le))
  rcases le_total 0 r with hr | hr
  · have hsame : snappingMechanism M Λ σ hΛ hσ fpAdd hmono q x =
        snappingPMF M Λ σ hΛ hσ (fpAdd (q x)) (hmono (q x)) := by
      simp only [snappingMechanism, clampReal_eq_self hx]
    rw [hsame, snappingPMF_eq_map, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
    set S : Set ℤ := {k : ℤ | r + γ + Λ / 2 < |(k : ℝ) * Λ - q x|}
    have hmeas : ∀ k : ℤ, MeasurableSet {z : ℝ | snapIdx M Λ (fpAdd (q x) z) = k} := fun k =>
      ((snapIdx_monotone M hΛ).comp (hmono (q x))).measurable (MeasurableSet.singleton k)
    have hsupp : ∀ k : ℤ, k ∉ Finset.Icc (-(M : ℤ)) (M : ℤ) →
        S.indicator (snappingIdxPMF M Λ σ hΛ hσ (fpAdd (q x)) (hmono (q x))) k = 0 := fun k hk => by
      have hempty : {z : ℝ | snapIdx M Λ (fpAdd (q x) z) = k} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun z h => hk (h ▸ snapIdx_mem_Icc M Λ (fpAdd (q x) z))
      simp [Set.indicator_apply, snappingIdxPMF_apply, hempty]
    change ∑' k : ℤ, S.indicator (snappingIdxPMF M Λ σ hΛ hσ (fpAdd (q x)) (hmono (q x))) k ≤ _
    rw [tsum_eq_sum hsupp]
    have hfilt : ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          S.indicator (snappingIdxPMF M Λ σ hΛ hσ (fpAdd (q x)) (hmono (q x))) k =
        ∑ k ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (· ∈ S),
          laplaceMeasure 0 σ {z : ℝ | snapIdx M Λ (fpAdd (q x) z) = k} := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => by
        by_cases hk : k ∈ S <;> simp [hk, snappingIdxPMF_apply]
    have hdisj : Set.PairwiseDisjoint
        (((Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (· ∈ S)) : Set ℤ)
        fun k => {z : ℝ | snapIdx M Λ (fpAdd (q x) z) = k} := fun _ _ _ _ hne =>
      Set.disjoint_left.mpr fun _ h1 h2 => hne (h1.symm.trans h2)
    have hunion : (⋃ k ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (· ∈ S),
        {z : ℝ | snapIdx M Λ (fpAdd (q x) z) = k}) =
        {z : ℝ | r + γ + Λ / 2 < |(snapIdx M Λ (fpAdd (q x) z) : ℝ) * Λ - q x|} := by
      ext z
      simp only [Set.mem_iUnion, Finset.mem_filter, Set.mem_ofPred_eq, S]
      exact ⟨fun ⟨_, ⟨_, hkS⟩, h⟩ => h ▸ hkS, fun hz => ⟨_, ⟨snapIdx_mem_Icc M Λ _, hz⟩, rfl⟩⟩
    rw [hfilt, ← measure_biUnion_finset hdisj fun k _ => hmeas k, hunion]
    have hsub : {z : ℝ | r + γ + Λ / 2 < |(snapIdx M Λ (fpAdd (q x) z) : ℝ) * Λ - q x|} ⊆
        {z : ℝ | r < |z|} := fun z hz => by
      have hle := snapIdx_abs_sub_le hΛ hγ0 hγ hx (hmono (q x)) (herr (q x) · hx) (z := z)
      simp only [Set.mem_ofPred_eq] at hz ⊢
      linarith
    exact (measure_mono hsub).trans_eq
      (by simpa only [sub_zero] using laplaceMeasure_abs_sub_gt 0 hσ hr)
  · exact (Probability.PMF.toOuterMeasure_le_one _ _).trans
      (ENNReal.one_le_ofReal.mpr (Real.one_le_exp (div_nonneg (neg_nonneg.mpr hr) hσ.le)))

end Snapping

section Witnesses

/-- Concrete non-vacuous witness of the IEEE-754 64-bit (`k = 52`) rounded-noise snapping mechanism
(`M = 100`, `Λ = 1`, `σ = 1`, `fpAdd w z := roundFP (w + roundFP z)`) on the concrete `0`/`1`
counting query, witnessing joint satisfiability of `IsNearestBinFloat 52` + `Monotone`, pure
`ε`-DP with `ε < 1 + 1 / 1000`, and non-trivial accuracy tail
`Pr[|Y - 0| > 5 + γ + 1 / 2] ≤ exp (-5) < 1`. -/
private example :
    let γ : ℝ := (2 : ℝ) ^ (-53 : ℤ) * 303
    let q : Bool → ℝ := fun b => if b then 1 else 0
    ∃ (roundFP : ℝ → ℝ) (hround : ∀ t, IsNearestBinFloat 52 t (roundFP t)),
      let hmono := fun _ : ℝ =>
        (isNearestBinFloat_monotone hround).comp fun _ _ h =>
          add_le_add le_rfl (isNearestBinFloat_monotone hround h)
      DifferentiallyPrivate (fun b₁ b₂ => b₁ ≠ b₂)
        (snappingMechanism 100 1 1 zero_lt_one zero_lt_one
          (fun w z => roundFP (w + roundFP z)) hmono q)
        ((1 + 2 * γ) / 1 + Real.log ((1 + 2 * γ) / (1 - 2 * γ))) 0 ∧
      (1 + 2 * γ) / 1 + Real.log ((1 + 2 * γ) / (1 - 2 * γ)) < 1 + 1 / 1000 ∧
      (snappingMechanism 100 1 1 zero_lt_one zero_lt_one
        (fun w z => roundFP (w + roundFP z)) hmono q false).toOuterMeasure
        {y : ℝ | 5 + γ + 1 / 2 < |y - q false|} ≤
        ENNReal.ofReal (Real.exp (-5)) ∧
      ENNReal.ofReal (Real.exp (-5)) < 1 := by
  intro γ q
  obtain ⟨bround, hb⟩ := exists_bankersRound (k := 52) (by omega)
  have hround : ∀ t, IsNearestBinFloat 52 t (bround t) := fun t => (hb t).1
  have hq : Sensitivity (fun b₁ b₂ : Bool => b₁ ≠ b₂) q 1 := by
    intro b₁ b₂ _
    cases b₁ <;> cases b₂ <;> norm_num [q]
  have hγ_eq : (2 : ℝ) ^ (-((52 : ℕ) + 1 : ℤ)) * ((3 * (100 : ℕ) + 3 : ℝ) * 1) = γ := by
    norm_num [γ]
  have hdp := differentiallyPrivate_snappingMechanism_binFloat (k := 52) (M := 100)
    (by norm_num) zero_lt_one zero_lt_one hround hq
  have hacc := snappingMechanism_accuracy (M := 100) (Λ := 1) (σ := 1) (γ := γ)
    zero_lt_one zero_lt_one (by norm_num [γ])
    (fpAdd := fun w z => bround (w + bround z))
    (fun _ => (isNearestBinFloat_monotone hround).comp fun _ _ h =>
      add_le_add le_rfl (isNearestBinFloat_monotone hround h))
    (fun w z hw hbox =>
      (binFloat_roundNoiseAdd_err (k := 52) (M := 100) (by norm_num) zero_lt_one hround
        hw hbox).trans_eq hγ_eq)
    (q := q) (x := false) (by norm_num [q]) 5
  have hε_lt : (1 + 2 * γ) / 1 + Real.log ((1 + 2 * γ) / (1 - 2 * γ)) < 1 + 1 / 1000 := by
    have hlog : Real.log ((1 + 2 * γ) / (1 - 2 * γ)) ≤ (1 + 2 * γ) / (1 - 2 * γ) - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num [γ])
    have hnum : (1 + 2 * γ) / 1 + ((1 + 2 * γ) / (1 - 2 * γ) - 1) < 1 + 1 / 1000 := by
      norm_num [γ]
    linarith
  refine ⟨bround, hround, ?_, hε_lt, by simpa using hacc,
    ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr (by norm_num))⟩
  dsimp only at hdp
  rwa [hγ_eq] at hdp

end Witnesses

end Cslib.Privacy
