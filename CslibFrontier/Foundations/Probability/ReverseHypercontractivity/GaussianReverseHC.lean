/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Probability.Gaussian.NoiseOperator
public import CslibFrontier.Foundations.Probability.Gaussian.Wishart
public import CslibFrontier.Foundations.Probability.ReverseHypercontractivity.WeightedReverseHolder
public import Mathlib.LinearAlgebra.Matrix.PosDef
import CslibFrontier.Foundations.BooleanAnalysis.CentralLimit
import CslibFrontier.Foundations.BooleanAnalysis.Noise
import CslibFrontier.Foundations.BooleanAnalysis.ReverseHypercontractivity
import CslibFrontier.Foundations.Data.BitString.Sign
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BlockDiagonalOrder
import CslibFrontier.Foundations.Probability.Gaussian.Borell
import CslibFrontier.Foundations.Probability.Gaussian.CDF
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Gaussian Reverse Hypercontractivity and Staircase Gram Matrices

Formalizes `n`-dimensional Gaussian reverse hypercontractivity (classical result of Borell
[Borell1982], obtained here via a 2D correlated Rademacher CLT from discrete Boolean reverse
hypercontractivity [ODonnell2014] and `correlatedGaussianPi_sum` tensorization; compare also the
infinite-space remark in [MosselOleszkiewiczSen2013], Section 12.3, p. 28, which omits the
extension), Gaussian reverse small-set expansion, and a Gaussian-space multivariate `k`-function
reverse hypercontractivity theorem stated directly against
`Cslib.ForMathlib.ProbabilityTheory.gaussianRows` for positive-definite staircase Gram matrices
(using the staircase Gram matrix, Schur-complement criterion, and recursive threshold `c_R` of
[GuruswamiLi2026], Definition 2.2, Proposition 2.3, and Definition 2.9, pp. 5-9, unrefereed
preprint).

## Main definitions and results

* `gaussian_two_function_reverseHC_correlated`, `gaussian_two_function_reverseHC`,
  `gaussian_one_function_reverseHC`, `gaussian_reverse_small_set_expansion`: Gaussian reverse
  hypercontractivity and reverse small-set expansion.
* `staircaseGram`, `staircaseGram_diag`, `staircaseGram_of_lt`, `staircaseGram_of_gt`,
  `staircaseGram_isHermitian`, `staircaseTail`, `staircaseTail_apply`, `staircaseGram_posDef_iff`,
  `staircaseThreshold`, `staircaseThreshold_zero`, `staircaseThreshold_one`,
  `staircaseThreshold_succ`, `staircaseThreshold_pos_and_le_one`, `staircaseThreshold_step_corr`,
  `multivariate_gaussian_reverseHC`: staircase Gram matrices, recursive threshold, and multivariate
  Gaussian reverse hypercontractivity under `gaussianRows ι (staircaseGram r)`.

## References

* [C. Borell, *Positivity improving operators and hypercontractivity*][Borell1982]
* [E. Mossel, K. Oleszkiewicz, A. Sen, *On Reverse Hypercontractivity*][MosselOleszkiewiczSen2013]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
* [V. Guruswami, S. Li, *Multivariate Reverse Hypercontractivity on the Sphere and Robust Hardness
  of Promise CSPs*][GuruswamiLi2026] (unrefereed preprint, arXiv:2612.25490v2 / ECCC TR26-374)
* Existing Boolean reverse hypercontractivity, CLT, correlated Gaussian, Gaussian CDF, Gaussian
  noise operator, and Borell foundations in `CslibFrontier.Foundations.BooleanAnalysis.{
  ReverseHypercontractivity,CentralLimit}` and `CslibFrontier.Foundations.Probability.Gaussian.{
  Correlated,CDF,NoiseOperator,Borell}`, authored by Vincent Liew.
* Existing matrix-Gaussian row laws and block-diagonal PSD helpers in
  `CslibFrontier.Foundations.Probability.Gaussian.Wishart` and
  `CslibFrontier.Foundations.LinearAlgebra.Matrix.BlockDiagonalOrder`, authored by Anthropic, PBC
  and Abdulrahman Diaa.
-/

public section

namespace Cslib.Probability.ReverseHypercontractivity

open MeasureTheory ProbabilityTheory Finset Filter Real
open Cslib.ForMathlib.ProbabilityTheory (gaussianRows gaussianVec gaussianVec_one
  gaussianVec_map gaussianVec_fromBlocks integral_mul_gaussianVec)
open scoped BigOperators Topology ENNReal BoundedContinuousFunction Matrix

local notation "γ₁" => gaussianReal 0 1
local notation "γ[" ι "]" => Measure.pi fun _ : ι => gaussianReal 0 1

/-! ### Shared measurability, integrability, and convergence helpers -/

private theorem measurable_sumElim_comp {α ι κ : Type*} [MeasurableSpace α]
    {f : α → ι → ℝ} {g : α → κ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => Sum.elim (f a) (g a) :=
  ((MeasurableEquiv.sumPiEquivProdPi fun _ : ι ⊕ κ => ℝ).symm.measurable).comp (hf.prodMk hg)

private theorem measurable_abs_rpow {α : Type*} [MeasurableSpace α] {u : α → ℝ}
    (hu : Measurable u) (r : ℝ) : Measurable fun x => |u x| ^ r :=
  (continuous_abs.measurable.comp hu).pow_const r

private theorem measurable_pi_reindex {ι κ : Type*} (e : ι → κ) :
    Measurable fun z : κ → ℝ => fun j : ι => z (e j) :=
  measurable_pi_iff.mpr fun j => measurable_pi_apply (e j)

@[local fun_prop]
private theorem measurable_matrix_of {ι κ : Type*} :
    Measurable (Matrix.of : (ι → κ → ℝ) → Matrix ι κ ℝ) :=
  .of_eval_matrix _ fun _ _ => (measurable_pi_apply _).comp (measurable_pi_apply _)

private theorem tendsto_inv_nat_succ : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
  simpa only [Nat.cast_add, Nat.cast_one, Function.comp_def] using
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private theorem tendsto_min_nat_succ (x : ℝ) :
    Tendsto (fun n : ℕ => min x ((n + 1 : ℕ) : ℝ)) atTop (𝓝 x) :=
  tendsto_atTop_of_eventually_const (i₀ := ⌈x⌉₊) fun n hn =>
    min_eq_left ((Nat.le_ceil x).trans (Nat.cast_le.mpr (hn.trans (Nat.le_succ n))))

private theorem rpow_le_max_bounds {r c M x : ℝ} (hc : 0 ≤ c) (hcp : r < 0 → 0 < c)
    (hx : c ≤ x ∧ x ≤ M) : x ^ r ≤ max (M ^ r) (c ^ r) :=
  (lt_or_ge r 0).elim
    (fun h => (Real.rpow_le_rpow_of_nonpos (hcp h) hx.1 h.le).trans (le_max_right _ _))
    fun h => (Real.rpow_le_rpow (hc.trans hx.1) hx.2 h).trans (le_max_left _ _)

/-- A measurable function bounded in `[c, M]` (`0 ≤ c`, and `0 < c` when `r < 0`) has integrable
`x ↦ |u x| ^ r` under any probability measure. -/
theorem integrable_abs_rpow_of_bounds {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {r c M : ℝ} (hc : 0 ≤ c) (hcp : r < 0 → 0 < c) {u : α → ℝ}
    (hum : Measurable u) (hu : ∀ x, c ≤ u x ∧ u x ≤ M) : Integrable (fun x => |u x| ^ r) μ :=
  Integrable.of_bound (measurable_abs_rpow hum r).aestronglyMeasurable (max (M ^ r) (c ^ r))
    (ae_of_all _ fun x => (Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)).trans_le <|
      (abs_of_nonneg (hc.trans (hu x).1)).symm ▸ rpow_le_max_bounds hc hcp (hu x))

private theorem integrable_rpow_of_pos_bounds {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {r c M : ℝ} (hc : 0 < c) {u : α → ℝ} (hum : Measurable u)
    (hu : ∀ x, c ≤ u x ∧ u x ≤ M) : Integrable (fun x => u x ^ r) μ := by
  simpa only [abs_of_pos (hc.trans_le (hu _).1)] using
    integrable_abs_rpow_of_bounds (μ := μ) (r := r) hc.le (fun _ => hc) hum hu

private theorem integrable_mul_of_bounds {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {c₁ M₁ c₂ M₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hM₁ : c₁ ≤ M₁)
    {u v : α → ℝ} (hum : Measurable u) (hvm : Measurable v)
    (hu : ∀ x, c₁ ≤ u x ∧ u x ≤ M₁) (hv : ∀ x, c₂ ≤ v x ∧ v x ≤ M₂) :
    Integrable (fun x => u x * v x) μ :=
  Integrable.of_bound (hum.mul hvm).aestronglyMeasurable (M₁ * M₂) (ae_of_all _ fun x =>
    (Real.norm_of_nonneg (mul_nonneg (hc₁.trans (hu x).1) (hc₂.trans (hv x).1))).trans_le
      (mul_le_mul (hu x).2 (hv x).2 (hc₂.trans (hv x).1) (hc₁.trans hM₁)))

private theorem finset_prod_bounds {κ : Type*} [Fintype κ] {c M : ℝ} (hc : 0 ≤ c) {a : κ → ℝ}
    (ha : ∀ j, c ≤ a j ∧ a j ≤ M) :
    c ^ Fintype.card κ ≤ ∏ j : κ, a j ∧ (∏ j : κ, a j) ≤ M ^ Fintype.card κ :=
  ⟨(by simp : c ^ Fintype.card κ = ∏ _ : κ, c) ▸
      Finset.prod_le_prod₀ (fun _ _ => hc) fun j _ => (ha j).1,
    (Finset.prod_le_prod₀ (fun j _ => hc.trans (ha j).1) fun j _ => (ha j).2).trans_eq (by simp)⟩

private theorem lpMean_bounds_of_bounds {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {r c M : ℝ} (hr : r ≠ 0) (hc : 0 ≤ c) (hcp : r < 0 → 0 < c)
    (hM : c ≤ M) {u : α → ℝ} (hum : Measurable u) (hu : ∀ x, c ≤ u x ∧ u x ≤ M) :
    c ≤ lpMean μ r u ∧ lpMean μ r u ≤ M := by
  have hint := integrable_abs_rpow_of_bounds (μ := μ) hc hcp hum hu
  rcases hc.eq_or_lt with rfl | hcpos
  · have hrp : 0 < r := lt_of_le_of_ne (not_lt.mp fun h => (hcp h).ne rfl) hr.symm
    rw [lpMean_of_ne_zero _ hr]
    exact ⟨Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) r) _,
      (Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) r)
        (by simpa [integral_const] using integral_mono hint (integrable_const (M ^ r)) fun x =>
          (abs_of_nonneg (hu x).1).symm ▸ Real.rpow_le_rpow (hu x).1 (hu x).2 hrp.le)
        (inv_nonneg.mpr hrp.le)).trans_eq (Real.rpow_rpow_inv hM hr)⟩
  have hiu : Integrable (fun x => u x ^ r) μ := by
    simpa only [abs_of_pos (hcpos.trans_le (hu _).1)] using hint
  exact ⟨lpMean_const μ r hcpos ▸ lpMean_mono μ r (fun _ => hcpos) (fun x => (hu x).1)
      (by simp [hr, hiu]),
    lpMean_const μ r (hcpos.trans_le hM) ▸ lpMean_mono μ r (fun x => hcpos.trans_le (hu x).1)
      (fun x => (hu x).2) (by simp [hr, hiu])⟩

private theorem lpMean_rpow_inv_eq {α : Type*} [MeasurableSpace α] (μ : Measure α) {a q : ℝ}
    (ha : a ≠ 0) (hq : 0 < q) {u : α → ℝ} (hu : ∀ x, 0 ≤ u x) :
    lpMean μ (a / q) (fun x => u x ^ q) ^ q⁻¹ = lpMean μ a u := by
  rw [lpMean_of_nonneg _ (div_ne_zero ha hq.ne') fun x => Real.rpow_nonneg (hu x) q,
    lpMean_of_nonneg _ ha hu,
    ← Real.rpow_mul (integral_nonneg fun x => Real.rpow_nonneg (Real.rpow_nonneg (hu x) q) _)]
  simp_rw [← Real.rpow_mul (hu _), mul_div_cancel₀ _ hq.ne']
  exact congrArg (_ ^ ·) (by field_simp [ha, hq.ne'])

private theorem lpMean_le_integral_of_bounds {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {p c M : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hc : 0 < c) {u : α → ℝ}
    (hum : Measurable u) (hu : ∀ x, c ≤ u x ∧ u x ≤ M) : lpMean μ p u ≤ ∫ x, u x ∂μ := by
  simpa only [lpMean_one, abs_of_pos (hc.trans_le (hu _).1)] using
    lpMean_le_lpMean_of_pos_le μ hp0 hp1 (fun x => (hc.trans_le (hu x).1).le) (by
      simpa only [Real.rpow_one] using Integrable.of_bound hum.aestronglyMeasurable M
        (ae_of_all _ fun x => (Real.norm_of_nonneg (hc.trans_le (hu x).1).le).trans_le (hu x).2))

private theorem integral_rpow_pos_of_ae_pos {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {r : ℝ} {u : α → ℝ} (hu : ∀ᵐ x ∂μ, 0 < u x)
    (hint : Integrable (fun x => |u x| ^ r) μ) : 0 < ∫ x, |u x| ^ r ∂μ :=
  (integral_pos_iff_support_of_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) r) hint).mpr
    (pos_iff_ne_zero.mpr fun h0 => absurd (ae_iff.mp <| (hu.and ((ae_iff.mpr h0).mono fun _ hx =>
      by simpa [Function.mem_support] using hx)).mono fun _ ⟨hx, hz⟩ =>
      (Real.rpow_pos_of_pos (abs_pos.mpr hx.ne') r).ne' hz) (by simp))

private theorem tendsto_lpMean_of_dominated {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {r : ℝ} (hr0 : r ≠ 0) {u : α → ℝ} {un : ℕ → α → ℝ} {bound : α → ℝ}
    (hunm : ∀ n, AEStronglyMeasurable (un n) μ) (hbound : Integrable bound μ)
    (hdom : ∀ n, ∀ᵐ x ∂μ, |un n x| ^ r ≤ bound x)
    (htend : ∀ᵐ x ∂μ, Tendsto (fun n => un n x) atTop (𝓝 (u x)))
    (hupos : r < 0 → ∀ᵐ x ∂μ, 0 < u x) :
    Tendsto (fun n => lpMean μ r (un n)) atTop (𝓝 (lpMean μ r u)) := by
  have hae (n : ℕ) : AEStronglyMeasurable (fun x => |un n x| ^ r) μ :=
    ((continuous_abs.measurable.pow_const r).comp_aemeasurable
      (hunm n).aemeasurable).aestronglyMeasurable
  have ht : ∀ᵐ x ∂μ, Tendsto (fun n => |un n x| ^ r) atTop (𝓝 (|u x| ^ r)) :=
    (lt_or_gt_of_ne hr0).elim (fun h => (htend.and (hupos h)).mono fun _ ⟨hx, hp⟩ =>
        (continuous_abs.continuousAt.rpow_const (Or.inl (abs_pos.mpr hp.ne').ne')).tendsto.comp hx)
      fun h => htend.mono fun _ hx =>
        (continuous_abs.continuousAt.rpow_const (Or.inr h.le)).tendsto.comp hx
  have hcont : ContinuousAt (fun t : ℝ => t ^ r⁻¹) (∫ x, |u x| ^ r ∂μ) :=
    (lt_or_gt_of_ne hr0).elim (fun h => Real.continuousAt_rpow_const _ _ <| Or.inl
      (integral_rpow_pos_of_ae_pos (hupos h) <| hbound.mono'
        (aestronglyMeasurable_of_tendsto_ae atTop hae ht) (((ae_all_iff.mpr hdom).and ht).mono
          fun _ ⟨hx, htx⟩ => (Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)).trans_le
            (le_of_tendsto htx (Eventually.of_forall hx)))).ne')
      fun h => Real.continuousAt_rpow_const _ _ (Or.inr (inv_nonneg.mpr h.le))
  simpa only [lpMean_of_ne_zero _ hr0, Function.comp_def] using hcont.tendsto.comp
    (tendsto_integral_of_dominated_convergence bound hae hbound (fun n => (hdom n).mono fun _ hx =>
      (Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)).trans_le hx) ht)

private theorem tendsto_lpMean_of_bounds {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {r c M : ℝ} (hr : r ≠ 0) (hc : 0 ≤ c) (hcp : r < 0 → 0 < c)
    {u : α → ℝ} {un : ℕ → α → ℝ} (hunm : ∀ n, AEStronglyMeasurable (un n) μ)
    (hub : ∀ x, c ≤ u x ∧ u x ≤ M) (hunb : ∀ n x, c ≤ un n x ∧ un n x ≤ M)
    (htend : ∀ᵐ x ∂μ, Tendsto (fun n => un n x) atTop (𝓝 (u x))) :
    Tendsto (fun n => lpMean μ r (un n)) atTop (𝓝 (lpMean μ r u)) :=
  tendsto_lpMean_of_dominated hr hunm (integrable_const _) (fun n => ae_of_all _ fun x =>
    (abs_of_nonneg (hc.trans (hunb n x).1)).symm ▸ rpow_le_max_bounds hc hcp (hunb n x))
    htend fun hneg => ae_of_all _ fun x => (hcp hneg).trans_le (hub x).1

private theorem tendsto_lpMean_min_nat_succ {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {p : ℝ} (hp : 0 < p) {u : α → ℝ} (hum : Measurable u)
    (hu : ∀ x, 0 ≤ u x) (hbound : Integrable (fun x => u x ^ p) μ) :
    Tendsto (fun n : ℕ => lpMean μ p fun x => min (u x) ((n + 1 : ℕ) : ℝ)) atTop
      (𝓝 (lpMean μ p u)) :=
  tendsto_lpMean_of_dominated hp.ne' (fun _ => (hum.min measurable_const).aestronglyMeasurable)
    hbound (fun _ => ae_of_all _ fun x => (abs_of_nonneg (le_min (hu x) (Nat.cast_nonneg _))).symm ▸
      Real.rpow_le_rpow (le_min (hu x) (Nat.cast_nonneg _)) (min_le_left _ _) hp.le)
    (ae_of_all _ fun x => tendsto_min_nat_succ (u x)) fun h => absurd h (not_lt.mpr hp.le)

/-! ### 2D correlated Rademacher CLT -/

private noncomputable def signPair (p : Bool × Bool) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Cslib.BitString.signVal p.1, Cslib.BitString.signVal p.2]

private noncomputable def corrRadPMF {ρ : ℝ} (hρ : |ρ| ≤ 1) : PMF (Bool × Bool) :=
  PMF.ofFintype (fun p : Bool × Bool =>
    ENNReal.ofReal (if p.1 = p.2 then (1 + ρ) / 4 else (1 - ρ) / 4)) <| by
    have h1 : 0 ≤ (1 + ρ) / 4 := by linarith [(abs_le.mp hρ).1]
    have h2 : 0 ≤ (1 - ρ) / 4 := by linarith [(abs_le.mp hρ).2]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true,
      ← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_add h2 h1,
      ← ENNReal.ofReal_add (add_nonneg h1 h2) (add_nonneg h2 h1),
      show (1 + ρ) / 4 + (1 - ρ) / 4 + ((1 - ρ) / 4 + (1 + ρ) / 4) = 1 by ring, ENNReal.ofReal_one]

private theorem corrRadPMF_real {ρ : ℝ} (hρ : |ρ| ≤ 1) (p : Bool × Bool) :
    ((corrRadPMF hρ).toMeasure {p}).toReal = if p.1 = p.2 then (1 + ρ) / 4 else (1 - ρ) / 4 := by
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), corrRadPMF,
    PMF.ofFintype_apply]
  split_ifs <;> rw [ENNReal.toReal_ofReal (by linarith [(abs_le.mp hρ).1, (abs_le.mp hρ).2])]

private theorem integral_corrRadPMF {ρ : ℝ} (hρ : |ρ| ≤ 1) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (h : Bool × Bool → E) :
    ∫ p, h p ∂(corrRadPMF hρ).toMeasure =
      ∑ p : Bool × Bool, (if p.1 = p.2 then (1 + ρ) / 4 else (1 - ρ) / 4) • h p := by
  rw [integral_fintype .of_finite]
  exact Finset.sum_congr rfl fun p _ => by rw [Measure.real, corrRadPMF_real]

private theorem integral_pi_corrRadPMF_eq_noiseOp {ρ : ℝ} (hρ : |ρ| ≤ 1) (n : ℕ)
    (u v : (Fin n → Bool) → ℝ) :
    (∫ z : Fin n → Bool × Bool, u (fun i => (z i).1) * v (fun i => (z i).2)
      ∂Measure.pi (fun _ : Fin n => (corrRadPMF hρ).toMeasure)) =
      𝔼 x : Fin n → Bool, u x * Cslib.BitString.noiseOp ρ v x := by
  rw [integral_fintype .of_finite, Fintype.sum_equiv ⟨fun z => (fun i => (z i).1, fun i => (z i).2),
      fun w i => (w.1 i, w.2 i), fun _ => rfl, fun _ => rfl⟩ _
      (fun w => (∏ i, if w.1 i = w.2 i then (1 + ρ) / 4 else (1 - ρ) / 4) * (u w.1 * v w.2))
      (fun z => by simp only [Measure.real, ← Set.univ_pi_singleton, Measure.pi_pi,
        ENNReal.toReal_prod, corrRadPMF_real, smul_eq_mul, Equiv.coe_fn_mk]), Fintype.sum_prod_type]
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat, Cslib.BitString.noiseOp, Cslib.BitString.bernoulliAverage,
    Cslib.BitString.bernoulliWeight, div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun q => ?_).symm
  rw [Equiv.coe_addLeft, mul_left_comm (u x), ← mul_assoc,
    show ((2 : ℝ) ^ n)⁻¹ = ∏ _ : Fin n, (2 : ℝ)⁻¹ by simp, ← Finset.prod_mul_distrib]
  refine congrArg (· * _) (Finset.prod_congr rfl fun i _ => ?_)
  rcases Bool.eq_false_or_eq_true (x i) with h | h <;> rcases Bool.eq_false_or_eq_true (q i) with
    h' | h' <;> simp [h, h', show (0 : Bool) = false from rfl] <;> ring

private theorem map_multivariateGaussian_eq_correlatedGaussian {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) !![1, ρ; ρ, 1]).map
        (fun v : EuclideanSpace ℝ (Fin 2) => (v 0, v 1)) = correlatedGaussian ρ := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := !![1, ρ; ρ, 1]
  have hS : S.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [S]) fun x => by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, S, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [(abs_le.mp hρ).1, (abs_le.mp hρ).2, sq_nonneg (x 0 + x 1), sq_nonneg (x 0 - x 1)]
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).prod (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
  have hm (i : Fin 2) : ∫ v, v i ∂multivariateGaussian 0 S = 0 := by
    simpa [integral_id_multivariateGaussian] using ContinuousLinearMap.integral_comp_comm
      (EuclideanSpace.proj (𝕜 := ℝ) i) (IsGaussian.integrable_id (μ := multivariateGaussian 0 S))
  have hp (a b : Fin 2) : ∫ v, v a * v b ∂multivariateGaussian 0 S = S a b := by
    have h := integral_mul_gaussianVec hS a b
    rwa [gaussianVec, integral_map (by fun_prop) (by fun_prop)] at h
  have hL {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
      ∫ p, f p ∂(multivariateGaussian 0 S).map L = ∫ v, f (v 0, v 1) ∂multivariateGaussian 0 S :=
    integral_map L.measurable.aemeasurable hf.aestronglyMeasurable
  exact eq_correlatedGaussian (ν := (multivariateGaussian 0 S).map L)
    ((hL continuous_fst).trans (hm 0)) ((hL continuous_snd).trans (hm 1))
    (by simpa [sq, S] using (hL (continuous_fst.mul continuous_fst)).trans (hp 0 0))
    (by simpa [sq, S] using (hL (continuous_snd.mul continuous_snd)).trans (hp 1 1))
    (by simpa [S] using (hL (continuous_fst.mul continuous_snd)).trans (hp 0 1))

private theorem tendsto_expect_correlated_signVal_aux {ρ : ℝ} (hρ : |ρ| ≤ 1) (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ => (corrRadPMF hρ).toMeasure).map
      (fun ω (i : Fin n) => ω i.val) = Measure.pi fun _ : Fin n => (corrRadPMF hρ).toMeasure := by
  let e : range n ≃ Fin n := ⟨fun i => ⟨i.val, mem_range.mp i.property⟩,
    fun i => ⟨i.val, mem_range.mpr i.isLt⟩, fun _ => rfl, fun _ => rfl⟩
  rw [show (fun (ω : ℕ → Bool × Bool) (i : Fin n) => ω i.val) =
      MeasurableEquiv.piCongrLeft (fun _ => Bool × Bool) e ∘ (range n).restrict from rfl,
    ← Measure.map_map (MeasurableEquiv.piCongrLeft _ e).measurable (measurable_restrict _),
    Measure.infinitePi_map_restrict,
    (measurePreserving_piCongrLeft (fun _ : Fin n => (corrRadPMF hρ).toMeasure) e).map_eq]

private theorem tendsto_expect_correlated_signVal {ρ : ℝ} (hρ : |ρ| ≤ 1) (f g : ℝ →ᵇ ℝ) :
    Tendsto (fun n : ℕ => 𝔼 x : Fin n → Bool,
        f ((√n)⁻¹ * ∑ i, Cslib.BitString.signVal (x i)) *
        Cslib.BitString.noiseOp ρ
          (fun y => g ((√n)⁻¹ * ∑ i, Cslib.BitString.signVal (y i))) x)
      atTop (𝓝 (∫ p, f p.1 * g p.2 ∂correlatedGaussian ρ)) := by
  let P : Measure (ℕ → Bool × Bool) := Measure.infinitePi fun _ => (corrRadPMF hρ).toMeasure
  have hev {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (u : Bool × Bool → E) :
      ∫ ω, u (ω 0) ∂P = ∫ p, u p ∂(corrRadPMF hρ).toMeasure := by
    rw [← Measure.infinitePi_map_eval (μ := fun _ : ℕ => (corrRadPMF hρ).toMeasure) 0,
      integral_map (measurable_pi_apply 0).aemeasurable
        (measurable_of_countable _).aestronglyMeasurable]
  have hmean : ∫ ω, signPair (ω 0) ∂P = 0 := by
    rw [hev signPair, integral_corrRadPMF hρ]
    ext i
    fin_cases i <;> simp [Fintype.sum_prod_type, signPair, Cslib.BitString.signVal]
  have hmem : MemLp (fun ω => signPair (ω 0)) 2 P := MemLp.of_bound
    ((measurable_of_countable signPair).comp (measurable_pi_apply 0)).aestronglyMeasurable 2
    (ae_of_all _ fun ω => by
      rcases ω 0 with ⟨a, b⟩
      cases a <;> cases b <;> norm_num [signPair, Cslib.BitString.signVal,
        EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_iff])
  have hcov (i j : Fin 2) : cov[(fun ω => signPair (ω 0) i), (fun ω => signPair (ω 0) j); P] =
      (!![1, ρ; ρ, 1] : Matrix (Fin 2) (Fin 2) ℝ) i j := by
    have hm (a : Fin 2) : ∫ ω, signPair (ω 0) a ∂P = 0 := by
      simpa [hmean] using ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj (𝕜 := ℝ) a)
        (hmem.integrable one_le_two)
    rw [covariance_eq_sub (hmem.eval_piLp i) (hmem.eval_piLp j), hm i, hm j, mul_zero, sub_zero]
    simp only [Pi.mul_apply, hev (fun p => signPair p i * signPair p j), integral_corrRadPMF hρ]
    fin_cases i <;> fin_cases j <;>
      simp [Fintype.sum_prod_type, signPair, Cslib.BitString.signVal] <;> ring
  have hpair := (tendstoInDistribution_inv_sqrt_smul_sum (S := !![1, ρ; ρ, 1])
    (X := fun k (ω : ℕ → Bool × Bool) => signPair (ω k)) HasLaw.id hmean hcov hmem
    (iIndepFun_infinitePi (X := fun _ => signPair) fun _ => measurable_of_countable _) fun k =>
      ⟨((measurable_of_countable signPair).comp (measurable_pi_apply k)).aemeasurable,
        ((measurable_of_countable signPair).comp (measurable_pi_apply 0)).aemeasurable, by
          change P.map (signPair ∘ fun ω => ω k) = P.map (signPair ∘ fun ω => ω 0)
          rw [← Measure.map_map (measurable_of_countable signPair) (measurable_pi_apply k),
            ← Measure.map_map (measurable_of_countable signPair) (measurable_pi_apply 0),
            Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]⟩).continuous_comp
    (g := fun v : EuclideanSpace ℝ (Fin 2) => (v 0, v 1)) (by fun_prop)
  let H : ℝ × ℝ →ᵇ ℝ :=
    (f.compContinuous ⟨Prod.fst, continuous_fst⟩) * (g.compContinuous ⟨Prod.snd, continuous_snd⟩)
  have htend := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hpair.forall_aemeasurable hpair.aemeasurable_limit).mp hpair H
  rw [← integral_map (f := H) (by fun_prop) H.continuous.aestronglyMeasurable] at htend
  simp only [Function.comp_id, map_multivariateGaussian_eq_correlatedGaussian hρ] at htend
  refine htend.congr fun n => ?_
  have h1 := integral_map (μ := P) (φ := fun ω (i : Fin n) => ω i.val)
    (measurable_pi_iff.mpr fun i => measurable_pi_apply i.val).aemeasurable
    (f := fun z : Fin n → Bool × Bool => f ((√n)⁻¹ * ∑ i, Cslib.BitString.signVal (z i).1) *
      g ((√n)⁻¹ * ∑ i, Cslib.BitString.signVal (z i).2))
    (measurable_of_countable _).aestronglyMeasurable
  rw [tendsto_expect_correlated_signVal_aux hρ n, integral_pi_corrRadPMF_eq_noiseOp hρ n
    (fun x => f ((√n)⁻¹ * ∑ i, Cslib.BitString.signVal (x i)))
    (fun y => g ((√n)⁻¹ * ∑ i, Cslib.BitString.signVal (y i)))] at h1
  exact (integral_congr_ae (ae_of_all _ fun ω => by
    simp [H, signPair, ← Fin.sum_univ_eq_sum_range])).trans h1.symm

/-! ### 1D Gaussian two-function reverse hypercontractivity and coordinate tensorization -/
section TwoFunctionGaussian

variable {ι : Type*} [Fintype ι]

private theorem lpMean_rpow_bounded_tendsto {p : ℝ} (hp : p ≠ 0) {c : ℝ} (hc : 0 ≤ c)
    (hcp : p < 0 → 0 < c) (f : ℝ →ᵇ ℝ) (hf : ∀ x, c ≤ f x) :
    Tendsto (fun n : ℕ => Cslib.lpNorm p
        (fun x : Fin n → Bool => f ((√n)⁻¹ * ∑ i, Cslib.BitString.signVal (x i))))
      atTop (𝓝 (lpMean γ₁ p f)) := by
  have hMb (x : ℝ) : f x ≤ ‖f‖ :=
    (le_abs_self (f x)).trans (Real.norm_eq_abs (f x) ▸ f.norm_coe_le_norm x)
  let F : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => (f x) ^ p)
    (f.continuous.rpow_const fun x => (lt_or_ge p 0).elim
      (fun h => Or.inl ((hcp h).trans_le (hf x)).ne') Or.inr) (max (‖f‖ ^ p) (c ^ p)) fun x =>
      (Real.norm_of_nonneg (Real.rpow_nonneg (hc.trans (hf x)) p)).trans_le
        (rpow_le_max_bounds hc hcp ⟨hf x, hMb x⟩)
  have hcont : ContinuousAt (fun t : ℝ => t ^ p⁻¹) (∫ z, F z ∂γ₁) :=
    (lt_or_ge p 0).elim (fun h => Real.continuousAt_rpow_const _ _ <| Or.inl <| ne_of_gt (by
      simpa only [F, BoundedContinuousFunction.coe_ofNormedAddCommGroup,
        abs_of_nonneg (hc.trans (hf _))] using integral_rpow_pos_of_ae_pos
        (ae_of_all _ fun z => (hcp h).trans_le (hf z))
        (integrable_abs_rpow_of_bounds hc hcp f.continuous.measurable fun z => ⟨hf z, hMb z⟩)))
      fun h => Real.continuousAt_rpow_const _ _ (Or.inr (inv_nonneg.mpr h))
  rw [lpMean_of_ne_zero _ hp, show (∫ z, |f z| ^ p ∂γ₁) = ∫ z, F z ∂γ₁ from integral_congr_ae
    (ae_of_all _ fun z => by simp [F, abs_of_nonneg (hc.trans (hf z))])]
  exact (hcont.tendsto.comp (Cslib.BitString.tendsto_expect_inv_sqrt_mul_sum_signVal F)).congr
    fun _ => by simp [F, Cslib.lpNorm, abs_of_nonneg (hc.trans (hf _))]

private structure RHC2Params (r s ρ c₁ M₁ c₂ M₂ : ℝ) : Prop where
  hr0 : r ≤ 0
  hs0 : s ≤ 0
  hreg : (-1 < r ∧ -1 < s) ∨ (r < -1 ∧ -1 < s ∧ r * s ≤ 1) ∨ (-1 < r ∧ s < -1 ∧ r * s ≤ 1)
  hρ0 : 0 ≤ ρ
  hρ : ρ ≤ √(r * s)
  hc₁ : 0 ≤ c₁
  hc₂ : 0 ≤ c₂
  hcp₁ : 1 + r < 0 → 0 < c₁
  hcp₂ : 1 + s < 0 → 0 < c₂
  hM₁ : c₁ ≤ M₁
  hM₂ : c₂ ≤ M₂

private theorem RHC2Params.hp {r s ρ c₁ M₁ c₂ M₂ : ℝ} (P : RHC2Params r s ρ c₁ M₁ c₂ M₂) :
    1 + r ≠ 0 := by rcases P.hreg with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> linarith
private theorem RHC2Params.hq {r s ρ c₁ M₁ c₂ M₂ : ℝ} (P : RHC2Params r s ρ c₁ M₁ c₂ M₂) :
    1 + s ≠ 0 := by rcases P.hreg with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> linarith
private theorem RHC2Params.abs_ρ {r s ρ c₁ M₁ c₂ M₂ : ℝ} (P : RHC2Params r s ρ c₁ M₁ c₂ M₂) :
    |ρ| ≤ 1 := abs_le.mpr ⟨by linarith [P.hρ0], P.hρ.trans (Real.sqrt_le_one.mpr (by
      rcases P.hreg with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> nlinarith [P.hr0, P.hs0]))⟩

private theorem gaussian_two_function_1d_bc {r s ρ c₁ M₁ c₂ M₂ : ℝ}
    (P : RHC2Params r s ρ c₁ M₁ c₂ M₂) {f g : ℝ →ᵇ ℝ} (hf : ∀ x, c₁ ≤ f x) (hg : ∀ x, c₂ ≤ g x) :
    lpMean γ₁ (1 + r) f * lpMean γ₁ (1 + s) g ≤ ∫ p, f p.1 * g p.2 ∂correlatedGaussian ρ :=
  le_of_tendsto_of_tendsto ((lpMean_rpow_bounded_tendsto P.hp P.hc₁ P.hcp₁ f hf).mul
      (lpMean_rpow_bounded_tendsto P.hq P.hc₂ P.hcp₂ g hg))
    (tendsto_expect_correlated_signVal P.abs_ρ f g) (Eventually.of_forall fun _ =>
      P.hreg.elim (fun ⟨hr, hs⟩ => Cslib.BitString.lpNorm_mul_lpNorm_le_expect_mul_noiseOp hr P.hr0
        hs P.hs0 P.hρ0 P.hρ (fun _ => P.hc₁.trans (hf _)) fun _ => P.hc₂.trans (hg _))
        (fun h => h.elim (fun ⟨hr, hs, hrs⟩ =>
          Cslib.BitString.lpNorm_mul_lpNorm_le_expect_mul_noiseOp_of_lt_neg_one hr hs P.hs0 hrs
            P.hρ0 P.hρ (fun _ => (P.hcp₁ (by linarith)).trans_le (hf _))
            fun _ => P.hc₂.trans (hg _))
          fun ⟨hr, hs, hrs⟩ =>
            Cslib.BitString.lpNorm_mul_lpNorm_le_expect_mul_noiseOp_of_neg_one_lt_of_lt_neg_one hr
              P.hr0 hs hrs P.hρ0 P.hρ (fun _ => P.hc₁.trans (hf _))
              fun _ => (P.hcp₂ (by linarith)).trans_le (hg _)))

private theorem exists_boundedContinuous_tendsto_ae {c M : ℝ} (hcM : c ≤ M) {f : ℝ → ℝ}
    (hfm : Measurable f) (hf : ∀ x, c ≤ f x ∧ f x ≤ M) :
    ∃ φ : ℕ → ℝ →ᵇ ℝ, (∀ n x, c ≤ φ n x ∧ φ n x ≤ M) ∧
      ∀ᵐ x ∂γ₁, Tendsto (fun n => φ n x) atTop (𝓝 (f x)) := by
  let B := max |c| |M|
  have hB {t : ℝ} (ht : c ≤ t ∧ t ≤ M) : ‖t‖ ≤ B := abs_le.mpr
    ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le c).trans ht.1),
      ht.2.trans ((le_abs_self M).trans (le_max_right _ _))⟩
  choose ψ hψ using fun n : ℕ =>
    show ∃ ψ : ℝ →ᵇ ℝ, eLpNorm (f - (ψ : ℝ → ℝ)) 1 γ₁ ≤ ENNReal.ofReal ((n + 1 : ℕ) : ℝ)⁻¹ from
    let ⟨ψ, hψ, _⟩ := (MemLp.of_bound hfm.aestronglyMeasurable B (ae_of_all _ fun x =>
      hB (hf x))).exists_boundedContinuous_eLpNorm_sub_le ENNReal.one_ne_top
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr (by positivity : (0 : ℝ) < (n + 1 : ℕ)))).ne'
    ⟨ψ, hψ⟩
  let φ₀ (n : ℕ) : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => max c (min M (ψ n x))) (continuous_const.max (continuous_const.min (ψ n).continuous))
    B fun x => hB ⟨le_max_left _ _, max_le hcM (min_le_left _ _)⟩
  obtain ⟨ns, _, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [ENNReal.ofReal_zero, Function.comp_def] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp tendsto_inv_nat_succ)
      (fun _ => bot_le) fun n => (eLpNorm_mono_ae ((φ₀ n).continuous.aestronglyMeasurable.sub
        hfm.aestronglyMeasurable) (ae_of_all _ fun x => by
          simpa [Pi.sub_apply, φ₀, Real.dist_eq, min_eq_right (hf x).2, max_eq_right (hf x).1,
            abs_sub_comm] using ((LipschitzWith.id.const_min M).const_max c).dist_le_mul
            (ψ n x) (f x))).trans (hψ n))).exists_seq_tendsto_ae
  exact ⟨fun n => φ₀ (ns n), fun n x => ⟨le_max_left _ _, max_le hcM (min_le_left _ _)⟩, hae⟩

private theorem gaussian_two_function_1d_bounded {r s ρ c₁ M₁ c₂ M₂ : ℝ}
    (P : RHC2Params r s ρ c₁ M₁ c₂ M₂) {f g : ℝ → ℝ} (hfm : Measurable f) (hgm : Measurable g)
    (hf : ∀ x, c₁ ≤ f x ∧ f x ≤ M₁) (hg : ∀ x, c₂ ≤ g x ∧ g x ≤ M₂) :
    lpMean γ₁ (1 + r) f * lpMean γ₁ (1 + s) g ≤ ∫ p, f p.1 * g p.2 ∂correlatedGaussian ρ :=
  let ⟨φ, hφb, hφae⟩ := exists_boundedContinuous_tendsto_ae P.hM₁ hfm hf
  let ⟨χ, hχb, hχae⟩ := exists_boundedContinuous_tendsto_ae P.hM₂ hgm hg
  le_of_tendsto_of_tendsto
    ((tendsto_lpMean_of_bounds P.hp P.hc₁ P.hcp₁ (fun _ => by fun_prop) hf hφb hφae).mul
      (tendsto_lpMean_of_bounds P.hq P.hc₂ P.hcp₂ (fun _ => by fun_prop) hg hχb hχae))
    (tendsto_integral_of_dominated_convergence (fun _ => M₁ * M₂) (fun _ => by fun_prop)
      (integrable_const _) (fun n => ae_of_all _ fun p => (Real.norm_of_nonneg (mul_nonneg
        (P.hc₁.trans (hφb n p.1).1) (P.hc₂.trans (hχb n p.2).1))).trans_le (mul_le_mul
          (hφb n p.1).2 (hχb n p.2).2 (P.hc₂.trans (hχb n p.2).1) (P.hc₁.trans P.hM₁)))
      ((MeasurePreserving.quasiMeasurePreserving ⟨measurable_fst, correlatedGaussian_map_fst ρ⟩).ae
        hφae |>.and ((MeasurePreserving.quasiMeasurePreserving ⟨measurable_snd,
          correlatedGaussian_map_snd P.abs_ρ⟩).ae hχae) |>.mono fun _ h => h.1.mul h.2))
    (Eventually.of_forall fun n =>
      gaussian_two_function_1d_bc P (fun x => (hφb n x).1) fun x => (hχb n x).1)

private theorem lpMean_reindex {κ : Type*} [Fintype κ] (e : κ ≃ ι) {r : ℝ} (hr : r ≠ 0)
    {u : (ι → ℝ) → ℝ} (hum : Measurable u) :
    lpMean γ[ι] r u = lpMean γ[κ] r fun z => u fun j => z (e.symm j) := by
  rw [lpMean_of_ne_zero _ hr, lpMean_of_ne_zero _ hr,
    ← (measurePreserving_pi_gaussianReal_comp_symm e).map_eq,
    integral_map (measurable_pi_reindex e.symm).aemeasurable
      (measurable_abs_rpow hum r).aestronglyMeasurable]

private theorem lpMean_pi_unit_sum {κ : Type*} [Fintype κ] {p c M : ℝ} (hp : p ≠ 0)
    (hc : 0 ≤ c) (hcp : p < 0 → 0 < c) {F : (Unit ⊕ κ → ℝ) → ℝ} (hFm : Measurable F)
    (hF : ∀ z, c ≤ F z ∧ F z ≤ M) :
    Measurable (fun x : ℝ => lpMean γ[κ] p fun v => F (Sum.elim (fun _ => x) v)) ∧
      lpMean γ[Unit ⊕ κ] p F =
        lpMean γ₁ p fun x => lpMean γ[κ] p fun v => F (Sum.elim (fun _ => x) v) := by
  have hsm : Measurable fun x : ℝ => lpMean γ[κ] p fun v => F (Sum.elim (fun _ => x) v) := by
    simp_rw [lpMean_of_ne_zero _ hp]
    exact ((measurable_abs_rpow (hFm.comp (measurable_sumElim_comp
      (measurable_pi_iff.mpr fun _ => measurable_fst) measurable_snd)) p
      ).stronglyMeasurable.integral_prod_right').measurable.pow_const _
  refine ⟨hsm, ?_⟩
  have hse := measurable_sumElim_comp (α := (Unit → ℝ) × (κ → ℝ)) measurable_fst measurable_snd
  rw [lpMean_of_ne_zero _ hp, lpMean_of_ne_zero _ hp, pi_gaussianReal_sum,
    integral_map hse.aemeasurable (measurable_abs_rpow hFm p).aestronglyMeasurable,
    integral_prod (fun q : (Unit → ℝ) × (κ → ℝ) => |F (Sum.elim q.1 q.2)| ^ p)
      (integrable_abs_rpow_of_bounds hc hcp (hFm.comp hse) fun _ => hF _)]
  congr 1
  rw [show (∫ u, ∫ v, |F (Sum.elim u v)| ^ p ∂γ[κ] ∂γ[Unit]) =
      ∫ u, |lpMean γ[κ] p fun v => F (Sum.elim (fun _ => u ()) v)| ^ p ∂γ[Unit] from
      integral_congr_ae (ae_of_all _ fun u => by
        dsimp only
        rw [abs_of_nonneg (lpMean_nonneg _ p _), lpMean_rpow _ hp,
          show (fun _ : Unit => u ()) = u from funext fun _ => rfl])]
  simpa only [(measurePreserving_eval (fun _ : Unit => γ₁) ()).map_eq] using
    (integral_map (μ := γ[Unit]) (f := fun x : ℝ => |lpMean γ[κ] p fun v =>
        F (Sum.elim (fun _ => x) v)| ^ p)
      (measurable_pi_apply ()).aemeasurable (measurable_abs_rpow hsm p).aestronglyMeasurable).symm

private theorem gaussianPi_two_function_bounded_fin {r s ρ c₁ M₁ c₂ M₂ : ℝ}
    (P : RHC2Params r s ρ c₁ M₁ c₂ M₂) :
    ∀ (n : ℕ) {f g : (Fin n → ℝ) → ℝ}, Measurable f → Measurable g →
      (∀ z, c₁ ≤ f z ∧ f z ≤ M₁) → (∀ z, c₂ ≤ g z ∧ g z ≤ M₂) →
      lpMean γ[Fin n] (1 + r) f * lpMean γ[Fin n] (1 + s) g ≤
        ∫ w, f w.1 * g w.2 ∂correlatedGaussianPi (Fin n) ρ
  | 0, f, g, _, _, hf, hg => by
    rw [show f = fun _ => f Fin.elim0 from funext fun z => congrArg f (Subsingleton.elim z _),
      show g = fun _ => g Fin.elim0 from funext fun z => congrArg g (Subsingleton.elim z _),
      lpMean_of_ne_zero _ P.hp, lpMean_of_ne_zero _ P.hq]
    simp [abs_of_nonneg (P.hc₁.trans (hf _).1), abs_of_nonneg (P.hc₂.trans (hg _).1),
      Real.rpow_rpow_inv (P.hc₁.trans (hf _).1) P.hp,
      Real.rpow_rpow_inv (P.hc₂.trans (hg _).1) P.hq]
  | n + 1, f, g, hfm, hgm, hf, hg => by
    let e : Unit ⊕ Fin n ≃ Fin (n + 1) := ⟨Sum.elim (fun _ => 0) Fin.succ,
      Fin.cases (Sum.inl ()) Sum.inr, fun u => by rcases u with ⟨⟩ | j <;> rfl,
      Fin.cases rfl fun _ => rfl⟩
    let F (z : Unit ⊕ Fin n → ℝ) := f fun j => z (e.symm j)
    let G (z : Unit ⊕ Fin n → ℝ) := g fun j => z (e.symm j)
    have hFm : Measurable F := hfm.comp (measurable_pi_reindex e.symm)
    have hGm : Measurable G := hgm.comp (measurable_pi_reindex e.symm)
    obtain ⟨hφm, hFeq⟩ := lpMean_pi_unit_sum P.hp P.hc₁ P.hcp₁ hFm fun _ => hf _
    obtain ⟨hχm, hGeq⟩ := lpMean_pi_unit_sum P.hq P.hc₂ P.hcp₂ hGm fun _ => hg _
    let φ (x : ℝ) := lpMean γ[Fin n] (1 + r) fun v => F (Sum.elim (fun _ => x) v)
    let χ (y : ℝ) := lpMean γ[Fin n] (1 + s) fun v => G (Sum.elim (fun _ => y) v)
    have hφb (x : ℝ) := lpMean_bounds_of_bounds (μ := γ[Fin n]) P.hp P.hc₁ P.hcp₁ P.hM₁
      (hFm.comp (measurable_sumElim_comp (measurable_const (a := fun _ : Unit => x)) measurable_id))
      fun _ => hf _
    have hχb (y : ℝ) := lpMean_bounds_of_bounds (μ := γ[Fin n]) P.hq P.hc₂ P.hcp₂ P.hM₂
      (hGm.comp (measurable_sumElim_comp (measurable_const (a := fun _ : Unit => y)) measurable_id))
      fun _ => hg _
    have hpair : Measurable fun w : ((Unit → ℝ) × (Unit → ℝ)) × ((Fin n → ℝ) × (Fin n → ℝ)) =>
        (Sum.elim w.1.1 w.2.1, Sum.elim w.1.2 w.2.2) :=
      (measurable_sumElim_comp (measurable_fst.comp measurable_fst)
        (measurable_fst.comp measurable_snd)).prodMk (measurable_sumElim_comp
          (measurable_snd.comp measurable_fst) (measurable_snd.comp measurable_snd))
    have hintFG : Integrable (fun w : ((Unit → ℝ) × (Unit → ℝ)) × ((Fin n → ℝ) × (Fin n → ℝ)) =>
        F (Sum.elim w.1.1 w.2.1) * G (Sum.elim w.1.2 w.2.2))
        ((correlatedGaussianPi Unit ρ).prod (correlatedGaussianPi (Fin n) ρ)) :=
      integrable_mul_of_bounds P.hc₁ P.hc₂ P.hM₁ (hFm.comp (measurable_fst.comp hpair))
        (hGm.comp (measurable_snd.comp hpair)) (fun _ => hf _) fun _ => hg _
    rw [lpMean_reindex e P.hp hfm, lpMean_reindex e P.hq hgm, hFeq, hGeq,
      ← correlatedGaussianPi_map_comp_symm ρ e,
      integral_map (f := fun w : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) => f w.1 * g w.2)
        (by fun_prop)
        ((hfm.comp measurable_fst).mul (hgm.comp measurable_snd)).aestronglyMeasurable]
    refine (gaussian_two_function_1d_bounded P hφm hχm hφb hχb).trans ?_
    rw [correlatedGaussianPi_sum ρ,
      integral_map (f := fun w : (Unit ⊕ Fin n → ℝ) × (Unit ⊕ Fin n → ℝ) => F w.1 * G w.2)
        hpair.aemeasurable
        ((hFm.comp measurable_fst).mul (hGm.comp measurable_snd)).aestronglyMeasurable,
      integral_prod _ hintFG, ← correlatedGaussianPi_map_eval Unit ρ (),
      integral_map (f := fun w : ℝ × ℝ => φ w.1 * χ w.2) (by fun_prop)
        ((hφm.comp measurable_fst).mul (hχm.comp measurable_snd)).aestronglyMeasurable]
    exact integral_mono (integrable_mul_of_bounds P.hc₁ P.hc₂ P.hM₁ (by fun_prop) (by fun_prop)
        (fun w => hφb (w.1 ())) fun w => hχb (w.2 ())) hintFG.integral_prod_left fun w => by
      simpa only [φ, χ, Function.comp_def, id_eq,
        show (fun _ : Unit => w.1 ()) = w.1 from funext fun _ => rfl,
        show (fun _ : Unit => w.2 ()) = w.2 from funext fun _ => rfl] using
        gaussianPi_two_function_bounded_fin P n
          (hFm.comp (measurable_sumElim_comp measurable_const measurable_id))
          (hGm.comp (measurable_sumElim_comp measurable_const measurable_id))
          (fun _ => hf _) fun _ => hg _

private theorem measurePreserving_neg_pi_gaussianReal (ι : Type*) [Fintype ι] :
    MeasurePreserving (MeasurableEquiv.neg (ι → ℝ)) γ[ι] γ[ι] :=
  ⟨(MeasurableEquiv.neg _).measurable, by
    change γ[ι].map (fun x i => -x i) = _
    simpa only [gaussianReal_map_neg, neg_zero] using Measure.pi_map_pi (μ := fun _ : ι => γ₁)
      (f := fun _ (x : ℝ) => -x) fun _ => measurable_neg.aemeasurable⟩

private theorem correlatedGaussianPi_map_neg_snd (ι : Type*) [Fintype ι] (ρ : ℝ) :
    (correlatedGaussianPi ι ρ).map (fun p => (p.1, -p.2)) = correlatedGaussianPi ι (-ρ) := by
  have h := Measure.pi_map_pi (μ := fun _ : ι => correlatedGaussian ρ)
    (f := fun _ (p : ℝ × ℝ) => (p.1, -p.2)) fun _ => by fun_prop
  simp only [correlatedGaussian_map_neg_snd] at h
  rw [correlatedGaussianPi_eq_map_pi, correlatedGaussianPi_eq_map_pi,
    Measure.map_map (by fun_prop) (by fun_prop), ← h, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

private theorem gaussianPi_two_function_bounded_nonneg {r s ρ c₁ M₁ c₂ M₂ : ℝ}
    (P : RHC2Params r s ρ c₁ M₁ c₂ M₂) {f g : (ι → ℝ) → ℝ} (hfm : Measurable f) (hgm : Measurable g)
    (hf : ∀ z, c₁ ≤ f z ∧ f z ≤ M₁) (hg : ∀ z, c₂ ≤ g z ∧ g z ≤ M₂) :
    lpMean γ[ι] (1 + r) f * lpMean γ[ι] (1 + s) g ≤
      ∫ w, f w.1 * g w.2 ∂correlatedGaussianPi ι ρ := by
  let e := (Fintype.equivFin ι).symm
  rw [lpMean_reindex e P.hp hfm, lpMean_reindex e P.hq hgm,
    ← correlatedGaussianPi_map_comp_symm ρ e,
    integral_map (f := fun w : (ι → ℝ) × (ι → ℝ) => f w.1 * g w.2) (by fun_prop)
      ((hfm.comp measurable_fst).mul (hgm.comp measurable_snd)).aestronglyMeasurable]
  exact gaussianPi_two_function_bounded_fin P (Fintype.card ι)
    (hfm.comp (measurable_pi_reindex e.symm)) (hgm.comp (measurable_pi_reindex e.symm))
    (fun _ => hf _) fun _ => hg _

private theorem gaussianPi_two_function_bounded {r s ρ c₁ M₁ c₂ M₂ : ℝ}
    (P : RHC2Params r s |ρ| c₁ M₁ c₂ M₂) {f g : (ι → ℝ) → ℝ} (hfm : Measurable f)
    (hgm : Measurable g) (hf : ∀ z, c₁ ≤ f z ∧ f z ≤ M₁) (hg : ∀ z, c₂ ≤ g z ∧ g z ≤ M₂) :
    lpMean γ[ι] (1 + r) f * lpMean γ[ι] (1 + s) g ≤
      ∫ w, f w.1 * g w.2 ∂correlatedGaussianPi ι ρ := by
  rcases le_or_gt 0 ρ with hρ0 | hρneg
  · exact gaussianPi_two_function_bounded_nonneg (abs_of_nonneg hρ0 ▸ P) hfm hgm hf hg
  have h1 := gaussianPi_two_function_bounded_nonneg (abs_of_neg hρneg ▸ P) hfm
    (hgm.comp measurable_neg) hf fun z => hg (-z)
  rwa [show lpMean γ[ι] (1 + s) (g ∘ Neg.neg) = lpMean γ[ι] (1 + s) g by
      rw [lpMean_of_ne_zero _ P.hq, lpMean_of_ne_zero _ P.hq]
      exact congrArg (· ^ (1 + s)⁻¹)
        ((measurePreserving_neg_pi_gaussianReal ι).integral_comp' fun z => |g z| ^ (1 + s)),
    ← correlatedGaussianPi_map_neg_snd ι ρ,
    integral_map (f := fun w : (ι → ℝ) × (ι → ℝ) => f w.1 * (g ∘ Neg.neg) w.2) (by fun_prop)
      ((hfm.comp measurable_fst).mul ((hgm.comp measurable_neg).comp measurable_snd)
        ).aestronglyMeasurable,
    show (fun w : (ι → ℝ) × (ι → ℝ) => f w.1 * (g ∘ Neg.neg) (-w.2)) = fun w => f w.1 * g w.2 by
      ext w; simp] at h1

/-- Two-function Gaussian reverse hypercontractivity (`-1 < r, s ≤ 0`, `|ρ| ≤ √(r * s)`),
classical result of [Borell1982] proved via 2D CLT from Boolean reverse hypercontractivity
[ODonnell2014]. -/
theorem gaussian_two_function_reverseHC_correlated {r s ρ : ℝ} (hr : -1 < r) (hr0 : r ≤ 0)
    (hs : -1 < s) (hs0 : s ≤ 0) (hρ : |ρ| ≤ √(r * s)) {f g : (ι → ℝ) → ℝ}
    (hfm : Measurable f) (hgm : Measurable g) (hf : ∀ z, 0 ≤ f z) (hg : ∀ z, 0 ≤ g z)
    (hfr : Integrable (fun z => f z ^ (1 + r)) γ[ι])
    (hgs : Integrable (fun z => g z ^ (1 + s)) γ[ι])
    (hfg : Integrable (fun p => f p.1 * g p.2) (correlatedGaussianPi ι ρ)) :
    lpMean γ[ι] (1 + r) f * lpMean γ[ι] (1 + s) g ≤
      ∫ p, f p.1 * g p.2 ∂correlatedGaussianPi ι ρ :=
  le_of_tendsto_of_tendsto ((tendsto_lpMean_min_nat_succ (by linarith) hfm hf hfr).mul
      (tendsto_lpMean_min_nat_succ (by linarith) hgm hg hgs))
    (tendsto_integral_of_dominated_convergence (fun p => f p.1 * g p.2) (fun _ => by fun_prop) hfg
      (fun _ => ae_of_all _ fun p => (Real.norm_of_nonneg (mul_nonneg
        (le_min (hf _) (Nat.cast_nonneg _)) (le_min (hg _) (Nat.cast_nonneg _)))).trans_le
        (mul_le_mul (min_le_left _ _) (min_le_left _ _) (le_min (hg _) (Nat.cast_nonneg _)) (hf _)))
      (ae_of_all _ fun p => (tendsto_min_nat_succ (f p.1)).mul (tendsto_min_nat_succ (g p.2))))
    (Eventually.of_forall fun n => gaussianPi_two_function_bounded ⟨hr0, hs0, Or.inl ⟨hr, hs⟩,
      abs_nonneg ρ, hρ, le_rfl, le_rfl, fun h => absurd h (by linarith),
      fun h => absurd h (by linarith), Nat.cast_nonneg _, Nat.cast_nonneg _⟩
      (hfm.min measurable_const) (hgm.min measurable_const)
      (fun z => ⟨le_min (hf z) (Nat.cast_nonneg _), min_le_right _ _⟩)
      fun z => ⟨le_min (hg z) (Nat.cast_nonneg _), min_le_right _ _⟩)

/-- Two-function Gaussian reverse hypercontractivity on `L²(γ^ι)` for `|ρ| ≤ √(r * s)`
[Borell1982]. -/
theorem gaussian_two_function_reverseHC {r s ρ : ℝ}
    (hr : -1 < r) (hr0 : r ≤ 0) (hs : -1 < s) (hs0 : s ≤ 0) (hρ : |ρ| ≤ √(r * s))
    {f g : (ι → ℝ) → ℝ} (hfm : Measurable f) (hgm : Measurable g) (hf : ∀ z, 0 ≤ f z)
    (hg : ∀ z, 0 ≤ g z) (hf2 : MemLp f 2 γ[ι]) (hg2 : MemLp g 2 γ[ι]) :
    lpMean γ[ι] (1 + r) f * lpMean γ[ι] (1 + s) g ≤ ∫ z, f z * gaussianNoiseOp ρ g z ∂γ[ι] := by
  have hρ1 : |ρ| ≤ 1 := hρ.trans (Real.sqrt_le_one.mpr (by nlinarith))
  have hrpow {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {u : (ι → ℝ) → ℝ} (hum : Measurable u)
      (hu : ∀ z, 0 ≤ u z) (hu2 : MemLp u 2 γ[ι]) : Integrable (fun z => u z ^ p) γ[ι] :=
    Integrable.mono' ((hu2.integrable one_le_two).norm.add (integrable_const 1))
      (hum.pow_const p).aestronglyMeasurable (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hu z) p), Pi.add_apply,
          Real.norm_of_nonneg (hu z)]
        rcases le_or_gt (u z) 1 with h | h
        · linarith [Real.rpow_le_one (hu z) h hp0.le, hu z]
        · linarith [(Real.rpow_le_rpow_of_exponent_le h.le hp1).trans_eq (Real.rpow_one _)])
  rw [integral_mul_gaussianNoiseOp hρ1 hf2 hg2]
  exact gaussian_two_function_reverseHC_correlated hr hr0 hs hs0 hρ hfm hgm hf hg
    (hrpow (by linarith) (by linarith) hfm hf hf2) (hrpow (by linarith) (by linarith) hgm hg hg2)
    ((hf2.comp_measurePreserving (measurePreserving_fst_correlatedGaussianPi ι ρ)).integrable_mul
      (hg2.comp_measurePreserving (measurePreserving_snd_correlatedGaussianPi ι hρ1)))

end TwoFunctionGaussian

/-! ### One-function Gaussian reverse hypercontractivity and small-set expansion -/
section OneFunctionAndSmallSet

variable {ι : Type*} [Fintype ι]

private theorem gaussianNoiseOp_bounds (ρ : ℝ) {c M : ℝ} {f : (ι → ℝ) → ℝ} (hfm : Measurable f)
    (hf : ∀ z, c ≤ f z ∧ f z ≤ M) :
    Measurable (gaussianNoiseOp ρ f) ∧
      ∀ z, c ≤ gaussianNoiseOp ρ f z ∧ gaussianNoiseOp ρ f z ≤ M := by
  have hint (z : ι → ℝ) : Integrable (fun g => f (fun i => ρ * z i + √(1 - ρ ^ 2) * g i)) γ[ι] :=
    Integrable.of_bound (hfm.comp (by fun_prop)).aestronglyMeasurable (max |c| |M|)
      (ae_of_all _ fun _ => abs_le.mpr
        ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le c).trans (hf _).1),
          (hf _).2.trans ((le_abs_self M).trans (le_max_right _ _))⟩)
  exact ⟨((hfm.comp (by fun_prop : Measurable fun q : (ι → ℝ) × (ι → ℝ) =>
      fun i => ρ * q.1 i + √(1 - ρ ^ 2) * q.2 i)).stronglyMeasurable.integral_prod_right'
      ).measurable, fun z =>
    ⟨by simpa [gaussianNoiseOp, integral_const] using
      integral_mono (integrable_const c) (hint z) fun _ => (hf _).1,
    by simpa [gaussianNoiseOp, integral_const] using
      integral_mono (hint z) (integrable_const M) fun _ => (hf _).2⟩⟩

private theorem gaussian_one_function_reverseHC_bounded {p q ρ c M : ℝ} (hp1 : p < 1)
    (hp0 : p ≠ 0) (hqp : q < p) (hq0 : q ≠ 0) (hρ : |ρ| ≤ √((1 - p) / (1 - q)))
    (hc : 0 < c) (hM : c ≤ M) {f : (ι → ℝ) → ℝ} (hfm : Measurable f)
    (hf : ∀ z, c ≤ f z ∧ f z ≤ M) : lpMean γ[ι] p f ≤ lpMean γ[ι] q (gaussianNoiseOp ρ f) := by
  have hq1 : q < 1 := hqp.trans hp1
  have hρ1 : |ρ| ≤ 1 :=
    hρ.trans (Real.sqrt_le_one.mpr ((div_le_one (by linarith)).mpr (by linarith)))
  obtain ⟨hUm, hUb⟩ := gaussianNoiseOp_bounds ρ hfm hf
  let u := gaussianNoiseOp ρ f
  let h (z : ι → ℝ) : ℝ := u z ^ (q - 1)
  have hh_pos (z : ι → ℝ) : 0 < h z := Real.rpow_pos_of_pos (hc.trans_le (hUb z).1) _
  have hh_b (z : ι → ℝ) : M ^ (q - 1) ≤ h z ∧ h z ≤ c ^ (q - 1) :=
    ⟨Real.rpow_le_rpow_of_nonpos (hc.trans_le (hUb z).1) (hUb z).2 (by linarith),
      Real.rpow_le_rpow_of_nonpos hc (hUb z).1 (by linarith)⟩
  set r := Real.conjExponent q - 1
  set s := p - 1
  have hrs_eq : r * s = (1 - p) / (1 - q) := by
    rw [show r = -(1 - Real.conjExponent q) by ring, one_sub_conjExponent hq1.ne]
    ring
  have hrs1 : r * s ≤ 1 := hrs_eq ▸ (div_le_one (by linarith)).mpr (by linarith)
  have hlo : 0 < M ^ (q - 1) := Real.rpow_pos_of_pos (hc.trans_le hM) _
  have h2fn : lpMean γ[ι] (Real.conjExponent q) h * lpMean γ[ι] p f ≤ ∫ z, h z * u z ∂γ[ι] := by
    rw [integral_mul_gaussianNoiseOp hρ1 (MemLp.of_bound (hUm.pow_const _).aestronglyMeasurable
        (c ^ (q - 1)) (ae_of_all _ fun z =>
          (Real.norm_of_nonneg (hh_pos z).le).trans_le (hh_b z).2))
      (MemLp.of_bound hfm.aestronglyMeasurable M (ae_of_all _ fun z =>
        (Real.norm_of_nonneg (hc.trans_le (hf z).1).le).trans_le (hf z).2)),
      show Real.conjExponent q = 1 + r by ring, show p = 1 + s by ring]
    exact gaussianPi_two_function_bounded ⟨by linarith [conjExponent_lt_one_of_lt_one hq1],
      by linarith, (lt_or_gt_of_ne hq0).elim (fun hqn => (lt_or_gt_of_ne hp0).elim
        (fun _ => Or.inr (Or.inr ⟨by linarith [conjExponent_pos_of_neg hqn], by linarith, hrs1⟩))
        fun _ => Or.inl ⟨by linarith [conjExponent_pos_of_neg hqn], by linarith⟩)
        fun hqp' => Or.inr (Or.inl ⟨by linarith [conjExponent_neg_of_pos_of_lt_one hqp' hq1],
          by linarith, hrs1⟩), abs_nonneg ρ, hrs_eq ▸ hρ, hlo.le, hc.le, fun _ => hlo, fun _ => hc,
      Real.rpow_le_rpow_of_nonpos hc hM (by linarith), hM⟩ (hUm.pow_const _) hfm hh_b hf
  have hUq_pos : 0 < lpMean γ[ι] q u :=
    hc.trans_le (lpMean_bounds_of_bounds hq0 hc.le (fun _ => hc) hM hUm hUb).1
  rw [show lpMean γ[ι] (Real.conjExponent q) h = lpMean γ[ι] q u ^ (q - 1) by
      rw [lpMean_of_nonneg _ (conjExponent_ne_zero hq0 hq1.ne) fun z => (hh_pos z).le,
        lpMean_of_nonneg _ hq0 fun z => (hc.trans_le (hUb z).1).le,
        ← Real.rpow_mul (integral_nonneg fun z => Real.rpow_nonneg (hc.trans_le (hUb z).1).le q),
        show (fun z => h z ^ Real.conjExponent q) = fun z => u z ^ q from funext fun z => by
          rw [← Real.rpow_mul (hc.trans_le (hUb z).1).le, Real.conjExponent,
            mul_div_cancel₀ _ (sub_ne_zero.mpr hq1.ne)],
        show (Real.conjExponent q)⁻¹ = q⁻¹ * (q - 1) by
          rw [Real.conjExponent, inv_div, div_eq_inv_mul]],
    show ∫ z, h z * u z ∂γ[ι] = lpMean γ[ι] q u ^ q by
      rw [lpMean_rpow _ hq0]
      exact integral_congr_ae (ae_of_all _ fun z => by
        dsimp only [h]
        rw [abs_of_pos (hc.trans_le (hUb z).1), ← Real.rpow_add_one (hc.trans_le (hUb z).1).ne',
          sub_add_cancel])] at h2fn
  exact (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hUq_pos (q - 1))).mp
    (h2fn.trans_eq (by rw [← Real.rpow_add_one hUq_pos.ne', sub_add_cancel]))

/-- One-function Gaussian reverse hypercontractivity [Borell1982]:
`‖f‖_p ≤ ‖gaussianNoiseOp ρ f‖_q` for `q < p ≤ 1`, `p, q ≠ 0`, `|ρ| ≤ √((1 - p) / (1 - q))`. -/
theorem gaussian_one_function_reverseHC {p q ρ c M : ℝ} (hp1 : p ≤ 1) (hp0 : p ≠ 0) (hqp : q < p)
    (hq0 : q ≠ 0) (hρ : |ρ| ≤ √((1 - p) / (1 - q))) (hc : 0 ≤ c) (hcp : q < 0 → 0 < c)
    {f : (ι → ℝ) → ℝ} (hfm : Measurable f) (hf : ∀ z, c ≤ f z ∧ f z ≤ M) :
    lpMean γ[ι] p f ≤ lpMean γ[ι] q (gaussianNoiseOp ρ f) := by
  rcases hp1.eq_or_lt with rfl | hp1'
  · have hρ0 : ρ = 0 := abs_nonpos_iff.mp (by simpa using hρ)
    subst hρ0
    rw [show gaussianNoiseOp 0 f = fun _ => ∫ g, f g ∂γ[ι] from funext (gaussianNoiseOp_zero f),
      lpMean_one, show (∫ z, |f z| ∂γ[ι]) = ∫ z, f z ∂γ[ι] from
        integral_congr_ae (ae_of_all _ fun z => abs_of_nonneg (hc.trans (hf z).1))]
    rcases (integral_nonneg fun z => hc.trans (hf z).1).eq_or_lt with h0 | hpos
    · exact h0 ▸ lpMean_nonneg _ _ _
    · rw [lpMean_const _ q hpos]
  have hM : c ≤ M := (hf 0).1.trans (hf 0).2
  rcases hc.eq_or_lt with rfl | hcpos
  · have hqpos : 0 < q := lt_of_le_of_ne (not_lt.mp fun h => (hcp h).ne rfl) hq0.symm
    let fn (n : ℕ) (z : ι → ℝ) : ℝ := f z + ((n + 1 : ℕ) : ℝ)⁻¹
    have h1le (n : ℕ) : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (Nat.succ_pos n))
    have hfb (n : ℕ) (z : ι → ℝ) : 0 ≤ fn n z ∧ fn n z ≤ M + 1 :=
      ⟨add_nonneg (hf z).1 (by positivity), add_le_add (hf z).2 (h1le n)⟩
    have hUadd (n : ℕ) (z : ι → ℝ) :
        gaussianNoiseOp ρ (fn n) z = gaussianNoiseOp ρ f z + ((n + 1 : ℕ) : ℝ)⁻¹ := by
      have hi : Integrable (fun g => f fun i => ρ * z i + √(1 - ρ ^ 2) * g i) γ[ι] :=
        Integrable.of_bound (hfm.comp (by fun_prop)).aestronglyMeasurable M
          (ae_of_all _ fun _ => (Real.norm_of_nonneg (hf _).1).trans_le (hf _).2)
      simp only [gaussianNoiseOp, fn, integral_add hi (integrable_const _), integral_const,
        probReal_univ, one_smul]
    exact le_of_tendsto_of_tendsto
      (tendsto_lpMean_of_bounds hp0 le_rfl (fun h => absurd h (by linarith))
        (fun n => (hfm.add_const ((n + 1 : ℕ) : ℝ)⁻¹).aestronglyMeasurable)
        (fun z => ⟨(hf z).1, by linarith [(hf z).2]⟩) hfb (ae_of_all _ fun _ => by
          simpa only [fn, add_zero] using tendsto_const_nhds.add tendsto_inv_nat_succ))
      (tendsto_lpMean_of_bounds hq0 le_rfl (fun h => absurd h (by linarith))
        (fun n => (gaussianNoiseOp_bounds ρ (hfm.add_const _) (hfb n)).1.aestronglyMeasurable)
        (fun z => ⟨((gaussianNoiseOp_bounds ρ hfm hf).2 z).1,
          by linarith [((gaussianNoiseOp_bounds ρ hfm hf).2 z).2]⟩)
        (fun n z => (gaussianNoiseOp_bounds ρ (hfm.add_const _) (hfb n)).2 z)
        (ae_of_all _ fun _ => by
          simpa only [fn, hUadd, add_zero] using tendsto_const_nhds.add tendsto_inv_nat_succ))
      (Eventually.of_forall fun n => gaussian_one_function_reverseHC_bounded hp1' hp0 hqp hq0 hρ
        (c := ((n + 1 : ℕ) : ℝ)⁻¹) (M := M + 1) (inv_pos.mpr (by positivity))
        (by linarith [h1le n]) (hfm.add_const _) fun z => ⟨by linarith [(hf z).1], (hfb n z).2⟩)
  exact gaussian_one_function_reverseHC_bounded hp1' hp0 hqp hq0 hρ hcpos hM hfm hf

private theorem gaussian_small_set_bdry {ρ c : ℝ} (h1ρ : 0 < 1 - ρ ^ 2) {A B S T : Set (ι → ℝ)}
    {π₁ π₂ : (ι → ℝ) × (ι → ℝ) → ι → ℝ} (hSm : MeasurableSet S) (hTm : MeasurableSet T)
    (hS : 1 ≤ γ[ι].real S) (hT : Real.exp (-(c ^ 2 / 2)) ≤ γ[ι].real T)
    (h1 : MeasurePreserving π₁ (correlatedGaussianPi ι ρ) γ[ι])
    (h2 : MeasurePreserving π₂ (correlatedGaussianPi ι ρ) γ[ι])
    (hsub : π₂ ⁻¹' T ⊆ A ×ˢ B ∪ π₁ ⁻¹' Sᶜ) :
    Real.exp (-(c ^ 2 / (2 * (1 - ρ ^ 2)))) ≤ (correlatedGaussianPi ι ρ).real (A ×ˢ B) :=
  ((Real.exp_le_exp.mpr <| neg_le_neg_iff.mpr <| (div_le_div_iff₀ (by positivity)
    (by nlinarith)).mpr (by nlinarith)).trans hT).trans <| by
      rw [Measure.real, Measure.real, ← h2.measure_preimage hTm.nullMeasurableSet]
      exact ENNReal.toReal_mono (measure_ne_top _ _) <| (measure_mono hsub).trans <|
        (measure_union_le _ _).trans <| by
          rw [h1.measure_preimage hSm.compl.nullMeasurableSet, (prob_compl_eq_zero_iff hSm).mpr <|
            (ENNReal.toReal_eq_one_iff _).mp <| le_antisymm ((measureReal_mono (Set.subset_univ _))
              |>.trans_eq probReal_univ) hS, add_zero]

/-- Gaussian reverse small-set expansion (Gaussian counterpart of [ODonnell2014], Exercise 10.9,
derived from two-function Gaussian reverse hypercontractivity [Borell1982]). -/
theorem gaussian_reverse_small_set_expansion {ρ a b : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (ha : 0 ≤ a)
    (hb : 0 ≤ b) {A B : Set (ι → ℝ)} (hAm : MeasurableSet A) (hBm : MeasurableSet B)
    (hA : Real.exp (-(a ^ 2 / 2)) ≤ γ[ι].real A) (hB : Real.exp (-(b ^ 2 / 2)) ≤ γ[ι].real B) :
    Real.exp (-((a ^ 2 + 2 * ρ * a * b + b ^ 2) / (2 * (1 - ρ ^ 2)))) ≤
      (correlatedGaussianPi ι ρ).real (A ×ˢ B) := by
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith
  have hρabs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, hρ1.le⟩
  rcases ha.eq_or_lt with rfl | ha_pos
  · simpa only [sq, zero_mul, mul_zero, zero_add] using gaussian_small_set_bdry h1ρ hAm hBm
      (by simpa using hA) hB (measurePreserving_fst_correlatedGaussianPi ι ρ)
      (measurePreserving_snd_correlatedGaussianPi ι hρabs)
      fun w hw => (em (w.1 ∈ A)).imp (fun h => ⟨h, hw⟩) id
  rcases hb.eq_or_lt with rfl | hb_pos
  · simpa only [sq, zero_mul, mul_zero, add_zero] using gaussian_small_set_bdry h1ρ hBm hAm
      (by simpa using hB) hA (measurePreserving_snd_correlatedGaussianPi ι hρabs)
      (measurePreserving_fst_correlatedGaussianPi ι ρ)
      fun w hw => (em (w.2 ∈ B)).imp (fun h => ⟨hw, h⟩) id
  set p := a * (1 - ρ ^ 2) / (a + ρ * b)
  set q := b * (1 - ρ ^ 2) / (ρ * a + b)
  have hap : 0 < a + ρ * b := by nlinarith
  have hbp : 0 < ρ * a + b := by nlinarith
  have hp0 : 0 < p := div_pos (mul_pos ha_pos h1ρ) hap
  have hq0 : 0 < q := div_pos (mul_pos hb_pos h1ρ) hbp
  have hind (S : Set (ι → ℝ)) (z : ι → ℝ) :
      0 ≤ S.indicator (1 : (ι → ℝ) → ℝ) z ∧ S.indicator (1 : (ι → ℝ) → ℝ) z ≤ 1 :=
    ⟨Set.indicator_nonneg (fun _ _ => zero_le_one) z,
      Set.indicator_le' (fun _ _ => le_rfl) (fun _ _ => zero_le_one) z⟩
  have h2 := gaussianPi_two_function_bounded (r := p - 1) (s := q - 1) (c₁ := 0) (M₁ := 1)
    (c₂ := 0) (M₂ := 1) (f := A.indicator (1 : (ι → ℝ) → ℝ)) (g := B.indicator (1 : (ι → ℝ) → ℝ))
    ⟨by linarith [(div_le_one hap).mpr (by nlinarith : a * (1 - ρ ^ 2) ≤ _)],
      by linarith [(div_le_one hbp).mpr (by nlinarith : b * (1 - ρ ^ 2) ≤ _)],
      Or.inl ⟨by linarith, by linarith⟩, abs_nonneg ρ, by
        rw [abs_of_nonneg hρ0, show (p - 1) * (q - 1) = ρ ^ 2 by
          dsimp only [p, q]
          field_simp [hap.ne', hbp.ne']
          ring, Real.sqrt_sq hρ0],
      le_rfl, le_rfl, fun h => absurd h (by linarith), fun h => absurd h (by linarith), zero_le_one,
      zero_le_one⟩ (measurable_const.indicator hAm) (measurable_const.indicator hBm)
      (hind A) (hind B)
  rw [show 1 + (p - 1) = p by ring, show 1 + (q - 1) = q by ring,
    lpMean_indicator_one _ hp0 hAm (measure_ne_top _ _),
    lpMean_indicator_one _ hq0 hBm (measure_ne_top _ _),
    show ∫ w, A.indicator (1 : (ι → ℝ) → ℝ) w.1 * B.indicator 1 w.2 ∂correlatedGaussianPi ι ρ =
        (correlatedGaussianPi ι ρ).real (A ×ˢ B) by
      rw [← integral_indicator_one (hAm.prod hBm)]
      exact integral_congr_ae (ae_of_all _ fun w => by
        by_cases h1 : w.1 ∈ A <;> by_cases h2 : w.2 ∈ B <;> simp [Set.mem_prod, h1, h2])] at h2
  refine ((show Real.exp (-((a ^ 2 + 2 * ρ * a * b + b ^ 2) / (2 * (1 - ρ ^ 2)))) =
      Real.exp (-(a ^ 2 / 2)) ^ p⁻¹ * Real.exp (-(b ^ 2 / 2)) ^ q⁻¹ by
    rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
    exact congrArg Real.exp (by
      dsimp only [p, q]
      field_simp [ha_pos.ne', hb_pos.ne', h1ρ.ne', hap.ne', hbp.ne']
      ring)) ▸ mul_le_mul (Real.rpow_le_rpow (Real.exp_pos _).le hA (inv_nonneg.mpr hp0.le))
    (Real.rpow_le_rpow (Real.exp_pos _).le hB (inv_nonneg.mpr hq0.le))
    (Real.rpow_nonneg (Real.exp_pos _).le _) (Real.rpow_nonneg ((Real.exp_pos _).le.trans hA) _))
    |>.trans h2

end OneFunctionAndSmallSet

/-! ### Multivariate Gaussian reverse hypercontractivity for staircase Gram matrices -/

/-- Symmetric `(k + 1) × (k + 1)` staircase Gram matrix ([GuruswamiLi2026], Definition 2.2, p. 5,
unrefereed preprint). -/
def staircaseGram {k : ℕ} (r : Fin k → ℝ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun i j =>
    if _ : i = j then 1 else if _ : i < j then r ⟨i.val, by omega⟩ else r ⟨j.val, by omega⟩

/-- Diagonal entries of `staircaseGram r` equal `1`. -/
@[simp, scoped grind =]
theorem staircaseGram_diag {k : ℕ} (r : Fin k → ℝ) (i : Fin (k + 1)) :
    staircaseGram r i i = 1 := by simp [staircaseGram]

/-- Strictly upper-triangular entries of `staircaseGram r`. -/
@[simp, scoped grind =]
theorem staircaseGram_of_lt {k : ℕ} (r : Fin k → ℝ) {i j : Fin (k + 1)} (h : i < j) :
    staircaseGram r i j = r ⟨i.val, by omega⟩ := by simp [staircaseGram, h.ne, h]

/-- Strictly lower-triangular entries of `staircaseGram r`. -/
@[simp, scoped grind =]
theorem staircaseGram_of_gt {k : ℕ} (r : Fin k → ℝ) {i j : Fin (k + 1)} (h : j < i) :
    staircaseGram r i j = r ⟨j.val, by omega⟩ := by simp [staircaseGram, h.ne', not_lt.mpr h.le]

/-- Every `staircaseGram r` is symmetric (`IsHermitian`). -/
theorem staircaseGram_isHermitian {k : ℕ} (r : Fin k → ℝ) : (staircaseGram r).IsHermitian := by
  ext i j
  rcases lt_trichotomy i j with h | rfl | h <;> simp [*]

/-- Schur-complement correlation vector `r̃_j = (r_{j+1} - r_0²) / (1 - r_0²)`
([GuruswamiLi2026], Section 2.2, p. 6, unrefereed preprint). -/
noncomputable def staircaseTail {k : ℕ} (r : Fin (k + 1) → ℝ) : Fin k → ℝ :=
  fun j => (r j.succ - r 0 ^ 2) / (1 - r 0 ^ 2)

/-- Entrywise formula for `staircaseTail`: `(r j.succ - r 0 ^ 2) / (1 - r 0 ^ 2)`. -/
@[simp, scoped grind =]
theorem staircaseTail_apply {k : ℕ} (r : Fin (k + 1) → ℝ) (j : Fin k) :
    staircaseTail r j = (r j.succ - r 0 ^ 2) / (1 - r 0 ^ 2) := by rfl

private theorem staircaseGram_succ_succ {k : ℕ} (r : Fin (k + 1) → ℝ) (h1c : 1 - r 0 ^ 2 ≠ 0)
    (i j : Fin (k + 1)) :
    staircaseGram r i.succ j.succ =
      r 0 ^ 2 + (1 - r 0 ^ 2) * staircaseGram (staircaseTail r) i j := by
  have hst (a : ℕ) (ha : a < k) :
      r 0 ^ 2 + (1 - r 0 ^ 2) * staircaseTail r ⟨a, ha⟩ = r ⟨a + 1, by omega⟩ := by
    rw [staircaseTail_apply, mul_div_cancel₀ _ h1c]
    exact (by ring : r 0 ^ 2 + (r (⟨a, ha⟩ : Fin k).succ - r 0 ^ 2) = r (⟨a, ha⟩ : Fin k).succ)
  rcases lt_trichotomy i j with h | rfl | h
  · rw [staircaseGram_of_lt _ (Fin.succ_lt_succ_iff.mpr h), staircaseGram_of_lt _ h]
    exact (hst i.val (by omega)).symm
  · simp
  · rw [staircaseGram_of_gt _ (Fin.succ_lt_succ_iff.mpr h), staircaseGram_of_gt _ h]
    exact (hst j.val (by omega)).symm

private theorem staircaseGram_quad_split {k : ℕ} (r : Fin (k + 1) → ℝ) (h1c : 1 - r 0 ^ 2 ≠ 0)
    (x : Fin (k + 2) → ℝ) :
    x ⬝ᵥ (staircaseGram r).mulVec x = (x 0 + r 0 * ∑ i : Fin (k + 1), x i.succ) ^ 2 +
      (1 - r 0 ^ 2) * ((fun i => x i.succ) ⬝ᵥ
        (staircaseGram (staircaseTail r)).mulVec (fun i => x i.succ)) := by
  have hinner (i : Fin (k + 1)) : (staircaseGram r).mulVec x i.succ =
      r 0 * x 0 + r 0 ^ 2 * ∑ j : Fin (k + 1), x j.succ +
        (1 - r 0 ^ 2) * (staircaseGram (staircaseTail r)).mulVec (fun j => x j.succ) i := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    simp only [staircaseGram_of_gt _ (Fin.succ_pos _), Fin.val_zero, Fin.mk_zero,
      staircaseGram_succ_succ r h1c, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc,
      Matrix.mulVec, dotProduct]
    ring
  rw [dotProduct, Fin.sum_univ_succ, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  simp only [staircaseGram_diag, one_mul, staircaseGram_of_lt _ (Fin.succ_pos _), Fin.val_zero,
    Fin.mk_zero, hinner, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    dotProduct, mul_left_comm (x _) (1 - r 0 ^ 2)]
  ring

/-- Schur-complement positive-definiteness criterion for `staircaseGram r` ([GuruswamiLi2026],
Proposition 2.3, p. 6, unrefereed preprint). -/
theorem staircaseGram_posDef_iff {k : ℕ} (r : Fin (k + 1) → ℝ) :
    (staircaseGram r).PosDef ↔ |r 0| < 1 ∧ (staircaseGram (staircaseTail r)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec, Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hpd⟩
    have htest (s : ℝ) (hs : s = 1 ∨ s = -1) : 0 < 2 * (1 + s * r 0) := by
      have hpos := hpd (x := Fin.cons 1 (Fin.cons s 0)) (fun h => by simpa using congrFun h 0)
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Fin.cons_zero,
        Fin.cons_succ, Pi.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero, add_zero,
        staircaseGram_diag, staircaseGram_of_lt _ (Fin.succ_pos 0),
        staircaseGram_of_gt _ (Fin.succ_pos 0), Fin.val_zero, Fin.mk_zero] at hpos
      rcases hs with rfl | rfl <;> linarith
    have hr0 : |r 0| < 1 :=
      abs_lt.mpr ⟨by linarith [htest 1 (Or.inl rfl)], by linarith [htest (-1) (Or.inr rfl)]⟩
    have h1c : 0 < 1 - r 0 ^ 2 := by nlinarith [(abs_lt.mp hr0).1, (abs_lt.mp hr0).2]
    refine ⟨hr0, staircaseGram_isHermitian _, fun y hy => ?_⟩
    have hpos := hpd (x := Fin.cons (-r 0 * ∑ i, y i) y) fun h =>
      hy (funext fun i => by simpa using congrFun h i.succ)
    rw [star_trivial, staircaseGram_quad_split r h1c.ne'] at hpos
    simp only [Fin.cons_zero, Fin.cons_succ,
      show (-r 0 * ∑ i, y i + r 0 * ∑ i, y i) ^ 2 = 0 by ring, zero_add] at hpos
    rw [star_trivial]
    nlinarith
  · rintro ⟨hr0, _, hpd⟩
    have h1c : 0 < 1 - r 0 ^ 2 := by nlinarith [(abs_lt.mp hr0).1, (abs_lt.mp hr0).2]
    refine ⟨staircaseGram_isHermitian _, fun x hx => ?_⟩
    rw [star_trivial, staircaseGram_quad_split r h1c.ne' x]
    by_cases hy : (fun i : Fin (k + 1) => x i.succ) = 0
    · rw [hy, show Finset.univ.sum (0 : Fin (k + 1) → ℝ) = 0 from Finset.sum_eq_zero fun _ _ => rfl]
      simp only [mul_zero, add_zero, Matrix.mulVec_zero, dotProduct_zero]
      exact sq_pos_of_ne_zero fun h0 => hx (funext fun i => Fin.cases h0 (fun j => congrFun hy j) i)
    nlinarith [star_trivial (fun i : Fin (k + 1) => x i.succ) ▸ hpd hy,
      sq_nonneg (x 0 + r 0 * ∑ i : Fin (k + 1), x i.succ)]

/-- Recursive equal-norm RHC exponent `c_R` for `staircaseGram r` ([GuruswamiLi2026],
Definition 2.9, pp. 8-9, unrefereed preprint). -/
noncomputable def staircaseThreshold : ∀ {k : ℕ}, (Fin k → ℝ) → ℝ
  | 0, _ => 1
  | k + 1, r =>
      let q := staircaseThreshold (staircaseTail r)
      let c := r 0 ^ 2
      let B := 1 + q * (1 - c) + c * ((k + 1 : ℕ) : ℝ)
      (B - √(B ^ 2 - 4 * q * (1 - c))) / 2

/-- Base case (`k = 0`): `staircaseThreshold r = 1`. -/
@[simp, scoped grind =]
theorem staircaseThreshold_zero (r : Fin 0 → ℝ) : staircaseThreshold r = 1 := by rfl

/-- Recursive step (`k + 1`) defining equation for `staircaseThreshold`. -/
@[scoped grind =]
theorem staircaseThreshold_succ {k : ℕ} (r : Fin (k + 1) → ℝ) :
    staircaseThreshold r =
      let q := staircaseThreshold (staircaseTail r)
      let c := r 0 ^ 2
      let B := 1 + q * (1 - c) + c * ((k + 1 : ℕ) : ℝ)
      (B - √(B ^ 2 - 4 * q * (1 - c))) / 2 := by rfl

/-- Pairwise case (`k = 1`): `staircaseThreshold r = 1 - |r 0|`. -/
@[simp, scoped grind =]
theorem staircaseThreshold_one (r : Fin 1 → ℝ) : staircaseThreshold r = 1 - |r 0| := by
  simp only [staircaseThreshold, Nat.cast_one, zero_add, one_mul, mul_one]
  rw [show 1 + (1 - r 0 ^ 2) + r 0 ^ 2 = 2 by ring,
    show (2 : ℝ) ^ 2 - 4 * (1 - r 0 ^ 2) = (2 * |r 0|) ^ 2 by nlinarith [sq_abs (r 0)],
    Real.sqrt_sq (by positivity)]
  ring

private theorem staircaseThreshold_zero_head {k : ℕ} {r : Fin (k + 1) → ℝ} (hr0 : r 0 = 0)
    (hq1 : staircaseThreshold (staircaseTail r) ≤ 1) :
    staircaseThreshold r = staircaseThreshold (staircaseTail r) := by
  simp only [staircaseThreshold, hr0, zero_pow two_ne_zero, sub_zero, mul_one, zero_mul, add_zero]
  rw [show (1 + staircaseThreshold (staircaseTail r)) ^ 2 - 4 * staircaseThreshold (staircaseTail r)
      = (1 - staircaseThreshold (staircaseTail r)) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  ring

/-- `staircaseThreshold r` lies in `(0, 1]` whenever `staircaseGram r` is positive definite. -/
theorem staircaseThreshold_pos_and_le_one : ∀ {k : ℕ} {r : Fin k → ℝ}, (staircaseGram r).PosDef →
    0 < staircaseThreshold r ∧ staircaseThreshold r ≤ 1
  | 0, _, _ => ⟨zero_lt_one, le_rfl⟩
  | k + 1, r, hpd => by
      obtain ⟨hr0, htail⟩ := (staircaseGram_posDef_iff r).mp hpd
      obtain ⟨hq0, hq1⟩ := staircaseThreshold_pos_and_le_one htail
      set q := staircaseThreshold (staircaseTail r)
      set c := r 0 ^ 2
      set m : ℝ := ((k + 1 : ℕ) : ℝ)
      set B := 1 + q * (1 - c) + c * m
      have h1c : 0 < 1 - c := by nlinarith [(abs_lt.mp hr0).1, (abs_lt.mp hr0).2]
      have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr (Nat.succ_pos k)
      have hlt : √(B ^ 2 - 4 * q * (1 - c)) < B :=
        (Real.sqrt_lt' (by nlinarith [sq_nonneg (r 0)])).mpr (by nlinarith)
      have hle := Real.le_sqrt_of_sq_le (show (B - 2 * q) ^ 2 ≤ B ^ 2 - 4 * q * (1 - c) by
        nlinarith [show B ^ 2 - 4 * q * (1 - c) = (B - 2 * q) ^ 2 + 4 * q * c * (m + 1 - q) by ring,
          mul_nonneg (mul_nonneg hq0.le (sq_nonneg (r 0))) (by linarith : 0 ≤ m + 1 - q)])
      exact ⟨show 0 < (B - √(B ^ 2 - 4 * q * (1 - c))) / 2 by linarith,
        (show (B - √(B ^ 2 - 4 * q * (1 - c))) / 2 ≤ q by linarith).trans hq1⟩

scoped grind_pattern staircaseThreshold_pos_and_le_one => staircaseThreshold r

/-- Step optimality of `staircaseThreshold` when `r 0 ≠ 0` and `0 < p ≤ staircaseThreshold r`. -/
theorem staircaseThreshold_step_corr {k : ℕ} {r : Fin (k + 1) → ℝ}
    (hpd : (staircaseGram r).PosDef) (hr0_ne : r 0 ≠ 0) {p : ℝ} (hp0 : 0 < p)
    (hple : p ≤ staircaseThreshold r) :
    p < staircaseThreshold (staircaseTail r) ∧
      |r 0| ≤ √((1 - p / staircaseThreshold (staircaseTail r)) /
        (1 - ((k + 1 : ℕ) : ℝ) * Real.conjExponent p / staircaseThreshold (staircaseTail r))) := by
  obtain ⟨hr0, htail⟩ := (staircaseGram_posDef_iff r).mp hpd
  obtain ⟨hq0, hq1⟩ := staircaseThreshold_pos_and_le_one htail
  set q := staircaseThreshold (staircaseTail r)
  set c := r 0 ^ 2
  set m : ℝ := ((k + 1 : ℕ) : ℝ)
  set B := 1 + q * (1 - c) + c * m
  have hc : 0 < c := sq_pos_of_ne_zero hr0_ne
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr (Nat.succ_pos k)
  have hdeq : B ^ 2 - 4 * q * (1 - c) = (B - 2 * q) ^ 2 + 4 * q * c * (m + 1 - q) := by ring
  have hpos := mul_pos (mul_pos hq0 hc) (by linarith : 0 < m + 1 - q)
  have hp_lt_q : p < q := lt_of_le_of_lt hple (show (B - √(B ^ 2 - 4 * q * (1 - c))) / 2 < q by
    linarith [(Real.lt_sqrt (x := B - 2 * q) (y := B ^ 2 - 4 * q * (1 - c)) (by nlinarith)).mpr
      (by nlinarith)])
  have h1p : 0 < 1 - p := by linarith
  have hquad : 0 ≤ p ^ 2 - B * p + q * (1 - c) := by
    have h1 : √(B ^ 2 - 4 * q * (1 - c)) ≤ B - 2 * p := by linarith [show p ≤ (B - √(B ^ 2 -
      4 * q * (1 - c))) / 2 from hple]
    nlinarith [(pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2).trans_eq'
      (Real.sq_sqrt (by nlinarith [sq_nonneg (B - 2 * q)]))]
  refine ⟨hp_lt_q, ?_⟩
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt <| (le_div_iff₀ (by
    linarith [div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity : 0 < m)
      (conjExponent_neg_of_pos_of_lt_one hp0 (hp_lt_q.trans_le hq1))) hq0])).mpr <|
    le_of_mul_le_mul_left ?_ (mul_pos hq0 h1p)
  rw [show Real.conjExponent p = -p / (1 - p) by
      rw [Real.conjExponent]
      field_simp [(show p - 1 ≠ 0 by linarith), h1p.ne']
      ring,
    show (q * (1 - p)) * (c * (1 - m * (-p / (1 - p)) / q)) = c * (q * (1 - p) + m * p) by
      field_simp [hq0.ne', h1p.ne']
      ring,
    show (q * (1 - p)) * (1 - p / q) = (q - p) * (1 - p) by field_simp [hq0.ne']]
  nlinarith

private theorem lpMean_finset_prod_ge {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    {μ : Measure α} [IsProbabilityMeasure μ] {p' c M : ℝ} (hp' : p' < 0) (hc : 0 < c)
    {h : κ → α → ℝ} (hhm : ∀ j, Measurable (h j)) (hhb : ∀ j x, c ≤ h j x ∧ h j x ≤ M) :
    (∏ j : κ, lpMean μ ((Fintype.card κ : ℝ) * p') (h j)) ≤ lpMean μ p' fun x => ∏ j, h j x := by
  by_cases hκ : IsEmpty κ
  · simp [lpMean_const μ p' zero_lt_one]
  have : Nonempty κ := not_isEmpty_iff.mp hκ
  have hpos (j : κ) (x : α) : 0 < h j x := hc.trans_le (hhb j x).1
  set m : ℝ := (Fintype.card κ : ℝ)
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hs : m * p' < 0 := mul_neg_of_pos_of_neg hm hp'
  let A (j : κ) : ℝ := lpMean μ (m * p') (h j)
  have hApos (j : κ) : 0 < A j := lpMean_pos_of_pos μ _ (hpos j)
    (fun h => absurd h hs.ne) fun _ => integrable_rpow_of_pos_bounds hc (hhm j) (hhb j)
  have hu (j : κ) (x : α) : 0 < h j x / A j := div_pos (hpos j x) (hApos j)
  have hdiv_int (j : κ) : Integrable (fun x => (h j x / A j) ^ (m * p')) μ :=
    integrable_rpow_of_pos_bounds (div_pos hc (hApos j)) ((hhm j).div_const _) fun x =>
      ⟨div_le_div_of_nonneg_right (hhb j x).1 (hApos j).le,
        div_le_div_of_nonneg_right (hhb j x).2 (hApos j).le⟩
  have hBpos : 0 < ∏ j : κ, A j := Finset.prod_pos fun j _ => hApos j
  have hP_int := integrable_abs_rpow_of_bounds (μ := μ) (r := p') (pow_pos hc _).le
    (fun _ => pow_pos hc _) (Finset.measurable_prod _ fun j _ => hhm j)
    fun x => finset_prod_bounds hc.le fun j => hhb j x
  have hheq : (fun x => (∏ j : κ, h j x / A j) ^ p') =
      fun x => |∏ j : κ, h j x| ^ p' / (∏ j : κ, A j) ^ p' := funext fun x => by
    rw [Finset.prod_div_distrib, Real.div_rpow (Finset.prod_nonneg fun j _ => (hpos j x).le)
      hBpos.le, abs_of_pos (Finset.prod_pos fun j _ => hpos j x)]
  have hint := integral_mono (hheq ▸ hP_int.div_const _)
    (integrable_finsetSum _ fun j _ => (hdiv_int j).const_mul _) fun x => by
      have hgm := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : κ => m⁻¹)
        (fun j => (h j x / A j) ^ (m * p')) (fun _ _ => inv_nonneg.mpr hm.le)
        (by simp [Finset.sum_const, nsmul_eq_mul, m]) fun j _ => Real.rpow_nonneg (hu j x).le _
      rwa [show ∏ j : κ, ((h j x / A j) ^ (m * p')) ^ m⁻¹ = (∏ j : κ, h j x / A j) ^ p' from
        (Finset.prod_congr rfl fun j _ => by
          rw [← Real.rpow_mul (hu j x).le, show m * p' * m⁻¹ = p' by field_simp [hm.ne']]).trans
          (Real.finsetProd_rpow Finset.univ _ (fun j _ => (hu j x).le) p')] at hgm
  have hAint (j : κ) : ∫ x, (h j x / A j) ^ (m * p') ∂μ = 1 := by
    simp_rw [Real.div_rpow (hpos j _).le (hApos j).le]
    rw [integral_div, show ∫ x, h j x ^ (m * p') ∂μ = A j ^ (m * p') by
      simpa only [abs_of_pos (hpos j _)] using (lpMean_rpow μ hs.ne (h j)).symm,
      div_self (Real.rpow_pos_of_pos (hApos j) _).ne']
  rw [hheq, integral_div, integral_finsetSum _ fun j _ => (hdiv_int j).const_mul _] at hint
  simp_rw [integral_const_mul, hAint, mul_one] at hint
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hm.ne'] at hint
  rw [lpMean_of_ne_zero _ hp'.ne]
  simpa only [Real.rpow_rpow_inv hBpos.le hp'.ne] using Real.rpow_le_rpow_of_nonpos
    (integral_rpow_pos_of_ae_pos (ae_of_all _ fun x => Finset.prod_pos fun j _ => hpos j x) hP_int)
    ((div_le_one (Real.rpow_pos_of_pos hBpos p')).mp hint) (inv_lt_zero.mpr hp').le

private theorem measurable_staircaseStep {k : ℕ} {ι : Type*} (ρ : ℝ) :
    Measurable fun q : (ι → ℝ) × Matrix ι (Fin (k + 1)) ℝ =>
      Matrix.of fun i => Fin.cons (α := fun _ => ℝ) (q.1 i) fun j =>
        ρ * q.1 i + √(1 - ρ ^ 2) * q.2 i j :=
  .of_eval_matrix _ fun _ a => Fin.cases measurable_fst.eval (fun _ =>
    (measurable_const.mul measurable_fst.eval).add
      (measurable_const.mul measurable_snd.eval_matrix)) a

private theorem gaussianRows_staircaseGram_zero {ι : Type*} [Fintype ι] (r : Fin 0 → ℝ) :
    (gaussianRows ι (staircaseGram r)).map (fun Z i => Z i 0) = γ[ι] := by
  have h1 : staircaseGram r = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i
    fin_cases j
    simp
  rw [h1, gaussianRows, Measure.map_map (by fun_prop) (by fun_prop), gaussianVec_one]
  simpa [Function.comp_def, (measurePreserving_eval (fun _ : Fin 1 => γ₁) 0).map_eq] using
    Measure.pi_map_pi (μ := fun _ : ι => Measure.pi fun _ : Fin 1 => γ₁)
      (f := fun _ v => v 0) fun _ => (measurable_pi_apply 0).aemeasurable

private theorem gaussianRows_staircaseGram_succ {k : ℕ} {ι : Type*} [Fintype ι]
    {r : Fin (k + 1) → ℝ} (hpd : (staircaseGram r).PosDef) :
    gaussianRows ι (staircaseGram r) =
      (γ[ι].prod (gaussianRows ι (staircaseGram (staircaseTail r)))).map fun q =>
        Matrix.of fun i =>
          Fin.cons (q.1 i) fun j => r 0 * q.1 i + √(1 - r 0 ^ 2) * q.2 i j := by
  obtain ⟨hr0, htail⟩ := (staircaseGram_posDef_iff r).mp hpd
  have h1c : 0 < 1 - r 0 ^ 2 := by nlinarith [(abs_lt.mp hr0).1, (abs_lt.mp hr0).2]
  let E : Matrix (Fin (k + 2)) (Unit ⊕ Fin (k + 1)) ℝ := Matrix.of fun a u =>
    Fin.cases (Sum.elim (fun _ => 1) (fun _ => 0) u)
      (fun i => Sum.elim (fun _ => r 0) (fun j => if i = j then √(1 - r 0 ^ 2) else 0) u) a
  have hcov : E * Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) 0 0
      (staircaseGram (staircaseTail r)) * Eᵀ = staircaseGram r := by
    ext a b
    refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b <;>
      simp only [E, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks,
        Matrix.transpose_apply, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Sum.elim_inl,
        Sum.elim_inr, Matrix.one_apply, Matrix.zero_apply, Fintype.sum_unique, mul_ite, mul_zero,
        ite_mul, zero_mul, mul_one, one_mul, add_zero, zero_add, Finset.sum_const_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, staircaseGram_diag,
        staircaseGram_of_lt _ (Fin.succ_pos _), staircaseGram_of_gt _ (Fin.succ_pos _),
        Fin.val_zero, Fin.mk_zero]
    rw [staircaseGram_succ_succ r h1c.ne', mul_right_comm, Real.mul_self_sqrt h1c.le]
    ring
  have hmu : Measurable fun (x : ℝ) (_ : Unit) => x := measurable_pi_iff.mpr fun _ => measurable_id
  have hu : (γ₁).map (fun (x : ℝ) (_ : Unit) => x) = gaussianVec (1 : Matrix Unit Unit ℝ) :=
    (gaussianVec_one (ι := Unit)).symm ▸ (MeasurePreserving.symm (MeasurableEquiv.funUnique Unit ℝ)
      ⟨(MeasurableEquiv.funUnique Unit ℝ).measurable,
        (measurePreserving_eval (fun _ : Unit => γ₁) ()).map_eq⟩).map_eq
  have hm_mul : Measurable (E *ᵥ ·) :=
    (Matrix.mulVecLin E).continuous_of_finiteDimensional.measurable
  have hm_sum : Measurable fun p : (Unit → ℝ) × (Fin (k + 1) → ℝ) => Sum.elim p.1 p.2 :=
    measurable_sumElim_comp measurable_fst measurable_snd
  have hfeq : (fun p : ℝ × (Fin (k + 1) → ℝ) =>
      Fin.cons (α := fun _ => ℝ) p.1 fun j => r 0 * p.1 + √(1 - r 0 ^ 2) * p.2 j) =
      (E *ᵥ ·) ∘ (fun p : (Unit → ℝ) × (Fin (k + 1) → ℝ) => Sum.elim p.1 p.2) ∘
        Prod.map (fun (x : ℝ) (_ : Unit) => x) id := funext fun p => funext fun a => by
    refine Fin.cases ?_ (fun i => ?_) a <;>
      simp [E, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hf : Measurable fun p : ℝ × (Fin (k + 1) → ℝ) =>
      Fin.cons (α := fun _ => ℝ) p.1 fun j => r 0 * p.1 + √(1 - r 0 ^ 2) * p.2 j :=
    hfeq ▸ (hm_mul.comp hm_sum).comp (hmu.prodMap measurable_id)
  have hvec : ((γ₁).prod (gaussianVec (staircaseGram (staircaseTail r)))).map
      (fun p => Fin.cons (α := fun _ => ℝ) p.1 fun j => r 0 * p.1 + √(1 - r 0 ^ 2) * p.2 j) =
      gaussianVec (staircaseGram r) := by
    have hmap := gaussianVec_map (Matrix.fromBlocks_posSemidef_diagonal _ _
      Matrix.PosDef.one.posSemidef htail.posSemidef) E
    rw [hcov, ← gaussianVec_fromBlocks Matrix.PosDef.one.posSemidef htail.posSemidef, ← hu,
      ← Measure.map_id (μ := gaussianVec (staircaseGram (staircaseTail r))),
      Measure.map_prod_map _ _ hmu measurable_id, Measure.map_map hm_mul hm_sum,
      Measure.map_map (hm_mul.comp hm_sum) (hmu.prodMap measurable_id)] at hmap
    exact hfeq.symm ▸ hmap
  have hfp : Measurable fun (x : ι → ℝ × (Fin (k + 1) → ℝ)) (i : ι) =>
      Fin.cons (α := fun _ => ℝ) (x i).1 fun j => r 0 * (x i).1 + √(1 - r 0 ^ 2) * (x i).2 j :=
    measurable_pi_iff.mpr fun i => hf.comp (measurable_pi_apply i)
  rw [gaussianRows, gaussianRows, ← hvec, ← Measure.pi_map_pi fun _ => hf.aemeasurable,
    ← Measure.map_id (μ := γ[ι]), Measure.map_prod_map _ _ measurable_id measurable_matrix_of,
    ← (measurePreserving_arrowProdEquivProdArrow _ _ ι _ _).map_eq,
    Measure.map_map measurable_matrix_of hfp,
    Measure.map_map (measurable_staircaseStep (r 0)) (measurable_id.prodMap measurable_matrix_of),
    Measure.map_map ((measurable_staircaseStep (r 0)).comp
      (measurable_id.prodMap measurable_matrix_of)) (MeasurableEquiv.measurable _)]
  rfl

private theorem integral_gaussianRows_staircaseGram_succ {k : ℕ} {ι : Type*} [Fintype ι]
    {r : Fin (k + 1) → ℝ} (hpd : (staircaseGram r).PosDef) {c M : ℝ} (hc : 0 ≤ c)
    {f : Fin (k + 2) → (ι → ℝ) → ℝ} (hfm : ∀ j, Measurable (f j))
    (hf : ∀ j z, c ≤ f j z ∧ f j z ≤ M) :
    Integrable (fun z₀ => f 0 z₀ * ∫ W, ∏ j : Fin (k + 1), f j.succ
        (fun i => r 0 * z₀ i + √(1 - r 0 ^ 2) * W i j)
        ∂gaussianRows ι (staircaseGram (staircaseTail r))) γ[ι] ∧
      (∫ Z, ∏ j : Fin (k + 2), f j (fun i => Z i j) ∂gaussianRows ι (staircaseGram r)) =
        ∫ z₀, f 0 z₀ * ∫ W, ∏ j : Fin (k + 1), f j.succ
          (fun i => r 0 * z₀ i + √(1 - r 0 ^ 2) * W i j)
          ∂gaussianRows ι (staircaseGram (staircaseTail r)) ∂γ[ι] := by
  have hfm_prod : Measurable fun Z : Matrix ι (Fin (k + 2)) ℝ => ∏ j, f j (fun i => Z i j) :=
    Finset.measurable_prod _ fun j _ =>
      (hfm j).comp (measurable_pi_iff.mpr fun _ => measurable_id.eval_matrix)
  have hint_prod : Integrable (fun q : (ι → ℝ) × Matrix ι (Fin (k + 1)) ℝ =>
      ∏ j : Fin (k + 2), f j fun i => (Matrix.of fun i =>
        Fin.cons (q.1 i) fun j => r 0 * q.1 i + √(1 - r 0 ^ 2) * q.2 i j) i j)
      (γ[ι].prod (gaussianRows ι (staircaseGram (staircaseTail r)))) :=
    Integrable.of_bound (hfm_prod.comp (measurable_staircaseStep (r 0))).aestronglyMeasurable
      (M ^ (k + 2)) (ae_of_all _ fun _ => (Real.norm_of_nonneg (Finset.prod_nonneg fun j _ =>
        hc.trans (hf j _).1)).trans_le
        ((finset_prod_bounds hc fun j => hf j _).2.trans_eq (by rw [Fintype.card_fin])))
  have hsplit (z₀ : ι → ℝ) : ∫ W, ∏ j : Fin (k + 2), f j (fun i => (Matrix.of fun i =>
        Fin.cons (z₀ i) fun j => r 0 * z₀ i + √(1 - r 0 ^ 2) * W i j) i j)
        ∂gaussianRows ι (staircaseGram (staircaseTail r)) = f 0 z₀ * ∫ W,
        ∏ j : Fin (k + 1), f j.succ (fun i => r 0 * z₀ i + √(1 - r 0 ^ 2) * W i j)
        ∂gaussianRows ι (staircaseGram (staircaseTail r)) := by
    simp_rw [Matrix.of_apply, Fin.prod_univ_succ (n := k + 1), Fin.cons_zero, Fin.cons_succ]
    exact integral_const_mul _ _
  exact ⟨(funext hsplit) ▸ hint_prod.integral_prod_left, by
    rw [gaussianRows_staircaseGram_succ hpd,
      integral_map (measurable_staircaseStep (r 0)).aemeasurable hfm_prod.aestronglyMeasurable,
      integral_prod _ hint_prod, funext hsplit]⟩

private theorem gaussianNoiseOp_rpow_bounds {ι : Type*} [Fintype ι] (ρ : ℝ) {q c M : ℝ}
    (hq0 : 0 < q) (hc : 0 < c) (hM : c ≤ M) {u : (ι → ℝ) → ℝ} (hum : Measurable u)
    (hu : ∀ y, c ≤ u y ∧ u y ≤ M) :
    Measurable (fun z => (gaussianNoiseOp ρ (fun y => u y ^ q) z) ^ q⁻¹) ∧
      ∀ z, c ≤ (gaussianNoiseOp ρ (fun y => u y ^ q) z) ^ q⁻¹ ∧
        (gaussianNoiseOp ρ (fun y => u y ^ q) z) ^ q⁻¹ ≤ M :=
  let ⟨hm, hb⟩ := gaussianNoiseOp_bounds ρ (hum.pow_const q) fun y =>
    ⟨Real.rpow_le_rpow hc.le (hu y).1 hq0.le,
      Real.rpow_le_rpow (hc.trans_le (hu y).1).le (hu y).2 hq0.le⟩
  ⟨hm.pow_const q⁻¹, fun z => ⟨(Real.rpow_rpow_inv hc.le hq0.ne').symm ▸
      Real.rpow_le_rpow (Real.rpow_nonneg hc.le q) (hb z).1 (inv_nonneg.mpr hq0.le),
    (Real.rpow_rpow_inv (hc.le.trans hM) hq0.ne').symm ▸ Real.rpow_le_rpow
      ((Real.rpow_nonneg hc.le q).trans (hb z).1) (hb z).2 (inv_nonneg.mpr hq0.le)⟩⟩

private theorem multivariate_gaussian_reverseHC_step {ι : Type*} [Fintype ι] {ρ p q s c M : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hp_lt_q : p < q) (hs_neg : s < 0)
    (hcorr : |ρ| ≤ √((1 - p / q) / (1 - s / q))) (hc : 0 < c)
    {u : (ι → ℝ) → ℝ} (hum : Measurable u) (hu : ∀ y, c ≤ u y ∧ u y ≤ M) :
    lpMean γ[ι] p u ≤ lpMean γ[ι] s fun z => (gaussianNoiseOp ρ (fun y => u y ^ q) z) ^ q⁻¹ := by
  have huq (y : ι → ℝ) := And.intro (Real.rpow_le_rpow hc.le (hu y).1 hq0.le)
    (Real.rpow_le_rpow (hc.trans_le (hu y).1).le (hu y).2 hq0.le)
  have hUb := (gaussianNoiseOp_bounds ρ (hum.pow_const q) huq).2
  have hcq : 0 < c ^ q := Real.rpow_pos_of_pos hc q
  have h1 := Real.rpow_le_rpow (z := q⁻¹) (lpMean_nonneg _ _ _) (gaussian_one_function_reverseHC
    (p := p / q) (q := s / q) ((div_lt_one hq0).mpr hp_lt_q).le (div_ne_zero hp0.ne' hq0.ne')
    (div_lt_div_of_pos_right (hs_neg.trans hp0) hq0) (div_ne_zero hs_neg.ne hq0.ne') hcorr hcq.le
    (fun _ => hcq) (hum.pow_const q) huq) (by positivity)
  rwa [lpMean_rpow_inv_eq _ hp0.ne' hq0 fun _ => (hc.trans_le (hu _).1).le,
    show gaussianNoiseOp ρ (fun y => u y ^ q) = fun z => ((gaussianNoiseOp ρ (fun y => u y ^ q) z) ^
      q⁻¹) ^ q from funext fun z => (Real.rpow_inv_rpow (hcq.trans_le (hUb z).1).le hq0.ne').symm,
    lpMean_rpow_inv_eq _ hs_neg.ne hq0 fun z =>
      Real.rpow_nonneg (hcq.trans_le (hUb z).1).le _] at h1

private theorem multivariate_gaussian_reverseHC_pos : ∀ {k : ℕ} {ι : Type*} [Fintype ι]
    {r : Fin k → ℝ} (_ : (staircaseGram r).PosDef) {p c M : ℝ} (_ : 0 < p)
    (_ : p ≤ staircaseThreshold r) (_ : 0 < c) (_ : c ≤ M) {f : Fin (k + 1) → (ι → ℝ) → ℝ}
    (_ : ∀ j, Measurable (f j)) (_ : ∀ j z, c ≤ f j z ∧ f j z ≤ M),
    (∏ j : Fin (k + 1), lpMean γ[ι] p (f j)) ≤
      ∫ Z, ∏ j : Fin (k + 1), f j (fun i => Z i j) ∂gaussianRows ι (staircaseGram r)
  | 0, ι, _, r, _, p, c, _, hp0, hp1, hc, _, f, hfm, hf => by
      have hmap := integral_map (μ := gaussianRows ι (staircaseGram r))
        (φ := fun Z : Matrix ι (Fin 1) ℝ => fun i => Z i 0) (f := f 0)
        (measurable_pi_iff.mpr fun _ => measurable_id.eval_matrix).aemeasurable
        (hfm 0).aestronglyMeasurable
      rw [gaussianRows_staircaseGram_zero r] at hmap
      simpa only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, hmap] using
        lpMean_le_integral_of_bounds (μ := γ[ι]) hp0 hp1 hc (hfm 0) (hf 0)
  | k + 1, ι, _, r, hpd, p, c, M, hp0, hple, hc, hM, f, hfm, hf => by
      obtain ⟨_, htail⟩ := (staircaseGram_posDef_iff r).mp hpd
      obtain ⟨hq0, hq1⟩ := staircaseThreshold_pos_and_le_one htail
      set q := staircaseThreshold (staircaseTail r)
      obtain ⟨hint_rhs, heq⟩ := integral_gaussianRows_staircaseGram_succ hpd hc.le hfm hf
      rw [heq, Fin.prod_univ_succ]
      by_cases hr0_zero : r 0 = 0
      · simp only [hr0_zero, zero_mul, zero_pow two_ne_zero, sub_zero, Real.sqrt_one, zero_add,
          one_mul, integral_mul_const]
        exact mul_le_mul (lpMean_le_integral_of_bounds hp0
            (hple.trans (staircaseThreshold_pos_and_le_one hpd).2) hc (hfm 0) (hf 0))
          (multivariate_gaussian_reverseHC_pos htail hp0
            (hple.trans_eq (staircaseThreshold_zero_head hr0_zero hq1)) hc hM
            (fun j => hfm j.succ) fun j => hf j.succ)
          (Finset.prod_nonneg fun _ _ => lpMean_nonneg _ _ _)
          (integral_nonneg fun z => (hc.trans_le (hf 0 z).1).le)
      · obtain ⟨hp_lt_q, hcorr⟩ := staircaseThreshold_step_corr hpd hr0_zero hp0 hple
        have hp'_neg := conjExponent_neg_of_pos_of_lt_one hp0 (hp_lt_q.trans_le hq1)
        let h (j : Fin (k + 1)) (z₀ : ι → ℝ) :=
          (gaussianNoiseOp (r 0) (fun y => f j.succ y ^ q) z₀) ^ q⁻¹
        have hhr (j : Fin (k + 1)) := gaussianNoiseOp_rpow_bounds (r 0) hq0 hc hM
          (hfm j.succ) (hf j.succ)
        have hPm : Measurable fun z : ι → ℝ => ∏ j : Fin (k + 1), h j z :=
          Finset.measurable_prod _ fun j _ => (hhr j).1
        have hPb (z : ι → ℝ) : c ^ (k + 1) ≤ (∏ j, h j z) ∧ (∏ j, h j z) ≤ M ^ (k + 1) := by
          simpa only [Fintype.card_fin] using finset_prod_bounds hc.le fun j => (hhr j).2 z
        have hfh_int := integrable_mul_of_bounds (μ := γ[ι]) hc.le (pow_pos hc _).le hM (hfm 0) hPm
          (hf 0) hPb
        have hstep1 := integral_mono hfh_int hint_rhs fun z₀ => mul_le_mul_of_nonneg_left (by
          simpa only [h, lpMean_of_nonneg _ hq0.ne' (fun _ => (hc.trans_le (hf _ _).1).le),
            gaussianNoiseOp] using multivariate_gaussian_reverseHC_pos htail hq0 le_rfl hc hM
            (f := fun j y => f j.succ (fun i => r 0 * z₀ i + √(1 - r 0 ^ 2) * y i))
            (fun j => (hfm j.succ).comp (by fun_prop)) fun j _ => hf j.succ _)
          (hc.trans_le (hf 0 z₀).1).le
        have hstep2 := lpMean_mul_lpMean_le_integral_mul_of_pos γ[ι] hp0 (hp_lt_q.trans_le hq1)
          (fun z => (hc.trans_le (hf 0 z).1).le)
          (fun z => Finset.prod_pos fun j _ => hc.trans_le ((hhr j).2 z).1)
          (integrable_rpow_of_pos_bounds hc (hfm 0) (hf 0))
          (integrable_rpow_of_pos_bounds (pow_pos hc _) hPm hPb) hfh_int
        exact ((mul_le_mul_of_nonneg_left ((Finset.prod_le_prod₀ (fun _ _ => lpMean_nonneg _ _ _)
            fun j _ => multivariate_gaussian_reverseHC_step hp0 hq0 hp_lt_q
              (mul_neg_of_pos_of_neg (by positivity) hp'_neg) hcorr hc (hfm j.succ)
              (hf j.succ)).trans (by
            simpa only [Fintype.card_fin] using lpMean_finset_prod_ge hp'_neg hc
              (fun j => (hhr j).1) fun j => (hhr j).2))
          (lpMean_nonneg _ _ _)).trans hstep2).trans hstep1

/-- Multivariate Gaussian reverse hypercontractivity for positive-definite staircase Gram matrices,
stated directly against `gaussianRows ι (staircaseGram r)` (Gaussian-space analogue using the
staircase Gram matrix and recursive threshold `c_R` of [GuruswamiLi2026], Definitions 2.2 and 2.9,
unrefereed preprint). -/
theorem multivariate_gaussian_reverseHC {k : ℕ} {ι : Type*} [Fintype ι] {r : Fin k → ℝ}
    (hpd : (staircaseGram r).PosDef) {p M : ℝ} (hp0 : 0 < p) (hple : p ≤ staircaseThreshold r)
    {f : Fin (k + 1) → (ι → ℝ) → ℝ} (hfm : ∀ j, Measurable (f j))
    (hf : ∀ j z, 0 ≤ f j z ∧ f j z ≤ M) :
    (∏ j : Fin (k + 1), lpMean γ[ι] p (f j)) ≤
      ∫ Z, ∏ j : Fin (k + 1), f j (fun i => Z i j) ∂gaussianRows ι (staircaseGram r) := by
  have hM : 0 ≤ M := (hf 0 0).1.trans (hf 0 0).2
  let fn (n : ℕ) (j : Fin (k + 1)) (z : ι → ℝ) : ℝ := f j z + ((n + 1 : ℕ) : ℝ)⁻¹
  have h1le (n : ℕ) : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (Nat.succ_pos n))
  have hfb (n : ℕ) (j : Fin (k + 1)) (z : ι → ℝ) : 0 ≤ fn n j z ∧ fn n j z ≤ M + 1 :=
    ⟨add_nonneg (hf j z).1 (by positivity), add_le_add (hf j z).2 (h1le n)⟩
  refine le_of_tendsto_of_tendsto
    (tendsto_finsetProd _ fun j _ => tendsto_lpMean_of_bounds hp0.ne' le_rfl
      (fun h => absurd h (by linarith)) (fun n => ((hfm j).add_const _).aestronglyMeasurable)
      (fun z => ⟨(hf j z).1, by linarith [(hf j z).2]⟩) (fun n => hfb n j) (ae_of_all _ fun _ => by
        simpa only [fn, add_zero] using tendsto_const_nhds.add tendsto_inv_nat_succ))
    (tendsto_integral_of_dominated_convergence (fun _ => (M + 1) ^ (k + 1))
      (fun _ => (Finset.measurable_prod _ fun j _ => ((hfm j).add_const _).comp
        (measurable_pi_iff.mpr fun i =>
          (measurable_pi_apply j).comp (measurable_pi_apply i))).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun Z =>
        (Real.norm_of_nonneg (Finset.prod_nonneg fun j _ => (hfb n j _).1)).trans_le (by
          simpa only [Fintype.card_fin] using (finset_prod_bounds le_rfl fun j => hfb n j _).2))
      (ae_of_all _ fun _ => tendsto_finsetProd _ fun _ _ => by
        simpa only [fn, Function.comp_apply, add_zero] using
          tendsto_const_nhds.add tendsto_inv_nat_succ))
    (Eventually.of_forall fun n => multivariate_gaussian_reverseHC_pos hpd hp0 hple
      (c := ((n + 1 : ℕ) : ℝ)⁻¹) (M := M + 1) (inv_pos.mpr (by positivity)) (by linarith [h1le n])
      (fun j => (hfm j).add_const _) fun j z => ⟨by linarith [(hf j z).1], (hfb n j z).2⟩)

/-! ### Boundary and non-vacuity examples -/

private example {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {A B : Set (Fin 2 → ℝ)} (hAm : MeasurableSet A)
    (hBm : MeasurableSet B) (hA : Real.exp (-(a ^ 2 / 2)) ≤ γ[Fin 2].real A)
    (hB : Real.exp (-(b ^ 2 / 2)) ≤ γ[Fin 2].real B) :
    Real.exp (-((a ^ 2 + b ^ 2) / 2)) ≤ (correlatedGaussianPi (Fin 2) 0).real (A ×ˢ B) := by
  simpa using gaussian_reverse_small_set_expansion le_rfl zero_lt_one ha hb hAm hBm hA hB

private example {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Real.exp (-(2 * Real.log 2 / (1 - ρ))) ≤ 1 / 2 - Real.arccos ρ / (2 * Real.pi) := by
  let H : Set (Fin 1 → ℝ) := {z | z 0 ≤ 0}
  have hHm : MeasurableSet H := measurableSet_le (measurable_pi_apply 0) measurable_const
  have hvol : γ[Fin 1].real H = 1 / 2 := by
    rw [Measure.real, show H = (fun z : Fin 1 → ℝ => z 0) ⁻¹' Set.Iic (0 : ℝ) from rfl,
      (measurePreserving_eval (fun _ : Fin 1 => γ₁) 0).measure_preimage
        measurableSet_Iic.nullMeasurableSet]
    simpa [Measure.real, one_div, cdf_eq_real] using cdf_gaussianReal_zero_zero (v := 1) one_ne_zero
  set a := √(2 * Real.log 2)
  have ha2 : a ^ 2 = 2 * Real.log 2 := Real.sq_sqrt (by positivity)
  have hexp : Real.exp (-(a ^ 2 / 2)) = 1 / 2 := by
    rw [ha2, show -(2 * Real.log 2 / 2) = -Real.log 2 by ring, Real.exp_neg, Real.exp_log two_pos,
      one_div]
  have hlow := gaussian_reverse_small_set_expansion hρ0 hρ1 (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) hHm hHm (by rw [hexp, hvol]) (by rw [hexp, hvol])
  rw [show (a ^ 2 + 2 * ρ * a * a + a ^ 2) / (2 * (1 - ρ ^ 2)) = 2 * Real.log 2 / (1 - ρ) by
    rw [show a ^ 2 + 2 * ρ * a * a + a ^ 2 = 2 * (1 + ρ) * a ^ 2 by ring, ha2]
    field_simp [(show 1 - ρ ≠ 0 by linarith), (show 1 - ρ ^ 2 ≠ 0 by nlinarith)]
    ring] at hlow
  refine hlow.trans_eq ?_
  rw [← gaussianNoiseStability_indicator_Iic_eval (ι := Fin 1) (abs_le.mpr ⟨by linarith, hρ1.le⟩) 0,
    gaussianNoiseStability, ← integral_indicator_one (hHm.prod hHm)]
  exact integral_congr_ae (ae_of_all _ fun w => by
    by_cases h1 : w.1 0 ≤ 0 <;> by_cases h2 : w.2 0 ≤ 0 <;> simp [H, Set.mem_prod, h1, h2])

private example : (staircaseGram (![1 / 2] : Fin 1 → ℝ)).PosDef ∧
    0 < staircaseThreshold (![1 / 2] : Fin 1 → ℝ) := by
  have hpd : (staircaseGram (![1 / 2] : Fin 1 → ℝ)).PosDef := (staircaseGram_posDef_iff _).mpr
    ⟨by norm_num, Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨staircaseGram_isHermitian _,
      fun x hx => by
        simpa [dotProduct, Matrix.mulVec] using
          mul_self_pos.mpr fun h => hx (funext fun i => Fin.eq_zero i ▸ h)⟩⟩
  exact ⟨hpd, (staircaseThreshold_pos_and_le_one hpd).1⟩

private example {f : (Fin 1 → ℝ) → ℝ} (hfm : Measurable f) (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1) :
    lpMean γ[Fin 1] 1 f ≤ lpMean γ[Fin 1] (1 / 2) (gaussianNoiseOp 0 f) :=
  gaussian_one_function_reverseHC le_rfl one_ne_zero (by norm_num) (by norm_num) (by norm_num)
    le_rfl (fun h => absurd h (by norm_num)) hfm hf

private example {f g : (Fin 1 → ℝ) → ℝ} (hfm : Measurable f) (hgm : Measurable g)
    (hf : ∀ z, 0 ≤ f z) (hg : ∀ z, 0 ≤ g z) (hf2 : MemLp f 2 γ[Fin 1]) (hg2 : MemLp g 2 γ[Fin 1]) :
    lpMean γ[Fin 1] (1 + (-1 / 2)) f * lpMean γ[Fin 1] (1 + (-1 / 2)) g ≤
      ∫ z, f z * gaussianNoiseOp (-1 / 2) g z ∂γ[Fin 1] :=
  gaussian_two_function_reverseHC (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [show (-1 / 2 : ℝ) * (-1 / 2) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        norm_num)
    hfm hgm hf hg hf2 hg2

private example {f : Fin 3 → (Fin 1 → ℝ) → ℝ} (hfm : ∀ j, Measurable (f j))
    (hf : ∀ j z, 0 ≤ f j z ∧ f j z ≤ 1) :
    staircaseTail (![1 / 2, 1 / 2] : Fin 2 → ℝ) 0 = 1 / 3 ∧
      (∏ j : Fin 3, lpMean γ[Fin 1] (staircaseThreshold (![1 / 2, 1 / 2] : Fin 2 → ℝ)) (f j)) ≤
        ∫ Z, ∏ j : Fin 3, f j (fun i => Z i j) ∂
          gaussianRows (Fin 1) (staircaseGram (![1 / 2, 1 / 2] : Fin 2 → ℝ)) := by
  have htail : staircaseTail (![1 / 2, 1 / 2] : Fin 2 → ℝ) 0 = 1 / 3 := by
    simp [staircaseTail_apply]
    norm_num
  have hpd1 : (staircaseGram (staircaseTail (![1 / 2, 1 / 2] : Fin 2 → ℝ))).PosDef :=
    (staircaseGram_posDef_iff _).mpr ⟨by rw [htail]; norm_num,
      Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨staircaseGram_isHermitian _, fun x hx => by
        simpa [dotProduct, Matrix.mulVec] using
          mul_self_pos.mpr fun h => hx (funext fun i => Fin.eq_zero i ▸ h)⟩⟩
  have hpd2 : (staircaseGram (![1 / 2, 1 / 2] : Fin 2 → ℝ)).PosDef :=
    (staircaseGram_posDef_iff _).mpr ⟨by norm_num, hpd1⟩
  exact ⟨htail, multivariate_gaussian_reverseHC hpd2 (staircaseThreshold_pos_and_le_one hpd2).1
    le_rfl hfm hf⟩

end Cslib.Probability.ReverseHypercontractivity
