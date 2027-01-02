/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Polynomial.Gegenbauer
public import CslibFrontier.Foundations.Probability.Gaussian.NoiseOperator
public import CslibFrontier.Foundations.Probability.ReverseHypercontractivity.WeightedReverseHolder
public import CslibFrontier.Foundations.Probability.SphericalMeasure
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Complex.Basic
import CslibFrontier.Foundations.Probability.Gaussian.Correlated
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.ReverseHypercontractivity.GaussianReverseHC
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spherical Averaging, Gaussian-Projected Markov Operator, and Gegenbauer Eigenvalues

Provides intermediate spherical-operator infrastructure on `S^{n - 1}` (with `sphereMeasure n`) for
follow-up harmonic decomposition and spherical reverse hypercontractivity modules
(`SphericalHarmonics.lean` and `SphericalReverseHC.lean`): defines `sphericalAvgMap`,
`sphericalAvgOp` (`A_r`), `antipodalFlip` (`f^{[r]}`), `gaussianSphericalOp` (`S_r`),
`sphereCoordEvenMoment`, and `sphericalGegenbauer` (`G_{k, n}`). The published two-function
spherical reverse hypercontractivity and density Frankl-Rödl theorem endpoints of
[GuruswamiLi2025] and [GuruswamiLi2026] remain in follow-up modules rather than this
infrastructure file.

## Main definitions and results

* `sphereCoordEvenMoment`, `integral_sphereMeasure_coord_pow_even`,
  `integral_sphereMeasure_coord_pow_even_le`, `integral_sphereMeasure_coord_pow_even_le_sub_one`:
  exact even coordinate moments and upper bounds from `stdGaussian_polar_factor`.
* `sphericalAvgMap`, `sphericalAvgOp`, `antipodalFlip`, `sphericalAvgOp_eq_integral_of_map_e0`,
  `sphericalAvgOp_comp_linearIsometryEquiv`, `sphericalAvgOp_eq_abs_antipodalFlip`:
  frame-independent `O(n)`-invariant spherical averaging operator and antipodal reflection.
* `gaussianSphericalOp`, `integral_mul_gaussianSphericalOp_eq_gaussianNoiseOp`,
  `gaussianSphericalOp_two_function_reverseHC`,
  `gaussianSphericalOp_two_function_reverseHC_antipodal`,
  `gaussianSphericalOp_one_function_reverseHC`: Markov properties and exact dimension-free
  reverse hypercontractivity of the Gaussian-projected spherical operator.
* `sphericalGegenbauer`, `sphericalGegenbauer_eq_integral_complex`,
  `abs_sphericalGegenbauer_le_one`, `sphericalGegenbauer_recurrence`,
  `sphericalGegenbauer_eq_normalized_gegenbauer`, `abs_sphericalGegenbauer_sub_pow_le_exp`:
  complex integral, recurrence, `Gegenbauer` bridge, and exponential proximity bound.

## References

* [C. Borell, *Positivity improving operators and hypercontractivity*][Borell1982]
* [E. Mossel, K. Oleszkiewicz, A. Sen, *On Reverse Hypercontractivity*][MosselOleszkiewiczSen2013]
* [V. Guruswami, S. Li, *Density Frankl-Rödl on the Sphere*][GuruswamiLi2025]
* [V. Guruswami, S. Li, *Multivariate Reverse Hypercontractivity on the Sphere and Robust Hardness
  of Promise CSPs*][GuruswamiLi2026] (unrefereed preprint, arXiv:2612.25490v2 / ECCC TR26-374)
* Existing in-repo foundations reused read-only: `SphericalMeasure` (Samuel Schlesinger, Will
  Oursler), `Gegenbauer` (Abdulrahman Diaa), `NoiseOperator` and `Correlated` (Vincent Liew), and
  transitively `Borell`, `CDF`, `CentralLimit`, and `ReverseHypercontractivity` (Vincent Liew),
  `Tridiagonal` (Abdulrahman Diaa), `TotalVariation.Integral`, `Wishart`, and `BlockDiagonalOrder`
  (Anthropic, PBC, Abdulrahman Diaa), `LogConvex` (Bolton Bailey), `Chebyshev` (Christian
  Reitwiessner), `Hamming` (Johannes Bausch), `PMF` and `Moments` (Josha Dekker, Devon Tuma,
  Kexing Ying, Karn Seth, Renfei Zhou), and `Flip` (OpenAI).
-/

public section

namespace Cslib.Probability.ReverseHypercontractivity

open MeasureTheory ProbabilityTheory Finset Filter Real
open Cslib.ForMathlib.ProbabilityTheory
open Cslib.ForMathlib.Polynomial.Gegenbauer
open scoped BigOperators Topology ENNReal RealInnerProductSpace

local notation "Euc[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "γ[" ι "]" => Measure.pi fun _ : ι => gaussianReal 0 1
local notation "γE[" n "]" => stdGaussian (EuclideanSpace ℝ (Fin n))

/-! ### Equatorial embedding, Householder frames, and measure-preserving helpers -/

private noncomputable def e0 (m : ℕ) : Euc[m + 1] := EuclideanSpace.single 0 1

private noncomputable def embedTail {m : ℕ} : Euc[m] →ₗᵢ[ℝ] Euc[m + 1] where
  toFun y := WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) (0 : ℝ) y.ofLp)
  map_add' _ _ := PiLp.ext fun i => Fin.cases (by simp) (fun _ => rfl) i
  map_smul' _ _ := PiLp.ext fun i => Fin.cases (by simp) (fun _ => rfl) i
  norm_map' y := by
    change ‖WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) (0 : ℝ) y.ofLp)‖ = ‖y‖
    simp only [EuclideanSpace.norm_eq, Fin.sum_univ_succ, Fin.cons_zero, norm_zero,
      zero_pow two_ne_zero, zero_add, Fin.cons_succ]

private theorem inner_e0_embedTail {m : ℕ} (y : Euc[m]) : ⟪e0 m, embedTail y⟫ = 0 := by
  simp [e0, embedTail, EuclideanSpace.inner_single_left]

private noncomputable def householderMap {m : ℕ} (u w : Euc[m + 1]) : Euc[m + 1] :=
  w - (2 * ⟪e0 m - u, w⟫ / ‖e0 m - u‖ ^ 2) • (e0 m - u)

private theorem householderMap_e0 {m : ℕ} {u : Euc[m + 1]} (hu : ‖u‖ = 1) :
    householderMap u (e0 m) = u := by
  by_cases h : e0 m - u = 0
  · simp [householderMap, (sub_eq_zero.mp h).symm]
  · have hnorm : ‖e0 m - u‖ ^ 2 = 2 * ⟪e0 m - u, e0 m⟫ := by
      rw [norm_sub_sq_real, show ‖e0 m‖ = 1 by simp [e0], hu, inner_sub_left,
        real_inner_self_eq_norm_sq, show ‖e0 m‖ = 1 by simp [e0], real_inner_comm u (e0 m)]
      ring
    rw [householderMap, hnorm, div_self (hnorm ▸ pow_ne_zero 2 (norm_ne_zero_iff.mpr h)),
      one_smul, sub_sub_cancel]

private theorem inner_householderMap {m : ℕ} (u x y : Euc[m + 1]) :
    ⟪householderMap u x, householderMap u y⟫ = ⟪x, y⟫ := by
  set v := e0 m - u
  change ⟪x - (2 * ⟪v, x⟫ / ‖v‖ ^ 2) • v, y - (2 * ⟪v, y⟫ / ‖v‖ ^ 2) • v⟫ = ⟪x, y⟫
  by_cases hv : v = 0
  · simp [hv]
  · simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm x v]
    field_simp [pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)]
    ring

private theorem householderEquiv_inv {m : ℕ} (u x : Euc[m + 1]) :
    householderMap u (householderMap u x) = x := by
  set v := e0 m - u
  change (x - (2 * ⟪v, x⟫ / ‖v‖ ^ 2) • v) -
    (2 * ⟪v, x - (2 * ⟪v, x⟫ / ‖v‖ ^ 2) • v⟫ / ‖v‖ ^ 2) • v = x
  by_cases hv : v = 0
  · simp [hv]
  · rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      show 2 * (⟪v, x⟫ - 2 * ⟪v, x⟫ / ‖v‖ ^ 2 * ‖v‖ ^ 2) / ‖v‖ ^ 2 = -(2 * ⟪v, x⟫ / ‖v‖ ^ 2) by
        field_simp [pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)]
        ring, neg_smul, sub_neg_eq_add, sub_add_cancel]

private noncomputable def householderEquiv {m : ℕ} (u : Euc[m + 1]) :
    Euc[m + 1] ≃ₗᵢ[ℝ] Euc[m + 1] where
  toFun := householderMap u
  invFun := householderMap u
  left_inv := householderEquiv_inv u
  right_inv := householderEquiv_inv u
  map_add' _ _ := by
    simp only [householderMap, inner_add_right, mul_add, add_div, add_smul]
    abel
  map_smul' c x := by
    simp only [householderMap, real_inner_smul_right, RingHom.id_apply]
    rw [show 2 * (c * ⟪e0 m - u, x⟫) / ‖e0 m - u‖ ^ 2 =
      c * (2 * ⟪e0 m - u, x⟫ / ‖e0 m - u‖ ^ 2) by ring, mul_smul, ← smul_sub]
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    simpa [real_inner_self_eq_norm_sq] using inner_householderMap u x x

/-- Antipodal negation preserves `sphereMeasure d`. -/
theorem measurePreserving_neg_sphereMeasure (d : ℕ) :
    MeasurePreserving (MeasurableEquiv.neg Euc[d]) (sphereMeasure d) (sphereMeasure d) :=
  ⟨(MeasurableEquiv.neg _).measurable,
    sphereMeasure_map_linearIsometryEquiv (LinearIsometryEquiv.neg ℝ)⟩

/-- Coordinate extraction `WithLp.ofLp` pushes `stdGaussian Euc[n]` to `γ[Fin n]`. -/
theorem measurePreserving_ofLp_stdGaussian (n : ℕ) :
    MeasurePreserving (WithLp.ofLp (p := 2) (V := Fin n → ℝ)) (γE[n]) (γ[Fin n]) :=
  ⟨by fun_prop, by
    rw [← (measurePreserving_toLp_pi_gaussianReal (Fin n)).map_eq,
      Measure.map_map (by fun_prop) (by fun_prop)]
    simp [Function.comp_def]⟩

private theorem measurePreserving_radial_lift (n : ℕ) :
    MeasurePreserving (fun z : Fin n → ℝ => normalizeVec (WithLp.toLp 2 z))
      γ[Fin n] (sphereMeasure n) :=
  ⟨(measurable_normalizeVec n).comp (by fun_prop), by
    change Measure.map (normalizeVec ∘ WithLp.toLp 2) γ[Fin n] = _
    rw [← Measure.map_map (measurable_normalizeVec n) (by fun_prop),
      (measurePreserving_toLp_pi_gaussianReal (Fin n)).map_eq, sphereMeasure_eq_map_normalizeVec]⟩

/-- Polar product map `(u, g) ↦ ‖g‖ • u` pushes `(sphereMeasure n).prod γE[n]` to `γE[n]`. -/
theorem measurePreserving_norm_smul_sphereMeasure {n : ℕ} (hn : 1 ≤ n) :
    MeasurePreserving (fun p : Euc[n] × Euc[n] => ‖p.2‖ • p.1)
      ((sphereMeasure n).prod (γE[n])) (γE[n]) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hswap : ((sphereMeasure (m + 1)).prod (γE[m + 1])).map
      (fun p : Euc[m + 1] × Euc[m + 1] => (‖p.2‖, p.1)) =
      ((γE[m + 1]).map norm).prod (sphereMeasure (m + 1)) := by
    change Measure.map (Prod.map (norm : Euc[m + 1] → ℝ) id ∘ Prod.swap) _ = _
    rw [← Measure.map_map (continuous_norm.measurable.prodMap measurable_id) measurable_swap,
      Measure.prod_swap]
    simpa [Measure.map_id] using (Measure.map_prod_map (γE[m + 1]) (sphereMeasure (m + 1))
      (continuous_norm (E := Euc[m + 1])).measurable measurable_id).symm
  refine ⟨by fun_prop, ?_⟩
  change Measure.map
    ((fun q : ℝ × Euc[m + 1] => q.1 • q.2) ∘ fun p : Euc[m + 1] × Euc[m + 1] => (‖p.2‖, p.1)) _ = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop), hswap, ← (stdGaussian_polar_factor m).1,
    Measure.map_map (by fun_prop) (continuous_norm.measurable.prodMk (measurable_normalizeVec _)),
    Measure.map_congr (g := id) ((ae_ne_zero_stdGaussian hn).mono fun x hx => by
      simp [normalizeVec, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx)]), Measure.map_id]

private theorem measurePreserving_polar_pair {n : ℕ} (hn : 1 ≤ n) :
    MeasurePreserving (fun ⟨u, x, g⟩ => (‖x‖ • u, g))
      ((sphereMeasure n).prod ((γE[n]).prod (γE[n]))) ((γE[n]).prod (γE[n])) := by
  convert ((measurePreserving_norm_smul_sphereMeasure hn).prod (MeasurePreserving.id (γE[n]))).comp
    (measurePreserving_prodAssoc (sphereMeasure n) (γE[n]) (γE[n])).symm using 1
  funext ⟨_, _, _⟩
  rfl

private theorem measurePreserving_gaussianNoise_stdGaussian (n : ℕ) {r : ℝ} (hr : |r| ≤ 1) :
    MeasurePreserving (fun p : Euc[n] × Euc[n] => r • p.1 + √(1 - r ^ 2) • p.2)
      ((γE[n]).prod (γE[n])) (γE[n]) := by
  convert (measurePreserving_toLp_pi_gaussianReal (Fin n)).comp
    ((measurePreserving_gaussianNoise (ι := Fin n) hr).comp
      ((measurePreserving_ofLp_stdGaussian n).prod (measurePreserving_ofLp_stdGaussian n))) using 1
  exact funext fun ⟨_, _⟩ => PiLp.ext fun _ => rfl

/-- `lpMean` is invariant under measure-preserving maps on measurable functions. -/
theorem lpMean_comp_measurePreserving {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {Φ : α → β} (hΦ : MeasurePreserving Φ μ ν)
    (p : ℝ) {f : β → ℝ} (hf : Measurable f) :
    lpMean μ p (fun x => f (Φ x)) = lpMean ν p f := by
  by_cases hp : p = 0
  · subst hp
    rw [lpMean_zero, lpMean_zero, ← hΦ.map_eq, integral_map hΦ.aemeasurable
      (f := fun x => Real.log (f x)) (Real.measurable_log.comp hf).aestronglyMeasurable]
  · rw [lpMean_of_ne_zero _ hp, lpMean_of_ne_zero _ hp, ← hΦ.map_eq, integral_map hΦ.aemeasurable
      (f := fun x => |f x| ^ p)
      ((continuous_abs.measurable.comp hf).pow_const p).aestronglyMeasurable]

/-- General `L^p` contraction (`1 ≤ p`) for Markov kernels pushed by `Φ : α × β → α`. -/
theorem lpMean_kernel_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Φ : α × β → α} (hΦ : MeasurePreserving Φ (μ.prod ν) μ) {p : ℝ} (hp : 1 ≤ p)
    {f : α → ℝ} (hfm : Measurable f) (hfp : Integrable (fun u => |f u| ^ p) μ) :
    Integrable (fun u => |∫ y, f (Φ (u, y)) ∂ν| ^ p) μ ∧
      lpMean μ p (fun u => ∫ y, f (Φ (u, y)) ∂ν) ≤ lpMean μ p f := by
  have hp0 : 0 < p := by linarith
  have hcomp := hΦ.integrable_comp_of_integrable hfp
  have hpt : ∀ᵐ u ∂μ, |∫ y, f (Φ (u, y)) ∂ν| ^ p ≤ ∫ y, |f (Φ (u, y))| ^ p ∂ν :=
    hcomp.prod_right_ae.mono fun u hu => by
      have h1 := lpMean_le_lpMean_of_pos_le ν zero_lt_one hp
        (f := fun y => |f (Φ (u, y))|) (fun _ => abs_nonneg _) hu
      rw [lpMean_one, lpMean_of_nonneg _ hp0.ne' (fun _ => abs_nonneg _)] at h1
      simp only [abs_abs] at h1
      exact (Real.rpow_le_rpow (abs_nonneg _) (abs_integral_le_integral_abs.trans h1)
        hp0.le).trans_eq (Real.rpow_inv_rpow (integral_nonneg fun _ => by positivity) hp0.ne')
  have hm : Measurable fun u => ∫ y, f (Φ (u, y)) ∂ν :=
    ((hfm.comp hΦ.measurable).stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  have hlhs : Integrable (fun u => |∫ y, f (Φ (u, y)) ∂ν| ^ p) μ :=
    hcomp.integral_prod_left.mono'
      ((continuous_abs.measurable.comp hm).pow_const p).aestronglyMeasurable
      (hpt.mono fun _ hu => by rwa [Real.norm_of_nonneg (by positivity)])
  refine ⟨hlhs, ?_⟩
  rw [lpMean_of_ne_zero _ hp0.ne', lpMean_of_ne_zero _ hp0.ne']
  exact Real.rpow_le_rpow (integral_nonneg fun _ => by positivity)
    ((integral_mono_ae hlhs hcomp.integral_prod_left hpt).trans_eq <|
      (integral_prod _ hcomp).symm.trans <|
        (integral_map hΦ.aemeasurable (hΦ.map_eq ▸ hfp.1)).symm.trans (by rw [hΦ.map_eq]))
    (inv_nonneg.mpr hp0.le)

/-- Mass conservation of a measure-preserving Markov kernel on any `Integrable f μ`. -/
theorem integral_kernel_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Φ : α × β → α} (hΦ : MeasurePreserving Φ (μ.prod ν) μ) {f : α → ℝ} (hf : Integrable f μ) :
    ∫ u, ∫ y, f (Φ (u, y)) ∂ν ∂μ = ∫ u, f u ∂μ :=
  (integral_prod (f ∘ Φ) (hΦ.integrable_comp_of_integrable hf)).symm.trans <|
    (integral_map hΦ.aemeasurable (hΦ.map_eq.symm ▸ hf.1)).symm.trans (by rw [hΦ.map_eq])

/-- Almost-everywhere linearity on differences for a measure-preserving Markov kernel. -/
theorem kernel_sub_ae {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Φ : α × β → α} (hΦ : MeasurePreserving Φ (μ.prod ν) μ)
    {a b : α → ℝ} (ha : Integrable a μ) (hb : Integrable b μ) :
    (fun u => ∫ y, (a - b) (Φ (u, y)) ∂ν) =ᵐ[μ]
      fun u => (∫ y, a (Φ (u, y)) ∂ν) - ∫ y, b (Φ (u, y)) ∂ν :=
  ((hΦ.integrable_comp_of_integrable ha).prod_right_ae.and
    (hΦ.integrable_comp_of_integrable hb).prod_right_ae).mono fun _ ⟨h1, h2⟩ => integral_sub h1 h2

/-- Almost-everywhere equal functions have identical `lpMean μ 2`. -/
theorem lpMean_two_congr_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b : α → ℝ} (hab : a =ᵐ[μ] b) : lpMean μ 2 a = lpMean μ 2 b := by
  simpa only [lpMean_two] using congrArg Real.sqrt
    (integral_congr_ae (hab.mono fun _ h => by simp [h]))

/-- `L²` boundedness and contraction of a measure-preserving Markov kernel on any `MemLp f 2 μ`. -/
theorem memLp_two_kernel_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Φ : α × β → α} (hΦ : MeasurePreserving Φ (μ.prod ν) μ) {f : α → ℝ} (hf : MemLp f 2 μ) :
    MemLp (fun u => ∫ y, f (Φ (u, y)) ∂ν) 2 μ ∧
      lpMean μ 2 (fun u => ∫ y, f (Φ (u, y)) ∂ν) ≤ lpMean μ 2 f := by
  let f' := hf.aestronglyMeasurable.mk f
  have hfeq : f =ᵐ[μ] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hf'm : Measurable f' := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hop : (fun u => ∫ y, f (Φ (u, y)) ∂ν) =ᵐ[μ] fun u => ∫ y, f' (Φ (u, y)) ∂ν :=
    (Measure.ae_ae_of_ae_prod (hΦ.quasiMeasurePreserving.ae hfeq)).mono fun _ => integral_congr_ae
  have h' := lpMean_kernel_le hΦ (by norm_num : (1 : ℝ) ≤ 2) hf'm
    (by simpa [Real.rpow_two, sq_abs] using (hf.ae_eq hfeq).integrable_sq)
  exact ⟨((memLp_two_iff_integrable_sq
      ((hf'm.comp hΦ.measurable).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)).mpr
      (by simpa [Real.rpow_two, sq_abs] using h'.1)).ae_eq hop.symm,
    (lpMean_two_congr_ae hop).trans_le (h'.2.trans_eq (lpMean_two_congr_ae hfeq.symm))⟩

/-! ### Exact coordinate even moments on `S^{d - 1}` -/

/-- Recurrence `E[‖g‖^{2(a + 1)}] = (d + 2a) E[‖g‖^{2a}]` for `stdGaussian` on `Euc[d]`. -/
theorem stdGaussian_integral_norm_pow_even_succ {d : ℕ} (hd : 1 ≤ d) (a : ℕ) :
    ∫ g : Euc[d], ‖g‖ ^ (2 * (a + 1)) ∂γE[d] =
      ((d + 2 * a : ℕ) : ℝ) * ∫ g : Euc[d], ‖g‖ ^ (2 * a) ∂γE[d] := by
  rw [stdGaussian_integral_norm_pow_even hd (a + 1), stdGaussian_integral_norm_pow_even hd a,
    show Real.Gamma (((a + 1 : ℕ) : ℝ) + (d : ℝ) / 2) =
      ((a : ℝ) + (d : ℝ) / 2) * Real.Gamma ((a : ℝ) + (d : ℝ) / 2) by
        rw [Nat.cast_add, Nat.cast_one, show (a : ℝ) + 1 + (d : ℝ) / 2 =
          ((a : ℝ) + (d : ℝ) / 2) + 1 by ring, Real.Gamma_add_one (by positivity)]]
  push_cast [pow_succ]
  ring

/-- Even radial moments of `stdGaussian Euc[d]` (`1 ≤ d`) are nonzero. -/
theorem stdGaussian_integral_norm_pow_even_ne_zero {d : ℕ} (hd : 1 ≤ d) (a : ℕ) :
    ∫ g : Euc[d], ‖g‖ ^ (2 * a) ∂γE[d] ≠ 0 := by
  rw [stdGaussian_integral_norm_pow_even hd a]
  have := Real.Gamma_pos_of_pos (show (0 : ℝ) < (d : ℝ) / 2 by positivity)
  have := Real.Gamma_pos_of_pos (show (0 : ℝ) < (a : ℝ) + (d : ℝ) / 2 by positivity)
  positivity

/-- Every even power `‖g‖^{2a}` is integrable under `stdGaussian Euc[d]` (`1 ≤ d`). -/
theorem integrable_norm_pow_even_stdGaussian {d : ℕ} (hd : 1 ≤ d) (a : ℕ) :
    Integrable (fun g : Euc[d] => ‖g‖ ^ (2 * a)) (γE[d]) :=
  by_contra fun h => stdGaussian_integral_norm_pow_even_ne_zero hd a (integral_undef h)

/-- First, second, and centered squared moments of `‖u‖² / d` under `stdGaussian Euc[d]` (`1 ≤ d`):
`E[‖u‖²] = d`, `E[‖u‖² / d - 1] = 0`, and `E[(‖u‖² / d - 1)²] = 2 / d`. -/
theorem stdGaussian_norm_sq_moments {d : ℕ} (hd : 1 ≤ d) :
    Integrable (fun u : Euc[d] => ‖u‖) (γE[d]) ∧
    (∫ u : Euc[d], ‖u‖ ^ 2 ∂γE[d] = (d : ℝ)) ∧
    Integrable (fun u : Euc[d] => ‖u‖ ^ 2 / (d : ℝ) - 1) (γE[d]) ∧
    (∫ u : Euc[d], (‖u‖ ^ 2 / (d : ℝ) - 1) ∂γE[d] = 0) ∧
    Integrable (fun u : Euc[d] => (‖u‖ ^ 2 / (d : ℝ) - 1) ^ 2) (γE[d]) ∧
    (∫ u : Euc[d], (‖u‖ ^ 2 / (d : ℝ) - 1) ^ 2 ∂γE[d] = 2 / (d : ℝ)) := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have h2i : Integrable (fun u : Euc[d] => ‖u‖ ^ 2) (γE[d]) :=
    integrable_norm_pow_even_stdGaussian hd 1
  have h4i : Integrable (fun u : Euc[d] => ‖u‖ ^ 4) (γE[d]) :=
    integrable_norm_pow_even_stdGaussian hd 2
  have h2 : ∫ u : Euc[d], ‖u‖ ^ 2 ∂γE[d] = (d : ℝ) := by
    simpa using stdGaussian_integral_norm_pow_even_succ hd 0
  have h4 : ∫ u : Euc[d], ‖u‖ ^ 4 ∂γE[d] = (d : ℝ) * ((d : ℝ) + 2) := by
    simpa [h2, mul_comm] using stdGaussian_integral_norm_pow_even_succ hd 1
  have h1i : Integrable (fun u : Euc[d] => ‖u‖ ^ 2 / (d : ℝ) - 1) (γE[d]) :=
    (h2i.div_const _).sub (integrable_const 1)
  have h2qi : Integrable (fun u : Euc[d] => (‖u‖ ^ 2 / (d : ℝ) - 1) ^ 2) (γE[d]) :=
    ((h4i.div_const ((d : ℝ) ^ 2)).sub (h2i.const_mul (2 / (d : ℝ)))).add (integrable_const 1)
      |>.congr (ae_of_all _ fun _ => by
        dsimp only [Pi.add_apply, Pi.sub_apply]
        ring)
  refine ⟨((integrable_const (1 : ℝ)).add h2i).mono' (by fun_prop) (ae_of_all _ fun u => by
      dsimp only [Pi.add_apply]
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      nlinarith [sq_nonneg (‖u‖ - 1)]),
    h2, h1i, by
      rw [integral_sub (h2i.div_const _) (integrable_const 1), integral_div, h2, div_self hd0]
      simp,
    h2qi, by
      rw [integral_congr_ae (g := fun u : Euc[d] => ‖u‖ ^ 4 / (d : ℝ) ^ 2 -
          2 / (d : ℝ) * ‖u‖ ^ 2 + 1) (ae_of_all _ fun _ => by ring),
        integral_add (f := fun u => ‖u‖ ^ 4 / (d : ℝ) ^ 2 - 2 / (d : ℝ) * ‖u‖ ^ 2)
          (g := fun _ => (1 : ℝ)) ((h4i.div_const _).sub (h2i.const_mul _)) (integrable_const 1),
        integral_sub (f := fun u => ‖u‖ ^ 4 / (d : ℝ) ^ 2) (g := fun u => 2 / (d : ℝ) * ‖u‖ ^ 2)
          (h4i.div_const _) (h2i.const_mul _),
        integral_div, integral_const_mul, h4, h2]
      simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul,
        mul_one]
      field_simp [hd0]
      ring⟩

/-- Standard Gaussian directional moments on `Euc[d]`: for every unit vector `u` (`‖u‖ = 1`),
`g ↦ ⟪u, g⟫` lies in `L²(stdGaussian Euc[d])` with `E[⟪u, g⟫] = 0` and `E[⟪u, g⟫²] = 1`. -/
theorem stdGaussian_inner_unit_moments {d : ℕ} {u : Euc[d]} (hu : ‖u‖ = 1) :
    MemLp (fun g : Euc[d] => ⟪u, g⟫) 2 (γE[d]) ∧
    (∫ g : Euc[d], ⟪u, g⟫ ∂γE[d] = 0) ∧
    (∫ g : Euc[d], ⟪u, g⟫ ^ 2 ∂γE[d] = 1) := by
  have hproj : MeasurePreserving (fun g : Euc[d] => ⟪u, g⟫) (γE[d]) (gaussianReal 0 1) :=
    ⟨by fun_prop, stdGaussian_map_inner_unit hu⟩
  have hsq : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
    have h1 := variance_id_gaussianReal (μ := (0 : ℝ)) (v := 1)
    rw [variance_eq_integral aemeasurable_id] at h1
    simpa using h1
  refine ⟨by simpa [Function.comp_def] using
      (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := 1) 2).comp_measurePreserving hproj,
    (integral_map hproj.aemeasurable (f := id) (by fun_prop)).symm.trans (by
      rw [hproj.map_eq]
      simp),
    (integral_map hproj.aemeasurable (f := fun t : ℝ => t ^ 2) (by fun_prop)).symm.trans (by
      rw [hproj.map_eq, hsq])⟩

/-- Exact `2a`-th coordinate moment `∏_{j < a} (2j + 1) / (d + 2j)` on `S^{d - 1}`. -/
noncomputable def sphereCoordEvenMoment (d a : ℕ) : ℝ :=
  ∏ j ∈ Finset.range a, ((2 * j + 1 : ℕ) : ℝ) / ((d + 2 * j : ℕ) : ℝ)

/-- Unfolding `sphereCoordEvenMoment d a` as its explicit finite product. -/
theorem sphereCoordEvenMoment_eq_prod (d a : ℕ) :
    sphereCoordEvenMoment d a =
      ∏ j ∈ Finset.range a, ((2 * j + 1 : ℕ) : ℝ) / ((d + 2 * j : ℕ) : ℝ) := by rfl

/-- Base value `sphereCoordEvenMoment d 0 = 1`. -/
@[simp, scoped grind =]
theorem sphereCoordEvenMoment_zero (d : ℕ) : sphereCoordEvenMoment d 0 = 1 := by
  simp [sphereCoordEvenMoment]

/-- Degree-2 value `sphereCoordEvenMoment d 1 = 1 / d`. -/
@[simp, scoped grind =]
theorem sphereCoordEvenMoment_one (d : ℕ) : sphereCoordEvenMoment d 1 = 1 / (d : ℝ) := by
  simp [sphereCoordEvenMoment]

/-- Recursive step for `sphereCoordEvenMoment`. -/
@[scoped grind =]
theorem sphereCoordEvenMoment_succ (d a : ℕ) :
    sphereCoordEvenMoment d (a + 1) =
      sphereCoordEvenMoment d a * (((2 * a + 1 : ℕ) : ℝ) / ((d + 2 * a : ℕ) : ℝ)) := by
  rw [sphereCoordEvenMoment, sphereCoordEvenMoment, Finset.prod_range_succ]

/-- `sphereCoordEvenMoment d a` is nonnegative. -/
theorem sphereCoordEvenMoment_nonneg (d a : ℕ) : 0 ≤ sphereCoordEvenMoment d a :=
  Finset.prod_nonneg fun _ _ => by positivity

scoped grind_pattern sphereCoordEvenMoment_nonneg => sphereCoordEvenMoment d a

/-- Odd coordinate moments of `sphereMeasure d` vanish by antipodal symmetry. -/
theorem integral_sphereMeasure_coord_pow_odd {d : ℕ} (i : Fin d) {k : ℕ} (hk : Odd k) :
    ∫ x : Euc[d], x i ^ k ∂sphereMeasure d = 0 := by
  have h := (measurePreserving_neg_sphereMeasure d).integral_comp' (fun x : Euc[d] => x i ^ k)
  simp only [MeasurableEquiv.neg_apply, PiLp.neg_apply, hk.neg_pow, integral_neg] at h
  linarith

/-- **Exact even coordinate moments on `S^{d - 1}`** directly from `stdGaussian_polar_factor`. -/
theorem integral_sphereMeasure_coord_pow_even {d : ℕ} (i : Fin d) (a : ℕ) :
    ∫ x : Euc[d], x i ^ (2 * a) ∂sphereMeasure d = sphereCoordEvenMoment d a := by
  have hd : 1 ≤ d := Nat.succ_le_of_lt i.pos
  have hmap {k : ℕ} (j : Fin k) (b : ℕ) :
      ∫ g : Euc[k], g j ^ (2 * b) ∂γE[k] = ∫ t : ℝ, t ^ (2 * b) ∂gaussianReal 0 1 := by
    have hproj : (γE[k]).map (fun g : Euc[k] => g j) = gaussianReal 0 1 := by
      simpa [EuclideanSpace.inner_single_left] using
        stdGaussian_map_inner_unit (E := Euc[k]) (u := EuclideanSpace.single j 1) (by simp)
    rw [← hproj, integral_map (by fun_prop) (by fun_prop)]
  have hcoord (b : ℕ) :
      ∫ g : Euc[d], g i ^ (2 * b) ∂γE[d] = ∫ g : Euc[1], ‖g‖ ^ (2 * b) ∂γE[1] :=
    (hmap i b).trans <| (hmap (k := 1) 0 b).symm.trans <| integral_congr_ae
      (ae_of_all _ fun g => by simp [pow_mul, EuclideanSpace.real_norm_sq_eq])
  have hfactor (b : ℕ) : ∫ g : Euc[d], g i ^ (2 * b) ∂γE[d] =
      (∫ u : Euc[d], u i ^ (2 * b) ∂sphereMeasure d) * ∫ g : Euc[d], ‖g‖ ^ (2 * b) ∂γE[d] := by
    have hmp := measurePreserving_norm_smul_sphereMeasure hd
    conv_lhs => rw [← hmp.map_eq]
    rw [integral_map hmp.aemeasurable (by fun_prop)]
    simpa [PiLp.smul_apply, smul_eq_mul, mul_pow, mul_comm] using
      integral_prod_mul (μ := sphereMeasure d) (ν := γE[d])
        (f := fun u : Euc[d] => u i ^ (2 * b)) (g := fun g : Euc[d] => ‖g‖ ^ (2 * b))
  induction a with
  | zero => simp
  | succ a ih =>
    have hf1 := hfactor (a + 1)
    rw [hcoord, stdGaussian_integral_norm_pow_even_succ le_rfl a, ← hcoord a, hfactor a, ih,
      stdGaussian_integral_norm_pow_even_succ hd a] at hf1
    have hden : ((d + 2 * a : ℕ) : ℝ) ≠ 0 := by positivity
    rw [sphereCoordEvenMoment_succ]
    refine mul_right_cancel₀ (mul_ne_zero hden (stdGaussian_integral_norm_pow_even_ne_zero hd a)) ?_
    field_simp [hden]
    rw [show (1 + 2 * a : ℕ) = 2 * a + 1 by omega] at hf1
    linarith

/-- Spherical coordinate even-moment upper bound `E[X_i^{2a}] ≤ (2a / d)^a`. -/
theorem integral_sphereMeasure_coord_pow_even_le {d : ℕ} (i : Fin d) (a : ℕ) :
    ∫ x : Euc[d], x i ^ (2 * a) ∂sphereMeasure d ≤ (2 * (a : ℝ) / (d : ℝ)) ^ a := by
  have hd : 1 ≤ d := Nat.succ_le_of_lt i.pos
  rw [integral_sphereMeasure_coord_pow_even i a, sphereCoordEvenMoment,
    show (2 * (a : ℝ) / (d : ℝ)) ^ a = ∏ _j ∈ Finset.range a, (2 * (a : ℝ) / (d : ℝ)) by
      rw [Finset.prod_const, Finset.card_range]]
  refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j hj => ?_
  have := Finset.mem_range.mp hj
  exact div_le_div₀ (by positivity) (by exact_mod_cast (by omega : 2 * j + 1 ≤ 2 * a))
    (by positivity) (by exact_mod_cast (by omega : d ≤ d + 2 * j))

/-- Regev-Klartag style even-moment bound `E[X_i^{2a}] ≤ (2a / (d - 1))^a` for `d ≥ 2`. -/
theorem integral_sphereMeasure_coord_pow_even_le_sub_one {d : ℕ} (hd : 2 ≤ d) (i : Fin d) (a : ℕ) :
    ∫ x : Euc[d], x i ^ (2 * a) ∂sphereMeasure d ≤ (2 * (a : ℝ) / ((d : ℝ) - 1)) ^ a := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  exact (integral_sphereMeasure_coord_pow_even_le i a).trans <|
    pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)) a

/-! ### Spherical averaging operator and antipodal flip -/

/-- Spherical slice transport `(u, y) ↦ r • u + √(1 - r²) • H_u (embedTail y)`. -/
noncomputable def sphericalAvgMap (m : ℕ) (r : ℝ) (p : Euc[m + 1] × Euc[m]) : Euc[m + 1] :=
  r • p.1 + √(1 - r ^ 2) • householderMap p.1 (embedTail p.2)

/-- Defining Householder formula for `sphericalAvgMap m r (u, y)`. -/
theorem sphericalAvgMap_apply (m : ℕ) (r : ℝ) (u : Euc[m + 1]) (y : Euc[m]) :
    let e0 : Euc[m + 1] := EuclideanSpace.single 0 1
    let w : Euc[m + 1] := WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) (0 : ℝ) y.ofLp)
    sphericalAvgMap m r (u, y) =
      r • u + √(1 - r ^ 2) • (w - (2 * ⟪e0 - u, w⟫ / ‖e0 - u‖ ^ 2) • (e0 - u)) := by rfl

/-- `sphericalAvgMap` is measurable. -/
theorem measurable_sphericalAvgMap (m : ℕ) (r : ℝ) : Measurable (sphericalAvgMap m r) := by
  have : Measurable fun p : Euc[m + 1] × Euc[m + 1] => householderMap p.1 p.2 := by
    unfold householderMap
    fun_prop
  have := (embedTail (m := m)).continuous.measurable
  unfold sphericalAvgMap
  fun_prop

/-- `sphericalAvgMap m r (u, y)` lies on `S^m` with inner product `r` against `u`. -/
theorem norm_and_inner_sphericalAvgMap {m : ℕ} {r : ℝ} (hr : |r| ≤ 1) {u : Euc[m + 1]}
    (hu : ‖u‖ = 1) {y : Euc[m]} (hy : ‖y‖ = 1) :
    ‖sphericalAvgMap m r (u, y)‖ = 1 ∧ ⟪u, sphericalAvgMap m r (u, y)⟫ = r := by
  have h1r : 0 ≤ 1 - r ^ 2 := by nlinarith [(abs_le.mp hr).1, (abs_le.mp hr).2]
  have horth : ⟪u, householderMap u (embedTail y)⟫ = 0 := by
    simpa [householderMap_e0 hu, inner_e0_embedTail] using
      inner_householderMap u (e0 m) (embedTail y)
  have hh : ‖householderMap u (embedTail y)‖ = 1 := by
    change ‖householderEquiv u (embedTail y)‖ = 1
    rw [(householderEquiv u).norm_map, embedTail.norm_map, hy]
  refine ⟨?_, ?_⟩
  · rw [sphericalAvgMap, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_add_sq_real, norm_smul,
      norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hu, hh, mul_one, mul_one, sq_abs, sq_abs,
      Real.sq_sqrt h1r, real_inner_smul_left, real_inner_smul_right, horth]
    ring
  · rw [sphericalAvgMap, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu, horth]
    ring

/-- The **spherical averaging operator** `A_r` on `S^{n - 1}` ([GuruswamiLi2025, Section 2];
[GuruswamiLi2026, Definition 2.4, p. 7]). -/
noncomputable def sphericalAvgOp : ∀ (n : ℕ), ℝ → (Euc[n] → ℝ) → Euc[n] → ℝ
  | 0, _, f, u => f u
  | m + 1, r, f, u => ∫ y : Euc[m], f (sphericalAvgMap m r (u, y)) ∂sphereMeasure m

/-- Unfolding `sphericalAvgOp` at `n = m + 1`. -/
theorem sphericalAvgOp_succ (m : ℕ) (r : ℝ) (f : Euc[m + 1] → ℝ) (u : Euc[m + 1]) :
    sphericalAvgOp (m + 1) r f u =
      ∫ y : Euc[m], f (sphericalAvgMap m r (u, y)) ∂sphereMeasure m := by rfl

/-- At ambient dimension `0`, `sphericalAvgOp 0 r f u = f u`. -/
@[simp, scoped grind =]
theorem sphericalAvgOp_zero_dim (r : ℝ) (f : Euc[0] → ℝ) (u : Euc[0]) :
    sphericalAvgOp 0 r f u = f u := by rfl

/-- Frame-independence of `sphericalAvgOp` via any `U ∈ O(m + 1)` with `U e₀ = u`. -/
theorem sphericalAvgOp_eq_integral_of_map_e0 {m : ℕ} (r : ℝ) (f : Euc[m + 1] → ℝ)
    {u : Euc[m + 1]} (U : Euc[m + 1] ≃ₗᵢ[ℝ] Euc[m + 1])
    (hU : U (EuclideanSpace.single 0 1) = u) :
    sphericalAvgOp (m + 1) r f u =
      ∫ y : Euc[m],
        f (r • u + √(1 - r ^ 2) • U (WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) (0 : ℝ) y.ofLp)))
        ∂sphereMeasure m := by
  have hu : ‖u‖ = 1 := by
    rw [← hU, U.norm_map]
    simp
  let V := (householderEquiv u).trans U.symm
  have hV : V (e0 m) = e0 m := U.symm_apply_eq.mpr ((householderMap_e0 hu).symm ▸ hU).symm
  have h0 (X : Euc[m + 1] ≃ₗᵢ[ℝ] Euc[m + 1]) (hX : X (e0 m) = e0 m) (y : Euc[m]) :
      embedTail (WithLp.toLp 2 (fun i : Fin m => X (embedTail y) i.succ)) = X (embedTail y) := by
    ext i
    refine Fin.cases ?_ (fun _ => rfl) i
    have h := X.inner_map_map (e0 m) (embedTail y)
    rw [hX, inner_e0_embedTail] at h
    simpa [embedTail, e0, EuclideanSpace.inner_single_left] using h.symm
  let W : Euc[m] ≃ₗᵢ[ℝ] Euc[m] :=
    { toFun := fun y => WithLp.toLp 2 (fun i : Fin m => V (embedTail y) i.succ)
      invFun := fun y => WithLp.toLp 2 (fun i : Fin m => V.symm (embedTail y) i.succ)
      left_inv := fun y => PiLp.ext fun i =>
        congrFun (congrArg WithLp.ofLp ((congrArg V.symm (h0 V hV y)).trans
          (V.symm_apply_apply _))) i.succ
      right_inv := fun y => PiLp.ext fun i =>
        congrFun (congrArg WithLp.ofLp ((congrArg V
          (h0 V.symm (V.symm_apply_eq.mpr hV.symm) y)).trans (V.apply_symm_apply _))) i.succ
      map_add' := fun _ _ => PiLp.ext fun _ => by simp [map_add]
      map_smul' := fun _ _ => PiLp.ext fun _ => by simp [map_smul]
      norm_map' := fun y => by
        change ‖WithLp.toLp 2 (fun i : Fin m => V (embedTail y) i.succ)‖ = ‖y‖
        rw [← embedTail.norm_map, h0 V hV y, V.norm_map, embedTail.norm_map] }
  have hmp : MeasurePreserving W.toHomeomorph.toMeasurableEquiv
      (sphereMeasure m) (sphereMeasure m) :=
    ⟨W.continuous.measurable, sphereMeasure_map_linearIsometryEquiv W⟩
  change ∫ y : Euc[m], f (r • u + √(1 - r ^ 2) • householderMap u (embedTail y)) ∂sphereMeasure m =
    ∫ y : Euc[m], f (r • u + √(1 - r ^ 2) • U (embedTail y)) ∂sphereMeasure m
  rw [← hmp.integral_comp' (fun z : Euc[m] => f (r • u + √(1 - r ^ 2) • U (embedTail z)))]
  refine integral_congr_ae (ae_of_all _ fun y =>
    congrArg (fun v => f (r • u + √(1 - r ^ 2) • v)) ?_)
  change _ = U (embedTail (WithLp.toLp 2 fun i : Fin m => V (embedTail y) i.succ))
  rw [h0 V hV y]
  simp [V, householderEquiv]

/-- `sphericalAvgOp` fixes constant functions. -/
@[simp]
theorem sphericalAvgOp_const (n : ℕ) (r c : ℝ) (u : Euc[n]) :
    sphericalAvgOp n r (fun _ => c) u = c := by
  cases n with | zero => rfl | succ m => simp [sphericalAvgOp]

/-- At `r = 1`, `sphericalAvgOp (m + 1) 1 f u = f u`. -/
@[simp, scoped grind =]
theorem sphericalAvgOp_one (m : ℕ) (f : Euc[m + 1] → ℝ) (u : Euc[m + 1]) :
    sphericalAvgOp (m + 1) 1 f u = f u := by simp [sphericalAvgOp, sphericalAvgMap]

/-- `sphericalAvgOp` preserves pointwise nonnegativity. -/
theorem sphericalAvgOp_nonneg {n : ℕ} (r : ℝ) {f : Euc[n] → ℝ} (hf : ∀ x, 0 ≤ f x) (u : Euc[n]) :
    0 ≤ sphericalAvgOp n r f u := by
  cases n with | zero => exact hf u | succ m => exact integral_nonneg fun _ => hf _

/-- `sphericalAvgOp` commutes with scalar multiplication. -/
theorem sphericalAvgOp_const_mul (n : ℕ) (r c : ℝ) (f : Euc[n] → ℝ) (u : Euc[n]) :
    sphericalAvgOp n r (fun x => c * f x) u = c * sphericalAvgOp n r f u := by
  cases n with | zero => rfl | succ m => exact integral_const_mul c _

/-- `sphericalAvgOp` is measurable on measurable functions. -/
theorem measurable_sphericalAvgOp {n : ℕ} (r : ℝ) {f : Euc[n] → ℝ} (hf : Measurable f) :
    Measurable (sphericalAvgOp n r f) := by
  cases n with
  | zero => exact hf
  | succ m =>
    exact
      (hf.comp (measurable_sphericalAvgMap m r)).stronglyMeasurable.integral_prod_right'.measurable

/-- `O(n)`-invariance of `sphericalAvgOp`. -/
theorem sphericalAvgOp_comp_linearIsometryEquiv {m : ℕ} (r : ℝ) (f : Euc[m + 1] → ℝ)
    (U : Euc[m + 1] ≃ₗᵢ[ℝ] Euc[m + 1]) {u : Euc[m + 1]} (hu : ‖u‖ = 1) :
    sphericalAvgOp (m + 1) r (f ∘ U) u = sphericalAvgOp (m + 1) r f (U u) := by
  have hU0 : ((householderEquiv u).trans U) (EuclideanSpace.single 0 1) = U u :=
    congrArg U (householderMap_e0 hu)
  rw [sphericalAvgOp_eq_integral_of_map_e0 r f
    ((householderEquiv u).trans U) hU0, sphericalAvgOp]
  exact integral_congr_ae (ae_of_all _ fun y => by
    change f (U (r • u + √(1 - r ^ 2) • householderMap u (embedTail y))) =
      f (r • U u + √(1 - r ^ 2) • U (householderMap u (embedTail y)))
    rw [map_add, map_smul, map_smul])

/-- Sign-reflection identity `A_{-r} f u = A_r (fun v => f (-v)) u`. -/
theorem sphericalAvgOp_neg_param {m : ℕ} (r : ℝ) (f : Euc[m + 1] → ℝ) (u : Euc[m + 1]) :
    sphericalAvgOp (m + 1) (-r) f u = sphericalAvgOp (m + 1) r (fun v => f (-v)) u := by
  simp only [sphericalAvgOp, sphericalAvgMap, neg_sq]
  rw [← (measurePreserving_neg_sphereMeasure m).integral_comp'
    (fun y : Euc[m] => f (-(r • u + √(1 - r ^ 2) • householderMap u (embedTail y))))]
  refine integral_congr_ae (ae_of_all _ fun y => congrArg f ?_)
  have hneg : householderMap u (embedTail (-y)) = -householderMap u (embedTail y) := by
    simpa [householderEquiv] using map_neg (householderEquiv u) (embedTail y)
  change (-r) • u + √(1 - r ^ 2) • householderMap u (embedTail y) =
    -(r • u + √(1 - r ^ 2) • householderMap u (embedTail (-y)))
  rw [hneg, smul_neg, neg_add, neg_smul, neg_neg]

/-- Sign-dependent antipodal reflection `f^{[r]}` ([GuruswamiLi2026, Section 2.3, p. 7]). -/
noncomputable def antipodalFlip {n : ℕ} (r : ℝ) (f : Euc[n] → ℝ) : Euc[n] → ℝ :=
  if 0 ≤ r then f else fun u => f (-u)

/-- `antipodalFlip r f = f` when `0 ≤ r`. -/
@[simp, scoped grind =]
theorem antipodalFlip_of_nonneg {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (f : Euc[n] → ℝ) :
    antipodalFlip r f = f := by simp [antipodalFlip, hr]

/-- `antipodalFlip r f u = f (-u)` when `r < 0`. -/
@[simp, scoped grind =]
theorem antipodalFlip_of_neg {n : ℕ} {r : ℝ} (hr : r < 0) (f : Euc[n] → ℝ) (u : Euc[n]) :
    antipodalFlip r f u = f (-u) := by simp [antipodalFlip, not_le.mpr hr]

/-- `antipodalFlip` preserves pointwise nonnegativity. -/
theorem antipodalFlip_nonneg {n : ℕ} (r : ℝ) {f : Euc[n] → ℝ} (hf : ∀ u, 0 ≤ f u) (u : Euc[n]) :
    0 ≤ antipodalFlip r f u := by
  unfold antipodalFlip
  split_ifs
  exacts [hf u, hf (-u)]

/-- `antipodalFlip` preserves measurability. -/
theorem measurable_antipodalFlip {n : ℕ} (r : ℝ) {f : Euc[n] → ℝ} (hf : Measurable f) :
    Measurable (antipodalFlip r f) := by
  unfold antipodalFlip
  split_ifs
  exacts [hf, hf.comp measurable_neg]

/-- `antipodalFlip` preserves `L^p` means on `sphereMeasure n`. -/
theorem lpMean_antipodalFlip {n : ℕ} (r p : ℝ) (f : Euc[n] → ℝ) :
    lpMean (sphereMeasure n) p (antipodalFlip r f) = lpMean (sphereMeasure n) p f := by
  by_cases hr : 0 ≤ r
  · simp [hr]
  · by_cases hp : p = 0
    · simpa [hp, lpMean_zero, antipodalFlip, hr] using congrArg Real.exp
        ((measurePreserving_neg_sphereMeasure n).integral_comp' (fun u : Euc[n] => Real.log (f u)))
    · simpa [lpMean_of_ne_zero _ hp, antipodalFlip, hr] using congrArg (· ^ p⁻¹)
        ((measurePreserving_neg_sphereMeasure n).integral_comp' (fun u : Euc[n] => |f u| ^ p))

/-- `antipodalFlip` preserves `MemLp f 2 (sphereMeasure n)`. -/
theorem memLp_antipodalFlip {n : ℕ} (r : ℝ) {f : Euc[n] → ℝ}
    (hf : MemLp f 2 (sphereMeasure n)) : MemLp (antipodalFlip r f) 2 (sphereMeasure n) := by
  unfold antipodalFlip
  split_ifs
  exacts [hf, hf.comp_measurePreserving (measurePreserving_neg_sphereMeasure n)]

/-- Reduction of `sphericalAvgOp` to nonnegative correlation `|r|` via `antipodalFlip`. -/
theorem sphericalAvgOp_eq_abs_antipodalFlip {m : ℕ} (r : ℝ) (f : Euc[m + 1] → ℝ) (u : Euc[m + 1]) :
    sphericalAvgOp (m + 1) r f u = sphericalAvgOp (m + 1) |r| (antipodalFlip r f) u := by
  by_cases hr : 0 ≤ r
  · simp [abs_of_nonneg hr, hr]
  · rw [abs_of_neg (not_le.mp hr), sphericalAvgOp_neg_param]
    simp [antipodalFlip, hr]

/-! ### Gaussian-projected spherical operator and exact reverse hypercontractivity -/

/-- The **Gaussian-projected spherical Markov operator** `S_r` on `S^{n - 1}`:
`S_r f (u) = E_{R, G}[f (normalizeVec ((r * R) • u + √(1 - r²) • G))]`. -/
noncomputable def gaussianSphericalOp (n : ℕ) (r : ℝ) (f : Euc[n] → ℝ) (u : Euc[n]) : ℝ :=
  ∫ p : Euc[n] × Euc[n],
    f (normalizeVec ((r * ‖p.1‖) • u + √(1 - r ^ 2) • p.2)) ∂((γE[n]).prod (γE[n]))

/-- Unfolding `gaussianSphericalOp n r f u` as a Gaussian product integral. -/
theorem gaussianSphericalOp_apply (n : ℕ) (r : ℝ) (f : Euc[n] → ℝ) (u : Euc[n]) :
    gaussianSphericalOp n r f u =
      ∫ p : Euc[n] × Euc[n],
        f (normalizeVec ((r * ‖p.1‖) • u + √(1 - r ^ 2) • p.2)) ∂((γE[n]).prod (γE[n])) := by rfl

/-- `gaussianSphericalOp` fixes constant functions. -/
@[simp]
theorem gaussianSphericalOp_const (n : ℕ) (r c : ℝ) (u : Euc[n]) :
    gaussianSphericalOp n r (fun _ => c) u = c := by simp [gaussianSphericalOp]

/-- `gaussianSphericalOp` preserves pointwise nonnegativity. -/
theorem gaussianSphericalOp_nonneg {n : ℕ} (r : ℝ) {f : Euc[n] → ℝ} (hf : ∀ x, 0 ≤ f x)
    (u : Euc[n]) : 0 ≤ gaussianSphericalOp n r f u := integral_nonneg fun _ => hf _

/-- `gaussianSphericalOp` commutes with scalar multiplication. -/
theorem gaussianSphericalOp_const_mul (n : ℕ) (r c : ℝ) (f : Euc[n] → ℝ) (u : Euc[n]) :
    gaussianSphericalOp n r (fun x => c * f x) u = c * gaussianSphericalOp n r f u :=
  integral_const_mul c _

/-- `gaussianSphericalOp` is measurable on measurable functions. -/
theorem measurable_gaussianSphericalOp {n : ℕ} (r : ℝ) {f : Euc[n] → ℝ} (hf : Measurable f) :
    Measurable (gaussianSphericalOp n r f) := by
  have hcont : Continuous fun q : Euc[n] × (Euc[n] × Euc[n]) =>
      (r * ‖q.2.1‖) • q.1 + √(1 - r ^ 2) • q.2.2 :=
    ((continuous_const.mul (continuous_norm.comp (continuous_fst.comp continuous_snd))).smul
      continuous_fst).add ((continuous_snd.comp continuous_snd).const_smul √(1 - r ^ 2))
  exact ((hf.comp ((measurable_normalizeVec n).comp hcont.measurable)).stronglyMeasurable
    |>.integral_prod_right' (ν := (γE[n]).prod (γE[n]))).measurable

/-- `O(n)`-invariance of `gaussianSphericalOp`. -/
theorem gaussianSphericalOp_comp_linearIsometryEquiv {n : ℕ} (r : ℝ) (f : Euc[n] → ℝ)
    (U : Euc[n] ≃ₗᵢ[ℝ] Euc[n]) (u : Euc[n]) :
    gaussianSphericalOp n r (f ∘ U) u = gaussianSphericalOp n r f (U u) := by
  have hmp : MeasurePreserving
      ((MeasurableEquiv.refl Euc[n]).prodCongr U.toHomeomorph.toMeasurableEquiv)
      ((γE[n]).prod (γE[n])) ((γE[n]).prod (γE[n])) :=
    (MeasurePreserving.id (γE[n])).prod ⟨U.continuous.measurable, stdGaussian_map U⟩
  rw [gaussianSphericalOp, gaussianSphericalOp, ← hmp.integral_comp'
    (fun p : Euc[n] × Euc[n] => f (normalizeVec ((r * ‖p.1‖) • U u + √(1 - r ^ 2) • p.2)))]
  refine integral_congr_ae (ae_of_all _ fun p => congrArg f ?_)
  have hnorm : ‖(r * ‖p.1‖) • U u + √(1 - r ^ 2) • U p.2‖ =
      ‖(r * ‖p.1‖) • u + √(1 - r ^ 2) • p.2‖ := by
    rw [← map_smul, ← map_smul, ← map_add, U.norm_map]
  change U (normalizeVec ((r * ‖p.1‖) • u + √(1 - r ^ 2) • p.2)) =
    normalizeVec ((r * ‖p.1‖) • U u + √(1 - r ^ 2) • U p.2)
  simp only [normalizeVec, hnorm, map_add, map_smul]

/-- The Gaussian-projected spherical transport preserves `sphereMeasure n` (`1 ≤ n`, `|r| ≤ 1`). -/
theorem measurePreserving_gaussianSphericalMap {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : |r| ≤ 1) :
    MeasurePreserving
      (fun ⟨u, x, g⟩ => normalizeVec ((r * ‖x‖) • u + √(1 - r ^ 2) • g))
      ((sphereMeasure n).prod ((γE[n]).prod (γE[n]))) (sphereMeasure n) := by
  have hnorm : MeasurePreserving (normalizeVec : Euc[n] → Euc[n]) (γE[n]) (sphereMeasure n) :=
    ⟨measurable_normalizeVec n, (sphereMeasure_eq_map_normalizeVec n).symm⟩
  convert (hnorm.comp (measurePreserving_gaussianNoise_stdGaussian n hr)).comp
    (measurePreserving_polar_pair hn) using 1
  funext ⟨_, _, _⟩
  simp [Function.comp_def, mul_smul]

/-- Exact bilinear identity linking `gaussianSphericalOp` on `S^{n - 1}` to `gaussianNoiseOp`. -/
theorem integral_mul_gaussianSphericalOp_eq_gaussianNoiseOp {n : ℕ} (hn : 1 ≤ n) {r : ℝ}
    (hr : |r| ≤ 1) {f g : Euc[n] → ℝ} (hf : MemLp f 2 (sphereMeasure n))
    (hg : MemLp g 2 (sphereMeasure n)) :
    ∫ u, f u * gaussianSphericalOp n r g u ∂sphereMeasure n =
      ∫ z : Fin n → ℝ, f (normalizeVec (WithLp.toLp 2 z)) *
        gaussianNoiseOp r (fun y => g (normalizeVec (WithLp.toLp 2 y))) z ∂γ[Fin n] := by
  have hfG := hf.comp_measurePreserving (measurePreserving_radial_lift n)
  have hgG := hg.comp_measurePreserving (measurePreserving_radial_lift n)
  have hcorr : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      f (normalizeVec (WithLp.toLp 2 p.1)) * g (normalizeVec (WithLp.toLp 2 p.2)))
      (correlatedGaussianPi (Fin n) r) :=
    (hfG.comp_measurePreserving
      (measurePreserving_fst_correlatedGaussianPi (Fin n) r)).integrable_mul
      (hgG.comp_measurePreserving (measurePreserving_snd_correlatedGaussianPi (Fin n) hr))
  have hΨ : MeasurePreserving
      (fun q : Euc[n] × (Euc[n] × Euc[n]) =>
        ((‖q.2.1‖ • q.1).ofLp, fun i => r * (‖q.2.1‖ • q.1) i + √(1 - r ^ 2) * q.2.2 i))
      ((sphereMeasure n).prod ((γE[n]).prod (γE[n]))) (correlatedGaussianPi (Fin n) r) :=
    (MeasurePreserving.comp ⟨by fun_prop, (correlatedGaussianPi_eq_map (Fin n) r).symm⟩
      ((measurePreserving_ofLp_stdGaussian n).prod (measurePreserving_ofLp_stdGaussian n))).comp
        (measurePreserving_polar_pair hn)
  have hae : (fun q : Euc[n] × (Euc[n] × Euc[n]) =>
        f q.1 * g (normalizeVec ((r * ‖q.2.1‖) • q.1 + √(1 - r ^ 2) • q.2.2)))
        =ᵐ[(sphereMeasure n).prod ((γE[n]).prod (γE[n]))]
      fun q => f (normalizeVec (WithLp.toLp 2 (‖q.2.1‖ • q.1).ofLp)) *
        g (normalizeVec (WithLp.toLp 2 fun i => r * (‖q.2.1‖ • q.1) i + √(1 - r ^ 2) * q.2.2 i)) :=
    (((MeasureTheory.measurePreserving_fst (μ := sphereMeasure n)
        (ν := (γE[n]).prod (γE[n]))).quasiMeasurePreserving.ae
          (ae_norm_eq_one_sphereMeasure hn)).and
      (((MeasureTheory.measurePreserving_fst (μ := γE[n]) (ν := γE[n])).comp
        (MeasureTheory.measurePreserving_snd (μ := sphereMeasure n)
          (ν := (γE[n]).prod (γE[n])))).quasiMeasurePreserving.ae
            (ae_ne_zero_stdGaussian hn))).mono fun q ⟨hu, hx⟩ => by
      dsimp only [Function.comp_apply] at hx ⊢
      rw [WithLp.toLp_ofLp, show normalizeVec (‖q.2.1‖ • q.1) = q.1 by
          rw [normalizeVec, norm_smul, Real.norm_of_nonneg (norm_nonneg _), hu, mul_one,
            smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul],
        show (r * ‖q.2.1‖) • q.1 + √(1 - r ^ 2) • q.2.2 =
            WithLp.toLp 2 fun i => r * (‖q.2.1‖ • q.1) i + √(1 - r ^ 2) * q.2.2 i from
          PiLp.ext fun _ => by simp [mul_assoc]]
  have hint := (hΨ.integrable_comp_of_integrable hcorr).congr hae.symm
  have hmap := integral_map hΨ.aemeasurable (f := fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      f (normalizeVec (WithLp.toLp 2 p.1)) * g (normalizeVec (WithLp.toLp 2 p.2)))
    (hΨ.map_eq.symm ▸ hcorr.aestronglyMeasurable)
  rw [hΨ.map_eq] at hmap
  have hnoise := integral_mul_gaussianNoiseOp hr hfG hgG
  dsimp only [Function.comp_def] at hnoise
  rw [show (∫ u, f u * gaussianSphericalOp n r g u ∂sphereMeasure n) =
        ∫ q : Euc[n] × (Euc[n] × Euc[n]),
          f q.1 * g (normalizeVec ((r * ‖q.2.1‖) • q.1 + √(1 - r ^ 2) • q.2.2))
          ∂((sphereMeasure n).prod ((γE[n]).prod (γE[n]))) by
        rw [integral_prod _ hint]
        exact integral_congr_ae (ae_of_all _ fun u => (integral_const_mul (f u) _).symm),
    integral_congr_ae hae, ← hmap, hnoise]

/-- Mass conservation of `gaussianSphericalOp`. -/
theorem integral_gaussianSphericalOp {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : |r| ≤ 1)
    {f : Euc[n] → ℝ} (hf : Integrable f (sphereMeasure n)) :
    ∫ u, gaussianSphericalOp n r f u ∂sphereMeasure n = ∫ u, f u ∂sphereMeasure n :=
  integral_kernel_eq (measurePreserving_gaussianSphericalMap hn hr) hf

/-- Self-adjointness of `gaussianSphericalOp`. -/
theorem integral_mul_gaussianSphericalOp_comm {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : |r| ≤ 1)
    {f g : Euc[n] → ℝ} (hf : MemLp f 2 (sphereMeasure n)) (hg : MemLp g 2 (sphereMeasure n)) :
    ∫ u, f u * gaussianSphericalOp n r g u ∂sphereMeasure n =
      ∫ u, gaussianSphericalOp n r f u * g u ∂sphereMeasure n := by
  simp only [mul_comm (gaussianSphericalOp n r f _)]
  rw [integral_mul_gaussianSphericalOp_eq_gaussianNoiseOp hn hr hf hg,
    integral_mul_gaussianSphericalOp_eq_gaussianNoiseOp hn hr hg hf]
  convert integral_mul_gaussianNoiseOp_comm hr
    (hf.comp_measurePreserving (measurePreserving_radial_lift n))
    (hg.comp_measurePreserving (measurePreserving_radial_lift n)) using 1
  · rfl
  · exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

/-- `L^p` contraction of `gaussianSphericalOp` for `1 ≤ p` and `|r| ≤ 1`. -/
theorem lpMean_gaussianSphericalOp_le {n : ℕ} (hn : 1 ≤ n) {r p : ℝ} (hr : |r| ≤ 1) (hp : 1 ≤ p)
    {f : Euc[n] → ℝ} (hfm : Measurable f)
    (hfp : Integrable (fun u => |f u| ^ p) (sphereMeasure n)) :
    lpMean (sphereMeasure n) p (gaussianSphericalOp n r f) ≤ lpMean (sphereMeasure n) p f :=
  (lpMean_kernel_le (measurePreserving_gaussianSphericalMap hn hr) hp hfm hfp).2

/-- `gaussianSphericalOp` maps `L²(σ_n)` into `L²(σ_n)` with `‖S_r f‖₂ ≤ ‖f‖₂`. -/
theorem memLp_two_gaussianSphericalOp {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : |r| ≤ 1)
    {f : Euc[n] → ℝ} (hf : MemLp f 2 (sphereMeasure n)) :
    MemLp (gaussianSphericalOp n r f) 2 (sphereMeasure n) ∧
      lpMean (sphereMeasure n) 2 (gaussianSphericalOp n r f) ≤ lpMean (sphereMeasure n) 2 f :=
  memLp_two_kernel_le (measurePreserving_gaussianSphericalMap hn hr) hf

/-- **Exact, dimension-free two-function reverse hypercontractivity of `gaussianSphericalOp`**:
`‖f‖_{1 + a} ‖g‖_{1 + b} ≤ ∫ u, f u * S_r g u ∂σ_n` for all `n ≥ 1`, `-1 < a, b ≤ 0`,
`|r| ≤ √(a * b)`. -/
theorem gaussianSphericalOp_two_function_reverseHC {n : ℕ} (hn : 1 ≤ n) {a b r : ℝ}
    (ha : -1 < a) (ha0 : a ≤ 0) (hb : -1 < b) (hb0 : b ≤ 0) (hr : |r| ≤ √(a * b))
    {f g : Euc[n] → ℝ} (hfm : Measurable f) (hgm : Measurable g) (hf : ∀ u, 0 ≤ f u)
    (hg : ∀ u, 0 ≤ g u) (hf2 : MemLp f 2 (sphereMeasure n)) (hg2 : MemLp g 2 (sphereMeasure n)) :
    lpMean (sphereMeasure n) (1 + a) f * lpMean (sphereMeasure n) (1 + b) g ≤
      ∫ u, f u * gaussianSphericalOp n r g u ∂sphereMeasure n := by
  have hr1 : |r| ≤ 1 := hr.trans (Real.sqrt_le_one.mpr (by nlinarith))
  rw [integral_mul_gaussianSphericalOp_eq_gaussianNoiseOp hn hr1 hf2 hg2,
    ← lpMean_comp_measurePreserving (measurePreserving_radial_lift n) (1 + a) hfm,
    ← lpMean_comp_measurePreserving (measurePreserving_radial_lift n) (1 + b) hgm]
  exact gaussian_two_function_reverseHC ha ha0 hb hb0 hr
    (hfm.comp (measurePreserving_radial_lift n).measurable)
    (hgm.comp (measurePreserving_radial_lift n).measurable)
    (fun _ => hf _) (fun _ => hg _)
    (hf2.comp_measurePreserving (measurePreserving_radial_lift n))
    (hg2.comp_measurePreserving (measurePreserving_radial_lift n))

/-- Equal-exponent two-function RHC of `gaussianSphericalOp` with `antipodalFlip`:
for all `n ≥ 1`, `0 < p ≤ 1 - |r|`, `‖f‖_p ‖g‖_p ≤ ⟨f, S_{|r|} g^{[r]}⟩`. -/
theorem gaussianSphericalOp_two_function_reverseHC_antipodal {n : ℕ} (hn : 1 ≤ n) {r p : ℝ}
    (hp0 : 0 < p) (hpr : p ≤ 1 - |r|) {f g : Euc[n] → ℝ} (hfm : Measurable f) (hgm : Measurable g)
    (hf : ∀ u, 0 ≤ f u) (hg : ∀ u, 0 ≤ g u) (hf2 : MemLp f 2 (sphereMeasure n))
    (hg2 : MemLp g 2 (sphereMeasure n)) :
    lpMean (sphereMeasure n) p f * lpMean (sphereMeasure n) p g ≤
      ∫ u, f u * gaussianSphericalOp n |r| (antipodalFlip r g) u ∂sphereMeasure n := by
  have h1 := gaussianSphericalOp_two_function_reverseHC hn (a := p - 1) (b := p - 1) (r := |r|)
    (by linarith) (by linarith [abs_nonneg r]) (by linarith) (by linarith [abs_nonneg r])
    (by
      rw [abs_abs, show (p - 1) * (p - 1) = (1 - p) ^ 2 by ring,
        Real.sqrt_sq (by linarith [abs_nonneg r])]
      linarith)
    hfm (measurable_antipodalFlip r hgm) hf (antipodalFlip_nonneg r hg) hf2
    (memLp_antipodalFlip r hg2)
  rwa [show 1 + (p - 1) = p by ring, lpMean_antipodalFlip] at h1

private theorem integrable_abs_rpow_of_bounds {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {q c M : ℝ} (hc : 0 ≤ c) (hcp : q < 0 → 0 < c) {u : α → ℝ}
    (hum : Measurable u) (hu : ∀ x, c ≤ u x ∧ u x ≤ M) : Integrable (fun x => |u x| ^ q) μ :=
  Integrable.of_bound ((continuous_abs.measurable.comp hum).pow_const q).aestronglyMeasurable
    (max (M ^ q) (c ^ q)) (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q),
        abs_of_nonneg (hc.trans (hu x).1)]
      exact (lt_or_ge q 0).elim
        (fun h => (Real.rpow_le_rpow_of_nonpos (hcp h) (hu x).1 h.le).trans (le_max_right _ _))
        fun h => (Real.rpow_le_rpow (hc.trans (hu x).1) (hu x).2 h).trans (le_max_left _ _))

private theorem integral_bounds_of_bounds {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {c M : ℝ} (hc : 0 ≤ c) {u : α → ℝ} (hum : Measurable u)
    (hu : ∀ x, c ≤ u x ∧ u x ≤ M) : c ≤ ∫ x, u x ∂μ ∧ ∫ x, u x ∂μ ≤ M := by
  have hi : Integrable u μ := Integrable.of_bound hum.aestronglyMeasurable M
    (ae_of_all _ fun _ => (Real.norm_of_nonneg (hc.trans (hu _).1)).trans_le (hu _).2)
  exact ⟨by simpa [integral_const] using integral_mono (integrable_const c) hi fun _ => (hu _).1,
    by simpa [integral_const] using integral_mono hi (integrable_const M) fun _ => (hu _).2⟩

/-- Product-measure Jensen inequality for `lpMean` with `q < 1`, `q ≠ 0`. -/
theorem lpMean_prod_le_lpMean_integral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {q c M : ℝ} (hq1 : q < 1) (hq0 : q ≠ 0) (hc : 0 ≤ c) (hcp : q < 0 → 0 < c)
    {u : α × β → ℝ} (hum : Measurable u) (hu : ∀ p, c ≤ u p ∧ u p ≤ M) :
    lpMean (μ.prod ν) q u ≤ lpMean μ q (fun x => ∫ y, u (x, y) ∂ν) := by
  have hcomp_q := integrable_abs_rpow_of_bounds (μ := μ.prod ν) (q := q) hc hcp hum hu
  have hm (x : α) : Measurable fun y : β => u (x, y) :=
    hum.comp (measurable_const.prodMk measurable_id)
  have hI_b (x : α) := integral_bounds_of_bounds (μ := ν) hc (hm x) fun _ => hu _
  have hI_q := integrable_abs_rpow_of_bounds (μ := μ) (q := q) hc hcp
    (hum.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable hI_b
  have hq_nu (x : α) : Integrable (fun y => u (x, y) ^ q) ν := by
    simpa only [abs_of_nonneg (hc.trans (hu _).1)] using
      integrable_abs_rpow_of_bounds (μ := ν) (q := q) hc hcp (hm x) fun _ => hu _
  have hj (x : α) : lpMean ν q (fun y => u (x, y)) ≤ ∫ y, u (x, y) ∂ν := by
    have hi1 : Integrable (fun y => u (x, y) ^ (1 : ℝ)) ν := by
      simpa only [abs_of_nonneg (hc.trans (hu _).1)] using
        integrable_abs_rpow_of_bounds (μ := ν) (q := 1) hc (fun h => absurd h (by norm_num))
          (hm x) fun _ => hu _
    rcases lt_or_gt_of_ne hq0 with hqn | hqp
    · simpa only [lpMean_one, abs_of_pos ((hcp hqn).trans_le (hu _).1)] using
        lpMean_le_lpMean_of_le ν hq1.le (fun _ => (hcp hqn).trans_le (hu _).1)
          (fun h => h.elim (fun h0 => absurd h0 hqn.ne) (fun h1 => absurd h1 one_ne_zero))
          (fun _ => hq_nu x) fun _ => hi1
    · simpa only [lpMean_one, abs_of_nonneg (hc.trans (hu _).1)] using
        lpMean_le_lpMean_of_pos_le ν hqp hq1.le (fun _ => hc.trans (hu _).1) hi1
  rw [lpMean_of_ne_zero _ hq0, lpMean_of_ne_zero _ hq0, integral_prod _ hcomp_q]
  rcases lt_or_gt_of_ne hq0 with hqn | hqp
  · have hcpos := hcp hqn
    obtain ⟨x₀, _⟩ := nonempty_of_measure_ne_zero (μ := μ) (s := Set.univ) (by simp)
    have hpos : 0 < ∫ x, |∫ y, u (x, y) ∂ν| ^ q ∂μ :=
      (Real.rpow_pos_of_pos (hcpos.trans_le ((hI_b x₀).1.trans (hI_b x₀).2)) q).trans_le <| by
        simpa [integral_const] using integral_mono (integrable_const (M ^ q)) hI_q fun x => by
          rw [abs_of_pos (hcpos.trans_le (hI_b x).1)]
          exact Real.rpow_le_rpow_of_nonpos (hcpos.trans_le (hI_b x).1) (hI_b x).2 hqn.le
    exact Real.rpow_le_rpow_of_nonpos hpos
      (integral_mono hI_q hcomp_q.integral_prod_left fun x => by
      have hr := Real.rpow_le_rpow_of_nonpos (lpMean_pos_of_pos _ q
        (fun _ => hcpos.trans_le (hu _).1) (fun h => absurd h hqn.ne) fun _ => hq_nu x)
        (hj x) hqn.le
      rw [abs_of_pos (hcpos.trans_le (hI_b x).1)]
      rwa [lpMean_rpow _ hqn.ne] at hr) (inv_nonpos.mpr hqn.le)
  · exact Real.rpow_le_rpow (integral_nonneg fun _ => integral_nonneg fun _ =>
      Real.rpow_nonneg (abs_nonneg _) q)
      (integral_mono hcomp_q.integral_prod_left hI_q fun x => by
        have hr := Real.rpow_le_rpow (lpMean_nonneg _ _ _) (hj x) hqp.le
        rw [abs_of_nonneg (hc.trans (hI_b x).1)]
        rwa [lpMean_rpow _ hqp.ne'] at hr) (inv_nonneg.mpr hqp.le)

/-- **Exact, dimension-free one-function reverse hypercontractivity of `gaussianSphericalOp`**:
`‖f‖_p ≤ ‖S_r f‖_q` for all `n ≥ 1`, `q < p ≤ 1` (`p, q ≠ 0`), `|r| ≤ √((1 - p) / (1 - q))`. -/
theorem gaussianSphericalOp_one_function_reverseHC {n : ℕ} (hn : 1 ≤ n) {p q r c M : ℝ}
    (hp1 : p ≤ 1) (hp0 : p ≠ 0) (hqp : q < p) (hq0 : q ≠ 0)
    (hr : |r| ≤ √((1 - p) / (1 - q))) (hc : 0 ≤ c) (hcp : q < 0 → 0 < c)
    {f : Euc[n] → ℝ} (hfm : Measurable f) (hf : ∀ u, c ≤ f u ∧ f u ≤ M) :
    lpMean (sphereMeasure n) p f ≤ lpMean (sphereMeasure n) q (gaussianSphericalOp n r f) := by
  have hG := gaussian_one_function_reverseHC hp1 hp0 hqp hq0 hr hc hcp
    (hfm.comp (measurePreserving_radial_lift n).measurable) fun _ => hf _
  rw [show lpMean γ[Fin n] p (f ∘ fun z => normalizeVec (WithLp.toLp 2 z)) =
      lpMean (sphereMeasure n) p f from
    lpMean_comp_measurePreserving (measurePreserving_radial_lift n) p hfm] at hG
  refine hG.trans ?_
  let Uf (x : Euc[n]) : ℝ := ∫ w : Euc[n], f (normalizeVec (r • x + √(1 - r ^ 2) • w)) ∂γE[n]
  have hmap : Measurable fun p : Euc[n] × Euc[n] =>
      normalizeVec (r • p.1 + √(1 - r ^ 2) • p.2) := (measurable_normalizeVec n).comp (by fun_prop)
  have hUf_m : Measurable Uf :=
    ((hfm.comp hmap).stronglyMeasurable.integral_prod_right' (ν := γE[n])).measurable
  have htoLp := measurePreserving_toLp_pi_gaussianReal (Fin n)
  have hUf_eq : gaussianNoiseOp r (f ∘ fun z => normalizeVec (WithLp.toLp 2 z)) =
      fun z => Uf (WithLp.toLp 2 z) := funext fun z => by
    dsimp only [Uf]
    rw [gaussianNoiseOp, ← htoLp.map_eq, integral_map htoLp.aemeasurable
      (f := fun w : Euc[n] => f (normalizeVec (r • WithLp.toLp 2 z + √(1 - r ^ 2) • w)))
      (hfm.comp ((measurable_normalizeVec n).comp (by fun_prop))).aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun _ =>
      congrArg (f ∘ normalizeVec) (PiLp.ext fun _ => by simp))
  have hUf_b (x : Euc[n]) := integral_bounds_of_bounds (μ := γE[n]) hc
    ((hfm.comp hmap).comp ((measurable_const (a := x)).prodMk measurable_id)) fun _ => hf _
  have hS_eq : gaussianSphericalOp n r f = fun u => ∫ x : Euc[n], Uf (‖x‖ • u) ∂γE[n] :=
    funext fun u => by
      have hi : Integrable (fun p : Euc[n] × Euc[n] =>
          f (normalizeVec ((r * ‖p.1‖) • u + √(1 - r ^ 2) • p.2))) ((γE[n]).prod (γE[n])) :=
        Integrable.of_bound
          (hfm.comp ((measurable_normalizeVec n).comp (by fun_prop))).aestronglyMeasurable M
          (ae_of_all _ fun _ => (Real.norm_of_nonneg (hc.trans (hf _).1)).trans_le (hf _).2)
      rw [gaussianSphericalOp, integral_prod _ hi]
      exact integral_congr_ae (ae_of_all _ fun _ => by simp [Uf, smul_smul])
  rw [hUf_eq, hS_eq, lpMean_comp_measurePreserving htoLp q hUf_m,
    ← lpMean_comp_measurePreserving (measurePreserving_norm_smul_sphereMeasure hn) q hUf_m]
  exact lpMean_prod_le_lpMean_integral (hqp.trans_le hp1) hq0 hc hcp
    (hUf_m.comp (by fun_prop)) fun _ => hUf_b _

/-! ### Normalized spherical Gegenbauer eigenvalues -/

/-- Normalized spherical Gegenbauer eigenvalue `G_{k, n}(r)` of `sphericalAvgOp n r` on degree-`k`
spherical harmonics ([GuruswamiLi2025, Lemma 2.1, p. 5]). -/
noncomputable def sphericalGegenbauer (n k : ℕ) (r : ℝ) : ℝ :=
  ∑ a ∈ Finset.range (k / 2 + 1),
    (-1 : ℝ) ^ a * (Nat.choose k (2 * a) : ℝ) * r ^ (k - 2 * a) * (1 - r ^ 2) ^ a *
      sphereCoordEvenMoment (n - 1) a

/-- Unfolding `sphericalGegenbauer n k r` as its explicit finite sum. -/
theorem sphericalGegenbauer_eq_sum (n k : ℕ) (r : ℝ) :
    sphericalGegenbauer n k r =
      ∑ a ∈ Finset.range (k / 2 + 1),
        (-1 : ℝ) ^ a * (Nat.choose k (2 * a) : ℝ) * r ^ (k - 2 * a) * (1 - r ^ 2) ^ a *
          sphereCoordEvenMoment (n - 1) a := by rfl

/-- `r ↦ sphericalGegenbauer n k r` is continuous. -/
theorem continuous_sphericalGegenbauer (n k : ℕ) : Continuous (sphericalGegenbauer n k) := by
  unfold sphericalGegenbauer
  fun_prop

/-- Base value `G_{0, n}(r) = 1`. -/
@[simp, scoped grind =]
theorem sphericalGegenbauer_zero (n : ℕ) (r : ℝ) : sphericalGegenbauer n 0 r = 1 := by
  simp [sphericalGegenbauer]

/-- Linear value `G_{1, n}(r) = r`. -/
@[simp, scoped grind =]
theorem sphericalGegenbauer_one (n : ℕ) (r : ℝ) : sphericalGegenbauer n 1 r = r := by
  simp [sphericalGegenbauer]

/-- Normalization at `r = 1`: `G_{k, n}(1) = 1`. -/
@[simp, scoped grind =]
theorem sphericalGegenbauer_eval_one (n k : ℕ) : sphericalGegenbauer n k 1 = 1 := by
  rw [sphericalGegenbauer, Finset.sum_eq_single 0]
  · simp
  · exact fun _ _ ha => by simp [zero_pow ha]
  · simp

/-- Parity under negation: `G_{k, n}(-r) = (-1)^k G_{k, n}(r)`. -/
@[simp, scoped grind =]
theorem sphericalGegenbauer_neg (n k : ℕ) (r : ℝ) :
    sphericalGegenbauer n k (-r) = (-1 : ℝ) ^ k * sphericalGegenbauer n k r := by
  rw [sphericalGegenbauer, sphericalGegenbauer, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have h2a : 2 * a ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp ha) |> fun h => by omega
  have hsign : (-r) ^ (k - 2 * a) = (-1 : ℝ) ^ k * r ^ (k - 2 * a) := by
    rw [neg_eq_neg_one_mul, mul_pow, show (-1 : ℝ) ^ (k - 2 * a) = (-1 : ℝ) ^ k by
      rw [show k = (k - 2 * a) + 2 * a by omega, pow_add, pow_mul]
      norm_num]
  rw [neg_sq, hsign]
  ring

private theorem integrable_coord_pow_sphereMeasure {m : ℕ} (hm : 1 ≤ m) (i : Fin m) (j : ℕ) :
    Integrable (fun x : Euc[m] => x i ^ j) (sphereMeasure m) :=
  Integrable.of_bound (by fun_prop) 1 ((ae_norm_eq_one_sphereMeasure hm).mono fun x hx => by
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x i).trans_eq hx))

/-- Collapsing a sum over `Finset.range (k + 1)` to its even indices when odd terms vanish. -/
theorem sum_range_eq_sum_even {M : Type*} [AddCommMonoid M] (k : ℕ) (f : ℕ → M)
    (hodd : ∀ j ≤ k, Odd j → f j = 0) :
    ∑ j ∈ Finset.range (k + 1), f j = ∑ a ∈ Finset.range (k / 2 + 1), f (2 * a) := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (k + 1)) Even,
    Finset.sum_eq_zero (s := (Finset.range (k + 1)).filter (fun n => ¬Even n)) fun j hj =>
      hodd j (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1))
        (Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hj).2), add_zero]
  refine (Finset.sum_nbij (fun a => 2 * a)
    (fun a ha => Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.mul_comm 2 a ▸
        Nat.mul_le_of_le_div 2 a k (Nat.le_of_lt_succ (Finset.mem_range.mp ha)))),
        even_two_mul a⟩)
    (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left two_pos h)
    (fun j hj => by
      rcases Finset.mem_filter.mp hj with ⟨hjr, ⟨a, rfl⟩⟩
      exact ⟨a, Finset.mem_range.mpr (Nat.lt_succ_of_le (by
        have := Finset.mem_range.mp hjr
        omega)), two_mul a⟩)
    fun _ _ => rfl).symm

/-- Squared norm identity `‖(a : ℂ) + i b‖² = a² + b²` for real `a, b`. -/
theorem sq_norm_add_I_mul_real (a b : ℝ) :
    ‖(a : ℂ) + Complex.I * (b : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [sq]

/-- **Complex integral representation of `G_{k, m + 1}(r)`** ([GuruswamiLi2025, Lemma 2.1, p. 5]):
`(G_{k, m + 1}(r) : ℂ) = ∫ x, (r + i √(1 - r²) x₀)^k ∂sphereMeasure m` for `1 ≤ m`, `|r| ≤ 1`. -/
theorem sphericalGegenbauer_eq_integral_complex {m : ℕ} (hm : 1 ≤ m) (k : ℕ) {r : ℝ}
    (hr : |r| ≤ 1) :
    (sphericalGegenbauer (m + 1) k r : ℂ) =
      ∫ x : Euc[m], ((r : ℂ) + Complex.I * (√(1 - r ^ 2) * x ⟨0, hm⟩ : ℝ)) ^ k
        ∂sphereMeasure m := by
  have h1r : 0 ≤ 1 - r ^ 2 := by nlinarith [(abs_le.mp hr).1, (abs_le.mp hr).2]
  have hbin : ∫ x : Euc[m], ((r : ℂ) + Complex.I * (√(1 - r ^ 2) * x ⟨0, hm⟩ : ℝ)) ^ k
        ∂sphereMeasure m =
      ∑ j ∈ Finset.range (k + 1),
        (r : ℂ) ^ (k - j) * (Complex.I * (√(1 - r ^ 2) : ℂ)) ^ j * (Nat.choose k j : ℂ) *
          ((∫ x : Euc[m], x ⟨0, hm⟩ ^ j ∂sphereMeasure m : ℝ) : ℂ) := by
    simp_rw [add_comm (r : ℂ), add_pow, show ∀ (j : ℕ) (x : Euc[m]),
      (Complex.I * (√(1 - r ^ 2) * x ⟨0, hm⟩ : ℝ)) ^ j * (r : ℂ) ^ (k - j) * (k.choose j : ℂ) =
        ((r : ℂ) ^ (k - j) * (Complex.I * (√(1 - r ^ 2) : ℂ)) ^ j * (k.choose j : ℂ)) *
          ((x ⟨0, hm⟩ ^ j : ℝ) : ℂ) from fun j x => by
        simp only [Complex.ofReal_mul, Complex.ofReal_pow, mul_pow]
        ring]
    refine (integral_finsetSum _ fun j _ => (Complex.ofRealCLM.integrable_comp
      (integrable_coord_pow_sphereMeasure hm ⟨0, hm⟩ j)).const_mul _).trans
      (Finset.sum_congr rfl fun j _ => by
        rw [integral_const_mul,
          Complex.ofRealCLM.integral_comp_comm (integrable_coord_pow_sphereMeasure hm ⟨0, hm⟩ j)]
        rfl)
  rw [hbin, sum_range_eq_sum_even k _ fun j _ hj => by
      rw [integral_sphereMeasure_coord_pow_odd ⟨0, hm⟩ hj, Complex.ofReal_zero, mul_zero],
    sphericalGegenbauer, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_sphereMeasure_coord_pow_even ⟨0, hm⟩ a, Nat.add_sub_cancel]
  simp only [mul_pow, pow_mul, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt h1r]
  push_cast
  ring

/-- Every spherical Gegenbauer eigenvalue satisfies `|G_{k, m + 1}(r)| ≤ 1` (`1 ≤ m`, `|r| ≤ 1`). -/
theorem abs_sphericalGegenbauer_le_one {m : ℕ} (hm : 1 ≤ m) (k : ℕ) {r : ℝ} (hr : |r| ≤ 1) :
    |sphericalGegenbauer (m + 1) k r| ≤ 1 := by
  have h1r : 0 ≤ 1 - r ^ 2 := by nlinarith [(abs_le.mp hr).1, (abs_le.mp hr).2]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, sphericalGegenbauer_eq_integral_complex hm k hr]
  refine (norm_integral_le_integral_norm _).trans <| (integral_mono_of_nonneg
    (ae_of_all _ fun _ => norm_nonneg _) (integrable_const (1 : ℝ)) ?_).trans (by simp)
  filter_upwards [ae_norm_eq_one_sphereMeasure hm] with x hx
  have hx1 : |x ⟨0, hm⟩| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x ⟨0, hm⟩).trans_eq hx
  have hx2 : x ⟨0, hm⟩ ^ 2 ≤ 1 := by nlinarith [(abs_le.mp hx1).1, (abs_le.mp hx1).2]
  rw [norm_pow]
  refine pow_le_one₀ (norm_nonneg _) ?_
  rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, sq_norm_add_I_mul_real, mul_pow, Real.sq_sqrt h1r]
  nlinarith

scoped grind_pattern abs_sphericalGegenbauer_le_one => sphericalGegenbauer (m + 1) k r

private theorem sphericalGegenbauer_recurrence_coeff {m k a : ℕ} (hm : 1 ≤ m) (h2a : 2 * a ≤ k) :
    -((k : ℝ) + (m : ℝ)) * (((2 * a + 1 : ℕ) : ℝ) / ((m + 2 * a : ℕ) : ℝ)) *
        ((k + 2).choose (2 * a + 2) : ℝ) +
      (2 * (k : ℝ) + (m : ℝ) + 1) * (((2 * a + 1 : ℕ) : ℝ) / ((m + 2 * a : ℕ) : ℝ)) *
        ((k + 1).choose (2 * a + 2) : ℝ) -
      ((k : ℝ) + 1) * (((2 * a + 1 : ℕ) : ℝ) / ((m + 2 * a : ℕ) : ℝ)) *
        (k.choose (2 * a + 2) : ℝ) +
      ((k : ℝ) + 1) * (k.choose (2 * a) : ℝ) = 0 := by
  have hc2 : (((k + 2).choose (2 * a + 2) : ℕ) : ℝ) * (((2 * a + 2) * (2 * a + 1) : ℕ) : ℝ) =
      (((k + 2) * (k + 1) : ℕ) : ℝ) * (k.choose (2 * a) : ℝ) := by
    exact_mod_cast (by nlinarith [Nat.add_one_mul_choose_eq (k + 1) (2 * a + 1),
      Nat.add_one_mul_choose_eq k (2 * a)] :
      (k + 2).choose (2 * a + 2) * ((2 * a + 2) * (2 * a + 1)) =
        (k + 2) * (k + 1) * k.choose (2 * a))
  have hc1 : (((k + 1).choose (2 * a + 2) : ℕ) : ℝ) * (((2 * a + 2) * (2 * a + 1) : ℕ) : ℝ) =
      (((k + 1) * (k - 2 * a) : ℕ) : ℝ) * (k.choose (2 * a) : ℝ) := by
    exact_mod_cast (by nlinarith [Nat.add_one_mul_choose_eq k (2 * a + 1),
      Nat.choose_succ_right_eq k (2 * a)] :
      (k + 1).choose (2 * a + 2) * ((2 * a + 2) * (2 * a + 1)) =
        (k + 1) * (k - 2 * a) * k.choose (2 * a))
  have hc0 : ((k.choose (2 * a + 2) : ℕ) : ℝ) * (((2 * a + 2) * (2 * a + 1) : ℕ) : ℝ) =
      ((k : ℝ) - 2 * (a : ℝ)) * ((k : ℝ) - 2 * (a : ℝ) - 1) * (k.choose (2 * a) : ℝ) := by
    have hnat : ((k.choose (2 * a + 2) : ℕ) : ℝ) * (((2 * a + 2) * (2 * a + 1) : ℕ) : ℝ) =
        (((k - 2 * a) * (k - 2 * a - 1) : ℕ) : ℝ) * (k.choose (2 * a) : ℝ) := by
      exact_mod_cast (show k.choose (2 * a + 2) * ((2 * a + 2) * (2 * a + 1)) =
        (k - 2 * a) * (k - 2 * a - 1) * k.choose (2 * a) by
          have h1 := Nat.choose_succ_right_eq k (2 * a + 1)
          rw [show k - (2 * a + 1) = k - 2 * a - 1 by omega] at h1
          nlinarith [Nat.choose_succ_right_eq k (2 * a)])
    rw [hnat]
    by_cases hkeq : 2 * a = k
    · rw [hkeq, Nat.sub_self, zero_mul, Nat.cast_zero,
        (by exact_mod_cast hkeq.symm : (k : ℝ) = 2 * (a : ℝ))]
      ring
    · rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k - 2 * a), Nat.cast_sub h2a]
      push_cast
      ring
  have hden : ((m + 2 * a : ℕ) : ℝ) ≠ 0 := by positivity
  refine mul_right_cancel₀
    (mul_ne_zero hden (by positivity : (((2 * a + 2) * (2 * a + 1) : ℕ) : ℝ) ≠ 0)) ?_
  rw [zero_mul]
  field_simp [hden]
  push_cast [Nat.cast_sub h2a] at hc0 hc1 hc2 ⊢
  linear_combination -((k : ℝ) + (m : ℝ)) * (2 * (a : ℝ) + 1) * hc2 +
    (2 * (k : ℝ) + (m : ℝ) + 1) * (2 * (a : ℝ) + 1) * hc1 -
    ((k : ℝ) + 1) * (2 * (a : ℝ) + 1) * hc0

/-- Three-term recurrence for normalized spherical Gegenbauer eigenvalues for all `1 ≤ m`, `r`. -/
theorem sphericalGegenbauer_recurrence {m : ℕ} (hm : 1 ≤ m) (k : ℕ) (r : ℝ) :
    ((k + m : ℕ) : ℝ) * sphericalGegenbauer (m + 1) (k + 2) r =
      ((2 * k + m + 1 : ℕ) : ℝ) * r * sphericalGegenbauer (m + 1) (k + 1) r -
        ((k + 1 : ℕ) : ℝ) * sphericalGegenbauer (m + 1) k r := by
  let t (n a : ℕ) : ℝ := (-1 : ℝ) ^ a * (n.choose (2 * a) : ℝ) * r ^ (n - 2 * a) *
    (1 - r ^ 2) ^ a * sphereCoordEvenMoment m a
  have hG (n : ℕ) (hn : n / 2 ≤ k / 2 + 1) :
      sphericalGegenbauer (m + 1) n r = (∑ a ∈ Finset.range (k / 2 + 1), t n (a + 1)) + r ^ n := by
    rw [sphericalGegenbauer, Nat.add_sub_cancel,
      Finset.sum_subset (Finset.range_mono (by omega : n / 2 + 1 ≤ k / 2 + 2)) fun a _ ha => by
        have := Finset.mem_range.not.mp ha
        simp [Nat.choose_eq_zero_of_lt (by omega : n < 2 * a)],
      Finset.sum_range_succ']
    simp [t]
  have hsum_eq : ((k + m : ℕ) : ℝ) * (∑ a ∈ Finset.range (k / 2 + 1), t (k + 2) (a + 1)) -
      ((2 * k + m + 1 : ℕ) : ℝ) * r * (∑ a ∈ Finset.range (k / 2 + 1), t (k + 1) (a + 1)) +
      ((k + 1 : ℕ) : ℝ) * (r ^ 2 * (∑ a ∈ Finset.range (k / 2 + 1), t k (a + 1)) +
        (1 - r ^ 2) * (∑ a ∈ Finset.range (k / 2 + 1), t k a)) = 0 := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a ha => ?_
    have h2a : 2 * a ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp ha) |> fun h => by omega
    have hr1 : r * ((k + 1).choose (2 * a + 2) : ℝ) * r ^ (k - (2 * a + 1)) =
        ((k + 1).choose (2 * a + 2) : ℝ) * r ^ (k - 2 * a) :=
      if h : 2 * a + 2 ≤ k + 1 then by
        rw [show k - 2 * a = (k - (2 * a + 1)) + 1 by omega, pow_succ]
        ring
      else by simp [Nat.choose_eq_zero_of_lt (by omega : k + 1 < 2 * a + 2)]
    have hr0 : r ^ 2 * (k.choose (2 * a + 2) : ℝ) * r ^ (k - (2 * a + 2)) =
        (k.choose (2 * a + 2) : ℝ) * r ^ (k - 2 * a) :=
      if h : 2 * a + 2 ≤ k then by
        rw [show k - 2 * a = (k - (2 * a + 2)) + 2 by omega, pow_add]
        ring
      else by simp [Nat.choose_eq_zero_of_lt (by omega : k < 2 * a + 2)]
    have hsc := sphericalGegenbauer_recurrence_coeff hm h2a
    dsimp only [t]
    rw [sphereCoordEvenMoment_succ, show 2 * (a + 1) = 2 * a + 2 by omega,
      show k + 2 - (2 * a + 2) = k - 2 * a by omega,
      show k + 1 - (2 * a + 2) = k - (2 * a + 1) by omega]
    push_cast [pow_succ] at hsc ⊢
    linear_combination (-1 : ℝ) ^ a * (1 - r ^ 2) ^ (a + 1) * sphereCoordEvenMoment m a *
      (r ^ (k - 2 * a) * hsc +
        (2 * (k : ℝ) + (m : ℝ) + 1) * ((2 * (a : ℝ) + 1) / ((m : ℝ) + 2 * (a : ℝ))) * hr1 -
        ((k : ℝ) + 1) * ((2 * (a : ℝ) + 1) / ((m : ℝ) + 2 * (a : ℝ))) * hr0)
  have h0 : sphericalGegenbauer (m + 1) k r =
      r ^ 2 * ((∑ a ∈ Finset.range (k / 2 + 1), t k (a + 1)) + r ^ k) +
        (1 - r ^ 2) * ∑ a ∈ Finset.range (k / 2 + 1), t k a := by
    rw [← hG k (by omega), show sphericalGegenbauer (m + 1) k r = ∑ a ∈ Finset.range (k / 2 + 1),
      t k a by simp [sphericalGegenbauer, t]]
    ring
  rw [hG (k + 2) (by omega), hG (k + 1) (by omega), h0,
    show r ^ (k + 2) = r ^ k * r ^ 2 by rw [pow_add],
    show r ^ (k + 1) = r ^ k * r by rw [pow_succ]]
  push_cast at hsum_eq ⊢
  linear_combination hsum_eq

/-- Bridge between `sphericalGegenbauer (m + 1) k r` and the normalized Gegenbauer polynomial
`C_k^{((m - 1) / 2)}(r) / C_k^{((m - 1) / 2)}(1)` for all `2 ≤ m` and `r : ℝ`. -/
theorem sphericalGegenbauer_eq_normalized_gegenbauer {m : ℕ} (hm : 2 ≤ m) (k : ℕ) (r : ℝ) :
    sphericalGegenbauer (m + 1) k r =
      (gegenbauer (((m - 1 : ℕ) : ℝ) / 2) k).eval r /
        (gegenbauer (((m - 1 : ℕ) : ℝ) / 2) k).eval 1 := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 2 := ⟨m - 2, by omega⟩
  rw [show d + 2 - 1 = d + 1 by omega]
  set lam : ℝ := ((d + 1 : ℕ) : ℝ) / 2
  have hpos1 (n : ℕ) : (gegenbauer lam n).eval 1 ≠ 0 := by
    rw [gegenbauer_eval_one_nat_half d n]
    exact Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hstep (n : ℕ) : ((n + 1 : ℕ) : ℝ) * (gegenbauer lam (n + 1)).eval 1 =
      ((n : ℝ) + 2 * lam) * (gegenbauer lam n).eval 1 := by
    have h1 := factorial_mul_gegenbauer_eval_one lam (n + 1)
    rw [Nat.factorial_succ, Nat.cast_mul, ascPochhammer_succ_eval,
      ← factorial_mul_gegenbauer_eval_one lam n] at h1
    exact mul_left_cancel₀ (by positivity : (n.factorial : ℝ) ≠ 0) (by linarith)
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [sphericalGegenbauer_one, gegenbauer_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, mul_one]
    exact (mul_div_cancel_left₀ r (by positivity : 2 * lam ≠ 0)).symm
  | more k ih0 ih1 =>
    have hrec := congrArg (Polynomial.eval r) (natCast_add_two_mul_gegenbauer_add_two lam k)
    simp only [Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_sub, Polynomial.eval_C,
      Polynomial.eval_X] at hrec
    have hg := sphericalGegenbauer_recurrence (by omega : 1 ≤ d + 2) k r
    rw [ih0, ih1] at hg
    refine mul_left_cancel₀ (by positivity : ((k + (d + 2) : ℕ) : ℝ) ≠ 0) ?_
    rw [hg]
    field_simp [hpos1 k, hpos1 (k + 1), hpos1 (k + 2)]
    have hrel1 := hstep k
    have hrel2 := hstep (k + 1)
    push_cast at hrec hrel1 hrel2 ⊢
    rw [show (d : ℝ) + 2 = 2 * lam + 1 by
      simp only [lam, Nat.cast_add, Nat.cast_one]
      ring]
    refine mul_left_cancel₀ (by positivity : ((k : ℝ) + 2) ≠ 0) ?_
    linear_combination ((2 * (k : ℝ) + 2 * lam + 2) * r * (gegenbauer lam (k + 1)).eval r *
        (gegenbauer lam k).eval 1 -
        ((k : ℝ) + 1) * (gegenbauer lam k).eval r * (gegenbauer lam (k + 1)).eval 1) * hrel2 -
      ((k : ℝ) + 2 * lam + 1) * (gegenbauer lam (k + 1)).eval 1 *
        ((gegenbauer lam k).eval r * hrel1 + (gegenbauer lam k).eval 1 * hrec)

/-- Exponential deviation bound for `sphericalGegenbauer (m + 1) k t` near `t^k`: for `1 ≤ m` and
`0 < t ≤ 1`, `|G_{k, m + 1}(t) - t^k| ≤ t^k * (exp ((1 - t²) k² / (2 t² m)) - 1)`. -/
theorem abs_sphericalGegenbauer_sub_pow_le_exp {m k : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) :
    |sphericalGegenbauer (m + 1) k t - t ^ k| ≤
      t ^ k * (Real.exp ((1 - t ^ 2) * (k : ℝ) ^ 2 / (2 * t ^ 2 * (m : ℝ))) - 1) := by
  have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith
  have hfac (r : ℕ) : (r.factorial : ℝ) * (2 * (m : ℝ)) ^ r * sphereCoordEvenMoment m r ≤
      ((2 * r).factorial : ℝ) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.factorial_succ, pow_succ, sphereCoordEvenMoment_succ,
        show 2 * (r + 1) = 2 * r + 2 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      have hst : ((r : ℝ) + 1) * (2 * (m : ℝ)) * ((2 * (r : ℝ) + 1) / ((m : ℝ) + 2 * (r : ℝ))) ≤
          (2 * (r : ℝ) + 2) * (2 * (r : ℝ) + 1) := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        linarith [show (0 : ℝ) ≤ 4 * (r : ℝ) * ((r : ℝ) + 1) * (2 * (r : ℝ) + 1) by positivity]
      exact (by ring : _ = _).trans_le
        ((mul_le_mul ih hst (by positivity) (by positivity)).trans_eq (by ring))
  have hch (r : ℕ) : (k.choose (2 * r) : ℝ) * sphereCoordEvenMoment m r ≤
      ((k : ℝ) ^ 2 / (2 * (m : ℝ))) ^ r / (r.factorial : ℝ) := by
    have hdesc : (k.choose (2 * r) : ℝ) * ((2 * r).factorial : ℝ) ≤ (k : ℝ) ^ (2 * r) := by
      exact_mod_cast (Nat.mul_comm _ _ ▸ Nat.descFactorial_eq_factorial_mul_choose k (2 * r) ▸
        Nat.descFactorial_le_pow k (2 * r))
    rw [le_div_iff₀ (by positivity), div_pow, ← pow_mul, le_div_iff₀ (by positivity)]
    linarith [(mul_le_mul_of_nonneg_left (hfac r) (Nat.cast_nonneg _)).trans hdesc]
  rw [sphericalGegenbauer_eq_sum, Nat.add_sub_cancel, Finset.sum_range_succ']
  simp only [pow_zero, mul_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one,
    Nat.sub_zero, sphereCoordEvenMoment_zero, add_sub_cancel_right]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g := fun j => t ^ k * (((1 - t ^ 2) * (k : ℝ) ^ 2 / (2 * t ^ 2 * (m : ℝ))) ^ (j + 1) /
      ((j + 1).factorial : ℝ))) fun j hj => ?_).trans ?_)
  · set r := j + 1
    have h2r : 2 * r ≤ k := Nat.mul_comm 2 r ▸ Nat.mul_le_of_le_div 2 r k (Finset.mem_range.mp hj)
    simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast,
      abs_of_nonneg (pow_nonneg ht0.le _), abs_of_nonneg (pow_nonneg h1t _),
      abs_of_nonneg (sphereCoordEvenMoment_nonneg m r)]
    refine (by ring : _ = ((k.choose (2 * r) : ℝ) * sphereCoordEvenMoment m r) *
        (t ^ (k - 2 * r) * (1 - t ^ 2) ^ r)).trans_le
      ((mul_le_mul_of_nonneg_right (hch r) (by positivity)).trans_eq ?_)
    rw [show t ^ k = t ^ (k - 2 * r) * (t ^ 2) ^ r by
      rw [← pow_mul, ← pow_add, Nat.sub_add_cancel h2r], div_pow, div_pow, mul_pow, mul_pow]
    field_simp [ht0.ne', (by positivity : (m : ℝ) ≠ 0)]
    ring
  · rw [← Finset.mul_sum]
    have hexp := Real.sum_le_exp_of_nonneg
      (show 0 ≤ (1 - t ^ 2) * (k : ℝ) ^ 2 / (2 * t ^ 2 * (m : ℝ)) by positivity) (k / 2 + 1)
    rw [Finset.sum_range_succ'] at hexp
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hexp
    exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg ht0.le k)

/-! ### Inline boundary checks -/

private example (m : ℕ) (f : Euc[m + 1] → ℝ) (u : Euc[m + 1]) :
    sphericalAvgOp (m + 1) 1 f u = f u := by grind

private example (m : ℕ) (r : ℝ) (u : Euc[m + 1]) :
    antipodalFlip (-1 : ℝ) (fun x : Euc[m + 1] => x 0) u = -u 0 ∧
      sphericalGegenbauer (m + 1) 0 r = 1 := by
  simp [antipodalFlip_of_neg]

private example (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (r : ℝ) (hr : |r| ≤ 1) :
    |sphericalGegenbauer (m + 1) k r| ≤ 1 := by grind

private example :
    lpMean (sphereMeasure 1) (1 + (-1 / 2 : ℝ)) (fun _ => (1 : ℝ)) *
        lpMean (sphereMeasure 1) (1 + (-1 / 2 : ℝ)) (fun _ => (1 : ℝ)) ≤
      ∫ u, (1 : ℝ) * gaussianSphericalOp 1 (-1 / 2) (fun _ => (1 : ℝ)) u ∂sphereMeasure 1 :=
  gaussianSphericalOp_two_function_reverseHC le_rfl (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by
      rw [show (-1 / 2 : ℝ) * (-1 / 2) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num)
    measurable_const measurable_const (fun _ => zero_le_one)
    (fun _ => zero_le_one) (memLp_const 1) (memLp_const 1)

private example :
    lpMean (sphereMeasure 1) 1 (fun _ => (1 : ℝ)) ≤
      lpMean (sphereMeasure 1) (1 / 2) (gaussianSphericalOp 1 0 fun _ => (1 : ℝ)) :=
  gaussianSphericalOp_one_function_reverseHC le_rfl le_rfl one_ne_zero (by norm_num) (by norm_num)
    (by norm_num) zero_le_one (fun h => absurd h (by norm_num)) measurable_const
    (fun _ => ⟨le_rfl, le_rfl⟩)

end Cslib.Probability.ReverseHypercontractivity
