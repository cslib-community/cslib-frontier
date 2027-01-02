/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Geometry.Euclidean.SphericalDesign
public import CslibFrontier.Foundations.Probability.ReverseHypercontractivity.SphericalHarmonics
public import CslibFrontier.Foundations.Probability.ReverseHypercontractivity.SphericalOperators
public import CslibFrontier.Foundations.Probability.ReverseHypercontractivity.WeightedReverseHolder
public import CslibFrontier.Foundations.Probability.SphericalMeasure
public import Mathlib.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.MarkovKernel
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Function Spherical Reverse Hypercontractivity and Density Sphere Frankl-Rödl

Provides intermediate two-function spherical reverse hypercontractivity and density Frankl-Rödl
infrastructure on `S^{n - 1}` (with `sphereMeasure n`) for the follow-up multivariate spherical
reverse hypercontractivity and results-registration milestone: proves the uniform Gegenbauer
eigenvalue estimate `|G_{k, n}(r) - r^k| ≤ C_r / n` (following [GuruswamiLi2025, Lemma 2.2,
pp. 5-6]), the polar mixture identity `S_r = E_T[A_T]` and concentration of `gaussianCorrLaw`,
uniform `L²` operator proximity `‖A_r f - S_{|r|} f^{[r]}‖₂ ≤ (C_r / n) ‖f‖₂`, two-function
spherical reverse hypercontractivity (following [GuruswamiLi2025, Theorem 3.5] and
[GuruswamiLi2026, Theorem 2.8]), and the density sphere Frankl-Rödl bound (following
[GuruswamiLi2025, Theorem 4.3]). Standalone registered paper-endpoint claims remain in follow-up
registration modules rather than this infrastructure file.

## Main definitions and results

* `abs_sphericalGegenbauer_sub_pow_le_on_Icc`: uniform Gegenbauer eigenvalue estimate on compact
  subintervals `[a, b] ⊆ (0, 1)` (following [GuruswamiLi2025, Lemma 2.2, pp. 5-6]).
* `gaussianCorrVal`, `gaussianCorrLaw`, `gaussianSphericalOp_eq_integral_sphericalAvgOp`,
  `gaussianCorrLaw_concentration`, `abs_sphericalGegenbauer_sub_gaussianEigenvalue_le`:
  polar mixture, correlation concentration, and uniform eigenvalue proximity.
* `sphericalAvgOp_sub_gaussianSphericalOp_L2_le`: uniform `L²` operator proximity
  `‖A_r f - S_{|r|} f^{[r]}‖₂ ≤ (C_r / n) ‖f‖₂`.
* `spherical_two_function_reverseHC` (following [GuruswamiLi2025, Theorem 3.5] and
  [GuruswamiLi2026, Theorem 2.8]): for `r ∈ (-1, 1)`, `0 < p ≤ 1 - |r|`, and nonnegative
  `f, g ∈ L²(S^{n - 1})`, `‖f‖_p ‖g‖_p - (C_r / n) ‖f‖₂ ‖g‖₂ ≤ ⟨f, A_r g⟩`.
* `density_sphere_frankl_rodl` (following [GuruswamiLi2025, Theorem 4.3]): for measurable
  `A, B ⊆ S^m`, `σ(A)^{1/p} σ(B)^{1/p} - C_r / (m + 1) ≤ P_{⟪X, Y⟫ = r}[X ∈ A, Y ∈ B]`.

## References

* [C. Borell, *Positivity improving operators and hypercontractivity*][Borell1982]
* [E. Mossel, K. Oleszkiewicz, A. Sen, *On Reverse Hypercontractivity*][MosselOleszkiewiczSen2013]
* [V. Guruswami, S. Li, *Density Frankl-Rödl on the Sphere*][GuruswamiLi2025]
* [V. Guruswami, S. Li, *Multivariate Reverse Hypercontractivity on the Sphere and Robust Hardness
  of Promise CSPs*][GuruswamiLi2026] (unrefereed preprint, arXiv:2612.25490v2 / ECCC TR26-374)
* Existing in-repo foundations reused read-only: `SphericalMeasure` (Samuel Schlesinger, Will
  Oursler), `SphericalDesign` (Abdulrahman Diaa), and transitively `CoordinateDerivative` and
  `Degrees` (lean-canny contributors, Erik Demaine), `LinearSubstitution` and `MixedOperator` (Aviv
  Bar Natan, Samuel Schlesinger), `Gegenbauer`, `Tridiagonal`, and `DoubleFactorial` (Abdulrahman
  Diaa), `OrnsteinUhlenbeck`, `PolynomialDense`, `NoiseOperator`, `Correlated`, `Borell`, `CDF`,
  `CentralLimit`, `ReverseHypercontractivity`, and `ReverseTwoPoint` (Vincent Liew), `Wishart`,
  `SchurPosDef`, and `TotalVariation.Integral` (Anthropic, PBC, Abdulrahman Diaa), `LogConvex`
  (Bolton Bailey), `Chebyshev` and `BlockDiagonalOrder` (Christian Reitwiessner), `Hamming`
  (Johannes Bausch), `PiDensity` (Matthew Doty), `Gaussian.Real` (Davide Paglieri), `MonomialProd`
  (Phillipp Schoppmann), `Multilinear` and `Embedding` (Brandon Weeks, Karn Seth), `PMF`, `Uniform`,
  and `Moments` (Josha Dekker, Devon Tuma, Kexing Ying, Karn Seth, Renfei Zhou), and `Flip`
  (OpenAI).
-/

public section

namespace Cslib.Probability.ReverseHypercontractivity

open MeasureTheory ProbabilityTheory Finset Filter Real
open Cslib.ForMathlib.ProbabilityTheory
open Cslib.ForMathlib.SphericalDesign
open scoped BigOperators Topology ENNReal RealInnerProductSpace

local notation "Euc[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "γ[" ι "]" => Measure.pi fun _ : ι => gaussianReal 0 1
local notation "γE[" n "]" => stdGaussian (EuclideanSpace ℝ (Fin n))

/-! ### Uniform Gegenbauer eigenvalue estimate (`|G_{k, n}(t) - t^k| ≤ C / n`) -/

private theorem pow_decay_bounds {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (k : ℕ) :
    (k : ℝ) * u ^ k ≤ 1 / (-Real.log u) ∧
      (k : ℝ) ^ 2 * u ^ k ≤ 2 / (Real.log u) ^ 2 := by
  have hlu : 0 < -Real.log u := neg_pos.mpr (Real.log_neg hu0 hu1)
  have huk : u ^ k = Real.exp (-((k : ℝ) * (-Real.log u))) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hu0]
    congr 1
    ring
  have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ (k : ℝ) * (-Real.log u) by positivity) 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat] at hsum
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hlu, huk, Real.exp_neg, mul_comm ((k : ℝ) * _), ← mul_assoc,
      mul_comm (-Real.log u), mul_inv_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp ((k : ℝ) * (-Real.log u))]
  · rw [← neg_sq (Real.log u), le_div_iff₀ (sq_pos_of_pos hlu),
      show (k : ℝ) ^ 2 * u ^ k * (-Real.log u) ^ 2 = ((k : ℝ) * (-Real.log u)) ^ 2 * u ^ k by ring,
      huk, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
    nlinarith [show 0 ≤ (k : ℝ) * (-Real.log u) by positivity]

private theorem abs_sphericalGegenbauer_le_of_gt {m k : ℕ} (hm : 1 ≤ m) {b t α : ℝ} (hb0 : 0 ≤ b)
    (hb : b < 1) (hα : 0 < α) (ht : |t| ≤ b) (hk : α * (m : ℝ) < (k : ℝ)) :
    |sphericalGegenbauer (m + 1) k t| ≤
      (2 / (α * (-Real.log ((3 * b ^ 2 + 1) / 4))) + 4) / (m : ℝ) := by
  set q := (3 * b ^ 2 + 1) / 4 with hq_def
  have hq : 0 < q ∧ q < 1 := ⟨by nlinarith, by nlinarith⟩
  have hlq : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq.1 hq.2)
  have ht2 : t ^ 2 ≤ b ^ 2 := by nlinarith [(abs_le.mp ht).1, (abs_le.mp ht).2]
  have hzq : (√q) ^ k ≤ (2 / (α * (-Real.log q))) / (m : ℝ) := by
    have h1 := (pow_decay_bounds (Real.sqrt_pos.mpr hq.1)
      ((Real.sqrt_lt_sqrt hq.1.le hq.2).trans_eq Real.sqrt_one) k).1
    rw [Real.log_sqrt hq.1.le, le_div_iff₀ (by linarith : 0 < -(Real.log q / 2))] at h1
    rw [div_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (pow_nonneg (Real.sqrt_nonneg q) k) hlq.le]
  have hx2i : Integrable (fun x : Euc[m] => x ⟨0, hm⟩ ^ 2) (sphereMeasure m) :=
    (integrable_eval_sphereMeasure (MvPolynomial.X ⟨0, hm⟩ ^ 2)).congr (ae_of_all _ (by simp))
  rw [← Real.norm_eq_abs, ← Complex.norm_real,
    sphericalGegenbauer_eq_integral_complex hm k (ht.trans hb.le)]
  refine (norm_integral_le_integral_norm _).trans <| (integral_mono_of_nonneg
    (g := fun x : Euc[m] => (2 / (α * (-Real.log q))) / (m : ℝ) + 4 * x ⟨0, hm⟩ ^ 2)
    (ae_of_all _ fun _ => norm_nonneg _) ((integrable_const _).add (hx2i.const_mul 4)) ?_).trans_eq
    ?_
  · filter_upwards [ae_norm_eq_one_sphereMeasure hm] with x hx
    rw [norm_pow]
    set z : ℂ := (t : ℂ) + Complex.I * (√(1 - t ^ 2) * x ⟨0, hm⟩ : ℝ)
    have hz2 : ‖z‖ ^ 2 = t ^ 2 + (1 - t ^ 2) * x ⟨0, hm⟩ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
      simp [z, mul_pow, Real.sq_sqrt (by nlinarith : 0 ≤ 1 - t ^ 2)]
    by_cases hsmall : x ⟨0, hm⟩ ^ 2 ≤ 1 / 4
    · have hz_le : ‖z‖ ≤ √q := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (by
        rw [Real.sq_sqrt hq.1.le, hz2]
        nlinarith)
      linarith [(pow_le_pow_left₀ (norm_nonneg _) hz_le k).trans hzq, sq_nonneg (x ⟨0, hm⟩)]
    · have hx2 : x ⟨0, hm⟩ ^ 2 ≤ 1 := sq_abs (x ⟨0, hm⟩) ▸
        pow_le_one₀ (abs_nonneg _) ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x ⟨0, hm⟩).trans_eq hx)
      have hz1 : ‖z‖ ≤ 1 := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
        (by nlinarith [hz2, hx2, show 0 ≤ 1 - t ^ 2 by nlinarith])
      linarith [pow_le_one₀ (norm_nonneg z) hz1 (n := k),
        show (0 : ℝ) ≤ (2 / (α * (-Real.log q))) / (m : ℝ) by positivity]
  · rw [integral_add (integrable_const _) (hx2i.const_mul 4), integral_const, integral_const_mul,
      integral_sphereMeasure_coord_pow_even ⟨0, hm⟩ 1]
    simp only [probReal_univ, one_smul, sphereCoordEvenMoment_one]
    ring

/-- Uniform Gegenbauer eigenvalue estimate on compact subintervals `[a, b] ⊆ (0, 1)`
(following [GuruswamiLi2025, Lemma 2.2, pp. 5-6]): `|G_{k, m + 1}(t) - t^k| ≤ C / (m + 1)`. -/
theorem abs_sphericalGegenbauer_sub_pow_le_on_Icc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b < 1) :
    ∃ C > 0, ∀ m : ℕ, 1 ≤ m → ∀ t ∈ Set.Icc a b, ∀ k : ℕ,
      |sphericalGegenbauer (m + 1) k t - t ^ k| ≤ C / ((m + 1 : ℕ) : ℝ) := by
  have hb0 : 0 < b := ha.trans_le hab
  have h1a : 0 < 1 - a ^ 2 := by nlinarith
  have hlb : 0 < -Real.log b := neg_pos.mpr (Real.log_neg hb0 hb)
  set α : ℝ := -Real.log b * a ^ 2 / (1 - a ^ 2) with hα_def
  set q : ℝ := (3 * b ^ 2 + 1) / 4 with hq_def
  have hα : 0 < α := by positivity
  have hlq : 0 < -Real.log q := neg_pos.mpr (Real.log_neg (by nlinarith) (by nlinarith))
  set C₀ : ℝ := max (4 * (1 - a ^ 2) / (a ^ 2 * (Real.log b) ^ 2))
    (2 / (α * (-Real.log q)) + 4 + 1 / (α * (-Real.log b)))
  refine ⟨2 * C₀, by positivity, fun m hm t ht k => le_trans (b := C₀ / (m : ℝ)) ?_
    ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by
      have h1m : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by cast_linarith
      nlinarith [show 0 < C₀ by positivity]))⟩
  have ht0 : 0 < t := ha.trans_le ht.1
  by_cases hk : (k : ℝ) ≤ α * (m : ℝ)
  · set y : ℝ := (1 - t ^ 2) * (k : ℝ) ^ 2 / (2 * t ^ 2 * (m : ℝ)) with hy_def
    have h1t_a : (1 - t ^ 2) / t ^ 2 ≤ (1 - a ^ 2) / a ^ 2 :=
      (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith [ht.1])
    have hy_le : y ≤ (-Real.log b / 2) * (k : ℝ) := by
      rw [hα_def, div_mul_eq_mul_div, le_div_iff₀ h1a] at hk
      have h1 : (1 - t ^ 2) * (k : ℝ) ≤ -Real.log b * t ^ 2 * (m : ℝ) := le_of_mul_le_mul_right
        (by nlinarith [mul_le_mul_of_nonneg_right (show (1 - t ^ 2) * a ^ 2 ≤ (1 - a ^ 2) * t ^ 2
            by nlinarith [ht.1]) (Nat.cast_nonneg (α := ℝ) k),
          mul_le_mul_of_nonneg_right hk (sq_nonneg t)]) (sq_pos_of_pos ha)
      rw [hy_def, div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) k)]
    have htk_exp : (k : ℝ) ^ 2 * (t ^ k * Real.exp y) ≤ 8 / (Real.log b) ^ 2 := by
      have hsq := (pow_decay_bounds (Real.sqrt_pos.mpr hb0)
        ((Real.sqrt_lt_sqrt hb0.le hb).trans_eq Real.sqrt_one) k).2
      rw [Real.log_sqrt hb0.le] at hsq
      refine (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ ht0.le ht.2 k) (Real.exp_pos _).le).trans ?_) (sq_nonneg _)).trans
        (hsq.trans_eq (by ring))
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, Real.rpow_def_of_pos hb0,
        Real.rpow_def_of_pos (Real.sqrt_pos.mpr hb0), Real.log_sqrt hb0.le, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hexp : Real.exp y - 1 ≤ y * Real.exp y := by
      nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-y)) (Real.exp_pos y).le,
        show Real.exp (-y) * Real.exp y = 1 by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]]
    have hmain := (abs_sphericalGegenbauer_sub_pow_le_exp (k := k) hm ht0
      (ht.2.trans_lt hb).le).trans ((mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq (by
        rw [hy_def]
        field_simp [ht0.ne', (by positivity : (m : ℝ) ≠ 0)] : t ^ k * (y * Real.exp y) =
          (((1 - t ^ 2) / t ^ 2) / (2 * (m : ℝ))) * ((k : ℝ) ^ 2 * (t ^ k * Real.exp y))))
    exact hmain.trans <| ((mul_le_mul (div_le_div_of_nonneg_right h1t_a (by positivity)) htk_exp
      (by positivity) (by positivity)).trans_eq (by ring)).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  · push Not at hk
    have htk : t ^ k ≤ (1 / (α * (-Real.log b))) / (m : ℝ) := by
      have h1 := (le_div_iff₀ hlb).mp (pow_decay_bounds hb0 hb k).1
      rw [div_div, le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht0.le ht.2 k)
        (by positivity : (0 : ℝ) ≤ α * (-Real.log b) * (m : ℝ))).trans
        (by nlinarith [mul_nonneg (pow_nonneg hb0.le k) hlb.le])
    refine ((abs_sub _ _).trans ?_).trans (div_le_div_of_nonneg_right (le_max_right _ _)
      (by positivity))
    rw [abs_of_nonneg (pow_nonneg ht0.le k), add_div]
    linarith [abs_sphericalGegenbauer_le_of_gt hm hb0.le hb hα
      (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩) hk]

/-! ### Gaussian correlation law, exact `S_r` spectrum, and concentration -/

/-- Random inner product `⟪e₀, normalizeVec ((r ‖X‖) • e₀ + √(1 - r²) • G)⟫` generating
`gaussianCorrLaw m r`. -/
noncomputable def gaussianCorrVal (m : ℕ) (r : ℝ)
    (p : Euc[m + 1] × Euc[m + 1]) : ℝ :=
  ⟪(EuclideanSpace.single 0 1 : Euc[m + 1]),
    normalizeVec ((r * ‖p.1‖) • EuclideanSpace.single 0 1 + √(1 - r ^ 2) • p.2)⟫

/-- Unfolding `gaussianCorrVal m r p` as a normalized inner product against `e₀`. -/
theorem gaussianCorrVal_apply (m : ℕ) (r : ℝ) (p : Euc[m + 1] × Euc[m + 1]) :
    gaussianCorrVal m r p =
      ⟪(EuclideanSpace.single 0 1 : Euc[m + 1]),
        normalizeVec ((r * ‖p.1‖) • EuclideanSpace.single 0 1 + √(1 - r ^ 2) • p.2)⟫ := by rfl

private theorem measurable_gaussianCorrVal (m : ℕ) (r : ℝ) : Measurable (gaussianCorrVal m r) := by
  have hc : Continuous fun p : Euc[m + 1] × Euc[m + 1] =>
      (r * ‖p.1‖) • (EuclideanSpace.single 0 1 : Euc[m + 1]) + √(1 - r ^ 2) • p.2 :=
    ((continuous_const.mul (continuous_norm.comp continuous_fst)).smul continuous_const).add
      (continuous_snd.const_smul √(1 - r ^ 2))
  exact continuous_inner.measurable.comp
    (measurable_const.prodMk ((measurable_normalizeVec (m + 1)).comp hc.measurable))

private theorem norm_normalizeVec_of_ne_zero {d : ℕ} {x : Euc[d]} (hx : x ≠ 0) :
    ‖normalizeVec x‖ = 1 := by
  rw [normalizeVec, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private theorem abs_gaussianCorrVal_le_one (m : ℕ) (r : ℝ) (p : Euc[m + 1] × Euc[m + 1]) :
    |gaussianCorrVal m r p| ≤ 1 := by
  set v : Euc[m + 1] := (r * ‖p.1‖) • EuclideanSpace.single 0 1 + √(1 - r ^ 2) • p.2
  have hn : ‖normalizeVec v‖ ≤ 1 := by
    by_cases hv : v = 0
    · simp [hv, normalizeVec]
    · exact (norm_normalizeVec_of_ne_zero hv).le
  exact (abs_real_inner_le_norm _ _).trans (by simpa using hn)

/-- Law of the random inner product `T = ⟪e₀, normalizeVec ((r ‖X‖) • e₀ + √(1 - r²) • G)⟫`
defining the spherical correlation mixture `S_r = E_T[A_T]`. -/
noncomputable def gaussianCorrLaw (m : ℕ) (r : ℝ) : Measure ℝ :=
  ((γE[m + 1]).prod (γE[m + 1])).map (gaussianCorrVal m r)

/-- Defining pushforward formula for `gaussianCorrLaw m r`. -/
theorem gaussianCorrLaw_eq_map (m : ℕ) (r : ℝ) :
    gaussianCorrLaw m r = ((γE[m + 1]).prod (γE[m + 1])).map (gaussianCorrVal m r) := by rfl

/-- `gaussianCorrLaw m r` is a probability measure. -/
instance isProbabilityMeasure_gaussianCorrLaw (m : ℕ) (r : ℝ) :
    IsProbabilityMeasure (gaussianCorrLaw m r) :=
  ⟨by rw [gaussianCorrLaw, Measure.map_apply (measurable_gaussianCorrVal m r) .univ,
    Set.preimage_univ, measure_univ]⟩

/-- Almost every sample from `gaussianCorrLaw m r` satisfies `|t| ≤ 1`. -/
theorem ae_abs_le_one_gaussianCorrLaw (m : ℕ) (r : ℝ) :
    ∀ᵐ t ∂gaussianCorrLaw m r, |t| ≤ 1 := by
  rw [gaussianCorrLaw, ae_map_iff (measurable_gaussianCorrVal m r).aemeasurable
    (measurableSet_le continuous_abs.measurable measurable_const)]
  exact ae_of_all _ (abs_gaussianCorrVal_le_one m r)

private theorem measurePreserving_stdGaussian_polar_split {m : ℕ} (hm : 1 ≤ m) :
    MeasurePreserving
      (fun ⟨⟨x, g, y⟩, w⟩ => (x, WithLp.toLp 2 (Fin.cons g (‖y‖ • w).ofLp)))
      (((γE[m + 1]).prod ((gaussianReal 0 1).prod (γE[m]))).prod (sphereMeasure m))
      ((γE[m + 1]).prod (γE[m + 1])) := by
  let id1 := MeasurePreserving.id (γE[m + 1])
  let idR := MeasurePreserving.id (gaussianReal 0 1)
  have hof : MeasurePreserving (WithLp.ofLp (p := 2) (V := Fin m → ℝ)) (γE[m]) (γ[Fin m]) :=
    ⟨by fun_prop, by
      rw [← (measurePreserving_toLp_pi_gaussianReal (Fin m)).map_eq,
        Measure.map_map (by fun_prop) (by fun_prop)]
      simp [Function.comp_def]⟩
  have hsplit : MeasurePreserving (fun p : ℝ × Euc[m] => WithLp.toLp 2 (Fin.cons p.1 p.2.ofLp))
      ((gaussianReal 0 1).prod (γE[m])) (γE[m + 1]) := by
    convert (measurePreserving_toLp_pi_gaussianReal (Fin (m + 1))).comp
      (((MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (m + 1) => gaussianReal 0 1) (0 : Fin (m + 1))).symm).comp
        (idR.prod hof)) using 1
    exact funext fun ⟨_, _⟩ => PiLp.ext <|
      Fin.cases (by simp [MeasurableEquiv.piFinSuccAbove])
        fun _ => by simp [MeasurableEquiv.piFinSuccAbove]
  convert (id1.prod (hsplit.comp (idR.prod (measurePreserving_norm_smul_sphereMeasure hm)))).comp
    ((id1.prod (idR.prod (Measure.measurePreserving_swap (μ := γE[m]) (ν := sphereMeasure m)))).comp
      ((id1.prod (measurePreserving_prodAssoc (gaussianReal 0 1) (γE[m]) (sphereMeasure m))).comp
        (measurePreserving_prodAssoc (γE[m + 1]) ((gaussianReal 0 1).prod (γE[m]))
          (sphereMeasure m)))) using 1
  exact funext fun ⟨⟨_, _, _⟩, _⟩ => rfl

private theorem normalizeVec_polar_split {m : ℕ} {r : ℝ} (h1r : 0 < 1 - r ^ 2) {x : Euc[m + 1]}
    {g : ℝ} {y w : Euc[m]} (hy : y ≠ 0) (hw : ‖w‖ = 1) :
    let e0 : Euc[m + 1] := EuclideanSpace.single 0 1
    let a := r * ‖x‖ + √(1 - r ^ 2) * g
    let b := √(1 - r ^ 2) * ‖y‖
    let t := a / √(a ^ 2 + b ^ 2)
    normalizeVec ((r * ‖x‖) • e0 + √(1 - r ^ 2) • WithLp.toLp 2 (Fin.cons g (‖y‖ • w).ofLp)) =
      t • e0 + √(1 - t ^ 2) • WithLp.toLp 2 (Fin.cons (0 : ℝ) w.ofLp) := by
  intro e0 a b t
  have hb : 0 < b := mul_pos (Real.sqrt_pos.mpr h1r) (norm_pos_iff.mpr hy)
  let R := √(a ^ 2 + b ^ 2)
  have hv : (r * ‖x‖) • e0 + √(1 - r ^ 2) • WithLp.toLp 2 (Fin.cons g (‖y‖ • w).ofLp) =
      WithLp.toLp 2 (Fin.cons a (b • w.ofLp)) := PiLp.ext fun i =>
    Fin.cases (by simp [e0, a]) (fun _ => by simp [e0, b, mul_assoc]) i
  have hnorm : ‖(r * ‖x‖) • e0 + √(1 - r ^ 2) • WithLp.toLp 2 (Fin.cons g (‖y‖ • w).ofLp)‖ = R := by
    rw [hv, EuclideanSpace.norm_eq, Fin.sum_univ_succ]
    simp [R, mul_pow, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq, hw]
  rw [normalizeVec, hnorm, hv, show √(1 - t ^ 2) = b / R by
    rw [show 1 - t ^ 2 = (b / R) ^ 2 by
      rw [div_pow, div_pow, Real.sq_sqrt (by positivity)]
      field_simp [(by positivity : a ^ 2 + b ^ 2 ≠ 0)]
      ring, Real.sqrt_sq (by positivity)]]
  exact PiLp.ext fun i => Fin.cases (by simp [e0, t, R, div_eq_inv_mul])
    (fun _ => by simp [e0, div_eq_inv_mul, mul_comm, mul_assoc]) i

private theorem gaussianSphericalOp_eq_integral_sphericalAvgOp_e0 {m : ℕ} (hm : 1 ≤ m) {r : ℝ}
    (hr : |r| < 1) {g : Euc[m + 1] → ℝ} (hgm : Measurable g)
    (hg_bd : ∃ B, ∀ x, |g (normalizeVec x)| ≤ B) :
    let e0 : Euc[m + 1] := EuclideanSpace.single 0 1
    gaussianSphericalOp (m + 1) r g e0 =
      ∫ t, sphericalAvgOp (m + 1) t g e0 ∂gaussianCorrLaw m r := by
  intro e0
  obtain ⟨B, hBg⟩ := hg_bd
  have h1r : 0 < 1 - r ^ 2 := by nlinarith [(abs_lt.mp hr).1, (abs_lt.mp hr).2]
  have hΨ := measurePreserving_stdGaussian_polar_split hm
  have hcons : Measurable fun y : Euc[m] =>
      WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) (0 : ℝ) y.ofLp) :=
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i =>
      Fin.cases measurable_const (fun j => (PiLp.continuous_apply 2 _ j).measurable) i)
  have hm_A : Measurable fun t : ℝ => sphericalAvgOp (m + 1) t g e0 := by
    simp_rw [sphericalAvgOp_eq_integral_of_map_e0 (u := e0) _ g
      (LinearIsometryEquiv.refl ℝ Euc[m + 1]) rfl]
    exact (hgm.comp (by fun_prop : Measurable fun p : ℝ × Euc[m] => p.1 • e0 + √(1 - p.1 ^ 2) •
      WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) (0 : ℝ) p.2.ofLp))).stronglyMeasurable
      |>.integral_prod_right'.measurable
  have hpull {h : Euc[m + 1] × Euc[m + 1] → ℝ} (hmeas : Measurable h) (hbd : ∀ p, |h p| ≤ B) :
      ∫ p, h p ∂((γE[m + 1]).prod (γE[m + 1])) = ∫ q, ∫ w,
        h (q.1, WithLp.toLp 2 (Fin.cons q.2.1 (‖q.2.2‖ • w).ofLp)) ∂sphereMeasure m
        ∂((γE[m + 1]).prod ((gaussianReal 0 1).prod (γE[m]))) := by
    rw [← hΨ.map_eq, integral_map hΨ.aemeasurable hmeas.aestronglyMeasurable]
    exact integral_prod _ (Integrable.of_bound
      (hmeas.comp hΨ.measurable).aestronglyMeasurable B (ae_of_all _ fun _ => hbd _))
  rw [gaussianSphericalOp_apply, gaussianCorrLaw,
    integral_map (measurable_gaussianCorrVal m r).aemeasurable hm_A.aestronglyMeasurable,
    hpull (h := fun p => g (normalizeVec ((r * ‖p.1‖) • e0 + √(1 - r ^ 2) • p.2)))
      (hgm.comp ((measurable_normalizeVec _).comp (by fun_prop))) (fun _ => hBg _),
    hpull (h := fun p => sphericalAvgOp (m + 1) (gaussianCorrVal m r p) g e0)
      (hm_A.comp (measurable_gaussianCorrVal m r)) fun p => by
        rw [sphericalAvgOp_succ]
        exact abs_integral_le_integral_abs.trans <| (integral_mono_of_nonneg (ae_of_all _ fun _ =>
          abs_nonneg _) (integrable_const B) ((ae_norm_eq_one_sphereMeasure hm).mono fun y hy => by
            simpa [normalizeVec, (norm_and_inner_sphericalAvgMap (abs_gaussianCorrVal_le_one m r p)
              (by simp [e0] : ‖e0‖ = 1) hy).1] using
              hBg (sphericalAvgMap m (gaussianCorrVal m r p) (e0, y)))).trans (by simp)]
  refine integral_congr_ae (((MeasureTheory.measurePreserving_snd.comp
    MeasureTheory.measurePreserving_snd).quasiMeasurePreserving.ae (ae_ne_zero_stdGaussian hm)).mono
      fun q hq => ?_)
  dsimp only [Function.comp_apply] at hq ⊢
  let a := r * ‖q.1‖ + √(1 - r ^ 2) * q.2.1
  let t := a / √(a ^ 2 + (√(1 - r ^ 2) * ‖q.2.2‖) ^ 2)
  have hsp (w : Euc[m]) (hw : ‖w‖ = 1) := normalizeVec_polar_split (x := q.1) (g := q.2.1) h1r hq hw
  symm
  rw [integral_congr_ae (g := fun _ => sphericalAvgOp (m + 1) t g e0)
      ((ae_norm_eq_one_sphereMeasure hm).mono fun w hw => by
        simp only [gaussianCorrVal, hsp w hw]
        simp [a, t, EuclideanSpace.inner_single_left]), integral_const, probReal_univ, one_smul,
    sphericalAvgOp_eq_integral_of_map_e0 (u := e0) t g (LinearIsometryEquiv.refl ℝ Euc[m + 1]) rfl]
  exact integral_congr_ae ((ae_norm_eq_one_sphereMeasure hm).mono fun w hw =>
    (congrArg g (hsp w hw)).symm)

/-- Mixture representation `S_r f (u) = ∫ t, A_t f u ∂gaussianCorrLaw m r` for measurable `f`
bounded on `S^m`, `1 ≤ m`, `|r| < 1`, and `‖u‖ = 1`. -/
theorem gaussianSphericalOp_eq_integral_sphericalAvgOp {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : |r| < 1)
    {f : Euc[m + 1] → ℝ} (hfm : Measurable f) (hf_bd : ∃ B, ∀ x, ‖x‖ = 1 → |f x| ≤ B)
    {u : Euc[m + 1]} (hu : ‖u‖ = 1) :
    gaussianSphericalOp (m + 1) r f u =
      ∫ t, sphericalAvgOp (m + 1) t f u ∂gaussianCorrLaw m r := by
  obtain ⟨B₀, hB₀⟩ := hf_bd
  obtain ⟨U, (hU : U (EuclideanSpace.single 0 1) = u)⟩ :=
    exists_linearIsometryEquiv_e0 (Nat.succ_pos m) hu
  rw [← hU, ← gaussianSphericalOp_comp_linearIsometryEquiv r f U (EuclideanSpace.single 0 1)]
  simp_rw [← sphericalAvgOp_comp_linearIsometryEquiv _ f U (by simp : ‖(EuclideanSpace.single 0 1 :
    Euc[m + 1])‖ = 1)]
  refine gaussianSphericalOp_eq_integral_sphericalAvgOp_e0 hm hr (hfm.comp U.continuous.measurable)
    ⟨max |f 0| B₀, fun x => ?_⟩
  rw [Function.comp_apply, show U (normalizeVec x) = normalizeVec (U x) by
    simp [normalizeVec, U.norm_map, map_smul]]
  by_cases hx : U x = 0
  · simp [hx, normalizeVec]
  · exact (hB₀ _ (norm_normalizeVec_of_ne_zero hx)).trans (le_max_right _ _)

/-- Eigenvalue action of `gaussianSphericalOp` on homogeneous harmonic polynomials:
`S_r P(u) = (∫ t, G_{k, m + 1}(t) ∂gaussianCorrLaw m r) * P(u)`. -/
theorem gaussianSphericalOp_harmonic {m k : ℕ} (hm : 1 ≤ m) {P : MvPolynomial (Fin (m + 1)) ℝ}
    (hP : P.IsHomogeneous k) (hPh : IsHarmonic P) {r : ℝ} (hr : |r| < 1)
    {u : Euc[m + 1]} (hu : ‖u‖ = 1) :
    gaussianSphericalOp (m + 1) r (fun x => MvPolynomial.eval x.ofLp P) u =
      (∫ t, sphericalGegenbauer (m + 1) k t ∂gaussianCorrLaw m r) * MvPolynomial.eval u.ofLp P := by
  rw [gaussianSphericalOp_eq_integral_sphericalAvgOp (f := fun x => MvPolynomial.eval x.ofLp P)
      hm hr ((MvPolynomial.continuous_eval P).comp (PiLp.continuous_ofLp 2 _)).measurable
      ⟨∑ α ∈ P.support, |P.coeff α|, fun _ hx => abs_eval_le_of_norm_le_one P hx.le⟩ hu,
    integral_congr_ae ((ae_abs_le_one_gaussianCorrLaw m r).mono fun t ht =>
      sphericalAvgOp_harmonic hm hP hPh ht hu), integral_mul_const]

private theorem polar_ratio_bounds {a b y g r s T : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : |r| ≤ 1) (hs2 : s ^ 2 = 1 - r ^ 2) (hT : |T| ≤ 1) (hbT : b * T = r * a + s * g)
    (hb2 : b ^ 2 = r ^ 2 * a ^ 2 + s ^ 2 * y ^ 2 + 2 * r * s * (a * g)) :
    (T - r) ^ 2 ≤ 64 * ((a ^ 2 - 1) ^ 2 + (y ^ 2 - 1) ^ 2 + (a ^ 2 + 1) * g ^ 2) ∧
      |(T - r) - ((r / 2) * (1 - r ^ 2) * ((a ^ 2 - 1) - (y ^ 2 - 1)) +
        (-r ^ 2 * s * a + s) * g)| ≤
          36 * ((a ^ 2 - 1) ^ 2 + (y ^ 2 - 1) ^ 2 + (a ^ 2 + 1) * g ^ 2) := by
  have hrl := abs_le.mp hr
  have hTl := abs_le.mp hT
  have hr2 : r ^ 2 ≤ 1 := by nlinarith
  have hml {c x : ℝ} (hc : c ≤ 1) (hx : 0 ≤ x) : c * x ≤ x := mul_le_of_le_one_left hx hc
  have h3sq {u v w : ℝ} : (u + v + w) ^ 2 ≤ 3 * (u ^ 2 + v ^ 2 + w ^ 2) := by
    nlinarith [sq_nonneg (u - v), sq_nonneg (v - w), sq_nonneg (w - u)]
  have hsq : (T - r) ^ 2 ≤ 16 * ((a - 1) ^ 2 + (b - 1) ^ 2 + g ^ 2) := by
    by_cases hlow : b ≤ 1 / 2
    · nlinarith [sq_nonneg (a - 1), sq_nonneg g]
    · have h1 := h3sq (u := r * (a - 1)) (v := -r * (b - 1)) (w := s * g)
      rw [show r * (a - 1) + -r * (b - 1) + s * g = b * (T - r) by linear_combination -hbT] at h1
      nlinarith [hml hr2 (sq_nonneg (a - 1)), hml hr2 (sq_nonneg (b - 1)),
        hml (show s ^ 2 ≤ 1 by nlinarith) (sq_nonneg g),
        mul_le_mul_of_nonneg_right (show (1 / 4 : ℝ) ≤ b ^ 2 by nlinarith) (sq_nonneg (T - r))]
  have hq : (a - 1) ^ 2 + (b - 1) ^ 2 + g ^ 2 ≤
      4 * ((a ^ 2 - 1) ^ 2 + (y ^ 2 - 1) ^ 2 + (a ^ 2 + 1) * g ^ 2) := by
    have h1 := h3sq (u := r ^ 2 * (a ^ 2 - 1)) (v := s ^ 2 * (y ^ 2 - 1)) (w := 2 * r * s * (a * g))
    rw [show r ^ 2 * (a ^ 2 - 1) + s ^ 2 * (y ^ 2 - 1) + 2 * r * s * (a * g) = b ^ 2 - 1 by
      linear_combination -hb2 - hs2] at h1
    nlinarith [hml (show r ^ 4 ≤ 1 by nlinarith) (sq_nonneg (a ^ 2 - 1)),
      hml (show s ^ 4 ≤ 1 by nlinarith) (sq_nonneg (y ^ 2 - 1)),
      hml (show 4 * r ^ 2 * s ^ 2 ≤ 1 by nlinarith [sq_nonneg (2 * r ^ 2 - 1)])
        (mul_nonneg (sq_nonneg a) (sq_nonneg g)), mul_nonneg (sq_nonneg (a - 1)) ha,
      mul_nonneg (sq_nonneg (b - 1)) hb, sq_nonneg (a - 1), sq_nonneg (b - 1), sq_nonneg g]
  rw [show (T - r) - ((r / 2) * (1 - r ^ 2) * ((a ^ 2 - 1) - (y ^ 2 - 1)) +
      (-r ^ 2 * s * a + s) * g) = (r / 2) * ((b - 1) ^ 2 - (a - 1) ^ 2) + (T - r) * (1 - b) by
    linear_combination hbT - (r / 2) * (hb2 + y ^ 2 * hs2)]
  refine ⟨by linarith, abs_le.mpr ⟨?_, ?_⟩⟩ <;> nlinarith [sq_nonneg (a - 1),
    sq_nonneg (b - 1), sq_nonneg ((T - r) + (1 - b)), sq_nonneg ((T - r) - (1 - b))]

private theorem stdGaussian_corr_fluctuation_moments (m : ℕ) (r : ℝ) :
    let nR : ℝ := ((m + 1 : ℕ) : ℝ)
    let s := √(1 - r ^ 2)
    let X (u : Euc[m + 1]) := ‖u‖ ^ 2 / nR - 1
    let fL (u : Euc[m + 1]) := -r ^ 2 * s * (‖u‖ / √nR) + s
    let fQ (u : Euc[m + 1]) := ‖u‖ ^ 2 / nR + 1
    let g1 (v : Euc[m + 1]) := v 0 / √nR
    let g2 (v : Euc[m + 1]) := v 0 ^ 2 / nR
    let L := fun p : Euc[m + 1] × Euc[m + 1] => (r / 2) * (1 - r ^ 2) * (X p.1 - X p.2) +
      fL p.1 * g1 p.2
    let Q := fun p : Euc[m + 1] × Euc[m + 1] => X p.1 ^ 2 + X p.2 ^ 2 + fQ p.1 * g2 p.2
    (Integrable L ((γE[m + 1]).prod (γE[m + 1])) ∧
        ∫ p, L p ∂((γE[m + 1]).prod (γE[m + 1])) = 0) ∧
      (Integrable Q ((γE[m + 1]).prod (γE[m + 1])) ∧
        ∫ p, Q p ∂((γE[m + 1]).prod (γE[m + 1])) = 6 / nR) := by
  intro nR s X fL fQ g1 g2 L Q
  obtain ⟨hn1i, h2, h1i, _, h2qi, h2qe⟩ := stdGaussian_norm_sq_moments (d := m + 1) (Nat.succ_pos m)
  obtain ⟨hmem0, hg1e, hg2e⟩ := stdGaussian_inner_unit_moments
    (u := (EuclideanSpace.single 0 1 : Euc[m + 1])) (by simp)
  simp only [EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul]
    at hmem0 hg1e hg2e
  have h2i := integrable_norm_pow_stdGaussian (E := Euc[m + 1]) 2
  let μ := (γE[m + 1]).prod (γE[m + 1])
  have hL1 : Integrable (fun p => (r / 2) * (1 - r ^ 2) * (X p.1 - X p.2)) μ :=
    ((h1i.comp_fst _).sub (h1i.comp_snd _)).const_mul _
  have hL2 : Integrable (fun p => fL p.1 * g1 p.2) μ := (((hn1i.div_const √nR).const_mul _).add
    (integrable_const s)).mul_prod ((hmem0.integrable one_le_two).div_const √nR)
  have hQ12 : Integrable (fun p => X p.1 ^ 2 + X p.2 ^ 2) μ :=
    (h2qi.comp_fst _).add (h2qi.comp_snd _)
  have hQ3 : Integrable (fun p => fQ p.1 * g2 p.2) μ :=
    ((h2i.div_const nR).add (integrable_const 1)).mul_prod (hmem0.integrable_sq.div_const nR)
  refine ⟨⟨hL1.add hL2, ?_⟩, ⟨hQ12.add hQ3, ?_⟩⟩
  · rw [integral_add hL1 hL2, integral_const_mul, integral_sub (h1i.comp_fst _) (h1i.comp_snd _),
      integral_fun_fst X, integral_fun_snd X, integral_prod_mul fL g1]
    simp [g1, integral_div, hg1e]
  · rw [integral_add hQ12 hQ3, integral_add (h2qi.comp_fst _) (h2qi.comp_snd _),
      integral_fun_fst (fun u => X u ^ 2), integral_fun_snd (fun u => X u ^ 2), h2qe,
      integral_prod_mul fQ g2, integral_add (h2i.div_const nR) (integrable_const 1), integral_div,
      h2, integral_const]
    simp only [nR, g2, integral_div, hg2e, probReal_univ, smul_eq_mul, one_mul, mul_one,
      div_self (by positivity : ((m + 1 : ℕ) : ℝ) ≠ 0)]
    ring

/-- **Concentration of `gaussianCorrLaw m r`** around `r` (`|r| ≤ 1`):
`E[(T - r)²] ≤ 2040 / (m + 1)` and `|E[T - r]| ≤ 480 / (m + 1)`. -/
theorem gaussianCorrLaw_concentration (m : ℕ) {r : ℝ} (hr : |r| ≤ 1) :
    (∫ t, (t - r) ^ 2 ∂gaussianCorrLaw m r ≤ 2040 / ((m + 1 : ℕ) : ℝ)) ∧
    (|∫ t, (t - r) ∂gaussianCorrLaw m r| ≤ 480 / ((m + 1 : ℕ) : ℝ)) := by
  let nR : ℝ := ((m + 1 : ℕ) : ℝ)
  let s := √(1 - r ^ 2)
  have hn0 : 0 < nR := by positivity
  have hs2 : s ^ 2 = 1 - r ^ 2 := Real.sq_sqrt (by nlinarith [(abs_le.mp hr).1, (abs_le.mp hr).2])
  have hΦm := measurable_gaussianCorrVal m r
  obtain ⟨hL, hQ⟩ := stdGaussian_corr_fluctuation_moments m r
  have hpt (p : Euc[m + 1] × Euc[m + 1]) := by
    let e0 : Euc[m + 1] := EuclideanSpace.single 0 1
    let v : Euc[m + 1] := (r * ‖p.1‖) • e0 + s • p.2
    have hbT : (‖v‖ / √nR) * gaussianCorrVal m r p = r * (‖p.1‖ / √nR) + s * (p.2 0 / √nR) := by
      rw [div_mul_eq_mul_div, show ‖v‖ * gaussianCorrVal m r p = ⟪e0, v⟫ by
          by_cases h0 : v = 0
          · simp [gaussianCorrVal, v, h0]
          · rw [gaussianCorrVal, normalizeVec, real_inner_smul_right, ← mul_assoc,
              mul_inv_cancel₀ (norm_ne_zero_iff.mpr h0), one_mul],
        show ⟪e0, v⟫ = r * ‖p.1‖ + s * p.2 0 by
          simp [v, inner_add_right, e0, EuclideanSpace.inner_single_left]]
      ring
    have hb2 : (‖v‖ / √nR) ^ 2 = r ^ 2 * (‖p.1‖ / √nR) ^ 2 + s ^ 2 * (‖p.2‖ / √nR) ^ 2 +
        2 * r * s * ((‖p.1‖ / √nR) * (p.2 0 / √nR)) := by
      simp only [v, div_pow, ← mul_div_mul_comm, Real.mul_self_sqrt hn0.le, Real.sq_sqrt hn0.le,
        norm_add_sq_real, norm_smul, Real.norm_eq_abs, show ‖e0‖ = 1 by simp [e0], mul_one, mul_pow,
        sq_abs, real_inner_smul_left, real_inner_smul_right,
        show ⟪e0, p.2⟫ = p.2 0 by simp [e0, EuclideanSpace.inner_single_left]]
      ring
    simpa only [div_pow, Real.sq_sqrt hn0.le] using polar_ratio_bounds (by positivity)
      (by positivity) hr hs2 (abs_gaussianCorrVal_le_one m r p) hbT hb2
  rw [gaussianCorrLaw, integral_map hΦm.aemeasurable (by fun_prop),
    integral_map hΦm.aemeasurable (by fun_prop)]
  refine ⟨((integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (hQ.1.const_mul 64)
      (ae_of_all _ fun p => (hpt p).1)).trans_eq
      (by rw [integral_const_mul, hQ.2, mul_div_assoc'])).trans
      (div_le_div_of_nonneg_right (by norm_num) hn0.le), ?_⟩
  have hle := ((abs_integral_le_integral_abs.trans <| integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _) (hQ.1.const_mul 36)
    (ae_of_all _ fun p => (hpt p).2)).trans_eq
    (by rw [integral_const_mul, hQ.2, mul_div_assoc'])).trans
    (div_le_div_of_nonneg_right (by norm_num : (36 * 6 : ℝ) ≤ 480) hn0.le)
  rwa [integral_sub (f := fun p => gaussianCorrVal m r p - r) (Integrable.of_bound
    (hΦm.sub measurable_const).aestronglyMeasurable 2 (ae_of_all _ fun p =>
      (abs_sub _ _).trans (by linarith [abs_gaussianCorrVal_le_one m r p]))) hL.1,
    hL.2, sub_zero] at hle

/-! ### Uniform eigenvalue proximity, `L²` operator proximity, and headline RHC theorems -/

private theorem abs_pow_sub_linear_le {b t r : ℝ} (ht0 : 0 ≤ t) (htb : t ≤ b)
    (hr0 : 0 ≤ r) (hrb : r ≤ b) (k : ℕ) :
    0 ≤ t ^ (k + 2) - r ^ (k + 2) - ((k : ℝ) + 2) * r ^ (k + 1) * (t - r) ∧
      t ^ (k + 2) - r ^ (k + 2) - ((k : ℝ) + 2) * r ^ (k + 1) * (t - r) ≤
        ((k : ℝ) + 2) ^ 2 * b ^ k * (t - r) ^ 2 := by
  induction k with
  | zero => simp only [Nat.cast_zero, zero_add, pow_zero, pow_one, mul_one]
            exact ⟨by nlinarith [sq_nonneg (t - r)], by nlinarith [sq_nonneg (t - r)]⟩
  | succ k ih =>
    rw [show t ^ (k + 1 + 2) - r ^ (k + 1 + 2) - (((k + 1 : ℕ) : ℝ) + 2) * r ^ (k + 1 + 1) *
        (t - r) = t * (t ^ (k + 2) - r ^ (k + 2) - ((k : ℝ) + 2) * r ^ (k + 1) * (t - r)) +
          ((k : ℝ) + 2) * r ^ (k + 1) * (t - r) ^ 2 by
      push_cast [pow_succ]
      ring]
    refine ⟨add_nonneg (mul_nonneg ht0 ih.1) (by positivity), ?_⟩
    have hb : 0 ≤ b := ht0.trans htb
    simp only [Nat.cast_add, Nat.cast_one, pow_succ' b k]
    linarith [mul_le_mul htb ih.2 ih.1 hb, mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hr0 hrb (k + 1)).trans_eq (pow_succ' b k))
        (by positivity : (0 : ℝ) ≤ (k : ℝ) + 2)) (sq_nonneg (t - r)),
      show (0 : ℝ) ≤ ((k : ℝ) + 3) * (b * b ^ k * (t - r) ^ 2) by positivity]

private theorem abs_sphericalGegenbauer_sub_linear_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ C₁ M₁ K : ℝ, 0 ≤ C₁ ∧ 0 ≤ M₁ ∧ 0 ≤ K ∧
      (∀ k : ℕ, ((k : ℝ) + 2) * r ^ (k + 1) ≤ M₁) ∧
      ∀ m : ℕ, 1 ≤ m → ∀ k : ℕ, ∀ t : ℝ, |t| ≤ 1 →
        |(sphericalGegenbauer (m + 1) (k + 2) t - sphericalGegenbauer (m + 1) (k + 2) r) -
          ((k : ℝ) + 2) * r ^ (k + 1) * (t - r)| ≤
          C₁ / ((m + 1 : ℕ) : ℝ) + K * (t - r) ^ 2 := by
  rcases eq_or_lt_of_le hr0 with rfl | hrpos
  · refine ⟨4, 0, 1, by norm_num, le_rfl, zero_le_one, fun _ => by simp, fun m hm k t ht => ?_⟩
    have h1m : 2 / (m : ℝ) ≤ 4 / ((m + 1 : ℕ) : ℝ) := (div_le_div_iff₀ (by positivity)
      (by positivity)).mpr (by cast_linarith)
    simp only [zero_pow (Nat.succ_ne_zero k), mul_zero, zero_mul, sub_zero, one_mul]
    refine (abs_sub _ _).trans ?_
    linarith [show (1 : ℝ) / m + 1 / m = 2 / m by ring,
      abs_sphericalGegenbauer_zero_le hm (by omega : 1 ≤ k + 2),
      abs_sphericalGegenbauer_le_sq_add_inv hm (by omega : 2 ≤ k + 2) ht,
      div_le_div_of_nonneg_right (sub_le_self 1 (sq_nonneg t)) (Nat.cast_nonneg m)]
  · set b : ℝ := (1 + r) / 2 with hb_def
    have hb : 0 < b ∧ b < 1 := ⟨by linarith, by linarith⟩
    set δ : ℝ := min (r / 2) ((1 - r) / 2) with hδ_def
    obtain ⟨C₁, hC₁, hG_unif⟩ := abs_sphericalGegenbauer_sub_pow_le_on_Icc
      (by positivity : 0 < r / 2) (by linarith : r / 2 ≤ b) hb.2
    set M₁ : ℝ := 1 / (-Real.log r) / r
    set M₂ : ℝ := 2 / (Real.log b) ^ 2 / b ^ 2
    set K : ℝ := max M₂ ((2 + 2 * M₁) / δ ^ 2)
    have hK0 : 0 ≤ K := (by positivity : 0 ≤ M₂).trans (le_max_left _ _)
    have hkr (k : ℕ) : ((k : ℝ) + 2) * r ^ (k + 1) ≤ M₁ := (le_div_iff₀ hrpos).mpr
      (by simpa [pow_succ, mul_assoc] using (pow_decay_bounds hrpos hr1 (k + 2)).1)
    have hk2b (k : ℕ) : ((k : ℝ) + 2) ^ 2 * b ^ k ≤ M₂ := (le_div_iff₀ (sq_pos_of_pos hb.1)).mpr
      (by simpa [pow_add, mul_assoc] using (pow_decay_bounds hb.1 hb.2 (k + 2)).2)
    refine ⟨2 * C₁, M₁, K, by positivity, (by positivity : (0 : ℝ) ≤ (0 + 2) * r ^ 1).trans
      (by simpa using hkr 0), hK0, hkr, fun m hm k t ht => ?_⟩
    let G := sphericalGegenbauer (m + 1) (k + 2)
    let c := ((k : ℝ) + 2) * r ^ (k + 1)
    by_cases hclose : |t - r| ≤ δ
    · have htI : t ∈ Set.Icc (r / 2) b :=
        ⟨by linarith [(abs_le.mp hclose).1, min_le_left (r / 2) ((1 - r) / 2)],
         by linarith [(abs_le.mp hclose).2, min_le_right (r / 2) ((1 - r) / 2)]⟩
      have htay := abs_pow_sub_linear_le (by linarith [htI.1]) htI.2 hrpos.le (by linarith) k
      rw [show (G t - G r) - c * (t - r) = ((G t - t ^ (k + 2)) - (G r - r ^ (k + 2))) +
        ((t ^ (k + 2) - r ^ (k + 2)) - c * (t - r)) by ring, mul_div_assoc]
      refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans ?_)
        ((abs_of_nonneg htay.1).trans_le (htay.2.trans (mul_le_mul_of_nonneg_right
          ((hk2b k).trans (le_max_left M₂ _)) (sq_nonneg _)))))
      linarith [hG_unif m hm t htI (k + 2), hG_unif m hm r ⟨by linarith, by linarith⟩ (k + 2)]
    · have hc2 : |c * (t - r)| ≤ 2 * M₁ := (abs_mul c _).trans_le (by
        nlinarith [abs_of_nonneg (by positivity : 0 ≤ c), show c ≤ M₁ from hkr k,
          show 0 ≤ c by positivity, abs_sub t r, abs_of_pos hrpos, abs_nonneg (t - r)])
      refine ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
        (abs_sphericalGegenbauer_le_one hm _ ht) (abs_sphericalGegenbauer_le_one hm _
          (abs_le.mpr ⟨by linarith, hr1.le⟩)))) hc2)).trans ?_
      have hδ0 : 0 < δ := lt_min (by positivity) (by linarith)
      linarith [mul_le_mul_of_nonneg_left (show δ ^ 2 ≤ (t - r) ^ 2 by
          nlinarith [lt_of_not_ge hclose, sq_abs (t - r)]) hK0,
        (div_le_iff₀ (sq_pos_of_pos hδ0)).mp (le_max_right M₂ ((2 + 2 * M₁) / δ ^ 2)),
        show 0 ≤ 2 * C₁ / ((m + 1 : ℕ) : ℝ) by positivity]

/-- **Uniform eigenvalue proximity** between `A_r` and `S_r` for `0 ≤ r < 1`:
`∃ C > 0, ∀ m ≥ 1, ∀ k, |G_{k, m + 1}(r) - E_T[G_{k, m + 1}(T)]| ≤ C / (m + 1)`. -/
theorem abs_sphericalGegenbauer_sub_gaussianEigenvalue_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ C > 0, ∀ m : ℕ, 1 ≤ m → ∀ k : ℕ,
      |sphericalGegenbauer (m + 1) k r -
        ∫ t, sphericalGegenbauer (m + 1) k t ∂gaussianCorrLaw m r| ≤ C / ((m + 1 : ℕ) : ℝ) := by
  obtain ⟨C₁, M₁, K, hC₁, hM₁, hK, hkr, hpt⟩ := abs_sphericalGegenbauer_sub_linear_le hr0 hr1
  refine ⟨max 480 (C₁ + M₁ * 480 + K * 2040), by positivity, fun m hm k => ?_⟩
  let ν := gaussianCorrLaw m r
  have hconc := gaussianCorrLaw_concentration m (abs_le.mpr ⟨by linarith, hr1.le⟩)
  have hae := ae_abs_le_one_gaussianCorrLaw m r
  have hId : Integrable (fun t : ℝ => t) ν := Integrable.of_bound (by fun_prop) 1 hae
  rcases k with _ | _ | k
  · simpa only [sphericalGegenbauer_zero, integral_const, probReal_univ, smul_eq_mul, mul_one,
      sub_self, abs_zero] using div_nonneg (by positivity : (0 : ℝ) ≤ max 480 _) (Nat.cast_nonneg _)
  · simp_rw [Nat.zero_add, sphericalGegenbauer_one]
    rw [abs_sub_comm, show (∫ t, t ∂ν) - r = ∫ t, (t - r) ∂ν by
      simp [integral_sub hId (integrable_const r)]]
    exact hconc.2.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  · refine le_trans ?_ (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
    let G := sphericalGegenbauer (m + 1) (k + 2)
    let c := ((k : ℝ) + 2) * r ^ (k + 1)
    change |G r - ∫ t, G t ∂ν| ≤ _
    have hGi : Integrable G ν := Integrable.of_bound (continuous_sphericalGegenbauer _
      _).aestronglyMeasurable 1 (hae.mono fun t ht => abs_sphericalGegenbauer_le_one hm _ ht)
    have hT2i : Integrable (fun t => (t - r) ^ 2) ν := Integrable.of_bound (by fun_prop) 4 <|
      hae.mono fun _ h => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (by nlinarith [abs_le.mp h])
    have hint := abs_integral_le_integral_abs.trans <| integral_mono_of_nonneg
      (g := fun t => C₁ / ((m + 1 : ℕ) : ℝ) + K * (t - r) ^ 2) (ae_of_all _ fun _ => abs_nonneg _)
      ((integrable_const _).add (hT2i.const_mul K)) (hae.mono fun t ht => hpt m hm k t ht)
    rw [integral_sub (f := fun t => G t - G r) (g := fun t => c * (t - r))
        (hGi.sub (integrable_const _)) ((hId.sub (integrable_const r)).const_mul c),
      integral_sub hGi (integrable_const _), integral_add (integrable_const _) (hT2i.const_mul K),
      integral_const, integral_const, integral_const_mul, integral_const_mul, probReal_univ,
      one_smul, one_smul] at hint
    rw [abs_sub_comm, add_div, add_div]
    linarith [abs_sub_abs_le_abs_sub ((∫ t, G t ∂ν) - G r) (c * ∫ t, (t - r) ∂ν),
      (abs_mul c _).trans_le ((mul_le_mul ((abs_of_nonneg (by positivity)).trans_le (hkr k))
        hconc.2 (abs_nonneg _) hM₁).trans_eq (mul_div_assoc' _ _ _)),
      (mul_le_mul_of_nonneg_left hconc.1 hK).trans_eq (mul_div_assoc' _ _ _)]

private theorem gaussianSphericalOp_harmonic_sum {m N : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : |r| < 1)
    {H : ℕ → MvPolynomial (Fin (m + 1)) ℝ}
    (hH : ∀ k ≤ N, (H k).IsHomogeneous k ∧ IsHarmonic (H k)) {u : Euc[m + 1]} (hu : ‖u‖ = 1) :
    gaussianSphericalOp (m + 1) r
        (fun v => ∑ k ∈ Finset.range (N + 1), MvPolynomial.eval v.ofLp (H k)) u =
      ∑ k ∈ Finset.range (N + 1),
        (∫ t, sphericalGegenbauer (m + 1) k t ∂gaussianCorrLaw m r) *
          MvPolynomial.eval u.ofLp (H k) := by
  have hm_p : Measurable fun p : Euc[m + 1] × Euc[m + 1] =>
      normalizeVec ((r * ‖p.1‖) • u + √(1 - r ^ 2) • p.2) :=
    (measurable_normalizeVec _).comp (by fun_prop)
  have hint (k : ℕ) : Integrable (fun p : Euc[m + 1] × Euc[m + 1] =>
      MvPolynomial.eval (normalizeVec ((r * ‖p.1‖) • u + √(1 - r ^ 2) • p.2)).ofLp (H k))
      ((γE[m + 1]).prod (γE[m + 1])) :=
    Integrable.of_bound
      (((MvPolynomial.continuous_eval (H k)).comp (PiLp.continuous_ofLp 2 _)).measurable.comp
        hm_p).aestronglyMeasurable (∑ α ∈ (H k).support, |(H k).coeff α|)
      (ae_of_all _ fun p => abs_eval_le_of_norm_le_one (H k) <| by
        by_cases h0 : (r * ‖p.1‖) • u + √(1 - r ^ 2) • p.2 = 0
        · simp [h0, normalizeVec]
        · exact (norm_normalizeVec_of_ne_zero h0).le)
  rw [gaussianSphericalOp_apply, integral_finsetSum _ fun k _ => hint k]
  exact Finset.sum_congr rfl fun k hk =>
    (gaussianSphericalOp_apply (m + 1) r (fun x => MvPolynomial.eval x.ofLp (H k)) u).symm.trans <|
      gaussianSphericalOp_harmonic hm (hH k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).1
        (hH k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).2 hr hu

/-- **Uniform `L²` operator proximity** between `sphericalAvgOp` and `gaussianSphericalOp`:
for every `r ∈ (-1, 1)`, `∃ C > 0, ∀ n ≥ 2, ∀ f ∈ L²(S^{n - 1})`,
`‖A_r f - S_{|r|} f^{[r]}‖₂ ≤ (C / n) ‖f‖₂`. -/
theorem sphericalAvgOp_sub_gaussianSphericalOp_L2_le {r : ℝ} (hr : |r| < 1) :
    ∃ C > 0, ∀ n : ℕ, 2 ≤ n → ∀ f : Euc[n] → ℝ,
      MemLp f 2 (sphereMeasure n) →
      lpMean (sphereMeasure n) 2
          (fun u => sphericalAvgOp n r f u - gaussianSphericalOp n |r| (antipodalFlip r f) u) ≤
        (C / (n : ℝ)) * lpMean (sphereMeasure n) 2 f := by
  obtain ⟨C, hC, hspec⟩ := abs_sphericalGegenbauer_sub_gaussianEigenvalue_le (abs_nonneg r) hr
  refine ⟨C, hC, fun n hn f hf => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  rw [show (fun u => sphericalAvgOp (m + 1) r f u -
        gaussianSphericalOp (m + 1) |r| (antipodalFlip r f) u) =
      fun u => sphericalAvgOp (m + 1) |r| (antipodalFlip r f) u -
        gaussianSphericalOp (m + 1) |r| (antipodalFlip r f) u from
      funext fun u => by rw [sphericalAvgOp_eq_abs_antipodalFlip], ← lpMean_antipodalFlip r 2 f]
  have habs : |(|r|)| ≤ 1 := by simpa using hr.le
  let T (h : Euc[m + 1] → ℝ) (u : Euc[m + 1]) : ℝ :=
    sphericalAvgOp (m + 1) |r| h u - gaussianSphericalOp (m + 1) |r| h u
  refine spectral_L2_bound_of_eigenvalue_bound (T := T)
    (μ := fun k => sphericalGegenbauer (m + 1) k |r| -
      ∫ t, sphericalGegenbauer (m + 1) k t ∂gaussianCorrLaw m |r|)
    (C := C / ((m + 1 : ℕ) : ℝ)) (M := 2)
    (fun k => hspec m hm k)
    (fun h hh => (memLp_two_sphericalAvgOp hm habs hh).1.sub
      (memLp_two_gaussianSphericalOp (by omega) habs hh).1)
    (fun a b ha hb => ?_) (fun N H hH => ?_) (memLp_antipodalFlip r hf)
  · have hS_sub : (fun u => gaussianSphericalOp (m + 1) |r| a u -
          gaussianSphericalOp (m + 1) |r| b u) =ᵐ[sphereMeasure (m + 1)]
        gaussianSphericalOp (m + 1) |r| (a - b) := by
      simpa only [← gaussianSphericalOp_apply] using
        (kernel_sub_ae (measurePreserving_gaussianSphericalMap (n := m + 1) (by omega) habs)
          (ha.integrable one_le_two) (hb.integrable one_le_two)).symm
    have htri := lpMean_two_add_le
      (f := fun u => sphericalAvgOp (m + 1) |r| a u - sphericalAvgOp (m + 1) |r| b u)
      (g := fun u => -(gaussianSphericalOp (m + 1) |r| a u - gaussianSphericalOp (m + 1) |r| b u))
      ((memLp_two_sphericalAvgOp hm habs ha).1.sub (memLp_two_sphericalAvgOp hm habs hb).1)
      ((memLp_two_gaussianSphericalOp (by omega) habs ha).1.sub
        (memLp_two_gaussianSphericalOp (by omega) habs hb).1).neg
    have hA : lpMean (sphereMeasure (m + 1)) 2
        (fun u => sphericalAvgOp (m + 1) |r| a u - sphericalAvgOp (m + 1) |r| b u) ≤
        lpMean (sphereMeasure (m + 1)) 2 (a - b) := by
      rw [lpMean_two, integral_congr_ae (((sphericalAvgOp_sub_ae hm habs (ha.integrable one_le_two)
        (hb.integrable one_le_two)).symm).mono fun _ hx => congrArg (· ^ 2) hx), ← lpMean_two]
      exact (memLp_two_sphericalAvgOp hm habs (ha.sub hb)).2
    have hS : lpMean (sphereMeasure (m + 1)) 2
        (fun u => -(gaussianSphericalOp (m + 1) |r| a u - gaussianSphericalOp (m + 1) |r| b u)) ≤
        lpMean (sphereMeasure (m + 1)) 2 (a - b) := by
      rw [lpMean_two, integral_congr_ae (g := fun u =>
        gaussianSphericalOp (m + 1) |r| (a - b) u ^ 2) (hS_sub.mono fun _ hx => by
          dsimp only at hx ⊢
          rw [neg_sq, hx]), ← lpMean_two]
      exact (memLp_two_gaussianSphericalOp (by omega) habs (ha.sub hb)).2
    rw [show (fun u => T a u - T b u) = fun u =>
        (sphericalAvgOp (m + 1) |r| a u - sphericalAvgOp (m + 1) |r| b u) +
          -(gaussianSphericalOp (m + 1) |r| a u - gaussianSphericalOp (m + 1) |r| b u) from
        funext fun _ => by
          dsimp only [T]
          ring]
    change lpMean (sphereMeasure (m + 1)) 2 _ ≤ 2 * lpMean (sphereMeasure (m + 1)) 2 (a - b)
    linarith
  · filter_upwards [ae_norm_eq_one_sphereMeasure (by omega)] with u hu
    dsimp only [T]
    rw [sphericalAvgOp_harmonic_sum hm habs hH hu,
      gaussianSphericalOp_harmonic_sum hm (by simpa using hr) hH hu, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- Intermediate two-function spherical reverse hypercontractivity bound (following
[GuruswamiLi2025, Theorem 3.5] and [GuruswamiLi2026, Theorem 2.8]): for every `r ∈ (-1, 1)`, there
exists `C > 0` such that for all `n ≥ 2`, `0 < p ≤ 1 - |r|`, and measurable nonnegative
`f, g ∈ L²(S^{n - 1})`,
`‖f‖_p ‖g‖_p - (C / n) ‖f‖₂ ‖g‖₂ ≤ ∫ u, f u * A_r g u ∂sphereMeasure n`. -/
theorem spherical_two_function_reverseHC {r : ℝ} (hr : |r| < 1) :
    ∃ C > 0, ∀ n : ℕ, 2 ≤ n → ∀ p : ℝ, 0 < p → p ≤ 1 - |r| →
      ∀ f g : Euc[n] → ℝ, Measurable f → Measurable g → (∀ u, 0 ≤ f u) → (∀ u, 0 ≤ g u) →
        MemLp f 2 (sphereMeasure n) → MemLp g 2 (sphereMeasure n) →
        lpMean (sphereMeasure n) p f * lpMean (sphereMeasure n) p g -
            (C / (n : ℝ)) * lpMean (sphereMeasure n) 2 f * lpMean (sphereMeasure n) 2 g ≤
          ∫ u, f u * sphericalAvgOp n r g u ∂sphereMeasure n := by
  obtain ⟨C, hC, hprox⟩ := sphericalAvgOp_sub_gaussianSphericalOp_L2_le hr
  refine ⟨C, hC, fun n hn p hp0 hpr f g hfm hgm hf hg hf2 hg2 => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have hrhc := gaussianSphericalOp_two_function_reverseHC_antipodal (by omega) hp0 hpr hfm hgm hf hg
    hf2 hg2
  have hS2 := (memLp_two_gaussianSphericalOp (by omega) (r := |r|) (by simpa using hr.le)
    (memLp_antipodalFlip r hg2)).1
  have hdiff_mem : MemLp (fun u => sphericalAvgOp (m + 1) r g u -
      gaussianSphericalOp (m + 1) |r| (antipodalFlip r g) u) 2 (sphereMeasure (m + 1)) :=
    (memLp_two_sphericalAvgOp hm hr.le hg2).1.sub hS2
  have hcs := (abs_integral_mul_le_lpMean_two hf2 hdiff_mem).trans
    (mul_le_mul_of_nonneg_left (hprox (m + 1) (by omega) g hg2) (lpMean_nonneg _ _ _))
  have hiS : Integrable (fun u => f u * gaussianSphericalOp (m + 1) |r| (antipodalFlip r g) u)
      (sphereMeasure (m + 1)) := hf2.integrable_mul hS2
  have hiD : Integrable (fun u => f u * (sphericalAvgOp (m + 1) r g u -
      gaussianSphericalOp (m + 1) |r| (antipodalFlip r g) u)) (sphereMeasure (m + 1)) :=
    hf2.integrable_mul hdiff_mem
  have hsplit : ∫ u, f u * sphericalAvgOp (m + 1) r g u ∂sphereMeasure (m + 1) =
      (∫ u, f u * gaussianSphericalOp (m + 1) |r| (antipodalFlip r g) u ∂sphereMeasure (m + 1)) +
        ∫ u, f u * (sphericalAvgOp (m + 1) r g u -
          gaussianSphericalOp (m + 1) |r| (antipodalFlip r g) u) ∂sphereMeasure (m + 1) := by
    rw [← integral_add hiS hiD]
    exact integral_congr_ae (ae_of_all _ fun _ => by ring)
  rw [hsplit]
  linarith [(abs_le.mp hcs).1]

/-- Intermediate density sphere Frankl-Rödl bound (following [GuruswamiLi2025, Theorem 4.3]): for
every `r ∈ (-1, 1)`, there exists `C > 0` such that for all `m ≥ 1`, `0 < p ≤ 1 - |r|`, and
measurable sets `A, B ⊆ S^m`,
`σ(A)^{1/p} σ(B)^{1/p} - C / (m + 1) ≤ sphericalPairMeasure m r (A ×ˢ B)`. -/
theorem density_sphere_frankl_rodl {r : ℝ} (hr : |r| < 1) :
    ∃ C > 0, ∀ m : ℕ, 1 ≤ m → ∀ p : ℝ, 0 < p → p ≤ 1 - |r| →
      ∀ A B : Set Euc[m + 1], MeasurableSet A → MeasurableSet B →
        (sphereMeasure (m + 1) A).toReal ^ (1 / p) * (sphereMeasure (m + 1) B).toReal ^ (1 / p) -
            C / ((m + 1 : ℕ) : ℝ) ≤
          (sphericalPairMeasure m r (A ×ˢ B)).toReal := by
  obtain ⟨C, hC, hrhc⟩ := spherical_two_function_reverseHC hr
  refine ⟨C, hC, fun m hm p hp0 hpr A B hA hB => ?_⟩
  let f : Euc[m + 1] → ℝ := A.indicator 1
  let g : Euc[m + 1] → ℝ := B.indicator 1
  have hf2 : MemLp f 2 (sphereMeasure (m + 1)) :=
    memLp_indicator_const 2 hA.nullMeasurableSet (1 : ℝ) (Or.inr (measure_ne_top _ _))
  have hg2 : MemLp g 2 (sphereMeasure (m + 1)) :=
    memLp_indicator_const 2 hB.nullMeasurableSet (1 : ℝ) (Or.inr (measure_ne_top _ _))
  have hlp2 (s : Set Euc[m + 1]) (hs : MeasurableSet s) :
      lpMean (sphereMeasure (m + 1)) 2 (s.indicator 1) ≤ 1 := by
    rw [lpMean_indicator_one (sphereMeasure (m + 1)) (by positivity) hs (measure_ne_top _ _)]
    exact Real.rpow_le_one (by positivity)
      (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)) (by positivity)
  have hmain := hrhc (m + 1) (by omega) p hp0 hpr f g (measurable_const.indicator hA)
    (measurable_const.indicator hB) (fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    (fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _) hf2 hg2
  have hpair : ∫ u, f u * sphericalAvgOp (m + 1) r g u ∂sphereMeasure (m + 1) =
      (sphericalPairMeasure m r (A ×ˢ B)).toReal := by
    rw [← integral_sphericalPairMeasure_mul hm hr.le hf2 hg2,
      show (fun q : Euc[m + 1] × Euc[m + 1] => f q.1 * g q.2) = (A ×ˢ B).indicator 1 from
        funext fun q => by by_cases h1 : q.1 ∈ A <;> by_cases h2 : q.2 ∈ B <;> simp [f, g, h1, h2],
      integral_indicator_one (hA.prod hB), Measure.real]
  rw [lpMean_indicator_one (sphereMeasure (m + 1)) hp0 hA (measure_ne_top _ _),
    lpMean_indicator_one (sphereMeasure (m + 1)) hp0 hB (measure_ne_top _ _),
    Measure.real, Measure.real, hpair] at hmain
  rw [one_div]
  have herr : (C / ((m + 1 : ℕ) : ℝ)) * lpMean (sphereMeasure (m + 1)) 2 f *
      lpMean (sphereMeasure (m + 1)) 2 g ≤ C / ((m + 1 : ℕ) : ℝ) := by
    rw [mul_assoc]
    exact mul_le_of_le_one_right (by positivity)
      ((mul_le_mul (hlp2 A hA) (hlp2 B hB) (lpMean_nonneg _ _ _) zero_le_one).trans_eq (mul_one 1))
  linarith

/-! ### Inline boundary checks -/

private example : ∃ C > 0, ∀ m : ℕ, 1 ≤ m → ∀ p : ℝ, 0 < p → p ≤ 1 / 2 →
    (sphereMeasure (m + 1) Set.univ).toReal ^ (1 / p) *
      (sphereMeasure (m + 1) Set.univ).toReal ^ (1 / p) - C / ((m + 1 : ℕ) : ℝ) ≤
      (sphericalPairMeasure m (1 / 2) (Set.univ ×ˢ Set.univ)).toReal := by
  obtain ⟨C, hC, h⟩ := density_sphere_frankl_rodl (r := 1 / 2) (by norm_num)
  refine ⟨C, hC, fun m hm p hp0 hp => h m hm p hp0 ?_ Set.univ Set.univ
    MeasurableSet.univ MeasurableSet.univ⟩
  norm_num
  linarith

private example : ∃ C > 0, ∀ n : ℕ, 2 ≤ n → ∀ p : ℝ, 0 < p → p ≤ 1 / 2 →
    ∀ f g : Euc[n] → ℝ, Measurable f → Measurable g → (∀ u, 0 ≤ f u) → (∀ u, 0 ≤ g u) →
      MemLp f 2 (sphereMeasure n) → MemLp g 2 (sphereMeasure n) →
      lpMean (sphereMeasure n) p f * lpMean (sphereMeasure n) p g -
          (C / (n : ℝ)) * lpMean (sphereMeasure n) 2 f * lpMean (sphereMeasure n) 2 g ≤
        ∫ u, f u * sphericalAvgOp n (-1 / 2) g u ∂sphereMeasure n := by
  obtain ⟨C, hC, h⟩ := spherical_two_function_reverseHC (r := -1 / 2) (by norm_num)
  refine ⟨C, hC, fun n hn p hp0 hp => h n hn p hp0 ?_⟩
  norm_num
  linarith

end Cslib.Probability.ReverseHypercontractivity
