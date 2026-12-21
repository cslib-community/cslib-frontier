/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Probability.Gaussian.Int
public import CslibFrontier.Privacy.DifferentialPrivacy.DiscreteLaplace
public import CslibFrontier.Privacy.DifferentialPrivacy.ZeroConcentrated
public import CslibFrontier.Probability.IID.Fintype

import CslibFrontier.Foundations.Probability.Gaussian.ShiftBounds
import CslibFrontier.Probability.PMF.Pointwise
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The discrete Gaussian mechanism for concentrated differential privacy

The discrete Gaussian distribution `N_ℤ(μ, σ²)` (`discreteGaussian`) gives each integer `x : ℤ`
mass proportional to `exp (-(x - μ)² / (2 σ²))` [CanonneKamathSteinke2020, Definition 1, eq. (1)].
In the width parameterization of `ZLattice.discreteGaussian` (`exp (-π ‖x - c‖² / s²)`), this
corresponds to `s = σ * √(2 π)`.

Completing the square in the Rényi power-ratio moment over any discrete `ℤ`-submodule `L` of a
finite-dimensional real inner product space `E` expresses `renyiMoment α` between two
lattice-centered discrete Gaussians `D_{L, s, μ}` and `D_{L, s, ν}` (`μ, ν ∈ L`) as
`exp (π α (α - 1) ‖μ - ν‖² / s²) · gaussianMass L s (α • (μ - ν)) / gaussianMass L s 0`
(`renyiMoment_discreteGaussian_eq`). By `ZLattice.gaussianMass_le_gaussianMass_zero`
([MicciancioRegev2007, Lemma 2.9]; 1-D case [CanonneKamathSteinke2020, Lemma 6]), the normalizer
ratio is at most `1` and equals `1` whenever `α • (μ - ν) ∈ L`, giving the lattice Rényi divergence
bound (`renyiDiv_discreteGaussian_le`, `renyiDiv_discreteGaussian_eq`) and lattice zCDP mechanism
(`zeroConcentratedDP_discreteGaussian`) without requiring full rank or a `MeasurableSpace`.

Specializing to `ℤ ⊂ ℝ` (`ZLattice.intLatticeReal`) gives [CanonneKamathSteinke2020,
Proposition 5] (`renyiDiv_discreteGaussian_int_le`, `renyiDiv_discreteGaussian_int_eq`) and the
1-D discrete Gaussian zCDP mechanism [CanonneKamathSteinke2020, Theorem 4]
(`zeroConcentratedDP_addNoise_discreteGaussian`,
`zeroConcentratedDP_addNoise_discreteGaussian_div`).
Multiplying Rényi moments across independent finite-indexed coordinates (`PMF.piFintype`) gives the
multivariate discrete Gaussian zCDP mechanism with weighted or isotropic `ℓ₂` sensitivity
[CanonneKamathSteinke2020, Theorem 14] (`zeroConcentratedDP_piFintype_discreteGaussian`,
`zeroConcentratedDP_piFintype_discreteGaussian_isotropic`). Scaling `ℤ` by `γ > 0` gives the
grid-supported discrete Gaussian `N_{γℤ}(μ, σ²)` (`discreteGaussianGrid`,
[CanonneKamathSteinke2020, §3.3, eqs. (46)–(47)]) and its zCDP guarantee
(`zeroConcentratedDP_discreteGaussianGrid`), covering dyadic grids `2⁻ᵏ • ℤ`.

Completing the square in the moment generating function over any discrete lattice `L` also gives
the sub-Gaussian MGF bound (`tsum_discreteGaussian_mul_exp_inner_le`), directional Chernoff tail
(`discreteGaussian_inner_ge_le`), and directional second-moment bound
(`tsum_discreteGaussian_mul_inner_sq_le`). Specializing to `ZLattice.discreteGaussianInt` and
`discreteGaussian` yields the MGF bound [CanonneKamathSteinke2020, Lemma 16]
(`discreteGaussian_mgf_le`), zero mean (`discreteGaussian_mean`), variance bound
(`discreteGaussian_second_moment_le`), and sub-Gaussian tails [CanonneKamathSteinke2020,
Corollary 17] (`discreteGaussianInt_toOuterMeasure_Ici_le`,
`discreteGaussian_toOuterMeasure_Ici_le`, `discreteGaussian_toOuterMeasure_abs_ge_le`,
`addNoise_discreteGaussian_toOuterMeasure_abs_sub_le`).

As in `DiscreteLaplace`, these are ideal laws (`PMF ℤ`, `PMF (ι → ℤ)`, `PMF ℝ`); exact finite-bit
sampling algorithms are not modelled here.

## Main definitions

* `Cslib.Privacy.discreteGaussian`: the 1-D discrete Gaussian `N_ℤ(μ, σ²)` on `ℤ`
  [CanonneKamathSteinke2020, Definition 1, eq. (1)].
* `Cslib.Privacy.discreteGaussianGrid`: the scaled-grid discrete Gaussian `N_{γℤ}(μ, σ²)` on `ℝ`
  [CanonneKamathSteinke2020, §3.3, eqs. (46)–(47)].

## Main results

* `Cslib.Privacy.renyiMoment_discreteGaussian_eq`, `Cslib.Privacy.renyiDiv_discreteGaussian_le`,
  `Cslib.Privacy.renyiDiv_discreteGaussian_eq`, `Cslib.Privacy.zeroConcentratedDP_discreteGaussian`:
  exact Rényi moment, Rényi divergence bound/equality, and zCDP on arbitrary discrete lattices `L`.
* `Cslib.Privacy.renyiDiv_discreteGaussian_int_le`,
  `Cslib.Privacy.renyiDiv_discreteGaussian_int_eq`: 1-D discrete Gaussian Rényi divergence bound
  and equality condition [CanonneKamathSteinke2020, Proposition 5, eq. (2)].
* `Cslib.Privacy.zeroConcentratedDP_addNoise_discreteGaussian`,
  `Cslib.Privacy.zeroConcentratedDP_addNoise_discreteGaussian_div`: 1-D discrete Gaussian zCDP
  mechanism [CanonneKamathSteinke2020, Theorem 4].
* `Cslib.Privacy.zeroConcentratedDP_piFintype_discreteGaussian`,
  `Cslib.Privacy.zeroConcentratedDP_piFintype_discreteGaussian_isotropic`: multivariate discrete
  Gaussian zCDP mechanism with weighted and isotropic `ℓ₂` sensitivity
  [CanonneKamathSteinke2020, Theorem 14].
* `Cslib.Privacy.renyiDiv_discreteGaussianGrid_le`,
  `Cslib.Privacy.zeroConcentratedDP_discreteGaussianGrid`: scaled-grid discrete Gaussian Rényi
  divergence and zCDP [CanonneKamathSteinke2020, §3.3, eqs. (46)–(47)].
* `Cslib.Privacy.tsum_discreteGaussian_mul_exp_inner_le`,
  `Cslib.Privacy.discreteGaussian_inner_ge_le`,
  `Cslib.Privacy.tsum_discreteGaussian_mul_inner_sq_le`: lattice sub-Gaussian MGF, directional
  Chernoff tail, and directional second-moment bound.
* `Cslib.Privacy.discreteGaussianInt_mgf_le`,
  `Cslib.Privacy.discreteGaussianInt_toOuterMeasure_Ici_le`,
  `Cslib.Privacy.discreteGaussianInt_toOuterMeasure_abs_ge_le`: MGF and sub-Gaussian tails for
  `ZLattice.discreteGaussianInt`.
* `Cslib.Privacy.discreteGaussian_mgf_le`, `Cslib.Privacy.discreteGaussian_mean`,
  `Cslib.Privacy.discreteGaussian_second_moment_le`,
  `Cslib.Privacy.discreteGaussian_toOuterMeasure_Ici_le`,
  `Cslib.Privacy.discreteGaussian_toOuterMeasure_abs_ge_le`,
  `Cslib.Privacy.addNoise_discreteGaussian_toOuterMeasure_abs_sub_le`: MGF, variance, and tail
  bounds for `N_ℤ(0, σ²)` [CanonneKamathSteinke2020, Lemma 16 and Corollary 17].

## References

* [C. L. Canonne, G. Kamath, and T. Steinke, *The Discrete Gaussian for Differential
  Privacy*][CanonneKamathSteinke2020]
* [D. Micciancio and O. Regev, *Worst-case to average-case reductions based on Gaussian
  measures*][MicciancioRegev2007]
-/

open ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

public section

namespace Cslib.Privacy

section LatticeRenyi

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem norm_sq_affine_comb (α : ℝ) (z μ ν : E) :
    ‖z - (α • μ + (1 - α) • ν)‖ ^ 2 =
      α * ‖z - μ‖ ^ 2 + (1 - α) * ‖z - ν‖ ^ 2 + α * (α - 1) * ‖μ - ν‖ ^ 2 := by
  have hcomb : z - (α • μ + (1 - α) • ν) = α • (z - μ) + (1 - α) • (z - ν) := by module
  have hdiff : (z - μ) - (z - ν) = -(μ - ν) := by abel
  have hnorm_diff : ‖(z - μ) - (z - ν)‖ ^ 2 = ‖μ - ν‖ ^ 2 := by rw [hdiff, norm_neg]
  rw [hcomb, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  have hsub := norm_sub_sq_real (z - μ) (z - ν)
  rw [hnorm_diff] at hsub
  nlinarith

private theorem gaussianWeight_renyi_term {s : ℝ} (hs : 0 < s) (α : ℝ) (z μ ν : E) :
    gaussianWeight s (z - μ) *
        (gaussianWeight s (z - μ) / gaussianWeight s (z - ν)) ^ (α - 1) =
      Real.exp (Real.pi * α * (α - 1) * ‖μ - ν‖ ^ 2 / s ^ 2) *
        gaussianWeight s (z - (α • μ + (1 - α) • ν)) := by
  unfold gaussianWeight
  rw [← Real.exp_sub, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]
  congr 1
  rw [norm_sq_affine_comb α z μ ν]
  have hs0 : s ≠ 0 := hs.ne'
  field_simp [hs0]
  ring

variable [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L] in
private theorem gaussianMass_coe_eq_zero (s : ℝ) (μ : L) :
    ZLattice.gaussianMass L s (μ : E) = ZLattice.gaussianMass L s 0 := by
  simpa only [zero_add] using ZLattice.gaussianMass_add L s 0 μ

/-- Exact Rényi power-ratio moment between two lattice-centered discrete Gaussians on any discrete
`ℤ`-submodule `L` of a finite-dimensional real inner product space `E`, proved by completing the
square in the Gaussian exponent. -/
theorem renyiMoment_discreteGaussian_eq {s : ℝ} (hs : 0 < s) (α : ℝ) (μ ν : L) :
    Probability.renyiMoment α (ZLattice.discreteGaussian L s hs (μ : E))
        (ZLattice.discreteGaussian L s hs (ν : E)) =
      ENNReal.ofReal
        (Real.exp (Real.pi * α * (α - 1) * ‖(μ : E) - ν‖ ^ 2 / s ^ 2) *
          (ZLattice.gaussianMass L s (α • ((μ : E) - ν)) / ZLattice.gaussianMass L s 0)) := by
  set Z := ZLattice.gaussianMass L s 0
  have hZ : 0 < Z := ZLattice.gaussianMass_pos L s hs 0
  have hZμ : ZLattice.gaussianMass L s (μ : E) = Z := gaussianMass_coe_eq_zero L s μ
  have hZν : ZLattice.gaussianMass L s (ν : E) = Z := gaussianMass_coe_eq_zero L s ν
  set c : E := α • (μ : E) + (1 - α) • (ν : E)
  set C : ℝ := Real.exp (Real.pi * α * (α - 1) * ‖(μ : E) - ν‖ ^ 2 / s ^ 2)
  have hC : 0 < C := Real.exp_pos _
  have hterm (z : L) :
      ZLattice.discreteGaussian L s hs (μ : E) z *
          (ZLattice.discreteGaussian L s hs (μ : E) z /
            ZLattice.discreteGaussian L s hs (ν : E) z) ^ (α - 1) =
        ENNReal.ofReal (C / Z * gaussianWeight s ((z : E) - c)) := by
    have hμpos := gaussianWeight_pos s ((z : E) - μ)
    have hνpos := gaussianWeight_pos s ((z : E) - ν)
    rw [ZLattice.discreteGaussian_apply, ZLattice.discreteGaussian_apply, hZμ, hZν,
      ← ENNReal.ofReal_div_of_pos hZ, ← ENNReal.ofReal_div_of_pos hZ,
      ← ENNReal.ofReal_div_of_pos (div_pos hνpos hZ), div_div_div_cancel_right₀ hZ.ne',
      ENNReal.ofReal_rpow_of_pos (div_pos hμpos hνpos),
      ← ENNReal.ofReal_mul (div_pos hμpos hZ).le]
    congr 1
    rw [div_mul_eq_mul_div, gaussianWeight_renyi_term hs α (z : E) (μ : E) (ν : E)]
    dsimp only [C, c]
    ring
  have hsum : Summable (fun z : L => C / Z * gaussianWeight s ((z : E) - c)) :=
    (ZLattice.summable_gaussianWeight L s hs c).mul_left (C / Z)
  have hc_shift : ZLattice.gaussianMass L s c = ZLattice.gaussianMass L s (α • ((μ : E) - ν)) := by
    have hc_eq : c = α • ((μ : E) - ν) + (ν : E) := by
      dsimp only [c]
      rw [smul_sub, sub_smul, one_smul]
      abel
    rw [hc_eq, ZLattice.gaussianMass_add L s (α • ((μ : E) - ν)) ν]
  rw [Probability.renyiMoment, tsum_congr hterm,
    ← ENNReal.ofReal_tsum_of_nonneg (fun z => mul_nonneg (div_pos hC hZ).le
      (gaussianWeight_pos _ _).le) hsum, tsum_mul_left]
  change ENNReal.ofReal (C / Z * ZLattice.gaussianMass L s c) = _
  rw [hc_shift]
  congr 1
  ring

/-- **Rényi divergence bound for lattice discrete Gaussians:** for any discrete `ℤ`-submodule `L`
of a finite-dimensional real inner product space `E`, `s > 0`, `1 < α`, and lattice centers
`μ, ν ∈ L`, `D_α(D_{L, s, μ} ‖ D_{L, s, ν}) ≤ π ‖μ - ν‖² / s² · α`. -/
theorem renyiDiv_discreteGaussian_le {s α : ℝ} (hs : 0 < s) (hα : 1 < α) (μ ν : L) :
    Probability.PMF.renyiDiv α (ZLattice.discreteGaussian L s hs (μ : E))
        (ZLattice.discreteGaussian L s hs (ν : E)) ≤
      ENNReal.ofReal (Real.pi * ‖(μ : E) - ν‖ ^ 2 / s ^ 2 * α) := by
  rw [Probability.PMF.renyiDiv_le_ofReal_iff hα _ _ (by positivity),
    renyiMoment_discreteGaussian_eq L hs α μ ν]
  refine ENNReal.ofReal_le_ofReal ?_
  have hratio : ZLattice.gaussianMass L s (α • ((μ : E) - ν)) / ZLattice.gaussianMass L s 0 ≤ 1 :=
    (div_le_one (ZLattice.gaussianMass_pos L s hs 0)).mpr
      (ZLattice.gaussianMass_le_gaussianMass_zero L s hs (α • ((μ : E) - ν)))
  calc Real.exp (Real.pi * α * (α - 1) * ‖(μ : E) - ν‖ ^ 2 / s ^ 2) *
        (ZLattice.gaussianMass L s (α • ((μ : E) - ν)) / ZLattice.gaussianMass L s 0)
      ≤ Real.exp (Real.pi * α * (α - 1) * ‖(μ : E) - ν‖ ^ 2 / s ^ 2) * 1 := by gcongr
    _ = Real.exp ((α - 1) * (Real.pi * ‖(μ : E) - ν‖ ^ 2 / s ^ 2 * α)) := by
        rw [mul_one]; congr 1; ring

/-- **Rényi divergence equality for lattice discrete Gaussians:** when `α • (μ - ν) ∈ L`, the
lattice discrete Gaussian Rényi divergence bound is achieved with equality. -/
theorem renyiDiv_discreteGaussian_eq {s α : ℝ} (hs : 0 < s) (hα : 1 < α) {μ ν : L}
    (hmem : α • ((μ : E) - ν) ∈ L) :
    Probability.PMF.renyiDiv α (ZLattice.discreteGaussian L s hs (μ : E))
        (ZLattice.discreteGaussian L s hs (ν : E)) =
      ENNReal.ofReal (Real.pi * ‖(μ : E) - ν‖ ^ 2 / s ^ 2 * α) := by
  have hmass : ZLattice.gaussianMass L s (α • ((μ : E) - ν)) = ZLattice.gaussianMass L s 0 :=
    gaussianMass_coe_eq_zero L s ⟨α • ((μ : E) - ν), hmem⟩
  have hmom :
      Probability.renyiMoment α (ZLattice.discreteGaussian L s hs (μ : E))
          (ZLattice.discreteGaussian L s hs (ν : E)) =
        ENNReal.ofReal (Real.exp (Real.pi * α * (α - 1) * ‖(μ : E) - ν‖ ^ 2 / s ^ 2)) := by
    rw [renyiMoment_discreteGaussian_eq L hs α μ ν, hmass,
      div_self (ZLattice.gaussianMass_pos L s hs 0).ne', mul_one]
  rw [Probability.PMF.renyiDiv_of_ne_top (hmom ▸ ENNReal.ofReal_ne_top), hmom,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  congr 1
  have ht : α - 1 ≠ 0 := (sub_pos.mpr hα).ne'
  have hs0 : s ≠ 0 := hs.ne'
  field_simp [ht, hs0]

/-- **Lattice discrete Gaussian zCDP mechanism:** releasing a lattice-valued query `q : D → L`
perturbed by `ZLattice.discreteGaussian L s hs` satisfies `(π Δ² / s²)`-zCDP whenever adjacent
datasets satisfy `‖q x - q y‖ ≤ Δ`. -/
theorem zeroConcentratedDP_discreteGaussian {D : Type*} {Adj : D → D → Prop}
    {q : D → L} {s Δ : ℝ} (hs : 0 < s)
    (hq : ∀ ⦃x y⦄, Adj x y → ‖(q x : E) - q y‖ ≤ Δ) :
    ZeroConcentratedDP Adj (fun x => ZLattice.discreteGaussian L s hs (q x : E))
      (Real.pi * Δ ^ 2 / s ^ 2) := by
  refine ⟨by positivity, fun x y hxy α hα =>
    (renyiDiv_discreteGaussian_le L hs hα (q x) (q y)).trans ?_⟩
  have hsq : ‖(q x : E) - q y‖ ^ 2 ≤ Δ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hq hxy) 2
  have hα0 : 0 ≤ α := (zero_lt_one.trans hα).le
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  gcongr

end LatticeRenyi

section IntDiscreteGaussian

/-- The 1-D discrete Gaussian distribution `N_ℤ(μ, σ²)` on `ℤ` with location `μ : ℝ` and scale
`σ > 0` [CanonneKamathSteinke2020, Definition 1, eq. (1)], realized as
`ZLattice.discreteGaussianInt (σ * √(2 π))`. -/
noncomputable def discreteGaussian (σ : ℝ) (hσ : 0 < σ) (μ : ℝ) : PMF ℤ :=
  ZLattice.discreteGaussianInt (σ * Real.sqrt (2 * Real.pi)) (by positivity) μ

private theorem width_sq_eq (σ : ℝ) :
    (σ * Real.sqrt (2 * Real.pi)) ^ 2 = 2 * Real.pi * σ ^ 2 := by
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  ring

private theorem gaussianWeight_sigma_eq (σ : ℝ) (x : ℝ) :
    gaussianWeight (σ * Real.sqrt (2 * Real.pi)) x = Real.exp (-x ^ 2 / (2 * σ ^ 2)) := by
  unfold gaussianWeight
  rw [width_sq_eq, Real.norm_eq_abs, sq_abs]
  congr 1
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  by_cases hσ : σ = 0
  · simp [hσ]
  · field_simp [hpi, hσ]

/-- Pointwise mass formula for `discreteGaussian` [CanonneKamathSteinke2020, Definition 1, eq. (1)]:
`N_ℤ(μ, σ²)(x) = exp (-(x - μ)² / (2 σ²)) / ∑' y : ℤ, exp (-(y - μ)² / (2 σ²))`. -/
theorem discreteGaussian_apply (σ : ℝ) (hσ : 0 < σ) (μ : ℝ) (x : ℤ) :
    discreteGaussian σ hσ μ x =
      ENNReal.ofReal (Real.exp (-((x : ℝ) - μ) ^ 2 / (2 * σ ^ 2))) /
        ENNReal.ofReal (∑' y : ℤ, Real.exp (-((y : ℝ) - μ) ^ 2 / (2 * σ ^ 2))) := by
  rw [discreteGaussian, ZLattice.discreteGaussianInt_apply, gaussianWeight_sigma_eq]
  congr 2
  unfold ZLattice.gaussianMass
  rw [← ZLattice.intLatticeRealEquiv.toEquiv.tsum_eq]
  exact tsum_congr fun y => by
    have he : ZLattice.intLatticeRealEquiv.toEquiv y = ZLattice.intLatticeRealEquiv y := rfl
    rw [he, ZLattice.coe_intLatticeRealEquiv, gaussianWeight_sigma_eq]

/-- Translating `discreteGaussian σ hσ μ` by an integer `k` shifts its center to `μ + k`. -/
theorem discreteGaussian_map_add (σ : ℝ) (hσ : 0 < σ) (μ : ℝ) (k : ℤ) :
    (discreteGaussian σ hσ μ).map (k + ·) = discreteGaussian σ hσ (μ + k) := by
  ext x
  rw [Probability.PMF.map_apply_eq_of_unique _ (a₀ := x - k) (by omega) fun _ _ h => by omega,
    discreteGaussian_apply, discreteGaussian_apply]
  congr 1
  · congr 2; push_cast; ring
  · congr 1
    rw [← (Equiv.subRight k).tsum_eq]
    exact tsum_congr fun y => by
      simp only [Equiv.subRight_apply, Int.cast_sub]
      congr 2; ring

/-- The centered discrete Gaussian `N_ℤ(0, σ²)` is symmetric about `0`. -/
theorem discreteGaussian_map_neg (σ : ℝ) (hσ : 0 < σ) :
    (discreteGaussian σ hσ 0).map Neg.neg = discreteGaussian σ hσ 0 := by
  ext x
  rw [Probability.PMF.map_apply_eq_of_unique _ (a₀ := -x) (neg_neg x) fun _ _ h => by omega,
    discreteGaussian_apply, discreteGaussian_apply]
  simp

/-- **Rényi divergence bound for 1-D discrete Gaussians** [CanonneKamathSteinke2020, Proposition 5,
eq. (2)]: for `σ > 0`, `1 < α`, and integer centers `μ, ν : ℤ`,
`D_α(N_ℤ(μ, σ²) ‖ N_ℤ(ν, σ²)) ≤ (μ - ν)² / (2 σ²) · α`. -/
theorem renyiDiv_discreteGaussian_int_le {σ α : ℝ} (hσ : 0 < σ) (hα : 1 < α) (μ ν : ℤ) :
    Probability.PMF.renyiDiv α (discreteGaussian σ hσ μ) (discreteGaussian σ hσ ν) ≤
      ENNReal.ofReal (((μ : ℝ) - ν) ^ 2 / (2 * σ ^ 2) * α) := by
  rw [discreteGaussian, discreteGaussian, ZLattice.discreteGaussianInt_eq_map,
    ZLattice.discreteGaussianInt_eq_map,
    Probability.PMF.renyiDiv_map_of_injective α _ _ ZLattice.intLatticeRealEquiv.symm.injective]
  have h := renyiDiv_discreteGaussian_le ZLattice.intLatticeReal (s := σ * Real.sqrt (2 * Real.pi))
    (by positivity) hα (ZLattice.intLatticeRealEquiv μ) (ZLattice.intLatticeRealEquiv ν)
  simp only [ZLattice.coe_intLatticeRealEquiv] at h
  refine h.trans_eq ?_
  congr 1
  simp only [Real.norm_eq_abs, sq_abs, width_sq_eq]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi, hσ.ne']

/-- **Rényi divergence equality for 1-D discrete Gaussians** [CanonneKamathSteinke2020,
Proposition 5]: whenever `α * (μ - ν)` is an integer,
`D_α(N_ℤ(μ, σ²) ‖ N_ℤ(ν, σ²)) = (μ - ν)² / (2 σ²) · α`. -/
theorem renyiDiv_discreteGaussian_int_eq {σ α : ℝ} (hσ : 0 < σ) (hα : 1 < α) {μ ν : ℤ}
    (hint : ∃ k : ℤ, (k : ℝ) = α * ((μ : ℝ) - ν)) :
    Probability.PMF.renyiDiv α (discreteGaussian σ hσ μ) (discreteGaussian σ hσ ν) =
      ENNReal.ofReal (((μ : ℝ) - ν) ^ 2 / (2 * σ ^ 2) * α) := by
  rw [discreteGaussian, discreteGaussian, ZLattice.discreteGaussianInt_eq_map,
    ZLattice.discreteGaussianInt_eq_map,
    Probability.PMF.renyiDiv_map_of_injective α _ _ ZLattice.intLatticeRealEquiv.symm.injective]
  have hmem : α • ((ZLattice.intLatticeRealEquiv μ : ℝ) - (ZLattice.intLatticeRealEquiv ν : ℝ)) ∈
      ZLattice.intLatticeReal := by
    rw [ZLattice.mem_intLatticeReal_iff]
    simpa [smul_eq_mul] using hint
  have h := renyiDiv_discreteGaussian_eq ZLattice.intLatticeReal (s := σ * Real.sqrt (2 * Real.pi))
    (by positivity) hα hmem
  simp only [ZLattice.coe_intLatticeRealEquiv] at h
  refine h.trans ?_
  congr 1
  simp only [Real.norm_eq_abs, sq_abs, width_sq_eq]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi, hσ.ne']

/-- **1-D discrete Gaussian zCDP mechanism** [CanonneKamathSteinke2020, Theorem 4]: adding centered
discrete Gaussian noise `N_ℤ(0, σ²)` (`σ > 0`) to an integer-valued query `q` of sensitivity `Δ`
satisfies `(Δ² / (2 σ²))`-zCDP. -/
theorem zeroConcentratedDP_addNoise_discreteGaussian {D : Type*} {Adj : D → D → Prop}
    {q : D → ℤ} {Δ σ : ℝ} (hσ : 0 < σ)
    (hq : Sensitivity Adj (fun x => (q x : ℝ)) Δ) :
    ZeroConcentratedDP Adj (addNoise q (discreteGaussian σ hσ 0)) (Δ ^ 2 / (2 * σ ^ 2)) := by
  refine ⟨by positivity, fun x y hxy α hα => ?_⟩
  have hadd (z : D) : addNoise q (discreteGaussian σ hσ 0) z = discreteGaussian σ hσ (q z) := by
    ext r
    rw [addNoise_apply]
    have h := congrFun (congrArg DFunLike.coe (discreteGaussian_map_add σ hσ 0 (q z))) r
    rw [zero_add, Probability.PMF.map_apply_eq_of_unique _ (a₀ := r - q z) (by omega)
      fun _ _ heq => by omega] at h
    exact h
  rw [hadd x, hadd y]
  refine (renyiDiv_discreteGaussian_int_le hσ hα (q x) (q y)).trans ?_
  have hsq : ((q x : ℝ) - q y) ^ 2 ≤ Δ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hq hxy) 2
  have hα0 : 0 ≤ α := (zero_lt_one.trans hα).le
  gcongr

/-- **1-D discrete Gaussian zCDP mechanism at scale `Δ / ε`** [CanonneKamathSteinke2020,
Theorem 4]: for `Δ > 0` and `ε > 0`, adding `N_ℤ(0, (Δ / ε)²)` noise to an integer-valued query of
sensitivity `Δ` satisfies `(ε² / 2)`-zCDP. -/
theorem zeroConcentratedDP_addNoise_discreteGaussian_div {D : Type*} {Adj : D → D → Prop}
    {q : D → ℤ} {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε)
    (hq : Sensitivity Adj (fun x => (q x : ℝ)) Δ) :
    ZeroConcentratedDP Adj (addNoise q (discreteGaussian (Δ / ε) (div_pos hΔ hε) 0))
      (ε ^ 2 / 2) := by
  simpa only [show Δ ^ 2 / (2 * (Δ / ε) ^ 2) = ε ^ 2 / 2 by field_simp [hΔ.ne', hε.ne']] using
    zeroConcentratedDP_addNoise_discreteGaussian (div_pos hΔ hε) hq

end IntDiscreteGaussian

section MultivariateDiscreteGaussian

private theorem renyiMoment_piFin {α : ℝ} (hα : 1 ≤ α) {X : Type*} :
    ∀ {n : ℕ} (p q : Fin n → PMF X),
      Probability.renyiMoment α (Probability.PMF.piFin p) (Probability.PMF.piFin q) =
        ∏ i : Fin n, Probability.renyiMoment α (p i) (q i)
  | 0, p, q => by
      have h1 (r : PMF (Fin 0 → X)) : r (fun i => i.elim0) = 1 := by
        have h := r.tsum_coe
        rwa [tsum_fintype, Finset.univ_unique, Finset.sum_singleton] at h
      rw [Probability.renyiMoment, tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
      have hp : Probability.PMF.piFin p default = 1 := h1 _
      have hq : Probability.PMF.piFin q default = 1 := h1 _
      rw [hp, hq]
      simp
  | n + 1, p, q => by
      let e : (X × (Fin n → X)) ≃ (Fin (n + 1) → X) :=
        { toFun := fun z => Fin.cons z.1 z.2
          invFun := fun w => (w 0, Fin.tail w)
          left_inv := fun ⟨a, v⟩ => Prod.ext (by simp) (by simp)
          right_inv := fun w => Fin.cons_self_tail w }
      rw [Probability.renyiMoment_comp_of_injective e.injective α
        (fun y hy => False.elim (hy ⟨e.symm y, e.apply_symm_apply y⟩))]
      have hfac (r : Fin (n + 1) → PMF X) :
          ((Probability.PMF.piFin r : (Fin (n + 1) → X) → ℝ≥0∞) ∘ e) =
            fun z : X × (Fin n → X) => r 0 z.1 * Probability.PMF.piFin (fun i => r i.succ) z.2 := by
        funext ⟨a, v⟩
        simp [e, Probability.PMF.piFin_apply, Fin.prod_univ_succ]
      rw [hfac p, hfac q,
        Probability.renyiMoment_mul_prod
          (p₁ := p 0) (q₁ := q 0)
          (p₂ := fun _ => (Probability.PMF.piFin fun i => p i.succ))
          (q₂ := fun _ => (Probability.PMF.piFin fun i => q i.succ))
          hα (q 0).apply_ne_top
          (fun _ => (Probability.PMF.piFin (fun i => q i.succ)).apply_ne_top),
        renyiMoment_piFin hα (fun i => p i.succ) (fun i => q i.succ),
        ENNReal.tsum_mul_right, Fin.prod_univ_succ]
      rfl

private theorem renyiMoment_piFintype {ι X : Type*} [Fintype ι] {α : ℝ} (hα : 1 ≤ α)
    (p q : ι → PMF X) :
    Probability.renyiMoment α (Probability.PMF.piFintype p) (Probability.PMF.piFintype q) =
      ∏ i : ι, Probability.renyiMoment α (p i) (q i) := by
  let σ : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let e : (Fin (Fintype.card ι) → X) ≃ (ι → X) :=
    { toFun := fun v x => v (σ.symm x)
      invFun := fun w i => w (σ i)
      left_inv := fun v => funext fun i => by simp
      right_inv := fun w => funext fun x => by simp }
  rw [Probability.PMF.piFintype_eq_map_piFin p σ, Probability.PMF.piFintype_eq_map_piFin q σ]
  have hmap (r : ι → PMF X) :
      ((Probability.PMF.piFin (fun i => r (σ i))).map (fun v x => v (σ.symm x)) :
          (ι → X) → ℝ≥0∞) ∘ e =
        Probability.PMF.piFin (fun i => r (σ i)) :=
    funext fun v => Probability.PMF.map_apply_of_injective _ e.injective v
  rw [Probability.renyiMoment_comp_of_injective e.injective α
      (fun y hy => False.elim (hy ⟨e.symm y, e.apply_symm_apply y⟩)),
    hmap p, hmap q, renyiMoment_piFin hα]
  exact Fintype.prod_equiv σ _ _ fun _ => rfl

private theorem renyiDiv_piFintype_le {ι X : Type*} [Fintype ι] {α : ℝ} (hα : 1 < α)
    {p q : ι → PMF X} {τ : ι → ℝ} (hτ : ∀ i, 0 ≤ τ i)
    (h : ∀ i, Probability.PMF.renyiDiv α (p i) (q i) ≤ ENNReal.ofReal (τ i)) :
    Probability.PMF.renyiDiv α (Probability.PMF.piFintype p) (Probability.PMF.piFintype q) ≤
      ENNReal.ofReal (∑ i : ι, τ i) := by
  rw [Probability.PMF.renyiDiv_le_ofReal_iff hα _ _ (Finset.sum_nonneg fun i _ => hτ i),
    renyiMoment_piFintype hα.le p q]
  calc ∏ i : ι, Probability.renyiMoment α (p i) (q i)
      ≤ ∏ i : ι, ENNReal.ofReal (Real.exp ((α - 1) * τ i)) :=
        Finset.prod_le_prod fun i _ =>
          (Probability.PMF.renyiDiv_le_ofReal_iff hα _ _ (hτ i)).mp (h i)
    _ = ENNReal.ofReal (∏ i : ι, Real.exp ((α - 1) * τ i)) :=
        (ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le).symm
    _ = ENNReal.ofReal (Real.exp ((α - 1) * ∑ i : ι, τ i)) := by
        rw [← Real.exp_sum, Finset.mul_sum]

private theorem piFintype_discreteGaussian_map_add {ι : Type*} [Fintype ι]
    {σ : ι → ℝ} (hσ : ∀ j, 0 < σ j) (a : ι → ℤ) :
    (Probability.PMF.piFintype fun j => discreteGaussian (σ j) (hσ j) 0).map
        (fun y j => a j + y j) =
      Probability.PMF.piFintype fun j => discreteGaussian (σ j) (hσ j) (a j) := by
  ext z
  rw [Probability.PMF.map_apply_eq_of_unique _ (a₀ := fun j => z j - a j)
      (funext fun j => by change a j + (z j - a j) = z j; omega) fun y _ hy => funext fun j => by
        have := congrFun hy j; change a j + y j = z j at this; omega,
    Probability.PMF.piFintype_apply, Probability.PMF.piFintype_apply]
  refine Finset.prod_congr rfl fun j _ => ?_
  have h := congrFun (congrArg DFunLike.coe (discreteGaussian_map_add (σ j) (hσ j) 0 (a j))) (z j)
  rw [zero_add] at h
  rw [← h, Probability.PMF.map_apply_eq_of_unique _ (a₀ := z j - a j) (by omega)
    fun _ _ hy => by omega]

/-- **Multivariate discrete Gaussian zCDP mechanism** [CanonneKamathSteinke2020, Theorem 14]:
adding independent coordinatewise discrete Gaussian noise `N_ℤ(0, (σ j)²)` (`σ j > 0`) to a
vector-valued integer query `q : D → ι → ℤ` satisfying weighted `ℓ₂`-sensitivity
`∑ j, ((q x j - q y j) / σ j)² ≤ ε²` on adjacent datasets satisfies `(ε² / 2)`-zCDP. -/
theorem zeroConcentratedDP_piFintype_discreteGaussian {D ι : Type*} [Fintype ι]
    {Adj : D → D → Prop} {q : D → ι → ℤ} {σ : ι → ℝ} (hσ : ∀ j, 0 < σ j) {ε : ℝ}
    (hq : ∀ ⦃x y⦄, Adj x y → ∑ j : ι, (((q x j : ℝ) - q y j) / σ j) ^ 2 ≤ ε ^ 2) :
    ZeroConcentratedDP Adj
      (fun x => (Probability.PMF.piFintype fun j => discreteGaussian (σ j) (hσ j) 0).map
        fun y j => q x j + y j)
      (ε ^ 2 / 2) := by
  refine ⟨by positivity, fun x y hxy α hα => ?_⟩
  rw [piFintype_discreteGaussian_map_add hσ (q x), piFintype_discreteGaussian_map_add hσ (q y)]
  have hα0 : 0 ≤ α := (zero_lt_one.trans hα).le
  have hdiv := renyiDiv_piFintype_le hα
    (τ := fun j => ((q x j : ℝ) - q y j) ^ 2 / (2 * σ j ^ 2) * α)
    (fun j => by positivity)
    (fun j => renyiDiv_discreteGaussian_int_le (hσ j) hα (q x j) (q y j))
  refine hdiv.trans (ENNReal.ofReal_le_ofReal ?_)
  have hsum : ∑ j : ι, ((q x j : ℝ) - q y j) ^ 2 / (2 * σ j ^ 2) * α =
      (∑ j : ι, (((q x j : ℝ) - q y j) / σ j) ^ 2) / 2 * α := by
    rw [← Finset.sum_mul, Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [div_pow]; ring
  rw [hsum]
  have hle := hq hxy
  gcongr

/-- **Isotropic multivariate discrete Gaussian zCDP mechanism** [CanonneKamathSteinke2020,
Theorem 14]: adding independent `N_ℤ(0, σ²)` noise to each coordinate of `q : D → ι → ℤ` with
`ℓ₂`-sensitivity `∑ j, (q x j - q y j)² ≤ Δ²` satisfies `(Δ² / (2 σ²))`-zCDP. -/
theorem zeroConcentratedDP_piFintype_discreteGaussian_isotropic {D ι : Type*} [Fintype ι]
    {Adj : D → D → Prop} {q : D → ι → ℤ} {σ Δ : ℝ} (hσ : 0 < σ)
    (hq : ∀ ⦃x y⦄, Adj x y → ∑ j : ι, ((q x j : ℝ) - q y j) ^ 2 ≤ Δ ^ 2) :
    ZeroConcentratedDP Adj
      (fun x => (Probability.PMF.piFintype fun _ : ι => discreteGaussian σ hσ 0).map
        fun y j => q x j + y j)
      (Δ ^ 2 / (2 * σ ^ 2)) := by
  have h := zeroConcentratedDP_piFintype_discreteGaussian (σ := fun _ : ι => σ)
    (fun _ => hσ) (ε := Δ / σ) fun x y hxy => by
      have hdiv : ∑ j : ι, (((q x j : ℝ) - q y j) / σ) ^ 2 =
          (∑ j : ι, ((q x j : ℝ) - q y j) ^ 2) / σ ^ 2 := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun j _ => div_pow _ _ 2
      rw [hdiv, div_pow]
      exact div_le_div_of_nonneg_right (hq hxy) (sq_nonneg σ)
  simpa only [show (Δ / σ) ^ 2 / 2 = Δ ^ 2 / (2 * σ ^ 2) by ring] using h

end MultivariateDiscreteGaussian

section ScaledGrid

/-- The discrete Gaussian distribution `N_{γℤ}(μ, σ²)` supported on the scaled integer grid
`γ • ℤ ⊂ ℝ` (`γ > 0`, `σ > 0`), defined via the scaling identity
[CanonneKamathSteinke2020, §3.3, eqs. (46)–(47)]. -/
noncomputable def discreteGaussianGrid (γ σ : ℝ) (hγ : 0 < γ) (hσ : 0 < σ) (μ : ℝ) : PMF ℝ :=
  (discreteGaussian (σ / γ) (div_pos hσ hγ) (μ / γ)).map fun z : ℤ => γ * (z : ℝ)

/-- Defining pushforward equation for `discreteGaussianGrid`. -/
theorem discreteGaussianGrid_eq_map (γ σ : ℝ) (hγ : 0 < γ) (hσ : 0 < σ) (μ : ℝ) :
    discreteGaussianGrid γ σ hγ hσ μ =
      (discreteGaussian (σ / γ) (div_pos hσ hγ) (μ / γ)).map fun z : ℤ => γ * (z : ℝ) := by
  rfl

/-- Scaling characterization of `discreteGaussianGrid` on grid points
[CanonneKamathSteinke2020, §3.3, eq. (47)]:
`N_{γℤ}(μ, σ²)(γ * z) = N_ℤ(μ / γ, (σ / γ)²)(z)`. -/
theorem discreteGaussianGrid_apply_mul (γ σ : ℝ) (hγ : 0 < γ) (hσ : 0 < σ) (μ : ℝ) (z : ℤ) :
    discreteGaussianGrid γ σ hγ hσ μ (γ * (z : ℝ)) =
      discreteGaussian (σ / γ) (div_pos hσ hγ) (μ / γ) z := by
  refine Probability.PMF.map_apply_of_injective _ (fun a b hab => ?_) z
  exact_mod_cast mul_left_cancel₀ hγ.ne' hab

/-- Pointwise mass formula on grid points [CanonneKamathSteinke2020, §3.3, eq. (46)]:
`N_{γℤ}(μ, σ²)(γ * z) = exp (-(γ z - μ)² / (2 σ²)) / ∑' y : ℤ, exp (-(γ y - μ)² / (2 σ²))`. -/
theorem discreteGaussianGrid_apply_mul_eq_div (γ σ : ℝ) (hγ : 0 < γ) (hσ : 0 < σ) (μ : ℝ)
    (z : ℤ) :
    discreteGaussianGrid γ σ hγ hσ μ (γ * (z : ℝ)) =
      ENNReal.ofReal (Real.exp (-(γ * (z : ℝ) - μ) ^ 2 / (2 * σ ^ 2))) /
        ENNReal.ofReal (∑' y : ℤ, Real.exp (-(γ * (y : ℝ) - μ) ^ 2 / (2 * σ ^ 2))) := by
  have hsq (w : ℤ) :
      -((w : ℝ) - μ / γ) ^ 2 / (2 * (σ / γ) ^ 2) = -(γ * (w : ℝ) - μ) ^ 2 / (2 * σ ^ 2) := by
    field_simp [hγ.ne', hσ.ne']
  rw [discreteGaussianGrid_apply_mul, discreteGaussian_apply, hsq z]
  congr 2
  exact tsum_congr fun y => congrArg Real.exp (hsq y)

/-- **Rényi divergence bound on scaled integer grids** `γ • ℤ` [CanonneKamathSteinke2020, §3.3,
eqs. (46)–(47)]: for `γ > 0`, `σ > 0`, `1 < α`, and grid centers `γ * m`, `γ * n`,
`D_α(N_{γℤ}(γ m, σ²) ‖ N_{γℤ}(γ n, σ²)) ≤ (γ m - γ n)² / (2 σ²) · α`. -/
theorem renyiDiv_discreteGaussianGrid_le {γ σ α : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) (hα : 1 < α)
    (m n : ℤ) :
    Probability.PMF.renyiDiv α (discreteGaussianGrid γ σ hγ hσ (γ * m))
        (discreteGaussianGrid γ σ hγ hσ (γ * n)) ≤
      ENNReal.ofReal ((γ * (m : ℝ) - γ * n) ^ 2 / (2 * σ ^ 2) * α) := by
  have hinj : Function.Injective fun z : ℤ => γ * (z : ℝ) := fun a b hab => by
    exact_mod_cast mul_left_cancel₀ hγ.ne' hab
  rw [discreteGaussianGrid, discreteGaussianGrid,
    Probability.PMF.renyiDiv_map_of_injective α _ _ hinj,
    mul_div_cancel_left₀ _ hγ.ne', mul_div_cancel_left₀ _ hγ.ne']
  refine (renyiDiv_discreteGaussian_int_le (div_pos hσ hγ) hα m n).trans_eq ?_
  congr 1
  field_simp [hγ.ne', hσ.ne']

/-- **Scaled-grid discrete Gaussian zCDP mechanism** [CanonneKamathSteinke2020, §3.3,
eqs. (46)–(47)]: adding `N_{γℤ}(0, σ²)` noise (`γ > 0`, `σ > 0`) to a grid-valued query
`x ↦ γ * q x` of sensitivity `Δ` satisfies `(Δ² / (2 σ²))`-zCDP. Specializing `γ = 2⁻ᵏ` covers
dyadic fixed-point grids `2⁻ᵏ • ℤ`. -/
theorem zeroConcentratedDP_discreteGaussianGrid {D : Type*} {Adj : D → D → Prop}
    {q : D → ℤ} {γ σ Δ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ)
    (hq : Sensitivity Adj (fun x => γ * (q x : ℝ)) Δ) :
    ZeroConcentratedDP Adj
      (fun x => (discreteGaussianGrid γ σ hγ hσ 0).map (γ * (q x : ℝ) + ·))
      (Δ ^ 2 / (2 * σ ^ 2)) := by
  have hmap (x : D) :
      (discreteGaussianGrid γ σ hγ hσ 0).map (γ * (q x : ℝ) + ·) =
        discreteGaussianGrid γ σ hγ hσ (γ * q x) := by
    rw [discreteGaussianGrid, discreteGaussianGrid, PMF.map_comp,
      mul_div_cancel_left₀ _ hγ.ne', zero_div]
    have hcomp : ((γ * (q x : ℝ) + ·) ∘ fun z : ℤ => γ * (z : ℝ)) =
        (fun z : ℤ => γ * (z : ℝ)) ∘ (q x + ·) := by
      funext z; simp [mul_add]
    rw [hcomp, ← PMF.map_comp, discreteGaussian_map_add, zero_add]
  refine ⟨by positivity, fun x y hxy α hα => ?_⟩
  rw [hmap x, hmap y]
  refine (renyiDiv_discreteGaussianGrid_le hγ hσ hα (q x) (q y)).trans ?_
  have hsq : (γ * (q x : ℝ) - γ * q y) ^ 2 ≤ Δ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hq hxy) 2
  have hα0 : 0 ≤ α := (zero_lt_one.trans hα).le
  gcongr

end ScaledGrid

section SubGaussianMomentsAndTails

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem gaussianWeight_mul_exp_inner {s : ℝ} (hs : 0 < s) (t x : E) :
    gaussianWeight s x * Real.exp ⟪t, x⟫ =
      Real.exp (s ^ 2 * ‖t‖ ^ 2 / (4 * Real.pi)) *
        gaussianWeight s (x - (s ^ 2 / (2 * Real.pi)) • t) := by
  unfold gaussianWeight
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < s ^ 2 / (2 * Real.pi)),
    inner_smul_right, real_inner_comm x t]
  have hs0 : s ≠ 0 := hs.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hs0, hpi]
  ring

private theorem one_add_sq_div_two_le_avg_exp (x : ℝ) :
    1 + x ^ 2 / 2 ≤ (Real.exp x + Real.exp (-x)) / 2 := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y → 2 + y ^ 2 ≤ Real.exp y + Real.exp (-y) := by
    let g : ℝ → ℝ := fun y => Real.exp y - Real.exp (-y) - 2 * y
    have hg_deriv : ∀ y, HasDerivAt g (Real.exp y + Real.exp (-y) - 2) y := fun y => by
      have h1 := (Real.hasDerivAt_exp y).sub ((Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y))
      have h2 := (hasDerivAt_id' y).const_mul (2 : ℝ)
      convert h1.sub h2 using 1
      · funext t; simp [g]
      · ring
    have hg_mono : Monotone g := monotone_of_deriv_nonneg (fun y => (hg_deriv y).differentiableAt)
      fun y => by
        rw [(hg_deriv y).deriv]
        have hsq : 0 ≤ (Real.exp (y / 2) - Real.exp (-(y / 2))) ^ 2 := sq_nonneg _
        have hprod : Real.exp (y / 2) * Real.exp (-(y / 2)) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        have hpos : Real.exp (y / 2) * Real.exp (y / 2) = Real.exp y := by
          rw [← Real.exp_add, add_halves]
        have hneg : Real.exp (-(y / 2)) * Real.exp (-(y / 2)) = Real.exp (-y) := by
          rw [← Real.exp_add]; congr 1; ring
        nlinarith
    let f : ℝ → ℝ := fun y => Real.exp y + Real.exp (-y) - 2 - y ^ 2
    have hf_deriv : ∀ y, HasDerivAt f (g y) y := fun y => by
      have h1 := (Real.hasDerivAt_exp y).add ((Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y))
      have h2 := (h1.sub_const 2).sub (hasDerivAt_pow 2 y)
      convert h2 using 1
      · funext t; simp [f]
      · dsimp only [g]; ring
    have hf_mono : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun y _ => (hf_deriv y).continuousAt.continuousWithinAt)
        (fun y _ => (hf_deriv y).differentiableAt.differentiableWithinAt)
        fun y hy => by
          rw [(hf_deriv y).deriv]
          have h0 : g 0 ≤ g y := hg_mono (Set.mem_Ici.mp (interior_subset hy))
          simpa [g] using h0
    intro y hy
    have h0 : f 0 ≤ f y := hf_mono (Set.self_mem_Ici) hy hy
    simp only [f, Real.exp_zero, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero] at h0
    linarith
  rcases le_total 0 x with hx | hx
  · linarith [hnonneg x hx]
  · have h := hnonneg (-x) (neg_nonneg.mpr hx)
    simp only [neg_neg, neg_sq] at h
    linarith

variable [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]

/-- Summability of the directional moment generating function of `ZLattice.discreteGaussian` on any
discrete `ℤ`-submodule `L`. -/
private theorem summable_discreteGaussian_mul_exp_inner {s : ℝ} (hs : 0 < s) (t : E) :
    Summable fun z : L =>
      (ZLattice.discreteGaussian L s hs 0 z).toReal * Real.exp ⟪t, (z : E)⟫ := by
  have hsum := (ZLattice.summable_gaussianWeight L s hs ((s ^ 2 / (2 * Real.pi)) • t)).mul_left
    (Real.exp (s ^ 2 * ‖t‖ ^ 2 / (4 * Real.pi)) / ZLattice.gaussianMass L s 0)
  refine hsum.congr fun z => ?_
  conv_rhs =>
    rw [ZLattice.discreteGaussian_apply_toReal, sub_zero, div_mul_eq_mul_div,
      gaussianWeight_mul_exp_inner hs t (z : E)]
  ring

/-- **Sub-Gaussian MGF bound for lattice discrete Gaussians:** for any discrete `ℤ`-submodule `L`,
`s > 0`, and `t : E`,
`∑' z : L, D_{L, s, 0}(z) · exp ⟪t, z⟫ ≤ exp (s² ‖t‖² / (4 π))`. -/
theorem tsum_discreteGaussian_mul_exp_inner_le {s : ℝ} (hs : 0 < s) (t : E) :
    (∑' z : L, (ZLattice.discreteGaussian L s hs 0 z).toReal * Real.exp ⟪t, (z : E)⟫) ≤
      Real.exp (s ^ 2 * ‖t‖ ^ 2 / (4 * Real.pi)) := by
  have heq :
      (∑' z : L, (ZLattice.discreteGaussian L s hs 0 z).toReal * Real.exp ⟪t, (z : E)⟫) =
        Real.exp (s ^ 2 * ‖t‖ ^ 2 / (4 * Real.pi)) *
          (ZLattice.gaussianMass L s ((s ^ 2 / (2 * Real.pi)) • t) /
            ZLattice.gaussianMass L s 0) := by
    have hcongr :
        (fun z : L => (ZLattice.discreteGaussian L s hs 0 z).toReal * Real.exp ⟪t, (z : E)⟫) =
          fun z : L => Real.exp (s ^ 2 * ‖t‖ ^ 2 / (4 * Real.pi)) / ZLattice.gaussianMass L s 0 *
            gaussianWeight s ((z : E) - (s ^ 2 / (2 * Real.pi)) • t) := by
      funext z
      rw [ZLattice.discreteGaussian_apply_toReal, sub_zero, div_mul_eq_mul_div,
        gaussianWeight_mul_exp_inner hs t (z : E)]
      ring
    rw [hcongr, tsum_mul_left]
    change _ * ZLattice.gaussianMass L s _ = _
    ring
  rw [heq]
  have hratio :
      ZLattice.gaussianMass L s ((s ^ 2 / (2 * Real.pi)) • t) / ZLattice.gaussianMass L s 0 ≤ 1 :=
    (div_le_one (ZLattice.gaussianMass_pos L s hs 0)).mpr
      (ZLattice.gaussianMass_le_gaussianMass_zero L s hs _)
  exact mul_le_of_le_one_right (Real.exp_pos _).le hratio

private theorem tsum_discreteGaussian_mul_exp_inner_ennreal_le {s : ℝ} (hs : 0 < s) (t : E) :
    (∑' z : L, ZLattice.discreteGaussian L s hs 0 z * ENNReal.ofReal (Real.exp ⟪t, (z : E)⟫)) ≤
      ENNReal.ofReal (Real.exp (s ^ 2 * ‖t‖ ^ 2 / (4 * Real.pi))) := by
  have htsum :
      (∑' z : L, ZLattice.discreteGaussian L s hs 0 z * ENNReal.ofReal (Real.exp ⟪t, (z : E)⟫)) =
        ENNReal.ofReal
          (∑' z : L, (ZLattice.discreteGaussian L s hs 0 z).toReal * Real.exp ⟪t, (z : E)⟫) := by
    rw [ENNReal.ofReal_tsum_of_nonneg
      (fun _ => mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
      (summable_discreteGaussian_mul_exp_inner L hs t)]
    exact tsum_congr fun z => by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  rw [htsum]
  exact ENNReal.ofReal_le_ofReal (tsum_discreteGaussian_mul_exp_inner_le L hs t)

/-- **Directional Chernoff tail bound for lattice discrete Gaussians:** for any discrete
`ℤ`-submodule `L`, `s > 0`, direction `u : E` with `‖u‖ ≤ 1`, and threshold `r ≥ 0`,
`Pr_{z ~ D_{L, s, 0}}[r ≤ ⟪u, z⟫] ≤ exp (-π r² / s²)`. -/
theorem discreteGaussian_inner_ge_le {s r : ℝ} (hs : 0 < s) (hr : 0 ≤ r) {u : E} (hu : ‖u‖ ≤ 1) :
    (ZLattice.discreteGaussian L s hs 0).toOuterMeasure {z : L | r ≤ ⟪u, (z : E)⟫} ≤
      ENNReal.ofReal (Real.exp (-Real.pi * r ^ 2 / s ^ 2)) := by
  classical
  set c : ℝ := 2 * Real.pi * r / s ^ 2
  have hc : 0 ≤ c := by positivity
  set t : E := c • u
  have hpt (z : L) :
      {z : L | r ≤ ⟪u, (z : E)⟫}.indicator (ZLattice.discreteGaussian L s hs 0) z ≤
        ENNReal.ofReal (Real.exp (-(c * r))) *
          (ZLattice.discreteGaussian L s hs 0 z * ENNReal.ofReal (Real.exp ⟪t, (z : E)⟫)) := by
    by_cases hz : r ≤ ⟪u, (z : E)⟫
    · rw [Set.indicator_of_mem hz]
      have hcr : c * r ≤ ⟪t, (z : E)⟫ := by
        rw [show ⟪t, (z : E)⟫ = c * ⟪u, (z : E)⟫ by simp [t, inner_smul_left]]
        exact mul_le_mul_of_nonneg_left hz hc
      have h1 : (1 : ℝ≥0∞) ≤
          ENNReal.ofReal (Real.exp (-(c * r))) * ENNReal.ofReal (Real.exp ⟪t, (z : E)⟫) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by linarith))
      calc ZLattice.discreteGaussian L s hs 0 z
          = ZLattice.discreteGaussian L s hs 0 z * 1 := (mul_one _).symm
        _ ≤ ZLattice.discreteGaussian L s hs 0 z *
              (ENNReal.ofReal (Real.exp (-(c * r))) * ENNReal.ofReal (Real.exp ⟪t, (z : E)⟫)) := by
            gcongr
        _ = _ := by ring
    · simp [hz]
  calc (ZLattice.discreteGaussian L s hs 0).toOuterMeasure {z : L | r ≤ ⟪u, (z : E)⟫}
      = ∑' z : L, {z : L | r ≤ ⟪u, (z : E)⟫}.indicator (ZLattice.discreteGaussian L s hs 0) z :=
        PMF.toOuterMeasure_apply _ _
    _ ≤ ∑' z : L, ENNReal.ofReal (Real.exp (-(c * r))) *
          (ZLattice.discreteGaussian L s hs 0 z * ENNReal.ofReal (Real.exp ⟪t, (z : E)⟫)) :=
        tsum_le_tsum hpt
    _ ≤ ENNReal.ofReal (Real.exp (-(c * r))) *
          ENNReal.ofReal (Real.exp (s ^ 2 * ‖t‖ ^ 2 / (4 * Real.pi))) := by
        rw [ENNReal.tsum_mul_left]
        gcongr
        exact tsum_discreteGaussian_mul_exp_inner_ennreal_le L hs t
    _ ≤ ENNReal.ofReal (Real.exp (-Real.pi * r ^ 2 / s ^ 2)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        have ht_norm : ‖t‖ ^ 2 ≤ c ^ 2 := by
          rw [show t = c • u from rfl, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, mul_pow]
          exact mul_le_of_le_one_right (sq_nonneg c) (by nlinarith [norm_nonneg u])
        have hstep : s ^ 2 * ‖t‖ ^ 2 / (4 * Real.pi) ≤ s ^ 2 * c ^ 2 / (4 * Real.pi) := by gcongr
        have halg : -(c * r) + s ^ 2 * c ^ 2 / (4 * Real.pi) = -Real.pi * r ^ 2 / s ^ 2 := by
          dsimp only [c]
          have hs0 : s ≠ 0 := hs.ne'
          have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
          field_simp [hs0, hpi]
          ring
        linarith

private theorem tsum_discreteGaussian_mul_inner_sq_le_div {s : ℝ} (hs : 0 < s) (u : E)
    {v : ℝ} (hv : 0 < v)
    (hsum_prob : Summable (fun z : L => (ZLattice.discreteGaussian L s hs 0 z).toReal))
    (htsum_prob : ∑' z : L, (ZLattice.discreteGaussian L s hs 0 z).toReal = 1)
    (hsum_sq :
      Summable (fun z : L => (ZLattice.discreteGaussian L s hs 0 z).toReal * ⟪u, (z : E)⟫ ^ 2)) :
    (∑' z : L, (ZLattice.discreteGaussian L s hs 0 z).toReal * ⟪u, (z : E)⟫ ^ 2) ≤
      (Real.exp (v * (s ^ 2 * ‖u‖ ^ 2 / (2 * Real.pi))) - 1) / v := by
  set t : ℝ := Real.sqrt (2 * v)
  have ht_sq : t ^ 2 = 2 * v := Real.sq_sqrt (by positivity)
  have hpt (z : L) :
      (ZLattice.discreteGaussian L s hs 0 z).toReal +
          v * ((ZLattice.discreteGaussian L s hs 0 z).toReal * ⟪u, (z : E)⟫ ^ 2) ≤
        (1 / 2) * ((ZLattice.discreteGaussian L s hs 0 z).toReal * Real.exp ⟪t • u, (z : E)⟫) +
        (1 / 2) *
          ((ZLattice.discreteGaussian L s hs 0 z).toReal * Real.exp ⟪(-t) • u, (z : E)⟫) := by
    have hcosh := one_add_sq_div_two_le_avg_exp (t * ⟪u, (z : E)⟫)
    have hsq : (t * ⟪u, (z : E)⟫) ^ 2 / 2 = v * ⟪u, (z : E)⟫ ^ 2 := by
      rw [mul_pow, ht_sq]; ring
    rw [hsq] at hcosh
    have hinner1 : ⟪t • u, (z : E)⟫ = t * ⟪u, (z : E)⟫ := by simp [inner_smul_left]
    have hinner2 : ⟪(-t) • u, (z : E)⟫ = -(t * ⟪u, (z : E)⟫) := by simp [inner_smul_left]
    rw [hinner1, hinner2]
    have hp : 0 ≤ (ZLattice.discreteGaussian L s hs 0 z).toReal := ENNReal.toReal_nonneg
    nlinarith
  have hsum_le := Summable.tsum_le_tsum hpt (hsum_prob.add (hsum_sq.mul_left v))
    (((summable_discreteGaussian_mul_exp_inner L hs (t • u)).mul_left (1 / 2)).add
      ((summable_discreteGaussian_mul_exp_inner L hs ((-t) • u)).mul_left (1 / 2)))
  rw [hsum_prob.tsum_add (hsum_sq.mul_left v), htsum_prob, tsum_mul_left,
    ((summable_discreteGaussian_mul_exp_inner L hs (t • u)).mul_left (1 / 2)).tsum_add
      ((summable_discreteGaussian_mul_exp_inner L hs ((-t) • u)).mul_left (1 / 2)),
    tsum_mul_left, tsum_mul_left] at hsum_le
  have hmgf1 := tsum_discreteGaussian_mul_exp_inner_le L hs (t • u)
  have hmgf2 := tsum_discreteGaussian_mul_exp_inner_le L hs ((-t) • u)
  have hexp_eq :
      s ^ 2 * ‖t • u‖ ^ 2 / (4 * Real.pi) = v * (s ^ 2 * ‖u‖ ^ 2 / (2 * Real.pi)) := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ht_sq]; ring
  have hexp_eq' :
      s ^ 2 * ‖(-t) • u‖ ^ 2 / (4 * Real.pi) = v * (s ^ 2 * ‖u‖ ^ 2 / (2 * Real.pi)) := by
    rw [neg_smul, norm_neg]; exact hexp_eq
  rw [hexp_eq] at hmgf1
  rw [hexp_eq'] at hmgf2
  exact (le_div_iff₀ hv).mpr (by linarith)

/-- **Directional second-moment bound for lattice discrete Gaussians:** for any discrete
`ℤ`-submodule `L`, `s > 0`, and `u : E`,
`∑' z : L, D_{L, s, 0}(z) · ⟪u, z⟫² ≤ s² ‖u‖² / (2 π)`. -/
theorem tsum_discreteGaussian_mul_inner_sq_le {s : ℝ} (hs : 0 < s) (u : E) :
    (∑' z : L, (ZLattice.discreteGaussian L s hs 0 z).toReal * ⟪u, (z : E)⟫ ^ 2) ≤
      s ^ 2 * ‖u‖ ^ 2 / (2 * Real.pi) := by
  set C := s ^ 2 * ‖u‖ ^ 2 / (2 * Real.pi)
  have hsum_prob : Summable (fun z : L => (ZLattice.discreteGaussian L s hs 0 z).toReal) :=
    ((ZLattice.summable_gaussianWeight L s hs 0).div_const (ZLattice.gaussianMass L s 0)).congr
      fun z => (ZLattice.discreteGaussian_apply_toReal L s hs 0 z).symm
  have htsum_prob : ∑' z : L, (ZLattice.discreteGaussian L s hs 0 z).toReal = 1 := by
    simp_rw [ZLattice.discreteGaussian_apply_toReal]
    rw [tsum_div_const]
    exact div_self (ZLattice.gaussianMass_pos L s hs 0).ne'
  have hsum_sq :
      Summable (fun z : L => (ZLattice.discreteGaussian L s hs 0 z).toReal * ⟪u, (z : E)⟫ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun z => by positivity) (fun z => ?_)
      ((summable_discreteGaussian_mul_exp_inner L hs u).add
        (summable_discreteGaussian_mul_exp_inner L hs (-u)))
    have hcosh := one_add_sq_div_two_le_avg_exp ⟪u, (z : E)⟫
    rw [inner_neg_left]
    nlinarith [ENNReal.toReal_nonneg (a := ZLattice.discreteGaussian L s hs 0 z)]
  have hd : HasDerivAt (fun v : ℝ => Real.exp (v * C)) C 0 := by
    simpa only [zero_mul, Real.exp_zero, one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const C).exp
  have htend : Filter.Tendsto (fun v : ℝ => (Real.exp (v * C) - 1) / v)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds C) :=
    hd.tendsto_slope_zero_right.congr fun v => by simp [smul_eq_mul, div_eq_inv_mul]
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun v hv =>
    tsum_discreteGaussian_mul_inner_sq_le_div L hs u hv hsum_prob htsum_prob hsum_sq)

end SubGaussianMomentsAndTails

section IntTails

private theorem discreteGaussianInt_apply_eq_lattice {s : ℝ} (hs : 0 < s) (z : ℤ) :
    ZLattice.discreteGaussianInt s hs 0 z =
      ZLattice.discreteGaussian ZLattice.intLatticeReal s hs 0
        (ZLattice.intLatticeRealEquiv z) := by
  rw [ZLattice.discreteGaussianInt_eq_map,
    Probability.PMF.map_apply_eq_of_unique _
      (ZLattice.intLatticeRealEquiv.symm_apply_apply z)
      fun _ _ heq => ZLattice.intLatticeRealEquiv.symm.injective
        (heq.trans (ZLattice.intLatticeRealEquiv.symm_apply_apply z).symm)]

/-- **MGF bound for `ZLattice.discreteGaussianInt`:** for `s > 0` and `t : ℝ`,
`∑' z : ℤ, discreteGaussianInt s hs 0 z · exp (t * z) ≤ exp (t² s² / (4 π))`. -/
theorem discreteGaussianInt_mgf_le {s : ℝ} (hs : 0 < s) (t : ℝ) :
    (∑' z : ℤ, (ZLattice.discreteGaussianInt s hs 0 z).toReal * Real.exp (t * (z : ℝ))) ≤
      Real.exp (t ^ 2 * s ^ 2 / (4 * Real.pi)) := by
  have h := tsum_discreteGaussian_mul_exp_inner_le ZLattice.intLatticeReal hs t
  have htsum :
      (∑' z : ℤ, (ZLattice.discreteGaussianInt s hs 0 z).toReal * Real.exp (t * (z : ℝ))) =
        ∑' z : ZLattice.intLatticeReal,
          (ZLattice.discreteGaussian ZLattice.intLatticeReal s hs 0 z).toReal *
            Real.exp ⟪t, (z : ℝ)⟫ := by
    rw [← ZLattice.intLatticeRealEquiv.toEquiv.tsum_eq]
    refine tsum_congr fun z => ?_
    have he : ZLattice.intLatticeRealEquiv.toEquiv z = ZLattice.intLatticeRealEquiv z := rfl
    rw [discreteGaussianInt_apply_eq_lattice hs z, he, ZLattice.coe_intLatticeRealEquiv,
      RCLike.inner_apply, conj_trivial, mul_comm (z : ℝ) t]
  rw [htsum]
  refine h.trans_eq ?_
  rw [Real.norm_eq_abs, sq_abs]
  congr 1; ring

/-- **Upper tail bound for `ZLattice.discreteGaussianInt`:** for `s > 0` and `r ≥ 0`,
`Pr_{z ~ discreteGaussianInt s hs 0}[r ≤ z] ≤ exp (-π r² / s²)`. -/
theorem discreteGaussianInt_toOuterMeasure_Ici_le {s r : ℝ} (hs : 0 < s) (hr : 0 ≤ r) :
    (ZLattice.discreteGaussianInt s hs 0).toOuterMeasure {z : ℤ | r ≤ (z : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-Real.pi * r ^ 2 / s ^ 2)) := by
  rw [ZLattice.discreteGaussianInt_eq_map, PMF.toOuterMeasure_map_apply]
  have hset : (ZLattice.intLatticeRealEquiv.symm ⁻¹' {z : ℤ | r ≤ (z : ℝ)}) =
      {z : ZLattice.intLatticeReal | r ≤ ⟪(1 : ℝ), (z : ℝ)⟫} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, ZLattice.coe_intLatticeRealEquiv_symm,
      RCLike.inner_apply, conj_trivial, mul_one]
  rw [hset]
  exact discreteGaussian_inner_ge_le ZLattice.intLatticeReal hs hr (u := (1 : ℝ)) (by norm_num)

/-- **Two-sided tail bound for `ZLattice.discreteGaussianInt`:** for `s > 0` and `r ≥ 0`,
`Pr_{z ~ discreteGaussianInt s hs 0}[r ≤ |z|] ≤ 2 exp (-π r² / s²)`. -/
theorem discreteGaussianInt_toOuterMeasure_abs_ge_le {s r : ℝ} (hs : 0 < s) (hr : 0 ≤ r) :
    (ZLattice.discreteGaussianInt s hs 0).toOuterMeasure {z : ℤ | r ≤ |(z : ℝ)|} ≤
      ENNReal.ofReal (2 * Real.exp (-Real.pi * r ^ 2 / s ^ 2)) := by
  have hsub : {z : ℤ | r ≤ |(z : ℝ)|} ⊆ {z : ℤ | r ≤ (z : ℝ)} ∪ {z : ℤ | r ≤ (-(z : ℝ))} := by
    intro z hz
    rcases le_or_gt 0 (z : ℝ) with h0 | h0
    · exact Or.inl (by simpa [abs_of_nonneg h0] using hz)
    · exact Or.inr (by simpa [abs_of_neg h0] using hz)
  have hlow : (ZLattice.discreteGaussianInt s hs 0).toOuterMeasure {z : ℤ | r ≤ -(z : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-Real.pi * r ^ 2 / s ^ 2)) := by
    rw [ZLattice.discreteGaussianInt_eq_map, PMF.toOuterMeasure_map_apply]
    have hset : (ZLattice.intLatticeRealEquiv.symm ⁻¹' {z : ℤ | r ≤ -(z : ℝ)}) =
        {z : ZLattice.intLatticeReal | r ≤ ⟪(-1 : ℝ), (z : ℝ)⟫} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, ZLattice.coe_intLatticeRealEquiv_symm,
        RCLike.inner_apply, conj_trivial, mul_neg_one]
    rw [hset]
    exact discreteGaussian_inner_ge_le ZLattice.intLatticeReal hs hr (u := (-1 : ℝ)) (by norm_num)
  calc (ZLattice.discreteGaussianInt s hs 0).toOuterMeasure {z : ℤ | r ≤ |(z : ℝ)|}
      ≤ (ZLattice.discreteGaussianInt s hs 0).toOuterMeasure
          ({z : ℤ | r ≤ (z : ℝ)} ∪ {z : ℤ | r ≤ -(z : ℝ)}) :=
        (ZLattice.discreteGaussianInt s hs 0).toOuterMeasure.mono hsub
    _ ≤ (ZLattice.discreteGaussianInt s hs 0).toOuterMeasure {z : ℤ | r ≤ (z : ℝ)} +
          (ZLattice.discreteGaussianInt s hs 0).toOuterMeasure {z : ℤ | r ≤ -(z : ℝ)} :=
        MeasureTheory.measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-Real.pi * r ^ 2 / s ^ 2)) +
          ENNReal.ofReal (Real.exp (-Real.pi * r ^ 2 / s ^ 2)) :=
        add_le_add (discreteGaussianInt_toOuterMeasure_Ici_le hs hr) hlow
    _ = ENNReal.ofReal (2 * Real.exp (-Real.pi * r ^ 2 / s ^ 2)) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]

/-- **Sub-Gaussian MGF bound for `N_ℤ(0, σ²)`** [CanonneKamathSteinke2020, Lemma 16]:
for `σ > 0` and `t : ℝ`, `E_{X ~ N_ℤ(0, σ²)}[exp (t * X)] ≤ exp (t² σ² / 2)`. -/
theorem discreteGaussian_mgf_le {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    (∑' z : ℤ, (discreteGaussian σ hσ 0 z).toReal * Real.exp (t * (z : ℝ))) ≤
      Real.exp (t ^ 2 * σ ^ 2 / 2) := by
  refine (discreteGaussianInt_mgf_le (s := σ * Real.sqrt (2 * Real.pi))
    (by positivity) t).trans_eq ?_
  rw [width_sq_eq]
  congr 1
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]
  ring

/-- The centered discrete Gaussian `N_ℤ(0, σ²)` has expectation `0`. -/
theorem discreteGaussian_mean {σ : ℝ} (hσ : 0 < σ) :
    (∑' z : ℤ, (discreteGaussian σ hσ 0 z).toReal * (z : ℝ)) = 0 := by
  have hneg :
      (∑' z : ℤ, (discreteGaussian σ hσ 0 z).toReal * (z : ℝ)) =
        -(∑' z : ℤ, (discreteGaussian σ hσ 0 z).toReal * (z : ℝ)) := by
    calc (∑' z : ℤ, (discreteGaussian σ hσ 0 z).toReal * (z : ℝ))
        = ∑' z : ℤ, (discreteGaussian σ hσ 0 (-z)).toReal * ((-z : ℤ) : ℝ) :=
          ((Equiv.neg ℤ).tsum_eq _).symm
      _ = ∑' z : ℤ, -((discreteGaussian σ hσ 0 z).toReal * (z : ℝ)) := by
          refine tsum_congr fun z => ?_
          have hsym : discreteGaussian σ hσ 0 (-z) = discreteGaussian σ hσ 0 z := by
            have h := congrFun (congrArg DFunLike.coe (discreteGaussian_map_neg σ hσ)) z
            rw [Probability.PMF.map_apply_eq_of_unique _ (a₀ := -z) (neg_neg z)
              fun _ _ heq => by omega] at h
            exact h
          simp [hsym]
      _ = -(∑' z : ℤ, (discreteGaussian σ hσ 0 z).toReal * (z : ℝ)) := tsum_neg
  linarith

/-- **Variance bound for `N_ℤ(0, σ²)`** [CanonneKamathSteinke2020, Corollary 17]:
for `σ > 0`, `E_{X ~ N_ℤ(0, σ²)}[X²] ≤ σ²` (and `E[X] = 0` by `discreteGaussian_mean`). -/
theorem discreteGaussian_second_moment_le {σ : ℝ} (hσ : 0 < σ) :
    (∑' z : ℤ, (discreteGaussian σ hσ 0 z).toReal * (z : ℝ) ^ 2) ≤ σ ^ 2 := by
  have h := tsum_discreteGaussian_mul_inner_sq_le ZLattice.intLatticeReal
    (s := σ * Real.sqrt (2 * Real.pi)) (by positivity) (1 : ℝ)
  have htsum :
      (∑' z : ℤ, (discreteGaussian σ hσ 0 z).toReal * (z : ℝ) ^ 2) =
        ∑' z : ZLattice.intLatticeReal,
          (ZLattice.discreteGaussian ZLattice.intLatticeReal
            (σ * Real.sqrt (2 * Real.pi)) (by positivity) 0 z).toReal *
            ⟪(1 : ℝ), (z : ℝ)⟫ ^ 2 := by
    rw [← ZLattice.intLatticeRealEquiv.toEquiv.tsum_eq]
    refine tsum_congr fun z => ?_
    have he : ZLattice.intLatticeRealEquiv.toEquiv z = ZLattice.intLatticeRealEquiv z := rfl
    rw [discreteGaussian, discreteGaussianInt_apply_eq_lattice (by positivity) z, he,
      ZLattice.coe_intLatticeRealEquiv, RCLike.inner_apply, conj_trivial, mul_one]
  rw [htsum]
  refine h.trans_eq ?_
  rw [width_sq_eq, norm_one, one_pow, mul_one]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]

/-- **Upper sub-Gaussian tail bound for `N_ℤ(0, σ²)`** [CanonneKamathSteinke2020, Corollary 17]:
for `σ > 0` and `r ≥ 0`, `Pr_{X ~ N_ℤ(0, σ²)}[r ≤ X] ≤ exp (-r² / (2 σ²))`. -/
theorem discreteGaussian_toOuterMeasure_Ici_le {σ r : ℝ} (hσ : 0 < σ) (hr : 0 ≤ r) :
    (discreteGaussian σ hσ 0).toOuterMeasure {z : ℤ | r ≤ (z : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-r ^ 2 / (2 * σ ^ 2))) := by
  refine (discreteGaussianInt_toOuterMeasure_Ici_le (s := σ * Real.sqrt (2 * Real.pi))
    (by positivity) hr).trans_eq ?_
  rw [width_sq_eq]
  congr 2
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi, hσ.ne']

/-- **Two-sided sub-Gaussian tail bound for `N_ℤ(0, σ²)`:** for `σ > 0` and `r ≥ 0`,
`Pr_{X ~ N_ℤ(0, σ²)}[r ≤ |X|] ≤ 2 exp (-r² / (2 σ²))`. -/
theorem discreteGaussian_toOuterMeasure_abs_ge_le {σ r : ℝ} (hσ : 0 < σ) (hr : 0 ≤ r) :
    (discreteGaussian σ hσ 0).toOuterMeasure {z : ℤ | r ≤ |(z : ℝ)|} ≤
      ENNReal.ofReal (2 * Real.exp (-r ^ 2 / (2 * σ ^ 2))) := by
  refine (discreteGaussianInt_toOuterMeasure_abs_ge_le (s := σ * Real.sqrt (2 * Real.pi))
    (by positivity) hr).trans_eq ?_
  rw [width_sq_eq]
  congr 3
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi, hσ.ne']

/-- **Accuracy tail bound for the 1-D discrete Gaussian mechanism:** for `σ > 0`, `r ≥ 0`, and
any query `q : D → ℤ`, the additive error `|y - q x|` of `addNoise q (discreteGaussian σ hσ 0) x`
is at least `r` with probability at most `2 exp (-r² / (2 σ²))`. -/
theorem addNoise_discreteGaussian_toOuterMeasure_abs_sub_le {D : Type*}
    (q : D → ℤ) {σ r : ℝ} (hσ : 0 < σ) (hr : 0 ≤ r) (x : D) :
    (addNoise q (discreteGaussian σ hσ 0) x).toOuterMeasure
        {y : ℤ | r ≤ |((y - q x : ℤ) : ℝ)|} ≤
      ENNReal.ofReal (2 * Real.exp (-r ^ 2 / (2 * σ ^ 2))) := by
  have heq :
      (addNoise q (discreteGaussian σ hσ 0) x).toOuterMeasure
          {y : ℤ | r ≤ |((y - q x : ℤ) : ℝ)|} =
        (discreteGaussian σ hσ 0).toOuterMeasure {z : ℤ | r ≤ |(z : ℝ)|} := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply,
      ← (Equiv.addLeft (q x)).tsum_eq]
    refine tsum_congr fun z => ?_
    change Set.indicator {y : ℤ | r ≤ |((y - q x : ℤ) : ℝ)|}
        (addNoise q (discreteGaussian σ hσ 0) x) (q x + z) = _
    by_cases hz : r ≤ |(z : ℝ)|
    · simp only [Set.indicator_of_mem, Set.mem_ofPred_eq, add_sub_cancel_left, hz, addNoise_apply]
    · simp only [Set.indicator_of_notMem, Set.mem_ofPred_eq, add_sub_cancel_left, hz,
        not_false_eq_true]
  exact heq.trans_le (discreteGaussian_toOuterMeasure_abs_ge_le hσ hr)

end IntTails

end Cslib.Privacy
