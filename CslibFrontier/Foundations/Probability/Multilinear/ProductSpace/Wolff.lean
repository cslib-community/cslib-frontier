/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Probability.Multilinear.ProductSpace.EfronStein
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Hyperbolic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.OneAddRpow
import CslibFrontier.Foundations.BooleanAnalysis.Hypercontractivity.TwoPoint
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wolff's Sharp Hypercontractivity Theorem for Finite Probability Spaces

Sharp `(p, 2)` and `(2, q)` hypercontractivity for arbitrary finite probability spaces `(Ω, P)`
with minimum atom mass `α ≤ P.minAtom`, following [Bonami1970], [Beckner1975],
[LatalaOleszkiewicz1994], [ODonnell2014] (Chapter 10: Theorem 10.18, Corollary 10.20, and
Exercises 10.18-10.21), Wolff (2007, *Hypercontractivity of simple random variables*, Studia
Math. 180(3):219-236), and Mossel (2010, arXiv:math/0703683v6, Section 3, Theorem 3.17 and
Proposition 3.18). The limiting endpoint `q = ∞` and sharpness optimality are omitted.

## Main definitions

* `Cslib.Probability.ProductSpace.lpNormDist`: weighted `L^q` norm `(E_D[|f|^q])^(1/q)` on a
  `FinDist ℝ Ω`.
* `Cslib.Probability.ProductSpace.wolffEta`: sharp Wolff/Oleszkiewicz `(2, q)` hypercontractivity
  constant `η(q, α)` for `q ≥ 2` and `0 < α ≤ 1 / 2`.

## Main results

* `Cslib.Probability.ProductSpace.wolffEta_two`, `wolffEta_pos`, `wolffEta_le_inv_sqrt`,
  `wolffEta_lt_one`, `wolffEta_mono`, `wolffEta_three`, `wolffEta_three_lower_bound`: analytic
  properties and exact `q = 3` constant `(1 / 2) * α ^ (1 / 6) ≤ wolffEta 3 α`.
* `Cslib.Probability.ProductSpace.twoPoint_latala_oleszkiewicz`: Latała-Oleszkiewicz two-point
  `(p, 2)` inequality for `1 < p < 2` and `0 < lam ≤ 1 / 2`.
* `Cslib.Probability.ProductSpace.exists_nonneg_latala_minimizer`,
  `Cslib.Probability.ProductSpace.latala_minimizer_card_image_le_two`: Wolff's variational
  reduction showing the `(p, 2)` minimizer on any finite probability space is nonnegative and takes
  at most two values.
* `Cslib.Probability.ProductSpace.lpNormDist_two_noiseOp_one_le`: Wolff's `(p, 2)` theorem.
* `Cslib.Probability.ProductSpace.lpNormDist_noiseOp_one_le`: Wolff's `(2, q)` hypercontractivity
  theorem for `2 ≤ q` (Mossel 2010, Theorem 3.17; [ODonnell2014, Theorem 10.18, Corollary 10.20]).

## References

* [A. Bonami, *Étude des coefficients de Fourier des fonctions de `L^p(G)`*][Bonami1970]
* [W. Beckner, *Inequalities in Fourier analysis*][Beckner1975]
* [R. Latała and K. Oleszkiewicz, *On the best constant in the Khinchin-Kahane
  inequality*][LatalaOleszkiewicz1994]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Chapter 10 (Theorem 10.18,
  Corollary 10.20, Exercises 10.18-10.21)
* P. Wolff, *Hypercontractivity of simple random variables*, Studia Math. 180(3):219-236 (2007)
* E. Mossel, *Gaussian Bounds for Noise Correlation of Functions*, GAFA 19:1713-1756 (2010),
  arXiv:math/0703683v6, Section 3 (Theorem 3.17, Proposition 3.18)
-/

public section

open Finset MeasureTheory Real Filter Topology
open scoped BigOperators ENNReal

namespace Cslib.Probability.ProductSpace

/-! ### 1. Weighted `L^q` norms on finite distributions -/

/-- Weighted `L^q` norm `(E_D[|f|^q])^(1/q)` of a real function under `D : FinDist ℝ Ω`. -/
@[expose] noncomputable def lpNormDist {Ω : Type*} [Fintype Ω] (D : FinDist ℝ Ω) (q : ℝ)
    (f : Ω → ℝ) : ℝ :=
  (D.expect fun ω => |f ω| ^ q) ^ q⁻¹

section LpNormDist

variable {Ω : Type*} [Fintype Ω]

theorem expect_abs_rpow_nonneg (D : FinDist ℝ Ω) (q : ℝ) (f : Ω → ℝ) :
    0 ≤ D.expect fun ω => |f ω| ^ q :=
  D.expect_nonneg fun _ => rpow_nonneg (abs_nonneg _) q

theorem lpNormDist_nonneg (D : FinDist ℝ Ω) (q : ℝ) (f : Ω → ℝ) : 0 ≤ lpNormDist D q f :=
  rpow_nonneg (expect_abs_rpow_nonneg D q f) _

scoped grind_pattern lpNormDist_nonneg => lpNormDist D q f

theorem lpNormDist_rpow (D : FinDist ℝ Ω) {q : ℝ} (hq : q ≠ 0) (f : Ω → ℝ) :
    lpNormDist D q f ^ q = D.expect fun ω => |f ω| ^ q :=
  rpow_inv_rpow (expect_abs_rpow_nonneg D q f) hq

theorem lpNormDist_two (D : FinDist ℝ Ω) (f : Ω → ℝ) :
    lpNormDist D 2 f = √(D.expect fun ω => f ω ^ 2) := by
  have h (ω : Ω) : |f ω| ^ (2 : ℝ) = f ω ^ 2 := by rw [rpow_two, sq_abs]
  simp only [lpNormDist, h, sqrt_eq_rpow, one_div]

theorem lpNormDist_two_sq (D : FinDist ℝ Ω) (f : Ω → ℝ) :
    lpNormDist D 2 f ^ 2 = D.expect fun ω => f ω ^ 2 := by
  rw [lpNormDist_two, sq_sqrt (D.expect_nonneg fun _ => sq_nonneg _)]

/-- Weighted Cauchy-Schwarz on `FinDist ℝ Ω`: `E_D[f * g] ≤ ‖f‖_2 * ‖g‖_2`. -/
theorem expect_mul_le_lpNormDist_two (D : FinDist ℝ Ω) (f g : Ω → ℝ) :
    D.expect (fun ω => f ω * g ω) ≤ lpNormDist D 2 f * lpNormDist D 2 g := by
  rw [lpNormDist_two, lpNormDist_two, ← Real.sqrt_mul (D.expect_nonneg fun _ => sq_nonneg _)]
  refine Real.le_sqrt_of_sq_le ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ
    (fun ω => √(D.pmf ω) * f ω) (fun ω => √(D.pmf ω) * g ω)
  have h1 : ∑ ω, (√(D.pmf ω) * f ω) * (√(D.pmf ω) * g ω) = D.expect fun ω => f ω * g ω :=
    sum_congr rfl fun ω _ => by
      calc √(D.pmf ω) * f ω * (√(D.pmf ω) * g ω)
          = (√(D.pmf ω) * √(D.pmf ω)) * (f ω * g ω) := by ring
        _ = D.pmf ω * (f ω * g ω) := by rw [Real.mul_self_sqrt (D.nonneg ω)]
  have h2 (h : Ω → ℝ) : ∑ ω, (√(D.pmf ω) * h ω) ^ 2 = D.expect fun ω => h ω ^ 2 :=
    sum_congr rfl fun ω _ => by rw [mul_pow, Real.sq_sqrt (D.nonneg ω)]
  rwa [h1, h2 f, h2 g] at hcs

/-- Bridge from `D.toPMF.toMeasure` Lebesgue integral to `D.expect`. -/
theorem lintegral_toPMF_abs_rpow [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (D : FinDist ℝ Ω) {q : ℝ} (hq : 0 ≤ q) (f : Ω → ℝ) :
    ∫⁻ ω, ENNReal.ofReal |f ω| ^ q ∂D.toPMF.toMeasure =
      ENNReal.ofReal (D.expect fun ω => |f ω| ^ q) := by
  rw [lintegral_fintype, FinDist.expect,
    ENNReal.ofReal_sum_of_nonneg fun ω _ => mul_nonneg (D.nonneg ω) (rpow_nonneg (abs_nonneg _) _)]
  refine sum_congr rfl fun ω _ => ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton ω), D.toPMF_apply,
    ENNReal.ofReal_mul (D.nonneg ω), ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq, mul_comm]

end LpNormDist

/-! ### 2. Wolff's sharp hypercontractivity constant -/

/-- The sharp Wolff/Oleszkiewicz `(2, q)`-hypercontractivity constant `η(q, α)` for `q ≥ 2` and
`0 < α ≤ 1 / 2` (Wolff 2007; Mossel 2010, Theorem 3.17; [ODonnell2014, Theorem 10.18]). -/
@[expose] noncomputable def wolffEta (q α : ℝ) : ℝ :=
  if α = 1 / 2 then (√(q - 1))⁻¹
  else
    ((((1 - α) / α) ^ (1 - q⁻¹) - ((1 - α) / α) ^ (-(1 - q⁻¹))) /
      (((1 - α) / α) ^ q⁻¹ - ((1 - α) / α) ^ (-q⁻¹))) ^ (-(1 / 2 : ℝ))

@[simp, scoped grind =]
theorem wolffEta_half (q : ℝ) : wolffEta q 2⁻¹ = (√(q - 1))⁻¹ := by
  rw [wolffEta, ite_eq_left (by norm_num)]

/-- At `q = 2`, the Wolff constant equals `1` for every `0 < α < 1`. -/
@[simp, scoped grind =]
theorem wolffEta_two {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : wolffEta 2 α = 1 := by
  by_cases h : α = 1 / 2
  · rw [h, one_div, wolffEta_half]
    norm_num
  · set A := (1 - α) / α
    have hA0 : 0 < A := div_pos (by linarith) hα0
    have hA1 : A ≠ 1 := fun heq => h (by
      have := (div_eq_one_iff_eq hα0.ne').mp heq
      linarith)
    have hden : A ^ (2 : ℝ)⁻¹ - A ^ (-(2 : ℝ)⁻¹) ≠ 0 := by
      intro heq
      have hsq : A ^ (2 : ℝ)⁻¹ * A ^ (2 : ℝ)⁻¹ = A ^ (2 : ℝ)⁻¹ * A ^ (-(2 : ℝ)⁻¹) :=
        congrArg (A ^ (2 : ℝ)⁻¹ * ·) (sub_eq_zero.mp heq)
      rw [← Real.rpow_add hA0, ← Real.rpow_add hA0, add_neg_cancel, Real.rpow_zero,
        show (2 : ℝ)⁻¹ + 2⁻¹ = 1 by norm_num, Real.rpow_one] at hsq
      exact hA1 hsq
    rw [wolffEta, ite_eq_right h, show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num, div_self hden,
      Real.one_rpow]

/-- For `0 < x ≤ y`, `sinh x / x ≤ sinh y / y`. -/
private theorem sinh_div_le_sinh_div {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.sinh x / x ≤ Real.sinh y / y := by
  have hmono : MonotoneOn (fun t : ℝ => Real.sinh t / t) (Set.Ioi 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
      (Real.continuous_sinh.continuousOn.div continuousOn_id fun _ ht => ht.ne')
      (fun t ht => by
        rw [interior_Ioi] at ht
        have hd : HasDerivAt (fun u => Real.sinh u / u)
            ((Real.cosh t * t - Real.sinh t) / t ^ 2) t := by
          convert (Real.hasDerivAt_sinh t).div (hasDerivAt_id t) ht.ne' using 1
          · rfl
          · simp only [id_eq]
            ring
        exact hd.hasDerivWithinAt)
      (fun t ht => by
        rw [interior_Ioi] at ht
        exact div_nonneg
          (sub_nonneg.mpr (mul_comm t (Real.cosh t) ▸ Real.sinh_le_mul_cosh ht.le))
          (sq_nonneg t))
  exact hmono hx (hx.trans_le hxy) hxy

/-- For `0 < x ≤ y`, `x * cosh x / sinh x ≤ y * cosh y / sinh y`. -/
private theorem mul_cosh_div_sinh_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    x * Real.cosh x / Real.sinh x ≤ y * Real.cosh y / Real.sinh y := by
  have hmono : MonotoneOn (fun t : ℝ => t * Real.cosh t / Real.sinh t) (Set.Ioi 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
      ((continuousOn_id.mul Real.continuous_cosh.continuousOn).div
        Real.continuous_sinh.continuousOn fun _ ht => (Real.sinh_pos_iff.mpr ht).ne')
      (fun t ht => by
        rw [interior_Ioi] at ht
        have hd : HasDerivAt (fun u => u * Real.cosh u / Real.sinh u)
            ((Real.sinh t * Real.cosh t - t) / Real.sinh t ^ 2) t := by
          convert ((hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)).div
            (Real.hasDerivAt_sinh t) (Real.sinh_pos_iff.mpr ht).ne' using 1
          · rfl
          · simp only [id_eq, Pi.mul_apply]
            have hcs := Real.cosh_sq_sub_sinh_sq t
            have hnum : (1 * Real.cosh t + t * Real.sinh t) * Real.sinh t -
                t * Real.cosh t * Real.cosh t = Real.sinh t * Real.cosh t - t := by
              calc (1 * Real.cosh t + t * Real.sinh t) * Real.sinh t -
                    t * Real.cosh t * Real.cosh t
                  = Real.sinh t * Real.cosh t - t * (Real.cosh t ^ 2 - Real.sinh t ^ 2) := by ring
                _ = Real.sinh t * Real.cosh t - t := by rw [hcs, mul_one]
            rw [hnum]
        exact hd.hasDerivWithinAt)
      (fun t ht => by
        rw [interior_Ioi] at ht
        have h2 := Real.self_le_sinh_iff.mpr (by linarith [Set.mem_Ioi.mp ht] : 0 ≤ 2 * t)
        rw [Real.sinh_two_mul] at h2
        exact div_nonneg (by linarith) (sq_nonneg _))
  exact hmono hx (hx.trans_le hxy) hxy

/-- Sinh ratio representation of `wolffEta q α ^ 2` for `2 ≤ q` and `0 < α < 1 / 2`. -/
private theorem wolffEta_sq_eq_sinh_div {q α : ℝ} (hq : 2 ≤ q) (hα0 : 0 < α) (hα : α < 1 / 2) :
    wolffEta q α ^ 2 =
      Real.sinh (Real.log ((1 - α) / α) / q) /
        Real.sinh (Real.log ((1 - α) / α) * (1 - q⁻¹)) := by
  have hq0 : 0 < q := by linarith
  have hA1 : 1 < (1 - α) / α := (one_lt_div hα0).mpr (by linarith)
  have hu : 0 < Real.log ((1 - α) / α) := Real.log_pos hA1
  have hA0 : 0 < (1 - α) / α := by linarith
  have hsinh (c : ℝ) : ((1 - α) / α) ^ c - ((1 - α) / α) ^ (-c) =
      2 * Real.sinh (Real.log ((1 - α) / α) * c) := by
    rw [Real.rpow_def_of_pos hA0, Real.rpow_def_of_pos hA0, Real.sinh_eq, mul_neg]
    ring
  have h1q : 0 < 1 - q⁻¹ := by
    rw [sub_pos, inv_lt_one_iff₀]
    right
    linarith
  have hnum_pos := Real.sinh_pos_iff.mpr (mul_pos hu h1q)
  have hden_pos := Real.sinh_pos_iff.mpr (mul_pos hu (inv_pos.mpr hq0))
  rw [wolffEta, ite_eq_right hα.ne, hsinh (1 - q⁻¹), hsinh q⁻¹, mul_div_mul_left _ _ two_ne_zero,
    ← Real.rpow_natCast _ 2, ← Real.rpow_mul (div_nonneg hnum_pos.le hden_pos.le)]
  have hexp : -(1 / 2 : ℝ) * (2 : ℕ) = -1 := by norm_num
  rw [hexp, Real.rpow_neg_one, inv_div, ← div_eq_mul_inv (Real.log ((1 - α) / α)) q]

/-- `wolffEta q α` is strictly positive for `q ≥ 2` and `0 < α ≤ 1 / 2`. -/
theorem wolffEta_pos {q α : ℝ} (hq : 2 ≤ q) (hα0 : 0 < α) (hα : α ≤ 1 / 2) :
    0 < wolffEta q α := by
  by_cases h : α = 1 / 2
  · rw [h, one_div, wolffEta_half]
    exact inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  · have hA1 : 1 < (1 - α) / α := (one_lt_div hα0).mpr (by linarith [lt_of_le_of_ne hα h])
    have hc1 : 0 < 1 - q⁻¹ := by
      rw [sub_pos, inv_lt_one_iff₀]
      right
      linarith
    have hc2 : 0 < q⁻¹ := inv_pos.mpr (by linarith)
    have h1 : 0 < ((1 - α) / α) ^ (1 - q⁻¹) - ((1 - α) / α) ^ (-(1 - q⁻¹)) := by
      linarith [Real.one_lt_rpow hA1 hc1,
        Real.rpow_lt_one_of_one_lt_of_neg hA1 (neg_lt_zero.mpr hc1)]
    have h2 : 0 < ((1 - α) / α) ^ q⁻¹ - ((1 - α) / α) ^ (-q⁻¹) := by
      linarith [Real.one_lt_rpow hA1 hc2,
        Real.rpow_lt_one_of_one_lt_of_neg hA1 (neg_lt_zero.mpr hc2)]
    rw [wolffEta, ite_eq_right h]
    exact Real.rpow_pos_of_pos (div_pos h1 h2) _

scoped grind_pattern wolffEta_pos => wolffEta q α

/-- The Wolff constant never exceeds the Gaussian constant `(√(q - 1))⁻¹` for `q ≥ 2`. -/
theorem wolffEta_le_inv_sqrt {q α : ℝ} (hq : 2 ≤ q) (hα0 : 0 < α) (hα : α ≤ 1 / 2) :
    wolffEta q α ≤ (√(q - 1))⁻¹ := by
  by_cases h : α = 1 / 2
  · rw [h, one_div, wolffEta_half]
  · have hlt : α < 1 / 2 := lt_of_le_of_ne hα h
    have hu : 0 < Real.log ((1 - α) / α) := Real.log_pos ((one_lt_div hα0).mpr (by linarith))
    have hq0 : 0 < q := by linarith
    have h1q : 0 < 1 - q⁻¹ := by
      rw [sub_pos, inv_lt_one_iff₀]
      right
      linarith
    have hle : Real.log ((1 - α) / α) / q ≤ Real.log ((1 - α) / α) * (1 - q⁻¹) := by
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ hu.le
      rw [le_sub_iff_add_le, ← two_mul]
      exact (mul_inv_le_iff₀ hq0).mpr (by linarith)
    have hsd := sinh_div_le_sinh_div (div_pos hu hq0) hle
    have hsp := Real.sinh_pos_iff.mpr (mul_pos hu h1q)
    have hsq : wolffEta q α ^ 2 ≤ ((√(q - 1))⁻¹) ^ 2 := by
      rw [wolffEta_sq_eq_sinh_div hq hα0 hlt, inv_pow, sq_sqrt (by linarith), div_le_iff₀ hsp]
      have hmul := (div_le_iff₀ (div_pos hu hq0)).mp hsd
      have hratio : Real.sinh (Real.log ((1 - α) / α) * (1 - q⁻¹)) /
          (Real.log ((1 - α) / α) * (1 - q⁻¹)) * (Real.log ((1 - α) / α) / q) =
          (q - 1)⁻¹ * Real.sinh (Real.log ((1 - α) / α) * (1 - q⁻¹)) := by
        field_simp [hu.ne', hq0.ne', (show q - 1 ≠ 0 by linarith)]
      linarith
    exact le_of_sq_le_sq hsq (inv_nonneg.mpr (sqrt_nonneg _))

/-- `wolffEta q α` is strictly less than `1` for `q > 2` and `0 < α ≤ 1 / 2`. -/
theorem wolffEta_lt_one {q α : ℝ} (hq : 2 < q) (hα0 : 0 < α) (hα : α ≤ 1 / 2) :
    wolffEta q α < 1 := by
  refine (wolffEta_le_inv_sqrt hq.le hα0 hα).trans_lt ?_
  rw [inv_lt_one_iff₀]
  right
  rw [lt_sqrt zero_le_one]
  linarith

/-- Monotonicity of `wolffEta q α` in `α ∈ (0, 1 / 2]` for `q ≥ 2`. -/
theorem wolffEta_mono {q α₁ α₂ : ℝ} (hq : 2 ≤ q) (hα1 : 0 < α₁) (h12 : α₁ ≤ α₂)
    (hα2 : α₂ ≤ 1 / 2) : wolffEta q α₁ ≤ wolffEta q α₂ := by
  by_cases h2 : α₂ = 1 / 2
  · rw [h2, one_div, wolffEta_half]
    exact wolffEta_le_inv_sqrt hq hα1 (h12.trans hα2)
  · have hα2' : α₂ < 1 / 2 := lt_of_le_of_ne hα2 h2
    have hα1' : α₁ < 1 / 2 := h12.trans_lt hα2'
    have hq0 : 0 < q := by linarith
    have h1q : 0 < 1 - q⁻¹ := by
      rw [sub_pos, inv_lt_one_iff₀]
      right
      linarith
    set u₁ := Real.log ((1 - α₁) / α₁)
    set u₂ := Real.log ((1 - α₂) / α₂)
    have hu2 : 0 < u₂ := Real.log_pos ((one_lt_div (hα1.trans_le h12)).mpr (by linarith))
    have hu21 : u₂ ≤ u₁ := Real.log_le_log (div_pos (by linarith) (hα1.trans_le h12)) <| by
      rw [div_le_div_iff₀ (hα1.trans_le h12) hα1]
      nlinarith
    have hanti : AntitoneOn
        (fun u : ℝ => Real.log (Real.sinh (u / q)) - Real.log (Real.sinh (u * (1 - q⁻¹))))
        (Set.Ioi 0) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
        ((ContinuousOn.log (Real.continuous_sinh.comp (continuous_id.div_const q)).continuousOn
          fun _ hu => (Real.sinh_pos_iff.mpr (div_pos hu hq0)).ne').sub
          (ContinuousOn.log (Real.continuous_sinh.comp
            (continuous_id.mul continuous_const)).continuousOn
            fun _ hu => (Real.sinh_pos_iff.mpr (mul_pos hu h1q)).ne'))
        (fun u hu => by
          rw [interior_Ioi] at hu
          exact ((((hasDerivAt_id u).div_const q).sinh.log
            (Real.sinh_pos_iff.mpr (div_pos hu hq0)).ne').sub
            (((hasDerivAt_id u).mul_const (1 - q⁻¹)).sinh.log
              (Real.sinh_pos_iff.mpr (mul_pos hu h1q)).ne')).hasDerivWithinAt)
        (fun u hu => by
          rw [interior_Ioi] at hu
          have hle : u / q ≤ u * (1 - q⁻¹) := by
            rw [div_eq_mul_inv]
            refine mul_le_mul_of_nonneg_left ?_ hu.le
            rw [le_sub_iff_add_le, ← two_mul]
            exact (mul_inv_le_iff₀ hq0).mpr (by linarith)
          have hm := mul_cosh_div_sinh_mono (div_pos hu hq0) hle
          dsimp only [id_eq]
          have hdiff : Real.cosh (u / q) * (1 / q) / Real.sinh (u / q) -
              Real.cosh (u * (1 - q⁻¹)) * (1 * (1 - q⁻¹)) / Real.sinh (u * (1 - q⁻¹)) =
              ((u / q) * Real.cosh (u / q) / Real.sinh (u / q) -
                (u * (1 - q⁻¹)) * Real.cosh (u * (1 - q⁻¹)) / Real.sinh (u * (1 - q⁻¹))) / u := by
            field_simp [hu.ne']
          rw [hdiff]
          exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hm) hu.le)
    have hlog := hanti hu2 (hu2.trans_le hu21) hu21
    dsimp only at hlog
    have hsp1 := Real.sinh_pos_iff.mpr (div_pos (hu2.trans_le hu21) hq0)
    have hsp2 := Real.sinh_pos_iff.mpr (mul_pos (hu2.trans_le hu21) h1q)
    have hsp3 := Real.sinh_pos_iff.mpr (div_pos hu2 hq0)
    have hsp4 := Real.sinh_pos_iff.mpr (mul_pos hu2 h1q)
    rw [← Real.log_div hsp1.ne' hsp2.ne', ← Real.log_div hsp3.ne' hsp4.ne',
      Real.log_le_log_iff (div_pos hsp1 hsp2) (div_pos hsp3 hsp4),
      ← wolffEta_sq_eq_sinh_div hq hα1 hα1',
      ← wolffEta_sq_eq_sinh_div hq (hα1.trans_le h12) hα2'] at hlog
    exact le_of_sq_le_sq hlog (wolffEta_pos hq (hα1.trans_le h12) hα2).le

/-- Exact formula for `wolffEta 3 α`: `η(3, α) = (A^(1/3) + A^(-1/3))^(-1/2)` where
`A = (1 - α) / α` (Mossel 2010, Proposition 3.18). -/
theorem wolffEta_three {α : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 2) :
    wolffEta 3 α =
      (((1 - α) / α) ^ (1 / 3 : ℝ) + ((1 - α) / α) ^ (-(1 / 3 : ℝ))) ^ (-(1 / 2 : ℝ)) := by
  by_cases h : α = 1 / 2
  · rw [h, one_div, wolffEta_half]
    have h1 : (1 - (2⁻¹ : ℝ)) / 2⁻¹ = 1 := by norm_num
    rw [h1, Real.one_rpow, Real.one_rpow, one_add_one_eq_two,
      show (3 : ℝ) - 1 = 2 by norm_num, Real.sqrt_eq_rpow, ← Real.rpow_neg zero_le_two, one_div]
  · rw [wolffEta, ite_eq_right h]
    set A := (1 - α) / α
    have hA1 : 1 < A := (one_lt_div hα0).mpr (by linarith [lt_of_le_of_ne hα h])
    have hA0 : 0 < A := by linarith
    set u := A ^ (1 / 3 : ℝ)
    have hu1 : 1 < u := Real.one_lt_rpow hA1 (by norm_num)
    have hu2 : A ^ (1 - (3 : ℝ)⁻¹) = u ^ 2 := by
      rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hA0.le]
      congr 1
      norm_num
    have hum2 : A ^ (-(1 - (3 : ℝ)⁻¹)) = u⁻¹ ^ 2 := by
      rw [Real.rpow_neg hA0.le, hu2, inv_pow]
    have hsub : u - u⁻¹ ≠ 0 := by linarith [inv_lt_one_of_one_lt₀ hu1]
    have hA3 : A ^ (3 : ℝ)⁻¹ = u := by rw [← one_div]
    have hdiv : (A ^ (1 - (3 : ℝ)⁻¹) - A ^ (-(1 - (3 : ℝ)⁻¹))) /
        (A ^ (3 : ℝ)⁻¹ - A ^ (-(3 : ℝ)⁻¹)) = u + u⁻¹ := by
      rw [hu2, hum2, Real.rpow_neg hA0.le, hA3, div_eq_iff hsub]
      ring
    rw [hdiv, Real.rpow_neg hA0.le]

/-- Explicit lower bound for `q = 3`: `(1 / 2) * α ^ (1 / 6) ≤ wolffEta 3 α` for `0 < α ≤ 1 / 2`
(Mossel 2010, Proposition 3.18; cf. [ODonnell2014, Corollary 10.20]). -/
theorem wolffEta_three_lower_bound {α : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 2) :
    (1 / 2 : ℝ) * α ^ (1 / 6 : ℝ) ≤ wolffEta 3 α := by
  rw [wolffEta_three hα0 hα]
  set A := (1 - α) / α
  have hA1 : 1 ≤ A := (one_le_div hα0).mpr (by linarith)
  have hA0 : 0 < A := by linarith
  have hA_le : A ≤ α⁻¹ := by
    simp only [A, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hα0.le) (by linarith)
  have h1 : A ^ (-(1 / 3 : ℝ)) ≤ A ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hA1 (by norm_num)
  have h3 : A ^ (1 / 3 : ℝ) ≤ α ^ (-(1 / 3 : ℝ)) := by
    rw [Real.rpow_neg hα0.le, ← Real.inv_rpow hα0.le]
    exact Real.rpow_le_rpow hA0.le hA_le (by norm_num)
  have h2 : A ^ (1 / 3 : ℝ) + A ^ (-(1 / 3 : ℝ)) ≤ 4 * α ^ (-(1 / 3 : ℝ)) := by
    linarith [Real.rpow_nonneg hα0.le (-(1 / 3 : ℝ))]
  have hpos : 0 < A ^ (1 / 3 : ℝ) + A ^ (-(1 / 3 : ℝ)) :=
    add_pos (Real.rpow_pos_of_pos hA0 _) (Real.rpow_pos_of_pos hA0 _)
  have hrpow := Real.rpow_le_rpow_of_nonpos hpos h2 (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  have hrhs : (4 * α ^ (-(1 / 3 : ℝ))) ^ (-(1 / 2 : ℝ)) = (1 / 2 : ℝ) * α ^ (1 / 6 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hα0.le _), ← Real.rpow_mul hα0.le]
    have h4 : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast 2 2,
        ← Real.rpow_mul zero_le_two]
      norm_num
    rw [h4]
    congr 2
    norm_num
  linarith

/-! ### 3. Two-point Latała-Oleszkiewicz inequality -/

/-- For `1 < p < 2`, `t ↦ ((1 + t)^(p-1) - (1 - t)^(p-1)) / t` is monotone on `(0, 1)`. -/
theorem monotoneOn_one_add_rpow_sub_div {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    MonotoneOn (fun t : ℝ => ((1 + t) ^ (p - 1) - (1 - t) ^ (p - 1)) / t) (Set.Ioo 0 1) := by
  have hN : MonotoneOn
      (fun t : ℝ => t * (p - 1) * ((1 + t) ^ (p - 2) + (1 - t) ^ (p - 2)) -
        ((1 + t) ^ (p - 1) - (1 - t) ^ (p - 1))) (Set.Ico 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 1)
      (f' := fun t => t * (p - 1) * (p - 2) * ((1 + t) ^ (p - 3) - (1 - t) ^ (p - 3))) ?_
      (fun t ht => ?_) (fun t ht => ?_)
    · refine ((continuousOn_id.mul continuousOn_const).mul ?_).sub ?_
      · exact ((continuousOn_const.add continuousOn_id).rpow_const fun x hx =>
          Or.inl (show (0 : ℝ) < 1 + x by linarith [hx.1]).ne').add
          ((continuousOn_const.sub continuousOn_id).rpow_const fun x hx =>
          Or.inl (show (0 : ℝ) < 1 - x by linarith [hx.2]).ne')
      · exact ((continuousOn_const.add continuousOn_id).rpow_const fun x hx =>
          Or.inl (show (0 : ℝ) < 1 + x by linarith [hx.1]).ne').sub
          ((continuousOn_const.sub continuousOn_id).rpow_const fun x hx =>
          Or.inl (show (0 : ℝ) < 1 - x by linarith [hx.2]).ne')
    · rw [interior_Ico] at ht
      have hd : HasDerivAt (fun u => u * (p - 1) * ((1 + u) ^ (p - 2) + (1 - u) ^ (p - 2)) -
          ((1 + u) ^ (p - 1) - (1 - u) ^ (p - 1)))
          (t * (p - 1) * (p - 2) * ((1 + t) ^ (p - 3) - (1 - t) ^ (p - 3))) t := by
        convert (((hasDerivAt_id t).mul_const (p - 1)).mul
          ((Real.hasDerivAt_one_add_rpow (p - 2) (by linarith [ht.1])).add
            (Real.hasDerivAt_one_sub_rpow (p - 2) ht.2))).sub
          ((Real.hasDerivAt_one_add_rpow (p - 1) (by linarith [ht.1])).sub
            (Real.hasDerivAt_one_sub_rpow (p - 1) ht.2)) using 1
        · rfl
        · simp only [id_eq, Pi.add_apply,
            show p - 2 - 1 = p - 3 by ring, show p - 1 - 1 = p - 2 by ring]
          ring
      exact hd.hasDerivWithinAt
    · rw [interior_Ico] at ht
      have hpow := Real.rpow_le_rpow_of_nonpos (show (0 : ℝ) < 1 - t by linarith [ht.2])
        (by linarith [ht.1] : 1 - t ≤ 1 + t) (by linarith : p - 3 ≤ 0)
      rw [mul_assoc (t * (p - 1))]
      exact mul_nonneg (mul_nonneg ht.1.le (by linarith))
        (mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.mpr hpow))
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo 0 1)
    (f' := fun t => (t * (p - 1) * ((1 + t) ^ (p - 2) + (1 - t) ^ (p - 2)) -
      ((1 + t) ^ (p - 1) - (1 - t) ^ (p - 1))) / t ^ 2) ?_ (fun t ht => ?_) (fun t ht => ?_)
  · exact (((continuousOn_const.add continuousOn_id).rpow_const fun x hx =>
      Or.inl (show (0 : ℝ) < 1 + x by linarith [hx.1]).ne').sub
      ((continuousOn_const.sub continuousOn_id).rpow_const fun x hx =>
      Or.inl (show (0 : ℝ) < 1 - x by linarith [hx.2]).ne')).div
      continuousOn_id fun _ hx => hx.1.ne'
  · rw [interior_Ioo] at ht
    have hd : HasDerivAt (fun u => ((1 + u) ^ (p - 1) - (1 - u) ^ (p - 1)) / u)
        ((t * (p - 1) * ((1 + t) ^ (p - 2) + (1 - t) ^ (p - 2)) -
          ((1 + t) ^ (p - 1) - (1 - t) ^ (p - 1))) / t ^ 2) t := by
      convert ((Real.hasDerivAt_one_add_rpow (p - 1) (by linarith [ht.1])).sub
        (Real.hasDerivAt_one_sub_rpow (p - 1) ht.2)).div (hasDerivAt_id t) ht.1.ne' using 1
      · rfl
      · simp only [id_eq, Pi.sub_apply, show p - 1 - 1 = p - 2 by ring]
        ring
    exact hd.hasDerivWithinAt
  · rw [interior_Ioo] at ht
    have h0 := hN ⟨le_rfl, zero_lt_one⟩ ⟨ht.1.le, ht.2⟩ ht.1.le
    simp only [zero_mul, add_zero, sub_zero, Real.one_rpow, sub_self] at h0
    exact div_nonneg h0 (sq_nonneg t)

/-- Derivative of `φ(s) = ((1 + √s)^p + (1 - √s)^p)^(2/p)` on `(0, 1)` is monotone for
`1 < p < 2`. -/
private theorem hasDerivAt_and_monotoneOn_one_add_sqrt_rpow {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    let g := fun s : ℝ => (1 + √s) ^ p + (1 - √s) ^ p
    let gp := fun s : ℝ => (p / (2 * √s)) * ((1 + √s) ^ (p - 1) - (1 - √s) ^ (p - 1))
    let φ := fun s : ℝ => g s ^ (2 / p)
    let φp := fun s : ℝ => (2 / p) * g s ^ (2 / p - 1) * gp s
    (∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ (φp s) s) ∧ MonotoneOn φp (Set.Ioo 0 1) := by
  intro g gp φ φp
  have hh := monotoneOn_one_add_rpow_sub_div hp1 hp2
  have hsq {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) : √s ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.sqrt_pos.mpr hs.1, (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hs.2)⟩
  have hg_pos {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) : 0 < g s :=
    add_pos (Real.rpow_pos_of_pos (by linarith [(hsq hs).1]) p)
      (Real.rpow_pos_of_pos (by linarith [(hsq hs).2]) p)
  have hgp_nn {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) : 0 ≤ gp s :=
    mul_nonneg (div_nonneg (by linarith) (by positivity))
      (sub_nonneg.mpr (Real.rpow_le_rpow (by linarith [(hsq hs).2])
        (by linarith [(hsq hs).1]) (by linarith)))
  have hdg {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) : HasDerivAt g (gp s) s := by
    have dsq := Real.hasDerivAt_sqrt hs.1.ne'
    convert ((Real.hasDerivAt_one_add_rpow p (by linarith [(hsq hs).1])).comp s dsq).add
      ((Real.hasDerivAt_one_sub_rpow p (hsq hs).2).comp s dsq) using 1
    · rfl
    · simp only [gp]
      ring
  have hdφ (s : ℝ) (hs : s ∈ Set.Ioo (0 : ℝ) 1) : HasDerivAt φ (φp s) s := by
    convert (hdg hs).rpow_const (p := 2 / p) (Or.inl (hg_pos hs).ne') using 1
    simp only [φp]
    ring
  have hcg : Continuous g :=
    ((Real.continuous_rpow_const (by linarith)).comp
      (continuous_const.add Real.continuous_sqrt)).add
      ((Real.continuous_rpow_const (by linarith)).comp
        (continuous_const.sub Real.continuous_sqrt))
  have hg_mono : MonotoneOn g (Set.Ioo 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo 0 1) hcg.continuousOn
      (fun s hs => (hdg (by rwa [interior_Ioo] at hs)).hasDerivWithinAt)
      (fun s hs => hgp_nn (by rwa [interior_Ioo] at hs))
  refine ⟨hdφ, fun s₁ hs₁ s₂ hs₂ h12 => ?_⟩
  have hgp12 : gp s₁ ≤ gp s₂ := by
    have hrew (s : ℝ) : gp s = (p / 2) * (((1 + √s) ^ (p - 1) - (1 - √s) ^ (p - 1)) / √s) := by
      simp only [gp]
      ring
    rw [hrew s₁, hrew s₂]
    exact mul_le_mul_of_nonneg_left (hh (hsq hs₁) (hsq hs₂) (Real.sqrt_le_sqrt h12)) (by linarith)
  have h2p : 0 ≤ 2 / p - 1 := by
    rw [sub_nonneg, one_le_div (by linarith)]
    linarith
  have h2p0 : 0 ≤ 2 / p := div_nonneg zero_le_two (by linarith)
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hg_pos hs₁).le (hg_mono hs₁ hs₂ h12) h2p) h2p0)
    hgp12 (hgp_nn hs₁) (mul_nonneg h2p0 (Real.rpow_nonneg (hg_pos hs₂).le _))

/-- Convexity tangent lower bound for `φ(z) = ((1 + √z)^p + (1 - √z)^p)^(2/p)` (`1 < p < 2`) on
`[0, 1]`. -/
theorem one_add_sqrt_rpow_tangent_le {p z₀ z : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hz₀0 : 0 < z₀) (hz₀1 : z₀ < 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    let g := fun s : ℝ => (1 + √s) ^ p + (1 - √s) ^ p
    let gp := fun s : ℝ => (p / (2 * √s)) * ((1 + √s) ^ (p - 1) - (1 - √s) ^ (p - 1))
    let φ := fun s : ℝ => g s ^ (2 / p)
    let φp := fun s : ℝ => (2 / p) * g s ^ (2 / p - 1) * gp s
    φ z₀ + φp z₀ * (z - z₀) ≤ φ z := by
  intro g gp φ φp
  obtain ⟨hdφ, hφp_mono⟩ := hasDerivAt_and_monotoneOn_one_add_sqrt_rpow hp1 hp2
  have hcg : Continuous g :=
    ((Real.continuous_rpow_const (by linarith)).comp
      (continuous_const.add Real.continuous_sqrt)).add
      ((Real.continuous_rpow_const (by linarith)).comp
        (continuous_const.sub Real.continuous_sqrt))
  have hcont : ContinuousOn (fun s => φ s - (φ z₀ + φp z₀ * (s - z₀))) (Set.Icc 0 1) :=
    (((Real.continuous_rpow_const (div_nonneg zero_le_two (by linarith))).comp hcg).sub
      (continuous_const.add
        (continuous_const.mul (continuous_id.sub continuous_const)))).continuousOn
  have hdiff {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
      HasDerivAt (fun t => φ t - (φ z₀ + φp z₀ * (t - z₀))) (φp s - φp z₀) s := by
    convert (hdφ s hs).sub
      ((hasDerivAt_const s (φ z₀)).add (((hasDerivAt_id s).sub_const z₀).const_mul (φp z₀)))
      using 1
    · ext t
      simp [φ, g]
    · simp [φp, gp, g]
  rcases le_total z z₀ with hzz₀ | hz₀z
  · have hanti : AntitoneOn (fun s => φ s - (φ z₀ + φp z₀ * (s - z₀))) (Set.Icc 0 z₀) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 z₀)
        (hcont.mono (Set.Icc_subset_Icc_right hz₀1.le))
        (fun s hs => by
          rw [interior_Icc] at hs
          exact (hdiff ⟨hs.1, hs.2.trans hz₀1⟩).hasDerivWithinAt)
        (fun s hs => by
          rw [interior_Icc] at hs
          exact sub_nonpos.mpr (hφp_mono ⟨hs.1, hs.2.trans hz₀1⟩ ⟨hz₀0, hz₀1⟩ hs.2.le))
    have h := hanti ⟨hz0, hzz₀⟩ ⟨hz₀0.le, le_rfl⟩ hzz₀
    linarith
  · have hmono : MonotoneOn (fun s => φ s - (φ z₀ + φp z₀ * (s - z₀))) (Set.Icc z₀ 1) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc z₀ 1)
        (hcont.mono (Set.Icc_subset_Icc_left hz₀0.le))
        (fun s hs => by
          rw [interior_Icc] at hs
          exact (hdiff ⟨hz₀0.trans hs.1, hs.2⟩).hasDerivWithinAt)
        (fun s hs => by
          rw [interior_Icc] at hs
          exact sub_nonneg.mpr (hφp_mono ⟨hz₀0, hz₀1⟩ ⟨hz₀0.trans hs.1, hs.2⟩ hs.1.le))
    have h := hmono ⟨le_rfl, hz₀1.le⟩ ⟨hz₀z, hz1⟩ hz₀z
    linarith

/-- Algebraic form of `wolffEta (p / (p - 1)) lam ^ 2` for `1 < p` and `0 < lam < 1 / 2`. -/
private theorem wolffEta_sq_eq_twoPoint_ratio {p lam : ℝ} (hp1 : 1 < p)
    (hlam0 : 0 < lam) (hlam : lam < 1 / 2) :
    let a := lam ^ p⁻¹
    let b := (1 - lam) ^ p⁻¹
    wolffEta (p / (p - 1)) lam ^ 2 =
      (a ^ 2 * (1 - lam) / lam - b ^ 2 * lam / (1 - lam)) / (b ^ 2 - a ^ 2) := by
  intro a b
  have ha : 0 < a := Real.rpow_pos_of_pos hlam0 _
  have hb : 0 < b := Real.rpow_pos_of_pos (by linarith) _
  have hab : a < b := Real.rpow_lt_rpow hlam0.le (by linarith) (inv_pos.mpr (by linarith))
  set A := (1 - lam) / lam
  have hA0 : 0 < A := div_pos (by linarith) hlam0
  have hA1 : 1 < A := (one_lt_div hlam0).mpr (by linarith)
  have h1q : 1 - (p / (p - 1))⁻¹ = p⁻¹ := by
    field_simp [(show p ≠ 0 by linarith), (show p - 1 ≠ 0 by linarith)]
    ring
  have hqinv : (p / (p - 1))⁻¹ = 1 - p⁻¹ := by linarith
  have hA_p : A ^ p⁻¹ = b / a := Real.div_rpow (by linarith) hlam0.le p⁻¹
  have hA_np : A ^ (-p⁻¹) = a / b := by rw [Real.rpow_neg hA0.le, hA_p, inv_div]
  have hA_q : A ^ (p / (p - 1))⁻¹ = A * (a / b) := by
    rw [hqinv, Real.rpow_sub hA0, Real.rpow_one, hA_p, div_div_eq_mul_div, mul_div_assoc]
  have hA_nq : A ^ (-(p / (p - 1))⁻¹) = A⁻¹ * (b / a) := by
    rw [Real.rpow_neg hA0.le, hA_q, mul_inv, inv_div a b]
  have hnum_pos : 0 < A ^ (1 - (p / (p - 1))⁻¹) - A ^ (-(1 - (p / (p - 1))⁻¹)) := by
    rw [h1q, hA_p, hA_np, sub_pos, div_lt_div_iff₀ hb ha]
    nlinarith
  have hden_pos : 0 < A ^ (p / (p - 1))⁻¹ - A ^ (-(p / (p - 1))⁻¹) := by
    have hc : 0 < (p / (p - 1))⁻¹ := inv_pos.mpr (div_pos (by linarith) (by linarith))
    linarith [Real.one_lt_rpow hA1 hc, Real.rpow_lt_one_of_one_lt_of_neg hA1 (neg_lt_zero.mpr hc)]
  have hsq : wolffEta (p / (p - 1)) lam ^ 2 =
      (A ^ (p / (p - 1))⁻¹ - A ^ (-(p / (p - 1))⁻¹)) /
        (A ^ (1 - (p / (p - 1))⁻¹) - A ^ (-(1 - (p / (p - 1))⁻¹))) := by
    rw [wolffEta, ite_eq_right hlam.ne, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (div_nonneg hnum_pos.le hden_pos.le)]
    have hexp : -(1 / 2 : ℝ) * (2 : ℕ) = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one, inv_div]
  rw [hsq, h1q, hA_p, hA_np, hA_q, hA_nq]
  have hba : b ^ 2 - a ^ 2 ≠ 0 := by nlinarith
  simp only [A]
  field_simp [ha.ne', hb.ne', hlam0.ne', (show (1 : ℝ) - lam ≠ 0 by linarith), hba]

/-- Quadratic-tangent identity relating the two-point variance form to `y² - t₀²`. -/
private theorem twoPoint_quad_identity {a b lam r y : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hlam : lam ≠ 0) (h1lam : 1 - lam ≠ 0) (hba : b - a ≠ 0) (hab : a + b ≠ 0)
    (hr : r = (a ^ 2 * (1 - lam) / lam - b ^ 2 * lam / (1 - lam)) / (b ^ 2 - a ^ 2)) :
    r * (lam * ((1 + y) / a) ^ 2 + (1 - lam) * ((1 - y) / b) ^ 2) +
      (1 - r) * (lam * ((1 + y) / a) + (1 - lam) * ((1 - y) / b)) ^ 2 =
      4 / (a + b) ^ 2 +
        2 * ((1 - lam) / b - lam / a) / (b - a) * (y ^ 2 - ((b - a) / (b + a)) ^ 2) := by
  subst hr
  have hba2 : b ^ 2 - a ^ 2 ≠ 0 := by
    have : b ^ 2 - a ^ 2 = (b - a) * (a + b) := by ring
    rw [this]
    exact mul_ne_zero hba hab
  have hba_add : b + a ≠ 0 := by rwa [add_comm]
  field_simp [ha, hb, hlam, h1lam, hba, hab, hba_add, hba2]
  ring

/-- Normalized asymmetric Latała-Oleszkiewicz tangent inequality on `|y| ≤ 1`. -/
theorem twoPoint_latala_oleszkiewicz_unit {p lam y : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hlam0 : 0 < lam) (hlam : lam < 1 / 2) (hy : |y| ≤ 1) :
    let a := lam ^ p⁻¹
    let b := (1 - lam) ^ p⁻¹
    let r := wolffEta (p / (p - 1)) lam ^ 2
    r * (lam * ((1 + y) / a) ^ 2 + (1 - lam) * ((1 - y) / b) ^ 2) +
      (1 - r) * (lam * ((1 + y) / a) + (1 - lam) * ((1 - y) / b)) ^ 2 ≤
      ((1 + |y|) ^ p + (1 - |y|) ^ p) ^ (2 / p) := by
  intro a b r
  have ha : 0 < a := Real.rpow_pos_of_pos hlam0 _
  have hb : 0 < b := Real.rpow_pos_of_pos (by linarith) _
  have hap : a ^ p = lam := Real.rpow_inv_rpow hlam0.le (by linarith)
  have hbp : b ^ p = 1 - lam := Real.rpow_inv_rpow (by linarith) (by linarith)
  have hab : a < b := Real.rpow_lt_rpow hlam0.le (by linarith) (inv_pos.mpr (by linarith))
  set t₀ := (b - a) / (b + a)
  have ht₀0 : 0 < t₀ := div_pos (by linarith) (by linarith)
  have ht₀1 : t₀ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have htan := one_add_sqrt_rpow_tangent_le hp1 hp2 (sq_pos_of_pos ht₀0)
    (by nlinarith : t₀ ^ 2 < 1) (sq_nonneg y) (by nlinarith [abs_le.mp hy])
  simp only [Real.sqrt_sq ht₀0.le, Real.sqrt_sq_eq_abs] at htan
  have h1pt : 1 + t₀ = 2 * b / (a + b) := by
    simp only [t₀]
    field_simp [(show a + b ≠ 0 by linarith), (show b + a ≠ 0 by linarith)]
    ring
  have h1mt : 1 - t₀ = 2 * a / (a + b) := by
    simp only [t₀]
    field_simp [(show a + b ≠ 0 by linarith), (show b + a ≠ 0 by linarith)]
    ring
  have hg0 : (1 + t₀) ^ p + (1 - t₀) ^ p = (2 / (a + b)) ^ p := by
    rw [h1pt, h1mt, mul_div_right_comm, mul_div_right_comm,
      Real.mul_rpow (by positivity) hb.le, Real.mul_rpow (by positivity) ha.le,
      ← mul_add, hbp, hap]
    ring
  have hφ0 : ((1 + t₀) ^ p + (1 - t₀) ^ p) ^ (2 / p) = 4 / (a + b) ^ 2 := by
    have h2 : p * (2 / p) = ((2 : ℕ) : ℝ) := by
      push_cast
      field_simp [(show p ≠ 0 by linarith)]
    rw [hg0, ← Real.rpow_mul (by positivity), h2, Real.rpow_natCast, div_pow]
    norm_num
  have hφp0 : (2 / p) * ((1 + t₀) ^ p + (1 - t₀) ^ p) ^ (2 / p - 1) *
      (p / (2 * t₀) * ((1 + t₀) ^ (p - 1) - (1 - t₀) ^ (p - 1))) =
      2 * ((1 - lam) / b - lam / a) / (b - a) := by
    have hbp1 : b ^ (p - 1) = (1 - lam) / b := by rw [Real.rpow_sub hb, hbp, Real.rpow_one]
    have hap1 : a ^ (p - 1) = lam / a := by rw [Real.rpow_sub ha, hap, Real.rpow_one]
    have hcomb : (2 / (a + b)) ^ (2 - p) * (2 / (a + b)) ^ (p - 1) = 2 / (a + b) := by
      rw [← Real.rpow_add (by positivity), show 2 - p + (p - 1) = 1 by ring, Real.rpow_one]
    rw [hg0, h1pt, h1mt, mul_div_right_comm, mul_div_right_comm,
      Real.mul_rpow (by positivity) hb.le, Real.mul_rpow (by positivity) ha.le,
      ← mul_sub, hbp1, hap1, ← Real.rpow_mul (by positivity),
      show p * (2 / p - 1) = 2 - p by field_simp [(show p ≠ 0 by linarith)]]
    have hre : (2 / p) * (2 / (a + b)) ^ (2 - p) *
        (p / (2 * t₀) * ((2 / (a + b)) ^ (p - 1) * ((1 - lam) / b - lam / a))) =
        ((2 / (a + b)) ^ (2 - p) * (2 / (a + b)) ^ (p - 1)) *
          (((1 - lam) / b - lam / a) / t₀) := by
      field_simp [(show p ≠ 0 by linarith), ht₀0.ne']
    rw [hre, hcomb]
    simp only [t₀]
    field_simp [(show a + b ≠ 0 by linarith), (show b + a ≠ 0 by linarith),
      (show b - a ≠ 0 by linarith)]
    ring
  rw [twoPoint_quad_identity ha.ne' hb.ne' hlam0.ne' (by linarith) (by linarith) (by linarith)
    (wolffEta_sq_eq_twoPoint_ratio hp1 hlam0 hlam), ← hφ0, ← hφp0]
  exact htan

/-- Asymmetric two-point Latała-Oleszkiewicz `(p, 2)` inequality for nonnegative inputs when
`0 < lam < 1 / 2`. -/
private theorem twoPoint_latala_oleszkiewicz_of_lt_half {p lam : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hlam0 : 0 < lam) (hlam : lam < 1 / 2) {x₀ x₁ : ℝ} (hx₀ : 0 ≤ x₀) (hx₁ : 0 ≤ x₁) :
    let r := wolffEta (p / (p - 1)) lam ^ 2
    (r * (lam * x₀ ^ 2 + (1 - lam) * x₁ ^ 2) +
      (1 - r) * (lam * x₀ + (1 - lam) * x₁) ^ 2) ^ (p / 2) ≤
      lam * x₀ ^ p + (1 - lam) * x₁ ^ p := by
  intro r
  set a := lam ^ p⁻¹
  set b := (1 - lam) ^ p⁻¹
  have h1lam : 0 < 1 - lam := by linarith
  have ha : 0 < a := Real.rpow_pos_of_pos hlam0 _
  have hb : 0 < b := Real.rpow_pos_of_pos h1lam _
  have hap : a ^ p = lam := Real.rpow_inv_rpow hlam0.le (by linarith)
  have hbp : b ^ p = 1 - lam := Real.rpow_inv_rpow h1lam.le (by linarith)
  set S := a * x₀ + b * x₁
  by_cases hS0 : S = 0
  · have h0 : x₀ = 0 := by nlinarith
    have h1 : x₁ = 0 := by nlinarith
    simp [h0, h1, Real.zero_rpow (show p / 2 ≠ 0 by linarith),
      Real.zero_rpow (show p ≠ 0 by linarith)]
  · have hSpos : 0 < S := lt_of_le_of_ne (by positivity) (Ne.symm hS0)
    set y := (a * x₀ - b * x₁) / S
    have hy_abs : |y| ≤ 1 := abs_le.mpr
      ⟨(le_div_iff₀ hSpos).mpr (by nlinarith), (div_le_iff₀ hSpos).mpr (by nlinarith)⟩
    have hx0_eq : x₀ = (S / 2) * ((1 + y) / a) := by
      simp only [y]
      field_simp [ha.ne', hSpos.ne']
      simp only [S]
      ring
    have hx1_eq : x₁ = (S / 2) * ((1 - y) / b) := by
      simp only [y]
      field_simp [hb.ne', hSpos.ne']
      simp only [S]
      ring
    have hlin_le := twoPoint_latala_oleszkiewicz_unit hp1 hp2 hlam0 hlam hy_abs
    have heven : (1 + |y|) ^ p + (1 - |y|) ^ p = (1 + y) ^ p + (1 - y) ^ p := by
      rcases le_total 0 y with hy | hy
      · rw [abs_of_nonneg hy]
      · rw [abs_of_nonpos hy, add_comm, sub_neg_eq_add, ← sub_eq_add_neg]
    have hq : 2 < p / (p - 1) := (lt_div_iff₀ (by linarith)).mpr (by linarith)
    have hr1 : r ≤ 1 := by
      nlinarith [wolffEta_lt_one hq hlam0 hlam.le, wolffEta_pos hq.le hlam0 hlam.le]
    have hbase : 0 ≤ r * (lam * ((1 + y) / a) ^ 2 + (1 - lam) * ((1 - y) / b) ^ 2) +
        (1 - r) * (lam * ((1 + y) / a) + (1 - lam) * ((1 - y) / b)) ^ 2 :=
      add_nonneg (mul_nonneg (sq_nonneg _) (by positivity))
        (mul_nonneg (by linarith) (sq_nonneg _))
    have h1py : 0 ≤ 1 + y := by linarith [(abs_le.mp hy_abs).1]
    have h1my : 0 ≤ 1 - y := by linarith [(abs_le.mp hy_abs).2]
    rw [show r * (lam * x₀ ^ 2 + (1 - lam) * x₁ ^ 2) + (1 - r) * (lam * x₀ + (1 - lam) * x₁) ^ 2 =
          (S / 2) ^ 2 * (r * (lam * ((1 + y) / a) ^ 2 + (1 - lam) * ((1 - y) / b) ^ 2) +
            (1 - r) * (lam * ((1 + y) / a) + (1 - lam) * ((1 - y) / b)) ^ 2) by
          rw [hx0_eq, hx1_eq]
          ring,
      show lam * x₀ ^ p + (1 - lam) * x₁ ^ p = (S / 2) ^ p * ((1 + y) ^ p + (1 - y) ^ p) by
          rw [hx0_eq, hx1_eq, Real.mul_rpow (by positivity) (div_nonneg h1py ha.le),
            Real.mul_rpow (by positivity) (div_nonneg h1my hb.le),
            Real.div_rpow h1py ha.le, Real.div_rpow h1my hb.le, hap, hbp]
          field_simp [hlam0.ne', h1lam.ne'],
      Real.mul_rpow (sq_nonneg _) hbase, ← Real.rpow_natCast (S / 2) 2,
      ← Real.rpow_mul (by positivity), Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero]
    have hstep := Real.rpow_le_rpow hbase hlin_le (by linarith : 0 ≤ p / 2)
    rw [heven, ← Real.rpow_mul (add_nonneg (Real.rpow_nonneg h1py p) (Real.rpow_nonneg h1my p)),
      show 2 / p * (p / 2) = 1 by field_simp [(show p ≠ 0 by linarith)], Real.rpow_one] at hstep
    exact mul_le_mul_of_nonneg_left hstep (Real.rpow_nonneg (by positivity) p)

/-- **Two-point Latała-Oleszkiewicz `(p, 2)` inequality** for `1 < p < 2` and `0 < lam ≤ 1 / 2`
(Wolff 2007; [ODonnell2014, Exercise 10.20]). -/
theorem twoPoint_latala_oleszkiewicz {p lam : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hlam0 : 0 < lam) (hlam : lam ≤ 1 / 2) (x₀ x₁ : ℝ) :
    let r := wolffEta (p / (p - 1)) lam ^ 2
    (r * (lam * x₀ ^ 2 + (1 - lam) * x₁ ^ 2) +
      (1 - r) * (lam * x₀ + (1 - lam) * x₁) ^ 2) ^ (p / 2) ≤
      lam * |x₀| ^ p + (1 - lam) * |x₁| ^ p := by
  intro r
  have h1lam : 0 < 1 - lam := by linarith
  have hq : 2 < p / (p - 1) := (lt_div_iff₀ (by linarith)).mpr (by linarith)
  have hr1 : r < 1 := by nlinarith [wolffEta_lt_one hq hlam0 hlam, wolffEta_pos hq.le hlam0 hlam]
  have hbase : 0 ≤ r * (lam * x₀ ^ 2 + (1 - lam) * x₁ ^ 2) +
      (1 - r) * (lam * x₀ + (1 - lam) * x₁) ^ 2 :=
    add_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) (mul_nonneg (by linarith) (sq_nonneg _))
  have habs_le : r * (lam * x₀ ^ 2 + (1 - lam) * x₁ ^ 2) +
      (1 - r) * (lam * x₀ + (1 - lam) * x₁) ^ 2 ≤
      r * (lam * |x₀| ^ 2 + (1 - lam) * |x₁| ^ 2) +
        (1 - r) * (lam * |x₀| + (1 - lam) * |x₁|) ^ 2 := by
    have h1 : |lam * x₀ + (1 - lam) * x₁| ≤ lam * |x₀| + (1 - lam) * |x₁| :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_pos hlam0, abs_of_pos h1lam])
    have hsq1 : (lam * x₀ + (1 - lam) * x₁) ^ 2 ≤ (lam * |x₀| + (1 - lam) * |x₁|) ^ 2 := by
      nlinarith [sq_abs (lam * x₀ + (1 - lam) * x₁), abs_nonneg (lam * x₀ + (1 - lam) * x₁)]
    rw [sq_abs x₀, sq_abs x₁]
    nlinarith
  refine (Real.rpow_le_rpow hbase habs_le (by linarith : 0 ≤ p / 2)).trans ?_
  by_cases hhalf : lam = 1 / 2
  · subst hhalf
    have hpos : 0 ≤ p / (p - 1) - 1 := sub_nonneg.mpr ((one_le_div (by linarith)).mpr (by linarith))
    have hr_val : r = p - 1 := by
      simp only [r, one_div, wolffEta_half, inv_pow, sq_sqrt hpos]
      field_simp [(show p - 1 ≠ 0 by linarith)]
      ring
    have htwo := Cslib.BitString.sq_add_sq_mul_sq_rpow_le (a := (|x₀| + |x₁|) / 2)
      (b := (|x₀| - |x₁|) / 2) (ρ := √(p - 1)) hp1.le hp2.le (by rw [Real.sq_sqrt (by linarith)])
    rw [Real.sq_sqrt (by linarith)] at htwo
    convert htwo using 1
    · congr 1
      rw [hr_val]
      ring
    · rw [show (|x₀| + |x₁|) / 2 + (|x₀| - |x₁|) / 2 = |x₀| by ring,
        show (|x₀| + |x₁|) / 2 - (|x₀| - |x₁|) / 2 = |x₁| by ring, abs_abs, abs_abs]
      ring
  · exact twoPoint_latala_oleszkiewicz_of_lt_half hp1 hp2 hlam0 (lt_of_le_of_ne hlam hhalf)
      (abs_nonneg x₀) (abs_nonneg x₁)

/-! ### 4. Wolff's variational reduction and finite-space hypercontractivity -/

/-- Derivative of `t ↦ |x + t| ^ p` at `t = 0` for `1 < p` and `0 ≤ x` (including `x = 0`). -/
private theorem hasDerivAt_abs_add_rpow_zero {p x : ℝ} (hp : 1 < p) (hx : 0 ≤ x) :
    HasDerivAt (fun t : ℝ => |x + t| ^ p) (p * x ^ (p - 1)) 0 := by
  rcases hx.eq_or_lt with rfl | hxpos
  · simp only [zero_add, Real.zero_rpow (by linarith : p - 1 ≠ 0), mul_zero,
      hasDerivAt_iff_tendsto_slope_zero]
    have hlim : Tendsto (fun t : ℝ => |t| ^ (p - 1)) (𝓝[≠] 0) (𝓝 0) := by
      simpa [Function.comp_def, Real.zero_rpow (by linarith : p - 1 ≠ 0)] using
        (((Real.continuous_rpow_const (q := p - 1) (by linarith)).comp continuous_abs).tendsto
          0).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' (a := fun t : ℝ => |t| ^ (p - 1)) ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Real.norm_eq_abs, abs_zero, Real.zero_rpow (by linarith : p ≠ 0), sub_zero, smul_eq_mul,
      abs_mul, abs_inv, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) p), inv_mul_eq_div,
      ← Real.rpow_sub_one (abs_pos.mpr ht).ne']
  · have hd : HasDerivAt (fun t : ℝ => (x + t) ^ p) (p * x ^ (p - 1)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add x).rpow_const (p := p)
        (Or.inl (by simpa using hxpos.ne'))
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (neg_lt_zero.mpr hxpos)] with t ht
    rw [abs_of_pos (by linarith [Set.mem_Ioi.mp ht])]

/-- Three ordered nonnegative points cannot all satisfy `y ^ r = m * y + c` for `0 < r < 1`. -/
private theorem strictConcave_rpow_not_collinear {r m c x y z : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hx : 0 ≤ x) (hxy : x < y) (hyz : y < z) (h1 : x ^ r = m * x + c) (h2 : y ^ r = m * y + c)
    (h3 : z ^ r = m * z + c) : False := by
  set a := (z - y) / (z - x)
  set b := (y - x) / (z - x)
  have hab : a + b = 1 := by
    simp only [a, b]
    field_simp [(show z - x ≠ 0 by linarith)]
    ring
  have hcomb : a * x + b * z = y := by
    simp only [a, b]
    field_simp [(show z - x ≠ 0 by linarith)]
    ring
  have hsc := (Real.strictConcaveOn_rpow hr0 hr1).2 (x := x) (y := z) (Set.mem_Ici.mpr hx)
    (Set.mem_Ici.mpr (by linarith)) (by linarith) (div_pos (by linarith) (by linarith))
    (div_pos (by linarith) (by linarith)) hab
  simp only [smul_eq_mul] at hsc
  change a * x ^ r + b * z ^ r < (a * x + b * z) ^ r at hsc
  rw [hcomb, h1, h2, h3] at hsc
  have hlin : a * (m * x + c) + b * (m * z + c) = m * y + c := by
    calc a * (m * x + c) + b * (m * z + c)
        = m * (a * x + b * z) + (a + b) * c := by ring
      _ = m * y + c := by rw [hcomb, hab, one_mul]
  linarith

/-- A strictly concave power `y ↦ y ^ r` (`0 < r < 1`) meets an affine line at most twice on
`[0, ∞)`. -/
theorem card_image_le_two_of_rpow_eq_affine {Ω : Type*} [Fintype Ω]
    {r m c : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω)
    (heq : ∀ ω, f ω ^ r = m * f ω + c) : (univ.image f).card ≤ 2 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨s, hs_sub, hs_card⟩ := exists_subset_card_eq hgt
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hs_card
  have hmem (w : ℝ) (hw : w ∈ ({x, y, z} : Finset ℝ)) : 0 ≤ w ∧ w ^ r = m * w + c := by
    obtain ⟨ω, _, rfl⟩ := mem_image.mp (hs_sub hw)
    exact ⟨hf ω, heq ω⟩
  obtain ⟨hx0, hxe⟩ := hmem x (by simp)
  obtain ⟨hy0, hye⟩ := hmem y (by simp)
  obtain ⟨hz0, hze⟩ := hmem z (by simp)
  rcases lt_or_gt_of_ne hxy with h1 | h1 <;> rcases lt_or_gt_of_ne hyz with h2 | h2 <;>
    rcases lt_or_gt_of_ne hxz with h3 | h3
  · exact strictConcave_rpow_not_collinear hr0 hr1 hx0 h1 h2 hxe hye hze
  · linarith
  · exact strictConcave_rpow_not_collinear hr0 hr1 hx0 h3 h2 hxe hze hye
  · exact strictConcave_rpow_not_collinear hr0 hr1 hz0 h3 h1 hze hxe hye
  · exact strictConcave_rpow_not_collinear hr0 hr1 hy0 h1 h3 hye hxe hze
  · exact strictConcave_rpow_not_collinear hr0 hr1 hy0 h2 h3 hye hze hxe
  · linarith
  · exact strictConcave_rpow_not_collinear hr0 hr1 hz0 h2 h1 hze hye hxe

/-- Compactness bound for the unit sphere of the `(p, 2)` quadratic form. -/
private theorem isBounded_latala_sphere {Ω : Type*} [Fintype Ω] (P : FiniteProbSpace Ω)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    Bornology.IsBounded {g : Ω → ℝ |
      r * P.dist.expect (fun ω => g ω ^ 2) + (1 - r) * P.dist.expect g ^ 2 = 1} := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨(√(r * P.minAtom))⁻¹, fun g hg => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
  intro ω
  have hterm : P.dist.pmf ω * g ω ^ 2 ≤ P.dist.expect fun x => g x ^ 2 :=
    single_le_sum (fun x _ => mul_nonneg (P.dist.nonneg x) (sq_nonneg (g x))) (mem_univ ω)
  have h1 : r * P.dist.expect (fun x => g x ^ 2) + (1 - r) * P.dist.expect g ^ 2 = 1 := hg
  have hm := mul_le_mul_of_nonneg_right (P.minAtom_le ω) (sq_nonneg (g ω))
  exact le_of_sq_le_sq (by
    rw [Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (mul_pos hr0 P.minAtom_pos).le,
      inv_eq_one_div, le_div_iff₀ (mul_pos hr0 P.minAtom_pos)]
    nlinarith [mul_nonneg (show 0 ≤ 1 - r by linarith) (sq_nonneg (P.dist.expect g))])
    (by positivity)

/-- Existence of a nonnegative global minimizer of the `(p, 2)` hypercontractivity quotient
`E[|g|^p] / (r E[g²] + (1 - r) E[g]²)^(p/2)` on a finite probability space. -/
theorem exists_nonneg_latala_minimizer {Ω : Type*} [Fintype Ω] (P : FiniteProbSpace Ω)
    {p r : ℝ} (hp0 : 0 ≤ p) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    let G := fun g : Ω → ℝ =>
      r * P.dist.expect (fun ω => g ω ^ 2) + (1 - r) * P.dist.expect g ^ 2
    let F := fun g : Ω → ℝ => P.dist.expect fun ω => |g ω| ^ p
    ∃ f₁ : Ω → ℝ, (∀ ω, 0 ≤ f₁ ω) ∧ G f₁ = 1 ∧
      ∀ g : Ω → ℝ, g ≠ 0 → F f₁ ≤ F g / G g ^ (p / 2) := by
  intro G F
  classical
  have hG_pos (g : Ω → ℝ) (hg : g ≠ 0) : 0 < G g := by
    obtain ⟨ω₀, hω₀⟩ := Function.ne_iff.mp hg
    have hsq : 0 < P.dist.expect fun ω => g ω ^ 2 :=
      sum_pos' (fun ω _ => mul_nonneg (P.dist.nonneg ω) (sq_nonneg _))
        ⟨ω₀, mem_univ ω₀, mul_pos (P.pmf_pos ω₀) (sq_pos_of_ne_zero hω₀)⟩
    nlinarith [mul_nonneg (show 0 ≤ 1 - r by linarith) (sq_nonneg (P.dist.expect g))]
  have hG_cont : Continuous G := by
    dsimp only [G, FinDist.expect]
    fun_prop
  have hF_cont : Continuous F := by
    dsimp only [F, FinDist.expect]
    exact Finset.induction_on univ continuous_const fun ω _ hω hs => by
      simp_rw [Finset.sum_insert hω]
      exact (continuous_const.mul ((Real.continuous_rpow_const hp0).comp
        (continuous_abs.comp (continuous_apply ω)))).add hs
  obtain ⟨f₀, hf₀S, hf₀min⟩ := (Metric.isCompact_of_isClosed_isBounded
    (isClosed_eq hG_cont continuous_const) (isBounded_latala_sphere P hr0 hr1)).exists_isMinOn
    ⟨fun _ => 1, by simp [G, P.dist.expect_const]⟩ hF_cont.continuousOn
  have hG_abs : 1 ≤ G (fun ω => |f₀ ω|) := by
    have h1 : r * P.dist.expect (fun ω => f₀ ω ^ 2) + (1 - r) * P.dist.expect f₀ ^ 2 = 1 := hf₀S
    have h2 : |P.dist.expect f₀| ≤ P.dist.expect fun ω => |f₀ ω| := (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun ω _ => by rw [abs_mul, abs_of_nonneg (P.dist.nonneg ω)])
    have hsq : P.dist.expect f₀ ^ 2 ≤ (P.dist.expect fun ω => |f₀ ω|) ^ 2 := by
      nlinarith [sq_abs (P.dist.expect f₀), abs_nonneg (P.dist.expect f₀)]
    simp only [G, sq_abs]
    nlinarith
  set c₁ := (√(G (fun ω => |f₀ ω|)))⁻¹
  have hc₁ : 0 < c₁ := inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have hG_sc (c : ℝ) (g : Ω → ℝ) : G (fun ω => c * g ω) = c ^ 2 * G g := by
    simp only [G, mul_pow, P.dist.expect_const_mul]
    ring
  have hF_sc {c : ℝ} (hc : 0 ≤ c) (g : Ω → ℝ) : F (fun ω => c * g ω) = c ^ p * F g := by
    simp only [F, abs_mul, abs_of_nonneg hc, Real.mul_rpow hc (abs_nonneg _),
      P.dist.expect_const_mul]
  refine ⟨fun ω => c₁ * |f₀ ω|, fun ω => mul_nonneg hc₁.le (abs_nonneg _), by
    rw [hG_sc, inv_pow, Real.sq_sqrt (by linarith), inv_mul_cancel₀ (by linarith)], fun g hg => ?_⟩
  have hGg := hG_pos g hg
  have hle1 : F (fun ω => c₁ * |f₀ ω|) ≤ F f₀ := by
    rw [show F (fun ω => c₁ * |f₀ ω|) = c₁ ^ p * F f₀ by simp [hF_sc hc₁.le, F]]
    exact mul_le_of_le_one_left (expect_abs_rpow_nonneg P.dist p f₀)
      (Real.rpow_le_one hc₁.le ((inv_le_one₀ (Real.sqrt_pos.mpr (by linarith))).mpr
        (Real.one_le_sqrt.mpr hG_abs)) hp0)
  have hle2 : F f₀ ≤ F (fun ω => (√(G g))⁻¹ * g ω) := hf₀min (by
    change G (fun ω => (√(G g))⁻¹ * g ω) = 1
    rw [hG_sc, inv_pow, Real.sq_sqrt hGg.le, inv_mul_cancel₀ hGg.ne'])
  rw [hF_sc (by positivity), Real.inv_rpow (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
    ← Real.rpow_mul hGg.le, inv_mul_eq_div, div_eq_mul_inv, mul_comm] at hle2
  simpa [div_eq_mul_inv, one_div, mul_comm] using hle1.trans hle2

/-- Derivative of the quadratic form `G(update f ω₀ (f ω₀ + t))` at `t = 0`. -/
private theorem hasDerivAt_latala_quad_update {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : FiniteProbSpace Ω) (r : ℝ) (f : Ω → ℝ) (ω₀ : Ω) :
    HasDerivAt (fun t : ℝ =>
      r * P.dist.expect (fun ω => Function.update f ω₀ (f ω₀ + t) ω ^ 2) +
        (1 - r) * P.dist.expect (Function.update f ω₀ (f ω₀ + t)) ^ 2)
      (2 * P.dist.pmf ω₀ * (r * f ω₀ + (1 - r) * P.dist.expect f)) 0 := by
  have hupd (h : ℝ → ℝ) (t : ℝ) : P.dist.expect (fun ω => h (Function.update f ω₀ (f ω₀ + t) ω)) =
      P.dist.expect (fun ω => h (f ω)) + P.dist.pmf ω₀ * (h (f ω₀ + t) - h (f ω₀)) := by
    simp only [FinDist.expect]
    rw [← Finset.add_sum_erase univ _ (mem_univ ω₀),
      ← Finset.add_sum_erase univ (fun ω => P.dist.pmf ω * h (f ω)) (mem_univ ω₀),
      Function.update_self, sum_congr rfl fun ω hω => by
        rw [Function.update_of_ne (mem_erase.mp hω).1]]
    ring
  have hsum1 (t : ℝ) : P.dist.expect (Function.update f ω₀ (f ω₀ + t)) =
      P.dist.expect f + P.dist.pmf ω₀ * t := by simpa using hupd id t
  have hsum2 (t : ℝ) : P.dist.expect (fun ω => Function.update f ω₀ (f ω₀ + t) ω ^ 2) =
      P.dist.expect (fun ω => f ω ^ 2) + P.dist.pmf ω₀ * (2 * f ω₀ * t + t ^ 2) := by
    rw [hupd (· ^ 2) t]
    ring
  simp_rw [hsum1, hsum2]
  have hd1 := ((((hasDerivAt_id (0 : ℝ)).const_mul (2 * f ω₀)).add
    (hasDerivAt_pow 2 (0 : ℝ))).const_mul (P.dist.pmf ω₀)).const_add
    (P.dist.expect fun ω => f ω ^ 2)
  have hd2 :=
    (((hasDerivAt_id (0 : ℝ)).const_mul (P.dist.pmf ω₀)).const_add (P.dist.expect f)).pow 2
  convert (hd1.const_mul r).add (hd2.const_mul (1 - r)) using 1
  · rfl
  · simp only [id_eq]
    norm_num
    ring

/-- Any nonnegative global minimizer of the `(p, 2)` hypercontractivity quotient (`1 < p < 2`) on
a finite probability space takes at most two values (Wolff 2007; [ODonnell2014, Exercise 10.19]). -/
theorem latala_minimizer_card_image_le_two {Ω : Type*} [Fintype Ω]
    (P : FiniteProbSpace Ω) {p r : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    {f₁ : Ω → ℝ} (hf₁_nn : ∀ ω, 0 ≤ f₁ ω)
    (hf₁G : r * P.dist.expect (fun ω => f₁ ω ^ 2) + (1 - r) * P.dist.expect f₁ ^ 2 = 1)
    (hf₁_min : ∀ g : Ω → ℝ, g ≠ 0 →
      P.dist.expect (fun ω => |f₁ ω| ^ p) ≤
        (P.dist.expect fun ω => |g ω| ^ p) /
          (r * P.dist.expect (fun ω => g ω ^ 2) + (1 - r) * P.dist.expect g ^ 2) ^ (p / 2)) :
    (univ.image f₁).card ≤ 2 := by
  classical
  let G : (Ω → ℝ) → ℝ := fun g =>
    r * P.dist.expect (fun ω => g ω ^ 2) + (1 - r) * P.dist.expect g ^ 2
  let F : (Ω → ℝ) → ℝ := fun g => P.dist.expect fun ω => |g ω| ^ p
  have hstat (ω₀ : Ω) : f₁ ω₀ ^ (p - 1) = F f₁ * (r * f₁ ω₀ + (1 - r) * P.dist.expect f₁) := by
    let u : ℝ → Ω → ℝ := fun t => Function.update f₁ ω₀ (f₁ ω₀ + t)
    have hu0 : u 0 = f₁ := funext fun ω => by by_cases h : ω = ω₀ <;> simp [u, h]
    have hG1 : G (u 0) = 1 := hu0 ▸ hf₁G
    have hdG : HasDerivAt (fun t => G (u t))
        (2 * P.dist.pmf ω₀ * (r * f₁ ω₀ + (1 - r) * P.dist.expect f₁)) 0 :=
      hasDerivAt_latala_quad_update P r f₁ ω₀
    have hloc : IsLocalMin (fun t => F (u t) / G (u t) ^ (p / 2)) 0 := by
      filter_upwards [hdG.continuousAt.eventually
        (Ioi_mem_nhds (hG1.symm ▸ zero_lt_one))] with t ht
      have hne : u t ≠ 0 := fun hz => by simp [hz, G, FinDist.expect] at ht
      simpa [hu0, show G f₁ = 1 from hf₁G] using hf₁_min (u t) hne
    have hdF : HasDerivAt (fun t => F (u t)) (P.dist.pmf ω₀ * (p * f₁ ω₀ ^ (p - 1))) 0 := by
      have hsp (t : ℝ) : F (u t) = P.dist.pmf ω₀ * |f₁ ω₀ + t| ^ p +
          ∑ ω ∈ univ.erase ω₀, P.dist.pmf ω * |f₁ ω| ^ p := by
        simp only [F, FinDist.expect]
        rw [← Finset.add_sum_erase univ _ (mem_univ ω₀)]
        simp only [u, Function.update_self]
        exact congrArg _ (sum_congr rfl fun ω hω => by
          rw [Function.update_of_ne (mem_erase.mp hω).1])
      simp_rw [hsp]
      simpa using ((hasDerivAt_abs_add_rpow_zero hp1 (hf₁_nn ω₀)).const_mul
        (P.dist.pmf ω₀)).add_const (∑ ω ∈ univ.erase ω₀, P.dist.pmf ω * |f₁ ω| ^ p)
    have hdGp : HasDerivAt (fun t => G (u t) ^ (p / 2))
        (p * P.dist.pmf ω₀ * (r * f₁ ω₀ + (1 - r) * P.dist.expect f₁)) 0 := by
      have hd := hdG.rpow_const (p := p / 2) (Or.inl (hG1.symm ▸ one_ne_zero))
      rw [hG1, Real.one_rpow] at hd
      convert hd using 1
      ring
    have hz := hloc.hasDerivAt_eq_zero (hdF.div hdGp (by simp [hG1]))
    rw [hu0, show G f₁ = 1 from hf₁G, Real.one_rpow] at hz
    nlinarith [mul_pos (P.pmf_pos ω₀) (show 0 < p by linarith)]
  exact card_image_le_two_of_rpow_eq_affine (r := p - 1) (m := F f₁ * r)
    (c := F f₁ * (1 - r) * P.dist.expect f₁) (by linarith) (by linarith) hf₁_nn
    (fun ω => by
      rw [hstat ω]
      ring)

/-- Any function `f₁` taking exactly two values on `P` induces a two-point law with smaller
atom mass `lam ∈ [P.minAtom, 1 / 2]`. -/
private theorem exists_twoPoint_of_card_image_eq_two {Ω : Type*} [Fintype Ω]
    (P : FiniteProbSpace Ω) {f₁ : Ω → ℝ} (hcard : (univ.image f₁).card = 2) :
    ∃ (lam y₀ y₁ : ℝ), P.minAtom ≤ lam ∧ lam ≤ 1 / 2 ∧
      ∀ g : ℝ → ℝ, P.dist.expect (fun ω => g (f₁ ω)) = lam * g y₀ + (1 - lam) * g y₁ := by
  classical
  obtain ⟨u, v, huv, himg⟩ := Finset.card_eq_two.mp hcard
  let A := univ.filter fun ω => f₁ ω = u
  have hmem_uv (ω : Ω) : f₁ ω = u ∨ f₁ ω = v := by
    simpa [himg] using mem_image_of_mem f₁ (mem_univ ω)
  set pA := ∑ ω ∈ A, P.dist.pmf ω
  have hpAc : ∑ ω ∈ univ \ A, P.dist.pmf ω = 1 - pA := by
    linarith [Finset.sum_sdiff (subset_univ A) (f := P.dist.pmf), P.dist.sum_eq_one]
  have hpA_ge : P.minAtom ≤ pA := by
    obtain ⟨ω, _, hω⟩ := mem_image.mp (himg ▸ mem_insert_self u {v})
    exact (P.minAtom_le ω).trans
      (single_le_sum (fun x _ => P.dist.nonneg x) (mem_filter.mpr ⟨mem_univ ω, hω⟩))
  have hpAc_ge : P.minAtom ≤ 1 - pA := by
    obtain ⟨ω, _, hω⟩ := mem_image.mp (himg ▸ mem_insert_of_mem (mem_singleton_self v))
    exact hpAc ▸ (P.minAtom_le ω).trans (single_le_sum (fun x _ => P.dist.nonneg x)
      (mem_sdiff.mpr ⟨mem_univ ω, fun h => huv (hω.symm.trans (mem_filter.mp h).2).symm⟩))
  have hexp (g : ℝ → ℝ) : P.dist.expect (fun ω => g (f₁ ω)) = pA * g u + (1 - pA) * g v := by
    rw [FinDist.expect, ← Finset.sum_sdiff (subset_univ A),
      show ∑ ω ∈ A, P.dist.pmf ω * g (f₁ ω) = pA * g u by
        rw [mul_comm, Finset.mul_sum]
        exact sum_congr rfl fun ω hω => by rw [(mem_filter.mp hω).2, mul_comm],
      show ∑ ω ∈ univ \ A, P.dist.pmf ω * g (f₁ ω) = (1 - pA) * g v by
        rw [← hpAc, mul_comm, Finset.mul_sum]
        exact sum_congr rfl fun ω hω => by
          rw [(hmem_uv ω).resolve_left fun h =>
            (mem_sdiff.mp hω).2 (mem_filter.mpr ⟨mem_univ ω, h⟩), mul_comm],
      add_comm]
  by_cases h : pA ≤ 1 - pA
  · exact ⟨pA, u, v, hpA_ge, by linarith, hexp⟩
  · exact ⟨1 - pA, v, u, hpAc_ge, by linarith, fun g => by
      rw [hexp g]
      ring⟩

/-- Two-valued reduction step: for a function `f₁` taking at most two values on `P`
(`α ≤ P.minAtom`) with `η² E[f₁²] + (1 - η²) E[f₁]² = 1`, `1 ≤ E[|f₁|^p]`. -/
theorem one_le_expect_rpow_of_card_image_le_two {Ω : Type*} [Fintype Ω]
    (P : FiniteProbSpace Ω) {p α η : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (hα0 : 0 < α)
    (hmin : α ≤ P.minAtom) (hη : |η| ≤ wolffEta (p / (p - 1)) α) {f₁ : Ω → ℝ}
    (hf₁G : η ^ 2 * P.dist.expect (fun ω => f₁ ω ^ 2) + (1 - η ^ 2) * P.dist.expect f₁ ^ 2 = 1)
    (hcard : (univ.image f₁).card ≤ 2) :
    1 ≤ P.dist.expect fun ω => |f₁ ω| ^ p := by
  have hq : 2 < p / (p - 1) := (lt_div_iff₀ (by linarith)).mpr (by linarith)
  rcases Nat.le_iff_lt_or_eq.mp hcard with hlt2 | hcard2
  · obtain ⟨ω₀⟩ := P.nonempty
    have hc (ω : Ω) : f₁ ω = f₁ ω₀ := Finset.card_le_one.mp (Nat.lt_succ_iff.mp hlt2)
      (f₁ ω) (mem_image_of_mem f₁ (mem_univ ω)) (f₁ ω₀) (mem_image_of_mem f₁ (mem_univ ω₀))
    have hfc : f₁ = fun _ => f₁ ω₀ := funext hc
    rw [hfc] at hf₁G ⊢
    simp only [P.dist.expect_const] at hf₁G ⊢
    have hf1 : |f₁ ω₀| = 1 := by nlinarith [sq_abs (f₁ ω₀), abs_nonneg (f₁ ω₀)]
    simp [hf1]
  · obtain ⟨lam, y₀, y₁, hlam_ge, hlam_half, hsp_y⟩ :=
      exists_twoPoint_of_card_image_eq_two P hcard2
    have hlam0 : 0 < lam := hα0.trans_le (hmin.trans hlam_ge)
    have hr_le : η ^ 2 ≤ wolffEta (p / (p - 1)) lam ^ 2 := by
      rw [← sq_abs η]
      exact sq_le_sq' (by linarith [abs_nonneg η, wolffEta_pos hq.le hlam0 hlam_half])
        (hη.trans (wolffEta_mono hq.le hα0 (hmin.trans hlam_ge) hlam_half))
    have hG2 : 1 ≤ wolffEta (p / (p - 1)) lam ^ 2 * (lam * y₀ ^ 2 + (1 - lam) * y₁ ^ 2) +
        (1 - wolffEta (p / (p - 1)) lam ^ 2) * (lam * y₀ + (1 - lam) * y₁) ^ 2 := by
      have hv : 0 ≤ (lam * y₀ ^ 2 + (1 - lam) * y₁ ^ 2) - (lam * y₀ + (1 - lam) * y₁) ^ 2 := by
        rw [show (lam * y₀ ^ 2 + (1 - lam) * y₁ ^ 2) - (lam * y₀ + (1 - lam) * y₁) ^ 2 =
            lam * (1 - lam) * (y₀ - y₁) ^ 2 by ring]
        exact mul_nonneg (mul_nonneg hlam0.le (by linarith)) (sq_nonneg _)
      rw [hsp_y (fun t => t ^ 2), show P.dist.expect f₁ = lam * y₀ + (1 - lam) * y₁ from hsp_y id]
        at hf₁G
      nlinarith
    rw [hsp_y (fun t => |t| ^ p)]
    exact (by simpa using Real.rpow_le_rpow zero_le_one hG2 (by linarith : 0 ≤ p / 2) :
      (1 : ℝ) ≤ _).trans (twoPoint_latala_oleszkiewicz hp1 hp2 hlam0 hlam_half y₀ y₁)

/-- On a one-point finite probability space, every function is constant and all `L^r` norms
(`0 < r, s`) of `(1 - η) E[f] + η f` coincide with `‖f‖_s`. -/
private theorem lpNormDist_noiseOp_one_of_card_lt_two {Ω : Type*} [Fintype Ω]
    (P : FiniteProbSpace Ω) (hcard : ¬ 2 ≤ Fintype.card Ω) {r s : ℝ} (hr : 0 < r)
    (hs : 0 < s) (η : ℝ) (f : Ω → ℝ) :
    lpNormDist P.dist r (fun ω => (1 - η) * P.dist.expect f + η * f ω) =
      lpNormDist P.dist s f := by
  have : Subsingleton Ω := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  obtain ⟨ω₀⟩ := P.nonempty
  have hf : f = fun _ => f ω₀ := funext fun ω => congrArg f (Subsingleton.elim ω ω₀)
  have hTf : (fun ω => (1 - η) * P.dist.expect f + η * f ω) = fun _ => f ω₀ := by
    rw [hf, P.dist.expect_const]
    exact funext fun _ => by ring
  rw [hTf, hf]
  simp only [lpNormDist, P.dist.expect_const,
    Real.rpow_rpow_inv (abs_nonneg (f ω₀)) hr.ne',
    Real.rpow_rpow_inv (abs_nonneg (f ω₀)) hs.ne']

/-- Second moment of the single-coordinate noise operator `(1 - η) E[f] + η f`. -/
private theorem expect_noiseOp_one_sq {Ω : Type*} [Fintype Ω] (D : FinDist ℝ Ω) (η : ℝ)
    (f : Ω → ℝ) :
    D.expect (fun ω => ((1 - η) * D.expect f + η * f ω) ^ 2) =
      η ^ 2 * D.expect (fun ω => f ω ^ 2) + (1 - η ^ 2) * D.expect f ^ 2 := by
  have he : (fun ω => ((1 - η) * D.expect f + η * f ω) ^ 2) =
      fun ω => (1 - η) ^ 2 * D.expect f ^ 2 + 2 * (1 - η) * η * D.expect f * f ω +
        η ^ 2 * f ω ^ 2 := funext fun _ => by ring
  rw [he, D.expect_add, D.expect_add, D.expect_const, D.expect_const_mul, D.expect_const_mul]
  ring

/-- **Wolff's `(p, 2)`-hypercontractivity theorem** on a single `FiniteProbSpace Ω` (Wolff 2007):
for `1 < p < 2`, `0 < α`, `α ≤ P.minAtom`, and `|η| ≤ wolffEta (p / (p - 1)) α`,
`‖(1 - η) E[f] + η f‖_2 ≤ ‖f‖_p`. -/
theorem lpNormDist_two_noiseOp_one_le {Ω : Type*} [Fintype Ω] (P : FiniteProbSpace Ω)
    {p α η : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (hα0 : 0 < α)
    (hmin : α ≤ P.minAtom) (hη : |η| ≤ wolffEta (p / (p - 1)) α) (f : Ω → ℝ) :
    lpNormDist P.dist 2 (fun ω => (1 - η) * P.dist.expect f + η * f ω) ≤
      lpNormDist P.dist p f := by
  by_cases hcard : 2 ≤ Fintype.card Ω
  · have hα : α ≤ 1 / 2 := hmin.trans (P.minAtom_le_half hcard)
    have hq : 2 < p / (p - 1) := (lt_div_iff₀ (by linarith)).mpr (by linarith)
    have hη2_lt : η ^ 2 < 1 := by
      have h1 := abs_lt.mp (hη.trans_lt (wolffEta_lt_one hq hα0 hα))
      nlinarith
    let G : (Ω → ℝ) → ℝ := fun g =>
      η ^ 2 * P.dist.expect (fun ω => g ω ^ 2) + (1 - η ^ 2) * P.dist.expect g ^ 2
    have hG_eq (g : Ω → ℝ) :
        P.dist.expect (fun ω => ((1 - η) * P.dist.expect g + η * g ω) ^ 2) = G g :=
      expect_noiseOp_one_sq P.dist η g
    rw [lpNormDist_two, hG_eq, Real.sqrt_eq_rpow]
    suffices hgoal : G f ^ (p / 2) ≤ P.dist.expect fun ω => |f ω| ^ p by
      have hG0 : 0 ≤ G f := (hG_eq f) ▸ P.dist.expect_nonneg fun _ => sq_nonneg _
      have hp := Real.rpow_le_rpow (Real.rpow_nonneg hG0 _) hgoal
        (inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ p))
      rwa [← Real.rpow_mul hG0,
        show p / 2 * p⁻¹ = 1 / 2 by field_simp [(show p ≠ 0 by linarith)]] at hp
    by_cases hη0 : η = 0
    · simp only [G, hη0, zero_pow two_ne_zero, zero_mul, sub_zero, zero_add, one_mul]
      have h2p : ((2 : ℕ) : ℝ) * (p / 2) = p := by
        push_cast
        ring
      rw [← sq_abs, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (abs_nonneg _), h2p]
      have hj := (convexOn_rpow hp1.le).map_sum_le (t := univ) (w := P.dist.pmf)
        (p := fun ω => |f ω|) (fun ω _ => P.dist.nonneg ω) P.dist.sum_eq_one
        (fun ω _ => Set.mem_Ici.mpr (abs_nonneg (f ω)))
      simp only [smul_eq_mul] at hj
      have habs : |P.dist.expect f| ≤ ∑ ω, P.dist.pmf ω * |f ω| :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ω _ => by
          rw [abs_mul, abs_of_nonneg (P.dist.nonneg ω)])
      exact (Real.rpow_le_rpow (abs_nonneg _) habs (by linarith)).trans hj
    · obtain ⟨f₁, hf₁_nn, hf₁G, hf₁_min⟩ := exists_nonneg_latala_minimizer P
        (zero_le_one.trans hp1.le) (sq_pos_of_ne_zero hη0) hη2_lt.le
      have hFf₁ := one_le_expect_rpow_of_card_image_le_two P hp1 hp2 hα0 hmin hη hf₁G
        (latala_minimizer_card_image_le_two P hp1 hp2 hf₁_nn hf₁G hf₁_min)
      by_cases hf0 : f = 0
      · simp [hf0, G, FinDist.expect, Real.zero_rpow (show p / 2 ≠ 0 by linarith),
          Real.zero_rpow (show p ≠ 0 by linarith)]
      · have hGf : 0 < G f := by
          obtain ⟨ω₀, hω₀⟩ := Function.ne_iff.mp hf0
          have hsq : 0 < P.dist.expect fun ω => f ω ^ 2 :=
            sum_pos' (fun ω _ => mul_nonneg (P.dist.nonneg ω) (sq_nonneg _))
              ⟨ω₀, mem_univ ω₀, mul_pos (P.pmf_pos ω₀) (sq_pos_of_ne_zero hω₀)⟩
          nlinarith [sq_pos_of_ne_zero hη0,
            mul_nonneg (show 0 ≤ 1 - η ^ 2 by linarith) (sq_nonneg (P.dist.expect f))]
        have hqmin := (le_div_iff₀ (Real.rpow_pos_of_pos hGf _)).mp (hFf₁.trans (hf₁_min f hf0))
        linarith
  · exact (lpNormDist_noiseOp_one_of_card_lt_two P hcard zero_lt_two (by linarith) η f).le

/-- Strict `2 < q` case of Wolff's `(2, q, η)`-hypercontractivity theorem by duality from
`lpNormDist_two_noiseOp_one_le`. -/
private theorem lpNormDist_noiseOp_one_le_of_two_lt {Ω : Type*} [Fintype Ω] (P : FiniteProbSpace Ω)
    {q α η : ℝ} (hq : 2 < q) (hα0 : 0 < α) (hmin : α ≤ P.minAtom)
    (hη : |η| ≤ wolffEta q α) (f : Ω → ℝ) :
    lpNormDist P.dist q (fun ω => (1 - η) * P.dist.expect f + η * f ω) ≤
      lpNormDist P.dist 2 f := by
  let Tf : Ω → ℝ := fun ω => (1 - η) * P.dist.expect f + η * f ω
  by_cases hTf : lpNormDist P.dist q Tf = 0
  · rw [hTf]
    exact lpNormDist_nonneg P.dist 2 f
  · have hTf_pos : 0 < lpNormDist P.dist q Tf :=
      lt_of_le_of_ne (lpNormDist_nonneg P.dist q Tf) (Ne.symm hTf)
    set p := q / (q - 1)
    have hp1 : 1 < p := (one_lt_div (by linarith)).mpr (by linarith)
    have hp2 : p < 2 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
    have hpq : p / (p - 1) = q := by
      simp only [p]
      field_simp [(show q - 1 ≠ 0 by linarith)]
      ring
    let g : Ω → ℝ := fun ω => (if 0 ≤ Tf ω then (1 : ℝ) else -1) * |Tf ω| ^ (q - 1)
    have hmul (ω : Ω) : g ω * Tf ω = |Tf ω| ^ q := by
      have h1 : (if 0 ≤ Tf ω then (1 : ℝ) else -1) * Tf ω = |Tf ω| := by
        split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
      rw [show g ω * Tf ω = |Tf ω| ^ (q - 1) * ((if 0 ≤ Tf ω then (1 : ℝ) else -1) * Tf ω) by
        simp only [g]
        ring, h1]
      by_cases hz : Tf ω = 0
      · simp [hz, Real.zero_rpow (by linarith : q ≠ 0)]
      · rw [← Real.rpow_add_one (abs_pos.mpr hz).ne', sub_add_cancel]
    have hgp (ω : Ω) : |g ω| ^ p = |Tf ω| ^ q := by
      have habs : |g ω| = |Tf ω| ^ (q - 1) := by
        simp only [g, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        split_ifs <;> simp
      rw [habs, ← Real.rpow_mul (abs_nonneg _), show (q - 1) * p = q by
        simp only [p]
        field_simp [(show q - 1 ≠ 0 by linarith)]]
    have hself_adj : P.dist.expect (fun ω => g ω * Tf ω) =
        P.dist.expect (fun ω => ((1 - η) * P.dist.expect g + η * g ω) * f ω) := by
      have h1 : (fun ω => g ω * Tf ω) =
          fun ω => (1 - η) * P.dist.expect f * g ω + η * (g ω * f ω) := funext fun _ => by
        simp only [Tf]
        ring
      have h2 : (fun ω => ((1 - η) * P.dist.expect g + η * g ω) * f ω) =
          fun ω => (1 - η) * P.dist.expect g * f ω + η * (g ω * f ω) := funext fun _ => by ring
      rw [h1, h2, P.dist.expect_add, P.dist.expect_add, P.dist.expect_const_mul,
        P.dist.expect_const_mul, P.dist.expect_const_mul]
      ring
    have hnorm_g : lpNormDist P.dist p g = lpNormDist P.dist q Tf ^ (q - 1) := by
      simp only [lpNormDist, hgp, ← Real.rpow_mul (expect_abs_rpow_nonneg P.dist q Tf),
        show p⁻¹ = q⁻¹ * (q - 1) by
          simp only [p]
          field_simp [(show q ≠ 0 by linarith), (show q - 1 ≠ 0 by linarith)]]
    have hchain : lpNormDist P.dist q Tf ^ q ≤
        lpNormDist P.dist q Tf ^ (q - 1) * lpNormDist P.dist 2 f := by
      rw [lpNormDist_rpow P.dist (by linarith : q ≠ 0) Tf,
        P.dist.expect_congr fun ω => (hmul ω).symm, hself_adj]
      refine (expect_mul_le_lpNormDist_two P.dist _ f).trans (hnorm_g ▸
        mul_le_mul_of_nonneg_right
          (lpNormDist_two_noiseOp_one_le P hp1 hp2 hα0 hmin (by rwa [hpq]) g)
          (lpNormDist_nonneg P.dist 2 f))
    rw [show lpNormDist P.dist q Tf ^ q =
        lpNormDist P.dist q Tf ^ (q - 1) * lpNormDist P.dist q Tf by
      rw [← Real.rpow_add_one hTf_pos.ne', sub_add_cancel]] at hchain
    exact le_of_mul_le_mul_left hchain (Real.rpow_pos_of_pos hTf_pos _)

/-- **Wolff's `(2, q, η)`-hypercontractivity theorem** on a single `FiniteProbSpace Ω`
(Wolff 2007; Mossel 2010, Theorem 3.17; [ODonnell2014, Theorem 10.18, Corollary 10.20]): for
`2 ≤ q`, `0 < α`, `α ≤ P.minAtom`, and `|η| ≤ wolffEta q α`,
`‖(1 - η) E[f] + η f‖_q ≤ ‖f‖_2`. -/
theorem lpNormDist_noiseOp_one_le {Ω : Type*} [Fintype Ω] (P : FiniteProbSpace Ω)
    {q α η : ℝ} (hq : 2 ≤ q) (hα0 : 0 < α) (hmin : α ≤ P.minAtom)
    (hη : |η| ≤ wolffEta q α) (f : Ω → ℝ) :
    lpNormDist P.dist q (fun ω => (1 - η) * P.dist.expect f + η * f ω) ≤
      lpNormDist P.dist 2 f := by
  rcases hq.eq_or_lt with rfl | hq2
  · by_cases hcard : 2 ≤ Fintype.card Ω
    · have hη1 : |η| ≤ 1 := by
        rwa [wolffEta_two hα0 (by linarith [P.minAtom_le_half hcard])] at hη
      have hη2 : η ^ 2 ≤ 1 := by nlinarith [abs_le.mp hη1]
      rw [lpNormDist_two, lpNormDist_two, expect_noiseOp_one_sq]
      refine Real.sqrt_le_sqrt ?_
      nlinarith [sq_expect_le_expect_sq P.dist f]
    · exact (lpNormDist_noiseOp_one_of_card_lt_two P hcard zero_lt_two zero_lt_two η f).le
  · exact lpNormDist_noiseOp_one_le_of_two_lt P hq2 hα0 hmin hη f

end Cslib.Probability.ProductSpace
