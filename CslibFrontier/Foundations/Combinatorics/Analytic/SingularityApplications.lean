/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Nat.Choose.Central

import CslibFrontier.Foundations.Combinatorics.Analytic.SingularityAnalysis
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial Applications of Singularity Analysis

This leaf module applies the Flajolet–Odlyzko dominant-singularity transfer theorem from
`CslibFrontier.Foundations.Combinatorics.Analytic.SingularityAnalysis` to two flagship algebraic
generating functions (`[FlajoletSedgewick2009, Chapter VI, Section VI.2, Figure VI.3 (p. 384) and
Figure VI.5 (p. 388)]`):

* **Central binomial coefficients** `(2 * n).choose n`: proves the analytic generating function
  `(1 - 4 * z) ^ (-1 / 2) = ∑ (2 * n).choose n * z ^ n` on `Metric.eball 0 (1 / 4)`
  (`hasFPowerSeriesOnBall_centralBinom`) and transfers the square-root singularity at `ρ = 1 / 4`
  to obtain `((2 * n).choose n : ℝ) ~ 4 ^ n / √(π * n)` (`centralBinom_isEquivalent`).
* **Catalan numbers** `catalan n`: proves the analytic generating function
  `(1 - (1 - 4 * z) ^ (1 / 2)) / (2 * z) = ∑ catalan n * z ^ n` on `Metric.eball 0 (1 / 4)`
  (`hasFPowerSeriesOnBall_catalan`) and transfers the singular part `-2 * (1 - 4 * z) ^ (1 / 2)`
  at `ρ = 1 / 4` to obtain `(catalan n : ℝ) ~ 4 ^ n / (√π * n ^ (3 / 2))` (`catalan_isEquivalent`).

## Main results

* `Cslib.Combinatorics.Analytic.hasFPowerSeriesOnBall_centralBinom`: analytic OGF
  `(1 - 4 * z) ^ (-1 / 2)` for central binomial coefficients on `eball 0 (1 / 4)`.
* `Cslib.Combinatorics.Analytic.centralBinom_isEquivalent`: asymptotic equivalence
  `((2 * n).choose n : ℝ) ~ 4 ^ n / √(π * n)` via `singularity_transfer_isEquivalent`.
* `Cslib.Combinatorics.Analytic.hasFPowerSeriesOnBall_catalan`: analytic OGF
  `(1 - (1 - 4 * z) ^ (1 / 2)) / (2 * z)` for Catalan numbers on `eball 0 (1 / 4)`.
* `Cslib.Combinatorics.Analytic.catalan_isEquivalent`: asymptotic equivalence
  `(catalan n : ℝ) ~ 4 ^ n / (√π * n ^ (3 / 2))` via `singularity_transfer_isEquivalent`.

## References

* `[FlajoletSedgewick2009]`, Chapter VI: Section VI.2, Figure VI.3 (p. 384) and Figure VI.5
  (p. 388).
-/

public section

open Complex Metric Set Filter Asymptotics
open scoped Topology NNReal ENNReal

namespace Cslib.Combinatorics.Analytic

private lemma half_ne_neg_nat (k : ℕ) : (1 / 2 : ℂ) ≠ -(k : ℂ) := by
  intro h
  have hre := congrArg Complex.re h
  simp only [div_ofNat_re, one_re, neg_re, natCast_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma neg_half_ne_neg_nat (k : ℕ) : (-(1 / 2 : ℂ)) ≠ -(k : ℂ) := by
  intro h
  have hre := congrArg Complex.re h
  simp only [neg_re, div_ofNat_re, one_re, natCast_re] at hre
  have h2 : (2 * k : ℕ) = 1 := by exact_mod_cast (show (2 * (k : ℝ)) = 1 by linarith)
  omega

private lemma gamma_one_half_eq_sqrt_pi : Complex.Gamma (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
  rw [Complex.Gamma_one_half_eq, Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
  norm_num

private lemma gamma_neg_one_half_eq :
    Complex.Gamma (-(1 / 2 : ℂ)) = -(2 : ℂ) * (Real.sqrt Real.pi : ℂ) := by
  have h1 := Complex.Gamma_add_one (-(1 / 2 : ℂ)) (by norm_num)
  rw [show -(1 / 2 : ℂ) + 1 = 1 / 2 by norm_num, gamma_one_half_eq_sqrt_pi] at h1
  linear_combination 2 * h1

private lemma enorm_quarter : ‖(1 / 4 : ℂ)‖ₑ = ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  rw [eNorm_eq_nnNorm, nnNorm_div, nnNorm_one, Complex.nnNorm_ofNat]

/-- Exact identity `Ring.choose (1 / 2 + n - 1) n * 4 ^ n = (2 * n).choose n` via Legendre's
duplication formula for `Complex.Gamma`. -/
private lemma choose_half_mul_four_pow (n : ℕ) :
    Ring.choose ((1 / 2 : ℂ) + n - 1) n * (4 : ℂ) ^ n = ((2 * n).choose n : ℂ) := by
  rw [choose_add_sub_one_eq_gamma_div half_ne_neg_nat, gamma_one_half_eq_sqrt_pi]
  have hdup := Complex.Gamma_mul_Gamma_add_half ((n : ℂ) + 1)
  have hgn1 : Complex.Gamma ((n : ℂ) + 1) = (n.factorial : ℂ) := Complex.Gamma_nat_eq_factorial n
  have hg2n : Complex.Gamma (2 * ((n : ℂ) + 1)) = (((2 * n + 1).factorial : ℕ) : ℂ) := by
    rw [show (2 : ℂ) * ((n : ℂ) + 1) = (((2 * n + 1 : ℕ) : ℂ) + 1) by push_cast; ring,
      Complex.Gamma_nat_eq_factorial]
  have hgh : Complex.Gamma ((n : ℂ) + 1 + 1 / 2) =
      ((n : ℂ) + 1 / 2) * Complex.Gamma (1 / 2 + (n : ℂ)) := by
    have hne : (1 / 2 : ℂ) + (n : ℂ) ≠ 0 := by
      intro h; have hre := congrArg Complex.re h
      simp only [add_re, div_ofNat_re, one_re, natCast_re, zero_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [show (n : ℂ) + 1 + 1 / 2 = (1 / 2 + (n : ℂ)) + 1 by ring, Complex.Gamma_add_one _ hne]
    ring
  have hpow2 : (2 : ℂ) ^ (1 - 2 * ((n : ℂ) + 1)) = (2 : ℂ)⁻¹ * ((4 : ℂ) ^ n)⁻¹ := by
    rw [show (1 : ℂ) - 2 * ((n : ℂ) + 1) = (-1 : ℂ) + (-((2 * n : ℕ) : ℂ)) by push_cast; ring,
      Complex.cpow_add _ _ (by norm_num), Complex.cpow_neg_one, Complex.cpow_neg,
      Complex.cpow_natCast, pow_mul, show (2 : ℂ) ^ 2 = 4 by norm_num]
  have hchoose : ((2 * n).choose n : ℂ) * (n.factorial : ℂ) * (n.factorial : ℂ) =
      ((2 * n).factorial : ℂ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega] at hnat
    exact_mod_cast hnat
  have hfac2 : (((2 * n + 1).factorial : ℕ) : ℂ) =
      (2 * (n : ℂ) + 1) * ((2 * n).factorial : ℂ) := by rw [Nat.factorial_succ]; push_cast; ring
  rw [hgn1, hgh, hg2n, hfac2, hpow2] at hdup
  have hfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h4_ne : (4 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have hpi_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2n1_ne : (2 : ℂ) * (n : ℂ) + 1 ≠ 0 := by
    intro h; have hre := congrArg Complex.re h
    simp only [add_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero, sub_zero,
      one_re, zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hpi_ne hfac_ne)]
  apply mul_left_cancel₀ h2n1_ne
  apply mul_right_cancel₀ hfac_ne
  have hdup' : (2 : ℂ) * ((n.factorial : ℂ) * (((n : ℂ) + 1 / 2) * Complex.Gamma (1 / 2 + n))) *
      (4 : ℂ) ^ n = (2 * (n : ℂ) + 1) * ((2 * n).factorial : ℂ) * (Real.sqrt Real.pi : ℂ) := by
    have h1 := congrArg (fun x => (2 : ℂ) * x * (4 : ℂ) ^ n) hdup
    rw [h1]; field_simp [h4_ne]
  have hrearr : (2 * (n : ℂ) + 1) * (((2 * n).choose n : ℂ) *
      ((Real.sqrt Real.pi : ℂ) * (n.factorial : ℂ))) * (n.factorial : ℂ) =
      (2 * (n : ℂ) + 1) * (((2 * n).choose n : ℂ) * (n.factorial : ℂ) * (n.factorial : ℂ)) *
        (Real.sqrt Real.pi : ℂ) := by ring
  rw [hrearr, hchoose, ← hdup']
  ring

/-- Descends asymptotic equivalence `~[l]` from `ℂ` back to `ℝ` for real-valued sequences. -/
private lemma isEquivalent_of_ofReal {ι : Type*} {l : Filter ι} {u v : ι → ℝ}
    (h : (fun i => (u i : ℂ)) ~[l] fun i => (v i : ℂ)) : u ~[l] v := by
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff] at h ⊢
  intro c hc
  filter_upwards [h hc] with i hi
  simpa only [Pi.sub_apply, ← Complex.ofReal_sub, Complex.norm_real] using hi

/-- Holomorphicity of `(1 - 4 * z) ^ s` on the scaled `Δ`-domain `(1 / 4) * Δ(2, π / 4)`. -/
private lemma differentiableOn_one_sub_four_mul_cpow (s : ℂ) :
    DifferentiableOn ℂ (fun z : ℂ => (1 - 4 * z) ^ s)
      (((1 / 4 : ℂ) * ·) '' deltaDomain 2 (Real.pi / 4)) :=
  (differentiableOn_one_sub_cpow_deltaDomain (R := 2) (φ := Real.pi / 4)
    (by positivity) s).comp (differentiableOn_id.const_mul (4 : ℂ)) fun _ ⟨w, hw, hz⟩ => by
      subst hz
      simpa only [id_eq, ← mul_assoc, (show (4 : ℂ) * (1 / 4) = 1 by norm_num), one_mul] using hw

/-- **Analytic OGF of central binomial coefficients**:
`(1 - 4 * z) ^ (-1 / 2) = ∑ (2 * n).choose n * z ^ n` on `Metric.eball 0 (1 / 4)`. -/
theorem hasFPowerSeriesOnBall_centralBinom :
    HasFPowerSeriesOnBall (fun z : ℂ => (1 - 4 * z) ^ (-(1 / 2 : ℂ)))
      (FormalMultilinearSeries.ofScalars ℂ fun n => ((2 * n).choose n : ℂ))
      0 ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  have hbase := hasFPowerSeriesOnBall_one_sub_div_neg_cpow (1 / 2 : ℂ)
    (ρ := (1 / 4 : ℂ)) (by norm_num)
  rw [enorm_quarter] at hbase
  convert hbase.congr fun z _ => ?_ using 1
  · congr 1
    ext n
    rw [show ((1 / 4 : ℂ)⁻¹) = (4 : ℂ) by norm_num, choose_half_mul_four_pow]
  · dsimp only
    congr 1
    ring

/-- **Central binomial asymptotic equivalence**
(`[FlajoletSedgewick2009, Section VI.2, Figure VI.5, p. 388]`):
`((2 * n).choose n : ℝ) ~ 4 ^ n / √(π * n)` as `n → ∞`, proved via the Flajolet–Odlyzko
dominant-singularity transfer theorem `singularity_transfer_isEquivalent`. -/
theorem centralBinom_isEquivalent :
    (fun n : ℕ => ((2 * n).choose n : ℝ)) ~[atTop]
      fun n : ℕ => (4 : ℝ) ^ n / Real.sqrt (Real.pi * n) := by
  have hasymp : (fun z : ℂ => (1 - 4 * z) ^ (-(1 / 2 : ℂ))) ~[nhdsWithin (1 / 4)
      (((1 / 4 : ℂ) * ·) '' deltaDomain 2 (Real.pi / 4))]
      fun z : ℂ => (1 : ℂ) * (1 - z / (1 / 4 : ℂ)) ^ (-(1 / 2 : ℂ)) :=
    Filter.EventuallyEq.isEquivalent <| Eventually.of_forall fun z => by
      dsimp only; rw [one_mul]; congr 1; ring
  have htrans := singularity_transfer_isEquivalent (R := 2) (φ := Real.pi / 4)
    (ρ := (1 / 4 : ℂ)) (c := 1) (α := (1 / 2 : ℂ))
    (by norm_num) (by linarith [Real.pi_pos]) (by norm_num) one_ne_zero half_ne_neg_nat
    (differentiableOn_one_sub_four_mul_cpow _) hasFPowerSeriesOnBall_centralBinom.hasFPowerSeriesAt
    hasymp
  refine isEquivalent_of_ofReal ?_
  have hleft : (fun n : ℕ => (((2 * n).choose n : ℝ) : ℂ)) =ᶠ[atTop]
      fun n => (FormalMultilinearSeries.ofScalars ℂ fun m => ((2 * m).choose m : ℂ)).coeff n :=
    Eventually.of_forall fun n => by
      simp only [FormalMultilinearSeries.coeff_ofScalars, Complex.ofReal_natCast]
  have hright : (fun n : ℕ => (1 : ℂ) * (1 / 4 : ℂ)⁻¹ ^ n *
        ((n : ℂ) ^ ((1 / 2 : ℂ) - 1) / Complex.Gamma (1 / 2 : ℂ))) =ᶠ[atTop]
      fun n : ℕ => (((4 : ℝ) ^ n / Real.sqrt (Real.pi * n) : ℝ) : ℂ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hpow : (n : ℂ) ^ ((1 / 2 : ℂ) - 1) = ((Real.sqrt n)⁻¹ : ℝ) := by
      rw [show (1 / 2 : ℂ) - 1 = -((1 / 2 : ℝ) : ℂ) by push_cast; norm_num, Complex.cpow_neg,
        ← Complex.ofReal_natCast, ← Complex.ofReal_cpow hn_pos.le, ← Real.sqrt_eq_rpow,
        Complex.ofReal_inv]
    rw [one_mul, show ((1 / 4 : ℂ)⁻¹) = (4 : ℂ) by norm_num, gamma_one_half_eq_sqrt_pi, hpow,
      Real.sqrt_mul Real.pi_pos.le]
    push_cast
    ring
  exact hleft.trans_isEquivalent (htrans.trans hright.isEquivalent)

/-- The complex generating function of the Catalan numbers, with the removable singularity at `0`
filled by its limit `1`. -/
private noncomputable def catalanGF (z : ℂ) : ℂ :=
  if z = 0 then 1 else (1 - (1 - 4 * z) ^ ((1 / 2 : ℂ))) / (2 * z)

/-- Exact coefficient identity linking the `(n + 1)`-th Taylor coefficient of
`(1 - (1 - 4 * z) ^ (1 / 2)) / 2` to `catalan n`. -/
private lemma catalan_coeff_eq (n : ℕ) :
    -(1 / 2 : ℂ) * (Ring.choose (-(1 / 2 : ℂ) + (n + 1 : ℕ) - 1) (n + 1) * (4 : ℂ) ^ (n + 1)) =
      (catalan n : ℂ) := by
  rw [choose_add_sub_one_eq_gamma_div neg_half_ne_neg_nat]
  have hgn : Complex.Gamma (-(1 / 2 : ℂ) + (n + 1 : ℕ)) = Complex.Gamma ((1 / 2 : ℂ) + n) := by
    congr 1; push_cast; ring
  have hcb := choose_half_mul_four_pow n
  rw [choose_add_sub_one_eq_gamma_div half_ne_neg_nat, gamma_one_half_eq_sqrt_pi] at hcb
  have hcat : (catalan n : ℂ) * ((n : ℂ) + 1) = ((2 * n).choose n : ℂ) := by
    have hdvd := Nat.succ_dvd_centralBinom n
    have hnat : catalan n * (n + 1) = (2 * n).choose n := by
      rw [catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose,
        Nat.div_mul_cancel (Nat.centralBinom_eq_two_mul_choose n ▸ hdvd)]
    exact_mod_cast hnat
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [hgn, gamma_neg_one_half_eq, Nat.factorial_succ, pow_succ]
  push_cast
  apply mul_right_cancel₀ hn1
  rw [hcat, ← hcb]
  field_simp [hn1, hfac, hpi]
  ring

/-- **Analytic OGF of Catalan numbers**:
`(1 - (1 - 4 * z) ^ (1 / 2)) / (2 * z) = ∑ catalan n * z ^ n` on `Metric.eball 0 (1 / 4)`
(with the removable singularity at `z = 0` taking value `1`). -/
theorem hasFPowerSeriesOnBall_catalan :
    HasFPowerSeriesOnBall
      (fun z : ℂ => if z = 0 then 1 else (1 - (1 - 4 * z) ^ ((1 / 2 : ℂ))) / (2 * z))
      (FormalMultilinearSeries.ofScalars ℂ fun n => (catalan n : ℂ))
      0 ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  have hbase := hasFPowerSeriesOnBall_one_sub_div_neg_cpow (-(1 / 2 : ℂ))
    (ρ := (1 / 4 : ℂ)) (by norm_num)
  rw [enorm_quarter] at hbase
  let pcat := FormalMultilinearSeries.ofScalars ℂ fun n => (catalan n : ℂ)
  have hsum_all : ∀ z ∈ eball (0 : ℂ) ((1 / 4 : ℝ≥0) : ℝ≥0∞),
      HasSum (fun n => (catalan n : ℂ) * z ^ n)
        (if z = 0 then 1 else (1 - (1 - 4 * z) ^ ((1 / 2 : ℂ))) / (2 * z)) := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      simp only [ite_true]
      convert hasSum_ite_eq (0 : ℕ) (1 : ℂ) using 1
      ext (_ | n) <;> simp
    · simp only [hz0, ite_false]
      have h2 : HasSum (fun n : ℕ => Ring.choose (-(1 / 2 : ℂ) + n - 1) n * (4 : ℂ) ^ n * z ^ n)
          ((1 - 4 * z) ^ (1 / 2 : ℂ)) := by
        convert hbase.hasSum hz using 1
        · ext n
          simp only [FormalMultilinearSeries.ofScalars, smul_apply,
            ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin, smul_eq_mul,
            show ((1 / 4 : ℂ)⁻¹) = (4 : ℂ) by norm_num]
        · rw [zero_add, neg_neg]
          congr 1
          ring
      have h3 := (hasSum_nat_add_iff' (f := fun n : ℕ =>
          Ring.choose (-(1 / 2 : ℂ) + n - 1) n * (4 : ℂ) ^ n * z ^ n) 1).mpr h2
      simp only [Finset.sum_range_one, Nat.cast_zero, add_zero, Ring.choose_zero_right, pow_zero,
        mul_one] at h3
      convert h3.mul_left (-(1 / 2 : ℂ) * z⁻¹) using 1
      · ext n
        rw [pow_succ, ← catalan_coeff_eq n]
        field_simp [hz0]
        ring
      · field_simp [hz0]
        ring
  have hrad_le : ((1 / 4 : ℝ≥0) : ℝ≥0∞) ≤ pcat.radius := by
    refine pcat.le_radius_of_bound 1 (r := 1 / 4) fun n => ?_
    have hnorm : ‖pcat n‖ = (catalan n : ℝ) := by
      simp only [pcat, FormalMultilinearSeries.ofScalars, norm_smul, Complex.norm_natCast,
        ContinuousMultilinearMap.norm_mkPiAlgebraFin, mul_one]
    have hcat_le : (catalan n : ℝ) ≤ (4 : ℝ) ^ n := by
      exact_mod_cast (catalan_eq_centralBinom_div n ▸ Nat.div_le_self _ _).trans
        (Nat.centralBinom_le_four_pow n)
    rw [hnorm]
    calc (catalan n : ℝ) * (((1 / 4 : ℝ≥0) : ℝ)) ^ n ≤ (4 : ℝ) ^ n * (1 / 4 : ℝ) ^ n := by
          push_cast
          gcongr
      _ = 1 := by
          rw [← mul_pow]
          norm_num
  refine ⟨hrad_le, by norm_num, fun {z} hz => ?_⟩
  convert hsum_all z hz using 1
  · ext n
    simp only [FormalMultilinearSeries.ofScalars, smul_apply,
      ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · rw [zero_add]

/-- Holomorphicity of `catalanGF` on `(1 / 4) * Δ(2, π / 4)`, handling the removable singularity at
`z = 0` via `Complex.differentiableOn_dslope`. -/
private lemma differentiableOn_catalanGF :
    DifferentiableOn ℂ catalanGF (((1 / 4 : ℂ) * ·) '' deltaDomain 2 (Real.pi / 4)) := by
  set D : Set ℂ := ((1 / 4 : ℂ) * ·) '' deltaDomain 2 (Real.pi / 4)
  have hD_open : IsOpen D :=
    (Homeomorph.mulLeft₀ (1 / 4 : ℂ) (by norm_num)).isOpenMap _ (isOpen_deltaDomain 2 (Real.pi / 4))
  have h0D : (0 : ℂ) ∈ D :=
    ⟨0, ball_subset_deltaDomain (by norm_num) (by linarith [Real.pi_pos]) (by simp), mul_zero _⟩
  let g : ℂ → ℂ := fun z => (1 - (1 - 4 * z) ^ ((1 / 2 : ℂ))) / 2
  have hg_diff : DifferentiableOn ℂ g D :=
    ((differentiableOn_const 1).sub (differentiableOn_one_sub_four_mul_cpow _)).div_const 2
  have hdslope_eq : dslope g 0 = catalanGF := by
    ext z
    by_cases hz : z = 0
    · subst hz
      simp only [dslope_same, catalanGF, ↓reduceIte]
      have hderiv : HasDerivAt g 1 0 := by
        have h1 : HasDerivAt (fun w : ℂ => 1 - 4 * w) (-4) 0 := by
          simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (4 : ℂ)).const_sub 1
        have h2 : HasDerivAt (fun w : ℂ => (1 - 4 * w) ^ ((1 / 2 : ℂ)))
            ((1 / 2 : ℂ) * (1 - 4 * 0) ^ ((1 / 2 : ℂ) - 1) * (-4)) 0 :=
          h1.cpow_const (by simp [Complex.mem_slitPlane_iff])
        convert (h2.const_sub 1).div_const 2 using 1
        norm_num
      exact hderiv.deriv
    · simp only [dslope_of_ne _ hz, slope_def_field, catalanGF, hz, ↓reduceIte, g, mul_zero,
        sub_zero, Complex.one_cpow, sub_self, zero_div]
      ring
  exact hdslope_eq ▸ (Complex.differentiableOn_dslope (hD_open.mem_nhds h0D)).mpr hg_diff

/-- Singular expansion `catalanGF z - 2 ~ -2 * (1 - 4 * z) ^ (1 / 2)` as `z → 1 / 4` within the
scaled `Δ`-domain `(1 / 4) * Δ(2, π / 4)`. -/
private lemma catalanGF_sub_two_isEquivalent :
    (fun z => catalanGF z - 2) ~[nhdsWithin (1 / 4)
      (((1 / 4 : ℂ) * ·) '' deltaDomain 2 (Real.pi / 4))]
      fun z => (-2 : ℂ) * (1 - z / (1 / 4 : ℂ)) ^ (-(-(1 / 2 : ℂ))) := by
  set D : Set ℂ := ((1 / 4 : ℂ) * ·) '' deltaDomain 2 (Real.pi / 4)
  have hρ : (1 / 4 : ℂ) ≠ 0 := by norm_num
  have hne : ∀ᶠ z in nhdsWithin (1 / 4) D,
      (-2 : ℂ) * (1 - z / (1 / 4 : ℂ)) ^ (-(-(1 / 2 : ℂ))) ≠ 0 := by
    refine eventually_nhdsWithin_of_forall fun z hz => ?_
    rcases hz with ⟨w, hw, rfl⟩
    rw [mul_div_cancel_left₀ _ hρ, neg_neg]
    exact mul_ne_zero (by norm_num) (cpow_ne_zero_iff.mpr (Or.inl (sub_ne_zero.mpr hw.2.1.symm)))
  rw [Asymptotics.isEquivalent_iff_tendsto_one hne]
  have h1w_ne : ∀ w ∈ deltaDomain 2 (Real.pi / 4), 1 - 4 * ((1 / 4 : ℂ) * w) ≠ 0 := fun w hw => by
    rw [← mul_assoc, show (4 : ℂ) * (1 / 4) = 1 by norm_num, one_mul]
    exact sub_ne_zero.mpr hw.2.1.symm
  have hsqrt_tend : Tendsto (fun z : ℂ => (1 - 4 * z) ^ ((1 / 2 : ℂ))) (nhdsWithin (1 / 4) D)
      (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hcont : Continuous fun z : ℂ => ‖1 - 4 * z‖ ^ (1 / 2 : ℝ) :=
      (continuous_const.sub (continuous_const.mul continuous_id)).norm.rpow_const
        fun _ => Or.inr (by norm_num)
    have h14 : Tendsto (fun z : ℂ => ‖1 - 4 * z‖ ^ (1 / 2 : ℝ)) (nhdsWithin (1 / 4) D) (𝓝 0) := by
      have ht := (hcont.continuousAt (x := (1 / 4 : ℂ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := D))
      simpa only [show (1 : ℂ) - 4 * (1 / 4) = 0 by norm_num, norm_zero,
        Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using ht
    refine h14.congr' (eventually_nhdsWithin_of_forall fun z hz => ?_)
    rcases hz with ⟨w, hw, rfl⟩
    dsimp only
    rw [Complex.norm_cpow_of_ne_zero (h1w_ne w hw)]
    simp only [div_ofNat_re, one_re, div_ofNat_im, one_im, zero_div, mul_zero, Real.exp_zero,
      div_one]
  have h4z_tend : Tendsto (fun z : ℂ => 4 * z) (nhdsWithin (1 / 4) D) (𝓝 1) := by
    have ht := ((continuous_const_mul (4 : ℂ)).continuousAt (x := (1 / 4 : ℂ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := D))
    simpa only [show (4 : ℂ) * (1 / 4) = 1 by norm_num] using ht
  have hlim : Tendsto (fun z : ℂ => (1 - (1 - 4 * z) ^ ((1 / 2 : ℂ))) / (4 * z))
      (nhdsWithin (1 / 4) D) (𝓝 1) := by
    have ht := (tendsto_const_nhds (x := (1 : ℂ)).sub hsqrt_tend).div h4z_tend one_ne_zero
    rw [sub_zero, div_one] at ht
    exact ht
  refine hlim.congr' ?_
  have hne0 : ∀ᶠ z in nhdsWithin (1 / 4) D, z ≠ 0 :=
    nhdsWithin_le_nhds (isOpen_ne.mem_nhds (by norm_num : (1 / 4 : ℂ) ≠ 0))
  filter_upwards [hne0, self_mem_nhdsWithin] with z hz0 hzD
  rcases hzD with ⟨w, hw, rfl⟩
  have h1w : 1 - 4 * ((1 / 4 : ℂ) * w) ≠ 0 := h1w_ne w hw
  have hsq : ((1 - 4 * ((1 / 4 : ℂ) * w)) ^ ((1 / 2 : ℂ))) ^ 2 = 1 - 4 * ((1 / 4 : ℂ) * w) := by
    rw [sq, ← Complex.cpow_add _ _ h1w]; norm_num
  have hs_ne : (1 - 4 * ((1 / 4 : ℂ) * w)) ^ ((1 / 2 : ℂ)) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl h1w)
  have hw0 : w ≠ 0 := right_ne_zero_of_mul hz0
  dsimp only [Pi.div_apply]
  rw [catalanGF, ite_eq_right_iff.mpr fun h => absurd h hz0, neg_neg, mul_div_cancel_left₀ _ hρ]
  have h4w : 4 * ((1 / 4 : ℂ) * w) = w := by ring
  rw [h4w] at hsq hs_ne ⊢
  field_simp [hz0, hw0, hs_ne]
  linear_combination -4 * hsq

/-- **Catalan number asymptotic equivalence**
(`[FlajoletSedgewick2009, Section VI.2, Figure VI.3 (p. 384) and Figure VI.5 (p. 388)]`):
`(catalan n : ℝ) ~ 4 ^ n / (√π * n ^ (3 / 2))` as `n → ∞`, proved by applying
`singularity_transfer_isEquivalent` to `catalanGF z - 2`. -/
theorem catalan_isEquivalent :
    (fun n : ℕ => (catalan n : ℝ)) ~[atTop]
      fun n : ℕ => (4 : ℝ) ^ n / (Real.sqrt Real.pi * (n : ℝ) ^ (3 / 2 : ℝ)) := by
  have hp_sub : HasFPowerSeriesAt (fun z => catalanGF z - 2)
      (FormalMultilinearSeries.ofScalars ℂ (fun n => (catalan n : ℂ)) -
        constFormalMultilinearSeries ℂ ℂ (2 : ℂ)) 0 :=
    hasFPowerSeriesOnBall_catalan.hasFPowerSeriesAt.sub (hasFPowerSeriesAt_const (c := (2 : ℂ)))
  have htrans := singularity_transfer_isEquivalent (R := 2) (φ := Real.pi / 4)
    (ρ := (1 / 4 : ℂ)) (c := -2) (α := -(1 / 2 : ℂ))
    (by norm_num) (by linarith [Real.pi_pos]) (by norm_num) (by norm_num) neg_half_ne_neg_nat
    (differentiableOn_catalanGF.sub (differentiableOn_const 2)) hp_sub
    catalanGF_sub_two_isEquivalent
  refine isEquivalent_of_ofReal ?_
  have hleft : (fun n : ℕ => ((catalan n : ℝ) : ℂ)) =ᶠ[atTop] fun n =>
      (FormalMultilinearSeries.ofScalars ℂ (fun m => (catalan m : ℂ)) -
        constFormalMultilinearSeries ℂ ℂ (2 : ℂ)).coeff n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : n ≠ 0 := by omega
    change ((catalan n : ℝ) : ℂ) =
      (FormalMultilinearSeries.ofScalars ℂ (fun m => (catalan m : ℂ))).coeff n -
        (constFormalMultilinearSeries ℂ ℂ (2 : ℂ)).coeff n
    rw [FormalMultilinearSeries.coeff_ofScalars, FormalMultilinearSeries.coeff,
      constFormalMultilinearSeries_apply_of_ne_zero hn0]
    simp
  have hright : (fun n : ℕ => (-2 : ℂ) * (1 / 4 : ℂ)⁻¹ ^ n *
        ((n : ℂ) ^ (-(1 / 2 : ℂ) - 1) / Complex.Gamma (-(1 / 2 : ℂ)))) =ᶠ[atTop]
      fun n : ℕ => (((4 : ℝ) ^ n / (Real.sqrt Real.pi * (n : ℝ) ^ (3 / 2 : ℝ)) : ℝ) : ℂ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hpow : (n : ℂ) ^ (-(1 / 2 : ℂ) - 1) = (((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ : ℝ) := by
      rw [show -(1 / 2 : ℂ) - 1 = -((3 / 2 : ℝ) : ℂ) by push_cast; norm_num, Complex.cpow_neg,
        ← Complex.ofReal_natCast, ← Complex.ofReal_cpow hn_pos.le, Complex.ofReal_inv]
    rw [show ((1 / 4 : ℂ)⁻¹) = (4 : ℂ) by norm_num, gamma_neg_one_half_eq, hpow]
    have hpi_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hn32_ne : (((n : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hn_pos _).ne'
    push_cast
    field_simp [hpi_ne, hn32_ne]
  exact hleft.trans_isEquivalent (htrans.trans hright.isEquivalent)

end Cslib.Combinatorics.Analytic
