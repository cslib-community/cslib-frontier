/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Degree
public import CslibFrontier.Foundations.BooleanAnalysis.Hypercontractivity.LpNorm
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Data.Finset.Density
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.OneAddRpow
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Kirshner–Samorodnitsky moment and tail bounds for low-degree Boolean polynomials

Let `f : (ι → Bool) → ℝ` be a polynomial of degree at most `w` on the `n`-dimensional Boolean cube
(`f ∈ BitString.lowDegree ℝ ι w`, `n = |ι|`), with `2 w ≤ n`. Kirshner and Samorodnitsky
[KirshnerSamorodnitsky2021, Theorem 1.3, Corollary 1.4, and Theorem 1.5] improve the Bonami–Beckner
hypercontractive moment ratio `𝔼 |f| ^ p / (𝔼 f ^ 2) ^ (p / 2) ≤ (p - 1) ^ (p w / 2)` to an
explicit exponent `ψ(p, w / n)` (in nats, `Cslib.BitString.ksPsi`):

* **Moment ratio bound** [KirshnerSamorodnitsky2021, Corollary 1.4]: for `p ≥ 2` and `2 w ≤ n`,
  `𝔼 |f| ^ p ≤ (𝔼 f ^ 2) ^ (p / 2) exp (n ψ(p, w / n))`
  (`Cslib.BitString.expect_abs_rpow_le_of_lowDegree`). At `p = 3` and `0 < w`, `2 w < n`, this
  specializes to `𝔼 |f| ^ 3 ≤ (𝔼 f ^ 2) ^ (3 / 2) exp (n (h(ρ) / 2 - γ(ρ)))` with `ρ = w / n` and
  `γ = Cslib.BitString.ksGamma` (`Cslib.BitString.expect_abs_pow_three_le_of_lowDegree`), matching
  [Saglam2027, Appendix A].
* **Upper tail bound** [KirshnerSamorodnitsky2021, Theorem 1.5]: for `0 < w`, `2 w ≤ n`, `f ≠ 0`,
  and `0 ≤ y ≤ 1 / 2`,
  `Pr[|f| ≥ ‖f‖₂ exp (n (τ(w / n, y) - h(w / n) / 2))] ≤ exp (n (h(y) - log 2))`
  (`Cslib.BitString.dens_ge_le_exp_binEntropy_sub_log_two`), where `τ = Cslib.BitString.ksTau`
  agrees with the integral exponent `Cslib.BitString.ksTailExponent` on `y ≤ 1 / 2 - √(ρ (1 - ρ))`
  and equals `(log 2 + h(ρ) - h(y)) / 2` beyond it. As printed, Theorem 1.5 fails at `w = 0` and
  `y = 0` (`f ≡ 1` has probability `1 > 2 ^ (-n)`), so `0 < w` is necessary for the `≥` event; the
  strict-event corollary `Cslib.BitString.dens_gt_le_exp_binEntropy_sub_log_two` drops `f ≠ 0`.

## Proof overview

Rather than inducting against Krawtchouk polynomials and tensorizing as in
[KirshnerSamorodnitsky2021, Section 4], we give a direct coordinate-by-coordinate proof via
two-point concavity and `L^{p/2}`-Minkowski:

1. For `p ≥ 2`, the function `v ↦ (((1 + √v) ^ p + |1 - √v| ^ p) / 2) ^ (2 / p)` is concave on
   `[0, ∞)`: on `(0, 1)` the sign of its second derivative reduces to
   `sinh ((p - 1) θ) ≥ (p - 1) sinh θ` with `r = (1 - u) / (1 + u) = e ^ (-θ)`. Its tangent line
   at `v = t ^ 2` gives the two-point inequality
   `((|a + b| ^ p + |a - b| ^ p) / 2) ^ (2 / p) ≤ c₀ a ^ 2 + c₁ b ^ 2`
   with `c₀ = h_p(t) ^ (2 / p) (1 - x_p(t))` and `c₁ = h_p(t) ^ (2 / p) x_p(t) / t ^ 2`.
2. Induction on `n` using Minkowski's inequality in `L^{p/2}` (`p / 2 ≥ 1`) tensorizes any such
   two-point bound into `‖f‖_p ^ 2 ≤ ∑_S c₀ ^ (n - |S|) c₁ ^ |S| f̂(S) ^ 2`
   (`Cslib.BitString.lpNorm_sq_le_sum_pow_mul_fourierCoeff_sq`).
3. Since `c₀ ≤ c₁` (`(1 + t) ^ (p - 2) ≥ (1 - t) ^ (p - 2)`), every degree-`w` polynomial satisfies
   `𝔼 |f| ^ p ≤ (𝔼 f ^ 2) ^ (p / 2) exp (n · ksMomentExp p (w / n) t)` for every `t ∈ (0, 1)` by
   Gibbs' inequality (`(1 - ρ) log (1 - x) + ρ log x ≤ -h(ρ)`). Taking the infimum over `t` gives
   Corollary 1.4 (`ksPsi`).
4. For the tail bound on `0 < y < 1 / 2 - √(ρ (1 - ρ))`, the positive quadratic root
   `r = ((1 - 2 ρ) + √((1 - 2 ρ) ^ 2 - 4 y (1 - y))) / (2 (1 - y))` yields explicit parameters
   `p = log ((1 - y) / y) / log (1 / r) > 2` and `t = (1 - r) / (1 + r) ∈ (0, 1)`. The
   antiderivative `Φ(y) = log 2 - (1 - ρ) log (1 + r) - ρ log (1 - r) + y log r` satisfies
   `Φ'(y) = log r = ksTailIntegrand ρ y` (the coefficient of `r'` vanishes by the quadratic
   relation) and `Φ(0) = h(ρ)`, so `ksTailExponent ρ y = Φ(y)` by the fundamental theorem of
   calculus. Markov's inequality on `|f| ^ p` then gives Theorem 1.5; the endpoint `y = 0` follows
   from Cauchy–Schwarz on the Fourier coefficients and the strict entropy ball bound, and
   `y ≥ 1 / 2 - √(ρ (1 - ρ))` is Chebyshev's inequality (`p = 2`).

## Main definitions

* `Cslib.BitString.ksParam`: the auxiliary parameter `x_p(t) = a(p, (1 - t) / 2)`.
* `Cslib.BitString.ksMomentExp`, `Cslib.BitString.ksPsi`: the Kirshner–Samorodnitsky moment
  exponent `ψ(p, ρ)` in nats.
* `Cslib.BitString.ksGamma`: the `p = 3` excess exponent `γ(ρ) = h(ρ) / 2 - ψ(3, ρ)` in nats.
* `Cslib.BitString.ksTailIntegrand`, `Cslib.BitString.ksTailExponent`, `Cslib.BitString.ksTau`:
  the Kirshner–Samorodnitsky tail exponent `τ(ρ, y)` in nats.

## Main results

* `Cslib.BitString.two_point_tangent_le`: the two-point tangent inequality for `p ≥ 2` and
  `t ∈ (0, 1)`.
* `Cslib.BitString.lpNorm_sq_le_sum_pow_mul_fourierCoeff_sq`: weighted Fourier `L^2`-to-`L^p`
  tensorization from any two-point bound.
* `Cslib.BitString.expect_abs_rpow_le_exp_ksMomentExp_of_lowDegree`: parametric moment bound for
  all `t ∈ (0, 1)`.
* `Cslib.BitString.expect_abs_rpow_le_of_lowDegree`: Kirshner–Samorodnitsky Corollary 1.4.
* `Cslib.BitString.expect_abs_pow_three_le_of_lowDegree`: third-moment specialization with
  `ksGamma`.
* `Cslib.BitString.dens_ge_le_exp_binEntropy_sub_log_two`,
  `Cslib.BitString.dens_gt_le_exp_binEntropy_sub_log_two`: Kirshner–Samorodnitsky Theorem 1.5
  (upper tail bound).

## References

* [N. Kirshner and A. Samorodnitsky, *A moment ratio bound for polynomials and some extremal
  properties of Krawtchouk polynomials and Hamming spheres*][KirshnerSamorodnitsky2021],
  arXiv:1909.11929v1, Theorem 1.3, Corollary 1.4, Theorem 1.5, and Section 2.1.
* [M. Saglam, *Linear codes exceeding the Gilbert–Varshamov bound*][Saglam2027], STOC 2027
  submission 1516, Appendix A.
-/

public section

namespace Cslib.BitString

open Finset Real
open scoped BigOperators

private lemma binEntropy_eq (p : ℝ) :
    binEntropy p = -(p * log p) - (1 - p) * log (1 - p) := by
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog, negMulLog]
  ring

/-! ### Kirshner–Samorodnitsky exponents -/

section Exponents

/-- The auxiliary parameter `x_p(t) = t ((1 + t) ^ (p - 1) - (1 - t) ^ (p - 1)) /
((1 + t) ^ p + (1 - t) ^ p)` of [KirshnerSamorodnitsky2021, Lemma 2.5], written in terms of
`t = 1 - 2 δ ∈ [0, 1]` so that `ksParam p (1 - 2 δ) = a(p, δ)`. -/
@[expose] noncomputable def ksParam (p t : ℝ) : ℝ :=
  t * ((1 + t) ^ (p - 1) - (1 - t) ^ (p - 1)) / ((1 + t) ^ p + (1 - t) ^ p)

/-- The parametric moment exponent `log (((1 + t) ^ p + (1 - t) ^ p) / 2) - (p / 2) h(ρ) -
p ρ log t` in nats, whose infimum over `t ∈ (0, 1)` is `ksPsi p ρ`
[KirshnerSamorodnitsky2021, Proposition 2.6]. -/
@[expose] noncomputable def ksMomentExp (p ρ t : ℝ) : ℝ :=
  log (((1 + t) ^ p + (1 - t) ^ p) / 2) - p / 2 * binEntropy ρ - p * ρ * log t

/-- The Kirshner–Samorodnitsky moment ratio exponent `ψ(p, ρ)` in nats
[KirshnerSamorodnitsky2021, Proposition 2.6]: the infimum of `ksMomentExp p ρ t` over
`t ∈ (0, 1)`. The paper's base-`2` exponent equals `ksPsi p ρ / log 2`. -/
@[expose] noncomputable def ksPsi (p ρ : ℝ) : ℝ :=
  sInf (ksMomentExp p ρ '' Set.Ioo 0 1)

/-- The exponent `γ` of the Kirshner–Samorodnitsky third-moment bound as specialized in
[Saglam2027, Appendix A], in nats:
`γ(ρ) = -(ρ / 2) log ρ - 2 (1 - ρ) log (1 - ρ) - log 2 + (1 - 3 ρ / 2) log (2 - 3 ρ)`.
It satisfies `ksPsi 3 ρ = binEntropy ρ / 2 - ksGamma ρ` for `0 < ρ < 1 / 2`. -/
@[expose] noncomputable def ksGamma (ρ : ℝ) : ℝ :=
  -(ρ / 2 * log ρ) - 2 * (1 - ρ) * log (1 - ρ) - log 2 + (1 - 3 * ρ / 2) * log (2 - 3 * ρ)

/-- The integrand `log ((1 - 2 ρ + √((1 - 2 ρ) ^ 2 - 4 z (1 - z))) / (2 (1 - z)))` of the
Kirshner–Samorodnitsky tail exponent [KirshnerSamorodnitsky2021, §2.1.1] [Saglam2027, Appendix A],
in nats. -/
@[expose] noncomputable def ksTailIntegrand (ρ z : ℝ) : ℝ :=
  log ((1 - 2 * ρ + √((1 - 2 * ρ) ^ 2 - 4 * z * (1 - z))) / (2 * (1 - z)))

/-- The Kirshner–Samorodnitsky tail exponent `T(ρ, y) = h(ρ) + ∫_0^y ksTailIntegrand ρ z dz`
on `0 ≤ y ≤ 1 / 2 - √(ρ (1 - ρ))` [KirshnerSamorodnitsky2021, §2.1.2] [Saglam2027, Appendix A],
in nats. -/
@[expose] noncomputable def ksTailExponent (ρ y : ℝ) : ℝ :=
  binEntropy ρ + ∫ z in (0 : ℝ)..y, ksTailIntegrand ρ z

/-- The full Kirshner–Samorodnitsky tail exponent `τ(ρ, y)` on `0 ≤ ρ, y ≤ 1 / 2`, in nats
[KirshnerSamorodnitsky2021, §2.1.2]: equal to `ksTailExponent ρ y` for `y ≤ 1 / 2 - √(ρ (1 - ρ))`
and to `(log 2 + h(ρ) - h(y)) / 2` otherwise. -/
@[expose] noncomputable def ksTau (ρ y : ℝ) : ℝ :=
  if y ≤ 1 / 2 - √(ρ * (1 - ρ)) then ksTailExponent ρ y
  else (log 2 + binEntropy ρ - binEntropy y) / 2

/-- `ksParam p t` lies in `(0, 1 / 2)` for `p ≥ 2` and `t ∈ (0, 1)`. -/
theorem ksParam_mem_Ioo {p t : ℝ} (hp : 2 ≤ p) (ht0 : 0 < t) (ht1 : t < 1) :
    ksParam p t ∈ Set.Ioo 0 (1 / 2) := by
  have h1p : 0 < 1 + t := by linarith
  have h1m : 0 < 1 - t := by linarith
  have hden : 0 < (1 + t) ^ p + (1 - t) ^ p := by positivity
  have hlt : (1 - t) ^ (p - 1) < (1 + t) ^ (p - 1) :=
    rpow_lt_rpow h1m.le (by linarith) (by linarith)
  constructor
  · exact div_pos (mul_pos ht0 (sub_pos.2 hlt)) hden
  · rw [ksParam, div_lt_div_iff₀ hden two_pos, one_mul]
    have hp1 : (1 + t) ^ p = (1 + t) * (1 + t) ^ (p - 1) := by
      rw [← rpow_one_add' h1p.le (by linarith : 1 + (p - 1) ≠ 0)]; ring_nf
    have hm1 : (1 - t) ^ p = (1 - t) * (1 - t) ^ (p - 1) := by
      rw [← rpow_one_add' h1m.le (by linarith : 1 + (p - 1) ≠ 0)]; ring_nf
    have hpos : 0 < (1 - t) * (1 + t) ^ (p - 1) + (1 + t) * (1 - t) ^ (p - 1) := by positivity
    nlinarith [hp1, hm1]

/-- Complement identity `1 - ksParam p t = ((1 + t) ^ (p - 1) + (1 - t) ^ (p - 1)) /
((1 + t) ^ p + (1 - t) ^ p)` for `t ∈ (0, 1)`. -/
private theorem one_sub_ksParam {p t : ℝ} (hp : 2 ≤ p) (ht0 : 0 < t) (ht1 : t < 1) :
    1 - ksParam p t = ((1 + t) ^ (p - 1) + (1 - t) ^ (p - 1)) / ((1 + t) ^ p + (1 - t) ^ p) := by
  have h1p : 0 < 1 + t := by linarith
  have h1m : 0 < 1 - t := by linarith
  have hden : (1 + t) ^ p + (1 - t) ^ p ≠ 0 := by positivity
  have hp1 : (1 + t) ^ p = (1 + t) * (1 + t) ^ (p - 1) := by
    rw [← rpow_one_add' h1p.le (by linarith : 1 + (p - 1) ≠ 0)]; ring_nf
  have hm1 : (1 - t) ^ p = (1 - t) * (1 - t) ^ (p - 1) := by
    rw [← rpow_one_add' h1m.le (by linarith : 1 + (p - 1) ≠ 0)]; ring_nf
  rw [ksParam, one_sub_div hden]
  congr 1
  linarith [hp1, hm1]

/-- Monotonicity of Fourier degree weights: `1 - ksParam p t ≤ ksParam p t / t ^ 2` for `p ≥ 2`
and `t ∈ (0, 1)`, equivalent to `(1 - t) ^ (p - 2) ≤ (1 + t) ^ (p - 2)`. -/
private theorem one_sub_ksParam_le_ksParam_div_sq {p t : ℝ} (hp : 2 ≤ p) (ht0 : 0 < t)
    (ht1 : t < 1) : 1 - ksParam p t ≤ ksParam p t / t ^ 2 := by
  have h1p : 0 < 1 + t := by linarith
  have h1m : 0 < 1 - t := by linarith
  have hden : 0 < (1 + t) ^ p + (1 - t) ^ p := by positivity
  rw [one_sub_ksParam hp ht0 ht1, ksParam, div_div, div_le_div_iff₀ hden (by positivity)]
  have hpow : (1 - t) ^ (p - 2) ≤ (1 + t) ^ (p - 2) :=
    rpow_le_rpow h1m.le (by linarith) (by linarith)
  have hp1 : (1 + t) ^ (p - 1) = (1 + t) * (1 + t) ^ (p - 2) := by
    rw [← rpow_one_add' h1p.le (by linarith : 1 + (p - 2) ≠ 0)]; ring_nf
  have hm1 : (1 - t) ^ (p - 1) = (1 - t) * (1 - t) ^ (p - 2) := by
    rw [← rpow_one_add' h1m.le (by linarith : 1 + (p - 2) ≠ 0)]; ring_nf
  have hdiff : t * ((1 + t) ^ (p - 1) + (1 - t) ^ (p - 1)) ≤
      (1 + t) ^ (p - 1) - (1 - t) ^ (p - 1) := by
    rw [hp1, hm1]
    nlinarith [mul_pos h1p h1m]
  have hmul := mul_le_mul_of_nonneg_right hdiff (mul_nonneg ht0.le hden.le)
  linarith [hmul]

/-- For `p ≥ 2`, `ksParam p` is strictly increasing on `(0, 1)`
[KirshnerSamorodnitsky2021, Lemma 2.5]. -/
theorem strictMonoOn_ksParam {p : ℝ} (hp : 2 ≤ p) : StrictMonoOn (ksParam p) (Set.Ioo 0 1) := by
  -- Write `1 - 2 * ksParam p t = g ((1 - t) / (1 + t))`, `g r = (r + r ^ (p - 1)) / (1 + r ^ p)`.
  let g : ℝ → ℝ := fun r => (r + r ^ (p - 1)) / (1 + r ^ p)
  have hg : StrictMonoOn g (Set.Ioo 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) ?_ ?_
    · refine ContinuousOn.div ?_ ?_ fun r hr => by
        have := rpow_nonneg hr.1.le p
        positivity
      · exact continuousOn_id.add
          (ContinuousOn.rpow_const continuousOn_id fun _ _ => Or.inr (by linarith))
      · exact continuousOn_const.add
          (ContinuousOn.rpow_const continuousOn_id fun _ _ => Or.inr (by linarith))
    · intro r hr
      rw [interior_Ioo] at hr
      have hr0 : 0 < r := hr.1
      have hr1 : r < 1 := hr.2
      have hden : 0 < 1 + r ^ p := by positivity
      have hd1 : HasDerivAt (fun x : ℝ => x + x ^ (p - 1)) (1 + (p - 1) * r ^ (p - 2)) r := by
        refine ((hasDerivAt_id r).add
          (hasDerivAt_rpow_const (p := p - 1) (Or.inl hr0.ne'))).congr_deriv ?_
        rw [show p - 1 - 1 = p - 2 by ring]
      have hd2 : HasDerivAt (fun x : ℝ => 1 + x ^ p) (p * r ^ (p - 1)) r := by
        simpa using (hasDerivAt_rpow_const (p := p) (Or.inl hr0.ne')).const_add (1 : ℝ)
      have hdg : HasDerivAt g
          (((1 + (p - 1) * r ^ (p - 2)) * (1 + r ^ p) -
            (r + r ^ (p - 1)) * (p * r ^ (p - 1))) / (1 + r ^ p) ^ 2) r :=
        hd1.div hd2 hden.ne'
      rw [hdg.deriv]
      refine div_pos ?_ (sq_pos_of_pos hden)
      have hrp : r ^ (p - 2) * r ^ p = r ^ (2 * p - 2) := by
        rw [← rpow_add hr0]
        congr 1
        ring
      have hrr : r * r ^ (p - 1) = r ^ p := by
        rw [← rpow_one_add' hr0.le (by linarith : 1 + (p - 1) ≠ 0)]
        ring_nf
      have hr2 : r ^ (p - 1) * r ^ (p - 1) = r ^ (2 * p - 2) := by
        rw [← rpow_add hr0]
        congr 1
        ring
      have hr2' : r ^ (p - 2) * r ^ 2 = r ^ p := by
        rw [← rpow_natCast r 2, ← rpow_add hr0]
        congr 1
        ring
      have hnum : (1 + (p - 1) * r ^ (p - 2)) * (1 + r ^ p) -
          (r + r ^ (p - 1)) * (p * r ^ (p - 1)) =
          (1 - r ^ (2 * p - 2)) + (p - 1) * r ^ (p - 2) * (1 - r ^ 2) := by
        linear_combination (p - 1) * hrp - p * hrr - p * hr2 + (p - 1) * hr2'
      rw [hnum]
      have h1 : 0 < 1 - r ^ (2 * p - 2) := sub_pos.2 (rpow_lt_one hr0.le hr1 (by linarith))
      have h2 : 0 < 1 - r ^ 2 := by nlinarith
      have hp1 : 0 < p - 1 := by linarith
      positivity
  have hrel : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 1 - 2 * ksParam p t = g ((1 - t) / (1 + t)) := by
    intro t ht
    have h1p : 0 < 1 + t := by linarith [ht.1]
    have h1m : 0 < 1 - t := by linarith [ht.2]
    set r := (1 - t) / (1 + t) with hr
    have hr0 : 0 < r := div_pos h1m h1p
    have h1mr : 1 - t = r * (1 + t) := by rw [hr, div_mul_cancel₀ _ h1p.ne']
    have h2t : 2 * t = (1 + t) * (1 - r) := by linarith [h1mr]
    have hp1 : (1 + t) ^ p = (1 + t) * (1 + t) ^ (p - 1) := by
      rw [← rpow_one_add' h1p.le (by linarith : 1 + (p - 1) ≠ 0)]
      ring_nf
    have hrr : r ^ p = r * r ^ (p - 1) := by
      rw [← rpow_one_add' hr0.le (by linarith : 1 + (p - 1) ≠ 0)]
      ring_nf
    have hmp : (1 - t) ^ p = r ^ p * (1 + t) ^ p := by
      rw [h1mr, mul_rpow hr0.le h1p.le]
    have hmp1 : (1 - t) ^ (p - 1) = r ^ (p - 1) * (1 + t) ^ (p - 1) := by
      rw [h1mr, mul_rpow hr0.le h1p.le]
    have hden1 : (1 + t) ^ p + (1 - t) ^ p ≠ 0 := by positivity
    have hden2 : 1 + r ^ p ≠ 0 := by positivity
    dsimp only [g]
    rw [ksParam]
    field_simp [hden1, hden2]
    rw [hmp, hmp1, hp1, h2t, hrr]
    ring
  intro t₁ ht₁ t₂ ht₂ hlt
  have hr₁ : (1 - t₁) / (1 + t₁) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by linarith [ht₁.2]) (by linarith [ht₁.1]),
     (div_lt_one (by linarith [ht₁.1])).2 (by linarith [ht₁.1])⟩
  have hr₂ : (1 - t₂) / (1 + t₂) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by linarith [ht₂.2]) (by linarith [ht₂.1]),
     (div_lt_one (by linarith [ht₂.1])).2 (by linarith [ht₂.1])⟩
  have hrlt : (1 - t₂) / (1 + t₂) < (1 - t₁) / (1 + t₁) := by
    rw [div_lt_div_iff₀ (by linarith [ht₂.1]) (by linarith [ht₁.1])]
    nlinarith
  have hglt := hg hr₂ hr₁ hrlt
  rw [← hrel t₁ ht₁, ← hrel t₂ ht₂] at hglt
  linarith

/-- For `p ≥ 2` and `0 < ρ < 1 / 2`, `ksMomentExp p ρ` achieves its global minimum on `(0, 1)` at
any `t ∈ (0, 1)` solving `ksParam p t = ρ`, so `ksPsi p ρ = ksMomentExp p ρ t`. -/
theorem ksPsi_eq_ksMomentExp {p ρ t₀ : ℝ} (hp : 2 ≤ p) (ht₀ : t₀ ∈ Set.Ioo 0 1)
    (hparam : ksParam p t₀ = ρ) : ksPsi p ρ = ksMomentExp p ρ t₀ := by
  have hp0 : 0 < p := by linarith
  have hd : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (ksMomentExp p ρ) (p / t * (ksParam p t - ρ)) t := by
    intro t ht
    have h1p : 0 < 1 + t := by linarith [ht.1]
    have h1m : 0 < 1 - t := by linarith [ht.2]
    have hsum : 0 < ((1 + t) ^ p + (1 - t) ^ p) / 2 := by positivity
    have h1 := ((hasDerivAt_one_add_rpow p (by linarith [ht.1] : -1 < t)).add
      (hasDerivAt_one_sub_rpow p ht.2)).div_const 2
    have hlog := h1.log hsum.ne'
    have h2 := ((hasDerivAt_log ht.1.ne').const_mul (p * ρ))
    refine ((hlog.sub (hasDerivAt_const t (p / 2 * binEntropy ρ))).sub h2).congr_deriv ?_
    dsimp only [Pi.add_apply]
    rw [ksParam]
    have htne : t ≠ 0 := ht.1.ne'
    have hden : (1 + t) ^ p + (1 - t) ^ p ≠ 0 := by positivity
    field_simp [htne, hden]
    ring
  have hmin : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ksMomentExp p ρ t₀ ≤ ksMomentExp p ρ t := by
    intro t ht
    rcases le_total t t₀ with hle | hle
    · have hanti : AntitoneOn (ksMomentExp p ρ) (Set.Icc t t₀) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc t t₀) ?_ ?_ ?_
        · exact fun x hx =>
            (hd x ⟨ht.1.trans_le hx.1, hx.2.trans_lt ht₀.2⟩).continuousAt.continuousWithinAt
        · exact fun x hx =>
            (hd x ⟨ht.1.trans_le (interior_subset hx).1,
              (interior_subset hx).2.trans_lt ht₀.2⟩).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hxIoo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1.trans hx.1, hx.2.trans ht₀.2⟩
          rw [(hd x hxIoo).deriv]
          have hlt := strictMonoOn_ksParam hp hxIoo ht₀ hx.2
          rw [hparam] at hlt
          exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hp0.le hxIoo.1.le) (by linarith)
      exact hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
    · have hmono : MonotoneOn (ksMomentExp p ρ) (Set.Icc t₀ t) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc t₀ t) ?_ ?_ ?_
        · exact fun x hx =>
            (hd x ⟨ht₀.1.trans_le hx.1, hx.2.trans_lt ht.2⟩).continuousAt.continuousWithinAt
        · exact fun x hx =>
            (hd x ⟨ht₀.1.trans_le (interior_subset hx).1,
              (interior_subset hx).2.trans_lt ht.2⟩).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hxIoo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht₀.1.trans hx.1, hx.2.trans ht.2⟩
          rw [(hd x hxIoo).deriv]
          have hlt := strictMonoOn_ksParam hp ht₀ hxIoo hx.1
          rw [hparam] at hlt
          exact mul_nonneg (div_nonneg hp0.le hxIoo.1.le) (by linarith)
      exact hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
  refine le_antisymm ?_ ?_
  · exact csInf_le ⟨ksMomentExp p ρ t₀, by rintro _ ⟨t, ht, rfl⟩; exact hmin t ht⟩ ⟨t₀, ht₀, rfl⟩
  · exact le_csInf ⟨ksMomentExp p ρ t₀, t₀, ht₀, rfl⟩ (by rintro _ ⟨t, ht, rfl⟩; exact hmin t ht)

/-- For `p = 3` and `0 < ρ < 1 / 2`, the closed-form parameter `t = √(ρ / (2 - 3 ρ))` lies in
`(0, 1)`, solves `ksParam 3 t = ρ`, and identifies `ksPsi 3 ρ = h(ρ) / 2 - ksGamma ρ`
[Saglam2027, Appendix A]. -/
theorem ksPsi_three_eq {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 2) :
    ksPsi 3 ρ = binEntropy ρ / 2 - ksGamma ρ := by
  have h23 : 0 < 2 - 3 * ρ := by linarith
  have h1ρ : 0 < 1 - ρ := by linarith
  set t := √(ρ / (2 - 3 * ρ)) with htdef
  have ht2 : t ^ 2 = ρ / (2 - 3 * ρ) := sq_sqrt (by positivity)
  have ht0 : 0 < t := sqrt_pos.2 (by positivity)
  have ht1 : t < 1 := by
    rw [htdef, sqrt_lt' one_pos, one_pow, div_lt_one h23]
    linarith
  have hparam : ksParam 3 t = ρ := by
    have hp3 : (1 + t) ^ (3 : ℝ) = (1 + t) ^ (3 : ℕ) := rpow_natCast _ 3
    have hm3 : (1 - t) ^ (3 : ℝ) = (1 - t) ^ (3 : ℕ) := rpow_natCast _ 3
    have hp2 : (1 + t) ^ ((3 : ℝ) - 1) = (1 + t) ^ (2 : ℕ) := by
      rw [show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, rpow_natCast]
    have hm2 : (1 - t) ^ ((3 : ℝ) - 1) = (1 - t) ^ (2 : ℕ) := by
      rw [show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, rpow_natCast]
    rw [ksParam, hp3, hm3, hp2, hm2]
    have hnum : t * ((1 + t) ^ 2 - (1 - t) ^ 2) = 4 * t ^ 2 := by ring
    have hden : (1 + t) ^ 3 + (1 - t) ^ 3 = 2 * (1 + 3 * t ^ 2) := by ring
    have hden' : 2 * (1 + 3 * (ρ / (2 - 3 * ρ))) = 4 / (2 - 3 * ρ) := by
      field_simp [h23.ne']
      ring
    rw [hnum, hden, ht2, hden']
    field_simp [h23.ne']
    exact div_self (by linarith)
  rw [ksPsi_eq_ksMomentExp (by norm_num) ⟨ht0, ht1⟩ hparam, ksMomentExp]
  have hp3 : (1 + t) ^ (3 : ℝ) = (1 + t) ^ (3 : ℕ) := rpow_natCast _ 3
  have hm3 : (1 - t) ^ (3 : ℝ) = (1 - t) ^ (3 : ℕ) := rpow_natCast _ 3
  have havg : ((1 + t) ^ (3 : ℝ) + (1 - t) ^ (3 : ℝ)) / 2 = 2 / (2 - 3 * ρ) := by
    rw [hp3, hm3]
    have : ((1 + t) ^ 3 + (1 - t) ^ 3) / 2 = 1 + 3 * t ^ 2 := by ring
    rw [this, ht2]
    field_simp [h23.ne']
    ring
  rw [havg, htdef, log_sqrt (by positivity), log_div two_ne_zero h23.ne',
    log_div hρ0.ne' h23.ne', binEntropy_eq, ksGamma]
  ring

end Exponents

/-! ### Two-point concavity inequality -/

section TwoPoint

/-- For `λ ≥ 1` and `θ ≥ 0`, `λ sinh θ ≤ sinh (λ θ)`. -/
private theorem mul_sinh_le_sinh_mul {lam θ : ℝ} (hlam : 1 ≤ lam) (hθ : 0 ≤ θ) :
    lam * sinh θ ≤ sinh (lam * θ) := by
  let f : ℝ → ℝ := fun x => sinh (lam * x) - lam * sinh x
  have hf : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact ((continuous_sinh.comp (continuous_const.mul continuous_id)).sub
        (continuous_const.mul continuous_sinh)).continuousOn
    · intro x _
      exact (((hasDerivAt_id x).const_mul lam).sinh.sub
        ((hasDerivAt_sinh x).const_mul lam)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx0 : 0 ≤ x := (interior_subset hx)
      have hd : HasDerivAt f (lam * (cosh (lam * x) - cosh x)) x := by
        refine (((hasDerivAt_id x).const_mul lam).sinh.sub
          ((hasDerivAt_sinh x).const_mul lam)).congr_deriv ?_
        simp only [id_eq]
        ring
      rw [hd.deriv]
      refine mul_nonneg (by linarith) (sub_nonneg.2 ?_)
      have hle : x ≤ lam * x := by nlinarith
      exact (cosh_le_cosh.2 (by rw [abs_of_nonneg hx0, abs_of_nonneg (by linarith)]; exact hle))
  have h0 := hf (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hθ hθ
  simp only [f, mul_zero, sinh_zero, sub_self] at h0
  linarith

/-- Core algebraic inequality behind concavity of `v ↦ (((1 + √v)^p + |1 - √v|^p)/2)^(2/p)`:
for `p ≥ 2` and `0 < r < 1`, `(p - 2) (1 - r ^ 2) r ^ (p - 2) ≤ (1 + r ^ p) (1 - r ^ (p - 2))`. -/
private theorem sub_two_mul_rpow_le {p r : ℝ} (hp : 2 ≤ p) (hr0 : 0 < r) (hr1 : r < 1) :
    (p - 2) * (1 - r ^ 2) * r ^ (p - 2) ≤ (1 + r ^ p) * (1 - r ^ (p - 2)) := by
  set θ := -log r with hθdef
  have hθ : 0 < θ := neg_pos.2 (log_neg hr0 hr1)
  have hr : r = exp (-θ) := by rw [hθdef, neg_neg, exp_log hr0]
  have hsinh := mul_sinh_le_sinh_mul (lam := p - 1) (by linarith) hθ.le
  rw [sinh_eq, sinh_eq] at hsinh
  have h1 : r ^ (p - 2) = exp (-(p - 2) * θ) := by
    rw [hr, ← exp_mul]
    congr 1
    ring
  have h2 : r ^ p = exp (-p * θ) := by
    rw [hr, ← exp_mul]
    congr 1
    ring
  have h3 : r ^ 2 = exp (-2 * θ) := by
    rw [hr, ← exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hscale : 0 < exp (-(p - 1) * θ) := exp_pos _
  -- Multiply `2 * (sinh ((p - 1) θ) - (p - 1) sinh θ) ≥ 0` by `exp (-(p - 1) θ)`
  have hkey : 0 ≤ exp (-(p - 1) * θ) *
      ((exp ((p - 1) * θ) - exp (-((p - 1) * θ))) - (p - 1) * (exp θ - exp (-θ))) :=
    mul_nonneg hscale.le (by linarith)
  have hexpand : exp (-(p - 1) * θ) *
      ((exp ((p - 1) * θ) - exp (-((p - 1) * θ))) - (p - 1) * (exp θ - exp (-θ))) =
      (1 + r ^ p) * (1 - r ^ (p - 2)) - (p - 2) * (1 - r ^ 2) * r ^ (p - 2) := by
    rw [h1, h2, h3]
    have e1 : exp (-(p - 1) * θ) * exp ((p - 1) * θ) = 1 := by
      rw [← exp_add, show -(p - 1) * θ + (p - 1) * θ = 0 by ring, exp_zero]
    have e2 : exp (-(p - 1) * θ) * exp (-((p - 1) * θ)) = exp (-p * θ) * exp (-(p - 2) * θ) := by
      rw [← exp_add, ← exp_add]
      congr 1
      ring
    have e3 : exp (-(p - 1) * θ) * exp θ = exp (-(p - 2) * θ) := by
      rw [← exp_add]
      congr 1
      ring
    have e4 : exp (-(p - 1) * θ) * exp (-θ) = exp (-p * θ) := by
      rw [← exp_add]
      congr 1
      ring
    have e5 : exp (-2 * θ) * exp (-(p - 2) * θ) = exp (-p * θ) := by
      rw [← exp_add]
      congr 1
      ring
    linear_combination e1 - e2 - (p - 1) * e3 + (p - 1) * e4 - (p - 2) * e5
  linarith

/-- Slope function `φ_p(u) = (1 / (2 u)) (((1 + u)^p + (1 - u)^p) / 2)^(2/p - 1) *
((1 + u)^(p - 1) - (1 - u)^(p - 1))`, equal to `d/dv [G_p(v)]` at `v = u ^ 2`. -/
private noncomputable def ksSlope (p u : ℝ) : ℝ :=
  (((1 + u) ^ p + (1 - u) ^ p) / 2) ^ (2 / p - 1) * ((1 + u) ^ (p - 1) - (1 - u) ^ (p - 1)) /
    (2 * u)

/-- Intercept function `K_p(u) = (1 / 2) (((1 + u)^p + (1 - u)^p) / 2)^(2/p - 1) *
((1 + u)^(p - 1) + (1 - u)^(p - 1))`, equal to `G_p(u ^ 2) - u ^ 2 * ksSlope p u`. -/
private noncomputable def ksIntercept (p u : ℝ) : ℝ :=
  (((1 + u) ^ p + (1 - u) ^ p) / 2) ^ (2 / p - 1) * ((1 + u) ^ (p - 1) + (1 - u) ^ (p - 1)) / 2

/-- Derivative of `ksSlope p` on `(0, 1)` is nonpositive, so `ksSlope p` is antitone on `(0, 1]`. -/
private theorem antitoneOn_ksSlope {p : ℝ} (hp : 2 ≤ p) : AntitoneOn (ksSlope p) (Set.Ioc 0 1) := by
  have hp0 : 0 < p := by linarith
  have hcont : ContinuousOn (ksSlope p) (Set.Ioc 0 1) := by
    refine ContinuousOn.div ?_ (continuousOn_const.mul continuousOn_id)
      (fun u hu => mul_ne_zero two_ne_zero hu.1.ne')
    refine ContinuousOn.mul ?_ ?_
    · refine ContinuousOn.rpow_const ?_ fun u hu => Or.inl ?_
      · refine ContinuousOn.div_const ?_ 2
        exact (ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id)
            fun _ _ => Or.inr (by linarith)).add
          (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
            fun _ _ => Or.inr (by linarith))
      · have h1p : 0 < 1 + u := by linarith [hu.1]
        have h1m : 0 ≤ 1 - u := by linarith [hu.2]
        have : 0 < (1 + u) ^ p := rpow_pos_of_pos h1p p
        have : 0 ≤ (1 - u) ^ p := rpow_nonneg h1m p
        linarith
    · exact (ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id)
          fun _ _ => Or.inr (by linarith)).sub
        (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
          fun _ _ => Or.inr (by linarith))
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∃ d ≤ 0, HasDerivAt (ksSlope p) d u := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have h1p : 0 < 1 + u := by linarith
    have h1m : 0 < 1 - u := by linarith [hu.2]
    set A := 1 + u
    set B := 1 - u
    set H := (A ^ p + B ^ p) / 2
    set D := A ^ (p - 1) - B ^ (p - 1)
    set S := A ^ (p - 2) + B ^ (p - 2)
    have hH : 0 < H := by positivity
    have hD : 0 < D := sub_pos.2 (rpow_lt_rpow h1m.le (by linarith) (by linarith))
    have hdH : HasDerivAt (fun x => ((1 + x) ^ p + (1 - x) ^ p) / 2) (p * D / 2) u := by
      refine (((hasDerivAt_one_add_rpow p (by linarith : -1 < u)).add
        (hasDerivAt_one_sub_rpow p hu.2)).div_const 2).congr_deriv ?_
      dsimp only [D, A, B]
      ring
    have hdHp : HasDerivAt (fun x => (((1 + x) ^ p + (1 - x) ^ p) / 2) ^ (2 / p - 1))
        ((2 / p - 1) * H ^ (2 / p - 2) * (p * D / 2)) u := by
      refine (hdH.rpow_const (p := 2 / p - 1) (Or.inl hH.ne')).congr_deriv ?_
      rw [show 2 / p - 1 - 1 = 2 / p - 2 by ring]
      dsimp only [H, A, B]
      ring
    have hdD : HasDerivAt (fun x => (1 + x) ^ (p - 1) - (1 - x) ^ (p - 1)) ((p - 1) * S) u := by
      refine ((hasDerivAt_one_add_rpow (p - 1) (by linarith : -1 < u)).sub
        (hasDerivAt_one_sub_rpow (p - 1) hu.2)).congr_deriv ?_
      rw [show p - 1 - 1 = p - 2 by ring]
      dsimp only [S, A, B]
      ring
    have hdNum := hdHp.mul hdD
    have hdDen : HasDerivAt (fun x : ℝ => 2 * x) 2 u := by
      simpa using (hasDerivAt_id u).const_mul 2
    have hfull := hdNum.div hdDen (mul_ne_zero two_ne_zero hu0.ne')
    refine ⟨_, ?_, hfull⟩
    -- Factor out positive common factors to reduce to `sub_two_mul_rpow_le`
    have hHpow : H ^ (2 / p - 1) = H ^ (2 / p - 2) * H := by
      rw [← rpow_add_one hH.ne']; congr 1; ring
    have hnum_eq :
        (((2 / p - 1) * H ^ (2 / p - 2) * (p * D / 2) * D + H ^ (2 / p - 1) * ((p - 1) * S)) *
            (2 * u) - H ^ (2 / p - 1) * D * 2) =
        H ^ (2 / p - 2) / 2 *
          ((A - B) * (2 - p) * D ^ 2 + (A - B) * (p - 1) * (A ^ p + B ^ p) * S -
            2 * (A ^ p + B ^ p) * D) := by
      rw [hHpow]
      have hAB : A - B = 2 * u := by dsimp only [A, B]; ring
      have h2H : A ^ p + B ^ p = 2 * H := by dsimp only [H]; ring
      rw [hAB, h2H]
      field_simp [hp0.ne']
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    change (((2 / p - 1) * H ^ (2 / p - 2) * (p * D / 2) * D + H ^ (2 / p - 1) * ((p - 1) * S)) *
        (2 * u) - H ^ (2 / p - 1) * D * 2) ≤ 0
    rw [hnum_eq]
    refine mul_nonpos_of_nonneg_of_nonpos (div_nonneg (rpow_nonneg hH.le _) zero_le_two) ?_
    set r := B / A with hrdef
    have hr0 : 0 < r := div_pos h1m h1p
    have hr1 : r < 1 := (div_lt_one h1p).2 (by linarith)
    have hB : B = r * A := by rw [hrdef, div_mul_cancel₀ _ h1p.ne']
    have hBp : B ^ p = r ^ p * A ^ p := by rw [hB, mul_rpow hr0.le h1p.le]
    have hBp1 : B ^ (p - 1) = r ^ (p - 1) * A ^ (p - 1) := by rw [hB, mul_rpow hr0.le h1p.le]
    have hBp2 : B ^ (p - 2) = r ^ (p - 2) * A ^ (p - 2) := by rw [hB, mul_rpow hr0.le h1p.le]
    have hAp : A ^ p = A * A ^ (p - 1) := by
      rw [← rpow_one_add' h1p.le (by linarith : 1 + (p - 1) ≠ 0)]; ring_nf
    have hAp1 : A ^ (p - 1) = A * A ^ (p - 2) := by
      rw [← rpow_one_add' h1p.le (by linarith : 1 + (p - 2) ≠ 0)]; ring_nf
    have hrp : r ^ p = r * r ^ (p - 1) := by
      rw [← rpow_one_add' hr0.le (by linarith : 1 + (p - 1) ≠ 0)]; ring_nf
    have hrp1 : r ^ (p - 1) = r * r ^ (p - 2) := by
      rw [← rpow_one_add' hr0.le (by linarith : 1 + (p - 2) ≠ 0)]; ring_nf
    have hscale_eq :
        (A - B) * (2 - p) * D ^ 2 + (A - B) * (p - 1) * (A ^ p + B ^ p) * S -
          2 * (A ^ p + B ^ p) * D =
        A ^ (2 * p - 1) * (1 + r) *
          ((p - 2) * (1 - r ^ 2) * r ^ (p - 2) - (1 + r ^ p) * (1 - r ^ (p - 2))) := by
      have hA2p : A ^ (2 * p - 1) = A ^ 3 * (A ^ (p - 2)) ^ 2 := by
        rw [← rpow_natCast A 3, ← rpow_natCast (A ^ (p - 2)) 2, ← rpow_mul h1p.le, ← rpow_add h1p]
        congr 1; ring
      dsimp only [D, S]
      rw [hBp, hBp1, hBp2, hB, hAp, hAp1, hA2p]
      have hfactor :
          (A - r * A) * (2 - p) * (A * A ^ (p - 2) - r ^ (p - 1) * (A * A ^ (p - 2))) ^ 2 +
            (A - r * A) * (p - 1) *
              (A * (A * A ^ (p - 2)) + r ^ p * (A * (A * A ^ (p - 2)))) *
              (A ^ (p - 2) + r ^ (p - 2) * A ^ (p - 2)) -
            2 * (A * (A * A ^ (p - 2)) + r ^ p * (A * (A * A ^ (p - 2)))) *
              (A * A ^ (p - 2) - r ^ (p - 1) * (A * A ^ (p - 2))) =
          A ^ 3 * (A ^ (p - 2)) ^ 2 *
            ((1 - r) * (2 - p) * (1 - r ^ (p - 1)) ^ 2 +
              (1 - r) * (p - 1) * (1 + r ^ p) * (1 + r ^ (p - 2)) -
              2 * (1 + r ^ p) * (1 - r ^ (p - 1))) := by ring
      rw [hfactor, mul_assoc (A ^ 3 * (A ^ (p - 2)) ^ 2)]
      congr 1
      rw [hrp, hrp1]
      ring
    rw [hscale_eq]
    have hcore := sub_two_mul_rpow_le hp hr0 hr1
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (rpow_nonneg h1p.le _) (by linarith))
      (sub_nonpos.2 hcore)
  refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1) hcont ?_ ?_
  · intro u hu
    rw [interior_Ioc] at hu
    obtain ⟨_, _, hd⟩ := hderiv u hu
    exact hd.differentiableAt.differentiableWithinAt
  · intro u hu
    rw [interior_Ioc] at hu
    obtain ⟨d, hd0, hd⟩ := hderiv u hu
    rwa [hd.deriv]

/-- The intercept `ksIntercept p` is increasing on `[0, 1]`, because
`ksIntercept p u = G_p(u ^ 2) - u ^ 2 * ksSlope p u` has derivative
`-u ^ 2 * (ksSlope p)' u ≥ 0`. -/
private theorem monotoneOn_ksIntercept {p : ℝ} (hp : 2 ≤ p) :
    MonotoneOn (ksIntercept p) (Set.Icc 0 1) := by
  have hanti := antitoneOn_ksSlope hp
  have hcont : ContinuousOn (ksIntercept p) (Set.Icc 0 1) := by
    refine ContinuousOn.div_const (ContinuousOn.mul ?_ ?_) 2
    · refine ContinuousOn.rpow_const ?_ fun u hu => Or.inl ?_
      · refine ContinuousOn.div_const ?_ 2
        exact (ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id)
            fun _ _ => Or.inr (by linarith)).add
          (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
            fun _ _ => Or.inr (by linarith))
      · have h1p : 0 < 1 + u := by linarith [hu.1]
        have h1m : 0 ≤ 1 - u := by linarith [hu.2]
        have : 0 < (1 + u) ^ p := rpow_pos_of_pos h1p p
        have : 0 ≤ (1 - u) ^ p := rpow_nonneg h1m p
        linarith
    · exact (ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id)
          fun _ _ => Or.inr (by linarith)).add
        (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
          fun _ _ => Or.inr (by linarith))
  -- Identify `ksIntercept p u = G(u) - u ^ 2 * ksSlope p u` on `(0, 1)`
  have hrel : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      ksIntercept p u = (((1 + u) ^ p + (1 - u) ^ p) / 2) ^ (2 / p) - u ^ 2 * ksSlope p u := by
    intro u hu
    have h1p : 0 < 1 + u := by linarith [hu.1]
    have h1m : 0 < 1 - u := by linarith [hu.2]
    have hH : 0 < ((1 + u) ^ p + (1 - u) ^ p) / 2 := by positivity
    have hHpow : (((1 + u) ^ p + (1 - u) ^ p) / 2) ^ (2 / p) =
        (((1 + u) ^ p + (1 - u) ^ p) / 2) ^ (2 / p - 1) * (((1 + u) ^ p + (1 - u) ^ p) / 2) := by
      rw [← rpow_add_one hH.ne']; congr 1; ring
    have hp1 : (1 + u) ^ p = (1 + u) * (1 + u) ^ (p - 1) := by
      rw [← rpow_one_add' h1p.le (by linarith : 1 + (p - 1) ≠ 0)]; ring_nf
    have hm1 : (1 - u) ^ p = (1 - u) * (1 - u) ^ (p - 1) := by
      rw [← rpow_one_add' h1m.le (by linarith : 1 + (p - 1) ≠ 0)]; ring_nf
    rw [ksIntercept, ksSlope, hHpow, hp1, hm1]
    field_simp [hu.1.ne']
    ring
  have hGderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun x => (((1 + x) ^ p + (1 - x) ^ p) / 2) ^ (2 / p))
        (2 * u * ksSlope p u) u := by
    intro u hu
    have hH : 0 < ((1 + u) ^ p + (1 - u) ^ p) / 2 := by
      have : 0 < 1 + u := by linarith [hu.1]
      have : 0 < 1 - u := by linarith [hu.2]
      positivity
    have hdH : HasDerivAt (fun x => ((1 + x) ^ p + (1 - x) ^ p) / 2)
        (p * ((1 + u) ^ (p - 1) - (1 - u) ^ (p - 1)) / 2) u := by
      refine (((hasDerivAt_one_add_rpow p (by linarith [hu.1] : -1 < u)).add
        (hasDerivAt_one_sub_rpow p hu.2)).div_const 2).congr_deriv ?_
      ring
    refine (hdH.rpow_const (p := 2 / p) (Or.inl hH.ne')).congr_deriv ?_
    rw [ksSlope]
    have hp0 : p ≠ 0 := by linarith
    field_simp [hp0, hu.1.ne']
  have hKdiff : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ (ksSlope p) u := by
    intro u hu
    have h1p : 0 < 1 + u := by linarith [hu.1]
    have h1m : 0 < 1 - u := by linarith [hu.2]
    have hH : 0 < ((1 + u) ^ p + (1 - u) ^ p) / 2 := by positivity
    have hdH := (((hasDerivAt_one_add_rpow p (by linarith : -1 < u)).add
      (hasDerivAt_one_sub_rpow p hu.2)).div_const 2).rpow_const (p := 2 / p - 1) (Or.inl hH.ne')
    have hdD := (hasDerivAt_one_add_rpow (p - 1) (by linarith : -1 < u)).sub
      (hasDerivAt_one_sub_rpow (p - 1) hu.2)
    exact ((hdH.mul hdD).div ((hasDerivAt_id u).const_mul 2)
      (mul_ne_zero two_ne_zero hu.1.ne')).differentiableAt
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont ?_ ?_
  · intro u hu
    rw [interior_Icc] at hu
    have heq : ksIntercept p =ᶠ[nhds u]
        fun x => (((1 + x) ^ p + (1 - x) ^ p) / 2) ^ (2 / p) - x ^ 2 * ksSlope p x :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hu) hrel
    have hsub :=
      (hGderiv u hu).sub ((hasDerivAt_pow 2 u).mul (hKdiff u hu).hasDerivAt)
    exact (hsub.congr_of_eventuallyEq heq).differentiableAt.differentiableWithinAt
  · intro u hu
    rw [interior_Icc] at hu
    have heq : ksIntercept p =ᶠ[nhds u]
        fun x => (((1 + x) ^ p + (1 - x) ^ p) / 2) ^ (2 / p) - x ^ 2 * ksSlope p x :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hu) hrel
    have hd : HasDerivAt (ksIntercept p) (-(u ^ 2 * deriv (ksSlope p) u)) u := by
      have hsub :=
        ((hGderiv u hu).sub ((hasDerivAt_pow 2 u).mul (hKdiff u hu).hasDerivAt))
      refine (hsub.congr_of_eventuallyEq heq).congr_deriv ?_
      simp only [Nat.cast_ofNat]
      ring
    rw [hd.deriv]
    have hnonpos : deriv (ksSlope p) u ≤ 0 := by
      have hwithin : derivWithin (ksSlope p) (Set.Ioc 0 1) u ≤ 0 :=
        hanti.derivWithin_nonpos
      rwa [derivWithin_of_mem_nhds
        (mem_nhds_iff.2 ⟨Set.Ioo 0 1, Set.Ioo_subset_Ioc_self, isOpen_Ioo, hu⟩)]
        at hwithin
    nlinarith [sq_nonneg u]

/-- **Two-point tangent inequality**: for `p ≥ 2`, `t ∈ (0, 1)`, and all `a, b : ℝ`,
`((|a + b| ^ p + |a - b| ^ p) / 2) ^ (2 / p) ≤ h_p(t) ^ (2 / p) ((1 - x) a ^ 2 + (x / t ^ 2) b ^ 2)`
where `h_p(t) = ((1 + t) ^ p + (1 - t) ^ p) / 2` and `x = ksParam p t`. -/
theorem two_point_tangent_le {p t : ℝ} (hp : 2 ≤ p) (ht0 : 0 < t) (ht1 : t < 1)
    (a b : ℝ) :
    ((|a + b| ^ p + |a - b| ^ p) / 2) ^ (2 / p) ≤
      (((1 + t) ^ p + (1 - t) ^ p) / 2) ^ (2 / p) *
        ((1 - ksParam p t) * a ^ 2 + (ksParam p t / t ^ 2) * b ^ 2) := by
  have hp0 : 0 < p := by linarith
  have h1pt : 0 < 1 + t := by linarith
  have h1mt : 0 < 1 - t := by linarith
  have hHt : 0 < ((1 + t) ^ p + (1 - t) ^ p) / 2 := by positivity
  have hHpow : (((1 + t) ^ p + (1 - t) ^ p) / 2) ^ (2 / p) =
      (((1 + t) ^ p + (1 - t) ^ p) / 2) ^ (2 / p - 1) * (((1 + t) ^ p + (1 - t) ^ p) / 2) := by
    rw [← rpow_add_one hHt.ne', show 2 / p - 1 + 1 = 2 / p by ring]
  have hden : (1 + t) ^ p + (1 - t) ^ p ≠ 0 := by positivity
  have hc0 : (((1 + t) ^ p + (1 - t) ^ p) / 2) ^ (2 / p) * (1 - ksParam p t) =
      ksIntercept p t := by
    rw [one_sub_ksParam hp ht0 ht1, ksIntercept, hHpow]
    field_simp [hden]
  have hc1 : (((1 + t) ^ p + (1 - t) ^ p) / 2) ^ (2 / p) * (ksParam p t / t ^ 2) =
      ksSlope p t := by
    rw [ksParam, ksSlope, hHpow]
    field_simp [hden, ht0.ne']
  rw [show (((1 + t) ^ p + (1 - t) ^ p) / 2) ^ (2 / p) *
      ((1 - ksParam p t) * a ^ 2 + (ksParam p t / t ^ 2) * b ^ 2) =
      ksIntercept p t * a ^ 2 + ksSlope p t * b ^ 2 by rw [← hc0, ← hc1]; ring]
  have hK1_eq : ksIntercept p 1 = ksSlope p 1 := by
    rw [ksIntercept, ksSlope]
    norm_num [zero_rpow (show p - 1 ≠ 0 by linarith)]
  have hK_le_c1 : ∀ w ∈ Set.Icc (0 : ℝ) 1, ksIntercept p w ≤ ksSlope p t := fun w hw =>
    (monotoneOn_ksIntercept hp hw ⟨zero_le_one, le_rfl⟩ hw.2).trans <|
      hK1_eq.trans_le (antitoneOn_ksSlope hp ⟨ht0, ht1.le⟩ ⟨zero_lt_one, le_rfl⟩ ht1.le)
  have h1_le_c1 : 1 ≤ ksSlope p t := by
    simpa [ksIntercept] using hK_le_c1 0 ⟨le_rfl, zero_le_one⟩
  by_cases ha : a = 0
  · subst ha
    simp only [zero_add, zero_sub, abs_neg, sq, mul_zero, zero_add]
    rw [show (|b| ^ p + |b| ^ p) / 2 = |b| ^ p by ring, ← rpow_mul (abs_nonneg b),
      mul_div_cancel₀ 2 hp0.ne', rpow_two, sq_abs]
    nlinarith [sq_nonneg b]
  have ha0 : 0 < |a| := abs_pos.2 ha
  set u := |b| / |a| with hudef
  have hu0 : 0 ≤ u := div_nonneg (abs_nonneg b) ha0.le
  have hab_eq : |a + b| ^ p + |a - b| ^ p = |a| ^ p * ((1 + u) ^ p + |1 - u| ^ p) := by
    have hmul : (|a| + |b|) ^ p + |(|a| - |b|)| ^ p =
        |a| ^ p * ((1 + u) ^ p + |1 - u| ^ p) := by
      have h1 : |a| + |b| = |a| * (1 + u) := by
        rw [hudef]
        field_simp [ha0.ne']
      have h2 : |(|a| - |b|)| = |a| * |1 - u| := by
        rw [show |a| - |b| = |a| * (1 - u) by rw [hudef]; field_simp [ha0.ne'], abs_mul,
          abs_of_pos ha0]
      rw [h1, h2, mul_rpow ha0.le (by linarith), mul_rpow ha0.le (abs_nonneg _)]
      ring
    rcases le_total |b| |a| with hba | hab
    · rw [abs_add_rpow_add_abs_sub_rpow hba p, ← hmul, abs_of_nonneg (sub_nonneg.2 hba)]
    · rw [← abs_neg (a - b), neg_sub, add_comm a b, abs_add_rpow_add_abs_sub_rpow hab p,
        add_comm |b| |a|, ← hmul, abs_of_nonpos (sub_nonpos.2 hab), neg_sub]
  rw [show ((|a + b| ^ p + |a - b| ^ p) / 2) ^ (2 / p) =
      a ^ 2 * (((1 + u) ^ p + |1 - u| ^ p) / 2) ^ (2 / p) by
    rw [hab_eq, mul_div_assoc, mul_rpow (rpow_nonneg ha0.le p) (by positivity),
      ← rpow_mul ha0.le, mul_div_cancel₀ 2 hp0.ne', rpow_two, sq_abs],
    show ksIntercept p t * a ^ 2 + ksSlope p t * b ^ 2 =
      a ^ 2 * (ksIntercept p t + ksSlope p t * u ^ 2) by
    rw [hudef, div_pow, sq_abs, sq_abs]
    field_simp [ha]]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg a)
  let D : ℝ → ℝ := fun x =>
    (((1 + x) ^ p + |1 - x| ^ p) / 2) ^ (2 / p) - (ksIntercept p t + ksSlope p t * x ^ 2)
  suffices D u ≤ 0 by
    dsimp only [D] at this
    linarith
  have hDt : D t = 0 := by
    dsimp only [D]
    rw [abs_of_pos h1mt, ← hc0, ← hc1]
    field_simp [ht0.ne']
    ring
  have hDcont : ContinuousOn D (Set.Ici 0) := by
    refine ContinuousOn.sub ?_
      (continuousOn_const.add (continuousOn_const.mul (continuousOn_pow 2)))
    refine ContinuousOn.rpow_const ?_ fun x hx => Or.inl ?_
    · refine ContinuousOn.div_const ?_ 2
      exact (ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id)
          fun _ _ => Or.inr (by linarith)).add
        (ContinuousOn.rpow_const
          (continuous_abs.comp (continuous_const.sub continuous_id)).continuousOn
          fun _ _ => Or.inr (by linarith))
    · have h1 : 0 < (1 + x) ^ p := rpow_pos_of_pos (by linarith [show (0 : ℝ) ≤ x from hx]) p
      have h2 : 0 ≤ |1 - x| ^ p := rpow_nonneg (abs_nonneg _) p
      linarith
  have hdL (x : ℝ) : HasDerivAt (fun y => ksIntercept p t + ksSlope p t * y ^ 2)
      (2 * x * ksSlope p t) x := by
    refine (((hasDerivAt_pow 2 x).const_mul (ksSlope p t)).const_add
      (ksIntercept p t)).congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  have hDderiv_lt1 : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt D (2 * x * (ksSlope p x - ksSlope p t)) x := by
    intro x hx
    have hHx : 0 < ((1 + x) ^ p + (1 - x) ^ p) / 2 :=
      div_pos (add_pos (rpow_pos_of_pos (by linarith [hx.1]) p)
        (rpow_pos_of_pos (by linarith [hx.2]) p)) two_pos
    have heq : D =ᶠ[nhds x] fun y =>
        (((1 + y) ^ p + (1 - y) ^ p) / 2) ^ (2 / p) - (ksIntercept p t + ksSlope p t * y ^ 2) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy => by
        simp only [D, abs_of_pos (show 0 < 1 - y by linarith [hy.2])]
    have hdH := (((hasDerivAt_one_add_rpow p (by linarith [hx.1] : -1 < x)).add
      (hasDerivAt_one_sub_rpow p hx.2)).div_const 2).rpow_const (p := 2 / p) (Or.inl hHx.ne')
    refine ((hdH.sub (hdL x)).congr_of_eventuallyEq heq).congr_deriv ?_
    dsimp only [Pi.add_apply]
    simp only [ksSlope]
    field_simp [hp0.ne', hx.1.ne', ht0.ne']
    ring
  have hDderiv_gt1 : ∀ x : ℝ, 1 < x →
      HasDerivAt D (2 * x * (ksIntercept p x⁻¹ - ksSlope p t)) x := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have h1mx : 0 < x - 1 := by linarith
    have hHx : 0 < ((1 + x) ^ p + (x - 1) ^ p) / 2 :=
      div_pos (add_pos (rpow_pos_of_pos (by linarith) p) (rpow_pos_of_pos h1mx p)) two_pos
    have heq : D =ᶠ[nhds x] fun y =>
        (((1 + y) ^ p + (y - 1) ^ p) / 2) ^ (2 / p) - (ksIntercept p t + ksSlope p t * y ^ 2) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx) fun y hy => by
        simp only [D, abs_of_neg (show 1 - y < 0 by linarith [show 1 < y from hy]), neg_sub]
    have hdsub : HasDerivAt (fun y => (y - 1) ^ p) (p * (x - 1) ^ (p - 1)) x := by
      simpa using ((hasDerivAt_id x).sub_const 1).rpow_const (p := p) (Or.inl h1mx.ne')
    have hdH := (((hasDerivAt_one_add_rpow p (by linarith : -1 < x)).add
      hdsub).div_const 2).rpow_const (p := 2 / p) (Or.inl hHx.ne')
    refine ((hdH.sub (hdL x)).congr_of_eventuallyEq heq).congr_deriv ?_
    have hw1p : 1 + x = x * (1 + x⁻¹) := by field_simp [hx0.ne']; ring
    have hw1m : x - 1 = x * (1 - x⁻¹) := by field_simp [hx0.ne']
    have hinv1 : 0 < 1 - x⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hx)
    have hinvp : 0 < 1 + x⁻¹ := by positivity
    have hHscale : ((1 + x) ^ p + (x - 1) ^ p) / 2 =
        x ^ p * (((1 + x⁻¹) ^ p + (1 - x⁻¹) ^ p) / 2) := by
      rw [hw1p, hw1m, mul_rpow hx0.le hinvp.le, mul_rpow hx0.le hinv1.le]
      ring
    have hDscale : (1 + x) ^ (p - 1) + (x - 1) ^ (p - 1) =
        x ^ (p - 1) * ((1 + x⁻¹) ^ (p - 1) + (1 - x⁻¹) ^ (p - 1)) := by
      rw [hw1p, hw1m, mul_rpow hx0.le hinvp.le, mul_rpow hx0.le hinv1.le]
      ring
    have hHinv : 0 < ((1 + x⁻¹) ^ p + (1 - x⁻¹) ^ p) / 2 := by positivity
    have hxpow : x ^ (p * (2 / p - 1)) * x ^ (p - 1) = x := by
      rw [← rpow_add hx0, show p * (2 / p - 1) + (p - 1) = 1 by field_simp [hp0.ne']; ring,
        rpow_one]
    dsimp only [Pi.add_apply]
    rw [hHscale, show p * (1 + x) ^ (p - 1) + p * (x - 1) ^ (p - 1) =
        p * ((1 + x) ^ (p - 1) + (x - 1) ^ (p - 1)) by ring, hDscale,
      mul_rpow (rpow_nonneg hx0.le p) hHinv.le, ← rpow_mul hx0.le, ksIntercept]
    have hrew : (p * (x ^ (p - 1) * ((1 + x⁻¹) ^ (p - 1) + (1 - x⁻¹) ^ (p - 1))) / 2) * (2 / p) *
        (x ^ (p * (2 / p - 1)) * (((1 + x⁻¹) ^ p + (1 - x⁻¹) ^ p) / 2) ^ (2 / p - 1)) =
        (x ^ (p * (2 / p - 1)) * x ^ (p - 1)) *
          ((((1 + x⁻¹) ^ p + (1 - x⁻¹) ^ p) / 2) ^ (2 / p - 1) *
            ((1 + x⁻¹) ^ (p - 1) + (1 - x⁻¹) ^ (p - 1))) := by
      field_simp [hp0.ne']
    rw [hrew, hxpow]
    ring
  have hle_t : ∀ x ∈ Set.Icc (0 : ℝ) t, D x ≤ 0 := fun x hx =>
    (monotoneOn_of_deriv_nonneg (convex_Icc 0 t) (hDcont.mono fun _ hx => hx.1)
      (fun y hy => by
        rw [interior_Icc] at hy
        exact (hDderiv_lt1 y ⟨hy.1, hy.2.trans ht1⟩).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        rw [interior_Icc] at hy
        rw [(hDderiv_lt1 y ⟨hy.1, hy.2.trans ht1⟩).deriv]
        exact mul_nonneg (by linarith [hy.1])
          (sub_nonneg.2 (antitoneOn_ksSlope hp ⟨hy.1, (hy.2.trans ht1).le⟩ ⟨ht0, ht1.le⟩ hy.2.le)))
      hx ⟨ht0.le, le_rfl⟩ hx.2).trans_eq hDt
  have hle_1 : ∀ x ∈ Set.Icc t 1, D x ≤ 0 := fun x hx =>
    (antitoneOn_of_deriv_nonpos (convex_Icc t 1) (hDcont.mono fun _ hx => ht0.le.trans hx.1)
      (fun y hy => by
        rw [interior_Icc] at hy
        exact (hDderiv_lt1 y ⟨ht0.trans hy.1, hy.2⟩).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        rw [interior_Icc] at hy
        rw [(hDderiv_lt1 y ⟨ht0.trans hy.1, hy.2⟩).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith [ht0, hy.1])
          (sub_nonpos.2 (antitoneOn_ksSlope hp ⟨ht0, ht1.le⟩ ⟨ht0.trans hy.1, hy.2.le⟩ hy.1.le)))
      ⟨le_rfl, ht1.le⟩ hx hx.1).trans_eq hDt
  rcases le_total u t with hut | htu
  · exact hle_t u ⟨hu0, hut⟩
  · rcases le_total u 1 with hu1 | h1u
    · exact hle_1 u ⟨htu, hu1⟩
    · refine (antitoneOn_of_deriv_nonpos (convex_Ici 1)
        (hDcont.mono fun _ hx => zero_le_one.trans hx)
        (fun y hy => by
          rw [interior_Ici] at hy
          exact (hDderiv_gt1 y hy).differentiableAt.differentiableWithinAt)
        (fun y hy => by
          rw [interior_Ici] at hy
          rw [(hDderiv_gt1 y hy).deriv]
          have hy1 : 1 < y := hy
          exact mul_nonpos_of_nonneg_of_nonpos (by linarith)
            (sub_nonpos.2 (hK_le_c1 y⁻¹
              ⟨inv_nonneg.2 (zero_le_one.trans hy1.le), inv_le_one_of_one_le₀ hy1.le⟩)))
        (show (1 : ℝ) ∈ Set.Ici 1 from le_rfl) h1u h1u).trans (hle_1 1 ⟨ht1.le, le_rfl⟩)

end TwoPoint

/-! ### Weighted Fourier `L^2`-to-`L^p` tensorization -/

section Tensorization

/-- `L^q` Minkowski inequality for uniform averages (`q ≥ 1`). -/
private theorem expect_add_rpow_le {α : Type*} [Fintype α] [Nonempty α] {q : ℝ} (hq : 1 ≤ q)
    {u v : α → ℝ} (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x) :
    (𝔼 x, (u x + v x) ^ q) ^ q⁻¹ ≤ (𝔼 x, u x ^ q) ^ q⁻¹ + (𝔼 x, v x ^ q) ^ q⁻¹ := by
  have hq0 : 0 < q := by linarith
  have hcard : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  have hmink := Real.Lp_add_le (s := Finset.univ) (f := u) (g := v) hq
  simp only [abs_of_nonneg (hu _), abs_of_nonneg (hv _), abs_of_nonneg (add_nonneg (hu _) (hv _)),
    one_div] at hmink
  have hrew : ∀ w : α → ℝ, (∀ x, 0 ≤ w x) →
      (𝔼 x, w x ^ q) ^ q⁻¹ = (∑ x, w x ^ q) ^ q⁻¹ / (Fintype.card α : ℝ) ^ q⁻¹ := fun w hw => by
    rw [Fintype.expect_eq_sum_div_card,
      div_rpow (sum_nonneg fun x _ => rpow_nonneg (hw x) q) hcard.le]
  rw [hrew _ (fun x => add_nonneg (hu x) (hv x)), hrew u hu, hrew v hv, ← add_div]
  exact div_le_div_of_nonneg_right hmink (rpow_nonneg hcard.le _)

/-- Splitting Fourier coefficients of `f : (Fin (n + 1) → Bool) → ℝ` along coordinate `0`. -/
private theorem fourierCoeff_cons_split {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) :
    let g₀ : (Fin n → Bool) → ℝ := fun y => (f (Fin.cons false y) + f (Fin.cons true y)) / 2
    let g₁ : (Fin n → Bool) → ℝ := fun y => (f (Fin.cons false y) - f (Fin.cons true y)) / 2
    (∀ S : Finset (Fin n), fourierCoeff f (S.map (Fin.succEmb n)) = fourierCoeff g₀ S) ∧
    (∀ S : Finset (Fin n),
      fourierCoeff f (insert 0 (S.map (Fin.succEmb n))) = fourierCoeff g₁ S) := by
  intro g₀ g₁
  have hchi0 : ∀ (S : Finset (Fin n)) (b : Bool) (y : Fin n → Bool),
      chi ℝ (S.map (Fin.succEmb n)) (Fin.cons b y) = chi ℝ S y := fun S b y => by
    simp [chi, prod_map]
  have h0not : ∀ S : Finset (Fin n), (0 : Fin (n + 1)) ∉ S.map (Fin.succEmb n) := fun S h => by
    obtain ⟨i, _, hi⟩ := mem_map.1 h
    exact Fin.succ_ne_zero i hi
  constructor
  · intro S
    rw [fourierCoeff, Fin.expect_univ_cons_bool]
    simp only [hchi0, fourierCoeff, g₀, ← expect_add_distrib, expect_div]
    exact expect_congr rfl fun y _ => by ring
  · intro S
    rw [fourierCoeff, Fin.expect_univ_cons_bool]
    have hchi1 : ∀ (b : Bool) (y : Fin n → Bool),
        chi ℝ (insert 0 (S.map (Fin.succEmb n))) (Fin.cons b y) =
          (-1 : ℝ) ^ b.toNat * chi ℝ S y := fun b y => by
      rw [chi, prod_insert (h0not S), Fin.cons_zero]
      exact congrArg _ (hchi0 S b y)
    simp only [hchi1, Bool.toNat_false, pow_zero, one_mul, Bool.toNat_true, pow_one,
      fourierCoeff, g₁, ← expect_add_distrib, expect_div]
    exact expect_congr rfl fun y _ => by ring

/-- Weighted Fourier `L^2`-to-`L^p` tensorization on `Fin n → Bool`. -/
private theorem lpNorm_sq_le_sum_pow_mul_fourierCoeff_sq_fin {p c₀ c₁ : ℝ} (hp : 2 ≤ p)
    (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (h1 : ∀ a b : ℝ, ((|a + b| ^ p + |a - b| ^ p) / 2) ^ (2 / p) ≤ c₀ * a ^ 2 + c₁ * b ^ 2) :
    ∀ (n : ℕ) (f : (Fin n → Bool) → ℝ),
      lpNorm p f ^ 2 ≤ ∑ S : Finset (Fin n), c₀ ^ (n - #S) * c₁ ^ #S * fourierCoeff f S ^ 2
  | 0, f => by
    have hp0 : p ≠ 0 := by linarith
    have h0 : lpNorm p f = |f Fin.elim0| := lpNorm_of_isEmpty hp0 f Fin.elim0
    rw [h0, sq_abs, Finset.univ_unique, sum_singleton]
    have hdef : (default : Finset (Fin 0)) = ∅ := Subsingleton.elim _ _
    have hfc : fourierCoeff f ∅ = f Fin.elim0 := by
      simp only [fourierCoeff, chi_empty, mul_one]
      have hconst : f = fun _ => f Fin.elim0 := funext fun x => congrArg f (Subsingleton.elim x _)
      rw [hconst, Fintype.expect_const]
    rw [hdef, hfc]
    simp
  | n + 1, f => by
    have hp0 : 0 < p := by linarith
    have hq : 1 ≤ p / 2 := by linarith
    let g₀ : (Fin n → Bool) → ℝ := fun y => (f (Fin.cons false y) + f (Fin.cons true y)) / 2
    let g₁ : (Fin n → Bool) → ℝ := fun y => (f (Fin.cons false y) - f (Fin.cons true y)) / 2
    have hf0 (y) : f (Fin.cons false y) = g₀ y + g₁ y := by dsimp only [g₀, g₁]; ring
    have hf1 (y) : f (Fin.cons true y) = g₀ y - g₁ y := by dsimp only [g₀, g₁]; ring
    -- Apply the two-point bound pointwise, then `L^{p/2}`-Minkowski
    have hpt (y : Fin n → Bool) :
        (|g₀ y + g₁ y| ^ p + |g₀ y - g₁ y| ^ p) / 2 ≤
          (c₀ * g₀ y ^ 2 + c₁ * g₁ y ^ 2) ^ (p / 2) := by
      have h := rpow_le_rpow (by positivity) (h1 (g₀ y) (g₁ y)) (by positivity : 0 ≤ p / 2)
      rwa [← rpow_mul (by positivity), div_mul_div_cancel₀ hp0.ne', div_self two_ne_zero,
        rpow_one] at h
    have hnorm : lpNorm p f ^ 2 ≤ c₀ * lpNorm p g₀ ^ 2 + c₁ * lpNorm p g₁ ^ 2 := by
      have hpow : lpNorm p f ^ 2 = (𝔼 x, |f x| ^ p) ^ (p / 2)⁻¹ := by
        rw [lpNorm, ← rpow_natCast, ← rpow_mul (expect_abs_rpow_nonneg p f), Nat.cast_ofNat]
        congr 1; field_simp
      have hsplit : 𝔼 x, |f x| ^ p = 𝔼 y, (|g₀ y + g₁ y| ^ p + |g₀ y - g₁ y| ^ p) / 2 := by
        rw [Fin.expect_univ_cons_bool]
        simp only [hf0, hf1, ← expect_add_distrib, expect_div]
      have hmink := expect_add_rpow_le hq
        (u := fun y => c₀ * g₀ y ^ 2) (v := fun y => c₁ * g₁ y ^ 2)
        (fun y => by positivity) (fun y => by positivity)
      have hterm : ∀ (c : ℝ) (g : (Fin n → Bool) → ℝ), 0 ≤ c →
          (𝔼 y, (c * g y ^ 2) ^ (p / 2)) ^ (p / 2)⁻¹ = c * lpNorm p g ^ 2 := fun c g hc => by
        have hpt' (y) : (c * g y ^ 2) ^ (p / 2) = c ^ (p / 2) * |g y| ^ p := by
          rw [mul_rpow hc (sq_nonneg _), ← sq_abs (g y), ← rpow_natCast |g y| 2,
            ← rpow_mul (abs_nonneg _), Nat.cast_ofNat, mul_div_cancel₀ p two_ne_zero]
        simp_rw [hpt', ← mul_expect]
        rw [mul_rpow (rpow_nonneg hc _) (expect_abs_rpow_nonneg p g),
          rpow_rpow_inv hc (by positivity), lpNorm, ← rpow_natCast,
          ← rpow_mul (expect_abs_rpow_nonneg p g), Nat.cast_ofNat]
        congr 2; field_simp
      calc lpNorm p f ^ 2
          = (𝔼 y, (|g₀ y + g₁ y| ^ p + |g₀ y - g₁ y| ^ p) / 2) ^ (p / 2)⁻¹ := by
            rw [hpow, hsplit]
        _ ≤ (𝔼 y, (c₀ * g₀ y ^ 2 + c₁ * g₁ y ^ 2) ^ (p / 2)) ^ (p / 2)⁻¹ :=
            rpow_le_rpow (expect_nonneg fun _ _ => by positivity)
              (expect_le_expect fun y _ => hpt y) (by positivity)
        _ ≤ (𝔼 y, (c₀ * g₀ y ^ 2) ^ (p / 2)) ^ (p / 2)⁻¹ +
              (𝔼 y, (c₁ * g₁ y ^ 2) ^ (p / 2)) ^ (p / 2)⁻¹ := hmink
        _ = c₀ * lpNorm p g₀ ^ 2 + c₁ * lpNorm p g₁ ^ 2 := by
            rw [hterm c₀ g₀ hc₀, hterm c₁ g₁ hc₁]
    have ih₀ := lpNorm_sq_le_sum_pow_mul_fourierCoeff_sq_fin hp hc₀ hc₁ h1 n g₀
    have ih₁ := lpNorm_sq_le_sum_pow_mul_fourierCoeff_sq_fin hp hc₀ hc₁ h1 n g₁
    obtain ⟨hfc0, hfc1⟩ := fourierCoeff_cons_split f
    -- Partition subsets of `Fin (n + 1)` by whether `0 ∈ T`
    have hsum_split :
        ∑ T : Finset (Fin (n + 1)), c₀ ^ (n + 1 - #T) * c₁ ^ #T * fourierCoeff f T ^ 2 =
        c₀ * (∑ S : Finset (Fin n), c₀ ^ (n - #S) * c₁ ^ #S * fourierCoeff g₀ S ^ 2) +
        c₁ * (∑ S : Finset (Fin n), c₀ ^ (n - #S) * c₁ ^ #S * fourierCoeff g₁ S ^ 2) := by
      rw [← sum_filter_add_sum_filter_not (univ : Finset (Finset (Fin (n + 1))))
        (fun T => (0 : Fin (n + 1)) ∉ T)]
      congr 1
      · rw [mul_sum]
        refine sum_bij (fun T _ => T.preimage Fin.succ (Fin.succ_injective n).injOn)
          (fun _ _ => mem_univ _) ?_ ?_ ?_
        · intro T₁ hT₁ T₂ hT₂ heq
          have h01 : (0 : Fin (n + 1)) ∉ T₁ := (mem_filter.1 hT₁).2
          have h02 : (0 : Fin (n + 1)) ∉ T₂ := (mem_filter.1 hT₂).2
          ext i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp [h01, h02]
          · simpa only [mem_preimage] using Finset.ext_iff.1 heq j
        · intro S _
          refine ⟨S.map (Fin.succEmb n), mem_filter.2 ⟨mem_univ _, fun h => by
            obtain ⟨i, _, hi⟩ := mem_map.1 h; exact Fin.succ_ne_zero i hi⟩, ?_⟩
          ext j; simp
        · intro T hT
          have h0T : (0 : Fin (n + 1)) ∉ T := (mem_filter.1 hT).2
          set S := T.preimage Fin.succ (Fin.succ_injective n).injOn
          have hTS : S.map (Fin.succEmb n) = T := by
            ext i
            refine Fin.cases ?_ (fun j => ?_) i
            · simp [h0T]
            · simp [S]
          have hcard : #T = #S := by rw [← hTS, card_map]
          have hle : #S ≤ n := (card_le_univ S).trans_eq (by simp)
          rw [← hTS, hfc0 S, hTS, hcard, Nat.sub_add_comm hle, pow_succ]
          ring
      · rw [mul_sum]
        refine sum_bij (fun T _ => T.preimage Fin.succ (Fin.succ_injective n).injOn)
          (fun _ _ => mem_univ _) ?_ ?_ ?_
        · intro T₁ hT₁ T₂ hT₂ heq
          have h01 : (0 : Fin (n + 1)) ∈ T₁ := not_not.1 (mem_filter.1 hT₁).2
          have h02 : (0 : Fin (n + 1)) ∈ T₂ := not_not.1 (mem_filter.1 hT₂).2
          ext i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp [h01, h02]
          · simpa only [mem_preimage] using Finset.ext_iff.1 heq j
        · intro S _
          refine ⟨insert 0 (S.map (Fin.succEmb n)),
            mem_filter.2 ⟨mem_univ _, not_not.2 (mem_insert_self _ _)⟩, ?_⟩
          ext j; simp
        · intro T hT
          have h0T : (0 : Fin (n + 1)) ∈ T := not_not.1 (mem_filter.1 hT).2
          set S := T.preimage Fin.succ (Fin.succ_injective n).injOn
          have hTS : insert 0 (S.map (Fin.succEmb n)) = T := by
            ext i
            refine Fin.cases ?_ (fun j => ?_) i
            · simp [h0T]
            · simp [S]
          have h0not : (0 : Fin (n + 1)) ∉ S.map (Fin.succEmb n) := fun h => by
            obtain ⟨i, _, hi⟩ := mem_map.1 h; exact Fin.succ_ne_zero i hi
          have hcard : #T = #S + 1 := by rw [← hTS, card_insert_of_notMem h0not, card_map]
          rw [← hTS, hfc1 S, hTS, hcard, Nat.add_sub_add_right, pow_succ]
          ring
    rw [hsum_split]
    exact hnorm.trans (add_le_add (mul_le_mul_of_nonneg_left ih₀ hc₀)
      (mul_le_mul_of_nonneg_left ih₁ hc₁))

/-- **Weighted Fourier `L^2`-to-`L^p` tensorization**: for `p ≥ 2` and `c₀, c₁ ≥ 0`, any
two-point inequality `((|a + b| ^ p + |a - b| ^ p) / 2) ^ (2 / p) ≤ c₀ a ^ 2 + c₁ b ^ 2`
tensorizes across the `n`-dimensional Boolean cube to
`‖f‖_p ^ 2 ≤ ∑_S c₀ ^ (n - |S|) c₁ ^ |S| f̂(S) ^ 2`. -/
theorem lpNorm_sq_le_sum_pow_mul_fourierCoeff_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p c₀ c₁ : ℝ} (hp : 2 ≤ p) (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (h1 : ∀ a b : ℝ, ((|a + b| ^ p + |a - b| ^ p) / 2) ^ (2 / p) ≤ c₀ * a ^ 2 + c₁ * b ^ 2)
    (f : (ι → Bool) → ℝ) :
    lpNorm p f ^ 2 ≤
      ∑ S : Finset ι, c₀ ^ (Fintype.card ι - #S) * c₁ ^ #S * fourierCoeff f S ^ 2 := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let g : (Fin (Fintype.card ι) → Bool) → ℝ := fun x => f fun i => x (e i)
  have hfin := lpNorm_sq_le_sum_pow_mul_fourierCoeff_sq_fin hp hc₀ hc₁ h1 (Fintype.card ι) g
  have hnorm : lpNorm p g = lpNorm p f := lpNorm_comp_arrowCongr e.symm p f
  rw [hnorm] at hfin
  refine hfin.trans_eq ?_
  refine sum_bij (fun S _ => S.map e.symm.toEmbedding) (fun _ _ => mem_univ _)
    (fun S₁ _ S₂ _ h => map_injective e.symm.toEmbedding h)
    (fun T _ => ⟨T.map e.toEmbedding, mem_univ _, by ext i; simp⟩) fun S _ => ?_
  have hfc : fourierCoeff g S = fourierCoeff f (S.map e.symm.toEmbedding) := by
    have h := fourierCoeff_comp_arrowCongr e.symm f S
    simpa [g, Finset.map_eq_image] using h
  rw [hfc, card_map]

end Tensorization

/-! ### Kirshner–Samorodnitsky moment bound (Corollary 1.4) -/

section MomentBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Gibbs' inequality in multiplicative form: for `0 < x < 1` and `w ≤ n`,
`(1 - x) ^ (n - w) * x ^ w ≤ exp (-n * binEntropy (w / n))`. -/
private theorem one_sub_pow_mul_pow_le_exp_neg_binEntropy {n w : ℕ} (hwn : w ≤ n) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) :
    (1 - x) ^ (n - w) * x ^ w ≤ exp (-(n * binEntropy (w / n))) := by
  have h1x : 0 < 1 - x := by linarith
  rcases Nat.eq_zero_or_pos w with rfl | hw0
  · simp only [Nat.sub_zero, pow_zero, mul_one, Nat.cast_zero, zero_div, binEntropy_zero, mul_zero,
      neg_zero, exp_zero]
    exact pow_le_one₀ h1x.le (by linarith)
  rcases hwn.eq_or_lt with rfl | hlt
  · have hwne : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hw0.ne'
    simp only [Nat.sub_self, pow_zero, one_mul, div_self hwne, binEntropy_one, mul_zero, neg_zero,
      exp_zero]
    exact pow_le_one₀ hx0.le hx1.le
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (hw0.trans hlt)
  set ρ : ℝ := w / n
  have hρ0 : 0 < ρ := div_pos (Nat.cast_pos.2 hw0) hn0
  have hρ1 : ρ < 1 := (div_lt_one hn0).2 (by exact_mod_cast hlt)
  have h1ρ : 0 < 1 - ρ := by linarith
  have hgibbs : (1 - ρ) * log (1 - x) + ρ * log x ≤ -binEntropy ρ := by
    have l1 := log_le_sub_one_of_pos (div_pos h1x h1ρ)
    have l2 := log_le_sub_one_of_pos (div_pos hx0 hρ0)
    rw [log_div h1x.ne' h1ρ.ne'] at l1
    rw [log_div hx0.ne' hρ0.ne'] at l2
    have h1 := mul_le_mul_of_nonneg_left l1 h1ρ.le
    have h2 := mul_le_mul_of_nonneg_left l2 hρ0.le
    have hsum : (1 - ρ) * ((1 - x) / (1 - ρ) - 1) + ρ * (x / ρ - 1) = 0 := by
      field_simp [h1ρ.ne', hρ0.ne']; ring
    rw [binEntropy_eq]
    linarith
  have hnw : ((n - w : ℕ) : ℝ) = n * (1 - ρ) := by
    rw [Nat.cast_sub hwn]; dsimp only [ρ]; field_simp [hn0.ne']
  have hw : (w : ℝ) = n * ρ := by dsimp only [ρ]; field_simp [hn0.ne']
  rw [← log_le_log_iff (by positivity) (exp_pos _), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_exp, hnw, hw]
  nlinarith [mul_le_mul_of_nonneg_left hgibbs hn0.le]

/-- **Parametric Kirshner–Samorodnitsky moment bound**: for every `p ≥ 2`, every `t ∈ (0, 1)`,
every `w ≤ |ι|`, and every `f ∈ lowDegree ℝ ι w`,
`𝔼 |f| ^ p ≤ (𝔼 f ^ 2) ^ (p / 2) exp (|ι| · ksMomentExp p (w / |ι|) t)`. -/
theorem expect_abs_rpow_le_exp_ksMomentExp_of_lowDegree {p t : ℝ} (hp : 2 ≤ p) (ht0 : 0 < t)
    (ht1 : t < 1) {w : ℕ} (hwn : w ≤ Fintype.card ι) {f : (ι → Bool) → ℝ}
    (hf : f ∈ lowDegree ℝ ι w) :
    𝔼 x, |f x| ^ p ≤
      (𝔼 x, f x ^ 2) ^ (p / 2) * exp (Fintype.card ι * ksMomentExp p (w / Fintype.card ι) t) := by
  have hp0 : 0 < p := by linarith
  set n := Fintype.card ι
  set h := ((1 + t) ^ p + (1 - t) ^ p) / 2
  set x := ksParam p t
  have hh : 0 < h := by
    have : 0 < 1 + t := by linarith
    have : 0 < 1 - t := by linarith
    positivity
  obtain ⟨hx0, hx1⟩ := ksParam_mem_Ioo hp ht0 ht1
  have h1x : 0 < 1 - x := by linarith
  set c₀ := h ^ (2 / p) * (1 - x)
  set c₁ := h ^ (2 / p) * (x / t ^ 2)
  have hc₀ : 0 ≤ c₀ := by positivity
  have hc₁ : 0 ≤ c₁ := by positivity
  have hc01 : c₀ ≤ c₁ :=
    mul_le_mul_of_nonneg_left (one_sub_ksParam_le_ksParam_div_sq hp ht0 ht1) (rpow_nonneg hh.le _)
  have h2 := lpNorm_sq_le_sum_pow_mul_fourierCoeff_sq hp hc₀ hc₁
    (fun a b => (two_point_tangent_le hp ht0 ht1 a b).trans_eq (by dsimp only [c₀, c₁, h, x]; ring))
    f
  have hdeg := mem_lowDegree_iff_fourierCoeff_eq_zero.1 hf
  -- Bound each degree-`≤ w` weight by `c₀ ^ (n - w) * c₁ ^ w`
  have hsum : ∑ S : Finset ι, c₀ ^ (n - #S) * c₁ ^ #S * fourierCoeff f S ^ 2 ≤
      c₀ ^ (n - w) * c₁ ^ w * (𝔼 y, f y ^ 2) := by
    rw [expect_sq_eq_sum_fourierCoeff_sq, mul_sum]
    refine sum_le_sum fun S _ => ?_
    by_cases hS : w < #S
    · rw [hdeg S hS, zero_pow two_ne_zero, mul_zero, mul_zero]
    · push Not at hS
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hsub : n - #S = (n - w) + (w - #S) := by omega
      have hadd : w = #S + (w - #S) := by omega
      rw [hsub, pow_add, mul_assoc, mul_comm (c₀ ^ (w - #S)), ← mul_assoc]
      calc c₀ ^ (n - w) * c₁ ^ #S * c₀ ^ (w - #S)
          ≤ c₀ ^ (n - w) * c₁ ^ #S * c₁ ^ (w - #S) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc₀ hc01 _) (by positivity)
        _ = c₀ ^ (n - w) * c₁ ^ w := by rw [mul_assoc, ← pow_add, ← hadd]
  have hnorm2 := h2.trans hsum
  -- Raise `lpNorm p f ^ 2 ≤ c₀ ^ (n - w) * c₁ ^ w * 𝔼 f ^ 2` to the power `p / 2`
  have hpow := rpow_le_rpow (sq_nonneg _) hnorm2 (by positivity : 0 ≤ p / 2)
  have hlhs : (lpNorm p f ^ 2) ^ (p / 2) = 𝔼 y, |f y| ^ p := by
    rw [← rpow_natCast (lpNorm p f) 2, ← rpow_mul (lpNorm_nonneg p f), Nat.cast_ofNat,
      mul_div_cancel₀ p two_ne_zero, lpNorm_rpow hp0.ne']
  rw [hlhs, mul_rpow (by positivity) (expect_nonneg fun _ _ => sq_nonneg _)] at hpow
  refine hpow.trans ?_
  rw [mul_comm _ ((𝔼 y, f y ^ 2) ^ (p / 2))]
  refine mul_le_mul_of_nonneg_left ?_ (rpow_nonneg (expect_nonneg fun _ _ => sq_nonneg _) _)
  -- Simplify `(c₀ ^ (n - w) * c₁ ^ w) ^ (p / 2)` and apply Gibbs' inequality
  have hsplit : c₀ ^ (n - w) * c₁ ^ w =
      h ^ (2 * n / p) * ((1 - x) ^ (n - w) * x ^ w) * (t ^ (2 * w))⁻¹ := by
    dsimp only [c₀, c₁]
    rw [mul_pow, mul_pow, div_pow, ← pow_mul, div_eq_mul_inv]
    have hHp : (h ^ (2 / p)) ^ (n - w) * (h ^ (2 / p)) ^ w = h ^ (2 * n / p) := by
      rw [← pow_add, Nat.sub_add_cancel hwn, ← rpow_natCast, ← rpow_mul hh.le]
      congr 1; ring
    calc (h ^ (2 / p)) ^ (n - w) * (1 - x) ^ (n - w) *
            ((h ^ (2 / p)) ^ w * (x ^ w * (t ^ (2 * w))⁻¹))
        = ((h ^ (2 / p)) ^ (n - w) * (h ^ (2 / p)) ^ w) *
            ((1 - x) ^ (n - w) * x ^ w) * (t ^ (2 * w))⁻¹ := by ring
      _ = _ := by rw [hHp]
  rw [hsplit]
  have hgibbs := one_sub_pow_mul_pow_le_exp_neg_binEntropy hwn hx0 (by linarith)
  have hstep : h ^ (2 * n / p) * ((1 - x) ^ (n - w) * x ^ w) * (t ^ (2 * w))⁻¹ ≤
      h ^ (2 * n / p) * exp (-(n * binEntropy (w / n))) * (t ^ (2 * w))⁻¹ := by
    gcongr
  refine (rpow_le_rpow (by positivity) hstep (by positivity)).trans_eq ?_
  have hpos1 : 0 < h ^ (2 * n / p) := rpow_pos_of_pos hh _
  have hpos2 : 0 < exp (-(n * binEntropy (w / n))) := exp_pos _
  have hpos3 : 0 < (t ^ (2 * w))⁻¹ := by positivity
  rw [← exp_log (by positivity : 0 < (h ^ (2 * n / p) * exp (-(n * binEntropy (w / n))) *
      (t ^ (2 * w))⁻¹) ^ (p / 2)),
    log_rpow (by positivity), log_mul (by positivity) hpos3.ne', log_mul hpos1.ne' hpos2.ne',
    log_rpow hh, log_exp, log_inv, log_pow]
  congr 1
  rw [ksMomentExp]
  rcases Nat.eq_zero_or_pos n with hn0 | hn0
  · obtain rfl : w = 0 := by omega
    simp [hn0]
  · have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn0.ne'
    dsimp only [h]
    push_cast
    field_simp [hp0.ne', hnR]
    ring

/-- **Kirshner–Samorodnitsky moment ratio bound** [KirshnerSamorodnitsky2021, Theorem 1.3 and
Corollary 1.4]: for every `p ≥ 2`, every `w` with `2 w ≤ |ι|`, and every polynomial
`f ∈ lowDegree ℝ ι w`, `𝔼 |f| ^ p ≤ (𝔼 f ^ 2) ^ (p / 2) exp (|ι| · ksPsi p (w / |ι|))`. -/
theorem expect_abs_rpow_le_of_lowDegree {p : ℝ} (hp : 2 ≤ p) {w : ℕ}
    (hwn : 2 * w ≤ Fintype.card ι) {f : (ι → Bool) → ℝ} (hf : f ∈ lowDegree ℝ ι w) :
    𝔼 x, |f x| ^ p ≤
      (𝔼 x, f x ^ 2) ^ (p / 2) * exp (Fintype.card ι * ksPsi p (w / Fintype.card ι)) := by
  set n := Fintype.card ι
  rcases Nat.eq_zero_or_pos n with hn0 | hn0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hn0
    let x₀ : ι → Bool := isEmptyElim
    have hconst : ∀ y, f y = f x₀ := fun y => congrArg f (Subsingleton.elim y x₀)
    simp only [hn0, Nat.cast_zero, zero_mul, exp_zero, mul_one]
    rw [show (fun y => |f y| ^ p) = fun _ => |f x₀| ^ p from funext fun y => by rw [hconst y],
      show (fun y => f y ^ 2) = fun _ => f x₀ ^ 2 from funext fun y => by rw [hconst y],
      Fintype.expect_const, Fintype.expect_const, ← sq_abs, ← rpow_natCast |f x₀| 2,
      ← rpow_mul (abs_nonneg _), Nat.cast_ofNat, mul_div_cancel₀ p two_ne_zero]
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  -- If `𝔼 f ^ 2 = 0`, then `f = 0` and both sides are `0`
  rcases (expect_nonneg fun x _ => sq_nonneg (f x)).eq_or_lt with hf0 | hfpos
  · have hzero : ∀ x, f x = 0 := fun x => by
      have := (Fintype.expect_eq_zero_iff_of_nonneg (fun y => sq_nonneg (f y))).1 hf0.symm
      exact sq_eq_zero_iff.1 (congrFun this x)
    simp [hzero, zero_rpow (show p ≠ 0 by linarith), zero_rpow (show p / 2 ≠ 0 by linarith)]
  have hEp : 0 < 𝔼 x, |f x| ^ p := by
    have hne : f ≠ 0 := fun h => by subst h; simp at hfpos
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hne
    exact expect_pos' (fun _ _ => rpow_nonneg (abs_nonneg _) p)
      ⟨x, mem_univ x, rpow_pos_of_pos (abs_pos.2 hx) p⟩
  -- For every `t ∈ (0, 1)`, `log (𝔼 |f|^p / (𝔼 f^2)^(p/2)) / n ≤ ksMomentExp p (w / n) t`
  have hle : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      log ((𝔼 x, |f x| ^ p) / (𝔼 x, f x ^ 2) ^ (p / 2)) / n ≤ ksMomentExp p (w / n) t := by
    intro t ht
    have hb := expect_abs_rpow_le_exp_ksMomentExp_of_lowDegree hp ht.1 ht.2 (by omega) hf
    rw [div_le_iff₀ hnR, mul_comm]
    rw [← exp_le_exp, exp_log (div_pos hEp (rpow_pos_of_pos hfpos _)),
      div_le_iff₀ (rpow_pos_of_pos hfpos _), mul_comm]
    exact hb
  have hinf : log ((𝔼 x, |f x| ^ p) / (𝔼 x, f x ^ 2) ^ (p / 2)) / n ≤ ksPsi p (w / n) := by
    refine le_csInf ⟨ksMomentExp p (w / n) (1 / 2), 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hle t ht
  rw [div_le_iff₀ hnR, mul_comm] at hinf
  have hexp := exp_le_exp.2 hinf
  rw [exp_log (div_pos hEp (rpow_pos_of_pos hfpos _)), div_le_iff₀ (rpow_pos_of_pos hfpos _),
    mul_comm] at hexp
  exact hexp

/-- **Third-moment specialization** [KirshnerSamorodnitsky2021, Corollary 1.4 at `p = 3`]
[Saglam2027, Appendix A]: for `0 < w`, `2 w < |ι|`, and `f ∈ lowDegree ℝ ι w`,
`𝔼 |f| ^ 3 ≤ (𝔼 f ^ 2) ^ (3 / 2) exp (|ι| (h(w / |ι|) / 2 - ksGamma (w / |ι|)))`. -/
theorem expect_abs_pow_three_le_of_lowDegree {w : ℕ} (hw0 : 0 < w) (hwn : 2 * w < Fintype.card ι)
    {f : (ι → Bool) → ℝ} (hf : f ∈ lowDegree ℝ ι w) :
    𝔼 x, |f x| ^ 3 ≤
      (𝔼 x, f x ^ 2) ^ (3 / 2 : ℝ) *
        exp (Fintype.card ι *
          (binEntropy (w / Fintype.card ι) / 2 - ksGamma (w / Fintype.card ι))) := by
  have hn0 : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 (by omega)
  have hρ0 : 0 < (w : ℝ) / Fintype.card ι := div_pos (Nat.cast_pos.2 hw0) hn0
  have hρ : (w : ℝ) / Fintype.card ι < 1 / 2 := by
    rw [div_lt_div_iff₀ hn0 two_pos]; exact_mod_cast (by omega : w * 2 < 1 * Fintype.card ι)
  have h := expect_abs_rpow_le_of_lowDegree (p := 3) (by norm_num) (by omega) hf
  rw [ksPsi_three_eq hρ0 hρ] at h
  simpa only [show (3 : ℝ) = (3 : ℕ) by norm_num, rpow_natCast] using h

end MomentBound

/-! ### Kirshner–Samorodnitsky tail bound (Theorem 1.5) -/

section TailBound

/-- The larger quadratic root `r(ρ, z) = (1 - 2 ρ + √((1 - 2 ρ) ^ 2 - 4 z (1 - z))) / (2 (1 - z))`
entering `ksTailIntegrand ρ z = log (ksTailRoot ρ z)`. -/
private noncomputable def ksTailRoot (ρ z : ℝ) : ℝ :=
  (1 - 2 * ρ + √((1 - 2 * ρ) ^ 2 - 4 * z * (1 - z))) / (2 * (1 - z))

/-- The closed-form antiderivative
`Φ(ρ, y) = log 2 - (1 - ρ) log (1 + r) - ρ log (1 - r) + y log r` of `ksTailIntegrand ρ`. -/
private noncomputable def ksTailPhi (ρ y : ℝ) : ℝ :=
  log 2 - (1 - ρ) * log (1 + ksTailRoot ρ y) - ρ * log (1 - ksTailRoot ρ y) +
    y * log (ksTailRoot ρ y)

/-- Basic bounds and quadratic identity for `ksTailRoot ρ z` on
`0 ≤ z ≤ 1 / 2 - √(ρ (1 - ρ))`. -/
private theorem ksTailRoot_props {ρ z : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 2) (hz0 : 0 ≤ z)
    (hz : z ≤ 1 / 2 - √(ρ * (1 - ρ))) :
    0 ≤ (1 - 2 * ρ) ^ 2 - 4 * z * (1 - z) ∧
    0 < ksTailRoot ρ z ∧ ksTailRoot ρ z ≤ 1 - 2 * ρ ∧
    (1 - z) * ksTailRoot ρ z ^ 2 - (1 - 2 * ρ) * ksTailRoot ρ z + z = 0 := by
  have h1ρ : 0 < 1 - 2 * ρ := by linarith
  have hsq_nonneg : 0 ≤ ρ * (1 - ρ) := by nlinarith
  have hz_half : z ≤ 1 / 2 := hz.trans (sub_le_self _ (sqrt_nonneg _))
  have h1z : 0 < 1 - z := by linarith
  have h2z : 2 * √(ρ * (1 - ρ)) ≤ 1 - 2 * z := by linarith
  have hdisc : 0 ≤ (1 - 2 * ρ) ^ 2 - 4 * z * (1 - z) := by
    have hsq := pow_le_pow_left₀ (by positivity) h2z 2
    rw [mul_pow, sq_sqrt hsq_nonneg] at hsq
    nlinarith
  have hrpos : 0 < ksTailRoot ρ z :=
    div_pos (add_pos_of_pos_of_nonneg h1ρ (sqrt_nonneg _)) (mul_pos two_pos h1z)
  have hrle : ksTailRoot ρ z ≤ 1 - 2 * ρ := by
    rw [ksTailRoot, div_le_iff₀ (mul_pos two_pos h1z)]
    have h12z : 0 ≤ 1 - 2 * z := by linarith
    have hs : √((1 - 2 * ρ) ^ 2 - 4 * z * (1 - z)) ≤ (1 - 2 * ρ) * (1 - 2 * z) := by
      rw [sqrt_le_left (mul_nonneg h1ρ.le h12z)]
      have h1 : (1 - 2 * ρ) ^ 2 ≤ 1 := by nlinarith
      have h2 : 0 ≤ z * (1 - z) := by nlinarith
      nlinarith
    linarith
  have hquad : (1 - z) * ksTailRoot ρ z ^ 2 - (1 - 2 * ρ) * ksTailRoot ρ z + z = 0 := by
    have h2r : 2 * (1 - z) * ksTailRoot ρ z - (1 - 2 * ρ) =
        √((1 - 2 * ρ) ^ 2 - 4 * z * (1 - z)) := by
      rw [ksTailRoot, mul_div_cancel₀ _ (mul_pos two_pos h1z).ne']; ring
    have hsq := congrArg (· ^ 2) h2r
    rw [sq_sqrt hdisc] at hsq
    have h4 : 4 * (1 - z) *
        ((1 - z) * ksTailRoot ρ z ^ 2 - (1 - 2 * ρ) * ksTailRoot ρ z + z) = 0 := by
      linarith [hsq]
    exact (mul_eq_zero.1 h4).resolve_left (by positivity)
  exact ⟨hdisc, hrpos, hrle, hquad⟩

/-- **Closed-form evaluation of `ksTailExponent`**: for `0 < ρ < 1 / 2` and
`0 ≤ y ≤ 1 / 2 - √(ρ (1 - ρ))`, `ksTailExponent ρ y = ksTailPhi ρ y`. -/
private theorem ksTailExponent_eq_ksTailPhi {ρ y : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 2)
    (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2 - √(ρ * (1 - ρ))) :
    ksTailExponent ρ y = ksTailPhi ρ y := by
  have h1ρ : 0 < 1 - 2 * ρ := by linarith
  have h1ρ' : 0 < 1 - ρ := by linarith
  have hPhi0 : ksTailPhi ρ 0 = binEntropy ρ := by
    have hr0 : ksTailRoot ρ 0 = 1 - 2 * ρ := by
      rw [ksTailRoot]; simp [sqrt_sq h1ρ.le]
    rw [ksTailPhi, hr0, zero_mul, add_zero, show 1 + (1 - 2 * ρ) = 2 * (1 - ρ) by ring,
      show 1 - (1 - 2 * ρ) = 2 * ρ by ring, log_mul two_ne_zero h1ρ'.ne',
      log_mul two_ne_zero hρ0.ne', binEntropy_eq]
    ring
  have hr_cont : ContinuousOn (ksTailRoot ρ) (Set.Icc 0 y) := by
    refine ContinuousOn.div ?_ (by fun_prop) fun z hz => by
      have : z ≤ 1 / 2 := (hz.2.trans hy).trans (sub_le_self _ (sqrt_nonneg _))
      linarith
    exact continuousOn_const.add ((ContinuousOn.sqrt (by fun_prop)))
  have hPhi_cont : ContinuousOn (ksTailPhi ρ) (Set.Icc 0 y) := by
    refine (((continuousOn_const.sub ?_).sub ?_).add ?_)
    · exact continuousOn_const.mul ((continuousOn_const.add hr_cont).log fun z hz => by
        obtain ⟨_, hrpos, _, _⟩ := ksTailRoot_props hρ0 hρ hz.1 (hz.2.trans hy)
        change 1 + ksTailRoot ρ z ≠ 0
        linarith)
    · exact continuousOn_const.mul ((continuousOn_const.sub hr_cont).log fun z hz => by
        obtain ⟨_, _, hrle, _⟩ := ksTailRoot_props hρ0 hρ hz.1 (hz.2.trans hy)
        change 1 - ksTailRoot ρ z ≠ 0
        linarith)
    · exact continuousOn_id.mul (hr_cont.log fun z hz =>
        (ksTailRoot_props hρ0 hρ hz.1 (hz.2.trans hy)).2.1.ne')
  have hint_cont : ContinuousOn (ksTailIntegrand ρ) (Set.Icc 0 y) :=
    hr_cont.log fun z hz => (ksTailRoot_props hρ0 hρ hz.1 (hz.2.trans hy)).2.1.ne'
  have hderiv : ∀ z ∈ Set.Ioo (0 : ℝ) y, HasDerivAt (ksTailPhi ρ) (ksTailIntegrand ρ z) z := by
    intro z hz
    have hz_lt : z < 1 / 2 - √(ρ * (1 - ρ)) := hz.2.trans_le hy
    have hz_half : z < 1 / 2 := hz_lt.trans_le (sub_le_self _ (sqrt_nonneg _))
    obtain ⟨_, hrpos, hrle, hquad⟩ := ksTailRoot_props hρ0 hρ hz.1.le hz_lt.le
    have hdisc_pos : 0 < (1 - 2 * ρ) ^ 2 - 4 * z * (1 - z) := by
      have h2z : 2 * √(ρ * (1 - ρ)) < 1 - 2 * z := by linarith
      have hsq := pow_lt_pow_left₀ h2z (by positivity) two_ne_zero
      rw [mul_pow, sq_sqrt (by nlinarith)] at hsq
      nlinarith
    have hr_diff : DifferentiableAt ℝ (ksTailRoot ρ) z := by
      unfold ksTailRoot
      refine DifferentiableAt.div ?_ (by fun_prop) (by linarith)
      refine (differentiableAt_const (1 - 2 * ρ)).add ?_
      simp_rw [sqrt_eq_rpow]
      exact DifferentiableAt.rpow_const (by fun_prop) (Or.inl hdisc_pos.ne')
    set r := ksTailRoot ρ z
    set r' := deriv (ksTailRoot ρ) z
    have hdr : HasDerivAt (ksTailRoot ρ) r' z := hr_diff.hasDerivAt
    have h1pr : 0 < 1 + r := by linarith
    have h1mr : 0 < 1 - r := by linarith
    have hd1 := ((hdr.const_add 1).log h1pr.ne').const_mul (1 - ρ)
    have hd2 := ((hdr.const_sub 1).log h1mr.ne').const_mul ρ
    have hd3 := (hasDerivAt_id z).mul (hdr.log hrpos.ne')
    have hdPhi := (((hasDerivAt_const z (log 2)).sub hd1).sub hd2).add hd3
    refine hdPhi.congr_deriv ?_
    have hvanish : -(1 - ρ) * (r' / (1 + r)) - ρ * (-r' / (1 - r)) + z * (r' / r) = 0 := by
      have hcoef : -((1 - ρ) / (1 + r)) + ρ / (1 - r) + z / r = 0 := by
        field_simp [h1pr.ne', h1mr.ne', hrpos.ne']
        linarith [hquad]
      calc -(1 - ρ) * (r' / (1 + r)) - ρ * (-r' / (1 - r)) + z * (r' / r)
          = r' * (-((1 - ρ) / (1 + r)) + ρ / (1 - r) + z / r) := by ring
        _ = 0 := by rw [hcoef, mul_zero]
    change 0 - (1 - ρ) * (r' / (1 + r)) - ρ * (-r' / (1 - r)) + (1 * log r + z * (r' / r)) = log r
    linarith [hvanish]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy0 hPhi_cont hderiv
    (hint_cont.intervalIntegrable_of_Icc hy0)
  rw [ksTailExponent, hftc, hPhi0]
  ring

/-- Endpoint identity at `y = 1 / 2 - √(ρ (1 - ρ))`:
`ksTailPhi ρ y = (log 2 + binEntropy ρ - binEntropy y) / 2`. -/
private theorem ksTailPhi_endpoint {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 2) :
    let y := 1 / 2 - √(ρ * (1 - ρ))
    ksTailPhi ρ y = (log 2 + binEntropy ρ - binEntropy y) / 2 := by
  intro y
  have h1ρ : 0 < 1 - ρ := by linarith
  have hsq : √(ρ * (1 - ρ)) ^ 2 = ρ * (1 - ρ) := sq_sqrt (by positivity)
  have hsqrt_lt : √(ρ * (1 - ρ)) < 1 / 2 := by
    rw [sqrt_lt' (by norm_num)]; nlinarith
  have hy0 : 0 < y := sub_pos.2 hsqrt_lt
  have h1y : 0 < 1 - y := by
    dsimp only [y]
    linarith [sqrt_nonneg (ρ * (1 - ρ))]
  have hdisc0 : (1 - 2 * ρ) ^ 2 - 4 * y * (1 - y) = 0 := by
    dsimp only [y]; linear_combination 4 * hsq
  have hr : ksTailRoot ρ y = √(y / (1 - y)) := by
    rw [ksTailRoot, hdisc0, sqrt_zero, add_zero]
    have h12ρ : 0 < 1 - 2 * ρ := by linarith
    refine (sqrt_eq_iff_eq_sq (by positivity) (div_nonneg h12ρ.le (by positivity))).2 ?_ |>.symm
    rw [div_pow]
    field_simp [h1y.ne']
    linarith [hdisc0]
  have hr_sq : ksTailRoot ρ y ^ 2 = y / (1 - y) := by rw [hr, sq_sqrt (by positivity)]
  have h2 : 2 * √(y * (1 - y)) = 1 - 2 * ρ := by
    rw [← sqrt_sq (show 0 ≤ 2 * √(y * (1 - y)) by positivity), mul_pow, sq_sqrt (by positivity),
      show 2 ^ 2 * (y * (1 - y)) = (1 - 2 * ρ) ^ 2 by linarith [hdisc0], sqrt_sq (by linarith)]
  have hcross : ksTailRoot ρ y = √(y * (1 - y)) / (1 - y) := by
    rw [hr, sqrt_div hy0.le, sqrt_mul hy0.le, div_eq_div_iff (sqrt_pos.2 h1y).ne' h1y.ne',
      mul_assoc, mul_self_sqrt h1y.le]
  have h1pr_sq : (1 + ksTailRoot ρ y) ^ 2 = 2 * (1 - ρ) / (1 - y) := by
    rw [show (1 + ksTailRoot ρ y) ^ 2 = 1 + 2 * ksTailRoot ρ y + ksTailRoot ρ y ^ 2 by ring,
      hr_sq, hcross]
    field_simp [h1y.ne']
    linarith [h2]
  have h1mr_sq : (1 - ksTailRoot ρ y) ^ 2 = 2 * ρ / (1 - y) := by
    rw [show (1 - ksTailRoot ρ y) ^ 2 = 1 - 2 * ksTailRoot ρ y + ksTailRoot ρ y ^ 2 by ring,
      hr_sq, hcross]
    field_simp [h1y.ne']
    linarith [h2]
  obtain ⟨_, hrpos, hrle, _⟩ := ksTailRoot_props hρ0 hρ hy0.le le_rfl
  have h1pr : 0 < 1 + ksTailRoot ρ y := by linarith
  have h1mr : 0 < 1 - ksTailRoot ρ y := by linarith
  have hl1 : log (1 + ksTailRoot ρ y) = (log 2 + log (1 - ρ) - log (1 - y)) / 2 := by
    have := congrArg log h1pr_sq
    rw [log_pow, Nat.cast_ofNat, log_div (by positivity) h1y.ne',
      log_mul two_ne_zero h1ρ.ne'] at this
    linarith
  have hl2 : log (1 - ksTailRoot ρ y) = (log 2 + log ρ - log (1 - y)) / 2 := by
    have := congrArg log h1mr_sq
    rw [log_pow, Nat.cast_ofNat, log_div (by positivity) h1y.ne',
      log_mul two_ne_zero hρ0.ne'] at this
    linarith
  have hlr : log (ksTailRoot ρ y) = (log y - log (1 - y)) / 2 := by
    rw [hr, log_sqrt (by positivity), log_div hy0.ne' h1y.ne']
  rw [ksTailPhi, hl1, hl2, hlr, binEntropy_eq, binEntropy_eq]
  ring

/-- Strict entropy ball bound: for `0 < w` and `2 w ≤ n`, `∑_{j ≤ w} C(n, j) < exp (n h(w / n))`. -/
private theorem sum_choose_lt_exp_mul_binEntropy {n w : ℕ} (hw0 : 0 < w) (hwn : 2 * w ≤ n) :
    (∑ j ∈ range (w + 1), (n.choose j : ℝ)) < exp (n * binEntropy (w / n)) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hα0 : 0 < (w : ℝ) / n := div_pos (Nat.cast_pos.2 hw0) hn0
  have hαhalf : (w : ℝ) / n ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hn0 two_pos]; exact_mod_cast (by omega : w * 2 ≤ 1 * n)
  have h1α : 0 < 1 - (w : ℝ) / n := by linarith
  set α : ℝ := w / n
  have hE : 0 < exp (n * binEntropy α) := exp_pos _
  rw [← div_lt_one hE, sum_div]
  have hterm_le : ∀ j ∈ range (w + 1),
      (n.choose j : ℝ) / exp (n * binEntropy α) ≤ (n.choose j : ℝ) * α ^ j * (1 - α) ^ (n - j) := by
    intro j hj
    have hjw : j ≤ w := Nat.lt_succ_iff.1 (mem_range.1 hj)
    have hjn : j ≤ n := by omega
    have hlog : log α ≤ log (1 - α) := log_le_log hα0 (by linarith)
    have hnj : ((n - j : ℕ) : ℝ) = n - j := by rw [Nat.cast_sub hjn]
    have hpos : 0 < α ^ j * (1 - α) ^ (n - j) := by positivity
    rw [div_eq_mul_inv, ← exp_neg, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [← log_le_log_iff (exp_pos _) hpos, log_exp, log_mul (by positivity) (by positivity),
      log_pow, log_pow, hnj, binEntropy_eq]
    have hjα : (j : ℝ) ≤ α * n := by
      dsimp only [α]; rw [div_mul_cancel₀ _ hn0.ne']; exact_mod_cast hjw
    nlinarith [mul_nonneg (sub_nonneg.2 hjα) (sub_nonneg.2 hlog)]
  calc ∑ j ∈ range (w + 1), (n.choose j : ℝ) / exp (n * binEntropy α)
      ≤ ∑ j ∈ range (w + 1), (n.choose j : ℝ) * α ^ j * (1 - α) ^ (n - j) := sum_le_sum hterm_le
    _ < ∑ j ∈ range (n + 1), (n.choose j : ℝ) * α ^ j * (1 - α) ^ (n - j) := by
        refine sum_lt_sum_of_subset (range_subset_range.2 (by omega))
          (mem_range.2 (Nat.lt_succ_self n)) (by rw [mem_range]; omega) ?_
          (fun _ _ _ => by positivity)
        simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
        positivity
    _ = ∑ m ∈ range (n + 1), α ^ m * (1 - α) ^ (n - m) * (n.choose m : ℝ) :=
        sum_congr rfl fun j _ => by ring
    _ = 1 := by
        have := (add_pow α (1 - α) n).symm
        simpa only [add_sub_cancel, one_pow] using this

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Markov's inequality for `|f| ^ p` (`p > 0`): `Pr[T ≤ |f|] ≤ (𝔼 |f| ^ p) / T ^ p`. -/
private theorem dens_ge_le_div_rpow {f : (ι → Bool) → ℝ} {p T : ℝ} (hp : 0 < p) (hT : 0 < T) :
    (dens ({x : ι → Bool | T ≤ |f x|} : Finset _) : ℝ) ≤ (𝔼 x, |f x| ^ p) / T ^ p := by
  classical
  have hmark := Fintype.mul_dens_filter_le_expect (f := fun x => |f x| ^ p)
    (fun _ => rpow_nonneg (abs_nonneg _) p) (T ^ p)
  have hsub : ({x : ι → Bool | T ≤ |f x|} : Finset _) ⊆
      ({x : ι → Bool | T ^ p ≤ |f x| ^ p} : Finset _) := fun x hx => by
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact rpow_le_rpow hT.le hx hp.le
  have hdens_le : (dens ({x : ι → Bool | T ≤ |f x|} : Finset _) : ℝ) ≤
      (dens ({x : ι → Bool | T ^ p ≤ |f x| ^ p} : Finset _) : ℝ) := by
    exact_mod_cast dens_le_dens hsub
  rw [le_div_iff₀ (rpow_pos_of_pos hT p), mul_comm]
  exact (mul_le_mul_of_nonneg_left hdens_le (rpow_nonneg hT.le p)).trans hmark

/-- **Kirshner–Samorodnitsky upper tail bound** [KirshnerSamorodnitsky2021, Theorem 1.5]: for
`0 < w`, `2 w ≤ |ι|`, every nonzero polynomial `f ∈ lowDegree ℝ ι w`, and every `0 ≤ y ≤ 1 / 2`,
`Pr[|f| ≥ ‖f‖₂ exp (|ι| (ksTau (w / |ι|) y - h(w / |ι|) / 2))] ≤ exp (|ι| (h(y) - log 2))`.

As printed in [KirshnerSamorodnitsky2021, Theorem 1.5], the `≥` event fails at `w = 0, y = 0`
(`f ≡ 1` has probability `1 > 2 ^ (-n)`) and at `f = 0` (threshold `0` has probability `1`). -/
theorem dens_ge_le_exp_binEntropy_sub_log_two {w : ℕ} (hw0 : 0 < w)
    (hwn : 2 * w ≤ Fintype.card ι) {f : (ι → Bool) → ℝ} (hf : f ∈ lowDegree ℝ ι w) (hf0 : f ≠ 0)
    {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2) :
    (dens ({x | lpNorm 2 f * exp (Fintype.card ι * (ksTau (w / Fintype.card ι) y -
        binEntropy (w / Fintype.card ι) / 2)) ≤ |f x|} : Finset (ι → Bool)) : ℝ) ≤
      exp (Fintype.card ι * (binEntropy y - log 2)) := by
  classical
  set n := Fintype.card ι
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  set ρ : ℝ := w / n
  have hρ0 : 0 < ρ := div_pos (Nat.cast_pos.2 hw0) hn0
  have hρle : ρ ≤ 1 / 2 := by
    dsimp only [ρ]
    rw [div_le_div_iff₀ hn0 two_pos]
    exact_mod_cast (by omega : w * 2 ≤ 1 * n)
  have hNpos : 0 < lpNorm 2 f := by
    rw [lpNorm_two]
    exact sqrt_pos.2 (Fintype.expect_sq_pos hf0)
  -- Case 1: Chebyshev region `1 / 2 - √(ρ (1 - ρ)) ≤ y` (includes `ρ = 1 / 2` and `y > 0`)
  by_cases hcheb : 1 / 2 - √(ρ * (1 - ρ)) ≤ y
  · have htau : ksTau ρ y = (log 2 + binEntropy ρ - binEntropy y) / 2 := by
      rcases hcheb.eq_or_lt with rfl | hgt
      · rcases hρle.eq_or_lt with hρhalf | hρlt
        · have hsq : √(ρ * (1 - ρ)) = 1 / 2 := by
            rw [hρhalf, show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num,
              sqrt_sq (by norm_num)]
          rw [hsq, sub_self, hρhalf]
          simp [ksTau, ksTailExponent, binEntropy_two_inv, binEntropy_zero]
        · simp only [ksTau, le_rfl, ↓reduceIte]
          rw [ksTailExponent_eq_ksTailPhi hρ0 hρlt hy0 le_rfl, ksTailPhi_endpoint hρ0 hρlt]
      · simp only [ksTau, not_le.2 hgt, ↓reduceIte]
    rw [htau]
    set T := lpNorm 2 f * exp (n * ((log 2 + binEntropy ρ - binEntropy y) / 2 - binEntropy ρ / 2))
    have hTpos : 0 < T := by positivity
    refine (dens_ge_le_div_rpow (p := 2) two_pos hTpos).trans_eq ?_
    have hsq_eq : 𝔼 x, |f x| ^ (2 : ℝ) = lpNorm 2 f ^ 2 := by
      simp_rw [rpow_two, sq_abs]
      exact (lpNorm_two_sq f).symm
    have hT2 : T ^ (2 : ℝ) = lpNorm 2 f ^ 2 * exp (n * (log 2 - binEntropy y)) := by
      dsimp only [T]
      rw [rpow_two, mul_pow, ← exp_natCast_mul]
      congr 2
      push_cast
      ring
    rw [hsq_eq, hT2, div_mul_eq_div_div, div_self (sq_pos_of_pos hNpos).ne', one_div, ← exp_neg]
    congr 1
    ring
  -- Now `y < 1 / 2 - √(ρ (1 - ρ))`, so necessarily `ρ < 1 / 2`
  push Not at hcheb
  have hρ : ρ < 1 / 2 := by
    refine hρle.lt_of_ne fun h => ?_
    rw [h, show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num, sqrt_sq (by norm_num),
      sub_self] at hcheb
    linarith
  simp only [ksTau, hcheb.le, ↓reduceIte]
  -- Case 2: `y = 0`, where the event is empty by Cauchy–Schwarz + strict entropy ball bound
  rcases hy0.eq_or_lt with rfl | hypos
  · have hT0 : ksTailExponent ρ 0 = binEntropy ρ := by simp [ksTailExponent]
    rw [hT0]
    have hempty : ({x : ι → Bool | lpNorm 2 f * exp (n * (binEntropy ρ - binEntropy ρ / 2)) ≤
        |f x|} : Finset _) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      have hdeg := mem_lowDegree_iff_fourierCoeff_eq_zero.1 hf
      let W : Finset (Finset ι) := univ.filter fun S => #S ≤ w
      have hfexp : f x = ∑ S ∈ W, fourierCoeff f S * chi ℝ S x := by
        rw [← sum_fourierCoeff_mul_chi f x]
        refine (sum_subset (subset_univ W) fun S _ hSW => ?_).symm
        have hgt : w < #S := not_le.1 (by simpa [W] using hSW)
        rw [hdeg S hgt, zero_mul]
      have habs : |f x| ≤ ∑ S ∈ W, |fourierCoeff f S| := by
        rw [hfexp]
        refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun S _ => ?_)
        rw [abs_mul, abs_chi, mul_one]
      have hcs := Real.sum_mul_le_sqrt_mul_sqrt W (fun _ => (1 : ℝ)) (fun S => |fourierCoeff f S|)
      simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs
      have hsum_sq : ∑ S ∈ W, fourierCoeff f S ^ 2 ≤ lpNorm 2 f ^ 2 := by
        rw [lpNorm_two_sq, expect_sq_eq_sum_fourierCoeff_sq]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ W) fun _ _ _ => sq_nonneg _
      have hWcard : (#W : ℝ) = ∑ j ∈ range (w + 1), (n.choose j : ℝ) := by
        have hpart : #W = ∑ j ∈ range (w + 1), n.choose j := by
          have : W = (range (w + 1)).biUnion fun j => (univ : Finset ι).powersetCard j := by
            ext S
            simp only [W, mem_filter, mem_univ, true_and, mem_biUnion, mem_range,
              mem_powersetCard, subset_univ]
            exact ⟨fun h => ⟨#S, Nat.lt_succ_of_le h, rfl⟩, fun ⟨j, hj, hS⟩ => by omega⟩
          rw [this, card_biUnion]
          · refine sum_congr rfl fun j _ => by simp [n]
          · intro i _ j _ hij
            refine Finset.disjoint_left.2 fun S hSi hSj => hij ?_
            rw [← (mem_powersetCard.1 hSi).2, (mem_powersetCard.1 hSj).2]
        exact_mod_cast hpart
      have hball := sum_choose_lt_exp_mul_binEntropy hw0 hwn
      have hfx_lt : |f x| < lpNorm 2 f * exp (n * (binEntropy ρ - binEntropy ρ / 2)) := by
        calc |f x| ≤ √(#W) * √(∑ S ∈ W, fourierCoeff f S ^ 2) := habs.trans hcs
          _ ≤ √(#W) * lpNorm 2 f := by
              gcongr
              exact (sqrt_le_sqrt hsum_sq).trans_eq (sqrt_sq (lpNorm_nonneg 2 f))
          _ < √(exp (n * binEntropy ρ)) * lpNorm 2 f := by
              rw [hWcard]
              exact mul_lt_mul_of_pos_right (sqrt_lt_sqrt (by positivity) hball) hNpos
          _ = lpNorm 2 f * exp (n * (binEntropy ρ - binEntropy ρ / 2)) := by
              rw [mul_comm, ← exp_half]
              congr 2
              ring
      linarith
    rw [hempty, dens_empty, NNRat.cast_zero]
    exact (exp_pos _).le
  -- Case 3: `0 < y < 1 / 2 - √(ρ (1 - ρ))` — explicit `(p, t)` from `r = ksTailRoot ρ y`
  have hy_half : y < 1 / 2 := hcheb.trans_le (sub_le_self _ (sqrt_nonneg _))
  have h1y : 0 < 1 - y := by linarith
  have h1ρ : 0 < 1 - ρ := by linarith
  obtain ⟨_, hrpos, hrle, hquad⟩ := ksTailRoot_props hρ0 hρ hypos.le hcheb.le
  set r := ksTailRoot ρ y
  have hr1 : r < 1 := hrle.trans_lt (by linarith)
  have hdisc_pos : 0 < (1 - 2 * ρ) ^ 2 - 4 * y * (1 - y) := by
    have h2y : 2 * √(ρ * (1 - ρ)) < 1 - 2 * y := by linarith
    have hsq := pow_lt_pow_left₀ h2y (by positivity) two_ne_zero
    rw [mul_pow, sq_sqrt (by positivity)] at hsq
    nlinarith
  have hr_gt_sqrt : y / (1 - y) < r ^ 2 := by
    have hr_gt : (1 - 2 * ρ) / (2 * (1 - y)) < r := by
      dsimp only [r, ksTailRoot]
      exact div_lt_div_of_pos_right (lt_add_of_pos_right _ (sqrt_pos.2 hdisc_pos)) (by positivity)
    -- `(1 - y) r^2 - (1 - 2 ρ) r + y = 0` gives `(1 - y) r^2 - y = r (2 (1 - y) r - (1 - 2 ρ)) > 0`
    have hpos_diff : 0 < 2 * (1 - y) * r - (1 - 2 * ρ) := by
      have := (div_lt_iff₀ (mul_pos two_pos h1y)).1 hr_gt
      linarith
    rw [div_lt_iff₀ h1y]
    nlinarith [hquad, mul_pos hrpos hpos_diff]
  have hlogr_neg : log r < 0 := log_neg hrpos hr1
  have hlogr_pos : 0 < log (1 / r) := by
    rw [log_div one_ne_zero hrpos.ne', log_one, zero_sub]
    linarith
  have hlogy_pos : 0 < log ((1 - y) / y) := log_pos ((one_lt_div hypos).2 (by linarith))
  set p := log ((1 - y) / y) / log (1 / r) with hpdef
  have hp2 : 2 ≤ p := by
    rw [hpdef, le_div_iff₀ hlogr_pos]
    have h1 : (1 / r) ^ 2 < (1 - y) / y := by
      rw [one_div, inv_pow, inv_lt_comm₀ (pow_pos hrpos 2) (div_pos h1y hypos), inv_div]
      exact hr_gt_sqrt
    have h2 := log_lt_log (by positivity) h1
    rw [log_pow, Nat.cast_ofNat] at h2
    linarith
  have hp0 : 0 < p := by linarith
  set t := (1 - r) / (1 + r) with htdef
  have ht0 : 0 < t := div_pos (by linarith) (by linarith)
  have ht1 : t < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hrp : r ^ p = y / (1 - y) := by
    rw [← exp_log (rpow_pos_of_pos hrpos p), log_rpow hrpos, hpdef,
      log_div one_ne_zero hrpos.ne', log_one, zero_sub,
      show log ((1 - y) / y) / -log r * log r = -log ((1 - y) / y) by
        field_simp [hlogr_neg.ne],
      ← log_inv, inv_div, exp_log (div_pos hypos h1y)]
  -- Key exponent identity: `ksMomentExp p ρ t = p * (ksTailExponent ρ y - h(ρ) / 2) + h(y) - log 2`
  have hexp_id : ksMomentExp p ρ t =
      p * (ksTailExponent ρ y - binEntropy ρ / 2) + binEntropy y - log 2 := by
    rw [ksTailExponent_eq_ksTailPhi hρ0 hρ hypos.le hcheb.le, ksMomentExp, ksTailPhi]
    have h1pt : 1 + t = 2 / (1 + r) := by
      rw [htdef]
      field_simp [show 1 + r ≠ 0 by linarith]
      ring
    have h1mt : 1 - t = 2 * r / (1 + r) := by
      rw [htdef]
      field_simp [show 1 + r ≠ 0 by linarith]
      ring
    have havg : ((1 + t) ^ p + (1 - t) ^ p) / 2 = 2 ^ (p - 1) / ((1 + r) ^ p * (1 - y)) := by
      rw [h1pt, h1mt, div_rpow zero_le_two (by linarith), div_rpow (by positivity) (by linarith),
        mul_rpow zero_le_two hrpos.le, hrp]
      have h2p : (2 : ℝ) ^ p = 2 * 2 ^ (p - 1) := by
        rw [← rpow_one_add' zero_le_two (by linarith : 1 + (p - 1) ≠ 0)]
        ring_nf
      have h1rp : (1 + r) ^ p ≠ 0 := by positivity
      field_simp [h1y.ne', h1rp]
      rw [h2p]
      ring
    have hlogH : log (((1 + t) ^ p + (1 - t) ^ p) / 2) =
        (p - 1) * log 2 - p * log (1 + r) - log (1 - y) := by
      rw [havg, log_div (by positivity) (by positivity), log_rpow two_pos,
        log_mul (by positivity) h1y.ne', log_rpow (by linarith : 0 < 1 + r)]
      ring
    have hlogt : log t = log (1 - r) - log (1 + r) := by
      rw [htdef, log_div (by linarith : 1 - r ≠ 0) (by linarith : 1 + r ≠ 0)]
    have hplogr : p * log r = log y - log (1 - y) := by
      have := congrArg log hrp
      rwa [log_rpow hrpos, log_div hypos.ne' h1y.ne'] at this
    have hHy : binEntropy y = -(y * (p * log r)) - log (1 - y) := by
      rw [hplogr, binEntropy_eq]
      ring
    rw [hlogH, hlogt, hHy]
    ring
  -- Markov's inequality on `|f| ^ p` with `expect_abs_rpow_le_exp_ksMomentExp_of_lowDegree`
  set T := lpNorm 2 f * exp (n * (ksTailExponent ρ y - binEntropy ρ / 2))
  have hTpos : 0 < T := by positivity
  have hmom := expect_abs_rpow_le_exp_ksMomentExp_of_lowDegree hp2 ht0 ht1 (by omega) hf
  rw [← lpNorm_two_sq f, ← rpow_natCast (lpNorm 2 f) 2, ← rpow_mul (lpNorm_nonneg 2 f),
    Nat.cast_ofNat, mul_div_cancel₀ p two_ne_zero] at hmom
  have hTp : T ^ p = lpNorm 2 f ^ p * exp (n * (p * (ksTailExponent ρ y - binEntropy ρ / 2))) := by
    dsimp only [T]
    rw [mul_rpow hNpos.le (exp_pos _).le, ← exp_mul]
    congr 2
    ring
  refine (dens_ge_le_div_rpow hp0 hTpos).trans ?_
  refine (div_le_div_of_nonneg_right hmom (rpow_nonneg hTpos.le p)).trans_eq ?_
  rw [hTp, hexp_id,
    show n * (p * (ksTailExponent ρ y - binEntropy ρ / 2) + binEntropy y - log 2) =
      n * (p * (ksTailExponent ρ y - binEntropy ρ / 2)) + n * (binEntropy y - log 2) by ring,
    exp_add, ← mul_assoc,
    mul_div_cancel_left₀ _ (mul_pos (rpow_pos_of_pos hNpos p) (exp_pos _)).ne']

/-- **Strict-event Kirshner–Samorodnitsky upper tail bound**
[KirshnerSamorodnitsky2021, Theorem 1.5] [Saglam2027, Appendix A]: for `0 < w`, `2 w < |ι|`, every
`f ∈ lowDegree ℝ ι w` (including `f = 0`), and every `0 ≤ y ≤ 1 / 2 - √((w / |ι|) (1 - w / |ι|))`,
`Pr[|f| > ‖f‖₂ exp (|ι| (ksTailExponent (w / |ι|) y - h(w / |ι|) / 2))] ≤`
`exp (|ι| (h(y) - log 2))`. -/
theorem dens_gt_le_exp_binEntropy_sub_log_two {w : ℕ} (hw0 : 0 < w)
    (hwn : 2 * w < Fintype.card ι) {f : (ι → Bool) → ℝ} (hf : f ∈ lowDegree ℝ ι w)
    {y : ℝ} (hy0 : 0 ≤ y)
    (hy : y ≤ 1 / 2 - √((w : ℝ) / Fintype.card ι * (1 - (w : ℝ) / Fintype.card ι))) :
    (dens ({x | lpNorm 2 f * exp (Fintype.card ι * (ksTailExponent (w / Fintype.card ι) y -
        binEntropy (w / Fintype.card ι) / 2)) < |f x|} : Finset (ι → Bool)) : ℝ) ≤
      exp (Fintype.card ι * (binEntropy y - log 2)) := by
  classical
  by_cases hf0 : f = 0
  · subst hf0
    have hempty : ({x : ι → Bool | lpNorm 2 (0 : (ι → Bool) → ℝ) *
        exp (Fintype.card ι * (ksTailExponent (w / Fintype.card ι) y -
          binEntropy (w / Fintype.card ι) / 2)) < |(0 : (ι → Bool) → ℝ) x|} : Finset _) = ∅ := by
      ext x
      have h0 : lpNorm 2 (0 : (ι → Bool) → ℝ) = 0 := by
        simp [lpNorm_two]
      simp [h0]
    rw [hempty, dens_empty, NNRat.cast_zero]
    exact (exp_pos _).le
  · have hge := dens_ge_le_exp_binEntropy_sub_log_two hw0 (by omega) hf hf0 hy0
      (hy.trans (sub_le_self _ (sqrt_nonneg _)))
    simp only [ksTau, hy, ↓reduceIte] at hge
    refine le_trans ?_ hge
    exact_mod_cast dens_le_dens fun x hx => by
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      exact hx.le

end TailBound

/-! ### Checked nonvacuous instances and boundary control -/

/-- Nonvacuous instance of the third-moment bound on a degree-1 linear form over 3 bits
(`w = 1, n = 3`). -/
private example :
    let f : (Fin 3 → Bool) → ℝ := chi ℝ {0} + chi ℝ {1} + chi ℝ {2}
    𝔼 x, |f x| ^ 3 ≤
      (𝔼 x, f x ^ 2) ^ (3 / 2 : ℝ) *
        exp ((3 : ℕ) *
          (binEntropy ((1 : ℕ) / (3 : ℕ)) / 2 - ksGamma ((1 : ℕ) / (3 : ℕ)))) := by
  have h0 : chi ℝ ({0} : Finset (Fin 3)) ∈ lowDegree ℝ (Fin 3) 1 := by
    simpa only [card_singleton] using chi_mem_lowDegree (F := ℝ) ({0} : Finset (Fin 3))
  have h1 : chi ℝ ({1} : Finset (Fin 3)) ∈ lowDegree ℝ (Fin 3) 1 := by
    simpa only [card_singleton] using chi_mem_lowDegree (F := ℝ) ({1} : Finset (Fin 3))
  have h2 : chi ℝ ({2} : Finset (Fin 3)) ∈ lowDegree ℝ (Fin 3) 1 := by
    simpa only [card_singleton] using chi_mem_lowDegree (F := ℝ) ({2} : Finset (Fin 3))
  have hdeg : (chi ℝ ({0} : Finset (Fin 3)) + chi ℝ {1} + chi ℝ {2}) ∈
      lowDegree ℝ (Fin 3) 1 :=
    Submodule.add_mem _ (Submodule.add_mem _ h0 h1) h2
  simpa only [Fintype.card_fin] using
    expect_abs_pow_three_le_of_lowDegree (ι := Fin 3) (w := 1) (by omega) (by decide) hdeg

/-- Boundary control explaining why `0 < w` is necessary for the `≥` event in Theorem 1.5:
for the degree-0 constant function `f ≡ 1` on `n = 1` bit and `y = 0`, the `≥` event has density
`1`, which strictly exceeds `exp (1 * (h(0) - log 2)) = 1 / 2`. -/
private example :
    let f : (Fin 1 → Bool) → ℝ := fun _ => 1
    exp ((1 : ℕ) * (binEntropy 0 - log 2)) <
      (dens ({x | lpNorm 2 f * exp ((1 : ℕ) * (ksTau 0 0 - binEntropy 0 / 2)) ≤ |f x|} :
        Finset (Fin 1 → Bool)) : ℝ) := by
  intro f
  have hnorm : lpNorm 2 f = 1 := by simp [lpNorm_two, f]
  have htau : ksTau 0 0 = 0 := by simp [ksTau, ksTailExponent]
  rw [hnorm, htau, binEntropy_zero]
  simp only [Nat.cast_one, one_mul, zero_div, sub_self, mul_zero, exp_zero, mul_one, f,
    abs_one, le_refl, filter_true, dens_univ, NNRat.cast_one, zero_sub, exp_neg, exp_log two_pos]
  norm_num

end Cslib.BitString
