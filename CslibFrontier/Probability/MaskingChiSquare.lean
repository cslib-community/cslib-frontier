/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Privacy.DifferentialPrivacy.PairwiseClose
public import CslibFrontier.Probability.ShiftMixture
public import Mathlib.MeasureTheory.Integral.Prod
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Foundations.MeasureTheory.Constructions.PiWithDensity
import CslibFrontier.Foundations.MeasureTheory.Integral.Pi
import CslibFrontier.Foundations.Probability.Gaussian.PiDensity
import CslibFrontier.Privacy.DifferentialPrivacy.Gaussian
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Two-share masking over a finite group: a Rényi order-2 bound

Over a finite additive group `G` (a bit: `ZMod 2`; a byte: `Fin 8 → ZMod 2`), a secret `x` is
split into the shares `(r, x - r)` (reconstructing `(x - r) + r = x`) with a mask `r` that is
uniform and drawn afresh for every trace.
Share 1 with value `b` leaks with density `f b`, share 2 with density `g b`, independently given
the shares, so a trace has the density `p_x = |G|⁻¹ ∑ r, f r ⊗ g (x - r)`
(`Cslib.Probability.maskDensity`). This file bounds the Rényi divergence of order 2 between the
masked laws of two secrets, which is what pairwise closeness (`Cslib.Privacy.PairwiseClose`) and
the guessing bounds built on it consume, through the order-2 conversion
`Cslib.Privacy.measure_le_of_lintegral_sq_le` ([Mironov2017], §IV, Proposition 3, at `α = 2`).
`Probability/BooleanMasking` gives the Hellinger form for a bit.

**No field-size factor.** Since `r ↦ x - r` is a bijection, the mean density `f̄` drops out of
`p_x - p_{x'} = |G|⁻¹ ∑ r, (f r - f̄)(g (x - r) - g (x' - r))`, and the Cauchy–Schwarz inequality
over the mask gives `(p_x - p_{x'})² ≤ 4 V_f V_g` with the share variances
`V_f = |G|⁻¹ ∑ r, (f r - f̄)²` (`Cslib.Probability.sq_maskDensity_sub_le`). Over `(ZMod 2)^n`,
Parseval's identity identifies `V_f` with the sum of the squared nonconstant Walsh–Fourier
coefficients of `r ↦ f r` (over a finite abelian group, with the sum of the squared moduli of its
nonconstant Fourier coefficients), so this is the Fourier bound written without characters or
commutativity; `|G|` never appears. Given a positive lower bound
`F ⊗ H ≤ p_{x'}`, the second moment of the density of `x` with respect to that of `x'` is then at
most `1 + 4 (∫ V_f / F)(∫ V_g / H)` (`Cslib.Probability.integral_sq_div_maskDensity_le`).

**Gaussian shares.** A trace is `d` samples, and sample `k` of trace `j` is
`ℓ₁ j r k + ℓ₂ j (x - r) k` plus Gaussian noise of variance `v ≥ σsq > 0`, independent across
samples and traces: both shares add to the same samples, as in parallel hardware (separate samples
are the case of disjoint supports). As in `Probability/BooleanMasking`, the noise is split as
`v/2 + v/2`, and the sum is a measurable function of the pair, so closeness of the pair laws gives
closeness of the trace laws. For the pair:
* Jensen's inequality for `exp` bounds the masked density below by the product of the Gaussians at
  the mean leakages `ℓ̄ᵢ`, damped by `exp (-(V₁ + V₂) / (2 w))`, `Vᵢ` the variance of `ℓᵢ` over a
  uniform share (geometric mean ≤ arithmetic mean);
* completing the square, `∫ φ_a φ_b / φ_c = exp (⟨a - c, b - c⟩ / w)`, which bounds each share
  term by `exp (A² / (2 w)) (exp (A² / w) - 1)` when every `ℓ r` is within `A` of `ℓ̄`.
Every test record of `N` traces is then `(N c + log (1 / δ), δ)`-pairwise close over all secrets,
`c = 4 β₁ β₂`, `βᵢ = exp (Aᵢ² / σsq) (exp (2 Aᵢ² / σsq) - 1)`
(`Cslib.Probability.pairwiseClose_pi_gaussianMixture_mask`). For small `Aᵢ² / σsq` this is
`c ≈ 16 A₁² A₂² / σsq²`. For a bit whose share leakages are at distance `a`, `A = a / 2` and
`c ≈ a₁² a₂² / σsq²`, against `a² / σsq` per unmasked trace
(`Cslib.Privacy.pairwiseClose_pi_gaussianReal`).

**What the model excludes**, as in `Probability/BooleanMasking`: leakage of terms that depend on
both shares jointly (glitches, transitions, coupling), and non-uniform or reused masks. Correlated
noise is meant to enter through a white-floor decomposition plus closeness under extra independent
noise, not here.

## Main definitions

* `Cslib.Probability.maskDensity`: the leakage density of a masked secret over a finite group.
* `Cslib.Probability.shareVariance`: the variance of a share's leakage densities over a uniform
  share.

## Main results

* `Cslib.Probability.sq_maskDensity_sub_le`: `(p_x - p_{x'})² ≤ 4 V_f V_g`.
* `Cslib.Probability.integral_sq_div_maskDensity_le`: the order-2 moment from a lower bound.
* `Cslib.Probability.pairwiseClose_pi_gaussianMixture_mask`: masked Gaussian traces are pairwise
  close.

## References

* [Mironov2017]
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

variable {G : Type*} [AddGroup G] [Fintype G]

/-! ### The masked density and the share variance -/

section Abstract

variable {X Y : Type*}

/-- **The leakage density of a masked secret.** Over a finite additive group `G`, the secret `x`
is split into the shares `(r, x - r)` (reconstructing `(x - r) + r = x`) with `r` uniform. Share 1
with value `b` leaks with density `f b`, share 2 with value `b` with density `g b`, independently,
so the leakage pair `(y, z)` has density `|G|⁻¹ ∑ r, f r y · g (x - r) z`. -/
@[expose] noncomputable def maskDensity (f : G → X → ℝ) (g : G → Y → ℝ) (x : G) (z : X × Y) : ℝ :=
  (Fintype.card G : ℝ)⁻¹ * ∑ r, f r z.1 * g (x - r) z.2

omit [AddGroup G] in
/-- **The share variance** `|G|⁻¹ ∑ r, (f r y - f̄ y)²` of the leakage densities over a uniform
share, where `f̄ = |G|⁻¹ ∑ r, f r` is their mean. Over `(ZMod 2)^n`, Parseval's identity
identifies this with the sum of the squares of the nonconstant Walsh–Fourier coefficients of
`r ↦ f r y` (over a finite abelian group, of the squared moduli of the nonconstant Fourier
coefficients). For empty `G` it is `0`, by the convention `0⁻¹ = 0`. -/
@[expose] noncomputable def shareVariance (f : G → X → ℝ) (y : X) : ℝ :=
  (Fintype.card G : ℝ)⁻¹ * ∑ r, (f r y - (Fintype.card G : ℝ)⁻¹ * ∑ s, f s y) ^ 2

omit [AddGroup G] in
/-- The share variance is nonnegative. -/
theorem shareVariance_nonneg (f : G → X → ℝ) (y : X) : 0 ≤ shareVariance f y :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- **The difference of two masked densities** is bounded by the share variances:
`(p_x - p_{x'})² ≤ 4 V_f · V_g`, whatever the group. The term of the mean `f̄` cancels, since
`r ↦ x - r` is a bijection, and the Cauchy–Schwarz inequality over the mask does the rest. -/
theorem sq_maskDensity_sub_le (f : G → X → ℝ) (g : G → Y → ℝ) (x x' : G) (z : X × Y) :
    (maskDensity f g x z - maskDensity f g x' z) ^ 2 ≤
      4 * shareVariance f z.1 * shareVariance g z.2 := by
  set c := (Fintype.card G : ℝ)⁻¹
  set fb := c * ∑ s, f s z.1
  set gb := c * ∑ s, g s z.2
  have hsum (x : G) (h : G → ℝ) : ∑ r, h (x - r) = ∑ s, h s := (Equiv.subLeft x).sum_comp h
  have hd : maskDensity f g x z - maskDensity f g x' z =
      c * ∑ r, (f r z.1 - fb) * (g (x - r) z.2 - g (x' - r) z.2) := by
    simp only [maskDensity, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hsum x fun s => g s z.2, hsum x' fun s => g s z.2, mul_sub]
    ring
  have hg : ∑ r, (g (x - r) z.2 - g (x' - r) z.2) ^ 2 ≤ 4 * ∑ s, (g s z.2 - gb) ^ 2 := by
    calc ∑ r, (g (x - r) z.2 - g (x' - r) z.2) ^ 2
        ≤ ∑ r, (2 * (g (x - r) z.2 - gb) ^ 2 + 2 * (g (x' - r) z.2 - gb) ^ 2) :=
          Finset.sum_le_sum fun r _ => by
            nlinarith [sq_nonneg (g (x - r) z.2 + g (x' - r) z.2 - 2 * gb)]
      _ = 4 * ∑ s, (g s z.2 - gb) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            hsum x fun s => (g s z.2 - gb) ^ 2, hsum x' fun s => (g s z.2 - gb) ^ 2]
          ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun r => f r z.1 - fb)
    fun r => g (x - r) z.2 - g (x' - r) z.2
  rw [hd, mul_pow]
  calc c ^ 2 * (∑ r, (f r z.1 - fb) * (g (x - r) z.2 - g (x' - r) z.2)) ^ 2
      ≤ c ^ 2 * ((∑ r, (f r z.1 - fb) ^ 2) * (4 * ∑ s, (g s z.2 - gb) ^ 2)) :=
        mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_left hg
          (Finset.sum_nonneg fun _ _ => sq_nonneg _))) (sq_nonneg c)
    _ = 4 * shareVariance f z.1 * shareVariance g z.2 := by
        simp only [shareVariance, c, fb, gb]; ring

variable [MeasurableSpace X] [MeasurableSpace Y] {ρ₁ : Measure X} {ρ₂ : Measure Y}
  [SigmaFinite ρ₁] [SigmaFinite ρ₂] {f : G → X → ℝ} {g : G → Y → ℝ}

omit [SigmaFinite ρ₁] [SigmaFinite ρ₂] in
/-- The masked density is integrable when the share densities are. -/
theorem integrable_maskDensity (hf : ∀ r, Integrable (f r) ρ₁) (hg : ∀ r, Integrable (g r) ρ₂)
    (x : G) : Integrable (maskDensity f g x) (ρ₁.prod ρ₂) :=
  (integrable_finsetSum _ fun r _ => (hf r).mul_prod (hg (x - r))).const_mul _

/-- The masked density has integral `1` when the share densities do (integrability follows, since
a nonintegrable function has Bochner integral `0`). -/
theorem integral_maskDensity (hf1 : ∀ r, ∫ y, f r y ∂ρ₁ = 1) (hg1 : ∀ r, ∫ z, g r z ∂ρ₂ = 1)
    (x : G) : ∫ z, maskDensity f g x z ∂(ρ₁.prod ρ₂) = 1 := by
  simp only [maskDensity]
  rw [integral_const_mul, integral_finsetSum _ fun r _ =>
    (integrable_of_integral_eq_one (hf1 r)).mul_prod (integrable_of_integral_eq_one (hg1 (x - r)))]
  simp only [integral_prod_mul, hf1, hg1, mul_one, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  exact inv_mul_cancel₀ (by simp)

omit [MeasurableSpace X] [MeasurableSpace Y] in
/-- The masked density is nonnegative when the share densities are. -/
theorem maskDensity_nonneg (hf0 : ∀ r, 0 ≤ f r) (hg0 : ∀ r, 0 ≤ g r) (x : G) :
    0 ≤ maskDensity f g x := fun z =>
  mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ => mul_nonneg (hf0 r _) (hg0 _ _))

/-- **The Rényi order-2 moment of a masked secret.** Let the share densities be probability
densities, and let `F ⊗ H` be a positive lower bound of the masked density of `x'`. Then the second
moment of the density of `x` with respect to that of `x'` is at most
`1 + 4 (∫ V_f / F) (∫ V_g / H)`, with the share variances `V_f`, `V_g` of `shareVariance`: the
chi-square divergence is at most the product of the two shares' terms, with no factor depending on
the size of `G`. -/
theorem integral_sq_div_maskDensity_le
    (hf1 : ∀ r, ∫ y, f r y ∂ρ₁ = 1) (hg1 : ∀ r, ∫ z, g r z ∂ρ₂ = 1) {F : X → ℝ} {H : Y → ℝ}
    (hF : ∀ y, 0 < F y) (hH : ∀ z, 0 < H z)
    (hFi : Integrable (fun y => shareVariance f y / F y) ρ₁)
    (hHi : Integrable (fun z => shareVariance g z / H z) ρ₂) {x x' : G}
    (hlow : ∀ z : X × Y, F z.1 * H z.2 ≤ maskDensity f g x' z) :
    Integrable (fun z => maskDensity f g x z ^ 2 / maskDensity f g x' z) (ρ₁.prod ρ₂) ∧
      ∫ z, maskDensity f g x z ^ 2 / maskDensity f g x' z ∂(ρ₁.prod ρ₂) ≤
        1 + 4 * (∫ y, shareVariance f y / F y ∂ρ₁) * ∫ z, shareVariance g z / H z ∂ρ₂ := by
  have hf (r : G) := integrable_of_integral_eq_one (hf1 r)
  have hg (r : G) := integrable_of_integral_eq_one (hg1 r)
  set p := maskDensity f g x
  set q := maskDensity f g x'
  have hp := integrable_maskDensity (ρ₁ := ρ₁) (ρ₂ := ρ₂) hf hg x
  have hq := integrable_maskDensity (ρ₁ := ρ₁) (ρ₂ := ρ₂) hf hg x'
  have hB : Integrable (fun z : X × Y =>
      4 * (shareVariance f z.1 / F z.1 * (shareVariance g z.2 / H z.2)) + 2 * p z - q z)
      (ρ₁.prod ρ₂) := (((hFi.mul_prod hHi).const_mul 4).add (hp.const_mul 2)).sub hq
  have hpt (z : X × Y) : p z ^ 2 / q z ≤
      4 * (shareVariance f z.1 / F z.1 * (shareVariance g z.2 / H z.2)) + 2 * p z - q z := by
    have hFH : 0 < F z.1 * H z.2 := mul_pos (hF _) (hH _)
    have hq0 : 0 < q z := hFH.trans_le (hlow z)
    have h1 : p z ^ 2 / q z = (p z - q z) ^ 2 / q z + 2 * p z - q z := by
      field_simp; ring
    have h2 : (p z - q z) ^ 2 / q z ≤ (p z - q z) ^ 2 / (F z.1 * H z.2) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hFH (hlow z)
    have h3 : (p z - q z) ^ 2 / (F z.1 * H z.2) ≤
        4 * (shareVariance f z.1 / F z.1 * (shareVariance g z.2 / H z.2)) := by
      rw [div_mul_div_comm, mul_div_assoc', div_le_div_iff_of_pos_right hFH, ← mul_assoc]
      exact sq_maskDensity_sub_le f g x x' z
    linarith
  have hm : AEStronglyMeasurable (fun z => p z ^ 2 / q z) (ρ₁.prod ρ₂) :=
    ((hp.1.aemeasurable.pow_const 2).div hq.1.aemeasurable).aestronglyMeasurable
  have hI : Integrable (fun z => p z ^ 2 / q z) (ρ₁.prod ρ₂) :=
    hB.mono' hm (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _)
        ((mul_pos (hF _) (hH _)).le.trans (hlow z)))]
      exact hpt z)
  refine ⟨hI, (integral_mono hI hB hpt).trans_eq ?_⟩
  rw [integral_sub (f := fun z : X × Y =>
      4 * (shareVariance f z.1 / F z.1 * (shareVariance g z.2 / H z.2)) + 2 * p z)
      (((hFi.mul_prod hHi).const_mul 4).add (hp.const_mul 2)) hq,
    integral_add (f := fun z : X × Y =>
      4 * (shareVariance f z.1 / F z.1 * (shareVariance g z.2 / H z.2)))
      ((hFi.mul_prod hHi).const_mul 4) (hp.const_mul 2), integral_const_mul,
    integral_const_mul, integral_prod_mul (fun y => shareVariance f y / F y)
      (fun z => shareVariance g z / H z), integral_maskDensity hf1 hg1,
    integral_maskDensity hf1 hg1]
  ring

end Abstract

/-! ### Gaussian shares -/

section Gaussian

variable {d : ℕ}

/-- `φ_a φ_b / φ_c = exp ((a - c)(b - c) / w) · φ_{a + b - c}` for Gaussian densities of variance
`w`, by completing the square. -/
private theorem gaussianPDFReal_mul_div (a b c : ℝ) {w : ℝ≥0} (hw : w ≠ 0) (x : ℝ) :
    gaussianPDFReal a w x * gaussianPDFReal b w x / gaussianPDFReal c w x =
      exp ((a - c) * (b - c) / w) * gaussianPDFReal (a + b - c) w x := by
  have hw' : (0 : ℝ) < w := by positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  simp only [gaussianPDFReal]
  real_log

/-- The vector form of `gaussianPDFReal_mul_div`. -/
private theorem gaussProd_mul_div (a b c : Fin d → ℝ) {w : ℝ≥0} (hw : w ≠ 0) (y : Fin d → ℝ) :
    gaussProd a w y * gaussProd b w y / gaussProd c w y =
      exp ((∑ k, (a k - c k) * (b k - c k)) / w) * gaussProd (a + b - c) w y := by
  simp only [gaussProd, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib,
    gaussianPDFReal_mul_div _ _ _ hw, Finset.sum_div, exp_sum, Pi.add_apply, Pi.sub_apply]

/-- `∫ φ_a φ_b / φ_c = exp (⟨a - c, b - c⟩ / w)` for Gaussian vector densities of variance `w`. -/
private theorem integral_gaussProd_mul_div (a b c : Fin d → ℝ) {w : ℝ≥0} (hw : w ≠ 0) :
    ∫ y, gaussProd a w y * gaussProd b w y / gaussProd c w y =
      exp ((∑ k, (a k - c k) * (b k - c k)) / w) := by
  simp only [gaussProd_mul_div a b c hw, integral_const_mul, integral_gaussProd _ hw, mul_one]

/-- The mean of the leakage vectors `ℓ r` over a uniform share. -/
private noncomputable def meanLeak (ℓ : G → Fin d → ℝ) (k : Fin d) : ℝ :=
  (Fintype.card G : ℝ)⁻¹ * ∑ r, ℓ r k

/-- The variance `|G|⁻¹ ∑ r, ‖ℓ r - ℓ̄‖²` of the leakage vectors over a uniform share. -/
private noncomputable def leakVar (ℓ : G → Fin d → ℝ) : ℝ :=
  (Fintype.card G : ℝ)⁻¹ * ∑ r, ∑ k, (ℓ r k - meanLeak ℓ k) ^ 2

/-- The mean square distance to a point is the square distance to the mean plus the variance. -/
private theorem mean_sq_sub (a : G → ℝ) (u : ℝ) :
    (Fintype.card G : ℝ)⁻¹ * ∑ r, (u - a r) ^ 2 =
      (u - (Fintype.card G : ℝ)⁻¹ * ∑ r, a r) ^ 2 +
        (Fintype.card G : ℝ)⁻¹ * ∑ r, (a r - (Fintype.card G : ℝ)⁻¹ * ∑ s, a s) ^ 2 := by
  set c := (Fintype.card G : ℝ)⁻¹
  have hcn : c * Fintype.card G = 1 := inv_mul_cancel₀ (by simp)
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linear_combination (u ^ 2 - c ^ 2 * (∑ r, a r) ^ 2) * hcn

/-- The vector form of `mean_sq_sub`. -/
private theorem mean_sum_sq_sub (ℓ : G → Fin d → ℝ) (y : Fin d → ℝ) :
    (Fintype.card G : ℝ)⁻¹ * ∑ r, ∑ k, (y k - ℓ r k) ^ 2 =
      ∑ k, (y k - meanLeak ℓ k) ^ 2 + leakVar ℓ := by
  have hcomm (F : G → Fin d → ℝ) : (Fintype.card G : ℝ)⁻¹ * ∑ r, ∑ k, F r k =
      ∑ k, (Fintype.card G : ℝ)⁻¹ * ∑ r, F r k := by
    simp only [Finset.mul_sum]; exact Finset.sum_comm
  rw [hcomm, leakVar, hcomm, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => mean_sq_sub (fun r => ℓ r k) (y k)

/-- A Gaussian vector density in exponential form. -/
private theorem gaussProd_eq (m : Fin d → ℝ) (w : ℝ≥0) (y : Fin d → ℝ) :
    gaussProd m w y = (√(2 * π * w))⁻¹ ^ d * exp (-(∑ k, (y k - m k) ^ 2) / (2 * w)) := by
  simp only [gaussProd, gaussianPDFReal, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← exp_sum, neg_div, Finset.sum_neg_distrib,
    Finset.sum_div]

/-- **The geometric-mean lower bound.** By Jensen's inequality for `exp`, the masked density of
Gaussian shares of variance `w` is at least the product of the Gaussians at the mean leakages,
damped by `exp (-(V₁ + V₂) / (2 w))`. -/
private theorem le_maskDensity_gaussProd (ℓ₁ ℓ₂ : G → Fin d → ℝ) (w : ℝ≥0) (x : G)
    (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    exp (-(leakVar ℓ₁ + leakVar ℓ₂) / (2 * w)) * gaussProd (meanLeak ℓ₁) w z.1 *
        gaussProd (meanLeak ℓ₂) w z.2 ≤
      maskDensity (fun r => gaussProd (ℓ₁ r) w) (fun r => gaussProd (ℓ₂ r) w) x z := by
  set c := (Fintype.card G : ℝ)⁻¹
  set K := (√(2 * π * w))⁻¹ ^ d
  set u : G → ℝ := fun r => -(∑ k, (z.1 k - ℓ₁ r k) ^ 2) / (2 * w) +
    -(∑ k, (z.2 k - ℓ₂ (x - r) k) ^ 2) / (2 * w)
  have hc : 0 ≤ c := by positivity
  have hJ := convexOn_exp.map_sum_le (t := Finset.univ) (w := fun _ => c) (p := u)
    (fun _ _ => hc) (by simp [c]) (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hJ
  have hu : c * ∑ r, u r = -(∑ k, (z.1 k - meanLeak ℓ₁ k) ^ 2 + leakVar ℓ₁) / (2 * w) +
      -(∑ k, (z.2 k - meanLeak ℓ₂ k) ^ 2 + leakVar ℓ₂) / (2 * w) := by
    rw [← mean_sum_sq_sub, ← mean_sum_sq_sub,
      ← (Equiv.subLeft x).sum_comp fun s => ∑ k, (z.2 k - ℓ₂ s k) ^ 2]
    simp only [u, Finset.sum_add_distrib, neg_div, Finset.sum_neg_distrib, ← Finset.sum_div,
      Equiv.subLeft_apply]
    ring
  have hrhs : maskDensity (fun r => gaussProd (ℓ₁ r) w) (fun r => gaussProd (ℓ₂ r) w) x z =
      K ^ 2 * (c * ∑ r, exp (u r)) := by
    simp only [maskDensity, gaussProd_eq, u, exp_add, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [hrhs, gaussProd_eq, gaussProd_eq]
  calc exp (-(leakVar ℓ₁ + leakVar ℓ₂) / (2 * w)) *
        (K * exp (-(∑ k, (z.1 k - meanLeak ℓ₁ k) ^ 2) / (2 * w))) *
        (K * exp (-(∑ k, (z.2 k - meanLeak ℓ₂ k) ^ 2) / (2 * w)))
      = K ^ 2 * exp (c * ∑ r, u r) := by
        rw [hu, show ∀ a b e f : ℝ, -(a + e) / (2 * w) + -(b + f) / (2 * w) =
            -(e + f) / (2 * w) + -a / (2 * w) + -b / (2 * w) from fun _ _ _ _ => by ring,
          exp_add, exp_add]
        ring
    _ ≤ K ^ 2 * (c * ∑ r, exp (u r)) := mul_le_mul_of_nonneg_left hJ (by positivity)

private theorem gaussProd_pos (m : Fin d → ℝ) {w : ℝ≥0} (hw : w ≠ 0) (y : Fin d → ℝ) :
    0 < gaussProd m w y :=
  Finset.prod_pos fun _ _ => gaussianPDFReal_pos _ _ _ hw

/-- The share variance is at most the mean square distance to any positive `φ`, so
`V_f / (exp (-L) φ) ≤ exp L · |G|⁻¹ ∑ r, (f r² / φ - 2 f r + φ)`. -/
private theorem shareVariance_div_le {X : Type*} (f : G → X → ℝ) {φ : X → ℝ}
    (hφ : ∀ y, 0 < φ y) (L : ℝ) (y : X) :
    shareVariance f y / (exp (-L) * φ y) ≤
      exp L * ((Fintype.card G : ℝ)⁻¹ * ∑ r, (f r y * f r y / φ y - 2 * f r y + φ y)) := by
  set c := (Fintype.card G : ℝ)⁻¹
  have hV := mean_sq_sub (fun r => f r y) (φ y)
  have hV' : shareVariance f y ≤ c * ∑ r, (φ y - f r y) ^ 2 := by
    simp only [shareVariance]; nlinarith [sq_nonneg (φ y - c * ∑ r, f r y)]
  have hsq (r : G) : (φ y - f r y) ^ 2 / φ y = f r y * f r y / φ y - 2 * f r y + φ y := by
    field_simp [(hφ y).ne']; ring
  rw [div_mul_eq_div_div_swap, div_le_iff₀ (exp_pos _), exp_neg, ← div_eq_mul_inv]
  calc shareVariance f y / φ y ≤ (c * ∑ r, (φ y - f r y) ^ 2) / φ y :=
        div_le_div_of_nonneg_right hV' (hφ y).le
    _ = exp L * (c * ∑ r, (f r y * f r y / φ y - 2 * f r y + φ y)) / exp L := by
        rw [mul_div_cancel_left₀ _ (exp_pos _).ne', mul_div_assoc, Finset.sum_div]
        simp only [hsq]

/-- `leakVar ℓ ≤ A²` when every leakage vector is within `A` of the mean. -/
private theorem leakVar_le (ℓ : G → Fin d → ℝ) {A : ℝ}
    (hA : ∀ r, ∑ k, (ℓ r k - meanLeak ℓ k) ^ 2 ≤ A ^ 2) : leakVar ℓ ≤ A ^ 2 :=
  calc leakVar ℓ ≤ (Fintype.card G : ℝ)⁻¹ * ∑ _r : G, A ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hA r) (by positivity)
    _ = A ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ (by simp), one_mul]

/-- **The share term for Gaussian shares.** If every leakage vector is within `A` of the mean
leakage, the share term of `integral_sq_div_maskDensity_le` with the lower bound of
`le_maskDensity_gaussProd` is at most `exp (A² / (2 w)) (exp (A² / w) - 1)`. The share variance
is at most the mean square distance to the Gaussian at the mean leakage, whose integral against
that Gaussian is `exp (‖ℓ r - ℓ̄‖² / w) - 1` by `integral_gaussProd_mul_div`. -/
private theorem integral_shareVariance_gaussProd_le (ℓ : G → Fin d → ℝ) {w : ℝ≥0} (hw : w ≠ 0)
    {A : ℝ} (hA : ∀ r, ∑ k, (ℓ r k - meanLeak ℓ k) ^ 2 ≤ A ^ 2) :
    Integrable (fun y => shareVariance (fun r => gaussProd (ℓ r) w) y /
        (exp (-leakVar ℓ / (2 * w)) * gaussProd (meanLeak ℓ) w y)) ∧
      ∫ y, shareVariance (fun r => gaussProd (ℓ r) w) y /
          (exp (-leakVar ℓ / (2 * w)) * gaussProd (meanLeak ℓ) w y) ≤
        exp (A ^ 2 / (2 * w)) * (exp (A ^ 2 / w) - 1) := by
  set c := (Fintype.card G : ℝ)⁻¹
  set f : G → (Fin d → ℝ) → ℝ := fun r => gaussProd (ℓ r) w
  set φ := gaussProd (meanLeak ℓ) w
  set E := exp (leakVar ℓ / (2 * w))
  have hφ (y : Fin d → ℝ) : 0 < φ y := gaussProd_pos _ hw y
  have hff' (r : G) : Integrable (fun y => f r y * f r y / φ y) := by
    rw [show (fun y => f r y * f r y / φ y) = _ from funext (gaussProd_mul_div _ _ _ hw)]
    exact (integrable_gaussProd _ _).const_mul _
  have hT (r : G) : Integrable (fun y => f r y * f r y / φ y - 2 * f r y + φ y) :=
    ((hff' r).sub ((integrable_gaussProd _ _).const_mul 2)).add (integrable_gaussProd _ _)
  have hb : Integrable fun y => E * (c * ∑ r, (f r y * f r y / φ y - 2 * f r y + φ y)) :=
    ((integrable_finsetSum _ fun r _ => hT r).const_mul c).const_mul E
  have hpt (y : Fin d → ℝ) : shareVariance f y / (exp (-leakVar ℓ / (2 * w)) * φ y) ≤
      E * (c * ∑ r, (f r y * f r y / φ y - 2 * f r y + φ y)) := by
    simpa only [neg_div] using shareVariance_div_le f hφ (leakVar ℓ / (2 * w)) y
  have hm : Measurable fun y => shareVariance f y / (exp (-leakVar ℓ / (2 * w)) * φ y) :=
    ((Finset.measurable_sum _ fun r _ => ((measurable_gaussProd _ _).sub
      ((Finset.measurable_sum _ fun s _ => measurable_gaussProd _ _).const_mul _)).pow_const
        2).const_mul _).div ((measurable_gaussProd _ _).const_mul _)
  have hI : Integrable fun y => shareVariance f y / (exp (-leakVar ℓ / (2 * w)) * φ y) :=
    hb.mono' hm.aestronglyMeasurable (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (div_nonneg (shareVariance_nonneg f y)
        (mul_pos (exp_pos _) (hφ y)).le)]
      exact hpt y)
  refine ⟨hI, (integral_mono hI hb hpt).trans ?_⟩
  rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun r _ => hT r]
  have hint (r : G) : ∫ y, (f r y * f r y / φ y - 2 * f r y + φ y) =
      exp ((∑ k, (ℓ r k - meanLeak ℓ k) ^ 2) / w) - 1 := by
    rw [integral_add (f := fun y => f r y * f r y / φ y - 2 * f r y)
        ((hff' r).sub ((integrable_gaussProd _ _).const_mul 2)) (integrable_gaussProd _ _),
      integral_sub (hff' r) ((integrable_gaussProd _ _).const_mul 2), integral_const_mul,
      integral_gaussProd_mul_div _ _ _ hw, integral_gaussProd _ hw, integral_gaussProd _ hw]
    simp only [sq]; ring
  have hw' : (0 : ℝ) < w := by positivity
  have hcn : c * Fintype.card G = 1 := inv_mul_cancel₀ (by simp)
  have h0 : 0 ≤ exp (A ^ 2 / w) - 1 := by linarith [one_le_exp (div_nonneg (sq_nonneg A) hw'.le)]
  calc E * (c * ∑ r, ∫ y, (f r y * f r y / φ y - 2 * f r y + φ y))
      ≤ E * (c * ∑ _r : G, (exp (A ^ 2 / w) - 1)) := by
        simp only [hint]
        gcongr with r
        exact hA r
    _ = E * (exp (A ^ 2 / w) - 1) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        linear_combination (E * (exp (A ^ 2 / w) - 1)) * hcn
    _ ≤ exp (A ^ 2 / (2 * w)) * (exp (A ^ 2 / w) - 1) :=
        mul_le_mul_of_nonneg_right (exp_le_exp.2 (by gcongr; exact leakVar_le ℓ hA)) h0

/-- The share term `exp (A² / (2 w)) (exp (A² / w) - 1)` is nonnegative. -/
private theorem shareTerm_nonneg (A : ℝ) (w : ℝ) (hw : 0 ≤ w) :
    0 ≤ exp (A ^ 2 / (2 * w)) * (exp (A ^ 2 / w) - 1) :=
  mul_nonneg (exp_pos _).le (by linarith [one_le_exp (div_nonneg (sq_nonneg A) hw)])

/-- **The Rényi order-2 moment of one masked Gaussian trace** (shares in separate samples, noise
variance `w` per share). If every leakage vector of share `i` is within `Aᵢ` of its mean over a
uniform share, the second moment of the density of `x` with respect to that of `x'` is at most
`1 + 4 β₁ β₂`, `βᵢ = exp (Aᵢ² / (2 w)) (exp (Aᵢ² / w) - 1)`. -/
private theorem integral_sq_div_maskDensity_gaussProd_le (ℓ₁ ℓ₂ : G → Fin d → ℝ) {w : ℝ≥0}
    (hw : w ≠ 0) {A₁ A₂ : ℝ} (h₁ : ∀ r, ∑ k, (ℓ₁ r k - meanLeak ℓ₁ k) ^ 2 ≤ A₁ ^ 2)
    (h₂ : ∀ r, ∑ k, (ℓ₂ r k - meanLeak ℓ₂ k) ^ 2 ≤ A₂ ^ 2) (x x' : G) :
    Integrable (fun z => maskDensity (fun r => gaussProd (ℓ₁ r) w) (fun r => gaussProd (ℓ₂ r) w)
        x z ^ 2 / maskDensity (fun r => gaussProd (ℓ₁ r) w) (fun r => gaussProd (ℓ₂ r) w) x' z)
        (volume.prod volume) ∧
      ∫ z, maskDensity (fun r => gaussProd (ℓ₁ r) w) (fun r => gaussProd (ℓ₂ r) w) x z ^ 2 /
          maskDensity (fun r => gaussProd (ℓ₁ r) w) (fun r => gaussProd (ℓ₂ r) w) x' z
          ∂(volume.prod volume) ≤
        1 + 4 * (exp (A₁ ^ 2 / (2 * w)) * (exp (A₁ ^ 2 / w) - 1)) *
          (exp (A₂ ^ 2 / (2 * w)) * (exp (A₂ ^ 2 / w) - 1)) := by
  obtain ⟨hi₁, hI₁⟩ := integral_shareVariance_gaussProd_le ℓ₁ hw h₁
  obtain ⟨hi₂, hI₂⟩ := integral_shareVariance_gaussProd_le ℓ₂ hw h₂
  obtain ⟨hI, hle⟩ := integral_sq_div_maskDensity_le (ρ₁ := volume) (ρ₂ := volume)
    (fun _ => integral_gaussProd _ hw) (fun _ => integral_gaussProd _ hw)
    (fun y => mul_pos (exp_pos _) (gaussProd_pos _ hw y))
    (fun z => mul_pos (exp_pos _) (gaussProd_pos _ hw z)) hi₁ hi₂ (x := x) (x' := x')
    fun z => by
      refine le_trans (le_of_eq ?_) (le_maskDensity_gaussProd ℓ₁ ℓ₂ w x' z)
      rw [show -(leakVar ℓ₁ + leakVar ℓ₂) / (2 * (w : ℝ)) =
        -leakVar ℓ₁ / (2 * w) + -leakVar ℓ₂ / (2 * w) by ring, exp_add]
      ring
  refine ⟨hI, hle.trans ?_⟩
  have h0 : 0 ≤ ∫ z, shareVariance (fun r => gaussProd (ℓ₂ r) w) z /
      (exp (-leakVar ℓ₂ / (2 * w)) * gaussProd (meanLeak ℓ₂) w z) :=
    integral_nonneg fun z => div_nonneg (shareVariance_nonneg _ z)
      (mul_pos (exp_pos _) (gaussProd_pos _ hw z)).le
  have hβ := shareTerm_nonneg A₁ w w.coe_nonneg
  gcongr

private theorem measurable_maskDensity (ℓ₁ ℓ₂ : G → Fin d → ℝ) (w : ℝ≥0) (x : G) :
    Measurable (maskDensity (fun r => gaussProd (ℓ₁ r) w) (fun r => gaussProd (ℓ₂ r) w) x) :=
  (Finset.measurable_sum _ fun _ _ => ((measurable_gaussProd _ _).comp measurable_fst).mul
    ((measurable_gaussProd _ _).comp measurable_snd)).const_mul _

variable [MeasurableSpace G] [MeasurableSingletonClass G]

/-- **The masked trace as a sum of two noisy shares**, over a finite group: with the noise split
as `w + w`, the law of one masked Gaussian trace is the image under `(y, z) ↦ y + z` of the law
with the masked density of two Gaussian share leakages of variance `w`. -/
private theorem gaussianMixture_mask_eq_map (μ : Measure G)
    (hμ : ∀ r, μ.real {r} = (Fintype.card G : ℝ)⁻¹) [IsFiniteMeasure μ]
    (ℓ₁ ℓ₂ : G → Fin d → ℝ) {w : ℝ≥0} (hw : w ≠ 0) (x : G) :
    gaussianMixture μ (fun r => ℓ₁ r + ℓ₂ (x - r)) (w + w) =
      ((volume.prod volume).withDensity fun z => ENNReal.ofReal
        (maskDensity (fun r => gaussProd (ℓ₁ r) w) (fun r => gaussProd (ℓ₂ r) w) x z)).map
        (fun z : (Fin d → ℝ) × (Fin d → ℝ) => z.1 + z.2) := by
  have hm (c : Fin d → ℝ) := (measurable_gaussProd c w).ennreal_ofReal
  have hm2 (r : G) : Measurable fun z : (Fin d → ℝ) × (Fin d → ℝ) =>
      ENNReal.ofReal (gaussProd (ℓ₁ r) w z.1) * ENNReal.ofReal (gaussProd (ℓ₂ (x - r)) w z.2) :=
    ((hm _).comp measurable_fst).mul ((hm _).comp measurable_snd)
  have hμ' (r : G) : μ {r} = ENNReal.ofReal (Fintype.card G : ℝ)⁻¹ := by
    rw [← hμ, ofReal_measureReal (measure_ne_top _ _)]
  have hpt (z : (Fin d → ℝ) × (Fin d → ℝ)) : ENNReal.ofReal
      (maskDensity (fun r => gaussProd (ℓ₁ r) w) (fun r => gaussProd (ℓ₂ r) w) x z) =
      ∑ r, ENNReal.ofReal (Fintype.card G : ℝ)⁻¹ * (ENNReal.ofReal (gaussProd (ℓ₁ r) w z.1) *
        ENNReal.ofReal (gaussProd (ℓ₂ (x - r)) w z.2)) := by
    rw [maskDensity, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg
      fun r _ => mul_nonneg (gaussProd_nonneg _ _ _) (gaussProd_nonneg _ _ _), Finset.mul_sum]
    simp only [ENNReal.ofReal_mul (gaussProd_nonneg _ _ _)]
  ext B hB
  rw [gaussianMixture_eq_sum, Measure.map_apply (by fun_prop) hB,
    withDensity_apply _ (measurable_add hB)]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, hμ', smul_eq_mul, hpt, Pi.add_apply]
  rw [lintegral_finsetSum _ fun r _ => (hm2 r).const_mul _]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [lintegral_const_mul _ (hm2 r), ← map_add_prod_pi_gaussianReal,
    pi_gaussianReal_eq_withDensity _ hw, pi_gaussianReal_eq_withDensity _ hw,
    prod_withDensity (hm _) (hm _), Measure.map_apply (by fun_prop) hB,
    withDensity_apply _ (measurable_add hB)]

/-- The law of `N` masked Gaussian traces is the image, under adding the two shares' leakages in
every trace, of the product of the masked pair laws with noise variance `w` per share. -/
private theorem pi_gaussianMixture_mask_eq_map {N : ℕ} (μ : Measure G) [IsProbabilityMeasure μ]
    (hμ : ∀ r, μ.real {r} = (Fintype.card G : ℝ)⁻¹) (ℓ₁ ℓ₂ : Fin N → G → Fin d → ℝ) {w : ℝ≥0}
    (hw : w ≠ 0) (x : G) :
    (Measure.pi fun j => gaussianMixture μ (fun r => ℓ₁ j r + ℓ₂ j (x - r)) (w + w)) =
      ((Measure.pi fun _ : Fin N => volume.prod volume).withDensity fun y =>
        ENNReal.ofReal (∏ j, maskDensity (fun r => gaussProd (ℓ₁ j r) w)
          (fun r => gaussProd (ℓ₂ j r) w) x (y j))).map (fun y j => (y j).1 + (y j).2) := by
  set q : Fin N → (Fin d → ℝ) × (Fin d → ℝ) → ℝ := fun j =>
    maskDensity (fun r => gaussProd (ℓ₁ j r) w) (fun r => gaussProd (ℓ₂ j r) w) x with hq
  have : ∀ j, SigmaFinite ((((volume.prod volume).withDensity fun z => ENNReal.ofReal
      (q j z))).map fun z : (Fin d → ℝ) × (Fin d → ℝ) => z.1 + z.2) := fun j => by
    rw [hq, ← gaussianMixture_mask_eq_map μ hμ _ _ hw x]; infer_instance
  have : ∀ j, IsFiniteMeasure ((volume.prod volume).withDensity fun z =>
      ENNReal.ofReal (q j z)) := fun j => isFiniteMeasure_withDensity_ofReal
    (integrable_maskDensity (fun _ => integrable_gaussProd _ _)
      (fun _ => integrable_gaussProd _ _) x).2
  simp only [gaussianMixture_mask_eq_map μ hμ _ _ hw x]
  rw [← Measure.pi_map_pi (f := fun _ (z : (Fin d → ℝ) × (Fin d → ℝ)) => z.1 + z.2)
    (fun _ => by fun_prop)]
  refine congrArg (Measure.map _) ((Measure.pi_withDensity
    (f := fun j z => ENNReal.ofReal (q j z)) fun j =>
      (measurable_maskDensity _ _ w x).ennreal_ofReal).trans ?_)
  congr 1
  funext y
  rw [ENNReal.ofReal_prod_of_nonneg fun j _ => maskDensity_nonneg
    (fun _ => gaussProd_nonneg _ _) (fun _ => gaussProd_nonneg _ _) x (y j)]

/-- The share term grows as the noise floor `σsq ≤ 2 w` shrinks. -/
private theorem shareTerm_le {A σsq : ℝ} {w : ℝ≥0} (hσ : 0 < σsq) (hw2 : σsq ≤ 2 * (w : ℝ)) :
    exp (A ^ 2 / (2 * w)) * (exp (A ^ 2 / w) - 1) ≤
      exp (A ^ 2 / σsq) * (exp (2 * A ^ 2 / σsq) - 1) := by
  have hw : (0 : ℝ) < w := by linarith
  have h1 : A ^ 2 / (2 * w) ≤ A ^ 2 / σsq := div_le_div_of_nonneg_left (sq_nonneg A) hσ hw2
  have h2 : A ^ 2 / w ≤ 2 * A ^ 2 / σsq := by
    rw [div_le_div_iff₀ hw hσ]; nlinarith [sq_nonneg A]
  have h0 : 0 ≤ exp (A ^ 2 / w) - 1 := by linarith [one_le_exp (div_nonneg (sq_nonneg A) hw.le)]
  exact mul_le_mul (exp_le_exp.2 h1) (by linarith [exp_le_exp.2 h2]) h0 (exp_pos _).le

/-- `∏ q' · (∏ p / ∏ q')² = ∏ (p² / q')` in `ℝ≥0∞`, for `q' > 0`. -/
private theorem ofReal_prod_mul_ofReal_div_sq {N : ℕ} {p q : Fin N → ℝ} (hp : ∀ j, 0 ≤ p j)
    (hq : ∀ j, 0 < q j) :
    ENNReal.ofReal (∏ j, q j) * ENNReal.ofReal ((∏ j, p j) / ∏ j, q j) ^ 2 =
      ∏ j, ENNReal.ofReal (p j ^ 2 / q j) := by
  have hpos : 0 < ∏ j, q j := Finset.prod_pos fun j _ => hq j
  rw [← ENNReal.ofReal_prod_of_nonneg fun j _ => div_nonneg (sq_nonneg _) (hq j).le,
    ← ENNReal.ofReal_pow (div_nonneg (Finset.prod_nonneg fun j _ => hp j) hpos.le),
    ← ENNReal.ofReal_mul hpos.le]
  congr 1
  rw [Finset.prod_div_distrib, Finset.prod_pow]
  field_simp [hpos.ne']

omit [MeasurableSpace G] [MeasurableSingletonClass G] in
/-- One masked trace (noise `w ≥ σsq / 2` per share) has Rényi order-2 moment at most
`exp (4 β₁ β₂)`, `βᵢ = exp (Aᵢ² / σsq) (exp (2 Aᵢ² / σsq) - 1)`. -/
private theorem lintegral_ofReal_sq_div_maskDensity_le (ℓ₁ ℓ₂ : G → Fin d → ℝ) {A₁ A₂ σsq : ℝ}
    {w : ℝ≥0} (hσ : 0 < σsq) (hw2 : σsq ≤ 2 * (w : ℝ))
    (h₁ : ∀ r, ∑ k, (ℓ₁ r k - meanLeak ℓ₁ k) ^ 2 ≤ A₁ ^ 2)
    (h₂ : ∀ r, ∑ k, (ℓ₂ r k - meanLeak ℓ₂ k) ^ 2 ≤ A₂ ^ 2) (x x' : G) :
    ∫⁻ z, ENNReal.ofReal
        (maskDensity (fun r => gaussProd (ℓ₁ r) w) (fun r => gaussProd (ℓ₂ r) w) x z ^ 2 /
          maskDensity (fun r => gaussProd (ℓ₁ r) w) (fun r => gaussProd (ℓ₂ r) w) x' z)
        ∂(volume.prod volume) ≤
      ENNReal.ofReal (exp (4 * (exp (A₁ ^ 2 / σsq) * (exp (2 * A₁ ^ 2 / σsq) - 1)) *
        (exp (A₂ ^ 2 / σsq) * (exp (2 * A₂ ^ 2 / σsq) - 1)))) := by
  have hw : w ≠ 0 := by rintro h; rw [h, NNReal.coe_zero] at hw2; linarith
  obtain ⟨hI, hle⟩ := integral_sq_div_maskDensity_gaussProd_le ℓ₁ ℓ₂ hw h₁ h₂ x x'
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun z => div_nonneg (sq_nonneg _)
    (maskDensity_nonneg (fun _ => gaussProd_nonneg _ _) (fun _ => gaussProd_nonneg _ _) x' z))]
  refine ENNReal.ofReal_le_ofReal (hle.trans (le_trans ?_ (add_one_le_exp _)))
  have hb₁ := shareTerm_le (A := A₁) hσ hw2
  have hb₂ := shareTerm_le (A := A₂) hσ hw2
  have h0₁ := shareTerm_nonneg A₁ w w.coe_nonneg
  have h0₂ := shareTerm_nonneg A₂ w w.coe_nonneg
  nlinarith [mul_le_mul hb₁ hb₂ h0₂ (h0₁.trans hb₁)]

/-- **Masked Gaussian traces are pairwise close (Rényi order 2).** Over a finite additive group
`G`, the secret `x` is split into the shares `(r, x - r)` (reconstructing `(x - r) + r = x`) with a
fresh uniform mask `r` (law `μ`) in every trace. In trace `j` of `N`, sample `k` is
`ℓ₁ j r k + ℓ₂ j (x - r) k` plus Gaussian noise of variance `v ≥ σsq > 0`, independent across
samples and traces. If every leakage vector of share `i` is within `Aᵢ` (in Euclidean norm) of its
mean over a uniform share, then for every `0 < δ` the record laws of all secrets are
`(N c + log (1 / δ), δ)`-pairwise close, with `c = 4 β₁ β₂` and
`βᵢ = exp (Aᵢ² / σsq) (exp (2 Aᵢ² / σsq) - 1)`. For small `Aᵢ² / σsq`,
`c ≈ 16 A₁² A₂² / σsq²`; a bit with leakages `ℓ 0`, `ℓ 1` at distance `a` has `A = a / 2`, so
`c ≈ a₁² a₂² / σsq²`, where the unmasked trace of `pairwiseClose_pi_gaussianReal` costs `a² / σsq`.
No factor depends on the size of `G`. -/
theorem pairwiseClose_pi_gaussianMixture_mask (μ : Measure G) [IsProbabilityMeasure μ]
    (hμ : ∀ r, μ.real {r} = (Fintype.card G : ℝ)⁻¹) {N : ℕ} {ℓ₁ ℓ₂ : Fin N → G → Fin d → ℝ}
    {A₁ A₂ σsq : ℝ} {v : ℝ≥0} (hσ : 0 < σsq) (hv : σsq ≤ v)
    (h₁ : ∀ j r, ∑ k, (ℓ₁ j r k - (Fintype.card G : ℝ)⁻¹ * ∑ s, ℓ₁ j s k) ^ 2 ≤ A₁ ^ 2)
    (h₂ : ∀ j r, ∑ k, (ℓ₂ j r k - (Fintype.card G : ℝ)⁻¹ * ∑ s, ℓ₂ j s k) ^ 2 ≤ A₂ ^ 2)
    {δ : ℝ} (hδ : 0 < δ) :
    Cslib.Privacy.PairwiseClose
      (fun x : G => Measure.pi fun j => gaussianMixture μ (fun r => ℓ₁ j r + ℓ₂ j (x - r)) v)
      (N * (4 * (exp (A₁ ^ 2 / σsq) * (exp (2 * A₁ ^ 2 / σsq) - 1)) *
        (exp (A₂ ^ 2 / σsq) * (exp (2 * A₂ ^ 2 / σsq) - 1))) + log (1 / δ))
      (ENNReal.ofReal δ) := by
  intro x x' A hA
  set w : ℝ≥0 := v / 2 with hwv
  have hvw : v = w + w := (add_halves v).symm
  have hw2 : σsq ≤ 2 * (w : ℝ) := by rw [hwv, NNReal.coe_div, NNReal.coe_ofNat]; linarith
  have hw : w ≠ 0 := by rintro h; rw [h, NNReal.coe_zero] at hw2; linarith
  set c := 4 * (exp (A₁ ^ 2 / σsq) * (exp (2 * A₁ ^ 2 / σsq) - 1)) *
    (exp (A₂ ^ 2 / σsq) * (exp (2 * A₂ ^ 2 / σsq) - 1))
  set q : G → Fin N → (Fin d → ℝ) × (Fin d → ℝ) → ℝ := fun x j =>
    maskDensity (fun r => gaussProd (ℓ₁ j r) w) (fun r => gaussProd (ℓ₂ j r) w) x
  have hq0 (x : G) (j : Fin N) (z) : 0 < q x j z := by
    refine lt_of_lt_of_le ?_ (le_maskDensity_gaussProd (ℓ₁ j) (ℓ₂ j) w x z)
    exact mul_pos (mul_pos (exp_pos _) (gaussProd_pos _ hw _)) (gaussProd_pos _ hw _)
  have hqm (x : G) (j : Fin N) : Measurable (q x j) := measurable_maskDensity _ _ w x
  have hmap : Measurable fun y : Fin N → (Fin d → ℝ) × (Fin d → ℝ) => fun j =>
      (y j).1 + (y j).2 := by fun_prop
  have hPm (x : G) : Measurable fun y : Fin N → (Fin d → ℝ) × (Fin d → ℝ) =>
      ENNReal.ofReal (∏ j, q x j (y j)) :=
    (Finset.measurable_prod _ fun j _ => (hqm x j).comp (measurable_pi_apply j)).ennreal_ofReal
  have hhm : Measurable fun y : Fin N → (Fin d → ℝ) × (Fin d → ℝ) =>
      ENNReal.ofReal ((∏ j, q x j (y j)) / ∏ j, q x' j (y j)) :=
    ((Finset.measurable_prod _ fun j _ => (hqm x j).comp (measurable_pi_apply j)).div
      (Finset.measurable_prod _ fun j _ => (hqm x' j).comp (measurable_pi_apply j))).ennreal_ofReal
  have hpos (y : Fin N → (Fin d → ℝ) × (Fin d → ℝ)) : 0 < ∏ j, q x' j (y j) :=
    Finset.prod_pos fun j _ => hq0 x' j (y j)
  simp only
  rw [hvw, pi_gaussianMixture_mask_eq_map μ hμ ℓ₁ ℓ₂ hw x,
    pi_gaussianMixture_mask_eq_map μ hμ ℓ₁ ℓ₂ hw x', Measure.map_apply hmap hA,
    Measure.map_apply hmap hA]
  refine Cslib.Privacy.measure_le_of_lintegral_sq_le (f := fun y =>
    ENNReal.ofReal ((∏ j, q x j (y j)) / ∏ j, q x' j (y j))) ?_ ?_ hδ
  · rw [← withDensity_mul _ (hPm x') hhm]
    congr 1
    funext y
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hpos y).le, mul_div_cancel₀ _ (hpos y).ne']
  rw [lintegral_withDensity_eq_lintegral_mul _ (hPm x') (hhm.pow_const 2)]
  have hpt (y : Fin N → (Fin d → ℝ) × (Fin d → ℝ)) :=
    ofReal_prod_mul_ofReal_div_sq (fun j => (hq0 x j (y j)).le) fun j => hq0 x' j (y j)
  simp only [Pi.mul_apply]
  rw [lintegral_congr hpt, lintegral_fintype_prod_eq_prod
    (f := fun j z => ENNReal.ofReal (q x j z ^ 2 / q x' j z)) fun j =>
    (((hqm x j).pow_const 2).div (hqm x' j)).ennreal_ofReal]
  have hj (j : Fin N) := lintegral_ofReal_sq_div_maskDensity_le (ℓ₁ j) (ℓ₂ j) hσ hw2 (h₁ j)
    (h₂ j) x x'
  calc ∏ j, ∫⁻ z, ENNReal.ofReal (q x j z ^ 2 / q x' j z) ∂(volume.prod volume)
      ≤ ∏ _j : Fin N, ENNReal.ofReal (exp c) := Finset.prod_le_prod fun j _ => hj j
    _ = ENNReal.ofReal (exp (N * c)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← ENNReal.ofReal_pow (exp_pos _).le, ← exp_natCast_mul]

end Gaussian

/-! ### A witness: a masked bit -/

/-- The uniform law of the mask on `ZMod 2`. -/
private noncomputable def bitMaskLaw : Measure (ZMod 2) :=
  (2⁻¹ : ENNReal) • (Measure.dirac 0 + Measure.dirac 1)

private instance : IsProbabilityMeasure bitMaskLaw :=
  ⟨by simp [bitMaskLaw, ← two_mul, ENNReal.mul_inv_cancel]⟩

private theorem bitMaskLaw_real (r : ZMod 2) :
    bitMaskLaw.real {r} = (Fintype.card (ZMod 2) : ℝ)⁻¹ := by
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  rcases ZMod.eq_zero_or_one r with rfl | rfl <;>
    simp [bitMaskLaw, measureReal_def, Set.indicator, h01, h01.symm]

/-- The leakage of a share in a one-sample trace: its value. -/
private def bitLeak (b : ZMod 2) : Fin 1 → ℝ :=
  fun _ => if b = 0 then 0 else 1

private theorem bitLeak_dev (r : ZMod 2) :
    ∑ k, (bitLeak r k - (Fintype.card (ZMod 2) : ℝ)⁻¹ * ∑ s, bitLeak s k) ^ 2 ≤
      (1 / 2) ^ 2 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} from rfl]
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases ZMod.eq_zero_or_one r with rfl | rfl <;> norm_num [bitLeak, h10]

/-- Both shares of a bit leak their values into one sample with noise of variance `100`: this
witnesses satisfiability of the hypotheses of `pairwiseClose_pi_gaussianMixture_mask` with `A = 1/2`
for each share (informally, the resulting per-trace cost is below `1/9000`, against `1/100`
unmasked; only the instantiation is checked in Lean here). -/
private example {N : ℕ} {v : ℝ≥0} (hv : (100 : ℝ) ≤ v) {δ : ℝ} (hδ : 0 < δ) :
    Cslib.Privacy.PairwiseClose (fun x : ZMod 2 => Measure.pi fun _ : Fin N =>
        gaussianMixture bitMaskLaw (fun r => bitLeak r + bitLeak (x - r)) v)
      (N * (4 * (Real.exp ((1 / 2) ^ 2 / 100) * (Real.exp (2 * (1 / 2) ^ 2 / 100) - 1)) *
        (Real.exp ((1 / 2) ^ 2 / 100) * (Real.exp (2 * (1 / 2) ^ 2 / 100) - 1))) +
        Real.log (1 / δ))
      (ENNReal.ofReal δ) :=
  pairwiseClose_pi_gaussianMixture_mask bitMaskLaw bitMaskLaw_real (by norm_num) hv
    (fun _ => bitLeak_dev) (fun _ => bitLeak_dev) hδ

end Cslib.Probability
