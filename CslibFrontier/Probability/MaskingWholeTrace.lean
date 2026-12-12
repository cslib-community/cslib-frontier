/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Probability.Gaussian.PiDensity
public import CslibFrontier.Probability.ShiftMixture
public import CslibFrontier.Privacy.DifferentialPrivacy.PairwiseClose
import CslibFrontier.Privacy.DifferentialPrivacy.Gaussian
import CslibFrontier.Foundations.MeasureTheory.Integral.Pi
import CslibFrontier.Tactic.RealLog
import CslibFrontier.Foundations.MeasureTheory.Constructions.PiWithDensity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FinCases
import Mathlib.Data.ZMod.Basic

/-!
# Whole-trace bounds for masked Gaussian traces

The per-component bound of PR #13847 (`Probability/MaskingComponents`) has a per-trace cost that
sums over all `2 ^ m - m - 1` sets of at least two of the `m` leakage components, and it splits the
noise into `m` parts, which scales every exponent by `m`. This file bounds the **whole trace** at
once, with a cost that depends on the components only through the radius of the trace's
deviation from its mean.

**Setting.** Under secret `s` the noiseless trace is `L w` with the randomness `w` of law `p`
(`p'` under `s'`), and the noise is Gaussian of variance `v ≥ σsq > 0` in every sample, so a trace
has the mixture density `P = ∑ w, p w φ_{L w}` (`Cslib.Probability.mixDensity`). Hypotheses: every
`L w` is within `R` (Euclidean norm) of its mixture's mean `m`, and the means of two secrets are
equal (or, for the residual form, within `ε`).

**The bound.** With `r = R² / σsq`,
`χ²(P ‖ P') = ∫ (P - P')² / P' ≤ 2 exp (r / 2) (cosh r - 1)` (`Cslib.Probability.wholeTraceCost`,
about `r²` for small `r`). The proof:
* Completing the square, `∫ φ_a φ_b / φ_c = exp (⟨a - c, b - c⟩ / v)`, so against the Gaussian
  `φ_{m'}` at the mean of `P'`, `∫ (P - P')² / φ_{m'}` is
  `E exp t - 2 E' exp t + E'' exp t` over independent pairs of centres, `t = ⟨D, D'⟩ / v`.
* Every `|t| ≤ r`, and the chord of `exp` on `[-r, r]` gives `exp t ≤ cosh r + t sinh r / r`;
  since the centres are centred, the linear term averages to zero and each square term is at most
  `cosh r`. The mixed term is at least `1` (`1 + t ≤ exp t`).
* By Jensen's inequality, `P' ≥ exp (-r / 2) φ_{m'}`, which costs the factor `exp (r / 2)`.
With a residual mean leakage `‖m - m'‖ ≤ ε` the first square term is at most
`cosh ρ + (ε² / σsq) exp ρ`, `ρ = (R + ε)² / σsq` (`Cslib.Probability.residualCost`), which is
of first order in `ε² / σsq`, as for an unmasked mean difference.

`N` traces are then `(N c + log (1 / δ), δ)`-pairwise close through the Rényi order-2 moment
`∫ P² / P' = 1 + χ² ≤ exp χ²` (`Cslib.Probability.pairwiseClose_pi_gaussianMixture_wholeTrace`,
`Cslib.Probability.pairwiseClose_pi_gaussianMixture_residual`) and
`Cslib.Privacy.measure_le_of_lintegral_sq_le`: `Cslib.Privacy.PairwiseClose`, the interface of the
masking bounds of PRs #13745 and #13847.

**Components.** The hypotheses of the component bound of PR #13847 (every component's view has
a secret-independent marginal, component `i` within `A i` of its mean) give a secret-independent
mean and `R = ∑ i, |A i|`
(`Cslib.Probability.pairwiseClose_pi_gaussianMixture_components_wholeTrace`), with the same
conclusion as that bound and the cost `wholeTraceCost (∑ i, |A i|) σsq`, about
`m⁴ A⁴ / σsq²` for `m` equal components. For `A i² / σsq = 1e-3` the ratio of that PR's cost to
`wholeTraceCost` is about `16` for `m = 2`, `270` for `m = 4`, `1.6e3` for `m = 6`, `3.4e6` for
`m = 16` and `1.7e12` for `m = 32` (floating point, not kernel-checked). A private example applies
the bridge to a masked bit.
Only the means are used, so the whole-trace bound also covers views whose single marginals depend
on the secret while the mean trace does not.

The statements and proofs are ours.

## Main definitions

* `Cslib.Probability.mixDensity`, `Cslib.Probability.mixMean`: a Gaussian mixture's density and
  the mean of its centres.
* `Cslib.Probability.wholeTraceCost`, `Cslib.Probability.residualCost`: the per-trace costs.

## Main results

* `Cslib.Probability.integral_sq_sub_div_mixDensity_le_wholeTraceCost`: one trace, χ².
* `Cslib.Probability.integral_sq_sub_div_mixDensity_le`: one trace with a residual mean leakage.
* `Cslib.Probability.pairwiseClose_pi_gaussianMixture_wholeTrace`,
  `Cslib.Probability.pairwiseClose_pi_gaussianMixture_residual`: `N` traces.
* `Cslib.Probability.pairwiseClose_pi_gaussianMixture_components_wholeTrace`: component
  hypotheses (those of PR #13847) with the whole-trace cost.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory Finset Real
open scoped NNReal ENNReal

/-! ### Three inequalities on finite sums -/

section Sums

/-- **The chord of `exp` on `[-ρ, ρ]`**: `2 ρ exp t ≤ (ρ + t) exp ρ + (ρ - t) exp (-ρ)` for
`|t| ≤ ρ`. -/
private theorem two_mul_exp_le {t ρ : ℝ} (ht : |t| ≤ ρ) :
    2 * ρ * exp t ≤ (ρ + t) * exp ρ + (ρ - t) * exp (-ρ) := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  rcases ((abs_nonneg t).trans ht).eq_or_lt with h0 | h0
  · have : t = 0 := by linarith
    subst this; rw [← h0]; simp
  have hρ : ρ ≠ 0 := h0.ne'
  have ha : 0 ≤ (ρ + t) / (2 * ρ) := div_nonneg (by linarith) (by linarith)
  have hb : 0 ≤ (ρ - t) / (2 * ρ) := div_nonneg (by linarith) (by linarith)
  have hab : (ρ + t) / (2 * ρ) + (ρ - t) / (2 * ρ) = 1 := by field_simp; ring
  have h := convexOn_exp.2 (Set.mem_univ ρ) (Set.mem_univ (-ρ)) ha hb hab
  have harg : ((ρ + t) / (2 * ρ)) • ρ + ((ρ - t) / (2 * ρ)) • -ρ = t := by
    simp only [smul_eq_mul]; field_simp; ring
  rw [harg] at h
  simp only [smul_eq_mul] at h
  calc 2 * ρ * exp t ≤ 2 * ρ * ((ρ + t) / (2 * ρ) * exp ρ + (ρ - t) / (2 * ρ) * exp (-ρ)) :=
        mul_le_mul_of_nonneg_left h (by linarith)
    _ = (ρ + t) * exp ρ + (ρ - t) * exp (-ρ) := by field_simp

/-- **Averages of `exp` over a bounded range.** If weights `a` of total mass `1` average `t` to at
most `τ ≥ 0` and every `|t i| ≤ ρ`, the average of `exp t` is at most `cosh ρ + τ exp ρ`: by the
chord bound, and `exp ρ - exp (-ρ) ≤ 2 ρ exp ρ`. -/
private theorem sum_mul_exp_le {κ : Type*} [Fintype κ] {a t : κ → ℝ} {ρ τ : ℝ}
    (ha : ∀ i, 0 ≤ a i) (h1 : ∑ i, a i = 1) (ht : ∀ i, |t i| ≤ ρ) (hτ : ∑ i, a i * t i ≤ τ)
    (hτ0 : 0 ≤ τ) :
    ∑ i, a i * exp (t i) ≤ cosh ρ + τ * exp ρ := by
  have hne : (univ : Finset κ).Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty.1 h, sum_empty] at h1; norm_num at h1
  obtain ⟨i₀, -⟩ := hne
  rcases ((abs_nonneg (t i₀)).trans (ht i₀)).eq_or_lt with h0 | h0
  · have ht0 (i : κ) : t i = 0 := abs_nonpos_iff.1 (h0 ▸ ht i)
    simp only [ht0, exp_zero, mul_one, h1, ← h0, cosh_zero]
    linarith
  have hchord : 2 * ρ * ∑ i, a i * exp (t i) ≤ ρ * (exp ρ + exp (-ρ)) +
      (∑ i, a i * t i) * (exp ρ - exp (-ρ)) := by
    rw [mul_sum]
    calc ∑ i, 2 * ρ * (a i * exp (t i))
        ≤ ∑ i, a i * ((ρ + t i) * exp ρ + (ρ - t i) * exp (-ρ)) := sum_le_sum fun i _ => by
          nlinarith [mul_le_mul_of_nonneg_left (two_mul_exp_le (ht i)) (ha i)]
      _ = _ := by
          simp only [mul_add, mul_sub, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib,
            ← sum_mul, ← mul_assoc, h1]
          ring
  have hsub : 0 ≤ exp ρ - exp (-ρ) := by linarith [exp_le_exp.2 (show -ρ ≤ ρ by linarith)]
  have hgap : exp ρ - exp (-ρ) ≤ 2 * ρ * exp ρ := by
    have := add_one_le_exp (-2 * ρ)
    have he : exp (-ρ) = exp (-2 * ρ) * exp ρ := by rw [← exp_add]; ring_nf
    nlinarith [exp_pos ρ]
  have hfin : 2 * ρ * ∑ i, a i * exp (t i) ≤ 2 * ρ * (cosh ρ + τ * exp ρ) := by
    rw [cosh_eq]
    nlinarith [mul_le_mul_of_nonneg_right hτ hsub, mul_le_mul_of_nonneg_left hgap hτ0]
  exact le_of_mul_le_mul_left hfin (by linarith)

variable {κ : Type*} [Fintype κ]

/-- The Cauchy–Schwarz inequality with bounds on the squared norms: `|⟨a, b⟩| ≤ A B`. -/
private theorem abs_sum_mul_le {a b : κ → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∑ k, a k ^ 2 ≤ A ^ 2) (hb : ∑ k, b k ^ 2 ≤ B ^ 2) : |∑ k, a k * b k| ≤ A * B := by
  have hcs := sum_mul_sq_le_sq_mul_sq univ a b
  have h0a : 0 ≤ ∑ k, a k ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h0b : 0 ≤ ∑ k, b k ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  refine abs_le_of_sq_le_sq' ?_ (mul_nonneg hA hB) |> fun h => abs_le.2 h
  calc (∑ k, a k * b k) ^ 2 ≤ (∑ k, a k ^ 2) * ∑ k, b k ^ 2 := hcs
    _ ≤ A ^ 2 * B ^ 2 := mul_le_mul ha hb h0b (sq_nonneg A)
    _ = (A * B) ^ 2 := by ring

/-- The triangle inequality with bounds on the squared norms: `‖a + b‖ ≤ A + B`. -/
private theorem sum_sq_add_le {a b : κ → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∑ k, a k ^ 2 ≤ A ^ 2) (hb : ∑ k, b k ^ 2 ≤ B ^ 2) :
    ∑ k, (a k + b k) ^ 2 ≤ (A + B) ^ 2 := by
  have hab := (abs_le.1 (abs_sum_mul_le hA hB ha hb)).2
  have e : ∑ k, (a k + b k) ^ 2 = ∑ k, a k ^ 2 + 2 * ∑ k, a k * b k + ∑ k, b k ^ 2 := by
    simp only [add_sq, sum_add_distrib, mul_sum, mul_assoc]
  rw [e]; nlinarith

/-- The triangle inequality for finitely many vectors: `‖∑ i, a i‖ ≤ ∑ i, |A i|`. -/
private theorem sum_sq_sum_le {ι : Type*} (s : Finset ι) (a : ι → κ → ℝ) (A : ι → ℝ)
    (ha : ∀ i, ∑ k, a i k ^ 2 ≤ A i ^ 2) :
    ∑ k, (∑ i ∈ s, a i k) ^ 2 ≤ (∑ i ∈ s, |A i|) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact sum_sq_add_le (abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)
      (by rw [sq_abs]; exact ha i) ih

end Sums

/-! ### Gaussian vector densities

Private copies of helpers of `Probability/MaskingChiSquare` (PR #13745, made public in PR #13832),
kept here so that this file depends on PR #13699 only; they go once PR #13832 is merged. -/

section GaussHelpers

variable {d : ℕ}

/-- `φ_a φ_b / φ_c = exp ((a - c)(b - c) / w) φ_{a + b - c}` for Gaussian densities of variance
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

/-- A Gaussian vector density in exponential form. -/
private theorem gaussProd_eq (m : Fin d → ℝ) (w : ℝ≥0) (y : Fin d → ℝ) :
    gaussProd m w y = (√(2 * π * w))⁻¹ ^ d * exp (-(∑ k, (y k - m k) ^ 2) / (2 * w)) := by
  simp only [gaussProd, gaussianPDFReal, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← exp_sum, neg_div, Finset.sum_neg_distrib,
    Finset.sum_div]

/-- Gaussian vector densities are positive. -/
private theorem gaussProd_pos (m : Fin d → ℝ) {w : ℝ≥0} (hw : w ≠ 0) (y : Fin d → ℝ) :
    0 < gaussProd m w y :=
  Finset.prod_pos fun _ _ => gaussianPDFReal_pos _ _ _ hw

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

/-- **Product laws from per-observation Rényi order-2 moments.** If `N` independent observations
have positive densities `q j`, `q' j` with every `∫ (q j)² / q' j ≤ exp c`, then
`P B ≤ exp (N c + log (1 / δ)) · P' B + δ` (`Cslib.Privacy.measure_le_of_lintegral_sq_le`). -/
private theorem withDensity_pi_le_of_lintegral_sq_div_le {Z : Type*} [MeasurableSpace Z]
    {ρ : Measure Z} [SigmaFinite ρ] {N : ℕ} {q q' : Fin N → Z → ℝ} (hq : ∀ j z, 0 < q j z)
    (hq' : ∀ j z, 0 < q' j z) (hqm : ∀ j, Measurable (q j)) (hqm' : ∀ j, Measurable (q' j))
    {c : ℝ} (hc : ∀ j, ∫⁻ z, ENNReal.ofReal (q j z ^ 2 / q' j z) ∂ρ ≤ ENNReal.ofReal (exp c))
    {δ : ℝ} (hδ : 0 < δ) (B : Set (Fin N → Z)) :
    ((Measure.pi fun _ => ρ).withDensity fun y => ENNReal.ofReal (∏ j, q j (y j))) B ≤
      ENNReal.ofReal (exp (N * c + log (1 / δ))) *
        ((Measure.pi fun _ => ρ).withDensity fun y => ENNReal.ofReal (∏ j, q' j (y j))) B +
      ENNReal.ofReal δ := by
  have hPm : Measurable fun y : Fin N → Z => ENNReal.ofReal (∏ j, q' j (y j)) :=
    (Finset.measurable_prod _ fun j _ => (hqm' j).comp (measurable_pi_apply j)).ennreal_ofReal
  have hhm : Measurable fun y : Fin N → Z =>
      ENNReal.ofReal ((∏ j, q j (y j)) / ∏ j, q' j (y j)) :=
    ((Finset.measurable_prod _ fun j _ => (hqm j).comp (measurable_pi_apply j)).div
      (Finset.measurable_prod _ fun j _ => (hqm' j).comp (measurable_pi_apply j))).ennreal_ofReal
  have hpos (y : Fin N → Z) : 0 < ∏ j, q' j (y j) := Finset.prod_pos fun j _ => hq' j (y j)
  refine Cslib.Privacy.measure_le_of_lintegral_sq_le (f := fun y =>
    ENNReal.ofReal ((∏ j, q j (y j)) / ∏ j, q' j (y j))) ?_ ?_ hδ
  · rw [← withDensity_mul _ hPm hhm]
    congr 1
    funext y
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hpos y).le, mul_div_cancel₀ _ (hpos y).ne']
  rw [lintegral_withDensity_eq_lintegral_mul _ hPm (hhm.pow_const 2)]
  have hpt (y : Fin N → Z) :=
    ofReal_prod_mul_ofReal_div_sq (fun j => (hq j (y j)).le) fun j => hq' j (y j)
  simp only [Pi.mul_apply]
  rw [lintegral_congr hpt, lintegral_fintype_prod_eq_prod
    (f := fun j z => ENNReal.ofReal (q j z ^ 2 / q' j z)) fun j =>
    (((hqm j).pow_const 2).div (hqm' j)).ennreal_ofReal]
  calc ∏ j, ∫⁻ z, ENNReal.ofReal (q j z ^ 2 / q' j z) ∂ρ
      ≤ ∏ _j : Fin N, ENNReal.ofReal (exp c) := Finset.prod_le_prod fun j _ => hc j
    _ = ENNReal.ofReal (exp (N * c)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← ENNReal.ofReal_pow (exp_pos _).le, ← exp_natCast_mul]

end GaussHelpers

/-! ### Gaussian mixtures -/

section Mixture

variable {W W' : Type*} [Fintype W] [Fintype W'] {d : ℕ}

/-- **The density of a finite Gaussian mixture**: centre `L w` with weight `p w`, independent
noise of variance `v` in each of the `d` samples. -/
@[expose] noncomputable def mixDensity (p : W → ℝ) (L : W → Fin d → ℝ) (v : ℝ≥0)
    (y : Fin d → ℝ) : ℝ :=
  ∑ w, p w * gaussProd (L w) v y

/-- The mean `∑ w, p w * L w` of the centres of a mixture (sample `k`). -/
@[expose] noncomputable def mixMean (p : W → ℝ) (L : W → Fin d → ℝ) (k : Fin d) : ℝ :=
  ∑ w, p w * L w k

/-- A mixture density is measurable. -/
private theorem measurable_mixDensity (p : W → ℝ) (L : W → Fin d → ℝ) (v : ℝ≥0) :
    Measurable (mixDensity p L v) :=
  Finset.measurable_sum _ fun _ _ => (measurable_gaussProd _ _).const_mul _

/-- A mixture density is integrable. -/
private theorem integrable_mixDensity (p : W → ℝ) (L : W → Fin d → ℝ) (v : ℝ≥0) :
    Integrable (mixDensity p L v) :=
  integrable_finsetSum _ fun _ _ => (integrable_gaussProd _ _).const_mul _

/-- A mixture density with weights of total mass `1` integrates to `1`. -/
private theorem integral_mixDensity {p : W → ℝ} (hp1 : ∑ w, p w = 1) (L : W → Fin d → ℝ)
    {v : ℝ≥0} (hv : v ≠ 0) : ∫ y, mixDensity p L v y = 1 := by
  simp only [mixDensity]
  rw [integral_finsetSum _ fun _ _ => (integrable_gaussProd _ _).const_mul _]
  simp only [integral_const_mul, integral_gaussProd _ hv, mul_one, hp1]

/-- `φ_P φ_{P'} / φ_c` as a mixture of Gaussians, by completing the square in every term. -/
private theorem mixDensity_mul_div_eq (p : W → ℝ) (q : W' → ℝ) (L : W → Fin d → ℝ)
    (L' : W' → Fin d → ℝ) (c : Fin d → ℝ) {v : ℝ≥0} (hv : v ≠ 0) (y : Fin d → ℝ) :
    mixDensity p L v y * mixDensity q L' v y / gaussProd c v y =
      ∑ w, ∑ w', p w * q w' * (exp ((∑ k, (L w k - c k) * (L' w' k - c k)) / v) *
        gaussProd (L w + L' w' - c) v y) := by
  rw [mixDensity, mixDensity, sum_mul, sum_div]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [mul_sum, sum_div]
  refine Finset.sum_congr rfl fun w' _ => ?_
  rw [← gaussProd_mul_div _ _ _ hv]
  ring

/-- `φ_P φ_{P'} / φ_c` is integrable (`mixDensity_mul_div_eq`). -/
private theorem integrable_mixDensity_mul_div (p : W → ℝ) (q : W' → ℝ) (L : W → Fin d → ℝ)
    (L' : W' → Fin d → ℝ) (c : Fin d → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable fun y => mixDensity p L v y * mixDensity q L' v y / gaussProd c v y := by
  simp only [mixDensity_mul_div_eq p q L L' c hv]
  exact integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
    ((integrable_gaussProd _ _).const_mul _).const_mul _

/-- **The cross moment of two mixtures** against a Gaussian reference:
`∫ φ_P φ_{P'} / φ_c = E exp (⟨L - c, L' - c⟩ / v)` over independent centres. -/
private theorem integral_mixDensity_mul_div (p : W → ℝ) (q : W' → ℝ) (L : W → Fin d → ℝ)
    (L' : W' → Fin d → ℝ) (c : Fin d → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ y, mixDensity p L v y * mixDensity q L' v y / gaussProd c v y =
      ∑ w, ∑ w', p w * q w' * exp ((∑ k, (L w k - c k) * (L' w' k - c k)) / v) := by
  simp only [mixDensity_mul_div_eq p q L L' c hv]
  rw [integral_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
    ((integrable_gaussProd _ _).const_mul _).const_mul _]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [integral_finsetSum _ fun _ _ => ((integrable_gaussProd _ _).const_mul _).const_mul _]
  refine Finset.sum_congr rfl fun w' _ => ?_
  rw [integral_const_mul, integral_const_mul, integral_gaussProd _ hv, mul_one]

/-- The weighted mean square distance to a point is the square distance to the mean plus the
weighted variance. -/
private theorem sum_mul_sq_sub {p : W → ℝ} (hp1 : ∑ w, p w = 1) (a : W → ℝ) (x : ℝ) :
    ∑ w, p w * (x - a w) ^ 2 =
      (x - ∑ w, p w * a w) ^ 2 + ∑ w, p w * (a w - ∑ w', p w' * a w') ^ 2 := by
  set m := ∑ w, p w * a w
  have h : ∑ w, (p w * (x - a w) ^ 2 - p w * (a w - m) ^ 2) =
      ∑ w, ((x ^ 2 - m ^ 2) * p w - 2 * (x - m) * (p w * a w)) :=
    Finset.sum_congr rfl fun w _ => by ring
  simp only [sum_sub_distrib, ← mul_sum, hp1] at h
  linear_combination h

/-- **The geometric-mean lower bound.** By Jensen's inequality for `exp`, a mixture whose centres
are within `R` of their mean `m` has density at least `exp (-R² / (2 v)) φ_m`. -/
private theorem le_mixDensity {p : W → ℝ} (hp : ∀ w, 0 ≤ p w) (hp1 : ∑ w, p w = 1)
    {L : W → Fin d → ℝ} {R : ℝ} (hR : ∀ w, ∑ k, (L w k - mixMean p L k) ^ 2 ≤ R ^ 2)
    (v : ℝ≥0) (y : Fin d → ℝ) :
    exp (-R ^ 2 / (2 * v)) * gaussProd (mixMean p L) v y ≤ mixDensity p L v y := by
  set K := (√(2 * π * v))⁻¹ ^ d
  set u : W → ℝ := fun w => -(∑ k, (y k - L w k) ^ 2) / (2 * v)
  have hJ := convexOn_exp.map_sum_le (t := univ) (w := p) (p := u) (fun w _ => hp w) hp1
    (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hJ
  have hV : ∑ w, p w * ∑ k, (L w k - mixMean p L k) ^ 2 ≤ R ^ 2 :=
    (sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hR w) (hp w)).trans_eq
      (by rw [← sum_mul, hp1, one_mul])
  have hsum : ∑ w, p w * ∑ k, (y k - L w k) ^ 2 =
      ∑ k, (y k - mixMean p L k) ^ 2 + ∑ w, p w * ∑ k, (L w k - mixMean p L k) ^ 2 := by
    simp only [mul_sum]
    rw [sum_comm, sum_comm (f := fun w k => p w * (L w k - mixMean p L k) ^ 2),
      ← sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => sum_mul_sq_sub hp1 (fun w => L w k) (y k)
  have hu : -(∑ k, (y k - mixMean p L k) ^ 2 + R ^ 2) / (2 * v) ≤ ∑ w, p w * u w := by
    rw [show ∑ w, p w * u w = -(∑ w, p w * ∑ k, (y k - L w k) ^ 2) / (2 * v) by
      simp only [u, neg_div, mul_neg, sum_neg_distrib, sum_div, mul_div_assoc], hsum]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  simp only [mixDensity, gaussProd_eq]
  calc exp (-R ^ 2 / (2 * v)) * (K * exp (-(∑ k, (y k - mixMean p L k) ^ 2) / (2 * v)))
      = K * exp (-(∑ k, (y k - mixMean p L k) ^ 2 + R ^ 2) / (2 * v)) := by
        rw [mul_left_comm, ← exp_add]; congr 2; ring
    _ ≤ K * ∑ w, p w * exp (u w) :=
        mul_le_mul_of_nonneg_left ((exp_le_exp.2 hu).trans hJ) (by positivity)
    _ = ∑ w, p w * (K * exp (-(∑ k, (y k - L w k) ^ 2) / (2 * v))) := by
        rw [mul_sum]; exact Finset.sum_congr rfl fun w _ => by ring

end Mixture

/-! ### One trace -/

section OneTrace

variable {W W' : Type*} [Fintype W] [Fintype W'] {d : ℕ}

/-- **The per-trace cost with a residual mean leakage**: centres within `R` of their mean, means
of two secrets within `ε` of each other, noise variance at least `σsq`, `r = R² / σsq` and
`ρ = (R + ε)² / σsq`: `exp (r / 2) (cosh ρ + (ε² / σsq) exp ρ + cosh r - 2)`. -/
@[expose] noncomputable def residualCost (R ε σsq : ℝ) : ℝ :=
  exp (R ^ 2 / (2 * σsq)) * (cosh ((R + ε) ^ 2 / σsq) + ε ^ 2 / σsq * exp ((R + ε) ^ 2 / σsq) +
    cosh (R ^ 2 / σsq) - 2)

/-- **The whole-trace cost** `2 exp (r / 2) (cosh r - 1)`, `r = R² / σsq`: about `r²` for small
`r`. -/
@[expose] noncomputable def wholeTraceCost (R σsq : ℝ) : ℝ :=
  2 * exp (R ^ 2 / (2 * σsq)) * (cosh (R ^ 2 / σsq) - 1)

/-- Without a residual mean leakage the residual cost is the whole-trace cost. -/
theorem residualCost_zero (R σsq : ℝ) : residualCost R 0 σsq = wholeTraceCost R σsq := by
  simp only [residualCost, wholeTraceCost, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, zero_mul]
  ring

/-- The mean inner product of independent vectors is the inner product of their means. -/
private theorem sum_sum_mul_inner (p : W → ℝ) (q : W' → ℝ) (a : W → Fin d → ℝ)
    (b : W' → Fin d → ℝ) (v : ℝ) :
    ∑ w, ∑ w', p w * q w' * ((∑ k, a w k * b w' k) / v) =
      (∑ k, (∑ w, p w * a w k) * ∑ w', q w' * b w' k) / v := by
  have h (w : W) (w' : W') : p w * q w' * ((∑ k, a w k * b w' k) / v) =
      ∑ k, p w * a w k * (q w' * b w' k) / v := by
    rw [mul_div_assoc', mul_sum, sum_div]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [h]
  simp only [sum_div, sum_mul_sum]
  rw [Finset.sum_comm (β := ℝ) (γ := Fin d)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_comm (β := ℝ) (γ := Fin d)]

/-- Centring at `c` shifts the mean by `c`. -/
private theorem sum_mul_sub_mixMean {p : W → ℝ} (hp1 : ∑ w, p w = 1) (L : W → Fin d → ℝ)
    (c : Fin d → ℝ) (k : Fin d) : ∑ w, p w * (L w k - c k) = mixMean p L k - c k := by
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp1, one_mul, mixMean]

/-- **Bounded cross moments.** For independent centred-or-not vectors `a`, `b` of norms at most
`A`, `B` whose mean inner product (over `v`) is at most `τ`,
`E exp (⟨a, b⟩ / v) ≤ cosh (A B / σsq) + τ exp (A B / σsq)` (`sum_mul_exp_le`). -/
private theorem cross_le {p : W → ℝ} {q : W' → ℝ} (hp : ∀ w, 0 ≤ p w) (hq : ∀ w, 0 ≤ q w)
    (hp1 : ∑ w, p w = 1) (hq1 : ∑ w, q w = 1) {a : W → Fin d → ℝ} {b : W' → Fin d → ℝ}
    {A B σsq τ : ℝ} {v : ℝ≥0} (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ w, ∑ k, a w k ^ 2 ≤ A ^ 2)
    (hb : ∀ w, ∑ k, b w k ^ 2 ≤ B ^ 2) (hσ : 0 < σsq) (hv : σsq ≤ v)
    (hτ : (∑ k, (∑ w, p w * a w k) * ∑ w', q w' * b w' k) / v ≤ τ) (hτ0 : 0 ≤ τ) :
    ∑ w, ∑ w', p w * q w' * exp ((∑ k, a w k * b w' k) / v) ≤
      cosh (A * B / σsq) + τ * exp (A * B / σsq) := by
  have hv0 : (0 : ℝ) < v := hσ.trans_le hv
  have h := sum_mul_exp_le (κ := W × W') (a := fun x => p x.1 * q x.2)
    (t := fun x => (∑ k, a x.1 k * b x.2 k) / v) (ρ := A * B / σsq)
    (fun x => mul_nonneg (hp _) (hq _)) ?_ ?_ ?_ hτ0
  · simpa only [Fintype.sum_prod_type] using h
  · rw [Fintype.sum_prod_type]; simp only [← mul_sum, hq1, mul_one, hp1]
  · intro x
    rw [abs_div, abs_of_pos hv0]
    calc |∑ k, a x.1 k * b x.2 k| / v ≤ A * B / v :=
          div_le_div_of_nonneg_right (abs_sum_mul_le hA hB (ha _) (hb _)) hv0.le
      _ ≤ A * B / σsq := div_le_div_of_nonneg_left (mul_nonneg hA hB) hσ hv
  · rw [Fintype.sum_prod_type, sum_sum_mul_inner]; exact hτ

variable {p : W → ℝ} {p' : W' → ℝ} {L : W → Fin d → ℝ} {L' : W' → Fin d → ℝ} {R ε σsq : ℝ}
  {v : ℝ≥0}

/-- **The χ² distance to the Gaussian at the mean of the second mixture.** Expanding the square
gives three cross moments (`integral_mixDensity_mul_div`): those of each mixture with itself are
at most `cosh ρ + (ε² / σsq) exp ρ` and `cosh r` (`cross_le`; the linear term vanishes for the
centred second mixture), and the mixed one is at least `1` (`1 + t ≤ exp t`, mean zero). -/
private theorem integral_sq_sub_div_gaussProd_le (hp : ∀ w, 0 ≤ p w) (hp' : ∀ w, 0 ≤ p' w)
    (hp1 : ∑ w, p w = 1) (hp1' : ∑ w, p' w = 1) (hR0 : 0 ≤ R) (hε0 : 0 ≤ ε) (hσ : 0 < σsq)
    (hv : σsq ≤ v) (hR : ∀ w, ∑ k, (L w k - mixMean p L k) ^ 2 ≤ R ^ 2)
    (hR' : ∀ w, ∑ k, (L' w k - mixMean p' L' k) ^ 2 ≤ R ^ 2)
    (hε : ∑ k, (mixMean p L k - mixMean p' L' k) ^ 2 ≤ ε ^ 2) :
    Integrable (fun y => (mixDensity p L v y - mixDensity p' L' v y) ^ 2 /
      gaussProd (mixMean p' L') v y) ∧
    ∫ y, (mixDensity p L v y - mixDensity p' L' v y) ^ 2 / gaussProd (mixMean p' L') v y ≤
      cosh ((R + ε) ^ 2 / σsq) + ε ^ 2 / σsq * exp ((R + ε) ^ 2 / σsq) +
        cosh (R ^ 2 / σsq) - 2 := by
  set m := mixMean p L
  set m' := mixMean p' L'
  have hv' : (0 : ℝ) < v := hσ.trans_le hv
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv'
  have hI := integrable_mixDensity_mul_div p p L L m' hv0
  have hI' := integrable_mixDensity_mul_div p p' L L' m' hv0
  have hI'' := integrable_mixDensity_mul_div p' p' L' L' m' hv0
  have e : (fun y => (mixDensity p L v y - mixDensity p' L' v y) ^ 2 / gaussProd m' v y) =
      fun y => mixDensity p L v y * mixDensity p L v y / gaussProd m' v y -
        2 * (mixDensity p L v y * mixDensity p' L' v y / gaussProd m' v y) +
        mixDensity p' L' v y * mixDensity p' L' v y / gaussProd m' v y := funext fun y => by ring
  refine ⟨by rw [e]; exact (hI.sub (hI'.const_mul 2)).add hI'', ?_⟩
  rw [e, integral_add (by exact hI.sub (hI'.const_mul 2)) hI'',
    integral_sub hI (by exact hI'.const_mul 2),
    integral_const_mul, integral_mixDensity_mul_div _ _ _ _ _ hv0,
    integral_mixDensity_mul_div _ _ _ _ _ hv0, integral_mixDensity_mul_div _ _ _ _ _ hv0]
  have hss := cross_le hp hp hp1 hp1 (add_nonneg hR0 hε0) (add_nonneg hR0 hε0)
    (a := fun w k => L w k - m' k) (b := fun w k => L w k - m' k) (τ := ε ^ 2 / σsq)
    (fun w => (Finset.sum_congr rfl fun k _ => by ring).trans_le (sum_sq_add_le hR0 hε0 (hR w) hε))
    (fun w => (Finset.sum_congr rfl fun k _ => by ring).trans_le (sum_sq_add_le hR0 hε0 (hR w) hε))
    hσ hv (by
      simp only [sum_mul_sub_mixMean hp1, ← sq]
      exact (div_le_div_of_nonneg_right hε hv'.le).trans
        (div_le_div_of_nonneg_left (sq_nonneg ε) hσ hv)) (by positivity)
  have hs's' := cross_le hp' hp' hp1' hp1' hR0 hR0 (a := fun w k => L' w k - m' k)
    (b := fun w k => L' w k - m' k) (τ := 0) hR' hR' hσ hv
    (by simp [sum_mul_sub_mixMean hp1', m']) le_rfl
  have hss' : 1 ≤ ∑ w, ∑ w', p w * p' w' *
      exp ((∑ k, (L w k - m' k) * (L' w' k - m' k)) / v) := by
    have h0 : ∑ w, ∑ w', p w * p' w' * ((∑ k, (L w k - m' k) * (L' w' k - m' k)) / v) = 0 := by
      rw [sum_sum_mul_inner p p' (fun w k => L w k - m' k) (fun w k => L' w k - m' k)]
      simp [sum_mul_sub_mixMean hp1', m']
    calc (1 : ℝ) = ∑ w, ∑ w', p w * p' w' *
          (1 + (∑ k, (L w k - m' k) * (L' w' k - m' k)) / v) := by
          simp only [mul_add, mul_one, sum_add_distrib, h0, add_zero, ← mul_sum, hp1', hp1]
      _ ≤ _ := sum_le_sum fun w _ => sum_le_sum fun w' _ => mul_le_mul_of_nonneg_left
          (by linarith [add_one_le_exp ((∑ k, (L w k - m' k) * (L' w' k - m' k)) / v)])
          (mul_nonneg (hp w) (hp' w'))
  simp only [← sq, zero_mul, add_zero] at hss hs's'
  linarith

/-- **One masked trace, with a residual mean leakage (χ²).** Under two secrets a trace is a
Gaussian mixture: centre `L w` with weight `p w` (`L' w`, `p' w`), noise of variance `v ≥ σsq > 0`
in every sample. If every centre is within `R` of its own mixture's mean and the two means are
within `ε`, the χ² divergence of the first trace law from the second is at most
`residualCost R ε σsq`. The density of the second law is at least `exp (-R² / (2 v))` times the
Gaussian at its mean (`le_mixDensity`), which turns `integral_sq_sub_div_gaussProd_le` into a
bound on the χ² divergence. -/
theorem integral_sq_sub_div_mixDensity_le (hp : ∀ w, 0 ≤ p w) (hp' : ∀ w, 0 ≤ p' w)
    (hp1 : ∑ w, p w = 1) (hp1' : ∑ w, p' w = 1) (hR0 : 0 ≤ R) (hε0 : 0 ≤ ε) (hσ : 0 < σsq)
    (hv : σsq ≤ v) (hR : ∀ w, ∑ k, (L w k - mixMean p L k) ^ 2 ≤ R ^ 2)
    (hR' : ∀ w, ∑ k, (L' w k - mixMean p' L' k) ^ 2 ≤ R ^ 2)
    (hε : ∑ k, (mixMean p L k - mixMean p' L' k) ^ 2 ≤ ε ^ 2) :
    Integrable (fun y => (mixDensity p L v y - mixDensity p' L' v y) ^ 2 /
      mixDensity p' L' v y) ∧
    ∫ y, (mixDensity p L v y - mixDensity p' L' v y) ^ 2 / mixDensity p' L' v y ≤
      residualCost R ε σsq := by
  have hv' : (0 : ℝ) < v := hσ.trans_le hv
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv'
  obtain ⟨hI, hX⟩ := integral_sq_sub_div_gaussProd_le hp hp' hp1 hp1' hR0 hε0 hσ hv hR hR' hε
  set Q := gaussProd (mixMean p' L') v
  have hQ (y : Fin d → ℝ) : 0 < exp (-R ^ 2 / (2 * v)) * Q y :=
    mul_pos (exp_pos _) (gaussProd_pos _ hv0 y)
  have hlow := le_mixDensity hp' hp1' hR' v
  have hpt (y : Fin d → ℝ) : (mixDensity p L v y - mixDensity p' L' v y) ^ 2 /
      mixDensity p' L' v y ≤ exp (R ^ 2 / (2 * v)) *
        ((mixDensity p L v y - mixDensity p' L' v y) ^ 2 / Q y) := by
    calc _ ≤ (mixDensity p L v y - mixDensity p' L' v y) ^ 2 / (exp (-R ^ 2 / (2 * v)) * Q y) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (hQ y) (hlow y)
      _ = _ := by
          rw [neg_div, exp_neg]
          field_simp [(gaussProd_pos _ hv0 y).ne', (exp_pos (R ^ 2 / (2 * v))).ne']
  have hint : Integrable (fun y => (mixDensity p L v y - mixDensity p' L' v y) ^ 2 /
      mixDensity p' L' v y) :=
    (hI.const_mul _).mono' ((((measurable_mixDensity _ _ _).sub
      (measurable_mixDensity _ _ _)).pow_const 2).div
        (measurable_mixDensity _ _ _)).aestronglyMeasurable
      (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) ((hQ y).le.trans (hlow y)))]
        exact hpt y)
  refine ⟨hint, (integral_mono hint (hI.const_mul _) hpt).trans ?_⟩
  rw [integral_const_mul, residualCost]
  refine mul_le_mul (exp_le_exp.2 ?_) hX (integral_nonneg fun y =>
    div_nonneg (sq_nonneg _) (gaussProd_pos _ hv0 y).le) (exp_pos _).le
  exact div_le_div_of_nonneg_left (sq_nonneg R) (by positivity) (by linarith)

/-- **One masked trace (χ²).** Under two secrets a trace is a Gaussian mixture with the same
mean, every centre within `R` of it, and noise of variance `v ≥ σsq > 0` in every sample: the χ²
divergence of the trace laws is at most `wholeTraceCost R σsq = 2 exp (r / 2) (cosh r - 1)`,
`r = R² / σsq`, about `r²` for small `r`. The number of leakage components, shares or samples does
not appear; only the radius `R` of the whole trace's deviation from its mean does. -/
theorem integral_sq_sub_div_mixDensity_le_wholeTraceCost (hp : ∀ w, 0 ≤ p w)
    (hp' : ∀ w, 0 ≤ p' w) (hp1 : ∑ w, p w = 1) (hp1' : ∑ w, p' w = 1) (hR0 : 0 ≤ R)
    (hσ : 0 < σsq) (hv : σsq ≤ v) (hm : mixMean p L = mixMean p' L')
    (hR : ∀ w, ∑ k, (L w k - mixMean p L k) ^ 2 ≤ R ^ 2)
    (hR' : ∀ w, ∑ k, (L' w k - mixMean p' L' k) ^ 2 ≤ R ^ 2) :
    ∫ y, (mixDensity p L v y - mixDensity p' L' v y) ^ 2 / mixDensity p' L' v y ≤
      wholeTraceCost R σsq := by
  rw [← residualCost_zero]
  exact (integral_sq_sub_div_mixDensity_le hp hp' hp1 hp1' hR0 le_rfl hσ hv hR hR'
    (by simp [hm])).2

/-- The Rényi order-2 moment `∫ P² / P' = 1 + χ²(P ‖ P') ≤ exp (residualCost R ε σsq)`. -/
private theorem lintegral_sq_div_mixDensity_le (hp : ∀ w, 0 ≤ p w) (hp' : ∀ w, 0 ≤ p' w)
    (hp1 : ∑ w, p w = 1) (hp1' : ∑ w, p' w = 1) (hR0 : 0 ≤ R) (hε0 : 0 ≤ ε) (hσ : 0 < σsq)
    (hv : σsq ≤ v) (hR : ∀ w, ∑ k, (L w k - mixMean p L k) ^ 2 ≤ R ^ 2)
    (hR' : ∀ w, ∑ k, (L' w k - mixMean p' L' k) ^ 2 ≤ R ^ 2)
    (hε : ∑ k, (mixMean p L k - mixMean p' L' k) ^ 2 ≤ ε ^ 2) :
    ∫⁻ y, ENNReal.ofReal (mixDensity p L v y ^ 2 / mixDensity p' L' v y) ≤
      ENNReal.ofReal (exp (residualCost R ε σsq)) := by
  have hv' : (0 : ℝ) < v := hσ.trans_le hv
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv'
  obtain ⟨hI, hle⟩ := integral_sq_sub_div_mixDensity_le hp hp' hp1 hp1' hR0 hε0 hσ hv hR hR' hε
  have hpos (y : Fin d → ℝ) : 0 < mixDensity p' L' v y :=
    (mul_pos (exp_pos _) (gaussProd_pos _ hv0 y)).trans_le (le_mixDensity hp' hp1' hR' v y)
  have e (y : Fin d → ℝ) : mixDensity p L v y ^ 2 / mixDensity p' L' v y =
      (mixDensity p L v y - mixDensity p' L' v y) ^ 2 / mixDensity p' L' v y +
        2 * mixDensity p L v y - mixDensity p' L' v y := by
    field_simp [(hpos y).ne']; ring
  have hI2 := (hI.add ((integrable_mixDensity p L v).const_mul 2)).sub
    (integrable_mixDensity p' L' v)
  rw [lintegral_congr fun y => congrArg ENNReal.ofReal (e y),
    ← ofReal_integral_eq_lintegral_ofReal (by exact hI2) (ae_of_all _ fun y => by
    rw [← e y]; exact div_nonneg (sq_nonneg _) (hpos y).le)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_sub (by exact hI.add ((integrable_mixDensity p L v).const_mul 2))
    (integrable_mixDensity p' L' v),
    integral_add hI (by exact (integrable_mixDensity p L v).const_mul 2), integral_const_mul,
    integral_mixDensity hp1 _ hv0,
    integral_mixDensity hp1' _ hv0]
  linarith [add_one_le_exp (residualCost R ε σsq)]

end OneTrace

/-! ### Records of `N` traces -/

section Traces

variable {S W : Type*} [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W] {d : ℕ}

/-- A finite Gaussian mixture has the density `mixDensity`, weighted by the point masses. -/
private theorem gaussianMixture_eq_withDensity (μ : Measure W) [IsFiniteMeasure μ]
    (L : W → Fin d → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianMixture μ L v =
      volume.withDensity fun y => ENNReal.ofReal (mixDensity (fun w => μ.real {w}) L v y) := by
  have hpt (y : Fin d → ℝ) : ENNReal.ofReal (mixDensity (fun w => μ.real {w}) L v y) =
      ∑ w, μ {w} * ENNReal.ofReal (gaussProd (L w) v y) := by
    rw [mixDensity, ENNReal.ofReal_sum_of_nonneg fun w _ =>
      mul_nonneg measureReal_nonneg (gaussProd_nonneg _ _ _)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal (measure_ne_top _ _)]
  ext B hB
  rw [gaussianMixture_eq_sum, withDensity_apply _ hB]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, hpt,
    pi_gaussianReal_eq_withDensity _ hv, withDensity_apply _ hB]
  rw [lintegral_finsetSum _ fun w _ => (measurable_gaussProd _ _).ennreal_ofReal.const_mul _]
  exact Finset.sum_congr rfl fun w _ =>
    (lintegral_const_mul _ (measurable_gaussProd _ _).ennreal_ofReal).symm

/-- **Masked Gaussian traces with a residual mean leakage are pairwise close (Rényi order 2).**
Under secret `s` the randomness `w` of a trace has the law `μ s` on a finite set, drawn afresh for
every trace, and trace `j` of `N` is `L s j w` plus Gaussian noise of variance `v ≥ σsq > 0`,
independent across samples and traces. If every `L s j w` is within `R` of its mean over `μ s` and
the means of any two secrets are within `ε` of each other, then for every `0 < δ` the records of
all secrets are `(N c + log (1 / δ), δ)`-pairwise close with `c = residualCost R ε σsq`
(`integral_sq_sub_div_mixDensity_le`, then the Rényi order-2 conversion of
`withDensity_pi_le_of_lintegral_sq_div_le`). -/
theorem pairwiseClose_pi_gaussianMixture_residual (μ : S → Measure W)
    [∀ s, IsProbabilityMeasure (μ s)] {N : ℕ} (L : S → Fin N → W → Fin d → ℝ) {R ε σsq : ℝ}
    {v : ℝ≥0} (hR0 : 0 ≤ R) (hε0 : 0 ≤ ε) (hσ : 0 < σsq) (hv : σsq ≤ v)
    (hR : ∀ s j w, ∑ k, (L s j w k - mixMean (fun x => (μ s).real {x}) (L s j) k) ^ 2 ≤ R ^ 2)
    (hε : ∀ s s' j, ∑ k, (mixMean (fun x => (μ s).real {x}) (L s j) k -
      mixMean (fun x => (μ s').real {x}) (L s' j) k) ^ 2 ≤ ε ^ 2)
    {δ : ℝ} (hδ : 0 < δ) :
    Cslib.Privacy.PairwiseClose (fun s => Measure.pi fun j => gaussianMixture (μ s) (L s j) v)
      (N * residualCost R ε σsq + log (1 / δ)) (ENNReal.ofReal δ) := by
  intro s s' B hB
  have hv' : (0 : ℝ) < v := hσ.trans_le hv
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv'
  have h1 (s : S) : ∑ x, (μ s).real {x} = 1 := by
    rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
  set q : S → Fin N → (Fin d → ℝ) → ℝ := fun s j =>
    mixDensity (fun x => (μ s).real {x}) (L s j) v
  have hpos (s : S) (j : Fin N) (y : Fin d → ℝ) : 0 < q s j y :=
    (mul_pos (exp_pos _) (gaussProd_pos _ hv0 y)).trans_le
      (le_mixDensity (fun _ => measureReal_nonneg) (h1 s) (hR s j) v y)
  have hpi (s : S) : (Measure.pi fun j => gaussianMixture (μ s) (L s j) v) =
      (Measure.pi fun _ : Fin N => (volume : Measure (Fin d → ℝ))).withDensity
        fun y => ENNReal.ofReal (∏ j, q s j (y j)) := by
    have : ∀ j, SigmaFinite ((volume : Measure (Fin d → ℝ)).withDensity
        fun y => ENNReal.ofReal (q s j y)) := fun j => by
      rw [← gaussianMixture_eq_withDensity _ _ hv0]; infer_instance
    simp only [gaussianMixture_eq_withDensity _ _ hv0]
    rw [Measure.pi_withDensity fun j => (measurable_mixDensity _ _ _).ennreal_ofReal]
    congr 1
    funext y
    exact (ENNReal.ofReal_prod_of_nonneg fun j _ => (hpos s j _).le).symm
  simp only
  rw [hpi, hpi]
  exact withDensity_pi_le_of_lintegral_sq_div_le (q := q s) (q' := q s') (hpos s) (hpos s')
    (fun j => measurable_mixDensity _ _ _) (fun j => measurable_mixDensity _ _ _)
    (fun j => lintegral_sq_div_mixDensity_le (fun _ => measureReal_nonneg)
      (fun _ => measureReal_nonneg) (h1 s) (h1 s') hR0 hε0 hσ hv (hR s j) (hR s' j)
      (hε s s' j)) hδ _

/-- **Masked Gaussian traces are pairwise close (Rényi order 2), whole-trace form.** As
`pairwiseClose_pi_gaussianMixture_residual` when the mean `m j` of trace `j` is the same for every
secret and every `L s j w` is within `R` of it: the cost per trace is
`wholeTraceCost R σsq = 2 exp (r / 2) (cosh r - 1)`, `r = R² / σsq`. -/
theorem pairwiseClose_pi_gaussianMixture_wholeTrace (μ : S → Measure W)
    [∀ s, IsProbabilityMeasure (μ s)] {N : ℕ} (L : S → Fin N → W → Fin d → ℝ)
    {m : Fin N → Fin d → ℝ} {R σsq : ℝ} {v : ℝ≥0} (hR0 : 0 ≤ R) (hσ : 0 < σsq) (hv : σsq ≤ v)
    (hm : ∀ s j, mixMean (fun x => (μ s).real {x}) (L s j) = m j)
    (hR : ∀ s j w, ∑ k, (L s j w k - m j k) ^ 2 ≤ R ^ 2) {δ : ℝ} (hδ : 0 < δ) :
    Cslib.Privacy.PairwiseClose (fun s => Measure.pi fun j => gaussianMixture (μ s) (L s j) v)
      (N * wholeTraceCost R σsq + log (1 / δ)) (ENNReal.ofReal δ) := by
  rw [← residualCost_zero]
  exact pairwiseClose_pi_gaussianMixture_residual μ L hR0 le_rfl hσ hv
    (fun s j w => by rw [hm]; exact hR s j w) (fun s s' j => by simp [hm]) hδ

end Traces

/-! ### Leakage components -/

/-- **Leakage components through the whole trace.** A trace has `n + 1` leakage components whose
views `x i` have the joint law `μ s` under secret `s`, with the same single marginal `ν i` for
every secret; sample `k` of trace `j` is `∑ i, ℓ j i (x i) k` plus Gaussian noise. These are the
hypotheses of the component bound of PR #13847. They make the mean of every trace
secret-independent, and if every leakage vector of component `i` is within `A i` of its mean, every
trace is within `∑ i, |A i|` of it (Minkowski), so the records are pairwise close with the
whole-trace cost `wholeTraceCost (∑ i, |A i|) σsq`: polynomial in the number of components. Only
the secret-independence of the means is used. -/
theorem pairwiseClose_pi_gaussianMixture_components_wholeTrace {S : Type*} {n : ℕ}
    {U : Fin (n + 1) → Type*} [∀ i, Fintype (U i)] [∀ i, MeasurableSpace (U i)]
    [∀ i, MeasurableSingletonClass (U i)] (μ : S → Measure (∀ i, U i))
    [∀ s, IsProbabilityMeasure (μ s)] (ν : ∀ i, U i → ℝ)
    (hμ : ∀ s i (h : U i → ℝ), ∑ x, (μ s).real {x} * h (x i) = ∑ u, ν i u * h u)
    {N d : ℕ} {ℓ : Fin N → ∀ i, U i → Fin d → ℝ} {A : Fin (n + 1) → ℝ} {σsq : ℝ} {v : ℝ≥0}
    (hσ : 0 < σsq) (hv : σsq ≤ v)
    (hA : ∀ j i u, ∑ k, (ℓ j i u k - ∑ u', ν i u' * ℓ j i u' k) ^ 2 ≤ A i ^ 2)
    {δ : ℝ} (hδ : 0 < δ) :
    Cslib.Privacy.PairwiseClose
      (fun s => Measure.pi fun j => gaussianMixture (μ s) (fun x => ∑ i, ℓ j i (x i)) v)
      (N * wholeTraceCost (∑ i, |A i|) σsq + log (1 / δ)) (ENNReal.ofReal δ) :=
  pairwiseClose_pi_gaussianMixture_wholeTrace μ (fun _ j x => ∑ i, ℓ j i (x i))
    (m := fun j k => ∑ i, ∑ u, ν i u * ℓ j i u k) (sum_nonneg fun _ _ => abs_nonneg _) hσ hv
    (fun s j => funext fun k => by
      simp only [mixMean, Finset.sum_apply, mul_sum]
      rw [Finset.sum_comm (β := ℝ) (γ := ∀ i, U i)]
      exact Finset.sum_congr rfl fun i _ => hμ s i fun u => ℓ j i u k)
    (fun s j x => by
      simpa only [Finset.sum_apply, sum_sub_distrib] using sum_sq_sum_le univ
        (fun i k => ℓ j i (x i) k - ∑ u, ν i u * ℓ j i u k) A fun i => hA j i (x i)) hδ

/-! ### A witness: a masked bit as two components -/

private theorem zmod_two_cases (r : ZMod 2) : r = 0 ∨ r = 1 := by
  revert r; decide

/-- The views `(r, x - r)` of the two shares. -/
private def bitShares (x r : ZMod 2) : Fin 2 → ZMod 2 := ![r, x - r]

/-- The law of the share views of secret `x`: the mask `r` is uniform. -/
private noncomputable def bitViewLaw (x : ZMod 2) : Measure (Fin 2 → ZMod 2) :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac (bitShares x 0) + Measure.dirac (bitShares x 1))

/-- Every single share is uniform, whatever the secret. -/
private theorem bitViewLaw_marginal (x : ZMod 2) (i : Fin 2) (h : ZMod 2 → ℝ) :
    ∑ v, (bitViewLaw x).real {v} * h (v i) =
      ∑ u : ZMod 2, (fun _ _ => (1 / 2 : ℝ)) i u * h u := by
  classical
  have hd (a v : Fin 2 → ZMod 2) : ((Measure.dirac a) {v}).toReal = if v = a then 1 else 0 := by
    rw [Measure.dirac_apply' _ (measurableSet_singleton v)]
    by_cases h : v = a
    · subst h; simp
    · simp [h, Ne.symm h]
  have hreal (v : Fin 2 → ZMod 2) : (bitViewLaw x).real {v} =
      2⁻¹ * ((if v = bitShares x 0 then 1 else 0) + (if v = bitShares x 1 then 1 else 0)) := by
    rw [measureReal_def, bitViewLaw, smul_apply, add_apply, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hd, hd]
    simp
  simp only [hreal, mul_add, add_mul, ite_mul, zero_mul, mul_ite, mul_one, mul_zero,
    sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} from rfl]
  fin_cases i <;> rcases zmod_two_cases x with rfl | rfl <;>
    simp [bitShares, show (0 : ZMod 2) - 1 = 1 from rfl, add_comm]

/-- Each share leaks its value in one sample. -/
private def bitLeak {N : ℕ} (_ : Fin N) (_ : Fin 2) (u : ZMod 2) : Fin 1 → ℝ :=
  fun _ => if u = 0 then 0 else 1

private theorem bitLeak_dev {N : ℕ} (j : Fin N) (i : Fin 2) (u : ZMod 2) :
    ∑ k, (bitLeak j i u k - ∑ u' : ZMod 2, (fun _ _ => (1 / 2 : ℝ)) i u' * bitLeak j i u' k) ^ 2 ≤
      (1 / 2) ^ 2 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} from rfl]
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod_two_cases u with rfl | rfl <;> norm_num [bitLeak, h10]

/-- A masked bit as two components, each leaking its share into one sample with noise of
variance `100`: the hypotheses of the component bridge are satisfiable, with per-trace cost
`wholeTraceCost 1 100` (`R = 1/2 + 1/2`). -/
private example {N : ℕ} {v : ℝ≥0} (hv : (100 : ℝ) ≤ v) {δ : ℝ} (hδ : 0 < δ) :
    Cslib.Privacy.PairwiseClose
      (fun x => Measure.pi fun j : Fin N =>
        gaussianMixture (bitViewLaw x) (fun y => ∑ i, bitLeak j i (y i)) v)
      (N * wholeTraceCost (∑ _i : Fin 2, |(1 / 2 : ℝ)|) 100 + log (1 / δ))
      (ENNReal.ofReal δ) := by
  have : ∀ x, IsProbabilityMeasure (bitViewLaw x) := fun x =>
    ⟨by simp [bitViewLaw, ← two_mul, ENNReal.mul_inv_cancel]⟩
  exact pairwiseClose_pi_gaussianMixture_components_wholeTrace (n := 1) bitViewLaw
    (fun _ _ => 1 / 2) (fun x i h => bitViewLaw_marginal x i h) (by norm_num) hv bitLeak_dev hδ

end Cslib.Probability
