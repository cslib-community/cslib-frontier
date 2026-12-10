/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Distinguishing.MeasuredFloor
public import CslibFrontier.Probability.Divergence.FisherDitherCert
import CslibFrontier.Foundations.MeasureTheory.Constructions.PiWithDensity
import CslibFrontier.Foundations.Probability.Gaussian.Real
import CslibFrontier.Probability.Distinguishing.CovarianceFloor
import CslibFrontier.Probability.Distinguishing.IndependentNoise
import CslibFrontier.Probability.Divergence.FisherMixture
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.ProductMeasure

/-!
# A measured noise floor with a declared dither

The attack traces of a board are a signal plus Gaussian noise plus an injected dither: in trace
`j`, `x_j = s_b j + G_j + D_j`, where `G_j` is Gaussian with covariance `K'_j` and the `d`
coordinates of `D_j` are drawn independently from a finite dither law (`Cslib.Probability.ditherLaw`
with levels `D t` and probabilities `w t`), everything independent of the secret `b`. Before the
attack the board's noise floor is measured with the dither switched off: `m` noise-only records,
Gaussian with covariance `K` (the test of `Probability/Distinguishing/MeasuredFloor`), and the
traces are released only if the floor test at level `v` accepts.

* `Cslib.Probability.abs_measureReal_pi_conv_ditherLaw_sub_le`: if every `K'_j - v I` is positive
  semidefinite and the dithered floor `f = ∑ t, w t φ(· - D t)` of variance `v` has Fisher
  information at most `J`, every test on the `N` traces has advantage at most `√(N a² J) / 2`.
  The Gaussian noise is a white floor of variance `v` plus independent noise
  (`Cslib.Probability.map_ofLp_multivariateGaussian_eq_pi_conv`); the floor plus the dither has
  density `f` in each coordinate, and the rest of the noise never helps
  (`Cslib.Probability.abs_measureReal_conv_sub_le`). The bound is then the Fisher-information
  bound of `Probability/Divergence/FisherHellinger`.
* `Cslib.Probability.abs_measureReal_floorAccept_prod_conv_ditherLaw_sub_le`: with the measured
  floor, every event of the released record has advantage at most
  `max (√(N a² J) / 2) (√(q e^{1-q})^m)`.

Two hypotheses carry the measurement. The test windows have the dither off, so the test sees only
the Gaussian part `K`; and the Gaussian part is stationary between the test and the attack
(`K'_j ⪰ K`). The Fisher information `J` is that of the declared dither on a floor of exactly the
test level `v`: a kernel-checked `J` comes from `Cslib.Probability.DitherFisherCert`. A larger
floor is covered because the excess is part of the independent noise.

## Main definitions

* `Cslib.Probability.ditherLaw`: the law of a finite dither.

## Main results

* `Cslib.Probability.abs_measureReal_pi_conv_ditherLaw_sub_le`: the advantage bound with a
  covariance floor and a dither.
* `Cslib.Probability.abs_measureReal_floorAccept_prod_conv_ditherLaw_sub_le`: the measured version.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory Matrix WithLp Set
open scoped ENNReal NNReal

variable {T : Type*} [Fintype T]

/-- The **law of a finite dither**: the level `D t` with probability `w t`. -/
noncomputable def ditherLaw (w D : T → ℝ) : Measure ℝ :=
  ∑ t, ENNReal.ofReal (w t) • Measure.dirac (D t)

variable {w D : T → ℝ}

/-- The dither law is a probability measure when the weights are nonnegative and sum to `1`. -/
private theorem isProbabilityMeasure_ditherLaw (hw : ∀ t, 0 ≤ w t) (hw1 : ∑ t, w t = 1) :
    IsProbabilityMeasure (ditherLaw w D) := by
  refine ⟨?_⟩
  simp only [ditherLaw, sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun t _ => hw t, hw1, ENNReal.ofReal_one]

/-- Convolution distributes over a finite sum of finite measures on the left. -/
private theorem finset_sum_conv {ι : Type*} (s : Finset ι) (μ : ι → Measure ℝ)
    [∀ i, IsFiniteMeasure (μ i)] (ν : Measure ℝ) [SFinite ν] :
    IsFiniteMeasure (∑ i ∈ s, μ i) ∧ (∑ i ∈ s, μ i) ∗ ν = ∑ i ∈ s, μ i ∗ ν := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by rw [Finset.sum_empty]; infer_instance, by simp⟩
  | insert i s hi ih =>
    obtain ⟨_, ih⟩ := ih
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Measure.add_conv, ih]
    exact ⟨inferInstance, rfl⟩

/-- A finite sum of densities is the sum of the measures with these densities. -/
private theorem withDensity_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    volume.withDensity (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, volume.withDensity (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [← ih, ← withDensity_add_left (hf i)]
    rfl

/-- **A Gaussian plus an independent dither has the dithered density**: `𝓝(m, v) ∗ ditherLaw w D`
has the density `x ↦ ∑ t, w t φ(x - m - D t)`. -/
private theorem gaussianReal_conv_ditherLaw (hw : ∀ t, 0 ≤ w t) (hw1 : ∑ t, w t = 1) {v : ℝ≥0}
    (hv : v ≠ 0) (m : ℝ) :
    gaussianReal m v ∗ ditherLaw w D = volume.withDensity fun x =>
      ENNReal.ofReal (∑ t, w t * gaussianPDFReal (D t) v (x - m)) := by
  have := isProbabilityMeasure_ditherLaw (D := D) hw hw1
  have hfin (t : T) : IsFiniteMeasure (ENNReal.ofReal (w t) • Measure.dirac (D t)) :=
    ⟨by simp⟩
  rw [Measure.conv_comm, ditherLaw, (finset_sum_conv _ _ _).2]
  have e (t : T) : (ENNReal.ofReal (w t) • Measure.dirac (D t)) ∗ gaussianReal m v =
      volume.withDensity fun x => ENNReal.ofReal (w t * gaussianPDFReal (D t) v (x - m)) := by
    rw [Measure.conv_smul_left, Measure.dirac_conv,
      show (fun y => D t + y) = (· + D t) from funext fun y => add_comm _ _,
      gaussianReal_map_add_const, gaussianReal_of_var_ne_zero _ hv,
      ← withDensity_smul _ (measurable_gaussianPDF _ _)]
    congr 1
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, gaussianPDF, gaussianPDFReal_sub, add_comm (D t) m,
      ENNReal.ofReal_mul (hw t)]
  simp only [e]
  rw [← withDensity_finset_sum _ _ fun t => by fun_prop]
  congr 1
  funext x
  rw [ENNReal.ofReal_sum_of_nonneg fun t _ =>
    mul_nonneg (hw t) (gaussianPDFReal_nonneg _ _ _)]

/-- The law of `N` traces of `d` dithered samples, flattened to `N d` coordinates, is a product of
densities. -/
private theorem pi_pi_conv_ditherLaw_eq (hw : ∀ t, 0 ≤ w t) (hw1 : ∑ t, w t = 1) {v : ℝ≥0}
    (hv : v ≠ 0) {N d : ℕ} (s : Fin N → Fin d → ℝ) :
    (Measure.pi fun j => Measure.pi fun k => gaussianReal (s j k) v ∗ ditherLaw w D) =
      (volume.withDensity fun x : Fin N × Fin d → ℝ => ENNReal.ofReal
        (∏ p, ∑ t, w t * gaussianPDFReal (D t) v (x p - s p.1 p.2))).map
        (MeasurableEquiv.curry _ _ ℝ) := by
  have := isProbabilityMeasure_ditherLaw (D := D) hw hw1
  have h1 := Measure.infinitePi_map_curry fun j k => gaussianReal (s j k) v ∗ ditherLaw w D
  simp only [Measure.infinitePi_eq_pi] at h1
  rw [← h1]
  congr 1
  have hd (p : Fin N × Fin d) : gaussianReal (s p.1 p.2) v ∗ ditherLaw w D =
      volume.withDensity fun x => ENNReal.ofReal
        (∑ t, w t * gaussianPDFReal (D t) v (x - s p.1 p.2)) :=
    gaussianReal_conv_ditherLaw hw hw1 hv _
  have hsf (p : Fin N × Fin d) : SigmaFinite (volume.withDensity fun x => ENNReal.ofReal
      (∑ t, w t * gaussianPDFReal (D t) v (x - s p.1 p.2))) := by
    rw [← hd]; infer_instance
  rw [show (fun p : Fin N × Fin d => gaussianReal (s p.1 p.2) v ∗ ditherLaw w D) = _ from
    funext hd, Measure.pi_withDensity fun p => by fun_prop, ← volume_pi]
  congr 1
  funext x
  rw [ENNReal.ofReal_prod_of_nonneg fun p _ => Finset.sum_nonneg fun t _ =>
    mul_nonneg (hw t) (gaussianPDFReal_nonneg _ _ _)]

/-- **Dithered white floors on `N` traces of `d` samples.** If the dithered floor
`f = ∑ t, w t φ(· - D t)` of variance `v` has Fisher information at most `J`, and the means differ
by at most `a` per trace in Euclidean norm, every event has advantage at most `√(N a² J) / 2`. The
`N d` coordinates are flattened through `MeasurableEquiv.curry` so that the bound of
`Probability/Divergence/FisherHellinger` applies to independent coordinates. -/
private theorem abs_measureReal_pi_pi_conv_ditherLaw_sub_le (hw : ∀ t, 0 ≤ w t)
    (hw1 : ∑ t, w t = 1) {v : ℝ≥0} (hv : v ≠ 0) {J : ℝ}
    (hJ : fisherInformation (fun x => ∑ t, w t * gaussianPDFReal (D t) v x) ≤ J) {N d : ℕ}
    {s₀ s₁ : Fin N → Fin d → ℝ} {a : ℝ} (hs : ∀ j, ∑ k, (s₀ j k - s₁ j k) ^ 2 ≤ a ^ 2)
    {A : Set (Fin N → Fin d → ℝ)} (hA : MeasurableSet A) :
    |(Measure.pi fun j => Measure.pi fun k => gaussianReal (s₀ j k) v ∗ ditherLaw w D).real A -
        (Measure.pi fun j => Measure.pi fun k => gaussianReal (s₁ j k) v ∗ ditherLaw w D).real A| ≤
      √(N * a ^ 2 * J) / 2 := by
  have := isProbabilityMeasure_ditherLaw (D := D) hw hw1
  set g := fun x => ∑ t, w t * gaussianPDFReal (D t) v x
  have hg0 : 0 ≤ g := fun x => Finset.sum_nonneg fun t _ =>
    mul_nonneg (hw t) (gaussianPDFReal_nonneg _ _ _)
  have hflat := pi_pi_conv_ditherLaw_eq (D := D) (N := N) (d := d) hw hw1 hv
  have hc : Measurable (MeasurableEquiv.curry (Fin N) (Fin d) ℝ) :=
    (MeasurableEquiv.curry _ _ ℝ).measurable
  rw [hflat s₀, hflat s₁, map_measureReal_apply hc hA, map_measureReal_apply hc hA]
  have hgi : Integrable g :=
    integrable_finsetSum _ fun t _ => (integrable_gaussianPDFReal _ _).const_mul _
  have hg1 : ∫ x, g x = 1 := by
    simp only [g, integral_finsetSum _ fun t _ => (integrable_gaussianPDFReal _ v).const_mul _,
      integral_const_mul, integral_gaussianPDFReal_eq_one _ hv, mul_one, hw1]
  have hac (a b : ℝ) : AbsolutelyContinuousOnInterval (fun x => √(g x)) a b :=
    ContDiffOn.absolutelyContinuousOnInterval (ContDiff.contDiffOn (ContDiff.sqrt (by fun_prop)
      fun x => (sum_gaussianPDFReal_pos hw hw1 hv x).ne'))
  have hJi : Integrable fun x => deriv (fun y => √(g y)) x ^ 2 :=
    integrable_deriv_sqrt_sum_sq hw (fun _ x => gaussianPDFReal_nonneg _ _ x)
      (fun _ => (contDiff_gaussianPDFReal (n := 1) _ _).differentiable one_ne_zero)
      fun _ => integrable_deriv_sqrt_gaussianPDFReal_sq _ hv
  have key := abs_measureReal_withDensity_prod_sub_le (f := fun _ => g) (fun _ => hg0)
    (fun _ => hgi) (fun _ => hg1) (fun _ => hac) (fun _ => hJi) (fun p => s₀ p.1 p.2)
    (fun p => s₁ p.1 p.2) ((MeasurableEquiv.curry (Fin N) (Fin d) ℝ).measurable hA)
  beta_reduce at key
  refine key.trans ?_
  have hJ0 := fisherInformation_nonneg g
  gcongr
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  calc fisherInformation g * ∑ j, ∑ k, (s₀ j k - s₁ j k) ^ 2
      ≤ J * ∑ _j : Fin N, a ^ 2 :=
        mul_le_mul hJ (Finset.sum_le_sum fun j _ => hs j)
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (hJ0.trans hJ)
    _ = N * a ^ 2 * J := by simp; ring

/-- **A covariance floor plus a declared dither.** Let `N` traces of `d` samples be the signal
`s_b j` plus Gaussian noise with covariance `K j` plus a dither drawn independently for each sample
from `ditherLaw w D`, all independent. If every `K j - v I` is positive semidefinite, the dithered
floor `f = ∑ t, w t φ(· - D t)` of variance `v` has Fisher information at most `J`, and the signals
differ by at most `a` per trace in Euclidean norm, every test has advantage at most
`√(N a² J) / 2`. -/
theorem abs_measureReal_pi_conv_ditherLaw_sub_le (hw : ∀ t, 0 ≤ w t) (hw1 : ∑ t, w t = 1)
    {v : ℝ≥0} (hv : v ≠ 0) {J : ℝ}
    (hJ : fisherInformation (fun x => ∑ t, w t * gaussianPDFReal (D t) v x) ≤ J) {N d : ℕ}
    {K : Fin N → Matrix (Fin d) (Fin d) ℝ} (hK : ∀ j, (K j - (v : ℝ) • 1).PosSemidef)
    {s₀ s₁ : Fin N → Fin d → ℝ} {a : ℝ} (hs : ∀ j, ∑ k, (s₀ j k - s₁ j k) ^ 2 ≤ a ^ 2)
    (A : Set (Fin N → Fin d → ℝ)) :
    |(Measure.pi fun j => (multivariateGaussian (toLp 2 (s₀ j)) (K j)).map ofLp ∗
          Measure.pi fun _ : Fin d => ditherLaw w D).real A -
        (Measure.pi fun j => (multivariateGaussian (toLp 2 (s₁ j)) (K j)).map ofLp ∗
          Measure.pi fun _ : Fin d => ditherLaw w D).real A| ≤
      √(N * a ^ 2 * J) / 2 := by
  have := isProbabilityMeasure_ditherLaw (D := D) hw hw1
  have hρ (j : Fin N) : IsProbabilityMeasure
      ((multivariateGaussian 0 (K j - (v : ℝ) • 1)).map ofLp) :=
    inferInstance
  set ρ := Measure.pi fun j => (multivariateGaussian 0 (K j - (v : ℝ) • 1)).map ofLp
  have hlaw (s : Fin N → Fin d → ℝ) :
      (Measure.pi fun j => (multivariateGaussian (toLp 2 (s j)) (K j)).map ofLp ∗
          Measure.pi fun _ : Fin d => ditherLaw w D) =
        (Measure.pi fun j => Measure.pi fun k => gaussianReal (s j k) v ∗ ditherLaw w D) ∗ ρ := by
    have hj (j : Fin N) : (multivariateGaussian (toLp 2 (s j)) (K j)).map ofLp ∗
        Measure.pi (fun _ : Fin d => ditherLaw w D) =
        (Measure.pi fun k => gaussianReal (s j k) v ∗ ditherLaw w D) ∗
          (multivariateGaussian 0 (K j - (v : ℝ) • 1)).map ofLp := by
      rw [map_ofLp_multivariateGaussian_eq_pi_conv _ v (hK j), Measure.conv_assoc,
        Measure.conv_comm (multivariateGaussian 0 _ |>.map ofLp), ← Measure.conv_assoc,
        ← pi_conv]
    simp_rw [hj]
    exact pi_conv _ _
  rw [hlaw, hlaw]
  exact abs_measureReal_conv_sub_le ρ
    (fun B hB => abs_measureReal_pi_pi_conv_ditherLaw_sub_le hw hw1 hv hJ hs hB) A

/-- **A measured floor with a declared dither.** Before the attack, `m` noise-only records of the
board are taken with the dither switched off: Gaussian with mean `0` and covariance `K`,
independent of the secret and of the attack traces. The `N` attack traces are released only if
the floor test with margin `q ≥ 1` at level `v` accepts. The attack traces are `s_b j` plus
Gaussian noise with covariance `K' j ⪰ K` (stationarity) plus a dither drawn independently for
each sample from `ditherLaw w D`, all independent, and the signals differ by at most `a` per trace.
If the dithered floor `f = ∑ t, w t φ(· - D t)` of variance `v` has Fisher information at most `J`,
every event of the released record has advantage at most
`max (√(N a² J) / 2) (√(q e^{1-q})^m)`. -/
theorem abs_measureReal_floorAccept_prod_conv_ditherLaw_sub_le {m N d : ℕ}
    {K : Matrix (Fin d) (Fin d) ℝ} (hK : K.PosSemidef) {K' : Fin N → Matrix (Fin d) (Fin d) ℝ}
    (hstat : ∀ j, (K' j - K).PosSemidef) (hw : ∀ t, 0 ≤ w t) (hw1 : ∑ t, w t = 1) {v : ℝ≥0}
    (hv : v ≠ 0) {J : ℝ}
    (hJ : fisherInformation (fun x => ∑ t, w t * gaussianPDFReal (D t) v x) ≤ J) {q a : ℝ}
    (hq : 1 ≤ q) {s₀ s₁ : Fin N → Fin d → ℝ} (hs : ∀ j, ∑ k, (s₀ j k - s₁ j k) ^ 2 ≤ a ^ 2)
    (B : Set ((Fin m → Fin d → ℝ) × (Fin N → Fin d → ℝ))) :
    |((Measure.pi fun _ : Fin m => (multivariateGaussian 0 K).map ofLp).prod
          (Measure.pi fun j => (multivariateGaussian (toLp 2 (s₀ j)) (K' j)).map ofLp ∗
            Measure.pi fun _ : Fin d => ditherLaw w D)).real (B ∩ floorAccept q v ×ˢ univ) -
        ((Measure.pi fun _ : Fin m => (multivariateGaussian 0 K).map ofLp).prod
          (Measure.pi fun j => (multivariateGaussian (toLp 2 (s₁ j)) (K' j)).map ofLp ∗
            Measure.pi fun _ : Fin d => ditherLaw w D)).real (B ∩ floorAccept q v ×ˢ univ)| ≤
      max (√(N * a ^ 2 * J) / 2) (√(q * Real.exp (1 - q)) ^ m) := by
  have := isProbabilityMeasure_ditherLaw (D := D) hw hw1
  have hG (s : Fin d → ℝ) (j : Fin N) :
      IsProbabilityMeasure ((multivariateGaussian (toLp 2 s) (K' j)).map ofLp) :=
    inferInstance
  have hv0 : (0 : ℝ) < v := by positivity
  exact abs_measureReal_floorAccept_prod_sub_le_of_posSemidef hK hq hv0 _ _
    (fun hgood A _ => abs_measureReal_pi_conv_ditherLaw_sub_le hw hw1 hv hJ
      (fun j => by simpa using (hstat j).add hgood) hs A) B

end Cslib.Probability
