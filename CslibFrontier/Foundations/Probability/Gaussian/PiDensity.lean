/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
import CslibFrontier.Foundations.MeasureTheory.Constructions.PiWithDensity
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The density of a Gaussian vector with independent coordinates

The law of a vector of independent Gaussian coordinates `𝓝(c k, v)` on `Fin d → ℝ` has the product
density `Cslib.Probability.gaussProd c v` (`Cslib.Probability.pi_gaussianReal_eq_withDensity`),
which is nonnegative, measurable, integrable, with integral `1` when `v ≠ 0`. The sum of two
independent such vectors is again one, with the means and the variances added
(`Cslib.Probability.map_add_prod_pi_gaussianReal`).

## Main definitions

* `Cslib.Probability.gaussProd`.

## Main results

* `Cslib.Probability.pi_gaussianReal_eq_withDensity`, `Cslib.Probability.integral_gaussProd`,
  `Cslib.Probability.map_add_prod_pi_gaussianReal`.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The density of `𝓝(c, v • 1)` on `Fin d → ℝ`: a product of Gaussian densities. -/
@[expose] noncomputable def gaussProd (c : Fin d → ℝ) (v : ℝ≥0) (x : Fin d → ℝ) : ℝ :=
  ∏ k, gaussianPDFReal (c k) v (x k)

/-- The density `gaussProd` is nonnegative. -/
theorem gaussProd_nonneg (c : Fin d → ℝ) (v : ℝ≥0) (x : Fin d → ℝ) :
    0 ≤ gaussProd c v x :=
  Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _

/-- The density `gaussProd` is measurable. -/
theorem measurable_gaussProd (c : Fin d → ℝ) (v : ℝ≥0) : Measurable (gaussProd c v) :=
  Finset.measurable_prod _ fun k _ => (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply k)

/-- The density `gaussProd` is integrable. -/
theorem integrable_gaussProd (c : Fin d → ℝ) (v : ℝ≥0) : Integrable (gaussProd c v) := by
  rw [volume_pi]
  exact Integrable.fintype_prod (f := fun k => gaussianPDFReal (c k) v)
    fun _ => integrable_gaussianPDFReal _ _

/-- `∫ gaussProd c v = 1` for `v ≠ 0`. -/
theorem integral_gaussProd (c : Fin d → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x, gaussProd c v x = 1 := by
  simp only [gaussProd, integral_fintype_prod_volume_eq_prod,
    integral_gaussianPDFReal_eq_one _ hv, Finset.prod_const_one]

/-- A product of Gaussians has the product density `gaussProd`. -/
theorem pi_gaussianReal_eq_withDensity (c : Fin d → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Measure.pi (fun k => gaussianReal (c k) v) =
      volume.withDensity fun x => ENNReal.ofReal (gaussProd c v x) := by
  have : ∀ k, SigmaFinite (volume.withDensity (gaussianPDF (c k) v)) := fun k => by
    rw [← gaussianReal_of_var_ne_zero _ hv]; infer_instance
  simp only [gaussianReal_of_var_ne_zero _ hv]
  rw [Measure.pi_withDensity fun k => measurable_gaussianPDF _ _, ← volume_pi]
  congr 1
  funext x
  rw [gaussProd, ENNReal.ofReal_prod_of_nonneg fun k _ => gaussianPDFReal_nonneg _ _ _]
  rfl

/-- **The sum of two independent Gaussian vectors** with independent coordinates: the means and
the variances add. -/
theorem map_add_prod_pi_gaussianReal (m₁ m₂ : Fin d → ℝ) (v₁ v₂ : ℝ≥0) :
    ((Measure.pi fun k => gaussianReal (m₁ k) v₁).prod
        (Measure.pi fun k => gaussianReal (m₂ k) v₂)).map (fun z => z.1 + z.2) =
      Measure.pi fun k => gaussianReal (m₁ k + m₂ k) (v₁ + v₂) := by
  rw [← (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin d) _ _).map_eq, Measure.map_map
    (by fun_prop) (MeasurableEquiv.measurable _)]
  have : (fun z : (Fin d → ℝ) × (Fin d → ℝ) => z.1 + z.2) ∘
      MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin d) = fun x k => (x k).1 + (x k).2 := rfl
  rw [this, Measure.pi_map_pi (f := fun _ (p : ℝ × ℝ) => p.1 + p.2) (fun _ => by fun_prop)]
  congr 1
  funext k
  exact gaussianReal_conv_gaussianReal

end Cslib.Probability
