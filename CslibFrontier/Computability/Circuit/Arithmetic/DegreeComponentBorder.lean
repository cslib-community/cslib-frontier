/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Border
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import CslibFrontier.Computability.Circuit.Arithmetic.Homogenization

/-!
# Degree-component border circuits

The degree-component border size of [OpenAI2026HamiltonianPermanent, Section 1] is defined for
a form of degree `d` using Zariski closure over an algebraic closure of the base field. Here the
witness has coefficients in Laurent series over the coefficient ring of `P`, and the predicate
ignores the other components of `P`. For the source's geometric model over a field, the relevant
Laurent-series formulation extends scalars to its algebraic closure. The size bound here counts
nodes via `ComputedWithin`, while the source counts binary arithmetic gates. Connecting the models
requires relating these size conventions and the Laurent-series witnesses to the Zariski closure.

## Main definition

* `ApproximatedWithinDegree`: a node bound for a Laurent-series witness whose degree-`d`
  component approximates the degree-`d` component of `P`.

## Main results

* `ApproximatedWithin.atDegree`: an ordinary border witness gives a witness at each degree.
* `ApproximatedWithinDegree.homogeneousComponent`: homogenization gives an ordinary border witness
  for the degree-`d` component at quadratic overhead in `d`.
-/

public section

namespace Cslib.Circuits.Arithmetic

open MvPolynomial

variable {K σ : Type*} [CommRing K]

/-- `P` is approximated in degree `d` within `s` nodes if a Laurent-series circuit of that size
has degree-`d` coefficients with no negative powers of `ε` and constant terms matching `P`. -/
@[expose] def ApproximatedWithinDegree (P : MvPolynomial σ K) (d s : ℕ) : Prop :=
  ∃ Q : MvPolynomial σ (LaurentSeries K),
    Approximates (homogeneousComponent d Q) (homogeneousComponent d P) ∧ ComputedWithin Q s

/-- An ordinary border circuit is valid at each degree with its original size. -/
theorem ApproximatedWithin.atDegree {P : MvPolynomial σ K} {s : ℕ} (h : ApproximatedWithin P s)
    (d : ℕ) : ApproximatedWithinDegree P d s := by
  obtain ⟨Q, hQ, hc⟩ := h
  refine ⟨Q, ?_, hc⟩
  intro e i hi
  by_cases he : e.degree = d
  · simpa only [coeff_homogeneousComponent, he, ite_true] using hQ e i hi
  · simp [coeff_homogeneousComponent, he]

/-- Homogenization extracts the constrained component as an ordinary border circuit. -/
theorem ApproximatedWithinDegree.homogeneousComponent {P : MvPolynomial σ K} {d s : ℕ}
    (h : ApproximatedWithinDegree P d s) :
    ApproximatedWithin (homogeneousComponent d P) (1 + 3 * (d + 1) ^ 2 * s) := by
  obtain ⟨Q, hQ, hc⟩ := h
  exact ⟨MvPolynomial.homogeneousComponent d Q, hQ, hc.homogeneousComponent d⟩

end Cslib.Circuits.Arithmetic
