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

The degree-component border model of [OpenAI2026HamiltonianPermanent, Section 1] constrains
only the coefficients of the specified degree. Here the approximating circuit has Laurent-series
coefficients and the size bound counts nodes via `ComputedWithin`. Homogenization recovers
an ordinary border circuit for that component at quadratic overhead in the degree.
-/

public section

namespace Cslib.Circuits.Arithmetic

open MvPolynomial

variable {K σ : Type*} [Field K]

/-- A size-`s` Laurent-series circuit whose degree-`d` coefficients specialize to those of `P`. -/
@[expose] def ApproximatedWithinDegree (P : MvPolynomial σ K) (d s : ℕ) : Prop :=
  ∃ Q : MvPolynomial σ (LaurentSeries K), ComputedWithin Q s ∧
    ∀ e : σ →₀ ℕ, e.degree = d → ∀ i : ℤ, i ≤ 0 →
      (Q.coeff e).coeff i = if i = 0 then P.coeff e else 0

/-- An ordinary border circuit is valid at each degree with its original size. -/
theorem ApproximatedWithin.atDegree {P : MvPolynomial σ K} {s : ℕ} (h : ApproximatedWithin P s)
    (d : ℕ) : ApproximatedWithinDegree P d s := by
  obtain ⟨Q, hQ, hc⟩ := h
  exact ⟨Q, hc, fun e _ => hQ e⟩

/-- Homogenization extracts the constrained component as an ordinary border circuit. -/
theorem ApproximatedWithinDegree.homogeneousComponent {P : MvPolynomial σ K} {d s : ℕ}
    (h : ApproximatedWithinDegree P d s) :
    ApproximatedWithin (homogeneousComponent d P) (1 + 3 * (d + 1) ^ 2 * s) := by
  obtain ⟨Q, hc, hQ⟩ := h
  refine ⟨_, ?_, hc.homogeneousComponent d⟩
  intro e i hi
  by_cases he : e.degree = d
  · simpa only [coeff_homogeneousComponent, he, ite_true] using hQ e he i hi
  · simp [coeff_homogeneousComponent, he]

end Cslib.Circuits.Arithmetic
