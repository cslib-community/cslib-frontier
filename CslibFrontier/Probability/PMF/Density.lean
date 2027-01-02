/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF

/-!
# Relative density of discrete distributions

A discrete distribution `p : PMF R` has density at least `ρ : ℝ≥0∞` in `q : PMF R`
(`Cslib.Probability.PMF.HasDensity p q ρ`) when `ρ · Pr[p ∈ S] ≤ Pr[q ∈ S]` for every event
`S : Set R` ([Vadhan2016, §10.4, p. 81]). On discrete distributions this event-level relation is
equivalent to the pointwise bound `∀ r, ρ * p r ≤ q r` (`hasDensity_iff_apply_le`).

## Main definitions

* `Cslib.Probability.PMF.HasDensity`: event-level relative density `ρ · Pr[p ∈ S] ≤ Pr[q ∈ S]`.

## Main results

* `Cslib.Probability.PMF.mul_toOuterMeasure_le_mul_of_apply_le`: scaled pointwise bounds on an
  event imply the corresponding bound on its probability.
* `Cslib.Probability.PMF.hasDensity_iff_apply_le`: equivalence with pointwise domination
  `∀ r, ρ * p r ≤ q r`.

## References

* [S. Vadhan, *The Complexity of Differential Privacy*][Vadhan2016], §10.4 (printed p. 81 / PDF
  p. 82) of the August 9, 2016 tutorial manuscript.
-/

open scoped ENNReal

public section

namespace Cslib.Probability.PMF

variable {R : Type*}

/-- **Relative density** ([Vadhan2016, §10.4, p. 81]): distribution `p` has density at least `ρ`
in `q` when `ρ · Pr[p ∈ S] ≤ Pr[q ∈ S]` for every event `S`. -/
@[expose] def HasDensity (p q : PMF R) (ρ : ℝ≥0∞) : Prop :=
  ∀ S : Set R, ρ * p.toOuterMeasure S ≤ q.toOuterMeasure S

/-- A scaled pointwise bound on an event also holds for its probability. -/
theorem mul_toOuterMeasure_le_mul_of_apply_le {p q : PMF R} {a b : ℝ≥0∞}
    (S : Set R) (h : ∀ r ∈ S, a * p r ≤ b * q r) :
    a * p.toOuterMeasure S ≤ b * q.toOuterMeasure S := by
  rw [p.toOuterMeasure_apply, q.toOuterMeasure_apply, ← tsum_subtype S p, ← tsum_subtype S q,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun r => h r r.property

/-- On discrete distributions, event-level relative density is equivalent to the pointwise bound
`∀ r, ρ * p r ≤ q r`. -/
theorem hasDensity_iff_apply_le {p q : PMF R} {ρ : ℝ≥0∞} :
    HasDensity p q ρ ↔ ∀ r : R, ρ * p r ≤ q r := by
  constructor
  · intro h r
    simpa only [PMF.toOuterMeasure_apply_singleton] using h {r}
  · intro h S
    simpa only [one_mul] using
      mul_toOuterMeasure_le_mul_of_apply_le (p := p) (q := q) (a := ρ) (b := 1) S
        (fun r _ => by simpa only [one_mul] using h r)

end Cslib.Probability.PMF
