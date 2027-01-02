/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Moments.Tilted
import CslibFrontier.Probability.DonskerVaradhan

/-!
# Nonattainment in the Gibbs variational principle

Tilting a uniform law by a negative potential damps the singularity at zero.
Reversing the tilt recovers the original law, under which the positive
potential has infinite expectation.
-/

public section

namespace Cslib.Probability

open MeasureTheory InformationTheory Real Set
open scoped ENNReal

/-- Attainment criterion for real potentials with finite exponential moment.
This corrects the maximizer assertion in [PolyanskiyWu2025], CUP prepublication
2024-08-16, Proposition 4.7, p. 74, in the domain of
`log_integral_exp_eq_sSup`. The tilt is the only possible maximizer. -/
theorem exists_gibbs_maximizer_iff {X : Type*} [MeasurableSpace X]
    {Q : Measure X} [IsProbabilityMeasure Q] {f : X → ℝ}
    (he : Integrable (fun x => exp (f x)) Q) :
    (∃ P : Measure X, IsProbabilityMeasure P ∧ klDiv P Q ≠ ⊤ ∧ Integrable f P ∧
      (∫ x, f x ∂P) - (klDiv P Q).toReal = log (∫ x, exp (f x) ∂Q)) ↔
      Integrable f (Q.tilted f) := by
  have : IsProbabilityMeasure (Q.tilted f) := isProbabilityMeasure_tilted he
  constructor
  · rintro ⟨P, hP, h, hi, ha⟩
    have ht := freeEnergy_eq_tilted_iff h zero_lt_one hi.neg
      (by simpa using he)
    simp only [Pi.neg_apply, neg_mul, one_mul, neg_neg, div_one, integral_neg] at ht
    have hz : P = Q.tilted f := ht.mp (by linarith)
    exact hz ▸ hi
  intro hi
  refine ⟨_, this, klDiv_tilted_self_ne_top he hi, hi, ?_⟩
  rw [toReal_klDiv_tilted_self he hi, sub_sub_cancel]

/-- Counterexample to the attainment assertion of [PolyanskiyWu2025],
CUP prepublication 2024-08-16, Proposition 4.7, p. 74. Even for a real
test with finite positive exponential moment, the proposed maximizer
can lie outside the finite-divergence domain. -/
theorem exists_integrable_exp_klDiv_tilted_eq_top :
    ∃ (Q : Measure ℝ) (f : ℝ → ℝ), IsProbabilityMeasure Q ∧ Measurable f ∧
      Integrable (fun x => exp (f x)) Q ∧ klDiv (Q.tilted f) Q = ⊤ := by
  let P := volume.restrict (Ioc (0 : ℝ) 1)
  have : IsProbabilityMeasure P := ⟨by simp [P]⟩
  let f := fun x : ℝ => |x⁻¹|
  have hm : Measurable f := by unfold f; fun_prop
  have hi : Integrable (fun x => exp ((-f) x)) P := by
    refine (integrable_const (μ := P) (1 : ℝ)).mono_nonneg (by fun_prop)
      (ae_of_all _ fun x => (exp_pos _).le) (ae_of_all _ fun x => ?_)
    exact exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
  let Q := P.tilted (-f)
  have hQ : IsProbabilityMeasure Q := isProbabilityMeasure_tilted hi
  have he : Integrable (fun x => exp (f x)) Q := by
    unfold Q
    rw [integrable_tilted_iff hi]
    simp [← exp_add]
  refine ⟨Q, f, hQ, hm, he, ?_⟩
  rw [show Q.tilted f = P by unfold Q; rw [tilted_tilted hi]; simp]
  by_contra h
  have hf := integrable_of_lintegral_exp_ne_top h hm (fun _ => abs_nonneg _) (by
    rw [← ofReal_integral_eq_lintegral_ofReal he (ae_of_all _ fun _ => (exp_pos _).le)]
    exact ENNReal.ofReal_ne_top)
  have hu : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (hf.mono' (by fun_prop) (ae_of_all _ fun x => by simp [f]))
  simp [intervalIntegrable_inv_iff] at hu

end Cslib.Probability
