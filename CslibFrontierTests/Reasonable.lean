/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

import CslibFrontier.Foundations.Probability.Multilinear.Bonami
import Mathlib.Probability.UniformOn

/-! # Sharpness witnesses for reasonable random variables

A uniform bit read as `0` or `1` is `2`-reasonable but not `1`-reasonable; a sparse sign is
`10`-reasonable but not `9`-reasonable, and its degree-`2` product `z₀ z₁` is `100`-reasonable
but not `99`-reasonable, witnessing sharpness of the Bonami Lemma (O'Donnell, Corollary 9.6). -/

namespace CslibFrontierTests.Reasonable

open MeasureTheory ProbabilityTheory

/-- A uniform bit read as `0` or `1` is not `1`-reasonable: `𝔼 X ^ 4 = 1 / 2` exceeds
`(𝔼 X ^ 2) ^ 2 = 1 / 4`. (It is `2`-reasonable.) -/
example : ¬ IsReasonable 1 (fun b : Bool => if b then (1 : ℝ) else 0)
      (uniformOn (Set.univ : Set Bool)) ∧
    IsReasonable 2 (fun b : Bool => if b then (1 : ℝ) else 0)
      (uniformOn (Set.univ : Set Bool)) := by
  simp only [isReasonable_uniformOn_univ_iff, Finset.expect_eq_sum_div_card, Fintype.sum_bool,
    Finset.card_univ, Fintype.card_bool]
  norm_num

/-! ### The Bonami Lemma for a `10`-reasonable variable -/

/-- A sparse sign: `1` and `-1` with probability `1 / 20` each and `0` otherwise, as a function of
a uniformly random point of `Fin 20`. -/
noncomputable def sparseSign (x : Fin 20) : ℝ := if x = 0 then 1 else if x = 1 then -1 else 0

/-- The law of `sparseSign` on `ℝ`. -/
noncomputable abbrev sparseSignLaw : Measure ℝ :=
  (uniformOn (Set.univ : Set (Fin 20))).map sparseSign

theorem hasLaw_sparseSign : HasLaw sparseSign sparseSignLaw (uniformOn Set.univ) :=
  ⟨(measurable_of_countable _).aemeasurable, rfl⟩

/-- The sparse sign has `E[z²] = 1 / 10` and `E[z⁴] = 1 / 10 = 10 E[z²] ^ 2`: it is
`10`-reasonable but not `9`-reasonable, so Hypothesis 11.65 does not apply. -/
theorem isReasonable_sparseSign :
    IsReasonable 10 id sparseSignLaw ∧ ¬ IsReasonable 9 id sparseSignLaw := by
  simp only [← hasLaw_sparseSign.isReasonable_iff, isReasonable_uniformOn_univ_iff,
    Finset.expect_eq_sum_div_card, Fin.sum_univ_succ, Finset.card_univ, Fintype.card_fin,
    sparseSign]
  norm_num

/-- The sparse sign has mean `0` and third moment `0`. -/
theorem integral_sparseSign :
    ∫ z, z ∂sparseSignLaw = 0 ∧ ∫ z, z ^ 3 ∂sparseSignLaw = 0 := by
  rw [← hasLaw_sparseSign.integral_comp (f := fun z => z) (by fun_prop),
    ← hasLaw_sparseSign.integral_comp (f := fun z => z ^ 3) (by fun_prop),
    integral_uniformOn_univ, integral_uniformOn_univ]
  norm_num [Finset.expect_eq_sum_div_card, Fin.sum_univ_succ, sparseSign]

/-- **Corollary 9.6** with `B = 10 > 9`: every polynomial in two independent sparse signs, which
has degree at most `2`, is `max(10, 9) ^ 2 = 100`-reasonable. -/
example (c : Finset (Fin 2) → ℝ) :
    IsReasonable 100 (multilinearEval c) (Measure.pi fun _ => sparseSignLaw) := by
  have h := isReasonable_multilinearEval (fun _ : Fin 2 => sparseSignLaw)
    (fun _ => isReasonable_sparseSign.1) (fun _ => integral_sparseSign.1)
    (fun _ => integral_sparseSign.2) (k := 2) (c := c)
    (fun S hS => absurd (S.card_le_univ.trans_lt hS) (by simp))
  norm_num at h
  exact h

/-- The degree-`2` bound is sharp for the sparse sign: `z₀ z₁` has `E[(z₀ z₁)⁴] = 1 / 100` and
`E[(z₀ z₁)²] = 1 / 100`, so it is `100`-reasonable but not `99`-reasonable. -/
example : ¬ IsReasonable 99 (fun z : Fin 2 → ℝ => z 0 * z 1)
    (Measure.pi fun _ => sparseSignLaw) := by
  have hmom (p : ℕ) : ∫ z : Fin 2 → ℝ, (z 0 * z 1) ^ p ∂Measure.pi (fun _ => sparseSignLaw) =
      (∫ x, x ^ p ∂sparseSignLaw) ^ 2 := by
    simpa [Fin.prod_univ_two, mul_pow] using
      integral_fintype_prod_eq_pow (ι := Fin 2) (μ := sparseSignLaw) (fun x : ℝ => x ^ p)
  have hp (p : ℕ) (hp : p = 2 ∨ p = 4) : ∫ x, x ^ p ∂sparseSignLaw = 1 / 10 := by
    rw [← hasLaw_sparseSign.integral_comp (f := fun x => x ^ p) (by fun_prop),
      integral_uniformOn_univ]
    rcases hp with rfl | rfl <;>
      simp only [Finset.expect_eq_sum_div_card, Fin.sum_univ_succ, Fin.sum_univ_zero] <;>
      norm_num [sparseSign]
  intro h
  have h4 := h.integral_pow_four_le
  simp only [hmom, hp 4 (.inr rfl), hp 2 (.inl rfl)] at h4
  norm_num at h4

end CslibFrontierTests.Reasonable
