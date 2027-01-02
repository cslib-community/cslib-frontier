/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Probability.Moments.CovarianceBilin
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Chebyshev

/-!
# Trace bound for covariance

Parseval identifies the mean squared deviation with the trace. Cauchy–Schwarz
on the diagonal then bounds its square by the dimension times the sum of squares.
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace Cslib.ForMathlib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ]

/-- Bound the squared mean squared deviation by the squared covariance entries. -/
public theorem sq_integral_norm_sub_mean_sq_le_covarianceBilin (hi : MemLp id 2 μ)
    {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) :
    (∫ x, ‖x - ∫ u, u ∂μ‖ ^ 2 ∂μ) ^ 2 ≤ (Fintype.card ι : ℝ) *
      ∑ i, ∑ j, covarianceBilin μ (b i) (b j) ^ 2 := by
  let m := ∫ u, u ∂μ
  let C := covarianceBilin μ
  have he : (∫ x, ‖x - m‖ ^ 2 ∂μ) = ∑ i, C (b i) (b i) := by
    have hp (i : ι) : MemLp (fun x => ⟪b i, x - m⟫) 2 μ :=
      (hi.sub (memLp_const m)).const_inner (b i)
    simp_rw [← b.sum_sq_inner_right, sq]
    rw [integral_finsetSum (f := fun i x => ⟪b i, x - m⟫ * ⟪b i, x - m⟫) _
      (fun i _ => (hp i).integrable_mul (hp i))]
    exact Finset.sum_congr rfl fun i _ => (covarianceBilin_apply hi _ _).symm
  rw [he]
  refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => C (b i) (b i))).trans ?_
  rw [Finset.card_univ]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    Finset.single_le_sum (f := fun j => C (b i) (b j) ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)) (by positivity)

end Cslib.ForMathlib
