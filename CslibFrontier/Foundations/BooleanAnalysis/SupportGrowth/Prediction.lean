/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.InformationTheory.Hamming
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The prediction problem on the Boolean cube

Fix `0 < t`, and give each point `x` of the cube the vector `vₓ` of `EuclideanSpace ℝ (Finset ι)`
with coordinates `√(w S) χ_S(x)`, where the weight of a Fourier coefficient is
`w(S) = t ^ #S / (1 + t) ^ n` (`Cslib.BitString.fourierWeight`). Points at Hamming distance `Δ`
then have correlation `ρ ^ Δ` with `ρ = (1 - t) / (1 + t)` (`Cslib.BitString.inner_pointVec`), and
the mean of `vₓ vₓᵀ` is the diagonal matrix of the weights
(`Cslib.BitString.expect_norm_sq_pointVec`). The vectors of the points of a set `B` span the
space `V_B` (`Cslib.BitString.revealed`), and `g(x) = ‖Π_B vₓ‖²`
(`Cslib.BitString.explained`) measures how well the values on `B` predict the value at `x`.

This is equation (4.1) of Section 4 of [AnthropicCryptoNotes2026OrProbabilisticDegree].

## Main definitions

* `Cslib.BitString.correlation`, `Cslib.BitString.fourierWeight`, `Cslib.BitString.pointVec`,
  `Cslib.BitString.revealed`, `Cslib.BitString.explained`.

## Main results

* `Cslib.BitString.inner_pointVec`: `⟪vₓ, v_y⟫ = ρ ^ Δ(x, y)`.
* `Cslib.BitString.expect_norm_sq_pointVec`: the mean squared length of a linear image of `vₓ`.

## References

* [Claude (Anthropic crypto-notes 000209), *The probabilistic degree of OR over the reals is
  logarithmic*, Section 4, equation (4.1)][AnthropicCryptoNotes2026OrProbabilisticDegree]
-/

public section

namespace Cslib.BitString

open Finset RealInnerProductSpace
open EuclideanSpace (basisFun)
open scoped BigOperators

variable {ι : Type*} [Fintype ι] {t : ℝ}

/-- The correlation `ρ = (1 - t) / (1 + t)` between neighbouring points. -/
@[expose] noncomputable def correlation (t : ℝ) : ℝ :=
  (1 - t) / (1 + t)

/-- The weight `w(S) = t ^ #S / (1 + t) ^ n` of a Fourier coefficient. -/
@[expose] noncomputable def fourierWeight (t : ℝ) (S : Finset ι) : ℝ :=
  t ^ #S / (1 + t) ^ Fintype.card ι

/-- The vector `vₓ` of a point, with coordinates `√(w S) χ_S(x)`. -/
@[expose] noncomputable def pointVec (t : ℝ) (x : ι → Bool) : EuclideanSpace ℝ (Finset ι) :=
  WithLp.toLp 2 fun S => √(fourierWeight t S) * chi ℝ S x

/-- The space `V_B` spanned by the vectors of the points of `B`. -/
@[expose] noncomputable def revealed (t : ℝ) (B : Set (ι → Bool)) :
    Submodule ℝ (EuclideanSpace ℝ (Finset ι)) :=
  .span ℝ (pointVec t '' B)

/-- The fraction `g(x) = ‖Π_B vₓ‖²` of the variance at `x` that is explained by the values on
`B`. -/
@[expose] noncomputable def explained (t : ℝ) (B : Set (ι → Bool)) (x : ι → Bool) : ℝ :=
  ‖(revealed t B).starProjection (pointVec t x)‖ ^ 2

@[simp]
theorem pointVec_apply (t : ℝ) (x : ι → Bool) (S : Finset ι) :
    pointVec t x S = √(fourierWeight t S) * chi ℝ S x :=
  rfl

theorem fourierWeight_pos (ht : 0 < t) (S : Finset ι) : 0 < fourierWeight t S :=
  div_pos (pow_pos ht _) (by positivity)

/-- The weights sum, against a character, to a product over the coordinates. -/
theorem sum_fourierWeight_mul_chi (t : ℝ) (x : ι → Bool) :
    ∑ S, fourierWeight t S * chi ℝ S x = ∏ i, (1 + t * signVal (x i)) / (1 + t) := by
  rw [prod_div_distrib, prod_const, card_univ, prod_one_add, powerset_univ, sum_div]
  refine sum_congr rfl fun S _ => ?_
  rw [fourierWeight, chi_eq_prod_signVal, prod_mul_distrib, prod_const, div_mul_eq_mul_div]

theorem sum_fourierWeight (ht : 0 < t) : ∑ S : Finset ι, fourierWeight t S = 1 := by
  have h := sum_fourierWeight_mul_chi t (fun _ : ι => false)
  have hne : 1 + t ≠ 0 := by positivity
  simpa [chi, signVal, hne] using h

/-- **Equation (4.1), first half:** `⟪vₓ, v_y⟫ = ρ ^ Δ(x, y)`. -/
theorem inner_pointVec (ht : 0 < t) (x y : ι → Bool) :
    ⟪pointVec t x, pointVec t y⟫ = correlation t ^ hammingDist x y := by
  have hne : 1 + t ≠ 0 := by positivity
  calc ⟪pointVec t x, pointVec t y⟫ = ∑ S, fourierWeight t S * chi ℝ S (x + y) := by
        simp only [PiLp.inner_apply, pointVec_apply, RCLike.inner_apply, conj_trivial, chi_add]
        refine sum_congr rfl fun S _ => ?_
        rw [mul_mul_mul_comm, Real.mul_self_sqrt (fourierWeight_pos ht S).le]
        ring
    _ = ∏ i, if x i ≠ y i then correlation t else 1 := by
        rw [sum_fourierWeight_mul_chi]
        refine prod_congr rfl fun i _ => ?_
        simp only [Pi.add_apply, Bool.add_eq_xor]
        cases x i <;> cases y i <;>
          simp [correlation, signVal, sub_eq_add_neg, hne, div_self]
    _ = _ := by rw [← prod_filter, prod_const, hammingDist]

/-- **Equation (4.1), second half:** the mean of `vₓ vₓᵀ` is the diagonal matrix of the weights,
which gives the mean squared length of any linear image of `vₓ`. -/
theorem expect_norm_sq_pointVec [DecidableEq ι] (ht : 0 < t)
    (T : EuclideanSpace ℝ (Finset ι) →L[ℝ] EuclideanSpace ℝ (Finset ι)) :
    (𝔼 x, ‖T (pointVec t x)‖ ^ 2) = ∑ S, fourierWeight t S * ‖T (basisFun _ ℝ S)‖ ^ 2 := by
  have expand (x : ι → Bool) : ‖T (pointVec t x)‖ ^ 2 = ∑ S, ∑ S',
      √(fourierWeight t S) * √(fourierWeight t S') *
        ⟪T (basisFun _ ℝ S), T (basisFun _ ℝ S')⟫ * (chi ℝ S x * chi ℝ S' x) := by
    rw [← real_inner_self_eq_norm_sq, ← (basisFun _ ℝ).sum_repr (pointVec t x), map_sum,
      sum_inner]
    simp only [inner_sum, map_smul, real_inner_smul_left, real_inner_smul_right,
      EuclideanSpace.basisFun_repr, pointVec_apply]
    exact sum_congr rfl fun S _ => sum_congr rfl fun S' _ => by ring
  simp only [expand]
  rw [expect_sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [expect_sum_comm, sum_eq_single S]
  · rw [← mul_expect, expect_chi_mul_chi, ite_eq_left rfl, mul_one,
      Real.mul_self_sqrt (fourierWeight_pos ht S).le, real_inner_self_eq_norm_sq]
  · intro S' _ ne
    rw [← mul_expect, expect_chi_mul_chi, ite_eq_right (Ne.symm ne), mul_zero]
  · simp

end Cslib.BitString
