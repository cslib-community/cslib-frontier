/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import CslibFrontier.Foundations.Data.MvPolynomial.Determinant
import CslibFrontier.Foundations.Data.MvPolynomial.PDerivDegree
import Mathlib.Tactic.LinearCombination

/-!
# Cleared Jacobians of standard projective chart changes

Give projective space the homogeneous coordinates `(1 : x)` with `x : I → L`. The standard chart
`none` is the affine chart with coordinates `x`; for `a : I` the chart `some a` is `x a ≠ 0`, with
coordinates `1 / x a` at `a` and `x i / x a` at `i ≠ a`. Each chart coordinate is the quotient
`chartNumerator a i / chartDenominator a` of polynomials of degree at most one.

For a system `N / δ` with common denominator `δ`, the quotient rule gives the Jacobian entries
`(δ ∂ⱼ Nᵢ - Nᵢ ∂ⱼ δ) / δ²`. The numerator matrix `quotientJacobianNumerator x δ N` is defined over
every commutative ring and at every point, also where `δ` vanishes. For a chart change its
determinant is `1` or `-(x a ^ (|I| - 1))`, so over a ring without zero divisors the change has
invertible Jacobian wherever its denominator is nonzero, in every characteristic.

At a zero `(t, x)` of the cleared deformed equations `Nᵢ + t (uᵢ - vᵢ δ)`, the quotient-rule
numerators of `N` and `u` combine to `δ(x)` times the Jacobian of these equations. The determinant
of that combination, with `t` as an extra variable, is the polynomial `clearedDeformationJacobian`,
whose degree is bounded in terms of the degrees of `δ`, `N` and `u`.

These are the coordinate computations in the proof of [OpenAI2026HamiltonianPermanent,
Proposition 17.2] (Section 17.2, p. 70): the chart coordinates `zᵢ = uᵢ(X) / δ(X)`, the cleared
equations `gᵢ = δ Dᵢ + t (uᵢ - vᵢ δ)`, the invertible Jacobian of the change from `z` to `X`, the
scaling of the Jacobian rows by the unit `δ` at a common zero, and the degree of the determinant
after clearing denominators. The paper bounds the critical locus in the chart coordinates `z`,
where `det (t I + ∂D̃/∂z)` is monic in `t`. In the original parameters `X`, as here, the top
coefficient in `t` of the cleared determinant is instead the chart change's determinant
`det (quotientJacobianNumerator x δ u)`, which is nonzero on the overlap.

## Main definitions

* `MvPolynomial.chartDenominator`, `MvPolynomial.chartNumerator`: a standard chart coordinate as a
  quotient of polynomials.
* `MvPolynomial.quotientJacobianNumerator`: the quotient-rule numerator matrix of a system with a
  common denominator.
* `MvPolynomial.clearedDeformationJacobian`: the determinant of the cleared quotient-rule matrix
  of a linear deformation, as a polynomial in the parameters and the deformation variable.

## Main results

* `MvPolynomial.det_quotientJacobianNumerator_chart`: the determinant of the quotient-rule
  numerator of a chart change is `1` on the chart `none` and `-(x a ^ (|I| - 1))` on the chart
  `some a`.
* `MvPolynomial.det_quotientJacobianNumerator_chart_ne_zero`: it is nonzero on the overlap.
* `MvPolynomial.quotientJacobianNumerator_deformation_at_zero`: at a zero of the cleared deformed
  equations, the quotient-rule numerators give `δ` times their Jacobian.
* `MvPolynomial.aeval_clearedDeformationJacobian`,
  `MvPolynomial.totalDegree_clearedDeformationJacobian_le`: evaluation and degree of the cleared
  determinant.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 17.2, proof of
  Proposition 17.2, p. 70][OpenAI2026HamiltonianPermanent]
-/

public section

namespace MvPolynomial

variable {k I L : Type*} [CommRing k] [CommRing L] [Algebra k L]

/-- The common denominator of the coordinates of the standard projective chart `a`, as a
polynomial in the affine coordinates of the chart `none`: `1` on that chart and `X a` on the
chart `some a`. -/
@[expose] noncomputable def chartDenominator (a : Option I) : MvPolynomial I k := a.elim 1 X

/-- The numerator of the `i`th coordinate of the standard projective chart `a`: `1` for the
coordinate `1 / X a` of the chart `some a`, and `X i` otherwise. -/
@[expose] noncomputable def chartNumerator [DecidableEq I] (a : Option I) (i : I) :
    MvPolynomial I k :=
  if a = some i then 1 else X i

/-- The quotient-rule numerator matrix at `x` of the system `N / δ`. Where `δ` is invertible,
each entry is `δ ^ 2` times the corresponding partial derivative of `N / δ`. -/
noncomputable def quotientJacobianNumerator (x : I → L) (δ : MvPolynomial I k)
    (N : I → MvPolynomial I k) : Matrix I I L :=
  Matrix.of fun i j => aeval x δ * aeval x (pderiv j (N i)) - aeval x (N i) * aeval x (pderiv j δ)

/-- The entries of the quotient-rule numerator matrix. -/
theorem quotientJacobianNumerator_apply (x : I → L) (δ : MvPolynomial I k)
    (N : I → MvPolynomial I k) (i j : I) :
    quotientJacobianNumerator x δ N i j =
      aeval x δ * aeval x (pderiv j (N i)) - aeval x (N i) * aeval x (pderiv j δ) := by
  rw [quotientJacobianNumerator, Matrix.of_apply]

/-- The quotient-rule numerator commutes with algebra maps of the evaluation ring. -/
theorem quotientJacobianNumerator_map {L' : Type*} [CommRing L'] [Algebra k L']
    (φ : L →ₐ[k] L') (x : I → L) (δ : MvPolynomial I k) (N : I → MvPolynomial I k) :
    (quotientJacobianNumerator x δ N).map φ = quotientJacobianNumerator (φ ∘ x) δ N := by
  ext i j
  simp [quotientJacobianNumerator_apply, comp_aeval_apply, Function.comp_def]

/-- At a zero `(t, x)` of the cleared deformed equations `Nᵢ + t (uᵢ - vᵢ δ)`, the combination
`t • Q(u) + Q(N)` of quotient-rule numerators is `δ(x)` times the Jacobian of these equations in
the original parameters. -/
theorem quotientJacobianNumerator_deformation_at_zero (x : I → L) (t : L)
    (δ : MvPolynomial I k) (N u : I → MvPolynomial I k) (v : I → k)
    (h : ∀ i, aeval x (N i) + t * (aeval x (u i) - algebraMap k L (v i) * aeval x δ) = 0) :
    t • quotientJacobianNumerator x δ u + quotientJacobianNumerator x δ N =
      aeval x δ • Matrix.of (fun i j => aeval (fun o => o.elim t x) (pderiv (some j)
        (rename some (N i) + X none * rename some (u i - C (v i) * δ)))) := by
  ext i j : 1
  have he (q : MvPolynomial I k) :
      pderiv (some j) (rename some q) = rename some (pderiv j q) :=
    pderiv_rename (Option.some_injective I) j q
  have htime : pderiv (some j) (X none : MvPolynomial (Option I) k) = 0 :=
    pderiv_X_of_ne (by simp)
  simp only [quotientJacobianNumerator_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul, map_add, pderiv_mul, he, htime, zero_mul, zero_add,
    aeval_rename, Function.comp_def, Option.elim_some, Option.elim_none, map_mul, aeval_X,
    pderiv_C, map_sub, aeval_C, map_zero]
  linear_combination -(aeval x (pderiv j δ)) * h i

variable [Fintype I] [DecidableEq I]

/-- The quotient-rule numerator of a standard chart change has determinant `1` on the chart
`none` and `-(x a ^ (|I| - 1))` on the chart `some a`. -/
theorem det_quotientJacobianNumerator_chart (x : I → L) (a : Option I) :
    (quotientJacobianNumerator x (chartDenominator (k := k) a) (chartNumerator a)).det =
      a.elim 1 fun a => -x a ^ (Fintype.card I - 1) := by
  cases a with
  | none =>
    have h : quotientJacobianNumerator x (chartDenominator (k := k) none) (chartNumerator none) =
        1 := by
      ext i j
      simp [quotientJacobianNumerator_apply, chartDenominator, chartNumerator, Pi.single_apply,
        apply_ite (aeval x), Matrix.one_apply]
    rw [h, Matrix.det_one, Option.elim_none]
  | some a =>
    let w (i : I) : L := if i = a then 1 else x i
    have h : quotientJacobianNumerator x (chartDenominator (k := k) (some a))
        (chartNumerator (some a)) = (1 : Matrix I I L).updateCol a w *
          Matrix.diagonal fun j => if j = a then -1 else x a := by
      ext i j
      rw [Matrix.mul_diagonal, Matrix.updateCol_apply, quotientJacobianNumerator_apply]
      by_cases hi : i = a
      · subst hi
        by_cases hj : j = i
        · simp [chartDenominator, chartNumerator, w, hj]
        · simp [chartDenominator, chartNumerator, w, hj, Ne.symm hj]
      · by_cases hj : j = a
        · simp [chartDenominator, chartNumerator, w, hi, hj, Ne.symm hi]
        · simp [chartDenominator, chartNumerator, Matrix.one_apply, hj, Ne.symm hi,
            Pi.single_apply, apply_ite (aeval x)]
    have hw : ((1 : Matrix I I L).updateCol a w).det = 1 := by
      simpa [Matrix.one_apply, w] using Matrix.det_updateCol_sum (1 : Matrix I I L) a w
    rw [h, Matrix.det_mul, hw, Matrix.det_diagonal,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
      Finset.prod_congr rfl fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj)]
    simp [Finset.card_erase_of_mem]

/-- On the overlap of two standard charts, the quotient-rule numerator of the chart change has
nonzero determinant. -/
theorem det_quotientJacobianNumerator_chart_ne_zero [NoZeroDivisors L] (x : I → L)
    (a : Option I) (ha : aeval x (chartDenominator (k := k) a) ≠ 0) :
    (quotientJacobianNumerator x (chartDenominator (k := k) a) (chartNumerator a)).det ≠ 0 := by
  rw [det_quotientJacobianNumerator_chart]
  cases a with
  | none => simpa [chartDenominator] using ha
  | some a => simpa [chartDenominator] using pow_ne_zero (Fintype.card I - 1) ha

/-- The determinant of `t • Q(u) + Q(N)`, for quotient-rule numerators `Q` at the generic point,
as a polynomial in the parameters `some i` and the deformation variable `none`. -/
noncomputable def clearedDeformationJacobian (δ : MvPolynomial I k)
    (N u : I → MvPolynomial I k) : MvPolynomial (Option I) k :=
  ((X none : MvPolynomial (Option I) k) • quotientJacobianNumerator (fun i => X (some i)) δ u +
    quotientJacobianNumerator (fun i => X (some i)) δ N).det

/-- Evaluating the cleared determinant at `(t, x)` gives the determinant of `t • Q(u) + Q(N)` at
`x`. -/
theorem aeval_clearedDeformationJacobian (δ : MvPolynomial I k)
    (N u : I → MvPolynomial I k) (t : L) (x : I → L) :
    aeval (fun o => o.elim t x) (clearedDeformationJacobian δ N u) =
      (t • quotientJacobianNumerator x δ u + quotientJacobianNumerator x δ N).det := by
  rw [clearedDeformationJacobian, AlgHom.map_det]
  congr 1
  ext i j
  simp [quotientJacobianNumerator_apply, comp_aeval_apply]

/-- A degree bound for the cleared determinant in terms of degree bounds for `δ`, `N` and `u`. -/
theorem totalDegree_clearedDeformationJacobian_le (δ : MvPolynomial I k)
    (N u : I → MvPolynomial I k) (dδ dN du : ℕ) (hδ : δ.totalDegree ≤ dδ)
    (hN : ∀ i, (N i).totalDegree ≤ dN) (hu : ∀ i, (u i).totalDegree ≤ du) :
    (clearedDeformationJacobian δ N u).totalDegree ≤
      Fintype.card I * (dδ + max dN (du + 1)) := by
  have hr (p : MvPolynomial I k) :
      (aeval (fun i => X (some i)) p : MvPolynomial (Option I) k).totalDegree ≤ p.totalDegree := by
    rw [show (aeval fun i => X (some i) : MvPolynomial I k →ₐ[k] MvPolynomial (Option I) k) =
      rename some from algHom_ext fun i => by simp]
    exact totalDegree_rename_le some p
  have hd (p : MvPolynomial I k) (j : I) : (pderiv j p).totalDegree ≤ p.totalDegree :=
    (totalDegree_pderiv_le p j).trans (Nat.sub_le _ _)
  have hentry (P : I → MvPolynomial I k) (d : ℕ) (hP : ∀ i, (P i).totalDegree ≤ d) (i j : I) :
      (quotientJacobianNumerator (fun i => (X (some i) : MvPolynomial (Option I) k)) δ P i
        j).totalDegree ≤ dδ + d := by
    rw [quotientJacobianNumerator_apply]
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_) <;> refine (totalDegree_mul _ _).trans ?_
    · exact Nat.add_le_add ((hr _).trans hδ) ((hr _).trans ((hd _ _).trans (hP i)))
    · rw [add_comm dδ]
      exact Nat.add_le_add ((hr _).trans (hP i)) ((hr _).trans ((hd _ _).trans hδ))
  refine totalDegree_det_le _ _ fun i j => (totalDegree_add _ _).trans (max_le ?_ ?_)
  · rw [Matrix.smul_apply, smul_eq_mul]
    refine (totalDegree_mul _ _).trans ?_
    have := hentry u du hu i j
    have hX : (X none : MvPolynomial (Option I) k).totalDegree ≤ 1 :=
      (totalDegree_monomial_le _ _).trans_eq (by simp)
    omega
  · exact (hentry N dN hN i j).trans (by omega)

end MvPolynomial
