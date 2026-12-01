/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Quantum.POVM
public import CslibFrontier.Foundations.Quantum.Algebra.Measurement
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Isometry
import all Mathlib.Analysis.Matrix.Order
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import CslibFrontier.Foundations.Quantum.Algebra.DensityState
import CslibFrontier.Foundations.Quantum.Algebra.MeasurementDistance
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace

/-!
# POVM readout of density matrices

For the existing POVM `M` and density matrix `ρ`, outcome `a` has probability
`Re (Tr (M.effect a * ρ))`, the mixed-state POVM rule of [de Wolf][deWolf2019], §15.1, p. 128.
The trace pairing is real and nonnegative for positive matrices; trace one makes the probabilities
a PMF. The construction uses the existing state and measurement types and agrees with
`POVM.measure` on pure states. `measureDensity` describes the single-measurement classical
outcome distribution without specifying a post-measurement state or an instrument; for projective
measurements whose first replacement commutes with `ρ`, `sum_abs_trace_sequential_sub_product_le`
also bounds the `ℓ₁` error of replacing sequential trace weights by product weights.

## Main definitions

* `Cslib.Quantum.POVM.densityProb`: the real trace pairing with a measurement effect.
* `Cslib.Quantum.POVM.measureDensity`: the outcome PMF for a density matrix.

## Main results

* `Cslib.Quantum.POVM.densityProb_nonneg`, `Cslib.Quantum.POVM.sum_densityProb`: positivity and
  total mass.
* `Cslib.Quantum.POVM.densityProb_add`, `Cslib.Quantum.POVM.densityProb_smul`: linearity in real
  mixtures of state matrices.
* `Cslib.Quantum.POVM.densityProb_pureState`, `Cslib.Quantum.POVM.measureDensity_pureState`:
  agreement with the existing pure-state readout.
* `Cslib.Quantum.POVM.densityProb_basis`: basis measurement reads the diagonal of the density
  matrix.
* `Cslib.Quantum.POVM.sum_abs_trace_sequential_sub_product_le`: dimension- and
  outcome-count-independent `ℓ₁` bound replacing sequential projective trace weights by product
  weights when the first replacement commutes with the density matrix.

## References

* [R. de Wolf, *Quantum Computing: Lecture Notes*][deWolf2019]
-/

public section

namespace Cslib.Quantum.POVM

open Matrix Finset
open scoped ComplexOrder

variable {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]

/-- The probability `Re (Tr (E_a ρ))` of outcome `a`. For an unnormalized positive matrix,
these weights sum to its trace. -/
@[expose] noncomputable def densityProb (M : POVM A ι) (ρ : Matrix ι ι ℂ) (a : A) : ℝ :=
  (M.effect a * ρ).trace.re

/-- A positive matrix assigns nonnegative weight to every POVM outcome. -/
theorem densityProb_nonneg (M : POVM A ι) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (a : A) :
    0 ≤ M.densityProb ρ a :=
  (Complex.nonneg_iff.mp ((M.posSemidef a).trace_mul_nonneg hρ)).1

/-- The outcome weights sum to the real part of the trace, hence to one for a density matrix. -/
theorem sum_densityProb (M : POVM A ι) (ρ : Matrix ι ι ℂ) :
    ∑ a, M.densityProb ρ a = ρ.trace.re := by
  simp only [densityProb, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul,
    M.sum_effect, Matrix.one_mul]

open scoped MatrixOrder in
/-- For any two linear maps applied to the same positive input, the square roots of the
weights of any final measurement outcome differ by at most the input-weighted norm of the
difference of the maps. The input may be mixed or subnormalized. -/
theorem abs_sqrt_densityProb_sub_le {α ι κ : Type*}
    [Fintype α] [Fintype ι] [Fintype κ] [DecidableEq κ] (M : POVM α κ) (a : α)
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (U V : Matrix κ ι ℂ) :
    |√(M.densityProb (densityConj U ρ) a) - √(M.densityProb (densityConj V ρ) a)| ≤
      √(densityConj (U - V) ρ).trace.re := by
  classical
  obtain ⟨L, hL⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (M.posSemidef a).nonneg
  let _ := Matrix.toMatrixSeminormedAddCommGroup κ ρ hρ
  have born (W : Matrix κ ι ℂ) :
      √(M.densityProb (densityConj W ρ) a) = ‖L * W‖ := by
    rw [densityConj_apply]
    change √(M.effect a * (W * ρ * Wᴴ)).trace.re =
      √((L * W) * ρ * (L * W)ᴴ).trace.re
    rw [hL, star_eq_conjTranspose, conjTranspose_mul, Matrix.mul_assoc Lᴴ L, trace_mul_comm Lᴴ]
    simp only [Matrix.mul_assoc]
  have psd := hρ.mul_mul_conjTranspose_same (U - V)
  have le : M.densityProb (densityConj (U - V) ρ) a ≤ (densityConj (U - V) ρ).trace.re := by
    rw [← M.sum_densityProb, densityConj_apply]
    exact Finset.single_le_sum (fun i _ => M.densityProb_nonneg psd i) (Finset.mem_univ a)
  calc
    _ = |‖L * U‖ - ‖L * V‖| := by rw [born, born]
    _ ≤ ‖L * U - L * V‖ := abs_norm_sub_norm_le ..
    _ = √(M.densityProb (densityConj (U - V) ρ) a) := by rw [born, Matrix.mul_sub]
    _ ≤ _ := Real.sqrt_le_sqrt le

/-- Pulling back a measurement by a unitary gives the Born weights of the evolved input. -/
theorem densityProb_comap {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) (M : POVM A ι)
    (ρ : Matrix ι ι ℂ) (a : A) :
    (M.comap U hU).densityProb ρ a = M.densityProb (densityConj U ρ) a := by
  simp only [comap, densityProb, densityConj_apply, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- POVM probabilities are additive in the state matrix. -/
theorem densityProb_add (M : POVM A ι) (ρ σ : Matrix ι ι ℂ) (a : A) :
    M.densityProb (ρ + σ) a = M.densityProb ρ a + M.densityProb σ a := by
  simp [densityProb, Matrix.mul_add, Matrix.trace_add]

/-- Scaling a state matrix by a real weight scales each outcome weight. -/
theorem densityProb_smul (M : POVM A ι) (c : ℝ) (ρ : Matrix ι ι ℂ) (a : A) :
    M.densityProb (c • ρ) a = c * M.densityProb ρ a := by
  simp [densityProb, Matrix.trace_smul]

/-- The outcome distribution of a POVM applied to a density matrix. -/
noncomputable def measureDensity (M : POVM A ι) (ρ : Matrix ι ι ℂ)
    (hρ : IsDensityMatrix ρ) : PMF A :=
  PMF.ofFintype (fun a => ENNReal.ofReal (M.densityProb ρ a)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => M.densityProb_nonneg hρ.posSemidef a,
      sum_densityProb, hρ.trace_eq_one, Complex.one_re, ENNReal.ofReal_one]

@[simp] theorem measureDensity_apply (M : POVM A ι) (ρ : Matrix ι ι ℂ)
    (hρ : IsDensityMatrix ρ) (a : A) :
    M.measureDensity ρ hρ a = ENNReal.ofReal (M.densityProb ρ a) := by
  rw [measureDensity, PMF.ofFintype_apply]

/-- A fixed-outcome POVM returns that outcome on every density matrix. -/
@[simp] theorem measureDensity_const [DecidableEq A] (a : A) (ρ : Matrix ι ι ℂ)
    (hρ : IsDensityMatrix ρ) : (const a).measureDensity ρ hρ = PMF.pure a := by
  ext b
  by_cases h : b = a
  · subst b
    simp [measureDensity_apply, densityProb, const, hρ.trace_eq_one]
  · simp [measureDensity_apply, densityProb, const, h, PMF.pure_apply]

/-- The trace pairing with a pure-state projector equals the vector-state probability. -/
@[simp] theorem densityProb_pureState (M : POVM A ι) (ψ : EuclideanSpace ℂ ι) (a : A) :
    M.densityProb (pureState ψ) a = M.prob ψ a := by
  rw [densityProb, trace_mul_pureState]
  rfl

/-- Density-matrix readout agrees with vector readout on every normalized pure state. -/
@[simp] theorem measureDensity_pureState (M : POVM A ι) (ψ : EuclideanSpace ℂ ι)
    (hψ : ‖ψ‖ = 1) :
    M.measureDensity (pureState ψ) (isDensityMatrix_pureState hψ) = M.measure ψ hψ := by
  ext a
  simp

/-- Computational-basis measurement reads the diagonal entries of the density matrix. -/
theorem densityProb_basis (ρ : Matrix ι ι ℂ) (i : ι) :
    basis.densityProb ρ i = (ρ i i).re := by
  rw [densityProb, basis_effect, Matrix.trace_single_mul, one_smul]

open scoped MatrixOrder in
/-- Under a density that commutes with the first rounded measurement, replacing two
sequential projective measurements costs at most twice the error of each replacement.
This applies in particular when the density is totally mixed on their support. -/
theorem sum_abs_trace_sequential_sub_product_le {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (P₁ P₂ Q₁ Q₂ : POVM A ι) (hQ₁ : Q₁.toMeasurement.IsProjective)
    (hP₂ : P₂.toMeasurement.IsProjective) (hQ₂ : Q₂.toMeasurement.IsProjective)
    (hcomm : ∀ a, Commute (Q₁.effect a) ρ) :
    (∑ a, ∑ b, |((P₁.effect a * P₂.effect b * P₁.effect a) * ρ).trace.re -
        ((Q₁.effect a * Q₂.effect b) * ρ).trace.re|) ≤
      2 * √(∑ a, ((P₁.effect a - Q₁.effect a) * (P₁.effect a - Q₁.effect a) * ρ).trace.re) +
        2 * √(∑ b, ((P₂.effect b - Q₂.effect b) * (P₂.effect b - Q₂.effect b) *
          ρ).trace.re) := by
  have h₁ (a : A) : star (P₁.effect a - Q₁.effect a) = P₁.effect a - Q₁.effect a :=
    ((P₁.posSemidef a).isHermitian.sub (Q₁.posSemidef a).isHermitian).eq
  have h₂ (a : A) : star (P₂.effect a - Q₂.effect a) = P₂.effect a - Q₂.effect a :=
    ((P₂.posSemidef a).isHermitian.sub (Q₂.posSemidef a).isHermitian).eq
  simpa only [toMeasurement_effect, AlgState.norm_sq, AlgState.ofDensityMatrix_apply, h₁, h₂]
    using Measurement.sum_abs_re_apply_conjugation_sub_mul_le_of_central
      (AlgState.ofDensityMatrix ρ hρ) P₁.toMeasurement Q₁.toMeasurement
      P₂.toMeasurement Q₂.toMeasurement hQ₁ hP₂ hQ₂
      (fun a => AlgState.ofDensityMatrix_mul_comm hρ (hcomm a))

end Cslib.Quantum.POVM
