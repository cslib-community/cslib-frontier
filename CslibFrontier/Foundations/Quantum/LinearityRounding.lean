/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Quantum.Algebra.FourierMeasurement
public import CslibFrontier.Foundations.Quantum.Algebra.MaxEntangled
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Order
import CslibFrontier.Foundations.Quantum.Algebra.Consistency
import CslibFrontier.Foundations.Quantum.Algebra.Expect
import CslibFrontier.Foundations.Quantum.Algebra.LinearityTest
import CslibFrontier.Foundations.Quantum.Orthogonalization

/-!
# Local orthogonalization and rounding approximately linear observables

This module collects local orthogonalization in tensor-product strategies, same-space rounding of
approximately linear observables, and the combined linearity-and-consistency test bound:

* **Local orthogonalization:** De la Salle's theorem holds in every state of a factor, so pulling
  back a joint state along a monotone star-algebra homomorphism carries orthogonalization into its
  image (`Cslib.Quantum.Measurement.exists_isProjective_sum_norm_map_sub_sq_le`), orthogonalizing
  both parties of a tensor-product strategy into commuting projective measurements
  (`Cslib.Quantum.Measurement.exists_isProjective_local`) and yielding local character observables
  (`Cslib.Quantum.Measurement.exists_isProjective_charObs_kroneckerOne`).
* **Rounding approximately linear observables:** Let `A(a)`, for `a ∈ {0,1}ⁿ`, be `±1` observables
  on `ℂ^ι` that are linear on average in a state `φ`:
  `E_{a,b} Re φ(A(a) A(b) A(a + b)) ≥ 1 - δ`. Then there are observables `χ(a)` on the same space
  that are unitary and **exactly linear**, `χ(a) χ(a') = χ(a + a')`, and close on average:
  `E_a ‖A(a) - χ(a)‖²_φ ≤ 40δ` (`Cslib.Quantum.exists_isProjective_charObs_of_linear`). This is a
  **same-space variant with constant `40`** of
  [Natarajan and Vidick, §3, Theorem 10][NatarajanVidick2017] (arXiv:1610.03574v1), not that
  theorem itself; it extends to self-adjoint contractions with error `48δ`
  (`Cslib.Quantum.exists_isProjective_charObs_of_linear_contractions`) and applies to one party of
  a tensor-product strategy (`Cslib.Quantum.exists_isProjective_charObs_kroneckerOne_of_linear`).
* **Linearity and consistency tests:** Composing linearity from consistency
  (`Cslib.Quantum.one_sub_le_expect_re_apply_mul_mul`) with same-space rounding yields exactly
  linear unitaries on one player's factor
  (`Cslib.Quantum.exists_isProjective_charObs_of_linearityTest`, with remaining steps toward
  `MIP* = RE` tracked in cslib-community/cslib-frontier#6149).

## Main results

* `Cslib.Quantum.Measurement.exists_isProjective_sum_norm_map_sub_sq_le`: orthogonalization
  through a star-algebra homomorphism.
* `Cslib.Quantum.Measurement.exists_isProjective_local`: simultaneous local orthogonalization of
  both parties' measurements, with commuting projective measurements.
* `Cslib.Quantum.Measurement.exists_isProjective_charObs_kroneckerOne`: unitary, exactly linear
  local character observables.
* `Cslib.Quantum.exists_isProjective_charObs_of_linear`: rounding to exactly linear unitaries.
* `Cslib.Quantum.exists_isProjective_charObs_of_linear_contractions`: rounding self-adjoint
  contractions on the original matrix space.
* `Cslib.Quantum.exists_isProjective_charObs_kroneckerOne_of_linear`: the same for one party of a
  tensor-product strategy.
* `Cslib.Quantum.exists_isProjective_charObs_of_linearityTest`: exactly linear unitaries from the
  linearity and consistency tests, on one player's factor.

## References

* [A. Natarajan and T. Vidick, *A quantum linearity test for robustly verifying
  entanglement*][NatarajanVidick2017]
* [M. de la Salle, *Orthogonalization of positive operator valued measures*][delaSalle2022]
-/

public section

namespace Cslib.Quantum

open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder BigOperators Matrix.Norms.L2Operator

variable {ι κ n : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype n]
  [DecidableEq n]

/-- **Rounding approximately linear observables**, a same-space variant of
[Natarajan and Vidick, §3, Theorem 10][NatarajanVidick2017] with constant `40`. If the `±1`
observables `A(a)` on `ℂ^ι` satisfy `E_{a,b} Re φ(A(a) A(b) A(a + b)) ≥ 1 - δ`, then a projective
measurement `P` on `ℂ^ι` has unitary, exactly linear character observables with
`E_a ‖A(a) - χ_P(a)‖²_φ ≤ 40δ`. -/
theorem exists_isProjective_charObs_of_linear (φ : AlgState (Matrix ι ι ℂ))
    (A : (n → Bool) → Matrix ι ι ℂ) (hA : ∀ a, IsSelfAdjoint (A a)) (hA2 : ∀ a, A a * A a = 1)
    {δ : ℝ} (hδ : 1 - δ ≤ 𝔼 a, 𝔼 b, (φ (A a * A b * A (a + b))).re) :
    ∃ P : Measurement (n → Bool) (Matrix ι ι ℂ), P.IsProjective ∧
      (∀ a, P.charObs a ∈ unitary (Matrix ι ι ℂ)) ∧
      (∀ a a', P.charObs a * P.charObs a' = P.charObs (a + a')) ∧
      𝔼 a, φ.norm (A a - P.charObs a) ^ 2 ≤ 40 * δ := by
  set B := fourierMeasurement A hA hA2
  have hB : 1 - 2 * δ ≤ ∑ u, (φ (B.effect u * B.effect u)).re :=
    one_sub_le_sum_fourierMeasurement_sq hA hA2 φ hδ
  obtain ⟨P, hP, hU, hmul, hBP⟩ := Measurement.exists_isProjective_charObs φ B hB
  refine ⟨P, hP, hU, hmul, ?_⟩
  have hAB : 𝔼 a, φ.norm (A a - B.charObs a) ^ 2 ≤ 2 * δ :=
    expect_norm_sub_walshSum_sq_le hA hA2 φ hδ
  linarith only [φ.expect_norm_sub_sq_le_through univ A B.charObs P.charObs, hAB, hBP]

open Cslib.BitString in
/-- Near-linear self-adjoint contractions on a finite complex matrix space admit a
projective character measurement on the same space. The error is independent of
the number of bit strings and the matrix dimension. -/
theorem exists_isProjective_charObs_of_linear_contractions
    (φ : AlgState (Matrix ι ι ℂ)) (A : (n → Bool) → Matrix ι ι ℂ)
    (hA : ∀ a, IsSelfAdjoint (A a)) (hcontract : ∀ a, A a * A a ≤ 1)
    {δ : ℝ} (hδ : 1 - δ ≤ 𝔼 a, 𝔼 b, (φ (A a * A b * A (a + b))).re) :
    ∃ P : Measurement (n → Bool) (Matrix ι ι ℂ), P.IsProjective ∧
      (∀ a, P.charObs a ∈ unitary (Matrix ι ι ℂ)) ∧
      (∀ a a', P.charObs a * P.charObs a' = P.charObs (a + a')) ∧
      𝔼 a, φ.norm (A a - P.charObs a) ^ 2 ≤ 48 * δ := by
  classical
  let D (u : n → Bool) := fourierCoeff A u * fourierCoeff A u
  have hTotal : ∑ u, D u ≤ 1 := by
    dsimp only [D]
    rw [sum_fourierCoeff_mul_self_eq]
    have hscale : (((Fintype.card (n → Bool) : ℚ≥0)⁻¹ : ℚ≥0) : ℝ) =
        ((2 : ℝ) ^ Fintype.card n)⁻¹ := by
      simp [NNRat.cast_inv]
    rw [← hscale, NNRat.cast_smul_eq_nnqsmul ℝ]
    change (𝔼 a, A a * A a) ≤ 1
    simpa only [Fintype.expect_const] using
      (expect_le_expect (s := (univ : Finset (n → Bool))) fun a _ => hcontract a)
  let H := ∑ u, D u
  let R := (1 : Matrix ι ι ℂ) - H
  let w : ℝ := (Fintype.card (n → Bool) : ℝ)⁻¹
  have hw0 : 0 ≤ w := by positivity
  have hw1 : w ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos (α := n → Bool))
  have hcount : ∑ _ : n → Bool, w = 1 := by simp [w]
  have hH : 0 ≤ H := sum_nonneg fun u _ => fourierCoeff_mul_self_nonneg hA u
  have hR : 0 ≤ R := sub_nonneg.mpr hTotal
  let B : Measurement (n → Bool) (Matrix ι ι ℂ) :=
    { effect := fun u => D u + w • R
      nonneg := fun u => add_nonneg (fourierCoeff_mul_self_nonneg hA u) (smul_nonneg hw0 hR)
      sum_effect := by
        change ∑ u, (D u + w • R) = 1
        rw [sum_add_distrib, ← sum_smul, hcount, one_smul]
        change H + (1 - H) = 1
        abel }
  obtain ⟨hmass, hfourth⟩ := one_sub_le_fourierCoeff_moments_of_linear hA φ hTotal hδ
  have hsq : ∑ u, B.effect u * B.effect u = (∑ u, D u * D u) + w • (1 - H * H) := by
    have he (u : n → Bool) : B.effect u * B.effect u =
        D u * D u + w • (D u * R) + w • (R * D u) + (w * w) • (R * R) := by
      simp only [B, add_mul, mul_add, mul_smul_comm, smul_mul_assoc, smul_add,
        ← mul_smul]
      abel
    have hlast : (∑ _ : n → Bool, (w * w) • (R * R)) = w • (R * R) := by
      rw [mul_smul, ← sum_smul, hcount, one_smul]
    simp only [he, sum_add_distrib, hlast, ← smul_sum, ← sum_mul, ← mul_sum,
      add_assoc, ← smul_add]
    rw [show H * R + (R * H + R * R) = 1 - H * H by dsimp only [R]; noncomm_ring]
  have hB : 1 - 2 * δ ≤ ∑ u, (φ (B.effect u * B.effect u)).re := by
    rw [← Complex.re_sum, ← map_sum, hsq]
    rw [← Complex.re_sum, ← map_sum] at hfourth
    exact hfourth.trans (φ.re_apply_mono (le_add_of_nonneg_right
      (smul_nonneg hw0 (sub_nonneg.mpr ((mul_self_le_self_of_nonneg_of_le_one hH hTotal).trans
        hTotal)))))
  obtain ⟨P, hP, hU, hmul, hBP⟩ := Measurement.exists_isProjective_charObs φ B hB
  refine ⟨P, hP, hU, hmul, ?_⟩
  have hRnorm : φ.norm R ^ 2 ≤ δ := by
    rw [φ.norm_sq, hR.isSelfAdjoint.star_eq]
    refine (φ.re_apply_mono (mul_self_le_self_of_nonneg_of_le_one hR (sub_le_self _ hH))).trans ?_
    rw [show R = 1 - ∑ u, D u from rfl, map_sub, AlgState.map_one, Complex.sub_re, Complex.one_re]
    linarith only [hmass]
  have hcompletion : 𝔼 a, φ.norm (walshSum D a - B.charObs a) ^ 2 ≤ δ := by
    have he (a : n → Bool) : walshSum D a - B.charObs a = walshSum (fun _ => -(w • R)) a := by
      rw [Measurement.charObs_eq_observable_map, Measurement.observable_map]
      change walshSum D a - walshSum (fun u => D u + w • R) a = _
      rw [walshSum_sub]
      congr 1
      funext u
      change D u - (D u + w • R) = _
      abel
    simp only [he, expect_norm_walshSum_sq, AlgState.norm_neg, ← Complex.coe_smul,
      AlgState.norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw0, mul_pow]
    rw [pow_two w, mul_assoc, ← sum_mul, hcount, one_mul]
    exact (mul_le_of_le_one_left (sq_nonneg _) hw1).trans hRnorm
  have hD := expect_norm_sub_walshSum_sq_le_of_contractions hA φ hTotal hδ
  have hAB : 𝔼 a, φ.norm (A a - B.charObs a) ^ 2 ≤ 6 * δ := by
    linarith only [φ.expect_norm_sub_sq_le_through univ A (walshSum D) B.charObs, hD, hcompletion]
  linarith only [φ.expect_norm_sub_sq_le_through univ A B.charObs P.charObs, hAB, hBP]

/-- **Rounding for one party of a tensor-product strategy.** If the first party's `±1` observables
`A(a)` on `ℂ^ι` satisfy `E_{a,b} Re φ(A(a) A(b) A(a + b) ⊗ 1) ≥ 1 - δ` in the joint state `φ`,
then a projective measurement `P` on `ℂ^ι` has unitary, exactly linear character observables with
`E_a ‖(A(a) - χ_P(a)) ⊗ 1‖²_φ ≤ 40δ`. -/
theorem exists_isProjective_charObs_kroneckerOne_of_linear
    (φ : AlgState (Matrix (ι × κ) (ι × κ) ℂ)) (A : (n → Bool) → Matrix ι ι ℂ)
    (hA : ∀ a, IsSelfAdjoint (A a)) (hA2 : ∀ a, A a * A a = 1) {δ : ℝ}
    (hδ : 1 - δ ≤ 𝔼 a, 𝔼 b, (φ ((A a * A b * A (a + b)) ⊗ₖ 1)).re) :
    ∃ P : Measurement (n → Bool) (Matrix ι ι ℂ), P.IsProjective ∧
      (∀ a, P.charObs a ∈ unitary (Matrix ι ι ℂ)) ∧
      (∀ a a', P.charObs a * P.charObs a' = P.charObs (a + a')) ∧
      𝔼 a, φ.norm ((A a - P.charObs a) ⊗ₖ 1) ^ 2 ≤ 40 * δ := by
  obtain ⟨P, hP, hU, hmul, h⟩ := exists_isProjective_charObs_of_linear
    (φ.comap kroneckerOne (OrderHomClass.mono _)) A hA hA2 hδ
  exact ⟨P, hP, hU, hmul, by simpa only [AlgState.norm_comap, kroneckerOne_apply] using h⟩

end Cslib.Quantum

namespace Cslib.Quantum

section LocalOrthogonalization

open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder BigOperators

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

namespace Measurement

variable {α β : Type*} [Fintype α] [Fintype β]

/-- **Orthogonalization through a homomorphism.** If `f` is a star-algebra homomorphism
out of `M_ι(ℂ)` and the measurement `M` on `ℂ^ι` has `φ(f(∑_a M_a²)) ≥ 1 - ε`, then a projective
measurement `P` on `ℂ^ι` has `∑_a ‖f (M_a - P_a)‖²_φ ≤ 9ε`. -/
theorem exists_isProjective_sum_norm_map_sub_sq_le {B : Type*} [Ring B] [StarRing B]
    [PartialOrder B] [StarOrderedRing B] [Algebra ℂ B] [StarModule ℂ B] [SelfAdjointDecompose B]
    (φ : AlgState B) (f : Matrix ι ι ℂ →⋆ₐ[ℂ] B)
    (M : Measurement α (Matrix ι ι ℂ)) {ε : ℝ}
    (hε : 1 - ε ≤ ∑ a, (φ (f (M.effect a * M.effect a))).re) :
    ∃ P : Measurement α (Matrix ι ι ℂ), P.IsProjective ∧
      ∑ a, φ.norm (f (M.effect a - P.effect a)) ^ 2 ≤ 9 * ε := by
  obtain ⟨P, hP, h⟩ :=
    exists_isProjective_sum_norm_sub_sq_le_of_le (φ.comap f (OrderHomClass.mono f)) M hε
  exact ⟨P, hP, by simpa only [AlgState.norm_comap] using h⟩

/-- **Local orthogonalization** in a tensor-product strategy. If, in the joint state `φ` on
`ℂ^ι ⊗ ℂ^κ`, the first party's measurement `M` has `φ(∑_a M_a² ⊗ 1) ≥ 1 - ε` and the second
party's measurement `N` has `φ(∑_b 1 ⊗ N_b²) ≥ 1 - ε'`, then projective measurements `P` on `ℂ^ι`
and `R` on `ℂ^κ` have `∑_a ‖(M_a - P_a) ⊗ 1‖²_φ ≤ 9ε` and `∑_b ‖1 ⊗ (N_b - R_b)‖²_φ ≤ 9ε'`, and
the operators `P_a ⊗ 1` and `1 ⊗ R_b` commute. -/
theorem exists_isProjective_local (φ : AlgState (Matrix (ι × κ) (ι × κ) ℂ))
    (M : Measurement α (Matrix ι ι ℂ)) (N : Measurement β (Matrix κ κ ℂ)) {ε ε' : ℝ}
    (hε : 1 - ε ≤ ∑ a, (φ ((M.effect a * M.effect a) ⊗ₖ 1)).re)
    (hε' : 1 - ε' ≤ ∑ b, (φ (1 ⊗ₖ (N.effect b * N.effect b))).re) :
    ∃ (P : Measurement α (Matrix ι ι ℂ)) (R : Measurement β (Matrix κ κ ℂ)),
      P.IsProjective ∧ R.IsProjective ∧
      ∑ a, φ.norm ((M.effect a - P.effect a) ⊗ₖ 1) ^ 2 ≤ 9 * ε ∧
      ∑ b, φ.norm (1 ⊗ₖ (N.effect b - R.effect b)) ^ 2 ≤ 9 * ε' ∧
      ∀ a b, Commute (P.effect a ⊗ₖ (1 : Matrix κ κ ℂ)) ((1 : Matrix ι ι ℂ) ⊗ₖ R.effect b) := by
  obtain ⟨P, hP, hMP⟩ := exists_isProjective_sum_norm_map_sub_sq_le φ kroneckerOne M hε
  obtain ⟨R, hR, hNR⟩ := exists_isProjective_sum_norm_map_sub_sq_le φ oneKronecker N hε'
  exact ⟨P, R, hP, hR, by simpa only [kroneckerOne_apply] using hMP,
    by simpa only [oneKronecker_apply] using hNR,
    fun _ _ => commute_kroneckerOne_oneKronecker _ _⟩

open scoped Matrix.Norms.L2Operator in
/-- **Local unitary, exactly linear observables.** If, in the joint state `φ` on `ℂ^ι ⊗ ℂ^κ`, the
first party's measurement `M` with bit-string outcomes has `φ(∑_x M_x² ⊗ 1) ≥ 1 - ε`, a projective
measurement `P` on `ℂ^ι` has unitary, exactly linear character observables `χ_P(a)` with
`E_a ‖(χ_M(a) - χ_P(a)) ⊗ 1‖²_φ ≤ 9ε`. -/
theorem exists_isProjective_charObs_kroneckerOne {n : Type*} [Fintype n] [DecidableEq n]
    (φ : AlgState (Matrix (ι × κ) (ι × κ) ℂ)) (M : Measurement (n → Bool) (Matrix ι ι ℂ)) {ε : ℝ}
    (hε : 1 - ε ≤ ∑ x, (φ ((M.effect x * M.effect x) ⊗ₖ 1)).re) :
    ∃ P : Measurement (n → Bool) (Matrix ι ι ℂ), P.IsProjective ∧
      (∀ a, P.charObs a ∈ unitary (Matrix ι ι ℂ)) ∧
      (∀ a a', P.charObs a * P.charObs a' = P.charObs (a + a')) ∧
      𝔼 a, φ.norm ((M.charObs a - P.charObs a) ⊗ₖ 1) ^ 2 ≤ 9 * ε := by
  obtain ⟨P, hP, hU, hmul, h⟩ :=
    exists_isProjective_charObs (φ.comap kroneckerOne (OrderHomClass.mono _)) M hε
  exact ⟨P, hP, hU, hmul, by simpa only [AlgState.norm_comap, kroneckerOne_apply] using h⟩

end Measurement

end LocalOrthogonalization

section LinearityTest

open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder BigOperators Matrix.Norms.L2Operator

variable {ι κ n : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype n]
  [DecidableEq n]

/-- **Exactly linear observables from the linearity and consistency tests**, on the first player's
factor of a tensor-product strategy. -/
theorem exists_isProjective_charObs_of_linearityTest (φ : AlgState (Matrix (ι × κ) (ι × κ) ℂ))
    (A : (n → Bool) → Matrix ι ι ℂ) (hA : ∀ a, IsSelfAdjoint (A a)) (hA2 : ∀ a, A a * A a = 1)
    (N₁ N₂ : (n → Bool) → (n → Bool) → Matrix κ κ ℂ) (hN₁ : ∀ a b, N₁ a b ∈ unitary (Matrix κ κ ℂ))
    {ε η₁ η₂ : ℝ}
    (hL : 1 - ε ≤ 𝔼 a, 𝔼 b, (φ ((1 ⊗ₖ N₁ a b) * (1 ⊗ₖ N₂ a b) * (A (a + b) ⊗ₖ 1))).re)
    (hC₁ : 𝔼 a, 𝔼 b, φ.norm (A a ⊗ₖ 1 - 1 ⊗ₖ N₁ a b) ^ 2 ≤ η₁)
    (hC₂ : 𝔼 a, 𝔼 b, φ.norm (A b ⊗ₖ 1 - 1 ⊗ₖ N₂ a b) ^ 2 ≤ η₂) :
    ∃ P : Measurement (n → Bool) (Matrix ι ι ℂ), P.IsProjective ∧
      (∀ a, P.charObs a ∈ unitary (Matrix ι ι ℂ)) ∧
      (∀ a a', P.charObs a * P.charObs a' = P.charObs (a + a')) ∧
      𝔼 a, φ.norm ((A a - P.charObs a) ⊗ₖ 1) ^ 2 ≤ 40 * (ε + √η₁ + √η₂) := by
  have hAu : ∀ a, A a ∈ unitary (Matrix ι ι ℂ) := fun a => (hA a).mem_unitary_of_mul_self (hA2 a)
  have hlin := one_sub_le_expect_re_apply_mul_mul φ (fun c => kroneckerOne (κ := κ) (A c))
    (fun a b => oneKronecker (ι := ι) (N₁ a b)) (fun a b => oneKronecker (ι := ι) (N₂ a b))
    (fun a => (Unitary.star_mul_self_of_mem (Unitary.map_mem _ (hAu a))).le)
    (fun a b => (Unitary.star_mul_self_of_mem (Unitary.map_mem _ (hN₁ a b))).le)
    (fun a b c => (commute_kroneckerOne_oneKronecker _ _).symm)
    (fun a b c => (commute_kroneckerOne_oneKronecker _ _).symm)
    (by simpa only [kroneckerOne_apply, oneKronecker_apply] using hL)
    (by simpa only [kroneckerOne_apply, oneKronecker_apply] using hC₁)
    (by simpa only [kroneckerOne_apply, oneKronecker_apply] using hC₂)
  refine exists_isProjective_charObs_kroneckerOne_of_linear φ A hA hA2 ?_
  have e : ∀ a b, (A a * A b * A (a + b)) ⊗ₖ (1 : Matrix κ κ ℂ) =
      kroneckerOne (A a) * kroneckerOne (A b) * kroneckerOne (A (a + b)) := fun a b => by
    rw [← map_mul, ← map_mul, kroneckerOne_apply]
  simp only [e]
  linarith

end LinearityTest

end Cslib.Quantum
