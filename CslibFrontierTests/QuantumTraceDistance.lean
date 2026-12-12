/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Foundations.Quantum.Bell
public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
public import CslibFrontier.Foundations.Quantum.Pauli
public import CslibFrontierTests.QuantumState
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure

/-!
# Tests for trace-distance data processing and Holevo–Helstrom discrimination

Concrete witnesses and boundary checks for
`CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing`:

1. Orthogonal pure states `|0⟩, |1⟩` have trace distance `1`, identical states have distance `0`,
   and `|0⟩, |1⟩` have perfect Holevo–Helstrom discrimination probability `1`.
2. Non-orthogonal pure states `|0⟩, |+⟩` have exact trace distance `1 / √2 = √2 / 2`; `helstromPOVM`
   attains optimal equal-prior success `1 / 2 + √2 / 4`, strictly beating computational-basis
   measurement (`3 / 4`).
3. Computational-basis dephasing `{|b⟩⟨b|}` strictly contracts trace distance on `|+⟩, |-⟩` from
   `1` to `0`, witnessing strict inequality in `traceDistance_kraus_le`.
4. Rectangular isometric embedding `ℂ^Bool → ℂ^(Bool × Fin 3)` preserves `traceDistance`
   (`traceDistance_densityConj`), while discarding a qubit strictly contracts `traceDistance`
   between orthogonal Bell states `|Φ⁺⟩, |Φ⁻⟩` from `1` to `0` (and between `|Φ⁺⟩⟨Φ⁺|` and the
   classically correlated mixture `½ (|00⟩⟨00| + |11⟩⟨11|)`).
5. General Hermitian variational characterization
   (`Matrix.re_trace_mul_le_half_re_trace_add_traceNorm`,
   `Matrix.IsHermitian.re_trace_nonnegProj_mul`) on a non-traceless Hermitian matrix, plus a
   non-Hermitian boundary witness (`i • I`) where attainment fails.
6. Unequal-prior (`p = 3 / 7`) Holevo–Helstrom discrimination of `|0⟩` and `|+⟩`, with exact
   trace norm `5 / 7` and projective Helstrom optimum `6 / 7` strictly beating computational-basis
   readout (`5 / 7`).
7. On unnormalized positive matrices `ρ = I_2` (`Tr ρ = 2`) and `σ = 0` (`Tr σ = 0`),
   `traceDistance ρ σ = 1` while `helstromPOVM` has outcome-`false` weight difference `2 ≠ 1`,
   showing the equal-trace hypothesis `ρ.trace.re = σ.trace.re` in
   `helstromPOVM_densityProb_sub_false` is necessary.
-/

public section

namespace CslibFrontierTests.QuantumTraceDistance

open Cslib.Quantum CslibFrontierTests.QuantumProtocols Matrix Finset
open scoped MatrixOrder ComplexOrder

/-! ### Orthogonal pure states `|0⟩` and `|1⟩` -/

theorem traceDistance_ket_false_ket_true :
    traceDistance (pureState (ket false)) (pureState (ket true)) = 1 := by
  have hub := traceDistance_le_one
    (isDensityMatrix_pureState (norm_ket false)) (isDensityMatrix_pureState (norm_ket true))
  have hlb := POVM.basis.half_sum_abs_densityProb_sub_le_traceDistance
    (pureState (ket false)) (pureState (ket true))
  rw [Fintype.sum_bool, POVM.densityProb_basis, POVM.densityProb_basis,
    POVM.densityProb_basis, POVM.densityProb_basis] at hlb
  simp only [pureState_apply, ket_apply, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
    star_one, mul_one, star_zero, mul_zero, Complex.one_re, Complex.zero_re] at hlb
  norm_num at hlb
  linarith

-- Identical pure states have trace distance `0`.
example : traceDistance (pureState (ket false)) (pureState (ket false)) = 0 :=
  traceDistance_self _

-- Orthogonal states are perfectly distinguishable under equal priors.
example :
    let hρ := isDensityMatrix_pureState (norm_ket false)
    let hσ := isDensityMatrix_pureState (norm_ket true)
    let hΔ := hρ.posSemidef.isHermitian.sub hσ.posSemidef.isHermitian
    (1 / 2 : ℝ) * ((helstromPOVM hΔ).densityProb (pureState (ket false)) false +
        (helstromPOVM hΔ).densityProb (pureState (ket true)) true) = 1 := by
  intro hρ hσ hΔ
  rw [helstromPOVM_success hρ hσ, traceDistance_ket_false_ket_true]
  norm_num

/-! ### Non-orthogonal states `|0⟩` and `|+⟩`: exact `√2 / 2` distance and Helstrom advantage -/

private theorem pureState_plus_apply (b c : Bool) :
    pureState plus b c = (2⁻¹ : ℂ) := by
  rw [pureState_apply, plus_apply, plus_apply, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem traceDistance_ket_false_plus :
    traceDistance (pureState (ket false)) (pureState plus) = Real.sqrt 2 / 2 := by
  let Δ : Matrix Bool Bool ℂ := pureState (ket false) - pureState plus
  have hΔ_entry (b c : Bool) : Δ b c = (if b = false ∧ c = false then 1 else 0) - (2⁻¹ : ℂ) := by
    dsimp only [Δ]
    rw [Matrix.sub_apply, pureState_plus_apply, pureState_apply, ket_apply]
    cases b <;> cases c <;> simp
  have hgram : Δᴴ * Δ = (2⁻¹ : ℂ) • (1 : Matrix Bool Bool ℂ) := by
    ext b c
    rw [Matrix.mul_apply, Fintype.sum_bool]
    simp only [conjTranspose_apply, hΔ_entry]
    cases b <;> cases c <;> norm_num
  let S : Matrix Bool Bool ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ)
  have hS_psd : S.PosSemidef := by
    dsimp only [S]
    rw [Complex.coe_smul]
    exact PosSemidef.one.smul (inv_nonneg.mpr (Real.sqrt_nonneg 2))
  have hsqrt : CFC.sqrt (Δᴴ * Δ) = S := by
    rw [hgram]
    apply CFC.sqrt_unique _ hS_psd.nonneg
    dsimp only [S]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← Complex.ofReal_mul,
      ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  unfold traceDistance Matrix.traceNorm
  change (CFC.sqrt (Δᴴ * Δ)).trace.re / 2 = Real.sqrt 2 / 2
  rw [hsqrt]
  dsimp only [S]
  rw [trace_smul, trace_one, Fintype.card_bool, smul_eq_mul]
  simp only [Nat.cast_ofNat, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
  have h2 : (Real.sqrt 2)⁻¹ * 2 = Real.sqrt 2 := by
    have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    calc
      (Real.sqrt 2)⁻¹ * 2 = (Real.sqrt 2)⁻¹ * (Real.sqrt 2 * Real.sqrt 2) := by
        rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      _ = Real.sqrt 2 := inv_mul_cancel_left₀ hne (Real.sqrt 2)
  rw [h2]

-- Computational-basis readout succeeds on `|0⟩` vs `|+⟩` with probability `3 / 4`, strictly
-- below the Holevo–Helstrom optimum `(2 + √2) / 4`.
theorem basis_success_ket_false_plus :
    (1 / 2 : ℝ) * (POVM.basis.densityProb (pureState (ket false)) false +
      POVM.basis.densityProb (pureState plus) true) = 3 / 4 := by
  rw [POVM.densityProb_basis, POVM.densityProb_basis, pureState_plus_apply]
  simp only [pureState_apply, ket_apply, ↓reduceIte, star_one, mul_one, Complex.one_re]
  norm_num

-- `|0⟩` and `|+⟩` have trace distance `1 / √2` and exact equal-prior Helstrom success
-- `1 / 2 + √2 / 4`.
example :
    let hρ := isDensityMatrix_pureState (norm_ket false)
    let hσ := isDensityMatrix_pureState norm_plus
    let hΔ := hρ.posSemidef.isHermitian.sub hσ.posSemidef.isHermitian
    traceDistance (pureState (ket false)) (pureState plus) = 1 / Real.sqrt 2 ∧
      (1 / 2 : ℝ) * ((helstromPOVM hΔ).densityProb (pureState (ket false)) false +
          (helstromPOVM hΔ).densityProb (pureState plus) true) =
        1 / 2 + Real.sqrt 2 / 4 := by
  intro hρ hσ hΔ
  refine ⟨?_, ?_⟩
  · rw [traceDistance_ket_false_plus]
    have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp
    exact Real.sq_sqrt (by norm_num)
  · rw [helstromPOVM_success hρ hσ, traceDistance_ket_false_plus]
    ring

example :
    let hρ := isDensityMatrix_pureState (norm_ket false)
    let hσ := isDensityMatrix_pureState norm_plus
    let hΔ := hρ.posSemidef.isHermitian.sub hσ.posSemidef.isHermitian
    (1 / 2 : ℝ) * (POVM.basis.densityProb (pureState (ket false)) false +
        POVM.basis.densityProb (pureState plus) true) <
      (1 / 2 : ℝ) * ((helstromPOVM hΔ).densityProb (pureState (ket false)) false +
        (helstromPOVM hΔ).densityProb (pureState plus) true) := by
  intro hρ hσ hΔ
  rw [basis_success_ket_false_plus, helstromPOVM_success hρ hσ, traceDistance_ket_false_plus]
  have hgt : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-! ### Strict contraction under computational-basis dephasing (`traceDistance_kraus_le`) -/

/-- The state `|-⟩ = H|1⟩ = (|0⟩ - |1⟩)/√2`. -/
noncomputable def minus : EuclideanSpace ℂ Bool :=
  unitaryEquiv ⟨Gate.hadamardMatrix, Gate.hadamardMatrix_mem_unitaryGroup⟩ (ket true)

theorem minus_apply (b : Bool) :
    minus.ofLp b = if b then -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  rw [minus, unitaryEquiv_apply, Gate.hadamardMatrix_mulVec]
  cases b <;> simp

/-- Computational-basis projection Kraus operators `K_b = |b⟩⟨b|`. -/
def dephaseKraus (b : Bool) : Matrix Bool Bool ℂ :=
  Matrix.single b b 1

theorem sum_dephaseKraus_conjTranspose_mul :
    ∑ b : Bool, (dephaseKraus b)ᴴ * dephaseKraus b = 1 := by
  ext i j
  rw [Matrix.sum_apply, Fintype.sum_bool]
  cases i <;> cases j <;>
    simp [dephaseKraus, Matrix.mul_apply, Matrix.single_apply]

-- Dephasing collapses both `|+⟩⟨+|` and `|-⟩⟨-|` to the maximally mixed state `I / 2`, strictly
-- contracting their trace distance from `1` to `0`.
example :
    traceDistance
        (∑ b : Bool, dephaseKraus b * pureState plus * (dephaseKraus b)ᴴ)
        (∑ b : Bool, dephaseKraus b * pureState minus * (dephaseKraus b)ᴴ) = 0 ∧
      traceDistance (pureState plus) (pureState minus) = 1 := by
  have hdeph_diag (ρ : Matrix Bool Bool ℂ) (hdiag : ∀ b, ρ b b = (2⁻¹ : ℂ)) :
      (∑ b : Bool, dephaseKraus b * ρ * (dephaseKraus b)ᴴ) =
        (2⁻¹ : ℂ) • (1 : Matrix Bool Bool ℂ) := by
    ext i j
    rw [Matrix.sum_apply, Fintype.sum_bool]
    simp only [dephaseKraus, Matrix.mul_apply, Fintype.sum_bool, conjTranspose_apply,
      Matrix.single_apply]
    cases i <;> cases j <;> simp [hdiag]
  have hminus_diag (b : Bool) : pureState minus b b = (2⁻¹ : ℂ) := by
    rw [pureState_apply, minus_apply]
    cases b <;>
      simp [Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hH_plus : pureState plus =
      Gate.hadamardMatrix * pureState (ket false) * Gate.hadamardMatrixᴴ := by
    rw [← densityConj_apply, densityConj_pureState]
    congr 1
    ext b
    rw [plus_apply]
    cases b <;> simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Gate.hadamardMatrix_mulVec]
  have hH_minus : pureState minus =
      Gate.hadamardMatrix * pureState (ket true) * Gate.hadamardMatrixᴴ := by
    rw [← densityConj_apply, densityConj_pureState]
    rfl
  refine ⟨by
      rw [hdeph_diag _ (fun b => pureState_plus_apply b b), hdeph_diag _ hminus_diag,
        traceDistance_self],
    ?_⟩
  rw [hH_plus, hH_minus, traceDistance_conj_unitary Gate.hadamardMatrix_mem_unitaryGroup,
    traceDistance_ket_false_ket_true]

/-! ### Isometric invariance and strict contraction under partial trace -/

/-- Rectangular isometric embedding `b ↦ (b, 0)` of one qubit into a `2 × 3`-dimensional space. -/
def embedQubitToSix : Matrix (Bool × Fin 3) Bool ℂ :=
  fun bk c => if bk.1 = c ∧ bk.2 = 0 then 1 else 0

theorem embedQubitToSix_isometry : embedQubitToSixᴴ * embedQubitToSix = 1 := by
  ext b c
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  cases b <;> cases c <;>
    simp [embedQubitToSix, Fin.sum_univ_three]

example (ρ σ : Matrix Bool Bool ℂ) :
    traceDistance (densityConj embedQubitToSix ρ) (densityConj embedQubitToSix σ) =
      traceDistance ρ σ :=
  traceDistance_densityConj embedQubitToSix_isometry ρ σ

/-- The classically correlated two-qubit state `½ (|00⟩⟨00| + |11⟩⟨11|)`. -/
noncomputable def classicalCorrelated : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  (2⁻¹ : ℂ) • (pureState (ket (false, false)) + pureState (ket (true, true)))

-- Discarding the second qubit maps both the EPR pair `|Φ⁺⟩⟨Φ⁺|` and `classicalCorrelated` to
-- `I / 2` (marginal trace distance `0`), while their joint trace distance is strictly positive.
example :
    traceDistance (partialTraceRight (pureState bell))
        (partialTraceRight classicalCorrelated) = 0 ∧
      0 < traceDistance (pureState bell) classicalCorrelated := by
  have hbell_pt : partialTraceRight (pureState bell) = (2⁻¹ : ℂ) • (1 : Matrix Bool Bool ℂ) := by
    rw [bell_eq_maxEntangled, partialTraceRight_pureState_maxEntangled, Fintype.card_bool,
      Nat.cast_ofNat]
  have hcc_pt : partialTraceRight classicalCorrelated = (2⁻¹ : ℂ) • (1 : Matrix Bool Bool ℂ) := by
    ext i j
    cases i <;> cases j <;>
      simp [classicalCorrelated, partialTraceRight_apply, pureState_apply, ket_apply]
  refine ⟨by rw [hbell_pt, hcc_pt, traceDistance_self], ?_⟩
  have hne : pureState bell ≠ classicalCorrelated := by
    intro h
    have hentry := congrFun (congrFun h (false, false)) (true, true)
    simp only [classicalCorrelated, pureState_apply, bell_apply, ket_apply, ↓reduceIte,
      Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, and_self, star_zero, mul_zero,
      zero_mul, add_zero, smul_zero, Matrix.smul_apply, Matrix.add_apply] at hentry
    have hinv_ne : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ≠ 0 := by
      rw [ Ne, Complex.ofReal_eq_zero, inv_eq_zero]
      exact Real.sqrt_ne_zero'.mpr (by norm_num)
    rcases mul_eq_zero.mp hentry with h1 | h2
    · exact hinv_ne h1
    · exact hinv_ne (star_eq_zero.mp h2)
  exact lt_of_le_of_ne (traceDistance_nonneg _ _)
    (Ne.symm ((traceDistance_eq_zero_iff _ _).not.mpr hne))

/-- The orthogonal Bell state `|Φ⁻⟩ = (|00⟩ - |11⟩) / √2`. -/
noncomputable def bellMinus : EuclideanSpace ℂ (Bool × Bool) :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (false, false) - ket (true, true))

theorem bellMinus_apply (b c : Bool) :
    bellMinus.ofLp (b, c) =
      if b = c then
        if b then -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      else 0 := by
  cases b <;> cases c <;>
    simp [bellMinus, ket_apply]

theorem norm_bellMinus : ‖bellMinus‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type]
  have hc : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ ^ 2 = (2 : ℝ)⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by norm_num)]
  simp only [Fintype.sum_bool, bellMinus_apply, ↓reduceIte, Bool.true_eq_false,
    Bool.false_eq_true, norm_neg, norm_zero, hc]
  norm_num

-- Two orthogonal Bell states `|Φ⁺⟩, |Φ⁻⟩` have trace distance `1`, while their reduced states
-- both equal `I / 2` (marginal trace distance `0`), witnessing strict partial-trace contractivity.
example :
    traceDistance (pureState bell) (pureState bellMinus) = 1 ∧
      partialTraceRight (pureState bell) = partialTraceRight (pureState bellMinus) ∧
      traceDistance (partialTraceRight (pureState bell))
        (partialTraceRight (pureState bellMinus)) = 0 := by
  have hbell := isDensityMatrix_pureState norm_bell
  have hbm := isDensityMatrix_pureState norm_bellMinus
  have hub := traceDistance_le_one hbell hbm
  have hproj : pureState bell * pureState bell = pureState bell :=
    pureState_mul_self_of_norm_eq_one bell norm_bell
  have hE₁ : pureState bell ≤ 1 := by
    rw [Matrix.le_iff]
    have hsq : (1 - pureState bell) = (1 - pureState bell)ᴴ * (1 - pureState bell) := by
      rw [conjTranspose_sub, conjTranspose_one, hbell.posSemidef.isHermitian.eq]
      simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hproj]
      abel
    rw [hsq]
    exact posSemidef_conjTranspose_mul_self _
  have hlb := re_trace_mul_sub_le_traceDistance (ρ := pureState bell) (σ := pureState bellMinus)
    hbell.posSemidef.nonneg hE₁ (by rw [hbell.trace_eq_one, hbm.trace_eq_one])
  have horth : pureState bell * pureState bellMinus = 0 := by
    ext p q
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool, pureState_apply,
      bell_apply, bellMinus_apply, Matrix.zero_apply]
    cases p.1 <;> cases p.2 <;> cases q.1 <;> cases q.2 <;> simp
  have hpair : (pureState bell * (pureState bell - pureState bellMinus)).trace.re = 1 := by
    rw [Matrix.mul_sub, hproj, horth, sub_zero, hbell.trace_eq_one, Complex.one_re]
  rw [hpair] at hlb
  have hbell_pt : partialTraceRight (pureState bell) = (2⁻¹ : ℂ) • (1 : Matrix Bool Bool ℂ) := by
    rw [bell_eq_maxEntangled, partialTraceRight_pureState_maxEntangled, Fintype.card_bool,
      Nat.cast_ofNat]
  have hbm_pt :
      partialTraceRight (pureState bellMinus) = (2⁻¹ : ℂ) • (1 : Matrix Bool Bool ℂ) := by
    have hc : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = (2⁻¹ : ℂ) := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    ext i j
    cases i <;> cases j <;>
      simp [partialTraceRight_apply, pureState_apply, bellMinus_apply, hc]
  refine ⟨by linarith, by rw [hbell_pt, hbm_pt], by rw [hbell_pt, hbm_pt, traceDistance_self]⟩

/-! ### General Hermitian variational characterization and non-Hermitian boundary -/

-- For the non-traceless Hermitian matrix `A = diag(3, -1)`, `(Tr A + ‖A‖₁) / 2 = 3` is attained
-- by `hA.nonnegProj` and strictly exceeds `(E * A).trace.re = 1` at `E = (1 / 2) • 1`.
example :
    let A : Matrix Bool Bool ℂ := diagonal fun b => if b then (-1 : ℂ) else 3
    let hA : A.IsHermitian := by
      rw [IsHermitian, diagonal_conjTranspose]
      congr 1
      funext b
      cases b <;> simp
    (hA.nonnegProj * A).trace.re = 3 ∧
      (((2⁻¹ : ℝ) • (1 : Matrix Bool Bool ℂ)) * A).trace.re < (hA.nonnegProj * A).trace.re := by
  intro A hA
  have hnorm : A.traceNorm = 4 := by
    have hAA : Aᴴ * A = diagonal fun b : Bool => if b then (1 : ℂ) else 9 := by
      rw [hA.eq, diagonal_mul_diagonal]
      congr 1
      funext b
      cases b <;> norm_num
    let S : Matrix Bool Bool ℂ := diagonal fun b => if b then (1 : ℂ) else 3
    have hS_psd : S.PosSemidef := posSemidef_diagonal_iff.mpr fun b => by
      cases b <;> simp
    have hsqrt : CFC.sqrt (Aᴴ * A) = S := by
      rw [hAA]
      apply CFC.sqrt_unique _ hS_psd.nonneg
      rw [diagonal_mul_diagonal]
      congr 1
      funext b
      cases b <;> norm_num
    unfold Matrix.traceNorm
    rw [hsqrt, trace_diagonal, Fintype.sum_bool]
    norm_num
  have htr : A.trace.re = 2 := by
    simp only [A, trace_diagonal, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Complex.add_re,
      Complex.neg_re, Complex.one_re, Complex.re_ofNat]
    norm_num
  have hatt : (hA.nonnegProj * A).trace.re = 3 := by
    rw [hA.re_trace_nonnegProj_mul, htr, hnorm]
    norm_num
  refine ⟨hatt, ?_⟩
  rw [hatt, Matrix.smul_mul, Matrix.one_mul, trace_smul, Complex.smul_re, smul_eq_mul, htr]
  norm_num

-- Boundary check: for non-Hermitian `B = i • I_2`, `(re Tr B + ‖B‖₁) / 2 = 1`, whereas every
-- effect `0 ≤ E ≤ 1` has `re Tr(E B) = 0 < 1`, confirming Hermiticity is needed for attainment.
example (E : Matrix Bool Bool ℂ) (hE₀ : 0 ≤ E) :
    let B : Matrix Bool Bool ℂ := Complex.I • (1 : Matrix Bool Bool ℂ)
    (E * B).trace.re = 0 ∧ (B.trace.re + B.traceNorm) / 2 = 1 := by
  intro B
  have hE_herm : E.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp hE₀).isHermitian
  have him : E.trace.im = 0 := by
    have hconj : star E.trace = E.trace := by rw [← trace_conjTranspose, hE_herm.eq]
    have h := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  have hEB : (E * B).trace.re = 0 := by
    simp only [B, Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.I_re, Complex.I_im, zero_mul, one_mul, him, sub_zero]
  have hnorm : B.traceNorm = 2 := by
    unfold Matrix.traceNorm
    have hBB : Bᴴ * B = (1 : Matrix Bool Bool ℂ) := by
      simp only [B, conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_I,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
      norm_num
    rw [hBB, CFC.sqrt_one, trace_one, Fintype.card_bool]
    norm_num
  have htr : B.trace.re = 0 := by
    simp [B, trace_smul, trace_one, Fintype.card_bool]
  refine ⟨hEB, ?_⟩
  rw [htr, hnorm]
  norm_num

/-! ### Unequal-prior (`p = 3 / 7`) Holevo–Helstrom discrimination of `|0⟩` and `|+⟩` -/

-- At prior `p = 3 / 7` on `|0⟩` vs `|+⟩`, `‖(3/7)|0⟩⟨0| - (4/7)|+⟩⟨+|‖₁ = 5/7`, so the optimal
-- projective Holevo–Helstrom success probability is `6 / 7`, strictly beating computational-basis
-- readout (`5 / 7`).
example :
    let p : ℝ := 3 / 7
    let ρ := pureState (ket false)
    let σ := pureState plus
    let hρ := isDensityMatrix_pureState (norm_ket false)
    let hσ := isDensityMatrix_pureState norm_plus
    let hΔ : (p • ρ - (1 - p) • σ).IsHermitian :=
      (hρ.posSemidef.isHermitian.smul (IsSelfAdjoint.all p)).sub
        (hσ.posSemidef.isHermitian.smul (IsSelfAdjoint.all (1 - p)))
    (helstromPOVM hΔ).toMeasurement.IsProjective ∧
      p * (helstromPOVM hΔ).densityProb ρ false +
          (1 - p) * (helstromPOVM hΔ).densityProb σ true = 6 / 7 ∧
      p * POVM.basis.densityProb ρ false + (1 - p) * POVM.basis.densityProb σ true = 5 / 7 ∧
      ∀ M : POVM Bool Bool,
        p * M.densityProb ρ false + (1 - p) * M.densityProb σ true ≤ 6 / 7 := by
  intro p ρ σ hρ hσ hΔ
  let A : Matrix Bool Bool ℂ := p • ρ - (1 - p) • σ
  have hA_entry (b c : Bool) :
      A b c = if b = false ∧ c = false then (1 / 7 : ℂ) else (-2 / 7 : ℂ) := by
    dsimp only [A, p, ρ, σ]
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Complex.real_smul,
      Complex.real_smul, pureState_plus_apply, pureState_apply, ket_apply]
    cases b <;> cases c <;> norm_num
  let v₁ : Bool → ℂ := fun b => if b then (-1 : ℂ) else 2
  let v₂ : Bool → ℂ := fun b => if b then (2 : ℂ) else 1
  let S : Matrix Bool Bool ℂ :=
    (35⁻¹ : ℝ) • ((2 : ℝ) • vecMulVec v₁ (star v₁) + (3 : ℝ) • vecMulVec v₂ (star v₂))
  have hS_psd : S.PosSemidef :=
    (((posSemidef_vecMulVec_self_star v₁).smul (by norm_num)).add
      ((posSemidef_vecMulVec_self_star v₂).smul (by norm_num))).smul (by norm_num)
  have hS_entry (b c : Bool) :
      S b c =
        if b = false ∧ c = false then (11 / 35 : ℂ)
        else if b = true ∧ c = true then (14 / 35 : ℂ)
        else (2 / 35 : ℂ) := by
    dsimp only [S, v₁, v₂]
    cases b <;> cases c <;>
      simp [vecMulVec_apply, Complex.real_smul] <;> norm_num
  have hsqrt : CFC.sqrt (Aᴴ * A) = S := by
    apply CFC.sqrt_unique _ hS_psd.nonneg
    ext b c
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_bool, Fintype.sum_bool]
    simp only [conjTranspose_apply, hA_entry, hS_entry]
    cases b <;> cases c <;> norm_num
  have hnorm : A.traceNorm = 5 / 7 := by
    unfold Matrix.traceNorm
    rw [hsqrt, Matrix.trace, Fintype.sum_bool]
    simp only [diag_apply, hS_entry, ↓reduceIte, and_self, Bool.true_eq_false, Complex.add_re]
    norm_num
  have hopt : p * (helstromPOVM hΔ).densityProb ρ false +
      (1 - p) * (helstromPOVM hΔ).densityProb σ true = 6 / 7 := by
    rw [helstromPOVM_weighted_success p hρ hσ]
    change 1 / 2 + A.traceNorm / 2 = 6 / 7
    rw [hnorm]
    norm_num
  have hbasis :
      p * POVM.basis.densityProb ρ false + (1 - p) * POVM.basis.densityProb σ true = 5 / 7 := by
    rw [POVM.densityProb_basis, POVM.densityProb_basis]
    dsimp only [p, ρ, σ]
    rw [pureState_plus_apply]
    simp only [pureState_apply, ket_apply, ↓reduceIte, star_one, mul_one, Complex.one_re]
    norm_num
  refine ⟨isProjective_helstromPOVM hΔ, hopt, hbasis, fun M => ?_⟩
  have hub := helstrom_weighted_success_le M p hρ hσ
  change _ ≤ 1 / 2 + A.traceNorm / 2 at hub
  rw [hnorm] at hub
  linarith

/-! ### Boundary check: necessity of equal trace in `helstromPOVM_densityProb_sub_false` -/

-- For unequal-trace positive matrices `ρ = I_2` (`Tr ρ = 2`) and `σ = 0` (`Tr σ = 0`),
-- `traceDistance ρ σ = 1` whereas `(helstromPOVM hΔ).densityProb ρ false -
-- (helstromPOVM hΔ).densityProb σ false = 2 ≠ 1`, confirming `htr : ρ.trace.re = σ.trace.re`
-- cannot be dropped.
example :
    let ρ : Matrix Bool Bool ℂ := 1
    let σ : Matrix Bool Bool ℂ := 0
    let hΔ : (ρ - σ).IsHermitian :=
      PosSemidef.one.isHermitian.sub PosSemidef.zero.isHermitian
    traceDistance ρ σ = 1 ∧
      (helstromPOVM hΔ).densityProb ρ false - (helstromPOVM hΔ).densityProb σ false = 2 := by
  intro ρ σ hΔ
  have hnorm : (ρ - σ).traceNorm = 2 := by
    dsimp only [ρ, σ]
    rw [sub_zero]
    unfold Matrix.traceNorm
    rw [conjTranspose_one, Matrix.one_mul, CFC.sqrt_one, trace_one, Fintype.card_bool]
    norm_num
  have htd : traceDistance ρ σ = 1 := by
    unfold traceDistance
    rw [hnorm]
    norm_num
  have heig (b : Bool) : 0 ≤ hΔ.eigenvalues b := by
    have hpsd : (ρ - σ).PosSemidef := by
      dsimp only [ρ, σ]
      rw [sub_zero]
      exact PosSemidef.one
    exact hpsd.eigenvalues_nonneg b
  have hobs : helstromObservable hΔ = 1 := by
    unfold helstromObservable
    have hdiag :
        (diagonal fun b : Bool => if 0 ≤ hΔ.eigenvalues b then (1 : ℂ) else -1) = 1 := by
      rw [← diagonal_one]
      congr 1
      funext b
      simp [heig b]
    rw [hdiag, map_one]
  refine ⟨htd, ?_⟩
  rw [POVM.densityProb, POVM.densityProb, helstromPOVM_effect, Bool.cond_false, hobs]
  simp only [ρ, σ, Matrix.mul_one, Matrix.mul_zero, trace_zero, Complex.zero_re, sub_zero,
    trace_smul, trace_add, trace_one, Fintype.card_bool, smul_eq_mul]
  norm_num

end CslibFrontierTests.QuantumTraceDistance
