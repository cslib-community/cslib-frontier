/-
Copyright (c) 2026 Karn Seth, Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Davide Paglieri
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Foundations.Quantum.DensityMatrix.EntropicUncertainty
import Mathlib.Tactic.NormNum

/-!
# Tests for `EntropicUncertainty`

Non-vacuous strict-`module` client witnesses exercising:
* orthogonal-projector pinching (`pinch`, `isDensityMatrix_pinch`, `supportLE_pinch`,
  `relativeEntropyReal_pinch`, `vonNeumannEntropy_le_vonNeumannEntropy_pinch`);
* the general-POVM CCYZ master inequality (`entropicUncertainty_povm_postMeasurement`), general
  POVM bounds (`entropicUncertainty_general_povm_pure`, `entropicUncertainty_general_povm`), and
  rank-1 sharpness counterexample (`exists_higherRank_povm_violates_ccyz`);
* rank-1 POVM / unitary-basis Maassen–Uffink and CCYZ bounds (`isRankOne_basis_comap`,
  `ccyz_unitary_basis`, `maassenUffink`, `maassenUffink_ccyz`, `maassenUffink_ccyz_sup`);
* mutually unbiased bases (`isMutuallyUnbiased_one_hadamardN`, `entropicUncertainty_mub`),
  `n`-qubit Hadamard (`entropicUncertainty_hadamardN`) on 1-qubit and 2-qubit pure and mixed
  states, and exact tightness on computational, Hadamard, and maximally mixed states.
-/

public section

namespace CslibFrontierTests.Foundations.Quantum.DensityMatrix.EntropicUncertainty

open Cslib.Quantum
open scoped Matrix MatrixOrder ComplexOrder

/-! ### 1. Pinching identity and entropy monotonicity on a qubit computational-basis family -/

/-- Computational-basis orthogonal projector family on a single qubit (`Bool`). -/
def qubitBasisProjectorFamily : ProjectorFamily Bool Bool where
  proj b := Matrix.single b b (1 : ℂ)
  isHermitian b := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.single_apply]
    by_cases h : b = i ∧ b = j
    · rcases h with ⟨rfl, rfl⟩
      simp
    · have h' : ¬(b = j ∧ b = i) := fun hji => h ⟨hji.2, hji.1⟩
      simp [h, h']
  mul_self b := by rw [Matrix.single_mul_single_same, one_mul]
  mul_of_ne {a b} hab := by rw [Matrix.single_mul_single_of_ne _ _ _ _ hab]
  sum_proj := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.single_apply]

/-- Concrete pinching witness on `qubitBasisProjectorFamily` and a qubit pure state. -/
theorem witness_pinch_qubit :
    let P := qubitBasisProjectorFamily
    let ρ : Matrix Bool Bool ℂ := pureState (ket false)
    IsDensityMatrix (pinch P ρ) ∧
      SupportLE ρ (pinch P ρ) ∧
      relativeEntropyReal ρ (pinch P ρ) =
        (vonNeumannEntropy (pinch P ρ) - vonNeumannEntropy ρ) * Real.log 2 ∧
      vonNeumannEntropy ρ ≤ vonNeumannEntropy (pinch P ρ) := by
  intro P ρ
  have hρ : IsDensityMatrix ρ := isDensityMatrix_pureState (norm_ket false)
  exact ⟨isDensityMatrix_pinch P hρ,
    supportLE_pinch P hρ.posSemidef,
    relativeEntropyReal_pinch P ρ,
    vonNeumannEntropy_le_vonNeumannEntropy_pinch P hρ⟩

/-! ### 2. General POVMs, CCYZ master inequality, and rank-1 sharpness -/

/-- Concrete witness exercising `entropicUncertainty_povm_postMeasurement` and
`entropicUncertainty_general_povm_pure`. -/
theorem witness_povm_postMeasurement_and_general_pure :
    ∃ (M : POVM Unit Bool) (ψ : EuclideanSpace ℂ Bool) (hψ : ‖ψ‖ = 1),
      -Real.logb 2 1 ≤
        Cslib.Probability.PMF.entropy
            (M.measureDensity (pureState ψ) (isDensityMatrix_pureState hψ)) +
          Cslib.Probability.PMF.entropy
            (M.measureDensity (pureState ψ) (isDensityMatrix_pureState hψ)) ∧
      -Real.logb 2 1 + vonNeumannEntropy (pureState ψ) ≤
        vonNeumannEntropy (M.postMeasurementState (pureState ψ)) +
          Cslib.Probability.PMF.entropy
            (M.measureDensity (pureState ψ) (isDensityMatrix_pureState hψ)) := by
  let M : POVM Unit Bool := {
    effect := fun _ => 1
    posSemidef := fun _ => Matrix.PosSemidef.one
    sum_effect := by simp only [Fintype.sum_unique]
  }
  have hsq : ∀ x : Unit, M.sqrtEffect x = 1 := fun x => by
    rw [POVM.sqrtEffect]
    have h1 : (0 : Matrix Bool Bool ℂ) ≤ 1 :=
      Matrix.le_iff.mpr (by simpa only [sub_zero] using Matrix.PosSemidef.one)
    exact (CFC.sqrt_eq_iff 1 1 h1 h1).mpr (Matrix.one_mul 1)
  have hc : ∀ x y : Unit,
      M.sqrtEffect x * M.effect y * M.sqrtEffect x ≤ (1 : ℝ) • (1 : Matrix Bool Bool ℂ) := by
    intro x y
    simp only [hsq x, M, Matrix.one_mul, one_smul]
    exact le_refl 1
  have hdm := isDensityMatrix_pureState (norm_ket false)
  have hpm := entropicUncertainty_povm_postMeasurement M M hdm (c := fun _ => 1) hc
  have hsum : ∑ x : Unit, M.densityProb (pureState (ket false)) x * (1 : ℝ) = 1 := by
    simp only [mul_one, M.sum_densityProb, hdm.trace_eq_one, Complex.one_re]
  rw [hsum] at hpm
  exact ⟨M, ket false, norm_ket false,
    entropicUncertainty_general_povm_pure M M (norm_ket false) hc, hpm⟩

/-- Concrete witness pairing `entropicUncertainty_general_povm` with the rank-1 sharpness
counterexample `exists_higherRank_povm_violates_ccyz`. -/
theorem witness_higherRank_povm_sharpness :
    ∃ (M N : POVM Unit Bool) (ρ : Matrix Bool Bool ℂ) (hρ : IsDensityMatrix ρ) (c : ℝ),
      (∀ x y, M.sqrtEffect x * N.effect y * M.sqrtEffect x ≤ c • (1 : Matrix Bool Bool ℂ)) ∧
      (-Real.logb 2 c ≤
        Cslib.Probability.PMF.entropy (M.measureDensity ρ hρ) +
          Cslib.Probability.PMF.entropy (N.measureDensity ρ hρ)) ∧
      (Cslib.Probability.PMF.entropy (M.measureDensity ρ hρ) +
          Cslib.Probability.PMF.entropy (N.measureDensity ρ hρ) <
        -Real.logb 2 c + vonNeumannEntropy ρ) := by
  obtain ⟨M, N, ρ, hρ, c, hc, hlt⟩ := exists_higherRank_povm_violates_ccyz
  exact ⟨M, N, ρ, hρ, c, hc, entropicUncertainty_general_povm M N hρ hc, hlt⟩

/-! ### 3. Rank-1 POVMs, MUBs, Maassen–Uffink, CCYZ, and BB84 tightness -/

/-- Concrete rank-1 and MUB witness for `hadamardN 1` and `hadamardN 2`, including exact
`2`-qubit overlap magnitude `1 / 2`. -/
theorem witness_rankOne_and_mub :
    (POVM.basis.comap (hadamardN 1) (hadamardN_mem_unitaryGroup 1)).IsRankOne ∧
      (POVM.basis.comap (hadamardN 2) (hadamardN_mem_unitaryGroup 2)).IsRankOne ∧
      IsMutuallyUnbiased (1 : Matrix (Cslib.BitString 1) (Cslib.BitString 1) ℂ) (hadamardN 1) ∧
      IsMutuallyUnbiased (1 : Matrix (Cslib.BitString 2) (Cslib.BitString 2) ℂ) (hadamardN 2) ∧
      ‖((1 : Matrix (Cslib.BitString 2) (Cslib.BitString 2) ℂ) * (hadamardN 2)ᴴ)
        (fun _ => false) (fun _ => false)‖ = (2 : ℝ)⁻¹ := by
  have hmub2 := isMutuallyUnbiased_one_hadamardN 2
  have hent := hmub2.norm_mul_conjTranspose (fun _ => false) (fun _ => false)
  have hcard : (Fintype.card (Cslib.BitString 2) : ℝ) = 4 := by
    simp only [Cslib.BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat]
    norm_num
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hcard, hsqrt4] at hent
  exact ⟨isRankOne_basis_comap (hadamardN 1) (hadamardN_mem_unitaryGroup 1),
    isRankOne_basis_comap (hadamardN 2) (hadamardN_mem_unitaryGroup 2),
    isMutuallyUnbiased_one_hadamardN 1, hmub2, hent⟩

/-- Concrete 1-qubit Z/X (`1` vs. `hadamardN 1`) Maassen–Uffink (`1 ≤ H_Z + H_X`) and CCYZ
(`1 + S(ρ) ≤ H_Z + H_X`, plus `maassenUffink_ccyz_sup` and `ccyz_unitary_basis`) witnesses on
both a pure basis state and the 1-qubit maximally mixed state. -/
theorem witness_qubit_maassenUffink_and_ccyz :
    let U : Matrix (Cslib.BitString 1) (Cslib.BitString 1) ℂ := 1
    let hU : U ∈ Matrix.unitaryGroup (Cslib.BitString 1) ℂ := OneMemClass.one_mem _
    let V := hadamardN 1
    let hV := hadamardN_mem_unitaryGroup 1
    let z0 : Cslib.BitString 1 := fun _ => false
    let hdm := isDensityMatrix_pureState (norm_ket z0)
    ((1 : ℝ) ≤
        Cslib.Probability.PMF.entropy ((POVM.basis.comap U hU).measureDensity (pureState (ket z0))
            hdm) +
          Cslib.Probability.PMF.entropy ((POVM.basis.comap V hV).measureDensity (pureState (ket z0))
            hdm)) ∧
    ((1 : ℝ) + vonNeumannEntropy (pureState (ket z0)) ≤
        Cslib.Probability.PMF.entropy ((POVM.basis.comap U hU).measureDensity (pureState (ket z0))
            hdm) +
          Cslib.Probability.PMF.entropy ((POVM.basis.comap V hV).measureDensity (pureState (ket z0))
            hdm)) ∧
    (-2 * Real.logb 2 (maxBasisOverlap U V) + vonNeumannEntropy (pureState (ket z0)) ≤
        Cslib.Probability.PMF.entropy ((POVM.basis.comap U hU).measureDensity (pureState (ket z0))
            hdm) +
          Cslib.Probability.PMF.entropy ((POVM.basis.comap V hV).measureDensity (pureState (ket z0))
            hdm)) ∧
    (∃ (ρ : Matrix (Cslib.BitString 1) (Cslib.BitString 1) ℂ) (hρ : IsDensityMatrix ρ),
      -Real.logb 2 (∑ x, (POVM.basis.comap U hU).densityProb ρ x * (2 : ℝ)⁻¹) +
          vonNeumannEntropy ρ ≤
        Cslib.Probability.PMF.entropy ((POVM.basis.comap U hU).measureDensity ρ hρ) +
          Cslib.Probability.PMF.entropy ((POVM.basis.comap V hV).measureDensity ρ hρ)) := by
  intro U hU V hV z0 hdm
  have hmub1 := isMutuallyUnbiased_one_hadamardN 1
  have hcard1 : (Fintype.card (Cslib.BitString 1) : ℝ) = 2 := by
    simp only [Cslib.BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_ofNat, pow_one]
  have hov : ∀ x y, ‖(U * Vᴴ) x y‖ ≤ (Real.sqrt 2)⁻¹ := fun x y => by
    have h := hmub1.norm_mul_conjTranspose x y
    rw [hcard1] at h
    exact le_of_eq h
  have hmu : (1 : ℝ) ≤
      Cslib.Probability.PMF.entropy ((POVM.basis.comap U hU).measureDensity (pureState (ket z0))
          hdm) +
        Cslib.Probability.PMF.entropy ((POVM.basis.comap V hV).measureDensity (pureState (ket z0))
          hdm) := by
    have h := maassenUffink U V hU hV hdm hov
    have hlog : -2 * Real.logb 2 (Real.sqrt 2)⁻¹ = (1 : ℝ) := by
      rw [Real.logb_inv, neg_mul_neg]
      have hsq : Real.logb 2 (Real.sqrt 2 ^ 2) = 1 := by
        rw [Real.sq_sqrt (by norm_num), Real.logb_self_eq_one (by norm_num)]
      rw [Real.logb_pow, Nat.cast_ofNat] at hsq
      exact hsq
    rwa [hlog] at h
  obtain ⟨hρ₁, _⟩ := entropicUncertainty_hadamardN_tight_maximallyMixed 1
  have hccyz_mixed := ccyz_unitary_basis U V hU hV hρ₁ (c := fun _ => (2 : ℝ)⁻¹) fun x y => by
    have h := hmub1.norm_mul_conjTranspose x y
    rw [hcard1] at h
    rw [h, inv_pow, Real.sq_sqrt (by norm_num)]
  exact ⟨hmu,
    by simpa only [Nat.cast_one] using entropicUncertainty_hadamardN 1 hdm,
    maassenUffink_ccyz_sup U V hU hV hdm,
    _, hρ₁, hccyz_mixed⟩

/-- Exact BB84 tightness witnesses on computational basis states (`n = 1, 2`), a Hadamard basis
state (`n = 1`), and the maximally mixed state (`n = 2`). -/
theorem witness_hadamardN_tightness :
    let z1 : Cslib.BitString 1 := fun _ => true
    let z2 : Cslib.BitString 2 := fun i => i.val = 0
    (Cslib.Probability.PMF.entropy
          ((POVM.basis.comap (1 : Matrix (Cslib.BitString 1) (Cslib.BitString 1) ℂ)
            (OneMemClass.one_mem _)).measureDensity (pureState (ket z1))
            (isDensityMatrix_pureState (norm_ket z1))) +
        Cslib.Probability.PMF.entropy
          ((POVM.basis.comap (hadamardN 1) (hadamardN_mem_unitaryGroup 1)).measureDensity
            (pureState (ket z1)) (isDensityMatrix_pureState (norm_ket z1))) =
      (1 : ℝ) + vonNeumannEntropy (pureState (ket z1))) ∧
    (Cslib.Probability.PMF.entropy
          ((POVM.basis.comap (1 : Matrix (Cslib.BitString 2) (Cslib.BitString 2) ℂ)
            (OneMemClass.one_mem _)).measureDensity (pureState (ket z2))
            (isDensityMatrix_pureState (norm_ket z2))) +
        Cslib.Probability.PMF.entropy
          ((POVM.basis.comap (hadamardN 2) (hadamardN_mem_unitaryGroup 2)).measureDensity
            (pureState (ket z2)) (isDensityMatrix_pureState (norm_ket z2))) =
      (2 : ℝ) + vonNeumannEntropy (pureState (ket z2))) ∧
    (∃ (ψ : EuclideanSpace ℂ (Cslib.BitString 1)) (hψ : ‖ψ‖ = 1),
      Cslib.Probability.PMF.entropy
          ((POVM.basis.comap (1 : Matrix (Cslib.BitString 1) (Cslib.BitString 1) ℂ)
            (OneMemClass.one_mem _)).measureDensity (pureState ψ) (isDensityMatrix_pureState hψ)) +
        Cslib.Probability.PMF.entropy
          ((POVM.basis.comap (hadamardN 1) (hadamardN_mem_unitaryGroup 1)).measureDensity
            (pureState ψ) (isDensityMatrix_pureState hψ)) =
        (1 : ℝ) + vonNeumannEntropy (pureState ψ)) ∧
    (∃ (ρ : Matrix (Cslib.BitString 2) (Cslib.BitString 2) ℂ) (hρ : IsDensityMatrix ρ),
      Cslib.Probability.PMF.entropy
          ((POVM.basis.comap (1 : Matrix (Cslib.BitString 2) (Cslib.BitString 2) ℂ)
            (OneMemClass.one_mem _)).measureDensity ρ hρ) +
        Cslib.Probability.PMF.entropy
          ((POVM.basis.comap (hadamardN 2) (hadamardN_mem_unitaryGroup 2)).measureDensity ρ hρ) =
        (2 : ℝ) + vonNeumannEntropy ρ) := by
  intro z1 z2
  obtain ⟨hψ, hhad⟩ := entropicUncertainty_hadamardN_tight_hadamardKet 1 (fun _ => false)
  obtain ⟨hρ, hmix⟩ := entropicUncertainty_hadamardN_tight_maximallyMixed 2
  exact ⟨by simpa only [Nat.cast_one] using entropicUncertainty_hadamardN_tight_ket 1 z1,
    by simpa only [Nat.cast_ofNat] using entropicUncertainty_hadamardN_tight_ket 2 z2,
    ⟨_, hψ, by simpa only [Nat.cast_one] using hhad⟩,
    ⟨_, hρ, by simpa only [Nat.cast_ofNat] using hmix⟩⟩

end CslibFrontierTests.Foundations.Quantum.DensityMatrix.EntropicUncertainty
