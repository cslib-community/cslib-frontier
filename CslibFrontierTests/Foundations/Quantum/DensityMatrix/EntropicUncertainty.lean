/-
Copyright (c) 2026 Karn Seth, Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Davide Paglieri
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Foundations.Quantum.DensityMatrix.EntropicUncertainty
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for `EntropicUncertainty`

Non-vacuous strict-`module` client witnesses exercising:
* orthogonal-projector pinching (`pinch`, `isDensityMatrix_pinch`, `supportLE_pinch`,
  `relativeEntropyReal_pinch`, `vonNeumannEntropy_le_vonNeumannEntropy_pinch`);
* the post-measurement state interface (`POVM.postMeasurementState`,
  `POVM.postMeasurementState_apply`, `POVM.isDensityMatrix_postMeasurementState`), general-POVM
  CCYZ master inequality (`entropicUncertainty_povm_postMeasurement`), and general-POVM bounds
  (`entropicUncertainty_general_povm_pure`, `entropicUncertainty_general_povm`) at non-trivial
  overlap `c = 1 / 2` (`-log₂ c = 1 > 0`);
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

/-! ### 2. Post-measurement state interface and non-trivial general-POVM CCYZ bounds -/

private theorem qubit_basis_hadamardN_overlap_le (x y : Cslib.BitString 1) :
    let M : POVM (Cslib.BitString 1) (Cslib.BitString 1) := POVM.basis
    let N := POVM.basis.comap (hadamardN 1) (hadamardN_mem_unitaryGroup 1)
    M.sqrtEffect x * N.effect y * M.sqrtEffect x ≤
      ((2 : ℝ)⁻¹ : ℝ) • (1 : Matrix (Cslib.BitString 1) (Cslib.BitString 1) ℂ) := by
  intro M N
  have hsq : M.sqrtEffect x = Matrix.single x x (1 : ℂ) := by
    rw [POVM.sqrtEffect, POVM.basis_effect]
    have h0 : (0 : Matrix (Cslib.BitString 1) (Cslib.BitString 1) ℂ) ≤ Matrix.single x x 1 :=
      Matrix.le_iff.mpr (by simpa only [sub_zero, ← POVM.basis_effect] using M.posSemidef x)
    exact (CFC.sqrt_eq_iff _ _ h0 h0).mpr (by rw [Matrix.single_mul_single_same, one_mul])
  rw [hsq, Matrix.single_mul_mul_single, one_mul, mul_one]
  have hent : N.effect y x x = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by
    simp only [N, POVM.comap, POVM.basis_effect, Matrix.mul_apply, Matrix.single_apply,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single y]
    · rw [Finset.sum_eq_single y]
      · simp only [Matrix.conjTranspose_apply, hadamardN_apply, pow_one, Complex.star_def,
          map_mul, Complex.conj_ofReal]
        have hsign : (Cslib.BitString.signVal (y ⬝ᵥ x) : ℝ) *
            Cslib.BitString.signVal (y ⬝ᵥ x) = 1 := by
          cases (y ⬝ᵥ x) <;> norm_num [Cslib.BitString.signVal]
        have hsq2 : ((Real.sqrt 2)⁻¹ : ℝ) * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
        calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (Cslib.BitString.signVal (y ⬝ᵥ x) : ℂ) *
              ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (Cslib.BitString.signVal (y ⬝ᵥ x) : ℂ))
            = ((((Real.sqrt 2)⁻¹ : ℝ) * (Real.sqrt 2)⁻¹ *
                (Cslib.BitString.signVal (y ⬝ᵥ x) * Cslib.BitString.signVal (y ⬝ᵥ x)) : ℝ) :
                ℂ) := by push_cast; ring
          _ = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by rw [hsign, mul_one, hsq2]
      · intro k _ hk
        simp only [hk.symm, false_and, ite_false]
      · intro hy
        exact absurd (Finset.mem_univ y) hy
    · intro k _ hk
      have h0 : ∑ j : Cslib.BitString 1,
          (if y = j ∧ y = k then (hadamardN 1)ᴴ x j else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => by simp only [hk.symm, and_false, ite_false]
      rw [h0, zero_mul]
    · intro hy
      exact absurd (Finset.mem_univ y) hy
  rw [hent, Matrix.le_iff]
  have hsub : ((2 : ℝ)⁻¹ : ℝ) • (1 : Matrix (Cslib.BitString 1) (Cslib.BitString 1) ℂ) -
      Matrix.single x x (((2 : ℝ)⁻¹ : ℝ) : ℂ) =
      ((2 : ℝ)⁻¹ : ℝ) • (1 - Matrix.single x x (1 : ℂ)) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply, Complex.real_smul]
    split_ifs <;> ring
  rw [hsub, ← Matrix.sum_single_one]
  have herase : (∑ a : Cslib.BitString 1, Matrix.single a a (1 : ℂ)) -
      Matrix.single x x (1 : ℂ) =
      ∑ a ∈ Finset.univ.erase x, Matrix.single a a (1 : ℂ) :=
    (eq_sub_of_add_eq (Finset.sum_erase_add _ _ (Finset.mem_univ x))).symm
  rw [herase]
  exact (Matrix.posSemidef_sum _ fun a _ => by
    simpa only [M, POVM.basis_effect] using M.posSemidef a).smul (by norm_num)

/-- Non-trivial 1-qubit (`c = 1 / 2`, `-log₂ c = 1 > 0`) witness exercising
`POVM.isDensityMatrix_postMeasurementState`, `POVM.postMeasurementState_apply`,
`entropicUncertainty_general_povm_pure`, `entropicUncertainty_general_povm`, and
`entropicUncertainty_povm_postMeasurement`. -/
theorem witness_povm_postMeasurement_and_general_bounds :
    let M : POVM (Cslib.BitString 1) (Cslib.BitString 1) := POVM.basis
    let N := POVM.basis.comap (hadamardN 1) (hadamardN_mem_unitaryGroup 1)
    let z0 : Cslib.BitString 1 := fun _ => false
    let z1 : Cslib.BitString 1 := fun _ => true
    let hdm := isDensityMatrix_pureState (norm_ket z0)
    IsDensityMatrix (M.postMeasurementState (pureState (ket z0))) ∧
      M.postMeasurementState (pureState (ket z0)) (z0, z0) (z0, z1) = 0 ∧
      ((1 : ℝ) ≤
        Cslib.Probability.PMF.entropy (M.measureDensity (pureState (ket z0)) hdm) +
          Cslib.Probability.PMF.entropy (N.measureDensity (pureState (ket z0)) hdm)) ∧
      (∃ (ρ : Matrix (Cslib.BitString 1) (Cslib.BitString 1) ℂ) (hρ : IsDensityMatrix ρ),
        ((1 : ℝ) ≤
          Cslib.Probability.PMF.entropy (M.measureDensity ρ hρ) +
            Cslib.Probability.PMF.entropy (N.measureDensity ρ hρ)) ∧
        ((1 : ℝ) + vonNeumannEntropy ρ ≤
          vonNeumannEntropy (M.postMeasurementState ρ) +
            Cslib.Probability.PMF.entropy (N.measureDensity ρ hρ))) := by
  intro M N z0 z1 hdm
  have hc := qubit_basis_hadamardN_overlap_le
  have hlog : -Real.logb 2 (2 : ℝ)⁻¹ = (1 : ℝ) := by
    rw [Real.logb_inv, neg_neg, Real.logb_self_eq_one (by norm_num)]
  have hpure := entropicUncertainty_general_povm_pure M N (norm_ket z0) hc
  rw [hlog] at hpure
  let ρ₁ : Matrix (Cslib.BitString 1) (Cslib.BitString 1) ℂ :=
    ((Fintype.card (Cslib.BitString 1) : ℝ)⁻¹ : ℂ) • 1
  obtain ⟨hρ₁, _⟩ := entropicUncertainty_hadamardN_tight_maximallyMixed 1
  have hmix := entropicUncertainty_general_povm M N hρ₁ hc
  rw [hlog] at hmix
  have hpm := entropicUncertainty_povm_postMeasurement M N hρ₁ (c := fun _ => (2 : ℝ)⁻¹) hc
  have hsum : ∑ x : Cslib.BitString 1,
      M.densityProb ρ₁ x * (2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← Finset.sum_mul, M.sum_densityProb, hρ₁.trace_eq_one, Complex.one_re, one_mul]
  rw [hsum, hlog] at hpm
  have hne : z0 ≠ z1 := fun h => Bool.false_ne_true (congrFun h ⟨0, by decide⟩)
  exact ⟨M.isDensityMatrix_postMeasurementState hdm,
    by rw [M.postMeasurementState_apply, ite_eq_right hne],
    hpure, ρ₁, hρ₁, hmix, hpm⟩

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
