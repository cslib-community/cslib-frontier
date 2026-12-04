/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

-- upstream: local-only (test driver)
module

public import CslibFrontier.Foundations.Quantum.DensityMatrix.Nayak
public import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Tests for Nayak's bound (`Cslib.Quantum`)

Witnesses and negative checks for `Cslib.Quantum.QuantumRandomAccessCode` and Nayak's theorem
and bound ([Watrous][Watrous2018], Section 5.3.3, Theorem 5.53 and Corollary 5.55):

1. The identity `(n, n, 1)` QRAC encoding `x : Fin n → Bool` as `|x⟩⟨x|` achieves
   `coordSuccessProb x i = 1` and `avgCoordSuccessProb i = 1`, and instantiates Theorem 5.53
   (`sum_mutualInfo_measureDensity_le_holevoInformation`) under a non-uniform product prior.
2. The Ambainis–Nayak–Ta-Shma–Vazirani `(2, 1, cos²(π / 8))` QRAC on a single qubit achieves
   worst-case recovery `cos²(π / 8) > 1 / 2` on all four `2`-bit strings and instantiates both
   Theorem 5.53 (`sum_mutualInfo_measureDensity_le_logb_card`) and Corollary 5.55
   (`nayak_qubits_bound`).
3. Impossibility witness: no `(2, 1)` QRAC on one qubit can achieve exact recovery (`p = 1`).
-/

public section

namespace CslibFrontierTests.QuantumNayak

open Cslib.Quantum Matrix Finset
open scoped ComplexOrder
open Cslib.Probability.PMF (coin mutualInfo pi uniformOfFintype)

/-- Computational-basis projection onto the `i`-th coordinate bit of `Fin n → Bool`. -/
private noncomputable def coordPOVM (n : ℕ) (i : Fin n) : POVM Bool (Fin n → Bool) where
  effect b := Matrix.diagonal fun x => if x i = b then (1 : ℂ) else 0
  posSemidef b := Matrix.PosSemidef.diagonal fun x => by
    split_ifs <;> norm_num
  sum_effect := by
    ext x y
    rw [Matrix.sum_apply, Fintype.sum_bool, Matrix.diagonal_apply, Matrix.diagonal_apply,
      Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy
      cases x i <;> simp
    · simp [hxy]

/-- The identity `(n, n)` quantum random access code encoding `x` as `|x⟩⟨x|`. -/
noncomputable def identityQRAC (n : ℕ) : QuantumRandomAccessCode n (Fin n → Bool) where
  encode x := pureState (ket x)
  isDensityMatrix x := isDensityMatrix_pureState (norm_ket x)
  decode i := coordPOVM n i

theorem identityQRAC_coordSuccessProb (n : ℕ) (x : Fin n → Bool) (i : Fin n) :
    (identityQRAC n).coordSuccessProb x i = 1 := by
  simp only [QuantumRandomAccessCode.coordSuccessProb, identityQRAC, POVM.densityProb_pureState,
    POVM.prob, coordPOVM, dotProduct, mulVec, Matrix.diagonal_apply, ket_apply, Pi.star_apply,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single x (fun y _ hy => by simp [hy]) (by simp)]
  simp only [ite_true, star_one, one_mul, Finset.sum_ite_eq', Finset.mem_univ, Complex.one_re]

theorem identityQRAC_avgCoordSuccessProb_eq_one (n : ℕ) (i : Fin n) :
    (identityQRAC n).avgCoordSuccessProb i = 1 :=
  le_antisymm ((identityQRAC n).avgCoordSuccessProb_le_one i)
    ((identityQRAC n).le_avgCoordSuccessProb i fun x => (identityQRAC_coordSuccessProb n x i).ge)

/-- Theorem 5.53 instantiation on `identityQRAC` with a non-uniform product prior
(`coin (1 / 3)`). -/
theorem identityQRAC_biased_sum_mutualInfo_le_holevo (n : ℕ) :
    let q : Fin n → PMF Bool := fun _ => coin ⟨1 / 3, by norm_num, by norm_num⟩
    (∑ i : Fin n,
        mutualInfo ((pi q).bind fun x =>
          (((identityQRAC n).decode i).measureDensity ((identityQRAC n).encode x)
            ((identityQRAC n).isDensityMatrix x)).map (x i, ·))) ≤
      holevoInformation (pi q) (identityQRAC n).encode :=
  sum_mutualInfo_measureDensity_le_holevoInformation _ (identityQRAC n).isDensityMatrix
    (identityQRAC n).decode

/-- Real-amplitude qubit state `cos θ |0⟩ + sin θ |1⟩`. -/
private noncomputable def realQubit (θ : ℝ) : EuclideanSpace ℂ Bool :=
  (EuclideanSpace.equiv Bool ℂ).symm fun b => if b then (Real.sin θ : ℂ) else (Real.cos θ : ℂ)

private theorem realQubit_apply (θ : ℝ) (b : Bool) :
    (realQubit θ).ofLp b = if b then (Real.sin θ : ℂ) else (Real.cos θ : ℂ) :=
  rfl

private theorem norm_realQubit (θ : ℝ) : ‖realQubit θ‖ = 1 := by
  have hsq : ‖realQubit θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
    simp only [realQubit_apply, ite_true, Bool.false_eq_true, ite_false, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    linarith [Real.cos_sq_add_sin_sq θ]
  nlinarith [norm_nonneg (realQubit θ)]

private theorem prob_pureState_realQubit (M : POVM Bool Bool) (b : Bool) (θ α : ℝ)
    (heff : M.effect b = pureState (realQubit α)) :
    M.prob (realQubit θ) b = Real.cos (θ - α) ^ 2 := by
  rw [POVM.prob, heff]
  simp only [dotProduct, mulVec, Fintype.sum_bool, pureState_apply, realQubit_apply,
    ite_true, Bool.false_eq_true, ite_false, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
  have hre :
      ((Real.sin θ : ℂ) * ((Real.sin α : ℂ) * (Real.sin α : ℂ) * (Real.sin θ : ℂ) +
          (Real.sin α : ℂ) * (Real.cos α : ℂ) * (Real.cos θ : ℂ)) +
        (Real.cos θ : ℂ) * ((Real.cos α : ℂ) * (Real.sin α : ℂ) * (Real.sin θ : ℂ) +
          (Real.cos α : ℂ) * (Real.cos α : ℂ) * (Real.cos θ : ℂ))).re =
      (Real.cos θ * Real.cos α + Real.sin θ * Real.sin α) ^ 2 := by
    norm_cast
    ring
  rw [hre, Real.cos_sub]

/-- Single-qubit measurement in the Hadamard `{|+⟩, |-⟩}` basis. -/
private noncomputable def hadamardPOVM : POVM Bool Bool where
  effect b := pureState (realQubit (if b then -Real.pi / 4 else Real.pi / 4))
  posSemidef b := posSemidef_pureState _
  sum_effect := by
    ext i j
    rw [Matrix.sum_apply, Fintype.sum_bool, Matrix.one_apply]
    have hcos_neg : Real.cos (-Real.pi / 4) = Real.cos (Real.pi / 4) := by
      rw [neg_div, Real.cos_neg]
    have hsin_neg : Real.sin (-Real.pi / 4) = -Real.sin (Real.pi / 4) := by
      rw [neg_div, Real.sin_neg]
    have hsq : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
      rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hsq2 : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
      rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    fin_cases i <;> fin_cases j <;>
      simp only [pureState_apply, realQubit_apply, ite_true, Bool.false_eq_true,
        Bool.true_eq_false, ite_false, Complex.star_def, Complex.conj_ofReal, hcos_neg, hsin_neg]
    · norm_cast; linarith [hsq, hsq2]
    · norm_cast; ring
    · norm_cast; ring
    · norm_cast; linarith [hsq, hsq2]

private noncomputable def antvAngle (x : Fin 2 → Bool) : ℝ :=
  (if x 0 then Real.pi / 2 else 0) + (if x 0 == x 1 then Real.pi / 8 else -Real.pi / 8)

/-- The Ambainis–Nayak–Ta-Shma–Vazirani `(2, 1, cos²(π / 8))` single-qubit QRAC. -/
noncomputable def antvQRAC : QuantumRandomAccessCode 2 Bool where
  encode x := pureState (realQubit (antvAngle x))
  isDensityMatrix x := isDensityMatrix_pureState (norm_realQubit (antvAngle x))
  decode i := if i = 0 then POVM.basis else hadamardPOVM

private theorem antvQRAC_coordSuccessProb (x : Fin 2 → Bool) (i : Fin 2) :
    antvQRAC.coordSuccessProb x i = Real.cos (Real.pi / 8) ^ 2 := by
  have hsin_sub : Real.sin (Real.pi / 2 - Real.pi / 8) = Real.cos (Real.pi / 8) :=
    Real.sin_pi_div_two_sub _
  have hsin_add : Real.sin (Real.pi / 2 + Real.pi / 8) = Real.cos (Real.pi / 8) := by
    rw [Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]
    ring
  have hcos_7 : Real.cos (7 * Real.pi / 8) = -Real.cos (Real.pi / 8) := by
    rw [show 7 * Real.pi / 8 = Real.pi - Real.pi / 8 by ring, Real.cos_pi_sub]
  fin_cases i
  · change antvQRAC.coordSuccessProb x 0 = _
    have hd0 : antvQRAC.decode 0 = POVM.basis := rfl
    rw [QuantumRandomAccessCode.coordSuccessProb, hd0]
    change POVM.basis.densityProb (pureState (realQubit (antvAngle x))) (x 0) = _
    rw [POVM.densityProb_pureState, POVM.prob_basis, realQubit_apply]
    cases hx0 : x 0 <;> cases hx1 : x 1 <;>
      simp only [antvAngle, hx0, hx1, ite_true, ite_false, Bool.false_eq_true,
        Bool.true_eq_false, beq_iff_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · rw [zero_add]
    · rw [zero_add, neg_div, Real.cos_neg]
    · rw [show Real.pi / 2 + -Real.pi / 8 = Real.pi / 2 - Real.pi / 8 by ring, hsin_sub]
    · rw [hsin_add]
  · change antvQRAC.coordSuccessProb x 1 = _
    have hd1 : antvQRAC.decode 1 = hadamardPOVM := by
      change (if (1 : Fin 2) = 0 then POVM.basis else hadamardPOVM) = hadamardPOVM
      rw [ite_eq_right (fun h => absurd h (by decide))]
    rw [QuantumRandomAccessCode.coordSuccessProb, hd1]
    change hadamardPOVM.densityProb (pureState (realQubit (antvAngle x))) (x 1) = _
    rw [POVM.densityProb_pureState, prob_pureState_realQubit hadamardPOVM (x 1) (antvAngle x)
      (if x 1 then -Real.pi / 4 else Real.pi / 4) rfl]
    cases hx0 : x 0 <;> cases hx1 : x 1 <;>
      simp only [antvAngle, hx0, hx1, ite_true, ite_false, Bool.false_eq_true,
        Bool.true_eq_false, beq_iff_eq]
    · rw [show 0 + Real.pi / 8 - Real.pi / 4 = -(Real.pi / 8) by ring, Real.cos_neg]
    · rw [show 0 + -Real.pi / 8 - -Real.pi / 4 = Real.pi / 8 by ring]
    · rw [show Real.pi / 2 + -Real.pi / 8 - Real.pi / 4 = Real.pi / 8 by ring]
    · rw [show Real.pi / 2 + Real.pi / 8 - -Real.pi / 4 = 7 * Real.pi / 8 by ring,
        hcos_7, neg_sq]

/-- Theorem 5.53 instantiation on the ANTV single-qubit QRAC (`log₂ 2 = 1`). -/
theorem antvQRAC_sum_mutualInfo_le_one :
    let q : Fin 2 → PMF Bool := fun _ => uniformOfFintype Bool
    (∑ i : Fin 2,
        mutualInfo ((pi q).bind fun x =>
          (antvQRAC.decode i).measureDensity (antvQRAC.encode x) (antvQRAC.isDensityMatrix x) |>.map
            (x i, ·))) ≤ 1 := by
  have h := sum_mutualInfo_measureDensity_le_logb_card
    (fun _ : Fin 2 => uniformOfFintype Bool) antvQRAC.isDensityMatrix antvQRAC.decode
  simpa only [Fintype.card_bool, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two] using h

theorem antvQRAC_nayak_bound :
    (2 : ℝ) * (1 - Real.binEntropy (Real.cos (Real.pi / 8) ^ 2) / Real.log 2) ≤ 1 := by
  have hp12 : (1 : ℝ) / 2 ≤ Real.cos (Real.pi / 8) ^ 2 := by
    rw [Real.cos_pi_div_eight]
    have hsq : (√(2 + √2)) ^ 2 = 2 + √2 := Real.sq_sqrt (by positivity)
    nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  exact_mod_cast nayak_qubits_bound antvQRAC (m := 1) (by simp [Fintype.card_bool]) hp12
    fun i => antvQRAC.le_avgCoordSuccessProb i fun x => (antvQRAC_coordSuccessProb x i).ge

theorem no_exact_two_to_one_qrac :
    ¬ ∃ C : QuantumRandomAccessCode 2 Bool, ∀ x i, C.coordSuccessProb x i = 1 := by
  rintro ⟨C, hC⟩
  have hle : (2 : ℕ) ≤ 1 :=
    nayak_exact_qubits_bound C (m := 1) (by simp [Fintype.card_bool])
      (fun i => C.le_avgCoordSuccessProb i fun x => (hC x i).ge)
  omega

end CslibFrontierTests.QuantumNayak
