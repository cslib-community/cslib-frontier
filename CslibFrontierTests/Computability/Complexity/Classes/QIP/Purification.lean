/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.QIP.Purification
import CslibFrontierTests.Computability.Complexity.Classes.QIP.Basic
import Mathlib.Tactic.NormNum

/-!
# Non-degenerate tests for `QIP.Purification`

Exercises `stinespring_dilation`, `qipValue_channel_eq_unitary`, and
`qipValue_channel_eq_unitary_bounded` on:

* A genuinely non-unitary 2-Kraus CPTP channel (`dephasingChannel : CPTPChannel Bool Bool`,
  `krausCount = 2`), verifying its Stinespring unitary dilation decoheres the coherent state
  `|+⟩⟨+|` (reducing the off-diagonal entry from `1 / 2` to `0` while preserving diagonal `1 / 2`).
* The non-degenerate 2-qubit verifiers `hadamardCoinVerifier 3` (intermediate value `1 / 2`) and
  `swapVerifier 3` (interactive value `1`).
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.QIP.Purification

open Cslib Cslib.Quantum Matrix
open CslibFrontierTests.Computability.Complexity.Classes.QIP.Basic
open scoped Kronecker

/-- Non-unitary Stinespring dilation test on the 2-Kraus completely dephasing channel
(`K₀ = |0⟩⟨0|`, `K₁ = |1⟩⟨1|`): its dilated unitary maps `|+⟩⟨+|` (off-diagonal coherence
`1 / 2 ≠ 0`) to the maximally mixed state `(1 / 2) • I` (off-diagonal coherence `0`, diagonal
`1 / 2`). -/
example :
    let Φ : CPTPChannel Bool Bool :=
      { krausCount := 2
        kraus := fun k => Matrix.diagonal fun b => if b = (k.val == 1) then 1 else 0
        isTracePreserving := by
          ext a b
          simp only [Matrix.sum_apply, Fin.sum_univ_two, Matrix.mul_apply,
            Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.one_apply]
          cases a <;> cases b <;> simp }
    let plusState : EuclideanSpace ℂ Bool :=
      WithLp.equiv 2 (Bool → ℂ) |>.symm fun _ => ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
    Φ.krausCount = 2 ∧
    (pureState plusState) false true = (2 : ℂ)⁻¹ ∧
    ∃ U : unitaryGroup (Bool × Fin Φ.krausCount) ℂ,
      let ρ_out := partialTraceRight
        ((U : Matrix _ _ ℂ) *
          (pureState plusState ⊗ₖ pureState (ket (⟨0, Φ.krausCount_pos⟩ :
            Fin Φ.krausCount))) *
          (U : Matrix _ _ ℂ)ᴴ)
      ρ_out = Φ.apply (pureState plusState) ∧
      ρ_out false true = 0 ∧
      ρ_out false false = (2 : ℂ)⁻¹ ∧
      ρ_out true true = (2 : ℂ)⁻¹ := by
  intro Φ plusState
  have hs : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
    have hr : ((Real.sqrt 2 : ℝ)⁻¹ : ℝ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℝ) = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    have hc := congrArg (fun x : ℝ => (x : ℂ)) hr
    simpa only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat] using hc
  have hplus : ∀ a b : Bool, (pureState plusState) a b = (2 : ℂ)⁻¹ := by
    intro a b
    simp only [pureState_apply, plusState, WithLp.equiv_symm_apply, Complex.star_def, map_inv₀,
      Complex.conj_ofReal, hs]
  obtain ⟨U, hU⟩ := stinespring_dilation Φ
  refine ⟨rfl, hplus false true, U, hU (pureState plusState), ?_, ?_, ?_⟩
  · rw [hU (pureState plusState)]
    simp [CPTPChannel.apply, Φ, Matrix.sum_apply, Fin.sum_univ_two, Matrix.mul_apply]
  · rw [hU (pureState plusState)]
    simp only [CPTPChannel.apply, Φ, Matrix.sum_apply, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.diagonal_apply, Fintype.sum_bool]
    simpa using hplus false false
  · rw [hU (pureState plusState)]
    simp only [CPTPChannel.apply, Φ, Matrix.sum_apply, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.diagonal_apply, Fintype.sum_bool]
    simpa using hplus true true

/-- On the non-degenerate 2-qubit `hadamardCoinVerifier 3` (intermediate optimal value `1 / 2`)
and interactive `swapVerifier 3` (optimal value `1`), general CPTP-channel value and
bounded-workspace unitary value agree with the unbounded unitary value. -/
example :
    qipChannelValue (hadamardCoinVerifier 3) = 1 / 2 ∧
    qipUnitaryValueBounded (hadamardCoinVerifier 3)
      (boundedProverDim (hadamardCoinVerifier 3)) = 1 / 2 ∧
    qipChannelValue (swapVerifier 3) = 1 ∧
    qipUnitaryValueBounded (swapVerifier 3) (boundedProverDim (swapVerifier 3)) = 1 := by
  have hH := qipUnitaryValue_hadamardCoinVerifier 3
  have hS := qipUnitaryValue_swapVerifier (m := 3) (by decide)
  refine ⟨by rw [qipValue_channel_eq_unitary, hH], ?_,
    by rw [qipValue_channel_eq_unitary, hS], ?_⟩
  · rw [← qipValue_channel_eq_unitary_bounded, qipValue_channel_eq_unitary, hH]
  · rw [← qipValue_channel_eq_unitary_bounded, qipValue_channel_eq_unitary, hS]

end CslibFrontierTests.Computability.Complexity.Classes.QIP.Purification
