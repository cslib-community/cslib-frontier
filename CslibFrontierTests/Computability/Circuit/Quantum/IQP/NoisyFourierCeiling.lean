/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Quantum.IQP.NoisyFourierCeiling
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum

/-!
# Tests for Noisy Fourier Ceilings and Walsh–Fourier Damping for IQP Circuits

Concrete witnesses exercising:
1. Exact ideal vs depolarized readout probabilities and Walsh–Fourier damping on the 1-qubit
   identity circuit (`ideal = (1, 0)` vs `noisy (γ = 1/2) = (3/4, 1/4)`, Fourier mode `S = {0}`
   damped by `1 - γ = 1 / 2`);
2. `noisyIQP_lowDegree_pmf_dist_le` and `noisyIQP_lowDegree_pmf_closeTo` on the 1-qubit empty
   circuit (`B = 2 ≤ 4`, `γ = 1 / 2`, `ε = 1 / 2`, `k = 2`).
-/

namespace CslibFrontierTests.Computability.Circuit.Quantum.IQP.NoisyFourierCeiling

open Cslib Cslib.Quantum Cslib.Quantum.IQP
open scoped Cslib.Probability.PMF

/-- On the 1-qubit empty circuit `C = []`, ideal output is deterministic `(1, 0)`, depolarized
readout at `γ = 1 / 2` damps the degree-`1` Fourier mode `{0}` by `1 - γ = 1 / 2`, and the
collision probability equals `1 = 2 * 2⁻¹ ^ 1` (`B = 2 ≤ 4`). -/
example :
    let C : Circuit 1 := []
    let z0 : BitString 1 := fun _ => false
    let z1 : BitString 1 := fun _ => true
    idealOutputProb C z0 = 1 ∧
      idealOutputProb C z1 = 0 ∧
      BitString.fourierCoeff (noisyReadoutProb C (1 / 2)) {0} =
        (1 / 2 : ℝ) * BitString.fourierCoeff (idealOutputProb C) {0} ∧
      ∑ x : BitString 1, idealOutputProb C x ^ 2 = 2 * (2 : ℝ)⁻¹ ^ 1 := by
  intro C z0 z1
  have hid (x : BitString 1) : idealOutputProb C x = if x = z0 then 1 else 0 := by
    simp only [idealOutputProb, C, Circuit.run, Circuit.eval_nil, measureProb, Finset.sum_singleton]
    change ‖(ket z0).ofLp x‖ ^ 2 = _
    rw [ket_apply]
    split_ifs <;> norm_num
  have h0 : idealOutputProb C z0 = 1 := by simp [hid]
  have h1 : idealOutputProb C z1 = 0 := by
    have hne : z1 ≠ z0 := fun h => by simpa [z0, z1] using congrFun h 0
    simp [hid, hne]
  have hf := noisyIQP_fourierCoeff_eq_damped C (1 / 2) {0}
  have hf' : BitString.fourierCoeff (noisyReadoutProb C (1 / 2)) {0} =
      (1 / 2 : ℝ) * BitString.fourierCoeff (idealOutputProb C) {0} := by
    rw [Finset.card_singleton, pow_one] at hf
    norm_num at hf
    exact hf
  have hsum : ∑ x : BitString 1, idealOutputProb C x ^ 2 = 2 * (2 : ℝ)⁻¹ ^ 1 := by
    have hEquiv : ∑ x : BitString 1, idealOutputProb C x ^ 2 =
        ∑ b : Bool, idealOutputProb C (fun _ => b) ^ 2 :=
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun x => by
        congr 2
        funext i
        rw [Fin.eq_zero i]
        rfl
    rw [hEquiv, Fintype.sum_bool, h1, h0]
    norm_num
  exact ⟨h0, h1, hf', hsum⟩

/-- Concrete `PMF` statistical-distance (`noisyIQP_lowDegree_pmf_dist_le`) and `CloseTo`
(`noisyIQP_lowDegree_pmf_closeTo`) instantiation on the 1-qubit empty circuit at `γ = 1 / 2`,
`B = 2 ≤ 4`, `ε = 1 / 2`, `k = 2`. -/
example :
    let C : Circuit 1 := []
    dist (noisyReadoutPMF C (1 / 2) (by norm_num) (by norm_num))
        (Cslib.Probability.PMF.projectToPMF
          (BitString.lowDegreePart 1 (noisyReadoutProb C (1 / 2)))) ≤
        (Real.sqrt 2 / 2) * (1 - 1 / 2 : ℝ) ^ 2 ∧
      Cslib.Probability.CloseTo
        (noisyReadoutPMF C (1 / 2) (by norm_num) (by norm_num))
        (Cslib.Probability.PMF.projectToPMF
          (BitString.lowDegreePart 2 (noisyReadoutProb C (1 / 2))))
        (ENNReal.ofReal (1 / 2)) := by
  intro C
  have hcoll : ∑ x : BitString 1, idealOutputProb C x ^ 2 ≤ 2 * (2 : ℝ)⁻¹ ^ 1 := by
    have hid (x : BitString 1) : idealOutputProb C x = if x = fun _ => false then 1 else 0 := by
      simp only [idealOutputProb, C, Circuit.run, Circuit.eval_nil, measureProb,
        Finset.sum_singleton]
      change ‖(ket (fun _ => false)).ofLp x‖ ^ 2 = _
      rw [ket_apply]
      split_ifs <;> norm_num
    have hEquiv : ∑ x : BitString 1, idealOutputProb C x ^ 2 =
        ∑ b : Bool, idealOutputProb C (fun _ => b) ^ 2 :=
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun x => by
        congr 2
        funext i
        rw [Fin.eq_zero i]
        rfl
    rw [hEquiv, Fintype.sum_bool, hid, hid]
    have hne : (fun _ : Fin 1 => true) ≠ fun _ => false := fun h => by
      simpa using congrFun h 0
    simp only [hne, ↓reduceIte]
    norm_num
  have hk : Real.log (1 / (1 / 2 : ℝ)) / (1 / 2 : ℝ) ≤ ((2 : ℕ) : ℝ) := by
    have hlog2 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
    have h12 : (1 : ℝ) / (1 / 2 : ℝ) = 2 := by norm_num
    rw [h12]
    push_cast
    linarith
  exact ⟨noisyIQP_lowDegree_pmf_dist_le C (γ := 1 / 2) (B := 2)
      (by norm_num) (by norm_num) hcoll 1,
    noisyIQP_lowDegree_pmf_closeTo C (γ := 1 / 2) (B := 2) (ε := 1 / 2) (k := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hcoll hk⟩

end CslibFrontierTests.Computability.Circuit.Quantum.IQP.NoisyFourierCeiling
