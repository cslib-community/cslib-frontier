/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Crypto.Computational.AuxiliaryInput
import CslibFrontier.Crypto.Game.Quantum
import CslibFrontier.Crypto.Protocols.Quantum.Concrete

/-!
# Checked Boundary Witnesses for Auxiliary-Input Bounds and Sub-`2n`-Bit QOTP

This regression module checks ordinary imports and exports no test fixtures:

* Non-trivial finite witness for `one_sub_le_succProbability_of_closeTo` and
  `advantage_aiPrgBruteDist_ge` on a length-stretching `AuxInputFamily` (`zeroHeadFamily`),
  alongside the constant-TV-gap consequence `IsAIOWF.aiDistInverterJoint_not_closeTo_const`.
* Classical-vs-quantum separation on `1`-qubit `X`-only QOTP (`pauliXOnlyAvg`): bit-flip averaging
  hides computational-basis states (`|0⟩`, `|1⟩`) completely (`0` distinguishing advantage under
  every two-outcome POVM), whereas `|+⟩` vs `|-⟩` achieves exact advantage `1`
  (`advantage_pauliXOnlyAvg_hadamardBitPOVM`).
-/

-- This regression module checks ordinary imports and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteQuantumAuxInput

open Cslib Cslib.BitString Cslib.Crypto Cslib.Crypto.Protocols.Quantum Cslib.Quantum
open Cslib.Probability Matrix Turing.MultiTapeTM
open scoped ComplexOrder ENNReal NNReal

/-! ### 1. Auxiliary-input finite witnesses -/

/-- Minimal polynomial-time stretching family `x ↦ false :: x` (`|x| ↦ |x| + 1`). -/
private def zeroHeadFamily : AuxInputFamily where
  inputLen n := n + 1
  outputLen n := n + 2
  eval _ v := false :: v
  polyTime_inputLen := by fun_prop
  polyTime_outputLen := by fun_prop
  polyTime_eval := ComputableInPolyTime.bitsCons (ComputableInPolyTime.const false)
    (ComputableInPolyTime.snd encBits encBits)
  length_eq _ _ hx := by simp [hx]

/-- The trivial empty-string inverter has zero inversion success on `zeroHeadFamily` at `z = []`,
hence cannot achieve joint TV distance `1 / 2`. -/
private theorem test_zeroHeadFamily_tv_gap :
    ¬ CloseTo (aiDistInverterJoint zeroHeadFamily (fun _ _ => pure []) [])
        (aiTrueJoint zeroHeadFamily []) ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
  intro hclose
  have hsub := one_sub_le_succProbability_of_closeTo zeroHeadFamily (fun _ _ => pure []) [] hclose
  have hzero : ProbComp.eval (aiInversionGame zeroHeadFamily (fun _ _ => pure []) []) true = 0 := by
    simp [aiInversionGame, zeroHeadFamily]
  rw [Game.coe_succProbability, hzero, ENNReal.toReal_zero] at hsub
  norm_num at hsub

/-- Unbounded brute-force distinguishing gives advantage at least `1 / 2` on `zeroHeadFamily` at
`z = []`. -/
example :
    (1 / 2 : ℝ) ≤
      Game.advantage
        (ProbComp.eval (aiPrgRealGame zeroHeadFamily (aiPrgBruteDist zeroHeadFamily) []))
        (ProbComp.eval (aiPrgIdealGame zeroHeadFamily (aiPrgBruteDist zeroHeadFamily) [])) := by
  have hge := advantage_aiPrgBruteDist_ge zeroHeadFamily []
  change (1 : ℝ) - (2 : ℝ) ^ (0 + 1) / 2 ^ (0 + 2) ≤ _ at hge
  linarith

/-! ### 2. Classical vs. quantum separation on `1`-qubit `X`-only encryption -/

/-- On `1` qubit (`α := Unit`), bit-flip averaging maps every computational-basis state `|b⟩⟨b|`
to the maximally mixed qubit state `1 / 2 • 1`. -/
private theorem pauliXOnlyAvg_ket_unit (b : Unit → Bool) :
    pauliXOnlyAvg (pureState (ket b)) = (2 : ℂ)⁻¹ • (1 : OneTimePad.Op Unit) := by
  ext y z
  have hsum : (∑ a : Unit → Bool,
      (pauliXPow a * pureState (ket b) * (pauliXPow a)ᴴ) y z) =
      if y = z then 1 else 0 := by
    have heq (a : Unit → Bool) :
        (pauliXPow a * pureState (ket b) * (pauliXPow a)ᴴ) y z =
          if z + a = b ∧ y + a = b then (1 : ℂ) else 0 := by
      rw [show pauliXPow a = pauliString a 0 by
            rw [pauliString, pauliZPow_zero, Matrix.mul_one],
          pauliString_mul_mul_conjTranspose_apply]
      simp [signVal, pureState_apply, ket_apply]
      by_cases hy : y + a = b <;> by_cases hz : z + a = b <;> simp [hy, hz]
    simp_rw [heq]
    by_cases hyz : y = z
    · subst hyz
      rw [ite_eq_left rfl, Finset.sum_eq_single (y + b)
        (fun a _ ha => ite_eq_right (fun h => ha (by simpa [add_assoc] using congrArg (y + ·) h.1)))
        (by simp)]
      simp
    · rw [ite_eq_right hyz]
      refine Finset.sum_eq_zero fun a _ => ite_eq_right fun h => hyz ?_
      exact calc y = (y + a) + a := by simp
        _ = (z + a) + a := by rw [h.1, h.2]
        _ = z := by simp
  rw [pauliXOnlyAvg, Matrix.smul_apply, Matrix.sum_apply]
  change (↑(Fintype.card (Unit → Bool)))⁻¹ *
      (∑ a : Unit → Bool, (pauliXPow a * pureState (ket b) * (pauliXPow a)ᴴ) y z) =
    ((2 : ℂ)⁻¹ • (1 : OneTimePad.Op Unit)) y z
  rw [hsum, Matrix.smul_apply, Matrix.one_apply]
  simp [Fintype.card_bool]

/-- Consequently, `1`-qubit `X`-only encryption reveals zero information about computational-basis
plaintexts under any two-outcome POVM, even though `advantage_pauliXOnlyAvg_hadamardBitPOVM`
achieves advantage `1` on `|+⟩` vs `|-⟩`. -/
example (M : POVM Bool (Unit → Bool)) (b₁ b₂ : Unit → Bool) :
    (Game.advantage
      (M.measureDensity (pauliXOnlyAvg (pureState (ket b₁)))
        (isDensityMatrix_pauliXOnlyAvg (isDensityMatrix_pureState (norm_ket b₁))))
      (M.measureDensity (pauliXOnlyAvg (pureState (ket b₂)))
        (isDensityMatrix_pauliXOnlyAvg (isDensityMatrix_pureState (norm_ket b₂)))) : ℝ) = 0 := by
  have hle := Game.advantage_measureDensity_le_traceDistance M
    (isDensityMatrix_pauliXOnlyAvg (isDensityMatrix_pureState (norm_ket b₁)))
    (isDensityMatrix_pauliXOnlyAvg (isDensityMatrix_pureState (norm_ket b₂)))
  have htd : traceDistance (pauliXOnlyAvg (pureState (ket b₁)))
      (pauliXOnlyAvg (pureState (ket b₂))) = 0 := by
    rw [pauliXOnlyAvg_ket_unit b₁, pauliXOnlyAvg_ket_unit b₂,
      (traceDistance_eq_zero_iff _ _).mpr rfl]
  exact le_antisymm (hle.trans_eq htd) (NNReal.coe_nonneg _)

end CslibFrontierTests.Crypto.ConcreteQuantumAuxInput
