/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

import CslibFrontier.Crypto.Computational.AuxiliaryInput.Concrete
import CslibFrontier.Crypto.Protocols.Quantum.Concrete

/-!
# Checked Tests for Auxiliary-Input and Quantum Concrete Security

Exercises `CslibFrontier.Crypto.Computational.AuxiliaryInput.Concrete` and
`CslibFrontier.Crypto.Protocols.Quantum.Concrete` on non-vacuous finite witnesses:

* A polynomial-time length-stretching `AuxInputFamily` leaking a `false` head bit
  (`zeroHeadFamily`), refuting PRG indistinguishability via both `aiPrgHeadFalseDist`
  (`advantage = 1 / 2`) and bounded brute-force enumeration (`aiPrgBruteDist`), plus a concrete
  TV lower bound against a zero-success inverter
  (`not_closeTo_aiDistInverterJoint_of_succProbability_lt`).
* Contrast on `1`-qubit states `|+⟩` vs `|-⟩`: `qotp_indistinguishableWithin` gives exact `0`
  advantage under `2`-bit QOTP, while `advantage_pauliXOnlyAvg_hadamardBitPOVM` gives exact `1`
  advantage under `1`-bit `X`-only QOTP, alongside a `2 < 4^1` key-support PQC refutation
  (`not_pqc_indistinguishableWithin_of_card_lt`).
-/

namespace Cslib.Tests.ConcreteQuantumAuxInput

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.Quantum Cslib.Quantum Cslib.Probability Matrix
open Turing.MultiTapeTM
open scoped ComplexOrder ENNReal NNReal

/-! ### 1. Auxiliary-input concrete attacks and TV bounds -/

/-- Minimal polynomial-time stretching family `x ↦ false :: x` (`k + 1 ↦ k + 2`). -/
def zeroHeadFamily : AuxInputFamily where
  inputLen := fun k => k + 1
  outputLen := fun k => k + 2
  eval := fun _ x => false :: x
  polyTime_inputLen := by fun_prop
  polyTime_outputLen := by fun_prop
  polyTime_eval := by fun_prop
  length_eq := fun _ x hx => by simp [hx]

/-- `aiPrgHeadFalseDist` achieves exact distinguishing advantage `1 / 2` on `zeroHeadFamily`,
refuting PRG `Game.IndistinguishableWithin` against `IsPPTOn` distinguishers at error `1 / 4`. -/
theorem test_zeroHeadFamily_headFalse_break :
    ¬ Game.IndistinguishableWithin
        (aiPrgRealExp zeroHeadFamily (fun _ => []))
        (aiPrgIdealExp zeroHeadFamily (fun _ => []))
        (fun _ (_ : Unit) A => IsPPTOn (encProd encBits encBits) encBool (fun p => A p.1 p.2))
        (fun _ _ => (1 / 4 : ℝ≥0)) := by
  refine not_aiPrg_indistinguishableWithin_of_headFalse zeroHeadFamily (fun _ => [])
    (n := 0) (r := ()) aiPrgHeadFalseDist_isPPTOn (by simp [zeroHeadFamily])
    (fun _ _ => rfl) (by norm_num)

/-- Bounded Ladner enumeration (`Ncap _ = 4 ≥ 2^(1+1)`) breaks `zeroHeadFamily` at `z = []` with
advantage at least `1 / 2`. -/
theorem test_zeroHeadFamily_brute_break :
    ¬ Game.IndistinguishableWithin
        (aiPrgRealExp zeroHeadFamily (fun _ => []))
        (aiPrgIdealExp zeroHeadFamily (fun _ => []))
        (fun _ (_ : Unit) A => IsPPTOn (encProd encBits encBits) encBool (fun p => A p.1 p.2))
        (fun _ _ => (1 / 4 : ℝ≥0)) := by
  refine not_aiPrg_indistinguishableWithin_of_bruteForce zeroHeadFamily (fun _ => [])
    (fun _ => 4) (n := 0) (r := ()) ?_ (by simp [zeroHeadFamily]) (by norm_num [zeroHeadFamily])
  exact aiPrgBruteDist_isPPTOn zeroHeadFamily (fun _ => 4) (by fun_prop)

/-- The trivial length-mismatching inverter `fun _ _ => pure []` has zero inversion success on
`zeroHeadFamily` at `z = []`, hence cannot achieve joint TV distance `1 / 2`. -/
theorem test_zeroHeadFamily_tv_gap :
    ¬ CloseTo (aiDistInverterJoint zeroHeadFamily (fun _ _ => pure []) [])
        (aiTrueJoint zeroHeadFamily []) (ENNReal.ofReal (1 / 2)) := by
  refine not_closeTo_aiDistInverterJoint_of_succProbability_lt zeroHeadFamily
    (fun _ _ => pure []) [] (by norm_num) ?_
  have hzero : ProbComp.eval (aiInversionGame zeroHeadFamily (fun _ _ => pure []) []) true = 0 := by
    simp [aiInversionGame, zeroHeadFamily]
  rw [Game.coe_succProbability, hzero, ENNReal.toReal_zero]
  norm_num

/-! ### 2. Quantum concrete privacy vs. `X`-only and `< 4^n`-key breaks -/

/-- `2`-bit QOTP hides `|+⟩` and `|-⟩` on one qubit with zero distinguishing advantage against
arbitrary two-outcome POVM distinguishers. -/
theorem test_qotp_oneQubit_zero_advantage :
    Game.IndistinguishableWithin
      (povmGame (fun _ => OneTimePad.averageCiphertext (pureState (plusAllVec Unit)))
        fun _ =>
          isDensityMatrix_averageCiphertext (isDensityMatrix_pureState (norm_plusAllVec Unit)))
      (povmGame (fun _ =>
          OneTimePad.averageCiphertext
            (pureState (minusAtVec () : EuclideanSpace ℂ (Unit → Bool))))
        fun _ => isDensityMatrix_averageCiphertext (isDensityMatrix_pureState (norm_minusAtVec ())))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  qotp_indistinguishableWithin _ _
    (fun _ => isDensityMatrix_pureState (norm_plusAllVec Unit))
    (fun _ => isDensityMatrix_pureState (norm_minusAtVec ()))
    _

/-- `1`-bit bit-flip-only QOTP (`pauliXOnlyAvg`) leaves `|+⟩` vs `|-⟩` distinguishable with exact
advantage `1` under `hadamardBitPOVM ()`. -/
theorem test_pauliXOnlyAvg_advantage_one :
    ¬ Game.IndistinguishableWithin
        (povmGame (fun _ => pauliXOnlyAvg (pureState (plusAllVec Unit)))
          fun _ => isDensityMatrix_pauliXOnlyAvg (isDensityMatrix_pureState (norm_plusAllVec Unit)))
        (povmGame (fun _ =>
            pauliXOnlyAvg (pureState (minusAtVec () : EuclideanSpace ℂ (Unit → Bool))))
          fun _ =>
            isDensityMatrix_pauliXOnlyAvg (isDensityMatrix_pureState (norm_minusAtVec ())))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_pauliXOnlyAvg_indistinguishableWithin (α := Unit) (Resource := Unit) () (n := 0) (r := ())
    trivial (by norm_num)

/-- Any `1`-qubit ancilla-assisted channel using only `2 < 4^1` keys fails `0`-error POVM
indistinguishability across `unentangledPureStates Unit`. -/
theorem test_two_key_pqc_refutation
    (U : Fin 2 → unitaryGroup ((Unit → Bool) × Unit) ℂ) :
    ¬ ∀ (ψ₁ : EuclideanSpace ℂ (Unit → Bool)) (h₁ : ψ₁ ∈ unentangledPureStates Unit),
      Game.IndistinguishableWithin
        (povmGame (fun _ =>
            encryptAvg (PMF.uniformOfFintype (Fin 2)) U (1 : Matrix Unit Unit ℂ)
              (pureState ψ₁))
          fun _ => isDensityMatrix_encryptAvg U ⟨PosSemidef.one, by simp⟩
            (isDensityMatrix_pureState (norm_eq_one_of_mem_unentangledPureStates h₁)))
        (povmGame (fun _ =>
            encryptAvg (PMF.uniformOfFintype (Fin 2)) U (1 : Matrix Unit Unit ℂ)
              (pureState (plusAllVec Unit)))
          fun _ => isDensityMatrix_encryptAvg U ⟨PosSemidef.one, by simp⟩
            (isDensityMatrix_pureState (norm_plusAllVec Unit)))
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  not_pqc_indistinguishableWithin_of_card_lt (α := Unit) (K := Fin 2) (κ := Unit) (Resource := Unit)
    ⟨PosSemidef.one, by simp⟩ (s := Finset.univ) (fun _ _ => by simp) (by simp)
    (norm_plusAllVec Unit) (n := 0) (r := ()) rfl (fun _ _ _ => trivial)

end Cslib.Tests.ConcreteQuantumAuxInput
