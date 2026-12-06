/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.ThresholdRSA.Concrete
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Concrete tests for ThresholdRSA

Finite non-trivial `(ZMod 77)ˣ` witness tests (`m = 15`, `e = 7`, `d = 13`, `n = 2`, `t = 1`)
exercising Shoup (`rsaX3 = 3`, `3 ^ (4 * 15) = 1` with `3 ^ 15 ≠ 1`) and single-`Δ` (`rsaX = 16`,
`16 ^ 15 = 1`) `t`-coalition `0`-error privacy, direct `= 1` threshold-exceedance breaks on
`shoupPartialSigPrivacyGame` and `singleDeltaSharePrivacyGame`, `0`-error Shoup reconstruction
correctness, `(t + 1)` root forgery, and corrupted-share failure (`err = 2`) from
`CslibFrontier.Crypto.Protocols.ThresholdRSA.Concrete`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteThresholdRsa

open Cslib.Crypto
open Cslib.Crypto.Protocols.ThresholdRSA
open scoped NNReal

private abbrev rsaX : (ZMod 77)ˣ := ZMod.unitOfCoprime 16 (by decide)

private abbrev rsaX3 : (ZMod 77)ˣ := ZMod.unitOfCoprime 3 (by decide)

private abbrev rsaErr : (ZMod 77)ˣ := ZMod.unitOfCoprime 2 (by decide)

private theorem rsaX_pow_15 : rsaX ^ 15 = 1 := by
  decide

private theorem rsaX3_pow_15_ne_one : rsaX3 ^ 15 ≠ 1 := by
  decide

private theorem rsaX3_pow_60 : rsaX3 ^ (4 * 15) = 1 := by
  decide

private theorem rsa_shoupPartialSigPrivacy :
    rsaX3 ^ 15 ≠ 1 ∧
    Game.IndistinguishableWithin
      (shoupPartialSigPrivacyGame (m := fun _ => 15) (n := fun _ => 2) (t := fun _ => 1)
        (fun _ => (ZMod.unitOfCoprime 3 (by decide) : (ZMod 77)ˣ))
        (fun _ => ({0} : Finset (Fin 2))) (fun _ => 13))
      (shoupPartialSigPrivacyGame (m := fun _ => 15) (n := fun _ => 2) (t := fun _ => 1)
        (fun _ => (ZMod.unitOfCoprime 3 (by decide) : (ZMod 77)ˣ))
        (fun _ => ({0} : Finset (Fin 2))) (fun _ => 1))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  ⟨rsaX3_pow_15_ne_one, shoupPartialSigPrivacy_indistinguishableWithin
    (fun _ => rsaX3) (fun _ => {0}) (fun _ => 13) (fun _ => 1)
    (fun _ => le_rfl) (fun _ => rsaX3_pow_60) (fun _ => by decide)
    (fun _ j _ => by fin_cases j <;> decide) _⟩

private theorem rsa_singleDeltaSharePrivacy :
    Game.IndistinguishableWithin
      (singleDeltaSharePrivacyGame (m := fun _ => 15) (n := fun _ => 2) (t := fun _ => 1)
        (fun _ => (ZMod.unitOfCoprime 16 (by decide) : (ZMod 77)ˣ))
        (fun _ => ({0} : Finset (Fin 2))) (fun _ => 13))
      (singleDeltaSharePrivacyGame (m := fun _ => 15) (n := fun _ => 2) (t := fun _ => 1)
        (fun _ => (ZMod.unitOfCoprime 16 (by decide) : (ZMod 77)ˣ))
        (fun _ => ({0} : Finset (Fin 2))) (fun _ => 1))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  singleDeltaSharePrivacy_indistinguishableWithin
    (fun _ => rsaX) (fun _ => {0}) (fun _ => 13) (fun _ => 1)
    (fun _ => rsaX_pow_15) (fun _ => by decide)
    (fun _ j _ => by fin_cases j <;> decide) _

private theorem rsa_shoupCoalitionSelectFail :
    Game.SuccWithin
      (shoupCoalitionSelectFailGame (N := fun _ => 77) (m := fun _ => 15) (t := fun _ => 1)
        (n := fun _ => 2) (e := fun _ => 7)
        (fun _ => PMF.pure (ZMod.unitOfCoprime 16 (by decide))) (fun _ => 13))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  shoupCoalitionSelectFail_succWithin
    (fun _ => PMF.pure rsaX) (fun _ => 13)
    (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) _

private theorem rsa_shoupPartialSigPrivacy_exceed_break :
    Game.advantage
        (shoupPartialSigPrivacyGame (m := fun _ => 15) (n := fun _ => 2) (t := fun _ => 1)
          (fun _ => rsaX3) (fun _ => ({0, 1} : Finset (Fin 2))) (fun _ => 13)
          (shoupExceedDistinguisher (m := fun _ => 15) (n := fun _ => 2)
            (fun _ => rsaX3) (fun _ => ({0, 1} : Finset (Fin 2))) (fun _ => 13)) 0)
        (shoupPartialSigPrivacyGame (m := fun _ => 15) (n := fun _ => 2) (t := fun _ => 1)
          (fun _ => rsaX3) (fun _ => ({0, 1} : Finset (Fin 2))) (fun _ => 1)
          (shoupExceedDistinguisher (m := fun _ => 15) (n := fun _ => 2)
            (fun _ => rsaX3) (fun _ => ({0, 1} : Finset (Fin 2))) (fun _ => 13)) 0) = 1 ∧
    ¬ Game.IndistinguishableWithin
        (shoupPartialSigPrivacyGame (m := fun _ => 15) (n := fun _ => 2) (t := fun _ => 1)
          (fun _ => rsaX3) (fun _ => ({0, 1} : Finset (Fin 2))) (fun _ => 13))
        (shoupPartialSigPrivacyGame (m := fun _ => 15) (n := fun _ => 2) (t := fun _ => 1)
          (fun _ => rsaX3) (fun _ => ({0, 1} : Finset (Fin 2))) (fun _ => 1))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hadv := advantage_shoupPartialSigPrivacyGame_exceed_eq_one
    (m := fun _ => 15) (n := fun _ => 2) (t := fun _ => 1)
    (fun _ => rsaX3) (fun _ => ({0, 1} : Finset (Fin 2))) (fun _ => 13) (fun _ => 1)
    (k := 0) (by decide) rsaX3_pow_60 (by decide)
  refine ⟨hadv, fun h => ?_⟩
  have hle := NNReal.coe_le_coe.mpr
    (h 0 () (shoupExceedDistinguisher (m := fun _ => 15) (n := fun _ => 2)
      (fun _ => rsaX3) (fun _ => ({0, 1} : Finset (Fin 2))) (fun _ => 13)) trivial)
  rw [hadv] at hle
  push_cast at hle
  norm_num at hle

private theorem rsa_singleDeltaSharePrivacy_exceed_break :
    Game.advantage
        (singleDeltaSharePrivacyGame (m := fun _ => 15) (n := fun _ => 2) (t := fun _ => 1)
          (fun _ => rsaX) (fun _ => ({0, 1} : Finset (Fin 2))) (fun _ => 13)
          (singleDeltaExceedDistinguisher (m := fun _ => 15) (n := fun _ => 2)
            (fun _ => rsaX) (fun _ => ({0, 1} : Finset (Fin 2))) (fun _ => 13)) 0)
        (singleDeltaSharePrivacyGame (m := fun _ => 15) (n := fun _ => 2) (t := fun _ => 1)
          (fun _ => rsaX) (fun _ => ({0, 1} : Finset (Fin 2))) (fun _ => 1)
          (singleDeltaExceedDistinguisher (m := fun _ => 15) (n := fun _ => 2)
            (fun _ => rsaX) (fun _ => ({0, 1} : Finset (Fin 2))) (fun _ => 13)) 0) = 1 ∧
    ¬ Game.IndistinguishableWithin
        (singleDeltaSharePrivacyGame (m := fun _ => 15) (n := fun _ => 2) (t := fun _ => 1)
          (fun _ => rsaX) (fun _ => ({0, 1} : Finset (Fin 2))) (fun _ => 13))
        (singleDeltaSharePrivacyGame (m := fun _ => 15) (n := fun _ => 2) (t := fun _ => 1)
          (fun _ => rsaX) (fun _ => ({0, 1} : Finset (Fin 2))) (fun _ => 1))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hadv := advantage_singleDeltaSharePrivacyGame_exceed_eq_one
    (m := fun _ => 15) (n := fun _ => 2) (t := fun _ => 1)
    (fun _ => rsaX) (fun _ => ({0, 1} : Finset (Fin 2))) (fun _ => 13) (fun _ => 1)
    (k := 0) (by decide) rsaX_pow_15 (by decide)
  refine ⟨hadv, fun h => ?_⟩
  have hle := NNReal.coe_le_coe.mpr
    (h 0 () (singleDeltaExceedDistinguisher (m := fun _ => 15) (n := fun _ => 2)
      (fun _ => rsaX) (fun _ => ({0, 1} : Finset (Fin 2))) (fun _ => 13)) trivial)
  rw [hadv] at hle
  push_cast at hle
  norm_num at hle

private theorem rsa_shoupExceedRootForge_break :
    Game.succProbability
        (shoupExceedRootForgeGame (N := fun _ => 77) (m := fun _ => 15) (t := fun _ => 1)
          (n := fun _ => 2) (e := fun _ => 7)
          (fun _ => PMF.pure rsaX) (fun _ => ({0, 1} : Finset (Fin 2))) (fun _ => 13)
          (shoupThresholdForger (e := fun _ => 7) (fun _ => ({0, 1} : Finset (Fin 2)))) 0) = 1 ∧
    ¬ Game.SuccWithin
        (shoupExceedRootForgeGame (N := fun _ => 77) (m := fun _ => 15) (t := fun _ => 1)
          (n := fun _ => 2) (e := fun _ => 7)
          (fun _ => PMF.pure rsaX) (fun _ => ({0, 1} : Finset (Fin 2))) (fun _ => 13))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hprob := succProbability_shoupExceedRootForgeGame_eq_one
    (N := fun _ => 77) (m := fun _ => 15) (t := fun _ => 1) (n := fun _ => 2) (e := fun _ => 7)
    (xGen := fun _ => PMF.pure rsaX) (S := fun _ => {0, 1}) (dShare := fun _ => 13)
    (k := 0) (by decide) (by decide) (by decide) (by decide)
  refine ⟨hprob, fun h => ?_⟩
  have hle := NNReal.coe_le_coe.mpr
    (h 0 () (shoupThresholdForger (e := fun _ => 7) (fun _ => {0, 1})) trivial)
  rw [hprob] at hle
  push_cast at hle
  norm_num at hle

private theorem rsa_shoupCorruptShareFail_break :
    Game.succProbability
        (shoupCorruptShareFailGame (N := fun _ => 77) (m := fun _ => 15) (t := fun _ => 1)
          (n := fun _ => 2) (e := fun _ => 7)
          (fun _ => PMF.pure rsaX) (fun _ => ({0, 1} : Finset (Fin 2))) (fun _ => 13)
          (corruptShareAttacker (fun _ => 0) (fun _ => rsaErr)) 0) = 1 ∧
    ¬ Game.SuccWithin
        (shoupCorruptShareFailGame (N := fun _ => 77) (m := fun _ => 15) (t := fun _ => 1)
          (n := fun _ => 2) (e := fun _ => 7)
          (fun _ => PMF.pure rsaX) (fun _ => ({0, 1} : Finset (Fin 2))) (fun _ => 13))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hprob := succProbability_shoupCorruptShareFailGame_eq_one
    (N := fun _ => 77) (m := fun _ => 15) (t := fun _ => 1) (n := fun _ => 2) (e := fun _ => 7)
    (xGen := fun _ => PMF.pure rsaX) (S := fun _ => {0, 1}) (dShare := fun _ => 13)
    (fun _ => 0) (fun _ => rsaErr) (k := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨hprob, fun h => ?_⟩
  have hle := NNReal.coe_le_coe.mpr
    (h 0 () (corruptShareAttacker (fun _ => 0) (fun _ => rsaErr)) trivial)
  rw [hprob] at hle
  push_cast at hle
  norm_num at hle

end CslibFrontierTests.Crypto.ConcreteThresholdRsa
