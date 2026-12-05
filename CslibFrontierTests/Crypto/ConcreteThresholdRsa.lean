/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.ThresholdRSA.Concrete
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Concrete tests for ThresholdRSA

Finite non-trivial `(ZMod 77)ˣ` witness tests (`m = 15`, `e = 7`, `d = 13`, `n = 2`, `t = 1`)
exercising Shoup and single-`Δ` `t`-coalition `0`-error privacy, `0`-error coalition-selection
soundness, exact `= 1` threshold-exceedance privacy/forgery breaks on `{0, 1}`, and corrupted-share
breaks (`err = 2`) from `CslibFrontier.Crypto.Protocols.ThresholdRSA.Concrete`.
-/

namespace CslibFrontierTests.Crypto.ConcreteThresholdRsa

open Cslib.Crypto
open Cslib.Crypto.Protocols.ThresholdRSA
open scoped NNReal

private abbrev rsaX : (ZMod 77)ˣ := ZMod.unitOfCoprime 16 (by decide)

private abbrev rsaErr : (ZMod 77)ˣ := ZMod.unitOfCoprime 2 (by decide)

private theorem rsaX_pow_15 : rsaX ^ 15 = 1 := by
  decide

private theorem rsaX_pow_60 : rsaX ^ (4 * 15) = 1 := by
  decide

public section

theorem rsa_shoupPartialSigPrivacy :
    Game.IndistinguishableWithin
      (shoupPartialSigPrivacyGame (m := fun _ => 15) (n := fun _ => 2) (t := fun _ => 1)
        (fun _ => (ZMod.unitOfCoprime 16 (by decide) : (ZMod 77)ˣ))
        (fun _ => ({0} : Finset (Fin 2))) (fun _ => 13))
      (shoupPartialSigPrivacyGame (m := fun _ => 15) (n := fun _ => 2) (t := fun _ => 1)
        (fun _ => (ZMod.unitOfCoprime 16 (by decide) : (ZMod 77)ˣ))
        (fun _ => ({0} : Finset (Fin 2))) (fun _ => 1))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  shoupPartialSigPrivacy_indistinguishableWithin
    (fun _ => rsaX) (fun _ => {0}) (fun _ => 13) (fun _ => 1)
    (fun _ => le_rfl) (fun _ => rsaX_pow_60) (fun _ => by decide)
    (fun _ j _ => by fin_cases j <;> decide) _

theorem rsa_singleDeltaSharePrivacy :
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

theorem rsa_shoupCoalitionSelectFail :
    Game.SuccWithin
      (shoupCoalitionSelectFailGame (N := fun _ => 77) (m := fun _ => 15) (t := fun _ => 1)
        (n := fun _ => 2) (e := fun _ => 7)
        (fun _ => PMF.pure (ZMod.unitOfCoprime 16 (by decide))) (fun _ => 13))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  shoupCoalitionSelectFail_succWithin (d := fun _ => 13)
    (fun _ => PMF.pure rsaX) (fun _ => 13)
    (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) _

theorem rsa_intSharePrivacy_exceed_break :
    ¬ Game.IndistinguishableWithin
        (intSharePrivacyGame (m := fun _ => 15) (n := fun _ => 2) (t := fun _ => 1)
          (fun _ => ({0, 1} : Finset (Fin 2))) (fun _ => 13))
        (intSharePrivacyGame (m := fun _ => 15) (n := fun _ => 2) (t := fun _ => 1)
          (fun _ => ({0, 1} : Finset (Fin 2))) (fun _ => 1))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_intSharePrivacy_indistinguishableWithin_of_exceed
    (fun _ => by decide) (fun _ => {0, 1}) (fun _ => 13) (fun _ => 1)
    ⟨0, (), by decide, by decide, by norm_num, trivial⟩

theorem rsa_shoupExceedRootForge_break :
    ¬ Game.SuccWithin
        (shoupExceedRootForgeGame (N := fun _ => 77) (m := fun _ => 15) (t := fun _ => 1)
          (n := fun _ => 2) (e := fun _ => 7)
          (fun _ => PMF.pure (ZMod.unitOfCoprime 16 (by decide)))
          (fun _ => ({0, 1} : Finset (Fin 2))) (fun _ => 13))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_shoupExceedRootForge_succWithin (d := fun _ => 13)
    ⟨0, (), by decide, by decide, by decide, by decide, by decide, by norm_num, trivial⟩

theorem rsa_shoupCorruptShareFail_break :
    ¬ Game.SuccWithin
        (shoupCorruptShareFailGame (N := fun _ => 77) (m := fun _ => 15) (t := fun _ => 1)
          (n := fun _ => 2) (e := fun _ => 7)
          (fun _ => PMF.pure (ZMod.unitOfCoprime 16 (by decide)))
          (fun _ => ({0, 1} : Finset (Fin 2))) (fun _ => 13))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_shoupCorruptShareFail_succWithin (d := fun _ => 13) (fun _ => 0) (fun _ => rsaErr)
    ⟨0, (), by decide, by decide, by decide, by decide, by decide, by decide, by norm_num, trivial⟩

end

end CslibFrontierTests.Crypto.ConcreteThresholdRsa
