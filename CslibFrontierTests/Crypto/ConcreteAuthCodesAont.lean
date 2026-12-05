/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Primitives.AuthCodes.Concrete
public import CslibFrontier.Crypto.Primitives.AllOrNothing.Concrete
public import Mathlib.Algebra.Field.ZMod

/-!
# Checked Tests for Concrete Authentication Codes and Linear AONT Security

Concrete field instantiations (`ZMod 3`, `ZMod 5`, `ZMod 7`) and non-vacuity refutations for
`CslibFrontier/Crypto/Primitives/AuthCodes/Concrete.lean` and
`CslibFrontier/Crypto/Primitives/AllOrNothing/Concrete.lean`:

* `affineAuthCodeMod5_impersonation_succWithin`,
  `affineAuthCodeMod5_substitution_succWithin`: exact `(5 : ℝ≥0)⁻¹` concrete `Game.SuccWithin`
  bounds on `affineAuthCode (ZMod 5)`.
* `affineAuthCodeMod5_impersonation_tight_refutation`,
  `affineAuthCodeMod5_substitution_tight_refutation`: tight `< (5 : ℝ≥0)⁻¹` refutations via
  `not_succWithin_impersonationGame_cartesian` and `not_succWithin_substitutionGame_cartesian`.
* `linearAuthCodeMod5_impersonation_break`,
  `linearAuthCodeMod5_substitution_break`: explicit `< 1` breaks (`prob = 1`) on the naive
  multiplicative code `tag a s := a * s`.
* `revVandermondeMod7_obs1_indistinguishableWithin`,
  `revVandermondeMod7_full_obs_refutation`: threshold separation (`|O| = 1 ≤ r` achieves `0`-error
  `Game.IndistinguishableWithin`, while full `3`-block observation achieves advantage `1`).
* `offDiagOnesMod7_s3_coord_indistinguishableWithin`,
  `offDiagOnesMod7_s2_coord_refutation`, `offDiagOnesMod3_s5_coord_refutation`: `0`-error
  coordinate secrecy for `offDiagOnes (ZMod 7) 3`, plus `recoverCoord` advantage `1 - |F|⁻¹`
  refutations whenever `(s : F) = 2` (`(ZMod 7, s = 2)` and `(ZMod 3, s = 5)`).
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteAuthCodesAont

open Cslib.Crypto Cslib.Crypto.Primitives.AuthCodes Cslib.Crypto.Primitives.AllOrNothing
open scoped NNReal

local instance instFactPrime3 : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance instFactPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance instFactPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Multiplicative one-parameter Cartesian code `tag a s := a * s` over `ZMod 5`, failing both
impersonation (`s = 0` always accepts) and substitution (`s ≠ 0` leaks the key `a = t / s`). -/
@[expose] def linearAuthCode5 : CartesianAuthCode (ZMod 5) (ZMod 5) (ZMod 5) where
  tag a s := a * s

/-- Three pairwise distinct evaluation points in `ZMod 7` for the `(k = 2, r = 1)`
`revVandermonde` game tests. -/
@[expose] def evalPts3Mod7 : Fin 3 → ZMod 7 := ![0, 1, 2]

/-- Single observed output coordinate `{0}` for the `(k = 2, r = 1)` `revVandermonde` secrecy
theorem. -/
@[expose] def obsSingle3 : Finset (Fin 3) := {0}

/-- Instantiated impersonation bound `(5 : ℝ≥0)⁻¹` for `affineAuthCode (ZMod 5)`. -/
theorem affineAuthCodeMod5_impersonation_succWithin :
    Game.SuccWithin (impersonationGame fun _ => (affineAuthCode (ZMod 5)).toAuthCode)
      (fun _ (_ : Unit) _ => True) (fun _ _ => (5 : ℝ≥0)⁻¹) := by
  simpa only [ZMod.card, Nat.cast_ofNat] using
    succWithin_impersonationGame_affineAuthCode (fun _ => ZMod 5)
      (fun _ (_ : Unit) _ => True)

/-- Instantiated adaptive substitution bound `(5 : ℝ≥0)⁻¹` for `affineAuthCode (ZMod 5)` under an
arbitrary source distribution `msgDist`. -/
theorem affineAuthCodeMod5_substitution_succWithin (msgDist : ∀ _n : ℕ, PMF (ZMod 5)) :
    Game.SuccWithin (substitutionGame (fun _ => affineAuthCode (ZMod 5)) msgDist)
      (fun _ (_ : Unit) _ => True) (fun _ _ => (5 : ℝ≥0)⁻¹) := by
  simpa only [ZMod.card, Nat.cast_ofNat] using
    succWithin_substitutionGame_affineAuthCode (fun _ => ZMod 5) msgDist
      (fun _ (_ : Unit) _ => True)

/-- Tightness refutation: `affineAuthCode (ZMod 5)` fails impersonation at `6⁻¹ < 5⁻¹`. -/
theorem affineAuthCodeMod5_impersonation_tight_refutation :
    ¬ Game.SuccWithin (impersonationGame fun _ => (affineAuthCode (ZMod 5)).toAuthCode)
        (fun _ (_ : Unit) _ => True) (fun _ _ => (6 : ℝ≥0)⁻¹) := by
  refine not_succWithin_impersonationGame_cartesian
    (fun _ => affineAuthCode (ZMod 5)) (fun _ (_ : Unit) _ => True) (fun _ _ => (6 : ℝ≥0)⁻¹)
    (n := 0) (r₀ := ()) (fun _ => trivial) ?_
  rw [ZMod.card]
  norm_num

/-- Tightness refutation: `affineAuthCode (ZMod 5)` cannot achieve adaptive substitution error
`6⁻¹ < 5⁻¹` under any source distribution `msgDist`. -/
theorem affineAuthCodeMod5_substitution_tight_refutation (msgDist : ∀ _n : ℕ, PMF (ZMod 5)) :
    ¬ Game.SuccWithin (substitutionGame (fun _ => affineAuthCode (ZMod 5)) msgDist)
        (fun _ (_ : Unit) _ => True) (fun _ _ => (6 : ℝ≥0)⁻¹) := by
  refine not_succWithin_substitutionGame_cartesian
    (fun _ => affineAuthCode (ZMod 5)) msgDist (fun _ (_ : Unit) _ => True)
    (fun _ _ => (6 : ℝ≥0)⁻¹) (n := 0) (r₀ := ()) (by rw [ZMod.card]; norm_num)
    (fun _ => trivial) ?_
  rw [ZMod.card]
  norm_num

/-- Explicit impersonation break on `linearAuthCode5`: forging `(0, 0)` succeeds with
probability `1`, refuting `Game.SuccWithin` at error `(2 : ℝ≥0)⁻¹`. -/
theorem linearAuthCodeMod5_impersonation_break :
    ¬ Game.SuccWithin (impersonationGame fun _ => linearAuthCode5.toAuthCode)
        (fun _ (_ : Unit) _ => True) (fun _ _ => (2 : ℝ≥0)⁻¹) := by
  intro hsucc
  have hle : Game.succProbability (impersonationGame (fun _ => linearAuthCode5.toAuthCode)
      (fun _ => PMF.pure ((0 : ZMod 5), (0 : ZMod 5))) 0) ≤ (2 : ℝ≥0)⁻¹ :=
    hsucc 0 () _ trivial
  have h1 : Game.succProbability (impersonationGame (fun _ => linearAuthCode5.toAuthCode)
      (fun _ => PMF.pure ((0 : ZMod 5), (0 : ZMod 5))) 0) = 1 := by
    have hval : ∀ k : ZMod 5, linearAuthCode5.toAuthCode.valid k ((0 : ZMod 5), (0 : ZMod 5)) :=
      fun k => by rw [CartesianAuthCode.valid_iff]; simp only [linearAuthCode5, mul_zero]
    have htrue : (impersonationGame (fun _ => linearAuthCode5.toAuthCode)
        (fun _ => PMF.pure ((0 : ZMod 5), (0 : ZMod 5))) 0) true = 1 := by
      rw [impersonationGame, PMF.bind_comm]
      simp only [PMF.pure_bind, hval, decide_true, PMF.bind_const, PMF.pure_apply, ite_true]
    rw [Game.succProbability, htrue, ENNReal.toNNReal_one]
  rw [h1, ← NNReal.coe_le_coe] at hle
  norm_num at hle

/-- Explicit key-recovery substitution break on `linearAuthCode5` on source `s = 1`: observing
`(1, t)` reveals `a = t`, so forging `(2, 2 * t)` succeeds with probability `1 > 2⁻¹`. -/
theorem linearAuthCodeMod5_substitution_break :
    ¬ Game.SuccWithin (substitutionGame (fun _ => linearAuthCode5) (fun _ => PMF.pure (1 : ZMod 5)))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (2 : ℝ≥0)⁻¹) := by
  let adv : ∀ _n : ℕ, ZMod 5 × ZMod 5 → PMF (ZMod 5 × ZMod 5) :=
    fun _ p => PMF.pure (2, 2 * p.2)
  intro hsucc
  have hle : Game.succProbability
      (substitutionGame (fun _ => linearAuthCode5) (fun _ => PMF.pure (1 : ZMod 5)) adv 0) ≤
      (2 : ℝ≥0)⁻¹ := hsucc 0 () adv trivial
  have h1 : Game.succProbability
      (substitutionGame (fun _ => linearAuthCode5) (fun _ => PMF.pure (1 : ZMod 5)) adv 0) = 1 := by
    have hne : (2 : ZMod 5) ≠ 1 := by decide
    have htag : ∀ k : ZMod 5, linearAuthCode5.tag k 2 = 2 * linearAuthCode5.tag k 1 := fun k => by
      simp only [linearAuthCode5, mul_one, mul_comm]
    have htrue : (substitutionGame (fun _ => linearAuthCode5) (fun _ => PMF.pure (1 : ZMod 5))
        adv 0) true = 1 := by
      simp only [substitutionGame, adv, PMF.pure_bind, ← htag, eq_true hne, true_and, decide_true,
        PMF.bind_const, PMF.pure_apply, ite_true]
    rw [Game.succProbability, htrue, ENNReal.toNNReal_one]
  rw [h1, ← NNReal.coe_le_coe] at hle
  norm_num at hle

/-- Instantiated `0`-error threshold secrecy for `(k = 2, r = 1)` `revVandermonde evalPts3Mod7`
when observing `obsSingle3 = {0}`. -/
theorem revVandermondeMod7_obs1_indistinguishableWithin :
    Game.IndistinguishableWithin
      (aontObsGame (k := fun _ => 2) (r := fun _ => 1)
        (fun _ => revVandermonde evalPts3Mod7) (fun _ => obsSingle3) false)
      (aontObsGame (k := fun _ => 2) (r := fun _ => 1)
        (fun _ => revVandermonde evalPts3Mod7) (fun _ => obsSingle3) true)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) := by
  refine indistinguishableWithin_aontObsGame_revVandermonde (k := fun _ => 2) (r := fun _ => 1)
    (fun _ => evalPts3Mod7) ?_
    (fun _ => obsSingle3) (fun _ => by simp only [obsSingle3, Finset.card_singleton, le_rfl])
    (fun _ (_ : Unit) _ => True)
  intro _ i j h
  revert i j h
  decide

/-- Full-output attack: observing all `3` output coordinates of `revVandermonde evalPts3Mod7`
refutes `Game.IndistinguishableWithin` at any bound `< 1` (e.g., `(2 : ℝ≥0)⁻¹`). -/
theorem revVandermondeMod7_full_obs_refutation :
    ¬ Game.IndistinguishableWithin
        (aontObsGame (k := fun _ => 2) (r := fun _ => 1)
          (fun _ => revVandermonde evalPts3Mod7) (fun _ => Finset.univ) false)
        (aontObsGame (k := fun _ => 2) (r := fun _ => 1)
          (fun _ => revVandermonde evalPts3Mod7) (fun _ => Finset.univ) true)
        (fun _ (_ : Unit) _ => True) (fun _ _ => (2 : ℝ≥0)⁻¹) := by
  have hinj : Function.Injective evalPts3Mod7 := by
    intro i j h
    revert i j h
    decide
  refine not_indistinguishableWithin_aontObsGame_of_fullInv
    (k := fun _ => 2) (r := fun _ => 1)
    (fun _ => revVandermonde evalPts3Mod7) (fun _ => Finset.univ) (fun _ (_ : Unit) _ => True)
    (fun _ _ => (2 : ℝ≥0)⁻¹) (n := 0) (r₀ := ()) (isUnit_det_revVandermonde hinj)
    (by decide) (fun i => Finset.mem_univ i) trivial (by norm_num)

/-- Instantiated `0`-error coordinate-`1`-AONT indistinguishability for `offDiagOnes (ZMod 7) 3`. -/
theorem offDiagOnesMod7_s3_coord_indistinguishableWithin (i j₀ : ∀ _n : ℕ, Fin 3) :
    Game.IndistinguishableWithin
      (oneAontRealGame (fun _ => offDiagOnes (ZMod 7) 3) i j₀)
      (oneAontIdealGame (fun _ => ZMod 7) (fun _ => 3) j₀)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  indistinguishableWithin_oneAontCoordGame_offDiagOnes (fun _ => ZMod 7) (fun _ => 3)
    (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) i j₀
    (fun _ (_ : Unit) _ => True)

/-- Converse attack over `ZMod 7` (`s = 2`): `(offDiagOnes (ZMod 7) 2)⁻¹ 0 0 = 0` gives a
`recoverCoord` attack with advantage `1 - 7⁻¹ = 6 / 7`, refuting `ε = 2⁻¹`. -/
theorem offDiagOnesMod7_s2_coord_refutation :
    ¬ Game.IndistinguishableWithin
        (oneAontRealGame (fun _ => offDiagOnes (ZMod 7) 2) (fun _ => 0) (fun _ => 0))
        (oneAontIdealGame (fun _ => ZMod 7) (fun _ => 2) (fun _ => 0))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (2 : ℝ≥0)⁻¹) := by
  refine not_indistinguishableWithin_oneAontCoordGame_offDiagOnes_of_eq_two
    (fun _ => ZMod 7) (fun _ => 2) (fun _ => 0) (fun _ (_ : Unit) _ => True)
    (fun _ _ => (2 : ℝ≥0)⁻¹) (n := 0) (r₀ := ()) (by decide) (by decide) trivial ?_
  rw [ZMod.card, ← NNReal.coe_lt_coe,
    NNReal.coe_sub (inv_le_one_of_one_le₀ (by norm_num))]
  norm_num

/-- Converse attack over `ZMod 3` (`s = 5`, `(5 : ZMod 3) = 2`):
`(offDiagOnes (ZMod 3) 5)⁻¹ 0 0 = 0` gives advantage `1 - 3⁻¹ = 2 / 3`, refuting `ε = 2⁻¹`. -/
theorem offDiagOnesMod3_s5_coord_refutation :
    ¬ Game.IndistinguishableWithin
        (oneAontRealGame (fun _ => offDiagOnes (ZMod 3) 5) (fun _ => 0) (fun _ => 0))
        (oneAontIdealGame (fun _ => ZMod 3) (fun _ => 5) (fun _ => 0))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (2 : ℝ≥0)⁻¹) := by
  refine not_indistinguishableWithin_oneAontCoordGame_offDiagOnes_of_eq_two
    (fun _ => ZMod 3) (fun _ => 5) (fun _ => 0) (fun _ (_ : Unit) _ => True)
    (fun _ _ => (2 : ℝ≥0)⁻¹) (n := 0) (r₀ := ()) (by decide) (by decide) trivial ?_
  rw [ZMod.card, ← NNReal.coe_lt_coe,
    NNReal.coe_sub (inv_le_one_of_one_le₀ (by norm_num))]
  norm_num

end CslibFrontierTests.Crypto.ConcreteAuthCodesAont
