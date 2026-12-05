/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Bivariate.Concrete
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Proactive.Concrete
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Packed.Concrete
public import Mathlib.Algebra.Field.ZMod

/-!
# Concrete Tests for Bivariate, Proactive, and Packed Shamir Secret Sharing

Exercises `Bivariate.Concrete`, `Proactive.Concrete`, and `Packed.Concrete` on `ZMod 5` and
`ZMod 7` with zero `False` or refutable premises.
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing.Shamir.Tests

open Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.SecretSharing.Shamir
open Cslib.Crypto.Protocols.SecretSharing.Shamir.SymBivarPoly
open scoped NNReal

instance : Fact (Nat.Prime 5) := ⟨by decide⟩
instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- `4`-party, threshold-`1` Shamir parameters over `ZMod 5`. -/
def params45 : Params (ZMod 5) (Fin 4) where
  threshold := 1
  threshold_lt_card := by decide
  point i := (i.val + 1 : ZMod 5)
  point_injective := by decide
  point_nonzero := by decide

/-- `5`-party, `2`-secret packed Shamir parameters over `ZMod 7` (`t = 1`, `d = 2`,
`paddingDim = 1`). -/
def packedParams57 : PackedParams (ZMod 7) (Fin 2) (Fin 5) where
  privacyThreshold := 1
  degree := 2
  privacyThreshold_add_card_le := by decide
  degree_lt_card := by decide
  secretPoint j := (j.val : ZMod 7)
  secretPoint_injective := by decide
  partyPoint i := (i.val + 2 : ZMod 7)
  partyPoint_injective := by decide
  disjoint_points := by decide

/-! ### 1. Symmetric bivariate Shamir concrete tests (`ZMod 5`) -/

theorem bivar_zmod5_t1_private_test :
    Game.IndistinguishableWithin
      (symBivarViewGame (fun _ => params45) (fun _ => ({0} : Finset (Fin 4))) (fun _ => 2))
      (symBivarViewGame (fun _ => params45) (fun _ => ({0} : Finset (Fin 4))) (fun _ => 4))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) :=
  symBivarPrivacy_indistinguishableWithin _ _ (fun _ => by decide) _ _ _

theorem bivar_zmod5_uncond_t1_private_test :
    Game.IndistinguishableWithin
      (symBivarViewGame (fun _ => params45) (fun _ => ({0} : Finset (Fin 4))) (fun _ => 3))
      (symBivarUncondViewGame (fun _ => params45) (fun _ => ({0} : Finset (Fin 4))))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) :=
  symBivarPrivacy_unconditioned_indistinguishableWithin _ _ (fun _ => by decide) _ _

theorem bivar_zmod5_2parties_distinguish_break_test :
    ¬ Game.IndistinguishableWithin
      (symBivarViewGame (fun _ => params45) (fun _ => ({0, 1} : Finset (Fin 4))) (fun _ => 2))
      (symBivarViewGame (fun _ => params45) (fun _ => ({0, 1} : Finset (Fin 4))) (fun _ => 4))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_symBivarPrivacy_indistinguishableWithin_lt (fun _ => params45)
    (fun _ => ({0, 1} : Finset (Fin 4))) (fun _ => 2) (fun _ => 4)
    (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) 0 ()
    trivial (by decide) (by decide) (by norm_num)

theorem bivar_zmod5_2parties_recovery_break_test :
    ¬ Game.SuccWithin
      (symBivarRecoveryGame (fun _ => params45) (fun _ => ({0, 1} : Finset (Fin 4)))
        (fun _ => 2))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_symBivarRecovery_succWithin_lt (fun _ => params45)
    (fun _ => ({0, 1} : Finset (Fin 4))) (fun _ => 2)
    (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) 0 ()
    trivial (by decide) (by norm_num)

theorem bivar_zmod5_consistency_sound_test :
    Game.SuccWithin
      (bivarConsistencyGame (fun _ => params45) (fun _ => ({0, 1} : Finset (Fin 4))))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) :=
  bivarConsistency_succWithin (fun _ => params45) (fun _ => ({0, 1} : Finset (Fin 4)))
    (fun _ => by decide) _

theorem bivar_zmod5_uncheckedDegree_break_test :
    ¬ Game.SuccWithin
      (bivarUncheckedDegreeGame (fun _ => params45) (fun _ => ({0, 1} : Finset (Fin 4))))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_bivarUncheckedDegree_succWithin_lt (fun _ => params45)
    (fun _ => ({0, 1} : Finset (Fin 4))) (fun _ => 2)
    (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) 0 ()
    trivial (by norm_num)

theorem bivar_zmod5_smallSet_equivocation_break_test :
    ¬ Game.SuccWithin
      (bivarSmallSetEquivocationGame (fun _ => params45) (fun _ => ({0} : Finset (Fin 4))))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_bivarSmallSetBinding_succWithin_lt (fun _ => params45)
    (fun _ => ({0} : Finset (Fin 4)))
    (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) 0 ()
    trivial (by decide) (by norm_num)

/-! ### 2. Proactive Shamir concrete tests (`ZMod 5`, rotating corruptions across epochs) -/

/-- Rotating single-party corruption schedule across `3` epochs (`Fin 4`). -/
def mobileSchedule : ℕ → Fin 3 → Finset (Fin 4)
  | _, 0 => {0}
  | _, 1 => {1}
  | _, 2 => {2}

/-- Rotating schedule that corrupts `2` parties (`t + 1`) in epoch `1`. -/
def mobileScheduleBad : ℕ → Fin 3 → Finset (Fin 4)
  | _, 0 => {0}
  | _, 1 => {1, 2}
  | _, 2 => {3}

theorem proactive_zmod5_mobile_3epochs_private_test :
    Game.IndistinguishableWithin
      (proactiveMobileGame (fun _ => params45) (fun _ => 2) mobileSchedule (fun _ => 1))
      (proactiveMobileGame (fun _ => params45) (fun _ => 2) mobileSchedule (fun _ => 3))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) :=
  proactiveMobile_indistinguishableWithin (fun _ => params45) (fun _ => 2) mobileSchedule
    (fun _ e => by fin_cases e <;> simp [mobileSchedule, params45]) _ _ _

theorem proactive_zmod5_mobileParty_3epochs_private_test :
    Game.IndistinguishableWithin
      (proactiveMobilePartyGame (fun _ => params45) (fun _ => 2) mobileSchedule
        (fun _ _ => 0) (fun _ _ _ => fun _ => 2) (fun _ => 1))
      (proactiveMobilePartyGame (fun _ => params45) (fun _ => 2) mobileSchedule
        (fun _ _ => 0) (fun _ _ _ => fun _ => 2) (fun _ => 3))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) :=
  proactiveMobileParty_indistinguishableWithin (fun _ => params45) (fun _ => 2) mobileSchedule
    (fun _ e => by fin_cases e <;> simp [mobileSchedule, params45]) _ _ _ _ _

theorem proactive_zmod5_sameEpoch_break_test :
    ¬ Game.IndistinguishableWithin
      (proactiveMobileGame (fun _ => params45) (fun _ => 2) mobileScheduleBad (fun _ => 1))
      (proactiveMobileGame (fun _ => params45) (fun _ => 2) mobileScheduleBad (fun _ => 3))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_proactiveMobile_sameEpoch_indistinguishableWithin_lt (fun _ => params45) (fun _ => 2)
    mobileScheduleBad (fun _ => 1) (fun _ => 1) (fun _ => 3)
    (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) 0 ()
    trivial (by decide) (by decide) (by norm_num)

theorem proactive_zmod5_sameEpochParty_break_test :
    ¬ Game.IndistinguishableWithin
      (proactiveMobilePartyGame (fun _ => params45) (fun _ => 2) mobileScheduleBad
        (fun _ _ => 0) (fun _ _ _ => fun _ => 2) (fun _ => 1))
      (proactiveMobilePartyGame (fun _ => params45) (fun _ => 2) mobileScheduleBad
        (fun _ _ => 0) (fun _ _ _ => fun _ => 2) (fun _ => 3))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_proactiveMobileParty_sameEpoch_indistinguishableWithin_lt (fun _ => params45) (fun _ => 2)
    mobileScheduleBad (fun _ _ => 0) (fun _ _ _ => fun _ => 2) (fun _ => 1)
    (fun _ => 1) (fun _ => 3)
    (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) 0 ()
    trivial (by decide) (by decide) (by norm_num)

theorem proactive_zmod5_refreshPair_private_test :
    Game.IndistinguishableWithin
      (refreshPairGame (fun _ => params45) (fun _ => ({0} : Finset (Fin 4)))
        (fun _ => ({1} : Finset (Fin 4))) (fun _ => 1))
      (refreshPairGame (fun _ => params45) (fun _ => ({0} : Finset (Fin 4)))
        (fun _ => ({1} : Finset (Fin 4))) (fun _ => 4))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) :=
  refreshPair_indistinguishableWithin (fun _ => params45)
    (fun _ => ({0} : Finset (Fin 4))) (fun _ => ({1} : Finset (Fin 4)))
    (fun _ => by decide) (fun _ => by decide) _ _ _

theorem proactive_zmod5_unrefreshed_crossEpoch_break_test :
    ¬ Game.IndistinguishableWithin
      (unrefreshedCrossEpochGame (fun _ => params45) (fun _ => ({0} : Finset (Fin 4)))
        (fun _ => ({1} : Finset (Fin 4))) (fun _ => 1))
      (unrefreshedCrossEpochGame (fun _ => params45) (fun _ => ({0} : Finset (Fin 4)))
        (fun _ => ({1} : Finset (Fin 4))) (fun _ => 4))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_unrefreshedCrossEpoch_indistinguishableWithin_lt (fun _ => params45)
    (fun _ => ({0} : Finset (Fin 4))) (fun _ => ({1} : Finset (Fin 4)))
    (fun _ => 1) (fun _ => 4)
    (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) 0 ()
    trivial (by decide) (by decide) (by norm_num)

/-! ### 3. Packed Shamir concrete tests (`ZMod 7`, `t = 1`, `ℓ = 2`, `d = 2`) -/

/-- All-zero `2`-coordinate secret vector over `ZMod 7`. -/
def packedSecret0 : Fin 2 → ZMod 7 := fun _ => 0

/-- Packed secret vector `(1, 0)` differing from `packedSecret0` solely at coordinate `0`. -/
def packedSecret1 : Fin 2 → ZMod 7 := fun j => if j = 0 then 1 else 0

/-- Packed secret vector `(1, 2)` differing from `packedSecret0` at both coordinates. -/
def packedSecret2 : Fin 2 → ZMod 7 := fun j => if j = 0 then 1 else 2

theorem packed_zmod7_t1_private_test :
    Game.IndistinguishableWithin
      (packedShareViewGame (fun _ => packedParams57) (fun _ => ({0} : Finset (Fin 5)))
        (fun _ => packedSecret0))
      (packedShareViewGame (fun _ => packedParams57) (fun _ => ({0} : Finset (Fin 5)))
        (fun _ => packedSecret2))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) :=
  packedPrivacy_indistinguishableWithin (fun _ => packedParams57)
    (fun _ => ({0} : Finset (Fin 5))) (fun _ => by decide) _ _ _

theorem packed_zmod7_rampGap_2parties_break_test :
    ¬ Game.IndistinguishableWithin
      (packedShareViewGame (fun _ => packedParams57) (fun _ => ({0, 1} : Finset (Fin 5)))
        (fun _ => packedSecret0))
      (packedShareViewGame (fun _ => packedParams57) (fun _ => ({0, 1} : Finset (Fin 5)))
        (fun _ => packedSecret1))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_packedPrivacy_rampGap_singleCoord_lt (fun _ => packedParams57) (fun _ => (0 : Fin 2))
    (fun _ => ({0, 1} : Finset (Fin 5))) (fun _ => packedSecret0) (fun _ => packedSecret1)
    (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) 0 ()
    trivial (by decide) (by decide) (by decide)
    (fun j hj => by fin_cases j <;> simp_all [packedSecret0, packedSecret1])
    (by norm_num)

theorem packed_zmod7_degree_3parties_break_test :
    ¬ Game.IndistinguishableWithin
      (packedShareViewGame (fun _ => packedParams57) (fun _ => ({0, 1, 2} : Finset (Fin 5)))
        (fun _ => packedSecret0))
      (packedShareViewGame (fun _ => packedParams57) (fun _ => ({0, 1, 2} : Finset (Fin 5)))
        (fun _ => packedSecret2))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_packedPrivacy_degree_indistinguishableWithin_lt (fun _ => packedParams57)
    (fun _ => ({0, 1, 2} : Finset (Fin 5))) (fun _ => packedSecret0) (fun _ => packedSecret2)
    (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) 0 ()
    trivial (by decide)
    (fun h => by have := congrFun h 0; revert this; decide)
    (by norm_num)

end Cslib.Crypto.Protocols.SecretSharing.Shamir.Tests
