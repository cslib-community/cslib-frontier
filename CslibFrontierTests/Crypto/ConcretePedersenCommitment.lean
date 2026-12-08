/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Computational.PedersenCommitment.Concrete
import CslibFrontier.Languages.Probabilistic.Norm
import Mathlib.Tactic.NormNum.Prime

/-!
# Checked tests for concrete Pedersen hiding bounds and binding transfer steps

Standalone private regression tests (`0` `public import`s, `0` exported user declarations)
exercising unconditional statistical hiding bounds
(`indistinguishableWithin_pedersenHidingProbForKey`,
`indistinguishableWithin_pedersenHidingProbGame`, and ideal-sampling
`indistinguishableWithin_pedersenHidingForKey`), a concrete `< 1` regime check
(`1 / 11 + 4 / 2 ^ 128 < 1`), an `h = 0` hiding attack (`advantage = 1`), a binding collision
witness on `d23` (`succProbability = 1`), and discharged instantiations of
`succWithin_pedersenBindingGame_of_reduction` and
`succWithin_pedersenBindingGame_pedersenKeyDistProb_of_reduction` using local private
`TestBindingOut`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcretePedersenCommitment

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily
  Turing.MultiTapeTM
open scoped NNReal

private def d23 : schnorrGroups.Desc :=
  ⟨(23, 11, 2), ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

private def d23Key : schnorrGroups.Carrier d23 :=
  (3 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23

private theorem d23Key_ne_zero : d23Key ≠ 0 := by
  decide

example (adversary : Encryption.WordAdversary) (n : ℕ) :
    Game.advantage
      (schnorrGroups.pedersenScheme.hidingForKey ⟨d23, d23Key⟩ adversary false n)
      (schnorrGroups.pedersenScheme.hidingForKey ⟨d23, d23Key⟩ adversary true n) ≤ 0 :=
  schnorrGroups.indistinguishableWithin_pedersenHidingForKey d23 d23Key_ne_zero n () adversary
    trivial

example (adversary : Encryption.WordAdversary) :
    Game.advantage
      (schnorrGroups.pedersenHidingProbForKey ⟨d23, d23Key⟩ adversary false 128)
      (schnorrGroups.pedersenHidingProbForKey ⟨d23, d23Key⟩ adversary true 128) ≤ 2 / 2 ^ 128 :=
  schnorrGroups.indistinguishableWithin_pedersenHidingProbForKey d23 d23Key_ne_zero 128 ()
    adversary trivial

example (adversary : Encryption.WordAdversary) :
    Game.advantage
      (schnorrGroups.pedersenHidingProbGame (fun _ => PMF.pure d23) adversary false 128)
      (schnorrGroups.pedersenHidingProbGame (fun _ => PMF.pure d23) adversary true 128) ≤
      1 / 11 + 4 / 2 ^ 128 :=
  schnorrGroups.indistinguishableWithin_pedersenHidingProbGame (fun _ => PMF.pure d23)
    (m := fun _ => 11) (fun _ => by decide)
    (fun _ d hd => by rw [PMF.mem_support_pure_iff] at hd; subst hd; decide)
    128 () adversary trivial

example : (1 : ℝ≥0) / 11 + 4 / 2 ^ 128 < 1 := by
  norm_num

private def d23ZeroKeyBreaker : Encryption.WordAdversary where
  choose _ _ := pure ((Nat.bits 0, Nat.bits 1), [])
  guess _ _ c := pure (decide (c = Nat.bits 2))

private theorem d23_zeroKey_breaks_hiding (n : ℕ) :
    Game.advantage
      (schnorrGroups.pedersenScheme.hidingForKey ⟨d23, 0⟩ d23ZeroKeyBreaker false n)
      (schnorrGroups.pedersenScheme.hidingForKey ⟨d23, 0⟩ d23ZeroKeyBreaker true n) = 1 := by
  have h0 : schnorrGroups.pedersenScheme.hidingForKey ⟨d23, 0⟩ d23ZeroKeyBreaker false n =
      PMF.pure false := by
    have hval : decide (schnorrGroups.encode d23 0 = Nat.bits 2) = false := by decide
    simp only [CommitmentScheme.hidingForKey, d23ZeroKeyBreaker, pedersenScheme, ProbComp.eval_pure,
      Bool.false_eq_true, false_and, ↓reduceIte, PMF.monad_bind_eq_bind, PMF.pure_bind,
      pedersenCommitPairLaw, PMF.bind_map, Function.comp_def, pedersenCommit, smul_zero, add_zero]
    have hzero : ((ofBits (Nat.bits 0) : ℕ) : ZMod (schnorrGroups.order d23)) = 0 := by decide
    simp only [hzero, zero_smul, hval, PMF.bind_const]
  have h1 : schnorrGroups.pedersenScheme.hidingForKey ⟨d23, 0⟩ d23ZeroKeyBreaker true n =
      PMF.pure true := by
    have hv0 : ValidPedersenMessage schnorrGroups d23 (Nat.bits 0) :=
      (schnorrGroups.validPedersenMessageBool_eq_true_iff d23 _).mp (by decide)
    have hv1 : ValidPedersenMessage schnorrGroups d23 (Nat.bits 1) :=
      (schnorrGroups.validPedersenMessageBool_eq_true_iff d23 _).mp (by decide)
    have hval : decide (schnorrGroups.encode d23 (schnorrGroups.generator d23) = Nat.bits 2) =
        true := by decide
    have hone : ((ofBits (Nat.bits 1) : ℕ) : ZMod (schnorrGroups.order d23)) = 1 := by decide
    simp only [CommitmentScheme.hidingForKey, d23ZeroKeyBreaker, pedersenScheme, ProbComp.eval_pure,
      true_and, hv0, hv1, ↓reduceIte, PMF.monad_bind_eq_bind, PMF.pure_bind,
      pedersenCommitPairLaw, PMF.bind_map, Function.comp_def, pedersenCommit, smul_zero, add_zero,
      hone, one_smul, hval, PMF.bind_const]
  rw [h0, h1]
  simp [Game.advantage, Game.succProbability]

private abbrev TestBindingOut : Type :=
  List Bool × (List Bool × List Bool) × (List Bool × List Bool)

private def d23BindingBreaker : ℕ → List Bool → ProbComp TestBindingOut :=
  fun _ _ => pure (Nat.bits 3, (Nat.bits 4, Nat.bits 5), (Nat.bits 2, Nat.bits 2))

private theorem d23_binding_nonvacuous (n : ℕ) :
    Game.succProbability
      (schnorrGroups.pedersenScheme.bindingGame (fun _ => PMF.pure ⟨d23, d23Key⟩)
        d23BindingBreaker n) = 1 := by
  have hcoll : schnorrGroups.pedersenScheme.isBindingCollision ⟨d23, d23Key⟩
      (Nat.bits 3, (Nat.bits 4, Nat.bits 5), (Nat.bits 2, Nat.bits 2)) = true := by
    decide
  simp [CommitmentScheme.bindingGame, d23BindingBreaker, hcoll, Game.succProbability]

/-- Discharged instantiation of both conditional binding transfer steps on the singleton class of
a constant-invalid binding adversary (whose induced DL extractor outputs `[]`, winning with
probability `1 / 11` when the uniform exponent happens to be `0` on `d23`). -/
private def emptyBindingAdv : ℕ → List Bool → ProbComp TestBindingOut :=
  fun _ _ => pure ([], ([], []), ([], []))

example :
    Game.SuccWithin
      (schnorrGroups.pedersenScheme.bindingGame
        (schnorrGroups.pedersenKeyDist fun _ => PMF.pure d23))
      (fun (_ : ℕ) (_ : Unit) A => A = emptyBindingAdv) (fun _ _ => 1 / 11) ∧
    Game.SuccWithin
      (schnorrGroups.pedersenScheme.bindingGame
        (schnorrGroups.pedersenKeyDistProb fun _ => PMF.pure d23))
      (fun (_ : ℕ) (_ : Unit) A => A = emptyBindingAdv) (fun n _ => 1 / 11 + 1 / 2 ^ n) := by
  let WithinDL : ℕ → Unit → (ℕ → schnorrGroups.Desc × List Bool → ProbComp (List Bool)) → Prop :=
    fun _ _ D => D = schnorrGroups.pedersenToDLAdversary emptyBindingAdv
  have hDL : Game.SuccWithin (schnorrGroups.discreteLogGame fun _ => PMF.pure d23)
      WithinDL (fun _ _ => 1 / 11) := by
    intro n _ D hD
    subst hD
    have hprob : schnorrGroups.discreteLogGame (fun _ => PMF.pure d23)
        (schnorrGroups.pedersenToDLAdversary emptyBindingAdv) n =
        (PMF.uniformOfFintype (ZMod (schnorrGroups.order d23))).map fun α =>
          decide (((ofBits ([] : List Bool) : ℕ) : ZMod (schnorrGroups.order d23)) = α) := by
      simp [discreteLogGame, pedersenToDLAdversary, emptyBindingAdv, pmf_norm, PMF.map]
    rw [hprob]
    apply NNReal.coe_le_coe.mp
    simp only [Game.coe_succProbability, PMF.map_apply, tsum_fintype,
      PMF.uniformOfFintype_apply, ZMod.card]
    have hcard : schnorrGroups.order d23 = 11 := rfl
    have h0 : ∀ α : ZMod (schnorrGroups.order d23),
        (true = decide (((ofBits ([] : List Bool) : ℕ) : ZMod (schnorrGroups.order d23)) = α)) ↔
          α = 0 := by
      decide
    simp [h0, hcard]
  exact
    ⟨schnorrGroups.succWithin_pedersenBindingGame_of_reduction (mapRes := fun _ _ => ())
        hDL (fun _ _ _ hA => hA ▸ rfl),
     schnorrGroups.succWithin_pedersenBindingGame_pedersenKeyDistProb_of_reduction
        (mapRes := fun _ _ => ()) hDL (fun _ _ _ hA => hA ▸ rfl)⟩

end CslibFrontierTests.Crypto.ConcretePedersenCommitment
