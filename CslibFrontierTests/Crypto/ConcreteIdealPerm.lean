/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.Commitment.IdealPerm.Concrete

/-!
# Concrete tests for IdealPerm

Finite-parameter instantiations checking positive concrete hiding and target-preimage bounds and
exact attack refutations in `CslibFrontier.Crypto.Protocols.Commitment.IdealPerm.Concrete`
without `False` or refutable premises.
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteIdealPerm

open Cslib.Crypto
open Cslib.Crypto.Protocols.Commitment.IdealPerm
open Cslib.Probability Cslib.RandomPermutation
open scoped NNReal

/-- Finite `Bool × Bool` permutation commitment spec with invertible tail. -/
@[expose] def pairPermSpec : PermCommitmentSpec Bool Bool Bool Bool (Bool × Bool) where
  stateEquiv := Equiv.refl (Bool × Bool)
  encode := Prod.mk
  encode_inj := fun _ _ _ h => (Prod.mk.inj h).2

/-- Finite `Bool × Unit` permutation commitment spec with subsingleton tail. -/
@[expose] def subsingletonPermSpec : PermCommitmentSpec Bool Unit Bool Unit (Bool × Unit) where
  stateEquiv := Equiv.refl (Bool × Unit)
  encode := Prod.mk
  encode_inj := fun _ _ _ h => (Prod.mk.inj h).2

theorem pairPermSpec_hiding_bound :
    Game.IndistinguishableWithin
      (fun A _ => permComHidingWorld pairPermSpec false A)
      (fun A _ => permComHidingWorld pairPermSpec true A)
      HidingWithinQueries
      (fun _ Q => 2 * (Q : ℝ≥0) * ((2 : ℝ≥0)⁻¹ + (2 : ℝ≥0)⁻¹)) := by
  simpa [Fintype.card_bool] using permComHiding_indistinguishableWithin pairPermSpec false true

theorem pairPermSpec_targetPreimage_bound :
    Game.SuccWithin
      (fun A _ => permComTargetPreimageGame pairPermSpec.stateEquiv Finset.univ false A)
      (TargetPreimageWithinQueries (Bool × Bool))
      (fun _ r => targetPreimageBound 2 4 4 r.1 r.2) := by
  have h := permComTargetPreimage_succWithin pairPermSpec.stateEquiv Finset.univ false
  simpa [pairPermSpec] using h

theorem subsingletonPermSpec_zeroOpening_refutes :
    ¬ Game.IndistinguishableWithin
        (fun A _ => permComHidingWorld subsingletonPermSpec false A)
        (fun A _ => permComHidingWorld subsingletonPermSpec true A)
        HidingWithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine not_permComHiding_indistinguishableWithin_of_zeroOpening_zeroTail
    subsingletonPermSpec () (by decide) ?_
  refine ⟨0, 1, ?_, by norm_num⟩
  exact hidingWithinQueries_hidingZeroOpeningAttack subsingletonPermSpec false () 0

theorem subsingletonPermSpec_exhaustOpening_exact :
    HidingWithinQueries 0 1 (hidingExhaustOpeningAttack subsingletonPermSpec false [()]) ∧
      Game.advantage
        (permComHidingWorld subsingletonPermSpec false
          (hidingExhaustOpeningAttack subsingletonPermSpec false [()]))
        (permComHidingWorld subsingletonPermSpec true
          (hidingExhaustOpeningAttack subsingletonPermSpec false [()])) = 1 := by
  refine ⟨hidingWithinQueries_hidingExhaustOpeningAttack subsingletonPermSpec false [()] 0, ?_⟩
  exact advantage_hidingExhaustOpeningAttack subsingletonPermSpec [()]
    (fun r => by cases r; simp) (fun _ _ h => by cases h)

theorem pairPermSpec_targetPreimage_zero_and_attacks :
    Game.succProbability
        (permComTargetPreimageGame pairPermSpec.stateEquiv Finset.univ false
          (targetPreimageZeroQueryAttack (false, false))) = (1 / 2 : ℝ≥0) ∧
      ¬ Game.SuccWithin
          (fun A _ => permComTargetPreimageGame pairPermSpec.stateEquiv Finset.univ false A)
          (TargetPreimageWithinQueries (Bool × Bool)) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine ⟨?_, ?_⟩
  · have h := succProbability_targetPreimageZeroQueryAttack pairPermSpec.stateEquiv
      (Finset.mem_univ ((false, false) : Bool × Bool)) false
    have h4 : (Fintype.card (Bool × Bool) : ℝ≥0) = 4 := by
      norm_num [Fintype.card_prod, Fintype.card_bool]
    have h2 : (Fintype.card Bool : ℝ≥0) = 2 := by
      norm_num [Fintype.card_bool]
    rw [h, h4, h2]
    norm_num
  · refine not_permComTargetPreimage_succWithin_of_inverse pairPermSpec.stateEquiv false false
      ⟨0, (0, 1), ?_, by norm_num⟩
    exact targetPreimageWithinQueries_inverseAttack pairPermSpec.stateEquiv false false 0

theorem pairPermSpec_exhaustForward_refutes :
    ¬ Game.SuccWithin
        (fun A _ => permComTargetPreimageGame pairPermSpec.stateEquiv Finset.univ false A)
        (TargetPreimageWithinQueries (Bool × Bool)) (fun _ _ => (3 / 4 : ℝ≥0)) := by
  let xs : List (Bool × Bool) := [(false, false), (false, true), (true, false), (true, true)]
  refine not_permComTargetPreimage_succWithin_of_exhaustForward pairPermSpec.stateEquiv false false
    (false, false) xs (fun ⟨a, b⟩ => by cases a <;> cases b <;> simp [xs])
    ⟨0, (4, 0), ?_, by norm_num⟩
  exact targetPreimageWithinQueries_exhaustForwardAttack pairPermSpec.stateEquiv false
    (false, false) xs 0

end CslibFrontierTests.Crypto.ConcreteIdealPerm
