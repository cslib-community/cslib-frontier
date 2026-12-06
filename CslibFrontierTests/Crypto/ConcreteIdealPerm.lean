/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.Commitment.IdealPerm.Concrete

/-!
# Concrete tests for IdealPerm

Finite-parameter instantiations checking exact attack advantages and refutations, arbitrary-`Valid`
inverse success, non-subsingleton-tail zero-opening advantage, `pure x₀` zero-query success,
`targetPreimageBound` clamping, and forward/inverse query-budget boundaries in
`CslibFrontier.Crypto.Protocols.Commitment.IdealPerm.Concrete` without `False` or refutable
premises.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteIdealPerm

open Cslib.Crypto
open Cslib.Crypto.Protocols.Commitment.IdealPerm
open Cslib.OracleComp Cslib.Probability Cslib.RandomPermutation
open scoped NNReal

/-- Finite `Bool × Bool` permutation commitment spec with invertible tail. -/
private def pairPermSpec : PermCommitmentSpec Bool Bool Bool Bool (Bool × Bool) where
  stateEquiv := Equiv.refl (Bool × Bool)
  encode := Prod.mk
  encode_inj := fun _ _ _ h => (Prod.mk.inj h).2

/-- Finite `Bool × Unit` permutation commitment spec with subsingleton tail. -/
private def subsingletonPermSpec : PermCommitmentSpec Bool Unit Bool Unit (Bool × Unit) where
  stateEquiv := Equiv.refl (Bool × Unit)
  encode := Prod.mk
  encode_inj := fun _ _ _ h => (Prod.mk.inj h).2

/-- Finite `Bool × Bool` spec with subsingleton opening and non-subsingleton tail. -/
private def unitOpeningPermSpec : PermCommitmentSpec Bool Unit Bool Bool (Bool × Bool) where
  stateEquiv := Equiv.refl (Bool × Bool)
  encode := fun m _ => (m, false)
  encode_inj := fun _ _ _ _ => rfl

private theorem pairPermSpec_targetPreimage_bound_clamping :
    targetPreimageBound 2 4 4 0 0 = (2 / 3 : ℝ≥0) ∧
      targetPreimageBound 2 4 4 2 1 = 1 := by
  refine ⟨?_, ?_⟩
  · apply NNReal.coe_injective
    unfold targetPreimageBound
    push_cast
    norm_num
  · apply NNReal.coe_injective
    unfold targetPreimageBound
    push_cast
    norm_num

private theorem subsingletonPermSpec_zeroOpening_refutes :
    ¬ Game.IndistinguishableWithin
        (fun A _ => permComHidingWorld subsingletonPermSpec false A)
        (fun A _ => permComHidingWorld subsingletonPermSpec true A)
        HidingWithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) := by
  intro h
  have hbound := h 0 1 (hidingZeroOpeningAttack subsingletonPermSpec false ())
    (hidingWithinQueries_hidingZeroOpeningAttack subsingletonPermSpec false () 0)
  dsimp only at hbound
  rw [advantage_hidingZeroOpeningAttack_of_subsingleton_tail subsingletonPermSpec () (by decide)]
    at hbound
  exact absurd hbound (by norm_num)

private theorem unitOpeningPermSpec_zeroOpening_exact_and_ge :
    Game.advantage (permComHidingWorld unitOpeningPermSpec false
        (hidingZeroOpeningAttack unitOpeningPermSpec false ()))
      (permComHidingWorld unitOpeningPermSpec true
        (hidingZeroOpeningAttack unitOpeningPermSpec false ())) = (2 / 3 : ℝ≥0) ∧
      (1 / 2 : ℝ≥0) ≤ Game.advantage (permComHidingWorld unitOpeningPermSpec false
          (hidingZeroOpeningAttack unitOpeningPermSpec false ()))
        (permComHidingWorld unitOpeningPermSpec true
          (hidingZeroOpeningAttack unitOpeningPermSpec false ())) := by
  refine ⟨?_, ?_⟩
  · have h := advantage_hidingZeroOpeningAttack unitOpeningPermSpec (m₀ := false) (m₁ := true)
      () (by decide)
    have h4 : Fintype.card (Bool × Bool) = 4 := by decide
    have h2 : Fintype.card Bool = 2 := by decide
    rw [h, h4, h2]
    apply NNReal.coe_injective
    rw [NNReal.coe_sub (div_le_one_of_le₀ (by norm_num) zero_le)]
    push_cast
    norm_num
  · have hge := hidingZeroOpeningAttack_advantage_ge unitOpeningPermSpec (m₀ := false) (m₁ := true)
      () (by decide)
    have h2 : Fintype.card Bool = 2 := by decide
    rw [h2] at hge
    rw [← NNReal.coe_le_coe] at hge ⊢
    norm_num [NNReal.coe_sub] at hge ⊢
    exact hge

private theorem subsingletonPermSpec_zeroTail_exact :
    HidingWithinQueries 0 1 (hidingZeroTailAttack subsingletonPermSpec false ()) ∧
      ¬ HidingWithinQueries 0 0 (hidingZeroTailAttack subsingletonPermSpec false ()) ∧
      Game.advantage
        (permComHidingWorld subsingletonPermSpec false
          (hidingZeroTailAttack subsingletonPermSpec false ()))
        (permComHidingWorld subsingletonPermSpec true
          (hidingZeroTailAttack subsingletonPermSpec false ())) = 1 := by
  refine ⟨hidingWithinQueries_hidingZeroTailAttack subsingletonPermSpec false () 0, ?_, ?_⟩
  · intro h0
    have hq := h0 false
    rw [hidingZeroTailAttack, Cslib.ProbOracleComp.IsQueryBounded,
      Cslib.ProbOracleComp.query] at hq
    change IsCostBounded _ (PFunctor.FreeM.liftBind _ _) _ at hq
    rw [IsCostBounded.liftBind_iff] at hq
    simp at hq
  · exact advantage_hidingZeroTailAttack subsingletonPermSpec () fun _ _ h => by cases h

private theorem subsingletonPermSpec_exhaustOpening_exact :
    HidingWithinQueries 0 1 (hidingExhaustOpeningAttack subsingletonPermSpec false [()]) ∧
      ¬ HidingWithinQueries 0 0 (hidingExhaustOpeningAttack subsingletonPermSpec false [()]) ∧
      Game.advantage
        (permComHidingWorld subsingletonPermSpec false
          (hidingExhaustOpeningAttack subsingletonPermSpec false [()]))
        (permComHidingWorld subsingletonPermSpec true
          (hidingExhaustOpeningAttack subsingletonPermSpec false [()])) = 1 := by
  have hadv : Game.advantage
      (permComHidingWorld subsingletonPermSpec false
        (hidingExhaustOpeningAttack subsingletonPermSpec false [()]))
      (permComHidingWorld subsingletonPermSpec true
        (hidingExhaustOpeningAttack subsingletonPermSpec false [()])) = 1 :=
    advantage_hidingExhaustOpeningAttack subsingletonPermSpec [()]
      (fun r => by
        cases r
        simp)
      (fun _ _ h => by cases h)
  refine ⟨hidingWithinQueries_hidingExhaustOpeningAttack subsingletonPermSpec false [()] 0,
    ?_, hadv⟩
  · intro h0
    have hbound := permComHiding_indistinguishableWithin subsingletonPermSpec false true
      0 0 (hidingExhaustOpeningAttack subsingletonPermSpec false [()]) h0
    dsimp only at hbound
    rw [hadv] at hbound
    simp only [Nat.cast_zero, mul_zero, zero_mul] at hbound
    exact not_lt_of_ge hbound zero_lt_one

private theorem pairPermSpec_targetPreimage_zero_and_attacks :
    TargetPreimageWithinQueries 0 (0, 0)
        (pure (false, false) :
          Cslib.ProbOracleComp (PermOracleSpec (Bool × Bool)) (Bool × Bool)) ∧
      Game.succProbability
          (permComTargetPreimageGame pairPermSpec.stateEquiv Finset.univ false
            (pure (false, false))) = (1 / 2 : ℝ≥0) ∧
      Game.succProbability
          (permComTargetPreimageGame pairPermSpec.stateEquiv
            (Finset.univ.filter fun x : Bool × Bool => x.1 = false) false
            (targetPreimageInverseAttack pairPermSpec.stateEquiv false false)) = (1 / 2 : ℝ≥0) ∧
      ¬ Game.SuccWithin
          (fun A _ => permComTargetPreimageGame pairPermSpec.stateEquiv Finset.univ false A)
          TargetPreimageWithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ TargetPreimageWithinQueries 0 (1, 0)
          (targetPreimageInverseAttack pairPermSpec.stateEquiv false false) := by
  refine ⟨⟨IsCostBounded.pure _ 0, IsCostBounded.pure _ 0⟩, ?_, ?_, ?_, ?_⟩
  · have h := succProbability_targetPreimage_pure pairPermSpec.stateEquiv
      (Finset.mem_univ ((false, false) : Bool × Bool)) false
    have h4 : (Fintype.card (Bool × Bool) : ℝ≥0) = 4 := by
      norm_num [Fintype.card_prod, Fintype.card_bool]
    have h2 : (Fintype.card Bool : ℝ≥0) = 2 := by
      norm_num [Fintype.card_bool]
    rw [h, h4, h2]
    norm_num
  · have h := succProbability_targetPreimageInverseAttack pairPermSpec.stateEquiv
      (Finset.univ.filter fun x : Bool × Bool => x.1 = false) false false
    have hv : (Finset.univ.filter fun x : Bool × Bool => x.1 = false).card = 2 := by decide
    have h4 : Fintype.card (Bool × Bool) = 4 := by decide
    rw [h, hv, h4]
    norm_num
  · intro h
    have hbound := h 0 (0, 1) (targetPreimageInverseAttack pairPermSpec.stateEquiv false false)
      (targetPreimageWithinQueries_inverseAttack pairPermSpec.stateEquiv false false 0)
    dsimp only at hbound
    rw [succProbability_targetPreimageInverseAttack pairPermSpec.stateEquiv Finset.univ false false,
      Finset.card_univ, div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)] at hbound
    exact absurd hbound (by norm_num)
  · intro ⟨_, hinv⟩
    rw [targetPreimageInverseAttack, Cslib.ProbOracleComp.query] at hinv
    change IsCostBounded _ (PFunctor.FreeM.liftBind _ Pure.pure) _ at hinv
    rw [IsCostBounded.liftBind_iff] at hinv
    simp [permInvCost] at hinv

private theorem pairPermSpec_exhaustForward_refutes :
    ¬ Game.SuccWithin
        (fun A _ => permComTargetPreimageGame pairPermSpec.stateEquiv Finset.univ false A)
        TargetPreimageWithinQueries (fun _ _ => (3 / 4 : ℝ≥0)) ∧
      TargetPreimageWithinQueries 0 (4, 0)
          (targetPreimageExhaustForwardAttack pairPermSpec.stateEquiv false (false, false)
            [(false, false), (false, true), (true, false), (true, true)]) ∧
      ¬ TargetPreimageWithinQueries 0 (0, 0)
          (targetPreimageExhaustForwardAttack pairPermSpec.stateEquiv false (false, false)
            [(false, false), (false, true), (true, false), (true, true)]) := by
  let xs : List (Bool × Bool) := [(false, false), (false, true), (true, false), (true, true)]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hbound := h 0 (4, 0)
      (targetPreimageExhaustForwardAttack pairPermSpec.stateEquiv false (false, false) xs)
      (targetPreimageWithinQueries_exhaustForwardAttack pairPermSpec.stateEquiv false
        (false, false) xs 0)
    dsimp only at hbound
    have hsucc := succProbability_targetPreimageExhaustForwardAttack pairPermSpec.stateEquiv
      false (false, false) xs (fun ⟨a, b⟩ => by cases a <;> cases b <;> simp [xs])
    rw [hsucc] at hbound
    exact absurd hbound (by norm_num)
  · exact targetPreimageWithinQueries_exhaustForwardAttack pairPermSpec.stateEquiv false
      (false, false) xs 0
  · intro h0
    have hbound := permComTargetPreimage_succWithin pairPermSpec.stateEquiv Finset.univ false
      0 (0, 0) (targetPreimageExhaustForwardAttack pairPermSpec.stateEquiv false (false, false) xs)
      h0
    have hsucc := succProbability_targetPreimageExhaustForwardAttack pairPermSpec.stateEquiv
      false (false, false) xs (fun ⟨a, b⟩ => by cases a <;> cases b <;> simp [xs])
    have h4 : Fintype.card (Bool × Bool) = 4 := by decide
    have h2 : Fintype.card Bool = 2 := by decide
    have huniv : (Finset.univ : Finset (Bool × Bool)).card = 4 := by decide
    dsimp only at hbound
    rw [hsucc, h2, huniv, h4, pairPermSpec_targetPreimage_bound_clamping.1] at hbound
    exact absurd hbound (by exact_mod_cast (by norm_num : ¬ ((1 : ℝ) ≤ 2 / 3)))

end CslibFrontierTests.Crypto.ConcreteIdealPerm
