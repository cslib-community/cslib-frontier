/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.MPC.Yao.Instances.Concrete

/-!
# Concrete instantiation checks for Yao's protocol instances

Non-vacuous finite-parameter instantiations checking ordinary `module` imports (`0` exported user
test definitions) for:
* ideal-OT-hybrid `0`-error garbler security (`indistinguishableWithin_oneSidedYao_garbler`,
  `indistinguishableWithin_yao_garbler`) over `PMF`-valued `setup`;
* evaluator OT-hybrid reduction step helpers for `PointPermute.scheme` (`n ≥ 5`
  satisfiable at `P _ := 3`, `8 * 3 = 24 ≤ 32 = 2 ^ 5`) and `HalfGates.scheme` (`n ≥ 1` satisfiable
  for a `1`-gate `XorAndCircuit`, `2 * 1 ≤ 2 ^ 1`);
* the sharp `1 - (2 ^ (n + 2))⁻¹` single-simulator separation against
  `PointPermute.simWord (fun _ _ => [])`.
-/

-- This regression module checks ordinary imports and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteMpcYaoInstances

open Cslib (ProbComp)
open Cslib.Crypto Cslib.Crypto.Protocols.MPC.Yao Cslib.Probability
open scoped NNReal

private def trivialAndXorAndCircuit : Garbling.XorAndCircuit where
  val :=
    { val :=
        { n := 2
          m := 1
          q := 1
          A := fun _ => 1
          B := fun _ => 2
          G := fun _ => Bool.and }
      property := by decide }
  property := fun _ => Or.inr rfl

private def trivialHalfGatesParams (hash : List Bool → List Bool → List Bool) :
    Protocols.MPC.Yao.Params (Garbling.HalfGates.scheme hash) where
  fn := trivialAndXorAndCircuit
  garblerLen := 1
  garblerLen_le := by change 1 ≤ trivialAndXorAndCircuit.circuit.n; decide

-- Non-vacuous `0`-error OT-hybrid garbler security over arbitrary `PMF` setup.
example :
    Game.IndistinguishableWithin
      (fun Z n => (Protocols.MPC.Yao.oneSidedFamily (Garbling.PointPermute.scheme
        (fun _ _ => []))).realGame (fun _ => PMF.pure (constZeroParams _)) {0} Z n)
      (fun Z n => (Protocols.MPC.Yao.oneSidedFamily (Garbling.PointPermute.scheme
        (fun _ _ => []))).idealGame (fun _ => PMF.pure (constZeroParams _)) {0}
        (Protocols.MPC.Yao.oneSidedGarblerSim _) Z n)
      (fun n (_ : Unit) _ => 0 < n ∧ True) (fun _ _ => 0) :=
  indistinguishableWithin_oneSidedYao_garbler rfl
    (Garbling.PointPermute.scheme_isValid _).correct (fun _ => PMF.pure (constZeroParams _))

example :
    Game.IndistinguishableWithin
      (fun Z n => (Protocols.MPC.Yao.family (Garbling.PointPermute.scheme
        (fun _ _ => []))).realGame (fun _ => PMF.pure (constZeroParams _)) {0} Z n)
      (fun Z n => (Protocols.MPC.Yao.family (Garbling.PointPermute.scheme
        (fun _ _ => []))).idealGame (fun _ => PMF.pure (constZeroParams _)) {0}
        (Protocols.MPC.Yao.garblerSim _) Z n)
      (fun n (_ : Unit) _ => 0 < n ∧ True) (fun _ _ => 0) :=
  indistinguishableWithin_yao_garbler rfl
    (Garbling.PointPermute.scheme_isValid _).correct (fun _ => PMF.pure (constZeroParams _))

-- Non-vacuous PointPermute evaluator reduction steps (`P _ := 3`, satisfiable `5 ≤ n`).
example (family : List Bool → List Bool → List Bool) :
    Game.IndistinguishableWithin
      (fun Z n => (Protocols.MPC.Yao.oneSidedFamily (Garbling.PointPermute.scheme
        family)).realGame (fun _ => ProbComp.eval (pure (constZeroParams family) : ProbComp _))
        {1} Z n)
      (fun Z n => (Protocols.MPC.Yao.oneSidedFamily (Garbling.PointPermute.scheme
        family)).idealGame (fun _ => ProbComp.eval (pure (constZeroParams family) : ProbComp _))
        {1} (Protocols.MPC.Yao.oneSidedEvaluatorSim _ Garbling.phiTopo
          (Garbling.PointPermute.simWord family)) Z n)
      (fun n (_ : Unit) _ => 8 * 3 ≤ 2 ^ n ∧ True)
      (fun _ _ => dyadicSize 3 * 1) :=
  indistinguishableWithin_oneSidedYao_hybrid_pointPermute_of_reduction
    (SrcRes := Unit) (WithinSrc := fun _ _ _ => True)
    (fun _ _ _ _ => Game.advantage_le_one _ _) (fun _ r => r)
    (fun _ _ _ _ _ => trivial) (fun _ _ c hc => by
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hc
      subst hc
      dsimp only [constZeroParams, constZeroCircuit]
      decide)

example (family : List Bool → List Bool → List Bool) :
    Game.IndistinguishableWithin
      (fun Z n => (Protocols.MPC.Yao.family (Garbling.PointPermute.scheme family)).realGame
        (fun _ => ProbComp.eval (pure (constZeroParams family) : ProbComp _)) {1} Z n)
      (fun Z n => (Protocols.MPC.Yao.family (Garbling.PointPermute.scheme family)).idealGame
        (fun _ => ProbComp.eval (pure (constZeroParams family) : ProbComp _)) {1}
        (Protocols.MPC.Yao.evaluatorSim _ Garbling.phiTopo
          (Garbling.PointPermute.simWord family)) Z n)
      (fun n (_ : Unit) _ => 8 * 3 ≤ 2 ^ n ∧ True)
      (fun _ _ => dyadicSize 3 * 1) :=
  indistinguishableWithin_yao_hybrid_pointPermute_of_reduction
    (SrcRes := Unit) (WithinSrc := fun _ _ _ => True)
    (fun _ _ _ _ => Game.advantage_le_one _ _) (fun _ r => r)
    (fun _ _ _ _ _ => trivial) (fun _ _ c hc => by
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hc
      subst hc
      dsimp only [constZeroParams, constZeroCircuit]
      decide)

example : 8 * 3 ≤ 2 ^ 5 := by decide

-- Non-vacuous HalfGates evaluator reduction steps (`2 * 1 ≤ 2 ^ n`, satisfiable `1 ≤ n`).
example (hash : List Bool → List Bool → List Bool) :
    Game.IndistinguishableWithin
      (fun Z n => (Protocols.MPC.Yao.oneSidedFamily (Garbling.HalfGates.scheme hash)).realGame
        (fun _ => ProbComp.eval (pure (trivialHalfGatesParams hash) : ProbComp _)) {1} Z n)
      (fun Z n => (Protocols.MPC.Yao.oneSidedFamily (Garbling.HalfGates.scheme hash)).idealGame
        (fun _ => ProbComp.eval (pure (trivialHalfGatesParams hash) : ProbComp _)) {1}
        (Protocols.MPC.Yao.oneSidedEvaluatorSim (Garbling.HalfGates.scheme hash)
          (Garbling.SideInfo.circ (Garbling.HalfGates.scheme hash))
          (Garbling.HalfGates.simWord hash)) Z n)
      (fun n (_ : Unit) _ =>
        (∀ c ∈ (ProbComp.eval (pure (trivialHalfGatesParams hash) : ProbComp _)).support,
          2 * c.fn.circuit.q ≤ 2 ^ n) ∧ True)
      (fun _ _ => 1) :=
  indistinguishableWithin_oneSidedYao_hybrid_halfGates_of_reduction
    (SrcRes := Unit) (WithinSrc := fun _ _ _ => True)
    (fun _ _ _ _ _ => Game.advantage_le_one _ _) (fun _ r => r)
    (fun _ _ _ _ _ => trivial)

example (hash : List Bool → List Bool → List Bool) :
    Game.IndistinguishableWithin
      (fun Z n => (Protocols.MPC.Yao.family (Garbling.HalfGates.scheme hash)).realGame
        (fun _ => ProbComp.eval (pure (trivialHalfGatesParams hash) : ProbComp _)) {1} Z n)
      (fun Z n => (Protocols.MPC.Yao.family (Garbling.HalfGates.scheme hash)).idealGame
        (fun _ => ProbComp.eval (pure (trivialHalfGatesParams hash) : ProbComp _)) {1}
        (Protocols.MPC.Yao.evaluatorSim (Garbling.HalfGates.scheme hash)
          (Garbling.SideInfo.circ (Garbling.HalfGates.scheme hash))
          (Garbling.HalfGates.simWord hash)) Z n)
      (fun n (_ : Unit) _ =>
        (∀ c ∈ (ProbComp.eval (pure (trivialHalfGatesParams hash) : ProbComp _)).support,
          2 * c.fn.circuit.q ≤ 2 ^ n) ∧ True)
      (fun _ _ => 1) :=
  indistinguishableWithin_yao_hybrid_halfGates_of_reduction
    (SrcRes := Unit) (WithinSrc := fun _ _ _ => True)
    (fun _ _ _ _ _ => Game.advantage_le_one _ _) (fun _ r => r)
    (fun _ _ _ _ _ => trivial)

example : 2 * trivialAndXorAndCircuit.circuit.q ≤ 2 ^ 1 := by
  dsimp only [trivialAndXorAndCircuit]
  decide

-- Sharp separation of degenerate constant-empty PRF point-and-permute garbling from `simWord`.
example :
    ¬ Game.IndistinguishableWithin
        (fun Z k => (Protocols.MPC.Yao.oneSidedFamily (Garbling.PointPermute.scheme
          (fun _ _ => []))).realGame
          (fun _ => PMF.pure (constZeroParams (fun _ _ => []))) {1} Z k)
        (fun Z k => (Protocols.MPC.Yao.oneSidedFamily (Garbling.PointPermute.scheme
          (fun _ _ => []))).idealGame
          (fun _ => PMF.pure (constZeroParams (fun _ _ => []))) {1}
          (Protocols.MPC.Yao.oneSidedEvaluatorSim _ Garbling.phiTopo
            (Garbling.PointPermute.simWord (fun _ _ => []))) Z k)
        (fun _ (_ : Unit) _ => True) (fun _ _ => (11 / 16 : ℝ≥0)) :=
  not_indistinguishableWithin_oneSidedYao_constZeroPRF_simWord (n := 0) (r := ()) trivial
    (lt_tsub_iff_right.mpr (by norm_num))

example (n : ℕ) :
    ¬ Game.IndistinguishableWithin
        (fun Z k => (Protocols.MPC.Yao.oneSidedFamily (Garbling.PointPermute.scheme
          (fun _ _ => []))).realGame
          (fun _ => PMF.pure (constZeroParams (fun _ _ => []))) {1} Z k)
        (fun Z k => (Protocols.MPC.Yao.oneSidedFamily (Garbling.PointPermute.scheme
          (fun _ _ => []))).idealGame
          (fun _ => PMF.pure (constZeroParams (fun _ _ => []))) {1}
          (Protocols.MPC.Yao.oneSidedEvaluatorSim _ Garbling.phiTopo
            (Garbling.PointPermute.simWord (fun _ _ => []))) Z k)
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_indistinguishableWithin_oneSidedYao_constZeroPRF_simWord (n := n) (r := ()) trivial
    (lt_tsub_iff_right.mpr <| by
      have h4 : (4 : ℝ≥0) ≤ 2 ^ (n + 2) := by
        exact_mod_cast (Nat.pow_le_pow_right (by decide) (Nat.le_add_left 2 n) :
          2 ^ 2 ≤ 2 ^ (n + 2))
      have hinv : (2 ^ (n + 2) : ℝ≥0)⁻¹ ≤ 1 / 4 := by
        simpa using inv_anti₀ (by positivity) h4
      exact (calc (1 / 2 : ℝ≥0) + (2 ^ (n + 2))⁻¹ ≤ 1 / 2 + 1 / 4 := by gcongr
        _ < 1 := by norm_num))

end CslibFrontierTests.Crypto.ConcreteMpcYaoInstances
