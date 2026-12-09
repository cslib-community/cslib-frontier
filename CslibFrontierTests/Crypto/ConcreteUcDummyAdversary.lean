/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.DummyAdversaryConcrete

set_option linter.privateModule false

/-!
# Tests for concrete dummy-adversary security, equivalences, and sharpness

Concrete tests exercising every public definition and theorem in
`CslibFrontier.Crypto.Protocols.UC.DummyAdversaryConcrete`: pointwise call-budget certificates,
monotone `ucAbsorbBound`/`ucCompSimBound` arithmetic, `{Resource : Type*}` and `ucWithinCalls`
dummy-adversary transfers, polynomial/asymptotic emulation bridges, and explicit `= 1`
multiplicative sharpness refutations via `Game.IndistinguishableWithin.not_of_lt`.
-/

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped NNReal

example : ucAbsorbBound 3 3 = 19 ∧ ucAbsorbBound 2 4 = 17 ∧ ucCompSimBound 5 3 = 23 := by
  simp only [ucAbsorbBound, ucCompSimBound]
  decide

example : ucAbsorbBound 2 3 ≤ ucAbsorbBound 4 5 ∧ ucCompSimBound 1 3 ≤ ucCompSimBound 2 4 := by
  refine ⟨ucAbsorbBound_mono ?_ ?_, ucCompSimBound_mono ?_ ?_⟩ <;> norm_num

example (κ : ℕ) :
    ((compSim (dummyAdversary 1 (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit))
        (repeatQueryAdv 3)) κ ∅).IsBounded 7 ∧
      OracleComp.IsQueryBounded
        (absorbAdversary ∅ (repeatQueryAdv 3) (stepAndPollEnv 2) κ []) 19 := by
  have hD := dummyAdversary_isBounded 1 (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit) κ ∅
  have hA := repeatQueryAdv_isBounded 3 κ ∅
  have hZ : OracleComp.IsQueryBounded (stepAndPollEnv 2 κ []) 3 :=
    stepAndPollEnv_withinCalls 2 κ ∅ []
  refine ⟨?_, ?_⟩
  · simpa [ucCompSimBound] using compSim_isBounded_at hD hA
  · simpa [ucAbsorbBound] using absorbAdversary_isQueryBounded_at hA hZ

example :
    Game.IndistinguishableWithin
      (ucGame partyFalseFunc.toProtocol (repeatQueryAdv 3))
      (ucGame partyFalseFunc.toProtocol
        (compSim (dummyAdversary 1 (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit))
          (repeatQueryAdv 3)))
      (fun κ (r : ℕ × ℕ) test => ucWithinCalls κ r.1 test ∧ r.1 ≤ r.2)
      (fun _ _ => 0) := by
  have hDummy : Game.IndistinguishableWithin
      (ucDummyGame partyFalseFunc.toProtocol)
      (ucGame partyFalseFunc.toProtocol
        (dummyAdversary 1 (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)))
      ucWithinCalls (fun _ _ => 0) :=
    Game.IndistinguishableWithin.refl _ _
  exact compSim_indistinguishableWithin_of_callsBound hDummy (repeatQueryAdv 3)
    (fun κ C => repeatQueryAdv_isBounded 3 κ C)
    (fun _ _ _ h => h.1)

example :
    ∃ (S_D : Adversary 1 (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)
        (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)),
      (∀ κ C, (S_D κ C).IsBounded 3) ∧
        Game.IndistinguishableWithin
          (ucDummyGame partyFalseFunc.toProtocol)
          (ucGame partyFalseFunc.toProtocol S_D)
          ucWithinCalls (fun _ _ => 0) := by
  have hres := dummy_indistinguishableWithin_of_general (qS := fun qA _ => ucCompSimBound 1 qA)
    (ε := fun _ _ _ => 0) (π := partyFalseFunc.toProtocol) (φ := partyFalseFunc.toProtocol)
    fun AdvQ AdvR A qA hA => by
      refine ⟨compSim (dummyAdversary 1 _ _) A, ?_, ?_⟩
      · exact fun κ C => compSim_isBounded_at (dummyAdversary_isBounded 1 _ _ κ C) (hA κ C)
      · exact compSim_indistinguishableWithin_of_dummy
          (Game.IndistinguishableWithin.refl (ucDummyGame partyFalseFunc.toProtocol) ucWithinCalls)
          A hA
  simpa [ucCompSimBound] using hres

example :
    ∃ (S_D : Adversary 1 (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)
        (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)) (qD : ℕ → ℕ),
      Cslib.PolynomiallyBounded qD ∧ (∀ κ C, (S_D κ C).IsBounded (qD κ)) ∧
        Game.IndistinguishableWithin
          (ucDummyGame partyFalseFunc.toProtocol)
          (ucGame partyFalseFunc.toProtocol S_D)
          ucWithinCalls (fun _ _ => 0) := by
  have hGen :=
    (general_indistinguishableWithin_polyBounded_iff_dummy
      partyFalseFunc.toProtocol partyFalseFunc.toProtocol (fun _ => 0)).mp
      ⟨dummyAdversary 1 _ _, fun _ => 1, .const 1,
        dummyAdversary_isBounded 1 _ _, Game.IndistinguishableWithin.refl _ _⟩
  exact (general_indistinguishableWithin_polyBounded_iff_dummy
    partyFalseFunc.toProtocol partyFalseFunc.toProtocol (fun _ => 0)).mpr hGen

example :
    EmulatesBlackBoxWithin partyFalseFunc.toProtocol partyFalseFunc.toProtocol 1
        (fun _ _ _ => 0) ∧
      EmulatesWithin partyFalseFunc.toProtocol partyFalseFunc.toProtocol
        (Polynomial.X * 2 + 1) (fun _ _ _ => 0) ∧
      EmulatesDummy partyFalseFunc.toProtocol partyFalseFunc.toProtocol ∧
      Emulates partyFalseFunc.toProtocol partyFalseFunc.toProtocol := by
  have hBB0 : EmulatesBlackBoxWithin partyFalseFunc.toProtocol partyFalseFunc.toProtocol 1
      (fun _ _ _ => 0) :=
    emulatesBlackBoxWithin_of_dummy_game (S_D := dummyAdversary 1 _ _)
      (dummyAdversary_polyBounded 1 _ _)
      (Game.IndistinguishableWithin.refl (ucDummyGame partyFalseFunc.toProtocol) ucWithinCalls)
  obtain ⟨S_D, hSD, hGame⟩ := emulatesBlackBoxWithin_to_game hBB0
  have hBB_round :
      EmulatesBlackBoxWithin partyFalseFunc.toProtocol partyFalseFunc.toProtocol 1
        (fun _ _ _ => 0) :=
    emulatesBlackBoxWithin_of_dummy_game
      (show (dummyAdversary 1 (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)).PolyBounded 1 from
        dummyAdversary_polyBounded 1 _ _)
      (Game.IndistinguishableWithin.refl _ _)
  have _ : (∀ κ C, (S_D κ C).IsBounded (Polynomial.eval κ 1)) ∧
      Game.IndistinguishableWithin
        (ucGame partyFalseFunc.toProtocol (repeatQueryAdv 3))
        (ucGame partyFalseFunc.toProtocol (compSim S_D (repeatQueryAdv 3)))
        ucWithinCalls (fun _ _ => 0) :=
    ⟨hSD, hGame (repeatQueryAdv 3) (repeatQueryAdv_isBounded 3)⟩
  have hWithin_from :
      EmulatesWithin partyFalseFunc.toProtocol partyFalseFunc.toProtocol
        (Polynomial.X * 2 + 1) (fun _ _ _ => 0) :=
    emulatesWithin_of_game (Polynomial.X * 2 + 1) (fun _ _ _ => 0) fun AdvQ AdvR A qA hA => by
      refine ⟨compSim (dummyAdversary 1 _ _) A, fun κ C => ?_, ?_⟩
      · have hle : ucCompSimBound 1 (qA κ) ≤
            (Polynomial.X * 2 + 1).eval (κ + qA κ) := by
          simp only [ucCompSimBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
            Polynomial.eval_ofNat, Polynomial.eval_one]
          omega
        exact (compSim_isBounded_at (dummyAdversary_isBounded 1 _ _ κ C) (hA κ C)).mono hle
      · exact compSim_indistinguishableWithin_of_dummy
          (Game.IndistinguishableWithin.refl _ _) A hA
  obtain ⟨S_id, pS_id, hSid, hSimp, hWithinGame⟩ :=
    emulatesWithin_to_game hWithin_from (dummyAdversary 1 _ _)
      (dummyAdversary_polyBounded 1 _ _)
  have hDummy : EmulatesDummy partyFalseFunc.toProtocol partyFalseFunc.toProtocol :=
    emulatesDummy_of_game (.const 1) (dummyAdversary_isBounded 1 _ _)
      (Game.IndistinguishableWithin.refl _ _) fun _ _ => by simp
  obtain ⟨S_d, q_d, hqd, hSd, hUnpack⟩ := emulatesDummy_to_game hDummy
  have hEm : Emulates partyFalseFunc.toProtocol partyFalseFunc.toProtocol :=
    emulates_of_game (.const 1) (dummyAdversary_isBounded 1 _ _)
      (Game.IndistinguishableWithin.refl _ _) fun _ _ => by simp
  have _ : Game.IndistinguishableWithin (ucDummyGame partyFalseFunc.toProtocol)
      (ucGame partyFalseFunc.toProtocol S_id) ucWithinCalls (fun _ _ => 0) := hWithinGame
  have _ := hSimp
  have _ := hSid
  have _ := hSd
  have _ := hqd
  have _ := hUnpack
  exact ⟨hBB_round, hWithin_from, hDummy, hEm⟩

private def dummyIncLoop :
    ℕ → ProbOracleComp (execSpec 1 Unit Bool (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)) Unit
  | 0 => pure ()
  | m + 1 => do
      let _ ← queryAdv (.inr ())
      dummyIncLoop m

private theorem dummyIncLoop_isQueryBounded (m : ℕ) :
    OracleComp.IsQueryBounded (dummyIncLoop m) m := by
  induction m with
  | zero => exact OracleComp.IsCostBounded.pure () 0
  | succ m ih =>
    dsimp only [dummyIncLoop]
    rw [Nat.add_comm]
    exact (OracleComp.IsCostBounded.query
      (spec := probOracleSpec _) (Sum.inr (Sum.inr (Sum.inr ())))).bind fun _ => ih

private def dummyPollEnv (m : ℕ) :
    Environment 1 Unit Bool (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit) :=
  fun _ _ => do
    dummyIncLoop m
    let out ← queryParty 0 ()
    pure (decide (out = some true))

private theorem dummyPollEnv_withinCalls (m κ : ℕ) (C : Finset (Fin 1)) (z : List Bool) :
    ucWithinCalls κ (m + 1) ⟨C, dummyPollEnv m, z⟩ := by
  dsimp only [ucWithinCalls, dummyPollEnv]
  refine (dummyIncLoop_isQueryBounded m).bind fun _ => ?_
  exact (OracleComp.IsCostBounded.query
    (spec := probOracleSpec (execSpec 1 Unit Bool (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)))
    (Sum.inr (Sum.inl (0, ())))).bind
    fun out => OracleComp.IsCostBounded.pure (decide (out = some true)) 0

example (κ : ℕ) (z : List Bool) :
    (exec (partyThreshProto 6) (dummyAdversary 1 (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit))
        ∅ (dummyPollEnv 5) κ z).eval =
      (exec partyFalseFunc.toProtocol
        (dummyAdversary 1 (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit))
        ∅ (dummyPollEnv 5) κ z).eval ∧
      Game.advantage
        (ucDummyGame (partyThreshProto 6) ⟨∅, dummyPollEnv 5, z⟩ κ)
        (ucDummyGame partyFalseFunc.toProtocol ⟨∅, dummyPollEnv 5, z⟩ κ) = 0 := by
  have hZ : OracleComp.IsQueryBounded (dummyPollEnv 5 κ z) 6 :=
    dummyPollEnv_withinCalls 5 κ ∅ z
  have hEq := exec_partyThresh_dummy_eq_partyFalse_of_le 6 6 (dummyPollEnv 5) κ z hZ le_rfl
  have hBound := ucDummyGame_partyThresh_le_indistinguishableWithin 6 κ 6 ⟨∅, dummyPollEnv 5, z⟩
    ⟨le_rfl, rfl, hZ⟩
  exact ⟨hEq, le_antisymm hBound zero_le⟩

example (S : ExecAdversary 1 Unit Bool Unit Unit Unit Unit) :
    ¬ Game.IndistinguishableWithin
        (ucGame (partyThreshProto 6) (repeatQueryAdv 3))
        (ucGame partyFalseFunc.toProtocol S)
        ucWithinCalls (fun _ _ => 1 / 2) := by
  refine Game.IndistinguishableWithin.not_of_lt 0 3 ⟨∅, stepAndPollEnv 2, []⟩
    (stepAndPollEnv_withinCalls 2 0 ∅ []) ?_
  have hAdv := advantage_partyThresh_stepAndPoll_eq_one 2 3 S 0 []
  rw [show (2 * 3 : ℕ) = 6 from rfl] at hAdv
  dsimp only [ucGame]
  unfold advantage at hAdv
  rw [hAdv]
  norm_num

example
    (S_D : Adversary 1 (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)
      (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)) :
    ¬ Game.IndistinguishableWithin
        (ucDummyGame (partyThreshProto 6))
        (ucGame partyFalseFunc.toProtocol S_D)
        (fun κ qD test => qD ≤ 19 ∧ test.corrupted = ∅ ∧ ucWithinCalls κ qD test)
        (fun _ _ => 1 / 2) := by
  let testAbs : UCTest 1 Unit Bool (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit) :=
    ⟨∅, absorbAdversary ∅ (repeatQueryAdv 3) (stepAndPollEnv 2), []⟩
  have hCalls : ucWithinCalls 0 19 testAbs := by
    have hA := repeatQueryAdv_isBounded 3 0 ∅
    have hZ : OracleComp.IsQueryBounded (stepAndPollEnv 2 0 []) 3 :=
      stepAndPollEnv_withinCalls 2 0 ∅ []
    simpa [testAbs, ucWithinCalls, ucAbsorbBound] using absorbAdversary_isQueryBounded_at hA hZ
  refine Game.IndistinguishableWithin.not_of_lt 0 19 testAbs ⟨le_rfl, rfl, hCalls⟩ ?_
  have hAdv := advantage_partyThresh_absorb_stepAndPoll_eq_one 2 3 S_D 0 []
  rw [show (2 * 3 : ℕ) = 6 from rfl] at hAdv
  dsimp only [ucDummyGame, ucGame, testAbs]
  unfold advantage at hAdv
  rw [hAdv]
  norm_num

example (S : ExecAdversary 1 Unit Bool Unit Unit Unit Unit) :
    ¬ Game.IndistinguishableWithin
        (ucGame (partyThreshProto 4) (repeatQueryAdv 4))
        (ucGame partyFalseFunc.toProtocol S)
        ucWithinCalls (fun _ _ => 1 / 3) := by
  refine Game.IndistinguishableWithin.not_of_lt 0 2 ⟨∅, stepAndPollEnv 1, []⟩
    (stepAndPollEnv_withinCalls 1 0 ∅ []) ?_
  have hAdv := advantage_partyThresh_stepAndPoll_eq_one 1 4 S 0 []
  rw [Nat.one_mul] at hAdv
  dsimp only [ucGame]
  unfold advantage at hAdv
  rw [hAdv]
  norm_num

example :
    OracleComp.IsQueryBounded (repeatUnitNet 2) 2 ∧
      OracleComp.IsQueryBounded (repeatAdvUnit 2) 2 := by
  dsimp only [repeatUnitNet, repeatAdvUnit]
  refine ⟨?_, ?_⟩
  · rw [show (2 : ℕ) = 1 + (1 + 0) from rfl]
    exact (OracleComp.IsCostBounded.query
      (spec := probOracleSpec (netSpec (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)))
      (Sum.inr (Sum.inr ()))).bind fun _ =>
        (OracleComp.IsCostBounded.query
          (spec := probOracleSpec (netSpec (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)))
          (Sum.inr (Sum.inr ()))).bind fun _ =>
            OracleComp.IsCostBounded.pure () 0
  · rw [show (2 : ℕ) = 1 + (1 + 0) from rfl]
    exact (OracleComp.IsCostBounded.query
      (spec := probOracleSpec (execSpec 1 Unit Bool Unit Unit))
      (Sum.inr (Sum.inr ()))).bind fun _ =>
        (OracleComp.IsCostBounded.query
          (spec := probOracleSpec (execSpec 1 Unit Bool Unit Unit))
          (Sum.inr (Sum.inr ()))).bind fun _ =>
            OracleComp.IsCostBounded.pure () 0
