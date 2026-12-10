/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.Concrete
import Mathlib.Tactic.NormNum

/-!
# Concrete UC Tests for `roCommitProtocol`

Checked finite instantiations exercising all 15 public declarations of
`CslibFrontier/Crypto/Protocols/UC/Constructions/ROCommitment/Concrete.lean`:
- per-activation call budgets (`roCommitHybrid_isBounded`, `roCommitSim_isBounded`,
  `roCommitProtocol_isBounded`) relaxed via `Machine.IsBounded.mono`;
- salt-guessing and collision regimes of `roCommitConcreteDummyError` with `< 1` bounds;
- exact `0`-error `{0, 1}` corrupt-both bounds
  (`roCommit_corruptBoth_dummy_indistinguishableWithin`,
  `roCommit_corruptBoth_indistinguishableWithin`), corruption-specific dummy bounds
  (`roCommit_honestCommitter_dummy_indistinguishableWithin`,
  `roCommit_corruptCommitter_dummy_indistinguishableWithin`), and unified realizations
  (`roCommit_dummy_indistinguishableWithin`, `roCommit_indistinguishableWithin`);
- hybrid-ROM composition (`roCommitHybrid_compose_dummy_indistinguishableWithin`) and dynamic-SID
  composition (`roCommit_composeDyn_dummy_indistinguishableWithin`,
  `roCommit_composeDyn_indistinguishableWithin`) with explicit `< 1` bounds;
- quantitative impossibility checks instantiating
  `exists_saltGuess_not_roCommit_indistinguishableWithin` and
  `exists_equivocation_not_roCommit_indistinguishableWithin`.
All declarations are `private` with zero exported test definitions.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteUcROCommitment

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
open scoped NNReal

private def tagForwardAdv (In Out NetQ NetR : Type) :
    ExecAdversary 2 In Out NetQ NetR (Bool × RoutedNetQ 2 In NetQ) (RoutedNetR Out NetR) :=
  fun _ _ =>
    { State := PUnit
      init := pure PUnit.unit
      handle := fun q s => (fun r => (r, s)) <$> ProbOracleComp.query q.2 }

private theorem tagForwardAdv_isBounded (In Out NetQ NetR : Type) (κ : ℕ) (C : Finset (Fin 2)) :
    (tagForwardAdv In Out NetQ NetR κ C).IsBounded 1 := by
  dsimp only [tagForwardAdv]
  refine ⟨OracleComp.IsCostBounded.pure _ 1, fun q s => ?_⟩
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)

private def roDynForward :
    DynHybridProtocol Unit 2 CommitmentInput CommitmentOutput Unit Unit
      CommitmentInput CommitmentOutput := fun _ _ =>
  { State := PUnit
    init := pure PUnit.unit
    handle := fun q s => match q with
      | .inl (i, _) => (fun out => (out, s)) <$> ProbOracleComp.query
          (spec := dynPartySpec Unit 2 CommitmentInput CommitmentOutput)
          ⟨(), i, ValComInput.query⟩
      | .inr _ => pure ((), s) }

private theorem roDynForward_isBounded (κ : ℕ) (C : Finset (Fin 2)) :
    (roDynForward κ C).IsBounded 1 := by
  dsimp only [roDynForward]
  refine ⟨OracleComp.IsCostBounded.pure _ 1, fun q s => ?_⟩
  rcases q with ⟨i, _⟩ | _
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
  · exact OracleComp.IsCostBounded.pure _ 1

/-- Relaxed per-activation call budgets derived from `roCommitHybrid_isBounded`,
`roCommitSim_isBounded`, and `roCommitProtocol_isBounded`. -/
private theorem roCommitment_budgets_test (κ : ℕ) (C : Finset (Fin 2)) :
    (roCommitHybrid (fun _ => 4) κ C).IsBounded 4 ∧
      (roCommitSim (fun _ => 4) (fun _ => 8) κ C).IsBounded 5 ∧
      (roCommitProtocol (fun _ => 4) (fun _ => 8) κ C).IsBounded 8 :=
  ⟨(roCommitHybrid_isBounded _ _ _).mono (by decide),
   (roCommitSim_isBounded _ _ _ _).mono (by decide),
   (roCommitProtocol_isBounded _ _ _ _).mono (by decide)⟩

/-- Exact salt-guessing and collision regime evaluations (`< 1`) of
`roCommitConcreteDummyError`. -/
private theorem roCommitConcreteDummyError_regimes_test :
    roCommitConcreteDummyError (fun _ => 4) (fun _ => 8) 1 5 = (1 / 4 : ℝ≥0) ∧
      roCommitConcreteDummyError (fun _ => 4) (fun _ => 8) 1 5 < 1 ∧
      roCommitConcreteDummyError (fun _ => 12) (fun _ => 4) 1 5 = (5 / 8 : ℝ≥0) ∧
      roCommitConcreteDummyError (fun _ => 12) (fun _ => 4) 1 5 < 1 := by
  have hSalt : roCommitConcreteDummyError (fun _ => 4) (fun _ => 8) 1 5 = (1 / 4 : ℝ≥0) := by
    unfold roCommitConcreteDummyError
    rw [show Nat.choose 5 2 = 10 by decide,
      max_eq_left (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)]
    norm_num
  have hColl : roCommitConcreteDummyError (fun _ => 12) (fun _ => 4) 1 5 = (5 / 8 : ℝ≥0) := by
    unfold roCommitConcreteDummyError
    rw [show Nat.choose 5 2 = 10 by decide,
      max_eq_right (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)]
    norm_num
  exact ⟨hSalt, by rw [hSalt, ← NNReal.coe_lt_coe]; push_cast; norm_num,
    hColl, by rw [hColl, ← NNReal.coe_lt_coe]; push_cast; norm_num⟩

/-- Exact `0`-error corrupt-both UC realizations (`C = {0, 1}`) against both the dummy adversary
and a non-dummy `1`-call forwarding adversary. -/
private theorem roCommit_corruptBoth_bounds_test :
    let A := tagForwardAdv CommitmentInput CommitmentOutput ROCommitFullNetQ ROCommitFullNetR
    let Wd : ℕ → ℕ → UCTest 2 CommitmentInput CommitmentOutput
        (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
        (RoutedNetR CommitmentOutput ROCommitFullNetR) → Prop :=
      fun κ q test => test.corrupted = {0, 1} ∧ ucWithinCalls κ q test
    let Wa : ℕ → ℕ → UCTest 2 CommitmentInput CommitmentOutput
        (Bool × RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
        (RoutedNetR CommitmentOutput ROCommitFullNetR) → Prop :=
      fun κ q test => test.corrupted = {0, 1} ∧ ucWithinCalls κ q test
    Game.IndistinguishableWithin (ucDummyGame (roCommitProtocol (fun _ => 4) (fun _ => 8)))
      (ucGame fcom.toProtocol (roCommitSim (fun _ => 4) (fun _ => 8))) Wd (fun _ _ => 0) ∧
      Game.IndistinguishableWithin (ucGame (roCommitProtocol (fun _ => 4) (fun _ => 8)) A)
        (ucGame fcom.toProtocol (compSim (roCommitSim (fun _ => 4) (fun _ => 8)) A))
        Wa (fun _ _ => (1 / 16 : ℝ≥0)) := by
  intro A Wd Wa
  exact ⟨roCommit_corruptBoth_dummy_indistinguishableWithin _ _ Wd fun _ _ _ h => h.1,
    (roCommit_corruptBoth_indistinguishableWithin _ _ A Wa fun _ _ _ h => h.1).mono
      fun _ _ => by rw [← NNReal.coe_le_coe]; push_cast; norm_num⟩

/-- Corruption-specific dummy-adversary realizations (`0 ∉ C` and `C = {0}`) instantiated to
explicit `< 1` bounds. -/
private theorem roCommit_corruption_specific_dummy_bounds_test :
    let Whonest : ℕ → Unit → UCTest 2 CommitmentInput CommitmentOutput
        (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
        (RoutedNetR CommitmentOutput ROCommitFullNetR) → Prop :=
      fun κ _ test => test.corrupted = {1} ∧ ucWithinCalls κ 5 test
    let Wcorrupt : ℕ → Unit → UCTest 2 CommitmentInput CommitmentOutput
        (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
        (RoutedNetR CommitmentOutput ROCommitFullNetR) → Prop :=
      fun κ _ test => test.corrupted = {0} ∧ ucWithinCalls κ 5 test
    Game.IndistinguishableWithin (ucDummyGame (roCommitProtocol (fun _ => 4) (fun _ => 8)))
      (ucGame fcom.toProtocol (roCommitSim (fun _ => 4) (fun _ => 8)))
      Whonest (fun _ _ => (1 / 4 : ℝ≥0)) ∧
      Game.IndistinguishableWithin (ucDummyGame (roCommitProtocol (fun _ => 12) (fun _ => 4)))
        (ucGame fcom.toProtocol (roCommitSim (fun _ => 12) (fun _ => 4)))
        Wcorrupt (fun _ _ => (5 / 8 : ℝ≥0)) := by
  intro Whonest Wcorrupt
  refine ⟨(roCommit_honestCommitter_dummy_indistinguishableWithin _ _ Whonest (fun _ _ => 5)
      fun _ _ _ h => ⟨by simp [h.1], h.2⟩).mono
      (fun _ _ => by rw [← NNReal.coe_le_coe]; push_cast; norm_num), ?_⟩
  refine (roCommit_corruptCommitter_dummy_indistinguishableWithin _ _ Wcorrupt (fun _ _ => 5)
      fun _ _ _ h => h).mono fun _ _ => ?_
  rw [show Nat.choose 5 2 = 10 by decide, ← NNReal.coe_le_coe]
  push_cast
  norm_num

/-- Unified dummy and arbitrary-adversary UC realizations with `ucAbsorbBound 1 1 = 5` and explicit
`< 1` distinguishing bound `1 / 4`. -/
private theorem roCommit_unified_realization_bounds_test :
    let A := tagForwardAdv CommitmentInput CommitmentOutput ROCommitFullNetQ ROCommitFullNetR
    let Wd : ℕ → Unit → UCTest 2 CommitmentInput CommitmentOutput
        (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
        (RoutedNetR CommitmentOutput ROCommitFullNetR) → Prop :=
      fun κ _ test => ucWithinCalls κ 5 test
    let Wa : ℕ → Unit → UCTest 2 CommitmentInput CommitmentOutput
        (Bool × RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
        (RoutedNetR CommitmentOutput ROCommitFullNetR) → Prop :=
      fun κ _ test => ucWithinCalls κ 1 test
    Game.IndistinguishableWithin (ucDummyGame (roCommitProtocol (fun _ => 4) (fun _ => 8)))
      (ucGame fcom.toProtocol (roCommitSim (fun _ => 4) (fun _ => 8)))
      Wd (fun _ _ => (1 / 4 : ℝ≥0)) ∧
      Game.IndistinguishableWithin (ucGame (roCommitProtocol (fun _ => 4) (fun _ => 8)) A)
        (ucGame fcom.toProtocol (compSim (roCommitSim (fun _ => 4) (fun _ => 8)) A))
        Wa (fun _ _ => (1 / 4 : ℝ≥0)) := by
  intro A Wd Wa
  have hDum : Game.IndistinguishableWithin
      (ucDummyGame (roCommitProtocol (fun _ => 4) (fun _ => 8)))
      (ucGame fcom.toProtocol (roCommitSim (fun _ => 4) (fun _ => 8)))
      Wd (fun _ _ => (1 / 4 : ℝ≥0)) := by
    refine (roCommit_dummy_indistinguishableWithin (fun _ => 4) (fun _ => 8) Wd
      (fun _ _ => 5) (fun _ _ _ h => h)).mono fun _ _ => ?_
    unfold roCommitConcreteDummyError
    rw [show Nat.choose 5 2 = 10 by decide,
      max_eq_left (by rw [← NNReal.coe_le_coe]; push_cast; norm_num), ← NNReal.coe_le_coe]
    push_cast
    norm_num
  have hGen : Game.IndistinguishableWithin
      (ucGame (roCommitProtocol (fun _ => 4) (fun _ => 8)) A)
      (ucGame fcom.toProtocol (compSim (roCommitSim (fun _ => 4) (fun _ => 8)) A))
      Wa (fun _ _ => (1 / 4 : ℝ≥0)) := by
    refine (roCommit_indistinguishableWithin (fun _ => 4) (fun _ => 8) A (fun _ => 1)
      (tagForwardAdv_isBounded _ _ _ _) Wa (fun _ _ => 1) (fun _ _ _ h => h)).mono fun _ _ => ?_
    unfold roCommitConcreteDummyError ucAbsorbBound
    rw [show Nat.choose (1 + 1 + 1 * (1 + 2)) 2 = 10 by decide,
      max_eq_left (by rw [← NNReal.coe_le_coe]; push_cast; norm_num), ← NNReal.coe_le_coe]
    push_cast
    norm_num
  exact ⟨hDum, hGen⟩

/-- Hybrid-ROM composition bound (`< 1`) via `roCommitHybrid_compose_dummy_indistinguishableWithin`
against a `1 / 64`-close random-oracle realization. -/
private theorem roCommitHybrid_compose_bound_test :
    let π_ro := (froDyadic 2 ROCommitQuery (fun _ => 8)).toProtocol
    let S_ro := dummyAdversary 2 (RoutedNetQ 2 ROCommitQuery ROCommitQuery) (RoutedNetR ℕ ℕ)
    Game.IndistinguishableWithin (ucDummyGame (compose (roCommitHybrid (fun _ => 6)) π_ro))
      (ucGame fcom.toProtocol
        (compSim (roCommitSim (fun _ => 6) (fun _ => 8)) (hybridSim S_ro)))
      (fun κ (_ : Unit) test => ucWithinCalls κ 1 test) (fun _ _ => (7 / 64 : ℝ≥0)) := by
  intro π_ro S_ro
  have hS : ∀ κ C, (S_ro κ C).IsBounded 1 := fun _ _ => Machine.isBounded_id _
  have hRO : Game.IndistinguishableWithin (ucDummyGame π_ro)
      (ucGame (froDyadic 2 ROCommitQuery (fun _ => 8)).toProtocol S_ro)
      ucWithinCalls (fun _ _ => (1 / 64 : ℝ≥0)) := by
    intro κ _ test _
    rw [ucDummyGame, Game.advantage_self]
    exact zero_le
  refine (roCommitHybrid_compose_dummy_indistinguishableWithin (fun _ => 6) (fun _ => 8) π_ro
    S_ro (fun _ => 1) hS (fun _ _ => (1 / 64 : ℝ≥0)) hRO
    (fun κ _ test => ucWithinCalls κ 1 test) (fun _ _ => 1) (fun _ _ _ h => h)).mono
    fun _ _ => ?_
  unfold roCommitConcreteDummyError ucAbsorbBound
  rw [Nat.choose_two_right, max_eq_left (by rw [← NNReal.coe_le_coe]; push_cast; norm_num),
    ← NNReal.coe_le_coe]
  push_cast
  norm_num

/-- Dynamic-SID dummy and arbitrary-adversary composition bounds (`< 1`) instantiated via
`roCommit_composeDyn_dummy_indistinguishableWithin` and
`roCommit_composeDyn_indistinguishableWithin`. -/
private theorem roCommit_composeDyn_bounds_test :
    let DynQ := DynNetQ Unit Unit (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
    let DynR := Unit ⊕ RoutedNetR CommitmentOutput ROCommitFullNetR
    let A := tagForwardAdv CommitmentInput CommitmentOutput DynQ DynR
    Game.IndistinguishableWithin
      (ucDummyGame (composeDyn roDynForward (roCommitProtocol (fun _ => 16) (fun _ => 16))))
      (ucGame (composeDyn roDynForward fcom.toProtocol)
        (dynHybridSim (roCommitSim (fun _ => 16) (fun _ => 16))))
      (fun κ (_ : Unit) test => ucWithinCalls κ 0 test) (fun _ _ => (1 / 3 : ℝ≥0)) ∧
      Game.IndistinguishableWithin
        (ucGame (composeDyn roDynForward (roCommitProtocol (fun _ => 24) (fun _ => 24))) A)
        (ucGame (composeDyn roDynForward fcom.toProtocol)
          (compSim (dynHybridSim (roCommitSim (fun _ => 24) (fun _ => 24))) A))
        (fun κ (_ : Unit) test => ucWithinCalls κ 0 test) (fun _ _ => (1 / 4 : ℝ≥0)) := by
  intro DynQ DynR A
  refine ⟨(roCommit_composeDyn_dummy_indistinguishableWithin (fun _ => 16) (fun _ => 16)
      roDynForward (fun _ => 1) roDynForward_isBounded
      (fun κ _ test => ucWithinCalls κ 0 test) (fun _ _ => 0) (fun _ _ _ h => h)).mono
      fun _ _ => ?_, ?_⟩
  · unfold roCommitConcreteDummyError
    rw [show ucAbsorbBound 0 1 = 2 by decide, show dynSessionHopBound 2 7 0 3 = 104 by decide,
      Nat.choose_two_right, max_eq_right (by rw [← NNReal.coe_le_coe]; push_cast; norm_num),
      ← NNReal.coe_le_coe]
    push_cast
    norm_num
  · refine (roCommit_composeDyn_indistinguishableWithin (fun _ => 24) (fun _ => 24)
        roDynForward (fun _ => 1) roDynForward_isBounded A (fun _ => 1)
        (tagForwardAdv_isBounded _ _ _ _)
        (fun κ _ test => ucWithinCalls κ 0 test) (fun _ _ => 0) (fun _ _ _ h => h)).mono
        fun _ _ => ?_
    unfold roCommitConcreteDummyError
    dsimp only
    rw [show ucAbsorbBound 0 1 = 2 by decide, show ucAbsorbBound 2 1 = 8 by decide,
      show dynSessionHopBound 8 7 0 3 = 908 by decide,
      Nat.choose_two_right, max_eq_right (by rw [← NNReal.coe_le_coe]; push_cast; norm_num),
      ← NNReal.coe_le_coe]
    push_cast
    norm_num

/-- Sharp `3`-call hiding and `6`-call binding quantitative impossibility instantiations against
`roCommitProtocol` at concrete `< 1` thresholds `1 / 12` and `1 / 13`. -/
private theorem roCommit_impossibility_bounds_test :
    (∀ S : ExecAdversary 2 CommitmentInput CommitmentOutput CommitmentBackdoor
        (Option CommitmentOutput) (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
        (RoutedNetR CommitmentOutput ROCommitFullNetR),
      ¬ Game.IndistinguishableWithin (ucDummyGame (roCommitProtocol (fun _ => 2) (fun _ => 2)))
          (ucGame fcom.toProtocol S) ucWithinCalls (fun _ _ => (1 / 12 : ℝ≥0))) ∧
      (∀ S : ExecAdversary 2 CommitmentInput CommitmentOutput CommitmentBackdoor
          (Option CommitmentOutput) (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
          (RoutedNetR CommitmentOutput ROCommitFullNetR),
        ¬ Game.IndistinguishableWithin (ucDummyGame (roCommitProtocol (fun _ => 2) (fun _ => 2)))
            (ucGame fcom.toProtocol S) ucWithinCalls (fun _ _ => (1 / 13 : ℝ≥0))) := by
  obtain ⟨env₀, env₁, hb₀, hb₁, hHide⟩ := exists_saltGuess_not_roCommit_indistinguishableWithin
  obtain ⟨envColl, envE₀, envE₁, hbColl, hbE₀, hbE₁, hBind⟩ :=
    exists_equivocation_not_roCommit_indistinguishableWithin
  have hSaltEps : (2 : ℝ≥0) * (1 / 12 : ℝ≥0) <
      ((2 : ℝ≥0) ^ 2)⁻¹ * (1 - ((2 : ℝ≥0) ^ 2)⁻¹) := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_mul, NNReal.coe_mul,
      NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)]
    push_cast
    norm_num
  have hBindEps : (3 : ℝ≥0) * (1 / 13 : ℝ≥0) < ((2 : ℝ≥0) ^ 2)⁻¹ := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    norm_num
  exact ⟨fun S => hHide (fun _ => 2) (fun _ => 2) 1 [] (Within := ucWithinCalls) (r := 3)
      (ε := fun _ _ => (1 / 12 : ℝ≥0)) (hb₀ 1 []) (hb₁ 1 []) hSaltEps S,
    fun S => hBind (fun _ => 2) (fun _ => 2) 1 [] (Within := ucWithinCalls) (r := 6)
      (ε := fun _ _ => (1 / 13 : ℝ≥0)) ((hbColl 1 []).mono (by decide : 2 ≤ 6))
      (hbE₀ 1 []) (hbE₁ 1 []) hBindEps S⟩

end CslibFrontierTests.Crypto.ConcreteUcROCommitment
