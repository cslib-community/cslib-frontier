/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests of candidate modules)

import CslibFrontier.Crypto.Computational.AuthenticatedKeyExchange.Concrete
import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthenticatedEncryptionConcrete
import CslibFrontier.Crypto.Protocols.UC.Functionality.PKEConcrete
import CslibFrontier.Tactic.PPT

/-!
# Concrete security tests for UC AE, UC PKE, and AKE

Finite-query and resource-indexed instantiations exercising:

* `CslibFrontier.Crypto.Protocols.UC.Functionality.AuthenticatedEncryptionConcrete`:
  `0`-error confidentiality and forgery bounds on `faeChallenge` / `aeForgeGame`, plus concrete
  query-bounded breaks against `faeLeakyChallenge` and `acceptAll = true`.
* `CslibFrontier.Crypto.Protocols.UC.Functionality.PKEConcrete`: `0`-error confidentiality and
  integrity bounds on `fpkeChallenge` / `pkeForgeGame`, plus concrete query-bounded breaks
  against `fpkeLeakyChallenge` and `deliverDecrypt`-trusting integrity.
* `CslibFrontier.Crypto.Computational.AuthenticatedKeyExchange.Concrete`: `0`-error static security
  from `indistinguishableWithin_of_never_finished`, concrete-to-asymptotic transfer via
  `Protocol.staticallySecure_of_queryBounded`, and concrete plus asymptotic refutations of
  `constKeyAKE`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteUcAePkeAke

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.AKE
open Turing.MultiTapeTM
open scoped NNReal

private theorem probQueryBounded_of_oracle {Query α : Type} {spec : Query → Type}
    {prog : ProbOracleComp spec α} {n : ℕ} (h : OracleComp.IsQueryBounded prog n) :
    prog.IsQueryBounded n :=
  OracleComp.IsCostBounded.of_le h fun
    | .inl _ => Nat.zero_le 1
    | .inr _ => le_rfl

/-! ### UC Authenticated Encryption concrete checks -/

private def lenValidMsg (κ : ℕ) (m : List Bool) : Bool :=
  m.length == κ

theorem aeChallenge_within_zero :
    Game.IndistinguishableWithin
      (fun Z κ => (exec (faeChallenge lenValidMsg false).toProtocol
        (dummyAdversary 2 _ _) ∅ Z κ []).eval)
      (fun Z κ => (exec (faeChallenge lenValidMsg true).toProtocol
        (dummyAdversary 2 _ _) ∅ Z κ []).eval)
      Game.WithinQueries (fun _ _ => 0) :=
  indistinguishableWithin_faeChallenge lenValidMsg (dummyAdversary 2 _ _)
    Game.WithinQueries []

theorem aeForge_within_zero :
    Game.SuccWithin (aeForgeGame lenValidMsg false (dummyAdversary 2 _ _) [])
      Game.WithinQueries (fun _ _ => 0) :=
  succWithin_aeForgeGame lenValidMsg (dummyAdversary 2 _ _) Game.WithinQueries []

theorem aeLeaky_not_conf :
    ¬ Game.IndistinguishableWithin
      (fun Z k => (exec (faeLeakyChallenge (fun n m => m.length == n) false).toProtocol
        (dummyAdversary 2 _ _) ∅ Z k []).eval)
      (fun Z k => (exec (faeLeakyChallenge (fun n m => m.length == n) true).toProtocol
        (dummyAdversary 2 _ _) ∅ Z k []).eval)
      Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_aeConfWithin_faeLeaky (κ := 1) (r := 2) (le_refl 1) []
    (aeConfAttack_isQueryBounded 1 []) (by norm_num)

theorem aeAcceptAll_not_forge :
    ¬ Game.SuccWithin (aeForgeGame lenValidMsg true (dummyAdversary 2 _ _) [])
      Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_aeForgeWithin_acceptAll lenValidMsg (κ := 1) (r := 2) []
    (aeForgeAttack_isQueryBounded 1 []) (by norm_num)

/-! ### UC PKE concrete checks -/

private def zeroDummy (_ : ℕ) (m : List Bool) : List Bool :=
  List.replicate m.length false

theorem pkeChallenge_within_zero :
    Game.IndistinguishableWithin
      (fun Z κ => (exec (fpkeChallenge lenValidMsg zeroDummy false).toProtocol
        (dummyAdversary 2 _ _) ∅ Z κ []).eval)
      (fun Z κ => (exec (fpkeChallenge lenValidMsg zeroDummy true).toProtocol
        (dummyAdversary 2 _ _) ∅ Z κ []).eval)
      Game.WithinQueries (fun _ _ => 0) :=
  indistinguishableWithin_fpkeChallenge lenValidMsg zeroDummy (dummyAdversary 2 _ _)
    (Finset.notMem_empty 0) Game.WithinQueries []

theorem pkeForge_within_zero :
    Game.SuccWithin (pkeForgeGame lenValidMsg zeroDummy false (dummyAdversary 2 _ _) ∅ [])
      Game.WithinQueries (fun _ _ => 0) :=
  succWithin_pkeForgeGame lenValidMsg zeroDummy (dummyAdversary 2 _ _)
    (Finset.notMem_empty 0) Game.WithinQueries []

theorem pkeLeaky_not_conf :
    ¬ Game.IndistinguishableWithin
      (fun Z k => (exec (fpkeLeakyChallenge (fun n m => m.length == n) false).toProtocol
        (dummyAdversary 2 _ _) ∅ Z k []).eval)
      (fun Z k => (exec (fpkeLeakyChallenge (fun n m => m.length == n) true).toProtocol
        (dummyAdversary 2 _ _) ∅ Z k []).eval)
      Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_pkeConfWithin_leaky (κ := 1) (r := 4) (le_refl 1)
    (probQueryBounded_of_oracle (pkeLeakAttack_isQueryBounded 1 [])) (by norm_num) []

theorem pkeTrusting_not_forge :
    ¬ Game.SuccWithin (pkeForgeGame lenValidMsg zeroDummy true (dummyAdversary 2 _ _) ∅ [])
      Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_pkeForgeWithin_trusting lenValidMsg zeroDummy (κ := 1) (r := 7)
    (by simp [lenValidMsg])
    (probQueryBounded_of_oracle (pkeForgeAttack_isQueryBounded 1 [])) (by norm_num) []

/-! ### AKE concrete checks -/

private def abortingAKE : Protocol where
  keyLength := id
  ttpInit := fun _ => pure []
  registerHonest := fun input => pure ⟨input.ttp, []⟩
  registerCorrupt := fun input => pure ⟨input.ttp, []⟩
  ttpStep := fun input => pure ⟨input.ttp, []⟩
  step := fun _ => pure ⟨[], [], .aborted, [], []⟩
  keyLength_polyTime := by ppt
  ttpInit_ppt := by ppt
  registerHonest_ppt := by ppt
  registerCorrupt_ppt := by ppt
  ttpStep_ppt := by ppt
  step_ppt := by ppt
  key_length := fun _ _ hout hfin => by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
    subst hout
    cases hfin
  sizeBound := fun _ => 1
  sizeBound_polyTime := by ppt
  registerHonest_ttp_length := fun _ _ hout => by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
    subst hout
    exact Nat.le_add_right _ 1
  registerHonest_output_length := fun _ _ hout => by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
    subst hout
    simp only [List.length_nil, zero_le]
  registerCorrupt_ttp_length := fun _ _ hout => by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
    subst hout
    exact Nat.le_add_right _ 1
  ttpStep_ttp_length := fun _ _ hout => by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
    subst hout
    exact Nat.le_add_right _ 1
  step_state_length := fun _ _ hout => by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
    subst hout
    simp only [List.length_nil, zero_le]

theorem abortingAKE_within_zero :
    Game.IndistinguishableWithin abortingAKE.staticRealGame
      (abortingAKE.staticIdealGame (fun _ _ => .fresh)) Game.WithinQueries (fun _ _ => 0) :=
  indistinguishableWithin_of_never_finished abortingAKE (fun _ _ hout => by
    simp only [abortingAKE, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
    subst hout
    decide) (fun _ _ => .fresh) Game.WithinQueries

theorem abortingAKE_asymptotic : abortingAKE.StaticallySecure :=
  Protocol.staticallySecure_of_queryBounded (fun _ _ => 0) (ComputableInPolyTime.const _)
    abortingAKE_within_zero fun _ _ => negligible_zero

private theorem linearKL_polyTime : ComputableInPolyTime (fun n => n + 2) encUnary encUnary := by
  polytime

theorem constKeyAKE_not_within :
    ¬ ∃ pf : PartnerFunction,
      ComputableInPolyTime (fun input : ℕ × List LogEntry => pf input.1 input.2)
        (encProd encUnary encLog) encClassification ∧
      Game.IndistinguishableWithin (constKeyAKE (fun n => n + 2) linearKL_polyTime).staticRealGame
        ((constKeyAKE (fun n => n + 2) linearKL_polyTime).staticIdealGame pf)
        Game.WithinQueries (fun _ _ => (3 / 4 : ℝ≥0)) :=
  not_exists_indistinguishableWithin_constKeyAKE (fun n => n + 2) linearKL_polyTime
    (n := 1) (r := 3) (constKeyAttack_isQueryBounded (fun n => n + 2) 1 [])
    (lt_tsub_iff_right.mpr (by norm_num))

theorem constKeyAKE_not_asymptotic :
    ¬ (constKeyAKE (fun n => n + 2) linearKL_polyTime).StaticallySecure :=
  not_staticallySecure_constKeyAKE (fun n => n + 2) linearKL_polyTime fun _ => by omega

end CslibFrontierTests.Crypto.ConcreteUcAePkeAke
