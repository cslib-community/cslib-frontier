/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.Constructions.AnonymousCreditToken.Concrete
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.NormNum

/-!
# Concrete Call-Budgeted UC Tests for `voleACTProtocol` and `fact`

Standalone private tests exercising
`CslibFrontier/Crypto/Protocols/UC/Constructions/AnonymousCreditToken/Protocol.lean` and
`CslibFrontier/Crypto/Protocols/UC/Constructions/AnonymousCreditToken/Concrete.lean` on concrete
`(n = 2)` protocol fixtures:
1. Pointwise call budgets (`voleACTHybrid_isBounded_at`, `voleACTProtocol_isBounded_at`) and honest
   issuance-spend completeness (`voleACT_honestIssueSpend_succProbability_eq_one`);
2. Unconditional `0`-error `(V4)` spend-authorization soundness
   (`voleACT_spendAuthSoundness_succWithin`) under any adversary and corruption set (exercising
   `mem_support_execMachine_voleACTProtocol_inv` and `voleACTProtocol_step_preserves_fullInv`);
3. Concrete `0`-error immediate spend-view anonymity (`fact_spendOrderSwap_indistinguishableWithin`)
   on an explicit two-client `ACTState 2` and `FactPollSpendOnly` distinguisher branching on both
   `.pollPendingSpend` and `.poll` outputs;
4. Concrete UC realizability impossibility refutations at `ε = 1 / 2 < 1` against every simulator
   (`not_voleACT_fact_immediateIssue_indistinguishableWithin_lt`,
   `not_voleACT_fact_stmtBound_indistinguishableWithin_lt`) under `ucWithinCalls`.
All declarations are `private` with zero exported test definitions.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteUcAnonymousCreditToken

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.VOLEACT
open Cslib.Crypto.AnonymousToken Cslib.Crypto.AnonymousToken.Unlinkability
open scoped NNReal

private def echoCom : WordOpeningCommitment where
  keyGen _ := pure []
  openSample _ := pure []
  eval _ _ msg _ := msg
  keyGen_ppt := by ppt
  openSample_ppt := by ppt
  eval_polyTime := by fun_prop

private def echoSig : WordSignatureScheme where
  keyGen _ := pure ([true], [false])
  sign _ msg := pure msg
  verify _ msg sig := decide (msg = sig)
  keyGen_ppt := by ppt
  sign_ppt := by ppt
  verify_polyTime := by polytime
  verify_sign _ _ _ _ _ _ hsig := by
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp
      (by simpa only [ProbComp.eval_pure] using hsig)
    simp

private def toyCfg : VOLEACTConfig where
  com := echoCom
  sig := echoSig
  nullifierSample _ := pure [true, false]
  maxCredit _ := 16
  ctxBound _ := 8
  stmtBound _ := 512
  witBound _ := 512
  proofBound _ := 64
  anonReqBound _ := 512
  anonRepBound _ := 512

private def smallStmtCfg : VOLEACTConfig :=
  { toyCfg with stmtBound := fun _ => 0 }

private theorem toyCfg_admitsHonestRun : toyCfg.AdmitsHonestRun 0 [true] 3 1 0 where
  ctx_le := by decide
  amt_pos := by decide
  amt_lt := by decide
  debit_le := by decide
  ref_lt := by decide
  issue_bounds ck hck nf hnf r hr := by
    dsimp only [toyCfg, echoCom] at hck hnf hr
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hck hnf hr
    subst hck hnf hr
    constructor <;> decide
  spend_bounds ck hck pk sk hkg nf hnf r hr σ hσ nf' hnf' r' hr' := by
    dsimp only [toyCfg, echoCom, echoSig] at hck hkg hnf hr hσ hnf' hr'
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq]
      at hck hkg hnf hr hσ hnf' hr'
    rcases hkg with ⟨rfl, rfl⟩
    subst hck hnf hr hσ hnf' hr'
    refine ⟨by decide, by decide, by decide, fun σ' hσ' => ?_⟩
    dsimp only [toyCfg, echoSig] at hσ'
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hσ'
    subst hσ'
    decide

private theorem toyCfg_isBounded_at (C : Finset (Fin 3)) (κ : ℕ) :
    (voleACTHybrid toyCfg 2 κ C).IsBounded 4 ∧
      (voleACTProtocol toyCfg 2 κ C).IsBounded 5 := by
  have hck : (toyCfg.com.keyGen κ).IsQueryBounded 1 := OracleComp.IsCostBounded.pure _ 1
  have hkg : (toyCfg.sig.keyGen κ).IsQueryBounded 1 := OracleComp.IsCostBounded.pure _ 1
  have hopen : (toyCfg.com.openSample κ).IsQueryBounded 1 := OracleComp.IsCostBounded.pure _ 1
  have hsign : ∀ sk msg, (toyCfg.sig.sign sk msg).IsQueryBounded 1 :=
    fun _ _ => OracleComp.IsCostBounded.pure _ 1
  have hnull : (toyCfg.nullifierSample κ).IsQueryBounded 1 := OracleComp.IsCostBounded.pure _ 1
  have hh := voleACTHybrid_isBounded_at toyCfg 2 κ 1 1 1 1 1 C hck hkg hopen hsign hnull
  have hp := voleACTProtocol_isBounded_at toyCfg 2 κ 1 1 1 1 1 C hck hkg hopen hsign hnull
  exact ⟨hh.mono (by decide), hp.mono (by decide)⟩

private theorem toyCfg_honestIssueSpend_succ_one (z : List Bool) :
    Game.succProbability (ucDummyGame (voleACTProtocol toyCfg 2)
      ⟨∅, honestIssueSpendEnv 2 1 [true] 3 1 0, z⟩ 0) = 1 :=
  voleACT_honestIssueSpend_succProbability_eq_one toyCfg 2 0 1 (by decide) [true] 3 1 0
    toyCfg_admitsHonestRun z

private theorem toyCfg_spendAuthSoundness_zero {AdvQ AdvR : Type}
    (A : ExecAdversary 3 ACTInput (ACTOutput 2) (ACTFullNetQ 2) (ACTFullNetR 2) AdvQ AdvR)
    (C : Finset (Fin 3)) (κ : ℕ) (z : List Bool)
    (env : ℕ → List Bool → ProbOracleComp (execSpec 3 ACTInput (ACTOutput 2) AdvQ AdvR) Unit) :
    Game.succProbability (voleACTSpendAuthGame toyCfg 2 A C z env κ) = 0 := by
  have h := voleACT_spendAuthSoundness_succWithin toyCfg 2 A C z
    (fun _ (_ : Unit) _ => True) κ () env trivial
  exact le_antisymm h bot_le

private theorem fact_spendOrderSwap_twoClient_zero (z : List Bool) :
    let s₀ : ACTState 2 :=
      { secParam := 0, corrupt := ∅, totalGranted := 10, totalSpent := 0,
        notes :=
          [{ id := 0, owner := some 1, credit := 5, refund := 0, ctx := [true] },
           { id := 1, owner := some 2, credit := 5, refund := 0, ctx := [true] }] }
    let prog : ℕ → List Bool → ProbOracleComp (execSpec 3 ACTInput (ACTOutput 2)
        (RoutedNetQ 3 ACTInput ACTBackQ) (RoutedNetR (ACTOutput 2) (ACTBackR 2))) Bool :=
      fun _ _ => do
        let out ← queryParty (0 : Fin 3) .pollPendingSpend
        let back ← queryAdv (.inr .poll)
        match out, back with
        | some (.pendingSpend _ ctx debit), .inr (.snapshot _ spends) =>
          return decide (ctx = [true] ∧ debit = 2 ∧ spends.length = 2)
        | _, _ => return false
    Game.advantage
      (factSpendOrderGame (fun _ => 16) (fun _ => 8) ∅ s₀ 1 2 0 1 [true] 2 false z prog 0)
      (factSpendOrderGame (fun _ => 16) (fun _ => 8) ∅ s₀ 1 2 0 1 [true] 2 true z prog 0) =
      0 := by
  intro s₀ prog
  let Within : ℕ → Unit → (ℕ → List Bool → ProbOracleComp (execSpec 3 ACTInput (ACTOutput 2)
      (RoutedNetQ 3 ACTInput ACTBackQ) (RoutedNetR (ACTOutput 2) (ACTBackR 2))) Bool) → Prop :=
    fun κ' _ P => OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) FactPollSpendOnly) (P κ' z)
  have hind := fact_spendOrderSwap_indistinguishableWithin (fun _ => 16) (fun _ => 8)
    ∅ s₀ (i := 1) (j := 2) (by decide) (by decide)
    (Finset.notMem_empty 1) (Finset.notMem_empty 2)
    (nid₁ := 0) (nid₂ := 1) (ctx := [true]) (debit := 2)
    (note₁ := { id := 0, owner := some 1, credit := 5, refund := 0, ctx := [true] })
    (note₂ := { id := 1, owner := some 2, credit := 5, refund := 0, ctx := [true] })
    (by decide) (by rfl) (by rfl)
    (by decide) (by decide) z Within (fun _ _ _ hw => hw)
  have hwithin : Within 0 () prog := by
    dsimp only [Within, prog]
    refine OracleComp.QueriesSatisfy.bind ?_ fun out =>
      OracleComp.QueriesSatisfy.bind ?_ fun back => by
        cases out with
        | none => exact OracleComp.QueriesSatisfy.pure _
        | some o => cases o <;> cases back with
          | inl _ => exact OracleComp.QueriesSatisfy.pure _
          | inr b => cases b <;> exact OracleComp.QueriesSatisfy.pure _
    · exact OracleComp.QueriesSatisfy.query (by trivial)
    · exact OracleComp.QueriesSatisfy.query (by trivial)
  exact le_antisymm (hind 0 () prog hwithin) bot_le

private theorem toyCfg_not_realizes_immediateIssue
    (S : Adversary 3
      (RoutedNetQ 3 ACTInput (ACTFullNetQ 2)) (RoutedNetR (ACTOutput 2) (ACTFullNetR 2))
      (RoutedNetQ 3 ACTInput ACTBackQ) (RoutedNetR (ACTOutput 2) (ACTBackR 2))) :
    ¬ Game.IndistinguishableWithin
      (ucDummyGame (voleACTProtocol toyCfg 2))
      (ucGame (fact 2 toyCfg.maxCredit toyCfg.ctxBound).toProtocol S)
      ucWithinCalls (fun _ _ => (2⁻¹ : ℝ≥0)) :=
  not_voleACT_fact_immediateIssue_indistinguishableWithin_lt toyCfg (n := 2) (κ := 0)
    ucWithinCalls 2 S ∅ (Finset.notMem_empty 0) (client := 1) (by decide)
    (Finset.notMem_empty 1) (ctx := [true]) (amt := 3) (by decide) (by decide) (by decide) []
    (actImmediateIssueEnv_withinCalls 2 1 [true] 3 ∅ [] 0) (by norm_num)

private theorem smallStmtCfg_not_realizes_stmtBound
    (S : Adversary 3
      (RoutedNetQ 3 ACTInput (ACTFullNetQ 2)) (RoutedNetR (ACTOutput 2) (ACTFullNetR 2))
      (RoutedNetQ 3 ACTInput ACTBackQ) (RoutedNetR (ACTOutput 2) (ACTBackR 2))) :
    ¬ Game.IndistinguishableWithin
      (ucDummyGame (voleACTProtocol smallStmtCfg 2))
      (ucGame (fact 2 smallStmtCfg.maxCredit smallStmtCfg.ctxBound).toProtocol S)
      ucWithinCalls (fun _ _ => (2⁻¹ : ℝ≥0)) :=
  not_voleACT_fact_stmtBound_indistinguishableWithin_lt smallStmtCfg (n := 2) (κ := 0)
    ucWithinCalls 1 S ∅ (client := 1) (by decide) (Finset.notMem_empty 1)
    (ctx := [true]) (amt := 1) (by decide) (by decide) (by decide)
    (fun ck hck nf hnf r hr => by
      dsimp only [smallStmtCfg, toyCfg, echoCom] at hck hnf hr
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hck hnf hr
      subst hck hnf hr
      decide)
    [] (actIssueAckEnv_withinCalls 2 1 [true] 1 ∅ [] 0) (by norm_num)

end CslibFrontierTests.Crypto.ConcreteUcAnonymousCreditToken
