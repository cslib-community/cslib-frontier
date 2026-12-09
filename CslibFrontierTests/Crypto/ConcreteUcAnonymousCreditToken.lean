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
1. Non-vacuity of the `(V4)` spend-authorization predicate `VOLEACTSpendAuthorized` (a forged
   in-bounds pending spend without an honest issuer key is unauthorized), which
   `voleACT_spendAuthSoundness_succWithin` rules out in every execution;
2. Concrete `0`-error immediate spend-view anonymity (`fact_spendOrderSwap_indistinguishableWithin`)
   on an explicit two-client `ACTState 2` and a `FactPollSpendOnly` distinguisher, together with
   the explicit evaluation `= PMF.pure true` of the order-`(1, 2)` game;
3. Concrete UC realizability impossibility refutations at `ε = 1 / 2 < 1` against every simulator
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

/-- A forged in-bounds pending issuer spend with no honest issuer key. -/
private def forgedSpendState : VOLEACTState 2 :=
  { secParam := 0, corrupt := ∅, ck := [], issuerPK := none, issuerSK := none,
    anon := { secParam := 0 },
    issuerSpends :=
      [.pending { hAnon := 0, ctx := [true], nf := [], debit := 2, changeCom := [] }] }

/-- Non-vacuity of `voleACTSpendAuthGame`: the forged spend is in bounds (`ctx.length ≤ 8`,
`debit < 16`), yet its `.pollPendingSpend` answer is not `VOLEACTSpendAuthorized`, because the
predicate is bound to the state's own issuer key. -/
private theorem forgedSpend_unauthorized :
    forgedSpendState.nextPendingSpend = some (.pendingSpend 0 [true] 2) ∧
      ¬ VOLEACTSpendAuthorized toyCfg 0 forgedSpendState forgedSpendState.nextPendingSpend := by
  have h : forgedSpendState.nextPendingSpend = some (.pendingSpend 0 [true] 2) := rfl
  refine ⟨h, ?_⟩
  rw [h]
  rintro ⟨pk, _, hpk, -⟩
  simp [forgedSpendState] at hpk

private def twoClientState : ACTState 2 :=
  { secParam := 0, corrupt := ∅, totalGranted := 10, totalSpent := 0,
    notes :=
      [{ id := 0, owner := some 1, credit := 5, refund := 0, ctx := [true] },
       { id := 1, owner := some 2, credit := 5, refund := 0, ctx := [true] }] }

private def twoClientPollProg : ℕ → List Bool → ProbOracleComp (execSpec 3 ACTInput (ACTOutput 2)
    (RoutedNetQ 3 ACTInput ACTBackQ) (RoutedNetR (ACTOutput 2) (ACTBackR 2))) Bool :=
  fun _ _ => do
    let out ← queryParty (0 : Fin 3) .pollPendingSpend
    match out with
    | some (.pendingSpend sid ctx debit) => return decide (sid = 0 ∧ ctx = [true] ∧ debit = 2)
    | _ => return false

/-- The two-client spend-order game genuinely runs both admissible spends: issuer `0` then sees
the pending spend `(0, [true], 2)`, so the order-`(1, 2)` game is `PMF.pure true`. -/
private theorem twoClient_spendOrderGame_eq_true (z : List Bool) :
    factSpendOrderGame (fun _ => 16) (fun _ => 8) ∅ twoClientState 1 2 0 1 [true] 2 false z
      twoClientPollProg 0 = PMF.pure true := by
  dsimp only [factSpendOrderGame, twoClientPollProg]
  simp only [Bool.false_eq_true, ↓reduceIte]
  erw [Machine.runFrom_bind, queryParty, Machine.runFrom_query,
    execMachine_handle_inl_of_notMem _ _ 0 ∅ (Finset.notMem_empty 1)]
  simp only [fact, IdealFunctionality.toProtocol, StateT.run, ProbOracleComp.sample_pure,
    map_pure, pure_bind]
  erw [Machine.runFrom_bind, queryParty, Machine.runFrom_query,
    execMachine_handle_inl_of_notMem _ _ 0 ∅ (Finset.notMem_empty 2)]
  simp only [IdealFunctionality.toProtocol, StateT.run, ProbOracleComp.sample_pure, map_pure,
    pure_bind]
  erw [Machine.runFrom_bind, queryParty, Machine.runFrom_query,
    execMachine_handle_inl_of_notMem _ _ 0 ∅ (Finset.notMem_empty 0)]
  simp only [IdealFunctionality.toProtocol, StateT.run, ProbOracleComp.sample_pure, map_pure,
    pure_bind]
  rfl

/-- Both submission orders of the two-client game are indistinguishable with error `0` by the
`FactPollSpendOnly` distinguisher `twoClientPollProg`. -/
private theorem fact_spendOrderSwap_twoClient_zero (z : List Bool) :
    Game.advantage
      (factSpendOrderGame (fun _ => 16) (fun _ => 8) ∅ twoClientState 1 2 0 1 [true] 2 false z
        twoClientPollProg 0)
      (factSpendOrderGame (fun _ => 16) (fun _ => 8) ∅ twoClientState 1 2 0 1 [true] 2 true z
        twoClientPollProg 0) = 0 := by
  let Within : ℕ → Unit → (ℕ → List Bool → ProbOracleComp (execSpec 3 ACTInput (ACTOutput 2)
      (RoutedNetQ 3 ACTInput ACTBackQ) (RoutedNetR (ACTOutput 2) (ACTBackR 2))) Bool) → Prop :=
    fun κ' _ P => OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) FactPollSpendOnly) (P κ' z)
  have hind := fact_spendOrderSwap_indistinguishableWithin (fun _ => 16) (fun _ => 8)
    ∅ twoClientState 1 2 0 1 [true] 2 z Within (fun _ _ _ hw => hw)
  have hwithin : Within 0 () twoClientPollProg := by
    dsimp only [Within, twoClientPollProg]
    refine OracleComp.QueriesSatisfy.bind (OracleComp.QueriesSatisfy.query (by trivial))
      fun out => ?_
    cases out with
    | none => exact OracleComp.QueriesSatisfy.pure _
    | some o => cases o <;> exact OracleComp.QueriesSatisfy.pure _
  exact le_antisymm (hind 0 () twoClientPollProg hwithin) bot_le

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
