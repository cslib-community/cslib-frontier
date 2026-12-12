/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.AnonymousToken.ACT

/-!
# Regressions and boundary witnesses for abstract ACT games

Exercises `Cslib.Crypto.AnonymousToken.ACT` through an ordinary module import:
* a concrete `toyActScheme` satisfying modular multi-round `ACT.Scheme.Correct` (`IssueCorrect` +
  `SpendCorrect` + `RefundCorrect`) plus a two-round `ReachableToken` balance witness;
* a concrete `ACT-CONS` forger winning with probability `1` on an unsound scheme and refuting
  `CreditConserving` (`not_creditConserving_toyActScheme`), paired with double-spend rejection and
  one-shot `refund` handle checks;
* a concrete `ACT-ChalBind` MitM adversary winning with probability `1` on a challenge-ignoring
  scheme sharing the same `Types` interface and refuting `ChallengeBinding`
  (`not_challengeBinding_malleableActScheme`);
* a concrete `ACT-UNLINK` balance-leaking distinguisher achieving advantage `1`, paired with
  dual-world balance-depletion (`debit > min(bal₀, bal₁)`), `maxCredit` overflow, and concurrent
  `HeldForUpdate` stalling witnesses.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.AnonymousTokenACT

open Cslib Cslib.Crypto Cslib.Crypto.AnonymousToken.ACT Cslib.Probability

/-! ### 1. Honest ACT scheme satisfying modular multi-round `ACT.Scheme.Correct` -/

/-- Carrier types for the deterministic toy ACT scheme. -/
private abbrev toyActTypes : Types where
  PK := ℕ
  VK := ℕ
  SK := ℕ
  Context := ℕ
  Challenge := ℕ
  Nullifier := ℕ
  PendingToken := ℕ
  Token := ℕ × ℕ
  PendingSpend := ℕ
  RefundState := ℕ
  IssueRequest := ℕ
  IssueResponse := ℕ
  SpendRequest := ℕ × ℕ × ℕ × ℕ
  SpendResponse := ℕ

/-- Simple deterministic toy ACT scheme with `maxCredit = 12`:
`Token := (bal, nf)`, `PendingSpend := remBal`, `SpendRequest := (nf, debit, chal, oldBal)`. -/
private def toyActScheme : Scheme toyActTypes where
  maxCredit := 12
  keyGen := pure ⟨1, 1, 1⟩
  issueReq c₀ _ctxIss :=
    if 0 < c₀ ∧ c₀ ≤ 12 then pure (some (c₀, c₀)) else pure none
  issueResp _sk req c₀ _ctxIss :=
    if 0 < c₀ ∧ c₀ ≤ 12 ∧ req = c₀ then pure (some c₀) else pure none
  finalizeIssue pend _pk c₀ _ctxIss resp :=
    if pend = c₀ ∧ resp = c₀ then some (c₀, c₀) else none
  balance tok := tok.1
  spendReq tok _pk _ctxIss chal debit :=
    if 0 < debit ∧ debit ≤ tok.1 then
      pure (some (tok.1 - debit, (tok.2, debit, chal, tok.1)))
    else
      pure none
  verifySpend _vk sreq _ctxIss chal :=
    let (nf, debit, ch, _oldBal) := sreq
    if 0 < debit ∧ ch = chal then some ⟨nf, debit, debit⟩ else none
  issueRefund _sk _refSt refund := pure (some refund)
  parseRefund resp := some resp
  finalizeSpend psp _pk _ctxIss resp :=
    if psp + resp ≤ 12 then some (psp + resp, psp + resp + 100) else none

private theorem toyActScheme_reachable_balance {kt ctxIss bal tok}
    (htok : toyActScheme.ReachableToken kt ctxIss bal tok) :
    tok.1 = bal := by
  induction htok with
  | of_issue _ hc₀_pos hc₀_le hreq hresp hfin =>
    simp only [toyActScheme] at hc₀_le hreq hresp hfin
    simp only [hc₀_pos, hc₀_le, and_self, ↓reduceIte,
      ProbComp.eval_pure, PMF.mem_support_pure_iff, Option.some.injEq, Prod.mk.injEq] at hreq
    rcases hreq with ⟨rfl, rfl⟩
    simp only [hc₀_pos, hc₀_le, and_self, ↓reduceIte,
      ProbComp.eval_pure, PMF.mem_support_pure_iff, Option.some.injEq] at hresp
    subst hresp
    simp only [and_self, ↓reduceIte, Option.some.injEq] at hfin
    subst hfin
    rfl
  | of_spend_refund _ hd_pos hd_le hcap hsreq _ href hfin ih =>
    simp only [toyActScheme, ih, hd_pos, hd_le, and_self, ↓reduceIte,
      ProbComp.eval_pure, PMF.mem_support_pure_iff, Option.some.injEq, Prod.mk.injEq] at hsreq
    rcases hsreq with ⟨rfl, _⟩
    simp only [toyActScheme, ProbComp.eval_pure, PMF.mem_support_pure_iff,
      Option.some.injEq] at href
    subst href
    simp only [toyActScheme] at hcap hfin
    simp only [hcap, ↓reduceIte, Option.some.injEq] at hfin
    subst hfin
    rfl

private theorem toyActScheme_reachablePending_eq {kt ctxIss remBal psp refSt}
    (hpend : toyActScheme.ReachablePendingSpend kt ctxIss remBal psp refSt) :
    psp = remBal := by
  cases hpend with
  | intro htok hd_pos hd_le hsreq _ =>
    have hbal := toyActScheme_reachable_balance htok
    simp only [toyActScheme, hbal, hd_pos, hd_le, and_self, ↓reduceIte,
      ProbComp.eval_pure, PMF.mem_support_pure_iff, Option.some.injEq, Prod.mk.injEq] at hsreq
    exact hsreq.1

private theorem toyActScheme_issueCorrect : toyActScheme.IssueCorrect where
  issueReq_isSome hc₀_pos hc₀_le hireq := by
    simp only [toyActScheme] at hc₀_le hireq
    simp only [hc₀_pos, hc₀_le, and_self, ↓reduceIte,
      ProbComp.eval_pure, PMF.mem_support_pure_iff] at hireq
    exact ⟨_, _, hireq⟩
  issueResp_isSome _ hc₀_pos hc₀_le hireq hiresp := by
    simp only [toyActScheme] at hc₀_le hireq hiresp
    simp only [hc₀_pos, hc₀_le, and_self, ↓reduceIte,
      ProbComp.eval_pure, PMF.mem_support_pure_iff, Option.some.injEq, Prod.mk.injEq] at hireq
    rcases hireq with ⟨rfl, rfl⟩
    simp only [hc₀_pos, hc₀_le, and_self, ↓reduceIte,
      ProbComp.eval_pure, PMF.mem_support_pure_iff] at hiresp
    exact ⟨_, hiresp⟩
  finalizeIssue_eq {kt c₀ ctxIss pending req iresp} _ hc₀_pos hc₀_le hireq hiresp := by
    simp only [toyActScheme] at hc₀_le hireq hiresp
    simp only [hc₀_pos, hc₀_le, and_self, ↓reduceIte,
      ProbComp.eval_pure, PMF.mem_support_pure_iff, Option.some.injEq, Prod.mk.injEq] at hireq
    rcases hireq with ⟨rfl, rfl⟩
    simp only [hc₀_pos, hc₀_le, and_self, ↓reduceIte,
      ProbComp.eval_pure, PMF.mem_support_pure_iff, Option.some.injEq] at hiresp
    subst hiresp
    exact ⟨(iresp, iresp), by simp [toyActScheme], rfl⟩

private theorem toyActScheme_spendCorrect : toyActScheme.SpendCorrect where
  spendReq_isSome htok hd_pos hd_le hsreq := by
    have hbal := toyActScheme_reachable_balance htok
    simp only [toyActScheme, hbal, hd_pos, hd_le, and_self, ↓reduceIte,
      ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsreq
    exact ⟨_, _, hsreq⟩
  verifySpend_eq {kt ctxIss bal tok chal debit psp sreq} htok hd_pos hd_le hsreq := by
    have hbal := toyActScheme_reachable_balance htok
    simp only [toyActScheme, hbal, hd_pos, hd_le, and_self, ↓reduceIte,
      ProbComp.eval_pure, PMF.mem_support_pure_iff, Option.some.injEq, Prod.mk.injEq] at hsreq
    rcases hsreq with ⟨_, rfl⟩
    exact ⟨⟨tok.2, debit, debit⟩, by simp [toyActScheme, hd_pos], rfl⟩

private theorem toyActScheme_refundCorrect : toyActScheme.RefundCorrect where
  issueRefund_isSome _ _ hsresp := by
    simp only [toyActScheme, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsresp
    exact ⟨_, hsresp⟩
  parseRefund_eq _ _ hsresp := by
    simp only [toyActScheme, ProbComp.eval_pure, PMF.mem_support_pure_iff,
      Option.some.injEq] at hsresp
    subst hsresp
    rfl
  finalizeSpend_eq {kt ctxIss remBal psp refSt refund sresp} hpend hcap hsresp := by
    have hpsp := toyActScheme_reachablePending_eq hpend
    subst hpsp
    simp only [toyActScheme, ProbComp.eval_pure, PMF.mem_support_pure_iff,
      Option.some.injEq] at hsresp
    subst hsresp
    simp only [toyActScheme] at hcap
    exact ⟨(psp + sresp, psp + sresp + 100), by simp [toyActScheme, hcap], rfl⟩

private theorem toyActScheme_correct : toyActScheme.Correct :=
  ⟨toyActScheme_issueCorrect, toyActScheme_spendCorrect, toyActScheme_refundCorrect⟩

/-- Multi-round witness: issue `10`, spend `4` + refund `2` (`→ 8`), then spend `3` + refund `1`
(`→ 6`), and apply `Correct.balance_eq_of_reachable`. -/
private theorem toyActScheme_twoRound_balance :
    toyActScheme.balance (6, 106) = 6 := by
  have h0 : toyActScheme.ReachableToken ⟨1, 1, 1⟩ 0 10 (10, 10) :=
    Scheme.ReachableToken.of_issue (S := toyActScheme) (pending := 10) (req := 10) (resp := 10)
      (by simp [toyActScheme]) (by omega) (by decide)
      (by simp [toyActScheme]) (by simp [toyActScheme]) (by simp [toyActScheme])
  have h1 : toyActScheme.ReachableToken ⟨1, 1, 1⟩ 0 (10 - 4 + 2) (8, 108) :=
    Scheme.ReachableToken.of_spend_refund (S := toyActScheme) (chal := 1) (psp := 6)
      (sreq := (10, 4, 1, 10)) (vs := ⟨10, 4, 4⟩) (sresp := 2) h0 (by omega) (by omega) (by decide)
      (by simp [toyActScheme]) (by simp [toyActScheme])
      (by simp [toyActScheme]) (by simp [toyActScheme])
  have h2 : toyActScheme.ReachableToken ⟨1, 1, 1⟩ 0 (8 - 3 + 1) (6, 106) :=
    Scheme.ReachableToken.of_spend_refund (S := toyActScheme) (chal := 2) (psp := 5)
      (sreq := (108, 3, 2, 8)) (vs := ⟨108, 3, 3⟩) (sresp := 1) h1 (by omega) (by omega) (by decide)
      (by simp [toyActScheme]) (by simp [toyActScheme])
      (by simp [toyActScheme]) (by simp [toyActScheme])
  exact toyActScheme_correct.balance_eq_of_reachable h2

/-! ### 2. `ACT-CONS`: forger satisfiability, double-spend rejection, and one-shot refunds -/

/-- Forger making 0 issuances and submitting one forged spend of 5 credits on `toyActScheme`. -/
private def toyConsForger : ConsAdversary toyActTypes :=
  fun _pk _vk =>
    show ProbOracleComp (consReply toyActTypes) Unit from do
      let _ ← ProbOracleComp.query (spec := consReply toyActTypes)
        (ConsQuery.spend (99, 5, 1, 5) 0 1)
      return ()

private theorem succProbability_toyConsForger :
    Experiment.succProbability (consExperiment toyActScheme .pub toyConsForger) = 1 := by
  have heval : ProbComp.eval (consExperiment toyActScheme .pub toyConsForger) = PMF.pure true := by
    simp only [consExperiment, toyConsForger,
      ProbOracleComp.runState_bind, ProbOracleComp.runState_query, ProbOracleComp.runState_pure,
      StateT.run_bind, StateT.run_pure]
    simp [StateT.run, consOracle, toyActScheme, consAccept,
      ConsState.totalIssued, ConsState.totalSpent, ConsState.totalRefunded, sumForCtx]
  simp [Experiment.succProbability, Game.succProbability, heval]

/-- Nonvacuity witness for `ACT.CreditConserving`: the unsound `toyActScheme` family fails
`CreditConserving` in `.pub` mode because `toyConsForger` wins with constant probability `1`. -/
private theorem not_creditConserving_toyActScheme :
    ¬ CreditConserving (T := fun _ => toyActTypes) (fun _ => toyActScheme) .pub
        (Adversary := ∀ _ : ℕ, ConsAdversary toyActTypes) id (fun _ => True) := by
  intro hsec
  refine not_negligible_const one_ne_zero
    ((hsec (fun _ => toyConsForger) trivial).congr fun _ => ?_)
  simpa [Game.advantage_pure_false, Experiment.succProbability] using
    succProbability_toyConsForger

/-- Honest client adversary issuing 10 credits, spending 4 twice with the SAME nullifier (second
rejected), and calling `refund` twice on `rid = 0` (second rejected): conservation holds
(`4 ≤ 10 + 2`) so winning probability is `0`. -/
private def doubleSpendAndDoubleRefundAdversary : ConsAdversary toyActTypes :=
  fun _pk _vk =>
    show ProbOracleComp (consReply toyActTypes) Unit from do
      let _ ← ProbOracleComp.query (spec := consReply toyActTypes) (ConsQuery.issue 10 10 0)
      let _ ← ProbOracleComp.query (spec := consReply toyActTypes)
        (ConsQuery.spend (10, 4, 1, 10) 0 1)
      let _ ← ProbOracleComp.query (spec := consReply toyActTypes)
        (ConsQuery.spend (10, 4, 2, 10) 0 2)
      let _ ← ProbOracleComp.query (spec := consReply toyActTypes) (ConsQuery.refund 0 2)
      let _ ← ProbOracleComp.query (spec := consReply toyActTypes) (ConsQuery.refund 0 2)
      return ()

private theorem succProbability_doubleSpendAndDoubleRefund_zero :
    Experiment.succProbability
      (consExperiment toyActScheme .priv doubleSpendAndDoubleRefundAdversary) = 0 := by
  have heval :
      ProbComp.eval (consExperiment toyActScheme .priv doubleSpendAndDoubleRefundAdversary) =
        PMF.pure false := by
    simp only [consExperiment, doubleSpendAndDoubleRefundAdversary,
      ProbOracleComp.runState_bind, ProbOracleComp.runState_query, ProbOracleComp.runState_pure,
      StateT.run_bind, StateT.run_pure]
    simp [StateT.run, consOracle, toyActScheme, consAccept, ConsState.totalIssued,
      ConsState.totalSpent, ConsState.totalRefunded, sumForCtx]
  simp [Experiment.succProbability, Game.succProbability, heval]

/-! ### 3. `ACT-ChalBind`: MitM challenge-hijack witness on a challenge-ignoring scheme -/

/-- ACT scheme ignoring `chal` inside `verifySpend` (modeling missing per-spend challenge
binding), reusing the exact same `toyActTypes` interface. -/
private def malleableActScheme : Scheme toyActTypes :=
  { toyActScheme with
    verifySpend := fun _vk sreq _ctxIss _chal =>
      let (nf, debit, _ch, _oldBal) := sreq
      if 0 < debit then some ⟨nf, debit, debit⟩ else none }

/-- MitM relayer triggers an honest client spend for `chal = 1`, then replays `sreq` under
`chal = 2`. -/
private def toyActChalBindAdversary : ChalBindAdversary toyActTypes :=
  fun _pk _vk =>
    show ProbOracleComp (chalBindReply toyActTypes) _ from do
      let _ ← ProbOracleComp.query (spec := chalBindReply toyActTypes)
        (ChalBindQuery.clientIssue 10 0)
      let sp? ← ProbOracleComp.query (spec := chalBindReply toyActTypes)
        (ChalBindQuery.clientSpend 0 1 3)
      let sreq := match sp? with | some (_, req) => req | none => (0, 0, 0, 0)
      return { req := sreq, ctxIss := 0, chal := 2 }

private theorem succProbability_toyActChalBindAdversary :
    Experiment.succProbability
      (chalBindExperiment malleableActScheme .pub toyActChalBindAdversary) = 1 := by
  have heval :
      ProbComp.eval (chalBindExperiment malleableActScheme .pub toyActChalBindAdversary) =
        PMF.pure true := by
    simp [chalBindExperiment, malleableActScheme, toyActScheme,
      toyActChalBindAdversary, chalBindOracle, chalBindAccept]
  simp [Experiment.succProbability, Game.succProbability, heval]

/-- Nonvacuity witness for `ACT.ChallengeBinding`: the challenge-ignoring `malleableActScheme`
family fails `ChallengeBinding` in `.pub` mode because `toyActChalBindAdversary` wins with
constant probability `1`. -/
private theorem not_challengeBinding_malleableActScheme :
    ¬ ChallengeBinding (T := fun _ => toyActTypes) (fun _ => malleableActScheme) .pub
        (Adversary := ∀ _ : ℕ, ChalBindAdversary toyActTypes) id (fun _ => True) := by
  intro hsec
  refine not_negligible_const one_ne_zero
    ((hsec (fun _ => toyActChalBindAdversary) trivial).congr fun _ => ?_)
  simpa [Game.advantage_pure_false, Experiment.succProbability] using
    succProbability_toyActChalBindAdversary

/-! ### 4. `ACT-UNLINK`: balance-leaking attack, overdraft/overflow guards, and stalling -/

/-- Distinguisher against `toyActScheme`: issues tokens with balances `10` and `5`, pairs them,
spends `3` on `PairSlot.left`, and reads the leaked `oldBal` field (`5` iff `b = true`). -/
private def leakyBalanceAdversary : UnlinkAdversary toyActTypes :=
  show ProbOracleComp (unlinkReply toyActTypes) Bool from do
    let _ ← ProbOracleComp.query (spec := unlinkReply toyActTypes) (UnlinkQuery.issueStart 1 10 0)
    let _ ← ProbOracleComp.query (spec := unlinkReply toyActTypes) (UnlinkQuery.issueFinish 0 10)
    let _ ← ProbOracleComp.query (spec := unlinkReply toyActTypes) (UnlinkQuery.issueStart 1 5 0)
    let _ ← ProbOracleComp.query (spec := unlinkReply toyActTypes) (UnlinkQuery.issueFinish 1 5)
    let _ ← ProbOracleComp.query (spec := unlinkReply toyActTypes) (UnlinkQuery.pair 0 1)
    let sreq? ← ProbOracleComp.query (spec := unlinkReply toyActTypes)
      (UnlinkQuery.pairSpend 0 .left 1 3)
    match sreq? with
    | some (_, _, _, oldBal) => return decide (oldBal = 5)
    | none => return false

private theorem advantage_leakyBalanceAdversary :
    Experiment.advantage
      (unlinkExperiment toyActScheme leakyBalanceAdversary false)
      (unlinkExperiment toyActScheme leakyBalanceAdversary true) = 1 := by
  have h0 : ProbComp.eval (unlinkExperiment toyActScheme leakyBalanceAdversary false) =
      PMF.pure false := by
    simp [unlinkExperiment, toyActScheme, leakyBalanceAdversary, unlinkOracle,
      ChallengePair.getSlot, ChallengePair.setSlot]
  have h1 : ProbComp.eval (unlinkExperiment toyActScheme leakyBalanceAdversary true) =
      PMF.pure true := by
    simp [unlinkExperiment, toyActScheme, leakyBalanceAdversary, unlinkOracle,
      ChallengePair.getSlot, ChallengePair.setSlot]
  simp [Experiment.advantage, Game.advantage, Game.succProbability, h0, h1]

/-- Boundary witness exercising dual-world balance depletion (`debit = 8 > bal1 = 5`),
`maxCredit = 12` overflow (`8 + 5 > 12`), and concurrent stalling (spending `.right` while `.left`
remains `held`). -/
private def guardsAndStallingWitness : UnlinkAdversary toyActTypes :=
  show ProbOracleComp (unlinkReply toyActTypes) Bool from do
    let _ ← ProbOracleComp.query (spec := unlinkReply toyActTypes) (UnlinkQuery.issueStart 1 10 0)
    let _ ← ProbOracleComp.query (spec := unlinkReply toyActTypes) (UnlinkQuery.issueFinish 0 10)
    let _ ← ProbOracleComp.query (spec := unlinkReply toyActTypes) (UnlinkQuery.issueStart 1 5 0)
    let _ ← ProbOracleComp.query (spec := unlinkReply toyActTypes) (UnlinkQuery.issueFinish 1 5)
    let _ ← ProbOracleComp.query (spec := unlinkReply toyActTypes) (UnlinkQuery.pair 0 1)
    let over? ← ProbOracleComp.query (spec := unlinkReply toyActTypes)
      (UnlinkQuery.pairSpend 0 .left 1 8)
    let spL? ← ProbOracleComp.query (spec := unlinkReply toyActTypes)
      (UnlinkQuery.pairSpend 0 .left 2 2)
    let finOver ← ProbOracleComp.query (spec := unlinkReply toyActTypes)
      (UnlinkQuery.pairFinalize 0 .left 5)
    let spR? ← ProbOracleComp.query (spec := unlinkReply toyActTypes)
      (UnlinkQuery.pairSpend 0 .right 3 1)
    return over?.isNone && spL?.isSome && !finOver && spR?.isSome

private theorem guardsAndStallingWitness_holds (b : Bool) :
    ProbComp.eval (unlinkExperiment toyActScheme guardsAndStallingWitness b) = PMF.pure true := by
  cases b <;>
    simp [unlinkExperiment, toyActScheme, guardsAndStallingWitness, unlinkOracle,
      ChallengePair.getSlot, ChallengePair.setSlot]

end CslibFrontierTests.Crypto.AnonymousTokenACT
