/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.AnonymousToken.ACT

/-!
# Regressions and boundary witnesses for abstract ACT games

Exercises `Cslib.Crypto.AnonymousToken.ACT` through an ordinary module import:
* a concrete `toyActScheme` satisfying `ACT.Scheme.Correct`;
* a concrete `ACT-CONS` forger winning with probability `1` on an unsound scheme, paired with
  double-spend rejection and one-shot `refund` handle checks;
* a concrete `ACT-ChalBind` MitM adversary winning with probability `1` on a challenge-ignoring
  scheme (mirroring missing per-spend challenge binding);
* a concrete `ACT-UNLINK` balance-leaking distinguisher achieving advantage `1`, paired with
  dual-world balance-depletion (`debit > min(bal₀, bal₁)`), `maxCredit` overflow, and concurrent
  `HeldForUpdate` stalling witnesses.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.AnonymousTokenACT

open Cslib Cslib.Crypto Cslib.Crypto.AnonymousToken.ACT Cslib.Probability

/-! ### 1. Honest ACT scheme satisfying `ACT.Scheme.Correct` -/

/-- Simple deterministic toy ACT scheme with `maxCredit = 12`:
`Token := (bal, nf)`, `PendingSpend := remBal`, `SpendRequest := (nf, debit, chal, oldBal)`. -/
private def toyActScheme :
    Scheme ℕ ℕ ℕ ℕ ℕ ℕ ℕ (ℕ × ℕ) ℕ ℕ ℕ ℕ (ℕ × ℕ × ℕ × ℕ) ℕ where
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

private theorem toyActScheme_correct : toyActScheme.Correct := by
  intro kt hkt ctxIss chal c₀ debit refund hc0_pos hc0_le hd_pos hd_le hcap
    ireq? hireq
  simp only [toyActScheme] at hc0_le hcap hkt hireq
  simp only [hc0_pos, hc0_le, and_self, ↓reduceIte, ProbComp.eval_pure,
    PMF.mem_support_pure_iff] at hkt hireq
  subst hkt hireq
  refine ⟨c₀, c₀, rfl, ?_⟩
  intro iresp? hiresp
  simp only [toyActScheme, hc0_pos, hc0_le, and_self, ↓reduceIte,
    ProbComp.eval_pure, PMF.mem_support_pure_iff] at hiresp
  subst hiresp
  refine ⟨c₀, rfl, (c₀, c₀), by simp [toyActScheme], rfl, ?_⟩
  intro sreq? hsreq
  simp only [toyActScheme, hd_pos, hd_le, and_self, ↓reduceIte,
    ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsreq
  subst hsreq
  refine ⟨c₀ - debit, (c₀, debit, chal, c₀), rfl, ⟨c₀, debit, debit⟩,
    by simp [toyActScheme, hd_pos], rfl, ?_⟩
  intro sresp? hsresp
  simp only [toyActScheme, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsresp
  subst hsresp
  exact ⟨refund, rfl, rfl, (c₀ - debit + refund, c₀ - debit + refund + 100),
    by simp [toyActScheme, hcap], rfl⟩

/-! ### 2. `ACT-CONS`: forger satisfiability, double-spend rejection, and one-shot refunds -/

private abbrev ToyConsSpec :=
  consReply ℕ ℕ ℕ (Context := ℕ) (Challenge := ℕ) (IssueRequest := ℕ)
    (SpendRequest := ℕ × ℕ × ℕ × ℕ)

/-- Forger making 0 issuances and submitting one forged spend of 5 credits on `toyActScheme`. -/
private def toyConsForger : ConsAdversary ℕ ℕ ℕ ℕ ℕ ℕ ℕ (ℕ × ℕ × ℕ × ℕ) ℕ :=
  fun _pk _vk =>
    show ProbOracleComp ToyConsSpec Unit from do
      let _ ← ProbOracleComp.query (spec := ToyConsSpec) (ConsQuery.spend (99, 5, 1, 5) 0 1)
      return ()

private theorem succProbability_toyConsForger :
    Experiment.succProbability (consExperiment toyActScheme .pub toyConsForger) = 1 := by
  have heval : ProbComp.eval (consExperiment toyActScheme .pub toyConsForger) = PMF.pure true := by
    simp only [consExperiment, toyConsForger, ProbOracleComp.runState_bind,
      ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind,
      StateT.run_pure]
    simp [StateT.run, consOracle, toyActScheme, consAccept,
      ConsState.totalIssued, ConsState.totalSpent, ConsState.totalRefunded, sumForCtx]
  simp [Experiment.succProbability, Game.succProbability, heval]

/-- Honest client adversary issuing 10 credits, spending 4 twice with the SAME nullifier (second
rejected), and calling `refund` twice on `rid = 0` (second rejected): conservation holds
(`4 ≤ 10 + 2`) so winning probability is `0`. -/
private def doubleSpendAndDoubleRefundAdversary :
    ConsAdversary ℕ ℕ ℕ ℕ ℕ ℕ ℕ (ℕ × ℕ × ℕ × ℕ) ℕ :=
  fun _pk _vk =>
    show ProbOracleComp ToyConsSpec Unit from do
      let _ ← ProbOracleComp.query (spec := ToyConsSpec) (ConsQuery.issue 10 10 0)
      let _ ← ProbOracleComp.query (spec := ToyConsSpec) (ConsQuery.spend (10, 4, 1, 10) 0 1)
      let _ ← ProbOracleComp.query (spec := ToyConsSpec) (ConsQuery.spend (10, 4, 2, 10) 0 2)
      let _ ← ProbOracleComp.query (spec := ToyConsSpec) (ConsQuery.refund 0 2)
      let _ ← ProbOracleComp.query (spec := ToyConsSpec) (ConsQuery.refund 0 2)
      return ()

private theorem succProbability_doubleSpendAndDoubleRefund_zero :
    Experiment.succProbability
      (consExperiment toyActScheme .priv doubleSpendAndDoubleRefundAdversary) = 0 := by
  have heval :
      ProbComp.eval (consExperiment toyActScheme .priv doubleSpendAndDoubleRefundAdversary) =
        PMF.pure false := by
    simp only [consExperiment, doubleSpendAndDoubleRefundAdversary, ProbOracleComp.runState_bind,
      ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind,
      StateT.run_pure]
    simp [StateT.run, consOracle, toyActScheme, consAccept, ConsState.totalIssued,
      ConsState.totalSpent, ConsState.totalRefunded, sumForCtx]
  simp [Experiment.succProbability, Game.succProbability, heval]

/-! ### 3. `ACT-ChalBind`: MitM challenge-hijack witness on a challenge-ignoring scheme -/

/-- ACT scheme ignoring `chal` inside `verifySpend` (modeling missing per-spend challenge
binding). -/
private def malleableActScheme :
    Scheme ℕ ℕ ℕ ℕ ℕ ℕ ℕ (ℕ × ℕ) ℕ ℕ ℕ ℕ (ℕ × ℕ × ℕ × ℕ) ℕ :=
  { toyActScheme with
    verifySpend := fun _vk sreq _ctxIss _chal =>
      let (nf, debit, _ch, _oldBal) := sreq
      if 0 < debit then some ⟨nf, debit, debit⟩ else none }

private abbrev ToyActChalBindSpec :=
  chalBindReply ℕ ℕ ℕ (ℕ × ℕ × ℕ × ℕ) ℕ (Context := ℕ) (Challenge := ℕ)

/-- MitM relayer triggers an honest client spend for `chal = 1`, then replays `sreq` under
`chal = 2`. -/
private def toyActChalBindAdversary :
    ChalBindAdversary ℕ ℕ ℕ ℕ ℕ ℕ ℕ (ℕ × ℕ × ℕ × ℕ) ℕ :=
  fun _pk _vk =>
    show ProbOracleComp ToyActChalBindSpec _ from do
      let _ ← ProbOracleComp.query (spec := ToyActChalBindSpec)
        (ChalBindQuery.clientIssue 10 0)
      let sp? ← ProbOracleComp.query (spec := ToyActChalBindSpec)
        (ChalBindQuery.clientSpend 0 1 3)
      let sreq := match sp? with | some (_, req) => req | none => (0, 0, 0, 0)
      return { req := sreq, ctxIss := 0, chal := 2 }

private theorem succProbability_toyActChalBindAdversary :
    Experiment.succProbability
      (chalBindExperiment malleableActScheme .pub toyActChalBindAdversary) = 1 := by
  have heval :
      ProbComp.eval (chalBindExperiment malleableActScheme .pub toyActChalBindAdversary) =
        PMF.pure true := by
    simp [chalBindExperiment, malleableActScheme, toyActScheme, toyActChalBindAdversary,
      chalBindOracle, chalBindAccept]
  simp [Experiment.succProbability, Game.succProbability, heval]

/-! ### 4. `ACT-UNLINK`: balance-leaking attack, overdraft/overflow guards, and stalling -/

private abbrev ToyActUnlinkSpec :=
  unlinkReply ℕ (ℕ × ℕ × ℕ × ℕ) (PK := ℕ) (Context := ℕ) (Challenge := ℕ)
    (IssueResponse := ℕ) (SpendResponse := ℕ)

/-- Distinguisher against `toyActScheme`: issues tokens with balances `10` and `5`, pairs them,
spends `3` on `PairSlot.left`, and reads the leaked `oldBal` field (`5` iff `b = true`). -/
private def leakyBalanceAdversary :
    UnlinkAdversary ℕ ℕ ℕ ℕ ℕ (ℕ × ℕ × ℕ × ℕ) ℕ :=
  show ProbOracleComp ToyActUnlinkSpec Bool from do
    let _ ← ProbOracleComp.query (spec := ToyActUnlinkSpec) (UnlinkQuery.issueStart 1 10 0)
    let _ ← ProbOracleComp.query (spec := ToyActUnlinkSpec) (UnlinkQuery.issueFinish 0 10)
    let _ ← ProbOracleComp.query (spec := ToyActUnlinkSpec) (UnlinkQuery.issueStart 1 5 0)
    let _ ← ProbOracleComp.query (spec := ToyActUnlinkSpec) (UnlinkQuery.issueFinish 1 5)
    let _ ← ProbOracleComp.query (spec := ToyActUnlinkSpec) (UnlinkQuery.pair 0 1)
    let sreq? ← ProbOracleComp.query (spec := ToyActUnlinkSpec)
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
private def guardsAndStallingWitness :
    UnlinkAdversary ℕ ℕ ℕ ℕ ℕ (ℕ × ℕ × ℕ × ℕ) ℕ :=
  show ProbOracleComp ToyActUnlinkSpec Bool from do
    let _ ← ProbOracleComp.query (spec := ToyActUnlinkSpec) (UnlinkQuery.issueStart 1 10 0)
    let _ ← ProbOracleComp.query (spec := ToyActUnlinkSpec) (UnlinkQuery.issueFinish 0 10)
    let _ ← ProbOracleComp.query (spec := ToyActUnlinkSpec) (UnlinkQuery.issueStart 1 5 0)
    let _ ← ProbOracleComp.query (spec := ToyActUnlinkSpec) (UnlinkQuery.issueFinish 1 5)
    let _ ← ProbOracleComp.query (spec := ToyActUnlinkSpec) (UnlinkQuery.pair 0 1)
    let over? ← ProbOracleComp.query (spec := ToyActUnlinkSpec)
      (UnlinkQuery.pairSpend 0 .left 1 8)
    let spL? ← ProbOracleComp.query (spec := ToyActUnlinkSpec)
      (UnlinkQuery.pairSpend 0 .left 2 2)
    let finOver ← ProbOracleComp.query (spec := ToyActUnlinkSpec)
      (UnlinkQuery.pairFinalize 0 .left 5)
    let spR? ← ProbOracleComp.query (spec := ToyActUnlinkSpec)
      (UnlinkQuery.pairSpend 0 .right 3 1)
    return over?.isNone && spL?.isSome && !finOver && spR?.isSome

private theorem guardsAndStallingWitness_holds (b : Bool) :
    ProbComp.eval (unlinkExperiment toyActScheme guardsAndStallingWitness b) = PMF.pure true := by
  cases b <;>
    simp [unlinkExperiment, toyActScheme, guardsAndStallingWitness, unlinkOracle,
      ChallengePair.getSlot, ChallengePair.setSlot]

end CslibFrontierTests.Crypto.AnonymousTokenACT
