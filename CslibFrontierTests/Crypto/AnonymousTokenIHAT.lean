/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.AnonymousToken.IHAT

/-!
# Regressions and boundary witnesses for abstract IHAT games

Exercises `Cslib.Crypto.AnonymousToken.IHAT` through an ordinary module import:
* a concrete `toyScheme` satisfying modular `IHAT.Scheme.Correct` (`IssueCorrect` +
  `RedeemCorrect`) and `IHAT.Scheme.NullifierDeterministic`;
* a concrete `IHAT-OMUF` forger winning with probability `1` on an accepting scheme, paired with
  boundary rejections for duplicate nullifiers, empty Anchor Sets, and `maxShows = 0`;
* a concrete `IHAT-ChalBind` MitM adversary winning with probability `1` on a challenge-malleable
  scheme sharing the same `Types` interface;
* a concrete `IHAT-UNLINK` distinguisher achieving advantage `1` on an issuer-leaking scheme, plus
  admissibility-guard witnesses showing split-view Anchor Set probes (`pk ∉ anchors`) and
  out-of-range `showIndex ≥ maxShows` probes are rejected with zero advantage even on that leaky
  scheme;
* an idealized `RedeemDistIndep` scheme instantiating
  `advantage_unlinkExperiment_eq_zero_of_redeemDistIndep`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.AnonymousTokenIHAT

open Cslib Cslib.Crypto Cslib.Crypto.AnonymousToken.IHAT Cslib.Probability

/-! ### 1. Honest scheme satisfying modular `Correct` and `NullifierDeterministic` -/

/-- Carrier types for the deterministic toy IHAT scheme. -/
private abbrev toyTypes : Types where
  PK := ℕ
  SK := ℕ
  Context := ℕ
  Challenge := ℕ
  Nullifier := ℕ × ℕ × ℕ × ℕ
  PendingToken := ℕ
  Token := ℕ × ℕ
  IssueRequest := ℕ
  IssueResponse := ℕ × ℕ
  RedeemRequest := ℕ × ℕ × ℕ × ℕ × ℕ

/-- Simple deterministic toy IHAT scheme: `Token := (pk, ctxIss)`, `RedeemRequest := (pk, ctxIss,
ctxRed, chal, showIndex)`, `Nullifier := (pk, ctxIss, ctxRed, showIndex)`. -/
private def toyScheme : Scheme toyTypes where
  keyGen := pure ⟨1, 1⟩
  issueReq ctxIss := pure (ctxIss, ctxIss)
  issueResp sk _req ctxIss := pure (some (sk, ctxIss))
  finalizeIssue pend pk ctxIss resp :=
    if pend = ctxIss ∧ resp = (pk, ctxIss) then some (pk, ctxIss) else none
  redeemReq tok params showIndex :=
    if validAnchorSet params.anchors = true ∧ tok.1 ∈ params.anchors ∧
        tok.2 = params.ctxIss ∧ showIndex < params.maxShows
    then pure (some (tok.1, params.ctxIss, params.ctxRed, params.chal, showIndex))
    else pure none
  verifyRedeem params rreq :=
    let (pk, cIss, cRed, ch, idx) := rreq
    if validAnchorSet params.anchors = true ∧ pk ∈ params.anchors ∧
        cIss = params.ctxIss ∧ cRed = params.ctxRed ∧ ch = params.chal ∧ idx < params.maxShows
    then some (pk, cIss, cRed, idx)
    else none

private theorem toyScheme_honestIssue_eq {kp ctxIss tok}
    (hiss : toyScheme.HonestIssue kp ctxIss tok) :
    kp = ⟨1, 1⟩ ∧ tok = (1, ctxIss) := by
  cases hiss with
  | intro hkey hreq hresp hfin =>
    simp only [toyScheme, ProbComp.eval_pure, PMF.mem_support_pure_iff,
      Prod.mk.injEq, Option.some.injEq] at hkey hreq hresp
    rcases hreq with ⟨rfl, rfl⟩
    subst hkey hresp
    simp only [toyScheme, and_self, ↓reduceIte, Option.some.injEq] at hfin
    exact ⟨rfl, hfin.symm⟩

private theorem toyScheme_issueCorrect : toyScheme.IssueCorrect where
  issueResp_isSome _ _ hresp := by
    simp only [toyScheme, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hresp
    exact ⟨_, hresp⟩
  finalizeIssue_isSome {kp ctxIss pending req resp} hkey hreq hresp := by
    simp only [toyScheme, ProbComp.eval_pure, PMF.mem_support_pure_iff,
      Prod.mk.injEq, Option.some.injEq] at hkey hreq hresp
    rcases hreq with ⟨rfl, rfl⟩
    subst hkey hresp
    exact ⟨(1, req), by simp [toyScheme]⟩

private theorem toyScheme_redeemCorrect : toyScheme.RedeemCorrect where
  redeemReq_isSome hiss hval hrreq := by
    obtain ⟨rfl, rfl⟩ := toyScheme_honestIssue_eq hiss
    have hcond :
        validAnchorSet _ = true ∧ (1 : ℕ) ∈ _ ∧ _ = _ ∧ _ < _ :=
      ⟨hval.validAnchors, hval.issuer_mem, hval.ctxIss_eq.symm, hval.showIndex_lt⟩
    simp only [toyScheme, hcond, and_self, ↓reduceIte,
      ProbComp.eval_pure, PMF.mem_support_pure_iff] at hrreq
    exact ⟨_, hrreq⟩
  verifyRedeem_isSome {kp ctxIss tok params showIndex rreq} hiss hval hrreq := by
    obtain ⟨rfl, rfl⟩ := toyScheme_honestIssue_eq hiss
    have hcond :
        validAnchorSet params.anchors = true ∧ (1 : ℕ) ∈ params.anchors ∧
          ctxIss = params.ctxIss ∧ showIndex < params.maxShows :=
      ⟨hval.validAnchors, hval.issuer_mem, hval.ctxIss_eq.symm, hval.showIndex_lt⟩
    simp only [toyScheme, hcond, and_self, ↓reduceIte,
      ProbComp.eval_pure, PMF.mem_support_pure_iff, Option.some.injEq] at hrreq
    subst hrreq
    exact ⟨(1, params.ctxIss, params.ctxRed, showIndex),
      by simp [toyScheme, hval.validAnchors, hval.issuer_mem, hval.showIndex_lt]⟩

private theorem toyScheme_correct : toyScheme.Correct :=
  ⟨toyScheme_issueCorrect, toyScheme_redeemCorrect⟩

private theorem toyScheme_nullifierDeterministic : toyScheme.NullifierDeterministic := by
  intro tok p₁ p₂ showIndex rreq₁ rreq₂ nf₁ nf₂ hci hcr hr₁ hr₂ hv₁ hv₂
  simp only [toyScheme] at hr₁ hr₂ hv₁ hv₂
  split_ifs at hr₁ with h1
  · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Option.some.injEq] at hr₁
    subst hr₁
    split_ifs at hr₂ with h2
    · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Option.some.injEq] at hr₂
      subst hr₂
      split_ifs at hv₁ with hv1'
      · split_ifs at hv₂ with hv2'
        · simp only [Option.some.injEq] at hv₁ hv₂
          subst hv₁ hv₂
          simp [hci, hcr]
    · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, reduceCtorEq] at hr₂
  · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, reduceCtorEq] at hr₁

/-! ### 2. `IHAT-OMUF` satisfiability and boundary guards -/

/-- Forger making 0 issuance queries and submitting one forged redemption on `toyScheme`. -/
private def toyOmufForger : OmufAdversary toyTypes 1 :=
  fun pks =>
    pure
      { anchors := [pks ⟨0, by omega⟩]
        ctxIss := 0
        ctxRed := 0
        maxShows := 1
        redemptions := [⟨(pks ⟨0, by omega⟩, 0, 0, 42, 0), 42⟩] }

private theorem succProbability_toyOmufForger :
    Experiment.succProbability (omufExperiment toyScheme 1 toyOmufForger) = 1 := by
  have heval : ProbComp.eval (omufExperiment toyScheme 1 toyOmufForger) = PMF.pure true := by
    simp [omufExperiment, sampleKeyPairs, toyScheme, toyOmufForger, omufAccept,
      OmufOutput.redeemParams, allHonestAnchors, validAnchorSet,
      OmufState.budgetOn, OmufState.issuedCount]
  simp [Experiment.succProbability, Game.succProbability, heval]

/-- Boundary check: duplicate nullifiers are rejected even when `redemptions.length > 0`. -/
private theorem omufAccept_rejects_duplicate_nullifiers :
    omufAccept toyScheme (fun _ : Fin 1 => (1 : ℕ)) ⟨[]⟩
      { anchors := [1]
        ctxIss := 0
        ctxRed := 0
        maxShows := 1
        redemptions := [⟨(1, 0, 0, 1, 0), 1⟩, ⟨(1, 0, 0, 2, 0), 2⟩] } = false := by
  decide

/-- Boundary check: `maxShows = 0` and empty Anchor Sets are rejected. -/
private theorem omufAccept_rejects_zero_maxShows_and_empty_anchors :
    omufAccept toyScheme (fun _ : Fin 1 => (1 : ℕ)) ⟨[]⟩
        { anchors := [1], ctxIss := 0, ctxRed := 0, maxShows := 0,
          redemptions := [⟨(1, 0, 0, 1, 0), 1⟩] } = false ∧
      omufAccept toyScheme (fun _ : Fin 1 => (1 : ℕ)) ⟨[]⟩
        { anchors := [], ctxIss := 0, ctxRed := 0, maxShows := 1,
          redemptions := [⟨(1, 0, 0, 1, 0), 1⟩] } = false := by
  decide

/-! ### 3. `IHAT-ChalBind` satisfiability on a challenge-malleable scheme -/

/-- Scheme identical to `toyScheme` except `verifyRedeem` ignores `params.chal`
(challenge-malleable), reusing the exact same `toyTypes` interface. -/
private def malleableScheme : Scheme toyTypes :=
  { toyScheme with
    verifyRedeem := fun params rreq =>
      let (pk, cIss, cRed, _ch, idx) := rreq
      if validAnchorSet params.anchors = true ∧ pk ∈ params.anchors ∧
          cIss = params.ctxIss ∧ cRed = params.ctxRed ∧ idx < params.maxShows
      then some (pk, cIss, cRed, idx)
      else none }

/-- MitM relayer triggers one honest client issuance and redemption for `chal = 1`, then replays
the exact same redemption request under `chal = 2`. -/
private def toyChalBindAdversary : ChalBindAdversary toyTypes 1 :=
  fun pks =>
    show ProbOracleComp (chalBindReply toyTypes (N := 1)) _ from do
      let _ ← ProbOracleComp.query (spec := chalBindReply toyTypes (N := 1))
        (ChalBindQuery.clientIssue ⟨0, by omega⟩ 0)
      let rreq? ← ProbOracleComp.query (spec := chalBindReply toyTypes (N := 1))
        (ChalBindQuery.clientRedeem 0 [pks ⟨0, by omega⟩] 0 1 0 1)
      let rreq := rreq?.getD (0, 0, 0, 0, 0)
      return
        { params := ⟨[pks ⟨0, by omega⟩], 0, 0, 2, 1⟩
          req := rreq }

private theorem succProbability_toyChalBindAdversary :
    Experiment.succProbability
      (chalBindExperiment malleableScheme 1 toyChalBindAdversary) = 1 := by
  have heval :
      ProbComp.eval (chalBindExperiment malleableScheme 1 toyChalBindAdversary) =
        PMF.pure true := by
    simp [chalBindExperiment, sampleKeyPairs, malleableScheme, toyScheme, toyChalBindAdversary,
      chalBindOracle, chalBindAccept, allHonestAnchors, validAnchorSet]
  simp [Experiment.succProbability, Game.succProbability, heval]

/-! ### 4. `IHAT-UNLINK`: issuer-leaking attack, admissibility guards, and idealized perfection -/

/-- Distinguisher against `toyScheme`: issues tokens under Anchors `1` and `2`, challenges on
`anchors = [1, 2]`, and checks whether the returned redemption exposes Anchor `2`. -/
private def leakyIssuerAdversary : UnlinkAdversary toyTypes :=
  show ProbOracleComp (unlinkReply toyTypes) Bool from do
    let (pid0, _) ← ProbOracleComp.query (spec := unlinkReply toyTypes)
      (UnlinkQuery.issueStart 1 0)
    let _ ← ProbOracleComp.query (spec := unlinkReply toyTypes)
      (UnlinkQuery.issueFinish pid0 (1, 0))
    let (pid1, _) ← ProbOracleComp.query (spec := unlinkReply toyTypes)
      (UnlinkQuery.issueStart 2 0)
    let _ ← ProbOracleComp.query (spec := unlinkReply toyTypes)
      (UnlinkQuery.issueFinish pid1 (2, 0))
    let rreq? ← ProbOracleComp.query (spec := unlinkReply toyTypes)
      (UnlinkQuery.challenge 0 1 [1, 2] 0 7 0 0 1)
    return match rreq? with
      | some (pk, _, _, _, _) => decide (pk = 2)
      | none => false

private theorem advantage_leakyIssuerAdversary :
    Experiment.advantage
      (unlinkExperiment toyScheme leakyIssuerAdversary false)
      (unlinkExperiment toyScheme leakyIssuerAdversary true) = 1 := by
  have h0 : ProbComp.eval (unlinkExperiment toyScheme leakyIssuerAdversary false) =
      PMF.pure false := by
    simp only [unlinkExperiment, leakyIssuerAdversary, ProbOracleComp.runState_bind,
      ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind,
      StateT.run_pure]
    simp [StateT.run, unlinkOracle, toyScheme, challengeAdmissible, validAnchorSet,
      preservesChallengePattern]
  have h1 : ProbComp.eval (unlinkExperiment toyScheme leakyIssuerAdversary true) =
      PMF.pure true := by
    simp only [unlinkExperiment, leakyIssuerAdversary, ProbOracleComp.runState_bind,
      ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind,
      StateT.run_pure]
    simp [StateT.run, unlinkOracle, toyScheme, challengeAdmissible, validAnchorSet,
      preservesChallengePattern]
  simp [Experiment.advantage, Game.advantage, Game.succProbability, h0, h1]

/-- Boundary witness: split-view Anchor Set probe (`anchors = [1]`, excluding Anchor `2`) and
out-of-range `showIndex ≥ maxShows` probe both return `none` and yield `0` advantage even on
`toyScheme`. -/
private def splitViewAndRangeProbeAdversary : UnlinkAdversary toyTypes :=
  show ProbOracleComp (unlinkReply toyTypes) Bool from do
    let (pid0, _) ← ProbOracleComp.query (spec := unlinkReply toyTypes)
      (UnlinkQuery.issueStart 1 0)
    let _ ← ProbOracleComp.query (spec := unlinkReply toyTypes)
      (UnlinkQuery.issueFinish pid0 (1, 0))
    let (pid1, _) ← ProbOracleComp.query (spec := unlinkReply toyTypes)
      (UnlinkQuery.issueStart 2 0)
    let _ ← ProbOracleComp.query (spec := unlinkReply toyTypes)
      (UnlinkQuery.issueFinish pid1 (2, 0))
    let rSplit? ← ProbOracleComp.query (spec := unlinkReply toyTypes)
      (UnlinkQuery.challenge 0 1 [1] 0 7 0 0 1)
    let rRange? ← ProbOracleComp.query (spec := unlinkReply toyTypes)
      (UnlinkQuery.challenge 0 1 [1, 2] 0 7 0 1 1)
    return rSplit?.isSome || rRange?.isSome

private theorem advantage_splitViewAndRangeProbe_zero :
    Experiment.advantage
      (unlinkExperiment toyScheme splitViewAndRangeProbeAdversary false)
      (unlinkExperiment toyScheme splitViewAndRangeProbeAdversary true) = 0 := by
  have h0 : ProbComp.eval (unlinkExperiment toyScheme splitViewAndRangeProbeAdversary false) =
      PMF.pure false := by
    simp only [unlinkExperiment, splitViewAndRangeProbeAdversary, ProbOracleComp.runState_bind,
      ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind,
      StateT.run_pure]
    simp [StateT.run, unlinkOracle, toyScheme, challengeAdmissible, validAnchorSet,
      preservesChallengePattern]
  have h1 : ProbComp.eval (unlinkExperiment toyScheme splitViewAndRangeProbeAdversary true) =
      PMF.pure false := by
    simp only [unlinkExperiment, splitViewAndRangeProbeAdversary, ProbOracleComp.runState_bind,
      ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind,
      StateT.run_pure]
    simp [StateT.run, unlinkOracle, toyScheme, challengeAdmissible, validAnchorSet,
      preservesChallengePattern]
  simp [Experiment.advantage, h0, h1]

/-- Carrier types for the idealized perfectly unlinkable scheme. -/
private abbrev idealUnlinkTypes : Types where
  PK := ℕ
  SK := ℕ
  Context := ℕ
  Challenge := ℕ
  Nullifier := ℕ
  PendingToken := Unit
  Token := Unit
  IssueRequest := Unit
  IssueResponse := Unit
  RedeemRequest := Unit

/-- Idealized perfectly unlinkable scheme whose `redeemReq` depends only on public inputs. -/
private def idealUnlinkScheme : Scheme idealUnlinkTypes where
  keyGen := pure ⟨0, 0⟩
  issueReq _ := pure ((), ())
  issueResp _ _ _ := pure (some ())
  finalizeIssue _ _ _ _ := some ()
  redeemReq _ _ _ := pure (some ())
  verifyRedeem _ _ := some 0

private theorem advantage_idealUnlinkScheme_zero (A : UnlinkAdversary idealUnlinkTypes) :
    Experiment.advantage (unlinkExperiment idealUnlinkScheme A false)
      (unlinkExperiment idealUnlinkScheme A true) = 0 :=
  advantage_unlinkExperiment_eq_zero_of_redeemDistIndep idealUnlinkScheme
    (fun _ _ _ _ _ _ _ => rfl) A

end CslibFrontierTests.Crypto.AnonymousTokenIHAT
