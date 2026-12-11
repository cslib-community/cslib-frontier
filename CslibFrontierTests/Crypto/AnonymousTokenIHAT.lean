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
* a concrete `toyScheme` satisfying `IHAT.Scheme.Correct` and `IHAT.Scheme.NullifierDeterministic`;
* a concrete `IHAT-OMUF` forger winning with probability `1` on an accepting scheme, paired with
  boundary rejections for duplicate nullifiers, empty Anchor Sets, and `maxShows = 0`;
* a concrete `IHAT-ChalBind` MitM adversary winning with probability `1` on a challenge-malleable
  scheme;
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

/-! ### 1. Honest scheme satisfying `Correct` and `NullifierDeterministic` -/

/-- Simple deterministic toy IHAT scheme: `Token := (pk, ctxIss)`, `RedeemRequest := (pk, ctxIss,
ctxRed, chal, showIndex)`, `Nullifier := (pk, ctxIss, ctxRed, showIndex)`. -/
private def toyScheme :
    Scheme ℕ ℕ ℕ ℕ (ℕ × ℕ × ℕ × ℕ) ℕ (ℕ × ℕ) ℕ (ℕ × ℕ) (ℕ × ℕ × ℕ × ℕ × ℕ) where
  keyGen := pure ⟨1, 1⟩
  issueReq ctxIss := pure (ctxIss, ctxIss)
  issueResp sk _req ctxIss := pure (some (sk, ctxIss))
  finalizeIssue pend pk ctxIss resp :=
    if pend = ctxIss ∧ resp = (pk, ctxIss) then some (pk, ctxIss) else none
  redeemReq tok anchors ctxIss ctxRed chal showIndex maxShows :=
    if validAnchorSet anchors = true ∧ tok.1 ∈ anchors ∧ tok.2 = ctxIss ∧ showIndex < maxShows
    then pure (some (tok.1, ctxIss, ctxRed, chal, showIndex))
    else pure none
  verifyRedeem anchors rreq ctxIss ctxRed chal maxShows :=
    let (pk, cIss, cRed, ch, idx) := rreq
    if validAnchorSet anchors = true ∧ pk ∈ anchors ∧ cIss = ctxIss ∧ cRed = ctxRed ∧
        ch = chal ∧ idx < maxShows
    then some (pk, cIss, cRed, idx)
    else none

private theorem toyScheme_correct : toyScheme.Correct := by
  intro kp hkp ctxIss ctxRed chal anchors showIndex maxShows hval hmem hlt p hp resp? hresp
  simp only [toyScheme, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkp hp hresp
  subst hkp hp hresp
  refine ⟨(1, ctxIss), rfl, (1, ctxIss), by simp [toyScheme], ?_⟩
  intro rreq? hrreq
  simp only [toyScheme, hval, hmem, hlt, and_self, ↓reduceIte,
    ProbComp.eval_pure, PMF.mem_support_pure_iff] at hrreq
  subst hrreq
  exact ⟨(1, ctxIss, ctxRed, chal, showIndex), (1, ctxIss, ctxRed, showIndex), rfl,
    by simp [toyScheme, hval, hmem, hlt]⟩

private theorem toyScheme_nullifierDeterministic : toyScheme.NullifierDeterministic := by
  intro tok ctxIss ctxRed showIndex anchors₁ anchors₂ chal₁ chal₂ maxShows₁ maxShows₂
    rreq₁ rreq₂ nf₁ nf₂ hr₁ hr₂ hv₁ hv₂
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
          exact hv₁.symm.trans hv₂
    · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, reduceCtorEq] at hr₂
  · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, reduceCtorEq] at hr₁

/-! ### 2. `IHAT-OMUF` satisfiability and boundary guards -/

/-- Forger making 0 issuance queries and submitting one forged redemption on `toyScheme`. -/
private def toyOmufForger :
    OmufAdversary 1 ℕ ℕ ℕ ℕ (ℕ × ℕ) (ℕ × ℕ × ℕ × ℕ × ℕ) :=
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
      validAnchorSet, OmufState.budgetOn, OmufState.issuedCount]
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

/-- Scheme identical to `toyScheme` except `verifyRedeem` ignores `chal` (challenge-malleable). -/
private def malleableScheme :
    Scheme ℕ ℕ ℕ ℕ (ℕ × ℕ × ℕ × ℕ) ℕ (ℕ × ℕ) ℕ (ℕ × ℕ) (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  { toyScheme with
    verifyRedeem := fun anchors rreq ctxIss ctxRed _chal maxShows =>
      let (pk, cIss, cRed, _ch, idx) := rreq
      if validAnchorSet anchors = true ∧ pk ∈ anchors ∧ cIss = ctxIss ∧ cRed = ctxRed ∧
          idx < maxShows
      then some (pk, cIss, cRed, idx)
      else none }

private abbrev ToyChalBindSpec :=
  chalBindReply ℕ (ℕ × ℕ) (ℕ × ℕ × ℕ × ℕ × ℕ) (N := 1) (PK := ℕ) (Context := ℕ) (Challenge := ℕ)

/-- MitM relayer triggers one honest client issuance and redemption for `chal = 1`, then replays
the exact same redemption request under `chal = 2`. -/
private def toyChalBindAdversary :
    ChalBindAdversary 1 ℕ ℕ ℕ ℕ (ℕ × ℕ) (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  fun pks =>
    show ProbOracleComp ToyChalBindSpec _ from do
      let _ ← ProbOracleComp.query (spec := ToyChalBindSpec)
        (ChalBindQuery.clientIssue ⟨0, by omega⟩ 0)
      let rreq? ← ProbOracleComp.query (spec := ToyChalBindSpec)
        (ChalBindQuery.clientRedeem 0 [pks ⟨0, by omega⟩] 0 1 0 1)
      let rreq := rreq?.getD (0, 0, 0, 0, 0)
      return
        { anchors := [pks ⟨0, by omega⟩]
          ctxIss := 0
          ctxRed := 0
          chal := 2
          maxShows := 1
          req := rreq }

private theorem succProbability_toyChalBindAdversary :
    Experiment.succProbability
      (chalBindExperiment malleableScheme 1 toyChalBindAdversary) = 1 := by
  have heval :
      ProbComp.eval (chalBindExperiment malleableScheme 1 toyChalBindAdversary) =
        PMF.pure true := by
    simp [chalBindExperiment, sampleKeyPairs, malleableScheme, toyScheme, toyChalBindAdversary,
      chalBindOracle, chalBindAccept, validAnchorSet]
  simp [Experiment.succProbability, Game.succProbability, heval]

/-! ### 4. `IHAT-UNLINK`: issuer-leaking attack, admissibility guards, and idealized perfection -/

private abbrev ToyUnlinkSpec :=
  unlinkReply ℕ (ℕ × ℕ × ℕ × ℕ × ℕ) (PK := ℕ) (Context := ℕ) (Challenge := ℕ)
    (IssueResponse := ℕ × ℕ)

/-- Distinguisher against `toyScheme`: issues tokens under Anchors `1` and `2`, challenges on
`anchors = [1, 2]`, and checks whether the returned redemption exposes Anchor `2`. -/
private def leakyIssuerAdversary :
    UnlinkAdversary ℕ ℕ ℕ ℕ (ℕ × ℕ) (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  show ProbOracleComp ToyUnlinkSpec Bool from do
    let (pid0, _) ← ProbOracleComp.query (spec := ToyUnlinkSpec) (UnlinkQuery.issueStart 1 0)
    let _ ← ProbOracleComp.query (spec := ToyUnlinkSpec) (UnlinkQuery.issueFinish pid0 (1, 0))
    let (pid1, _) ← ProbOracleComp.query (spec := ToyUnlinkSpec) (UnlinkQuery.issueStart 2 0)
    let _ ← ProbOracleComp.query (spec := ToyUnlinkSpec) (UnlinkQuery.issueFinish pid1 (2, 0))
    let rreq? ← ProbOracleComp.query (spec := ToyUnlinkSpec)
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
    simp [StateT.run, unlinkOracle, toyScheme, validAnchorSet, preservesChallengePattern]
  have h1 : ProbComp.eval (unlinkExperiment toyScheme leakyIssuerAdversary true) =
      PMF.pure true := by
    simp only [unlinkExperiment, leakyIssuerAdversary, ProbOracleComp.runState_bind,
      ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind,
      StateT.run_pure]
    simp [StateT.run, unlinkOracle, toyScheme, validAnchorSet, preservesChallengePattern]
  simp [Experiment.advantage, Game.advantage, Game.succProbability, h0, h1]

/-- Boundary witness: split-view Anchor Set probe (`anchors = [1]`, excluding Anchor `2`) and
out-of-range `showIndex ≥ maxShows` probe both return `none` and yield `0` advantage even on
`toyScheme`. -/
private def splitViewAndRangeProbeAdversary :
    UnlinkAdversary ℕ ℕ ℕ ℕ (ℕ × ℕ) (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  show ProbOracleComp ToyUnlinkSpec Bool from do
    let (pid0, _) ← ProbOracleComp.query (spec := ToyUnlinkSpec) (UnlinkQuery.issueStart 1 0)
    let _ ← ProbOracleComp.query (spec := ToyUnlinkSpec) (UnlinkQuery.issueFinish pid0 (1, 0))
    let (pid1, _) ← ProbOracleComp.query (spec := ToyUnlinkSpec) (UnlinkQuery.issueStart 2 0)
    let _ ← ProbOracleComp.query (spec := ToyUnlinkSpec) (UnlinkQuery.issueFinish pid1 (2, 0))
    let rSplit? ← ProbOracleComp.query (spec := ToyUnlinkSpec)
      (UnlinkQuery.challenge 0 1 [1] 0 7 0 0 1)
    let rRange? ← ProbOracleComp.query (spec := ToyUnlinkSpec)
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
    simp [StateT.run, unlinkOracle, toyScheme, validAnchorSet, preservesChallengePattern]
  have h1 : ProbComp.eval (unlinkExperiment toyScheme splitViewAndRangeProbeAdversary true) =
      PMF.pure false := by
    simp only [unlinkExperiment, splitViewAndRangeProbeAdversary, ProbOracleComp.runState_bind,
      ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind,
      StateT.run_pure]
    simp [StateT.run, unlinkOracle, toyScheme, validAnchorSet, preservesChallengePattern]
  simp [Experiment.advantage, h0, h1]

/-- Idealized perfectly unlinkable scheme whose `redeemReq` depends only on public inputs. -/
private def idealUnlinkScheme : Scheme ℕ ℕ ℕ ℕ ℕ Unit Unit Unit Unit Unit where
  keyGen := pure ⟨0, 0⟩
  issueReq _ := pure ((), ())
  issueResp _ _ _ := pure (some ())
  finalizeIssue _ _ _ _ := some ()
  redeemReq _ _ _ _ _ _ _ := pure (some ())
  verifyRedeem _ _ _ _ _ _ := some 0

private theorem idealUnlinkScheme_zero_advantage
    (A : UnlinkAdversary ℕ ℕ ℕ Unit Unit Unit) :
    Experiment.advantage
      (unlinkExperiment idealUnlinkScheme A false)
      (unlinkExperiment idealUnlinkScheme A true) = 0 :=
  advantage_unlinkExperiment_eq_zero_of_redeemDistIndep idealUnlinkScheme
    (fun _ _ _ _ _ _ _ _ _ _ _ => rfl) A

end CslibFrontierTests.Crypto.AnonymousTokenIHAT
