/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Commitment.MultiHiding
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.ACT.Common
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.ACT.Scheme
public import CslibFrontier.Languages.Probabilistic.Oracle.SimulateState
import CslibFrontier.Crypto.Game.HiddenBit
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# ACT-UNLINK Reduction Definitions, Query Bounds, and Dummy-Hybrid Bit-Independence

Defines the opening-free state, shared challenger step, zero-knowledge and multi-commitment
hiding reductions, and query-bound theorems for malicious-Moderator unlinkability and
balance-hiding of `Cslib.Crypto.AnonymousToken.MintPresent.commitProveACT`, and proves perfect
bit-independence at the dummy-commitment hybrid (`H₂ → H₂_slim → H₃`).

1. **Opening-free reduction state and shared step:** `ActUnlinkSimState` and `actUnlinkSimStep`
   share one transition across the secret-opening ZK distinguisher (`actUnlinkZKDist`) and the
   adaptive multi-commitment hiding program (`actUnlinkHideProg`).
2. **Explicit query bounds:** `actUnlinkZKDist_queryBound` (`2 * Q`) and
   `actUnlinkHideProg_queryBound` (`Q`) bound oracle queries for any `Q`-query adversary.
3. **Dummy-commitment bit-independence (`H₂`):** once all proofs are witness-free and all
   commitments carry the fixed dummy message `⟨dummyNfSec, dummyCtx, 0⟩`, projecting away unused
   token metadata (`toSlimState`) and lazily deferring each token's `nfSecretGen` draw to its
   single spend event (`randSlimState`) yields a challenger oracle independent of the challenge
   bit `b`, proving `eval_actUnlinkMultiCommit_dummy`.

## Main definitions

* `Cslib.Crypto.AnonymousToken.MintPresent.ActUnlinkSimIss`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ActUnlinkSimPool`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ActUnlinkSimSpend`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ActUnlinkSimSlotStatus`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ActUnlinkSimSlot`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ActUnlinkSimPair`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ActUnlinkSimState`: opening-free state records for the
  `ACT-UNLINK` reductions.
* `Cslib.Crypto.AnonymousToken.MintPresent.ActUnlinkSimPair.getSlot`: slot accessor on
  `ActUnlinkSimPair`.
* `Cslib.Crypto.AnonymousToken.MintPresent.actUnlinkSimStep`: shared `ACT-UNLINK` transition
  parameterized by commitment and proving callbacks.
* `Cslib.Crypto.AnonymousToken.MintPresent.actUnlinkZKDist`: explicit `SecretOpeningZK`
  distinguisher for `ACT.unlinkExperiment`.
* `Cslib.Crypto.AnonymousToken.MintPresent.actUnlinkHideProg`,
  `Cslib.Crypto.AnonymousToken.MintPresent.actUnlinkHideDist`: adaptive `Q`-slot commitment-pair
  program and single-slot `TwoStage` commitment-hiding reduction.
* `Cslib.Crypto.AnonymousToken.MintPresent.actUnlinkHideOracle`: concrete `PMF` oracle kernel for
  the multi-commitment hiding hybrids `H₁` and `H₂`.

## Main results

* `Cslib.Crypto.AnonymousToken.MintPresent.ActUnlinkSimPair.match_slot`: rewrites inline
  `ACT.PairSlot` pattern matching on `ActUnlinkSimPair` to `getSlot`.
* `Cslib.Crypto.AnonymousToken.MintPresent.actUnlinkZKDist_queryBound`: `actUnlinkZKDist` makes at
  most `2 * Q` queries whenever the adversary makes at most `Q` queries.
* `Cslib.Crypto.AnonymousToken.MintPresent.actUnlinkHideProg_queryBound`: `actUnlinkHideProg` makes
  at most `Q` commitment queries whenever the adversary makes at most `Q` queries.
* `Cslib.Crypto.AnonymousToken.MintPresent.eval_unifFin_one_map_decide`: mapping a uniform `Fin 2`
  draw from `ProbComp.unifFin 1` by `decide (·.val = 1)` gives `PMF.uniformOfFintype Bool`.
* `Cslib.Crypto.AnonymousToken.MintPresent.eval_actUnlinkMultiCommit`: exact `PMF` evaluation of
  `multiCommitExperiment` on `actUnlinkHideProg` via `actUnlinkHideOracle`.
* `Cslib.Crypto.AnonymousToken.MintPresent.eval_actUnlinkMultiCommit_dummy`: perfect
  bit-independence at the dummy-commitment hybrid (`H₂`).

## References

* [*VOLE-ACT*][VOLEACT2026], Protocol Specification (`#issuance`, `#spending`, `#proof-status`).
* [C. Patton, T. Zhang, *vole-mole*][VoleMole2026], generic commit-and-prove ACT construction.
-/

public section

namespace Cslib.Crypto.AnonymousToken.MintPresent

open Cslib Cslib.Crypto Cslib.Crypto.Commitment Cslib.Probability

section UnlinkabilityHops

variable {C : ActCarriers}

/-- Opening-free pending issuance entry for `ACT-UNLINK` reductions. -/
structure ActUnlinkSimIss (C : ActCarriers) where
  /-- Opaque commitment handle `cid`. -/
  cid : ℕ
  /-- Adversary-chosen public key. -/
  pk : C.PK
  /-- Initial credit amount `c₀`. -/
  initialCredits : ℕ
  /-- Issuance context. -/
  ctxIss : C.Context
  /-- Secret nullifier seed. -/
  nfSec : C.NfSecret
  /-- Public commitment `c`. -/
  c : C.Com

/-- Opening-free live pool token for `ACT-UNLINK` reductions. -/
structure ActUnlinkSimPool (C : ActCarriers) where
  /-- Adversary-chosen public key. -/
  pk : C.PK
  /-- Tracked balance `t + x`. -/
  bal : ℕ
  /-- Opening-free token metadata. -/
  tok : ActSimToken C

/-- Opening-free pending pool spend for `ACT-UNLINK` reductions. -/
structure ActUnlinkSimSpend (C : ActCarriers) where
  /-- Adversary-chosen public key. -/
  pk : C.PK
  /-- Opening-free pending spend metadata. -/
  pend : ActSimPending C

/-- Opening-free slot status inside a swapped challenge pair. -/
inductive ActUnlinkSimSlotStatus (C : ActCarriers) where
  /-- Live token available to spend. -/
  | live (tok : ActSimToken C)
  /-- Consumed token awaiting optional refund. -/
  | held (pend : ActSimPending C)

/-- Opening-free slot state tracking both worlds' balances `(bal0, bal1)`. -/
structure ActUnlinkSimSlot (C : ActCarriers) where
  /-- Real-world slot status for challenge bit `b`. -/
  status : ActUnlinkSimSlotStatus C
  /-- Balance in world `b = false`. -/
  bal0 : ℕ
  /-- Balance in world `b = true`. -/
  bal1 : ℕ

/-- Opening-free swapped challenge pair. -/
structure ActUnlinkSimPair (C : ActCarriers) where
  /-- Shared public key. -/
  pk : C.PK
  /-- Shared issuance context. -/
  ctxIss : C.Context
  /-- Left slot. -/
  leftSlot : ActUnlinkSimSlot C
  /-- Right slot. -/
  rightSlot : ActUnlinkSimSlot C

/-- State for `ACT-UNLINK` ZK and commitment-hiding reductions. -/
structure ActUnlinkSimState (C : ActCarriers) where
  /-- Pending issuances (`none` once consumed, even on failed `finalizeIssue`). -/
  issPending : List (Option (ActUnlinkSimIss C))
  /-- Live single tokens in the open pool. -/
  pool : List (Option (ActUnlinkSimPool C))
  /-- Pending single-token spends (left intact on failed `finalizeSpend`, matching `ACT.lean`). -/
  spendPending : List (Option (ActUnlinkSimSpend C))
  /-- Swapped challenge pairs. -/
  pairs : List (ActUnlinkSimPair C)

/-- Shared `ACT-UNLINK` reduction step parameterized by `doCommit`, `doIssueProve`, and
`doSpendProve` so `actUnlinkZKDist` and `actUnlinkHideProg` share one exact transition. -/
@[expose] def actUnlinkSimStep {m : Type → Type} [Monad m]
    [DecidableEq C.PK] [DecidableEq C.Context]
    (cfg : ActConfig C) (b : Bool)
    (sampleNf : m C.NfSecret)
    (doCommit : ActComMsg C.NfSecret C.Context → m (ℕ × C.Com))
    (doIssueProve : ℕ → ActIssueStmt C.Context C.Com → m (Option C.IssueProof))
    (doSpendProve : ℕ → ℕ → ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com →
      ActSpendAux C → m (Option C.SpendProof))
    (q : ACT.UnlinkQuery (actTypes C)) (st : ActUnlinkSimState C) :
    m (ACT.unlinkReply (actTypes C) q × ActUnlinkSimState C) :=
  match q with
  | .issueStart pk c₀ ctxIss =>
    if !decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit) then pure (none, st)
    else do
      let nfSec ← sampleNf
      let tInit := if cfg.proofFreeIssue then 0 else c₀
      let (cid, c) ← doCommit ⟨nfSec, ctxIss, tInit⟩
      let some pf ← doIssueProve cid ⟨ctxIss, c₀, c⟩ | return (none, st)
      let iid := st.issPending.length
      return (some (iid, ⟨c, pf⟩),
        { st with issPending := st.issPending ++ [some ⟨cid, pk, c₀, ctxIss, nfSec, c⟩] })
  | .issueFinish iid resp =>
    match st.issPending[iid]? with
    | some (some pi) =>
      let iss' := st.issPending.set iid none
      let attr := actIssueAttr cfg.proofFreeIssue pi.initialCredits pi.ctxIss
      if decide (resp.amount = pi.initialCredits) &&
          cfg.mint.sig.verify pi.pk (cfg.mint.tag pi.c attr) resp.sig then
        let t := if cfg.proofFreeIssue then 0 else pi.initialCredits
        let x := if cfg.proofFreeIssue then pi.initialCredits else 0
        let tid := st.pool.length
        let tok : ActSimToken C :=
          ⟨pi.cid, pi.ctxIss, pi.nfSec, t, x, cfg.proofFreeIssue, pi.c, resp.sig⟩
        pure (some tid,
          { st with issPending := iss', pool := st.pool ++ [some ⟨pi.pk, pi.initialCredits, tok⟩] })
      else pure (none, { st with issPending := iss' })
    | _ => pure (none, st)
  | .spend tid chal debit =>
    match st.pool[tid]? with
    | some (some pt) =>
      if !decide (0 < debit ∧ debit ≤ pt.bal) then pure (none, st)
      else do
        let nfSecNext ← sampleNf
        let tNext := pt.bal - debit
        let (cidNext, cNext) ← doCommit ⟨nfSecNext, pt.tok.ctxIss, tNext⟩
        let nf := cfg.deriveNf pt.tok.nfSec
        let stmt := ⟨pt.pk, pt.tok.ctxIss, chal, nf, debit, cNext⟩
        let some pf ← doSpendProve pt.tok.cid cidNext stmt
            ⟨pt.tok.x, pt.tok.isInit, pt.tok.c, pt.tok.s⟩ | return (none, st)
        let psid := st.spendPending.length
        return (some (psid, ⟨nf, debit, cNext, pf⟩),
          { st with
            pool := st.pool.set tid none
            spendPending := st.spendPending ++
              [some ⟨pt.pk, ⟨cidNext, pt.tok.ctxIss, nfSecNext, tNext, cNext⟩⟩] })
    | _ => pure (none, st)
  | .finalizeSpend psid resp =>
    match st.spendPending[psid]? with
    | some (some pps) =>
      if decide (pps.pend.tNext + resp.refund ≤ cfg.maxCredit) &&
          cfg.mint.sig.verify pps.pk
            (cfg.mint.tag pps.pend.cNext ⟨false, resp.refund, pps.pend.ctxIss⟩) resp.sig then
        let tid := st.pool.length
        let tok' : ActSimToken C :=
          ⟨pps.pend.cidNext, pps.pend.ctxIss, pps.pend.nfSecNext, pps.pend.tNext,
            resp.refund, false, pps.pend.cNext, resp.sig⟩
        pure (some tid,
          { st with
            spendPending := st.spendPending.set psid none
            pool := st.pool ++ [some ⟨pps.pk, pps.pend.tNext + resp.refund, tok'⟩] })
      else pure (none, st)
    | _ => pure (none, st)
  | .pair tid0 tid1 =>
    if decide (tid0 = tid1) then pure (none, st)
    else match st.pool[tid0]?, st.pool[tid1]? with
    | some (some pt0), some (some pt1) =>
      if !decide (pt0.pk = pt1.pk ∧ pt0.tok.ctxIss = pt1.tok.ctxIss) then pure (none, st)
      else
        let lTok := if b then pt1.tok else pt0.tok
        let rTok := if b then pt0.tok else pt1.tok
        let pid := st.pairs.length
        pure (some pid,
          { st with
            pool := (st.pool.set tid0 none).set tid1 none
            pairs := st.pairs ++ [⟨pt0.pk, pt0.tok.ctxIss,
              ⟨.live lTok, pt0.bal, pt1.bal⟩, ⟨.live rTok, pt1.bal, pt0.bal⟩⟩] })
    | _, _ => pure (none, st)
  | .pairSpend pid slot chal debit =>
    match st.pairs[pid]? with
    | none => pure (none, st)
    | some cp =>
      let ss := match slot with | .left => cp.leftSlot | .right => cp.rightSlot
      match ss.status with
      | .held _ => pure (none, st)
      | .live tok =>
        if !decide (0 < debit ∧ debit ≤ ss.bal0 ∧ debit ≤ ss.bal1) then pure (none, st)
        else do
          let nfSecNext ← sampleNf
          let tNext := tok.t + tok.x - debit
          let (cidNext, cNext) ← doCommit ⟨nfSecNext, cp.ctxIss, tNext⟩
          let nf := cfg.deriveNf tok.nfSec
          let stmt := ⟨cp.pk, cp.ctxIss, chal, nf, debit, cNext⟩
          let some pf ← doSpendProve tok.cid cidNext stmt ⟨tok.x, tok.isInit, tok.c, tok.s⟩
            | return (none, st)
          let ss' : ActUnlinkSimSlot C :=
            ⟨.held ⟨cidNext, cp.ctxIss, nfSecNext, tNext, cNext⟩, ss.bal0 - debit, ss.bal1 - debit⟩
          let cp' := match slot with
            | .left => { cp with leftSlot := ss' }
            | .right => { cp with rightSlot := ss' }
          return (some ⟨nf, debit, cNext, pf⟩, { st with pairs := st.pairs.set pid cp' })
  | .pairFinalize pid slot resp =>
    match st.pairs[pid]? with
    | none => pure (false, st)
    | some cp =>
      let ss := match slot with | .left => cp.leftSlot | .right => cp.rightSlot
      match ss.status with
      | .live _ => pure (false, st)
      | .held psp =>
        if decide (ss.bal0 + resp.refund ≤ cfg.maxCredit ∧ ss.bal1 + resp.refund ≤ cfg.maxCredit) &&
            cfg.mint.sig.verify cp.pk
              (cfg.mint.tag psp.cNext ⟨false, resp.refund, cp.ctxIss⟩) resp.sig then
          let tok' : ActSimToken C :=
            ⟨psp.cidNext, cp.ctxIss, psp.nfSecNext, psp.tNext, resp.refund, false,
              psp.cNext, resp.sig⟩
          let ss' : ActUnlinkSimSlot C :=
            ⟨.live tok', ss.bal0 + resp.refund, ss.bal1 + resp.refund⟩
          let cp' := match slot with
            | .left => { cp with leftSlot := ss' }
            | .right => { cp with rightSlot := ss' }
          pure (true, { st with pairs := st.pairs.set pid cp' })
        else pure (false, st)

/-- Explicit `SecretOpeningZK` distinguisher for `ACT.unlinkExperiment`: draws uniform `b : Bool`,
runs `A` against the ZK oracle, and outputs `decide (guess = b)`. -/
@[expose] def actUnlinkZKDist [DecidableEq C.PK] [DecidableEq C.Context]
    (cfg : ActConfig C) (A : ACT.UnlinkAdversary (actTypes C)) :
    ProbOracleComp (ActZKSpec C) Bool := do
  let coin ← ProbOracleComp.sample (ProbComp.unifFin 1)
  let b : Bool := decide (coin.val = 1)
  let (guess, _) ← (ProbOracleComp.simulateState
    (actUnlinkSimStep cfg b
      (ProbOracleComp.sample cfg.nfSecretGen)
      (fun m => ProbOracleComp.query (SecretOpeningZKQuery.commit m))
      (fun cid s => do
        match ← ProbOracleComp.query (SecretOpeningZKQuery.prove [cid] (.inl s) (.inl ())) with
        | some (.inl pf) => return some pf
        | _ => return none)
      (fun cidOld cidNew s aux => do
        match ← ProbOracleComp.query
            (SecretOpeningZKQuery.prove [cidOld, cidNew] (.inr s) (.inr aux)) with
        | some (.inr pf) => return some pf
        | _ => return none))
    A).run ⟨[], [], [], []⟩
  return decide (guess = b)

/-! #### Shared query-bound helper -/

/-- Selects either the left or right slot of an opening-free challenge pair. -/
@[expose] def ActUnlinkSimPair.getSlot (cp : ActUnlinkSimPair C) :
    ACT.PairSlot → ActUnlinkSimSlot C
  | .left => cp.leftSlot
  | .right => cp.rightSlot

/-- Rewrites inline `ACT.PairSlot` pattern matching on `ActUnlinkSimPair` to `getSlot`. -/
theorem ActUnlinkSimPair.match_slot (cp : ActUnlinkSimPair C) (slot : ACT.PairSlot) :
    (match slot with | .left => cp.leftSlot | .right => cp.rightSlot) = cp.getSlot slot := by
  cases slot <;> rfl

private lemma actUnlinkSimStep_isQueryBounded {Query' : Type} {spec' : Query' → Type}
    [DecidableEq C.PK] [DecidableEq C.Context]
    (cfg : ActConfig C) (b : Bool)
    (sampleNf : ProbOracleComp spec' C.NfSecret)
    (doCommit : ActComMsg C.NfSecret C.Context → ProbOracleComp spec' (ℕ × C.Com))
    (doIssueProve : ℕ → ActIssueStmt C.Context C.Com → ProbOracleComp spec' (Option C.IssueProof))
    (doSpendProve : ℕ → ℕ → ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com →
      ActSpendAux C → ProbOracleComp spec' (Option C.SpendProof))
    {kc kp : ℕ}
    (hNf : sampleNf.IsQueryBounded 0)
    (hCom : ∀ m, (doCommit m).IsQueryBounded kc)
    (hIss : ∀ cid s, (doIssueProve cid s).IsQueryBounded kp)
    (hSp : ∀ c1 c2 s aux, (doSpendProve c1 c2 s aux).IsQueryBounded kp)
    (q : ACT.UnlinkQuery (actTypes C)) (st : ActUnlinkSimState C) :
    (actUnlinkSimStep cfg b sampleNf doCommit doIssueProve doSpendProve q st).IsQueryBounded
      (kc + kp) := by
  cases q <;> dsimp only [actUnlinkSimStep]
  · split <;> try exact .pure _ _
    exact hNf.bind_zero_left fun _ => (hCom _).bind fun _ =>
      (hIss _ _).bind_zero_right fun pf? => by cases pf? <;> exact .pure _ 0
  · rename_i iid resp
    rcases st.issPending[iid]? with _ | _ | pi <;> dsimp only <;> try exact .pure _ _
    split <;> exact .pure _ _
  · rename_i tid chal debit
    rcases st.pool[tid]? with _ | _ | pt <;> dsimp only <;> try exact .pure _ _
    split <;> try exact .pure _ _
    exact hNf.bind_zero_left fun _ => (hCom _).bind fun _ =>
      (hSp _ _ _ _).bind_zero_right fun pf? => by cases pf? <;> exact .pure _ 0
  · rename_i psid resp
    rcases st.spendPending[psid]? with _ | _ | pps <;> dsimp only <;> try exact .pure _ _
    split <;> exact .pure _ _
  · rename_i tid0 tid1
    split <;> try exact .pure _ _
    rcases st.pool[tid0]? with _ | _ | pt0 <;> rcases st.pool[tid1]? with _ | _ | pt1 <;>
      dsimp only <;> try exact .pure _ _
    split <;> exact .pure _ _
  · rename_i pid slot chal debit
    rcases st.pairs[pid]? with _ | cp <;> dsimp only <;> try exact .pure _ _
    simp only [ActUnlinkSimPair.match_slot]
    rcases (cp.getSlot slot).status with tok | p <;> dsimp only <;> try exact .pure _ _
    split <;> try exact .pure _ _
    exact hNf.bind_zero_left fun _ => (hCom _).bind fun _ =>
      (hSp _ _ _ _).bind_zero_right fun pf? => by cases pf? <;> exact .pure _ 0
  · rename_i pid slot resp
    rcases st.pairs[pid]? with _ | cp <;> dsimp only <;> try exact .pure _ _
    simp only [ActUnlinkSimPair.match_slot]
    rcases (cp.getSlot slot).status with tok | p <;> dsimp only <;> try exact .pure _ _
    split <;> exact .pure _ _

/-- `actUnlinkZKDist` makes at most `2 * Q` queries (at most 1 `.commit` + 1 `.prove` per
`issueStart`, `spend`, or `pairSpend`). -/
theorem actUnlinkZKDist_queryBound [DecidableEq C.PK] [DecidableEq C.Context]
    (cfg : ActConfig C) (A : ACT.UnlinkAdversary (actTypes C)) {Q : ℕ}
    (hQ : A.IsQueryBounded Q) :
    (actUnlinkZKDist cfg A).IsQueryBounded (2 * Q) := by
  refine ProbOracleComp.isCostBounded_sample_bind fun coin => ?_
  have hh := actUnlinkSimStep_isQueryBounded (C := C) (spec' := ActZKSpec C) cfg
    (decide (coin.val = 1))
    (ProbOracleComp.sample cfg.nfSecretGen)
    (fun m => ProbOracleComp.query (SecretOpeningZKQuery.commit m))
    (fun cid s => do
      match ← ProbOracleComp.query
          (SecretOpeningZKQuery.prove [cid] (Sum.inl s) (Sum.inl ())) with
      | some (Sum.inl pf) => return some pf
      | _ => return none)
    (fun cidOld cidNew s aux => do
      match ← ProbOracleComp.query
          (SecretOpeningZKQuery.prove [cidOld, cidNew] (Sum.inr s) (Sum.inr aux)) with
      | some (Sum.inr pf) => return some pf
      | _ => return none)
    (kc := 1) (kp := 1)
    (ProbOracleComp.isCostBounded_sample _ _)
    (fun _ => ProbOracleComp.IsQueryBounded.query _)
    (fun _ _ => (ProbOracleComp.IsQueryBounded.query _).bind_zero_right fun r => by
      cases r with
      | none => exact .pure _ 0
      | some x => cases x <;> exact .pure _ 0)
    (fun _ _ _ _ => (ProbOracleComp.IsQueryBounded.query _).bind_zero_right fun r => by
      cases r with
      | none => exact .pure _ 0
      | some x => cases x <;> exact .pure _ 0)
  exact (ProbOracleComp.simulateState_isQueryBounded _ hh hQ _).bind_pure

/-- Adaptive `Q`-slot commitment-pair program for `ACT.unlinkExperiment` (hop `H₁ → H₂`). -/
@[expose] def actUnlinkHideProg [DecidableEq C.PK] [DecidableEq C.Context]
    (cfg : ActConfig C) (dummyNfSec : C.NfSecret) (dummyCtx : C.Context)
    (A : ACT.UnlinkAdversary (actTypes C)) :
    ProbOracleComp (fun _ : MessagePair (ActComMsg C.NfSecret C.Context) => C.Com) Bool := do
  let coin ← ProbOracleComp.sample (ProbComp.unifFin 1)
  let b : Bool := decide (coin.val = 1)
  let dm : ActComMsg C.NfSecret C.Context := ⟨dummyNfSec, dummyCtx, 0⟩
  let (guess, _) ← (ProbOracleComp.simulateState
    (actUnlinkSimStep cfg b
      (ProbOracleComp.sample cfg.nfSecretGen)
      (fun m => (0, ·) <$> ProbOracleComp.query ⟨m, dm⟩)
      (fun _ s => some <$> ProbOracleComp.sample (cfg.mint.issueProof.simProve s))
      (fun _ _ s _ => some <$> ProbOracleComp.sample (cfg.spendSys.simProve s)))
    A).run ⟨[], [], [], []⟩
  return decide (guess = b)

/-- `actUnlinkHideProg` makes at most `Q` commitment queries. -/
theorem actUnlinkHideProg_queryBound [DecidableEq C.PK] [DecidableEq C.Context]
    (cfg : ActConfig C) (dummyNfSec : C.NfSecret) (dummyCtx : C.Context)
    (A : ACT.UnlinkAdversary (actTypes C)) {Q : ℕ} (hQ : A.IsQueryBounded Q) :
    (actUnlinkHideProg cfg dummyNfSec dummyCtx A).IsQueryBounded Q := by
  refine ProbOracleComp.isCostBounded_sample_bind fun coin => ?_
  let dm : ActComMsg C.NfSecret C.Context := ⟨dummyNfSec, dummyCtx, 0⟩
  have hh := actUnlinkSimStep_isQueryBounded (C := C)
    (spec' := fun _ : MessagePair (ActComMsg C.NfSecret C.Context) => C.Com)
    cfg (decide (coin.val = 1))
    (ProbOracleComp.sample cfg.nfSecretGen)
    (fun m => (0, ·) <$> ProbOracleComp.query ⟨m, dm⟩)
    (fun _ s => some <$> ProbOracleComp.sample (cfg.mint.issueProof.simProve s))
    (fun _ _ s _ => some <$> ProbOracleComp.sample (cfg.spendSys.simProve s))
    (kc := 1) (kp := 0)
    (ProbOracleComp.isCostBounded_sample _ _)
    (fun _ => (OracleComp.isCostBounded_map_iff ..).mpr (ProbOracleComp.IsQueryBounded.query _))
    (fun _ _ => (OracleComp.isCostBounded_map_iff ..).mpr
      (ProbOracleComp.isCostBounded_sample _ _))
    (fun _ _ _ _ => (OracleComp.isCostBounded_map_iff ..).mpr
      (ProbOracleComp.isCostBounded_sample _ _))
  simpa only [Nat.add_zero, Nat.one_mul] using
    (ProbOracleComp.simulateState_isQueryBounded _ hh hQ _).bind_pure

/-- Single-slot `TwoStage` commitment-hiding reduction for `ACT.unlinkExperiment`. -/
@[expose] def actUnlinkHideDist [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Com]
    (cfg : ActConfig C) (dummyNfSec : C.NfSecret) (dummyCtx : C.Context) (Q : ℕ)
    (A : ACT.UnlinkAdversary (actTypes C)) :
    TwoStage Unit (MessagePair (ActComMsg C.NfSecret C.Context)) C.Com Bool
      (MultiCommitCont C.Com) :=
  slotHidingReduction cfg.mint.com.toCommitmentScheme ⟨dummyNfSec, dummyCtx, 0⟩ Q
    (fun _ => actUnlinkHideProg cfg dummyNfSec dummyCtx A)

/-! #### Shared coin, monad-morphism, and hiding-oracle helpers -/

/-- Mapping a uniform `Fin 2` draw from `ProbComp.unifFin 1` by `decide (·.val = 1)` yields the
uniform Boolean distribution. -/
theorem eval_unifFin_one_map_decide :
    (ProbComp.eval (ProbComp.unifFin 1)).map (fun coin : Fin 2 => decide (coin.val = 1)) =
      PMF.uniformOfFintype Bool := by
  ext b
  rw [ProbComp.eval_unifFin, PMF.map_apply, tsum_eq_single (if b then (1 : Fin 2) else 0)]
  · cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Fin.val_zero, Fin.val_one,
      Nat.zero_ne_one, decide_false, decide_true, PMF.uniformOfFintype_apply,
      Fintype.card_fin, Fintype.card_bool]
  · intro x hx
    cases b <;> fin_cases x <;> simp_all

private lemma run_actUnlinkSimStep [DecidableEq C.PK] [DecidableEq C.Context]
    {Query' : Type} {spec' : Query' → Type} (cfg : ActConfig C) (b : Bool)
    (O : (q : Query') → ProbComp (spec' q))
    (sampleNf : ProbOracleComp spec' C.NfSecret)
    (doCommit : ActComMsg C.NfSecret C.Context → ProbOracleComp spec' (ℕ × C.Com))
    (doIssueProve : ℕ → ActIssueStmt C.Context C.Com → ProbOracleComp spec' (Option C.IssueProof))
    (doSpendProve : ℕ → ℕ → ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com →
      ActSpendAux C → ProbOracleComp spec' (Option C.SpendProof))
    (q : ACT.UnlinkQuery (actTypes C)) (st : ActUnlinkSimState C) :
    (actUnlinkSimStep cfg b sampleNf doCommit doIssueProve doSpendProve q st).run O =
      actUnlinkSimStep cfg b (sampleNf.run O) (fun m => (doCommit m).run O)
        (fun cid s => (doIssueProve cid s).run O)
        (fun c1 c2 s aux => (doSpendProve c1 c2 s aux).run O) q st := by
  cases q <;> dsimp only [actUnlinkSimStep]
  · split <;> try exact ProbOracleComp.run_pure ..
    simp only [ProbOracleComp.run_bind]
    refine congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
      congrArg _ (funext fun pf? => by cases pf? <;> exact ProbOracleComp.run_pure ..)))
  · rename_i iid resp
    rcases st.issPending[iid]? with _ | _ | pi <;> dsimp only <;>
      try exact ProbOracleComp.run_pure ..
    split <;> exact ProbOracleComp.run_pure ..
  · rename_i tid chal debit
    rcases st.pool[tid]? with _ | _ | pt <;> dsimp only <;> try exact ProbOracleComp.run_pure ..
    split <;> try exact ProbOracleComp.run_pure ..
    simp only [ProbOracleComp.run_bind]
    refine congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
      congrArg _ (funext fun pf? => by cases pf? <;> exact ProbOracleComp.run_pure ..)))
  · rename_i psid resp
    rcases st.spendPending[psid]? with _ | _ | pps <;> dsimp only <;>
      try exact ProbOracleComp.run_pure ..
    split <;> exact ProbOracleComp.run_pure ..
  · rename_i tid0 tid1
    split <;> try exact ProbOracleComp.run_pure ..
    rcases st.pool[tid0]? with _ | _ | pt0 <;> rcases st.pool[tid1]? with _ | _ | pt1 <;>
      dsimp only <;> try exact ProbOracleComp.run_pure ..
    split <;> exact ProbOracleComp.run_pure ..
  · rename_i pid slot chal debit
    rcases st.pairs[pid]? with _ | cp <;> dsimp only <;> try exact ProbOracleComp.run_pure ..
    simp only [ActUnlinkSimPair.match_slot]
    rcases (cp.getSlot slot).status with tok | p <;> dsimp only <;>
      try exact ProbOracleComp.run_pure ..
    split <;> try exact ProbOracleComp.run_pure ..
    simp only [ProbOracleComp.run_bind]
    refine congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
      congrArg _ (funext fun pf? => by cases pf? <;> exact ProbOracleComp.run_pure ..)))
  · rename_i pid slot resp
    rcases st.pairs[pid]? with _ | cp <;> dsimp only <;> try exact ProbOracleComp.run_pure ..
    simp only [ActUnlinkSimPair.match_slot]
    rcases (cp.getSlot slot).status with tok | p <;> dsimp only <;>
      try exact ProbOracleComp.run_pure ..
    split <;> exact ProbOracleComp.run_pure ..


/-- Concrete `PMF` transition kernel for the `H₁`/`H₂` multi-commitment hiding hybrid: commits to
the real token message (`useDummy = false`) or the fixed dummy message `⟨dummyNfSec, dummyCtx, 0⟩`
(`useDummy = true`) and produces witness-free simulated proofs. -/
@[expose] noncomputable def actUnlinkHideOracle [DecidableEq C.PK] [DecidableEq C.Context]
    (cfg : ActConfig C) (dummyNfSec : C.NfSecret) (dummyCtx : C.Context)
    (b useDummy : Bool) (q : ACT.UnlinkQuery (actTypes C)) (st : ActUnlinkSimState C) :
    PMF (ACT.unlinkReply (actTypes C) q × ActUnlinkSimState C) :=
  ProbComp.eval (actUnlinkSimStep cfg b
    cfg.nfSecretGen
    (fun m => (fun r => (0, cfg.mint.com.eval
      (if useDummy then ⟨dummyNfSec, dummyCtx, 0⟩ else m) r)) <$> cfg.mint.com.openSample)
    (fun _ s => some <$> cfg.mint.issueProof.simProve s)
    (fun _ _ s _ => some <$> cfg.spendSys.simProve s) q st)

/-! #### Slim projection (`H₂(b) → H₂_slim(b)`) and lazy `nfSec` (`H₃ → H₂_slim(b)`) -/

private structure ActBlindIss (C : ActCarriers) where
  pk : C.PK
  initialCredits : ℕ
  ctxIss : C.Context
  c : C.Com

private structure ActBlindPool (C : ActCarriers) where
  pk : C.PK
  bal : ℕ
  ctxIss : C.Context

private structure ActBlindSpend (C : ActCarriers) where
  pk : C.PK
  ctxIss : C.Context
  tNext : ℕ
  cNext : C.Com

private structure ActBlindSlot (C : ActCarriers) where
  heldCom : Option C.Com
  bal0 : ℕ
  bal1 : ℕ

private structure ActBlindPair (C : ActCarriers) where
  pk : C.PK
  ctxIss : C.Context
  leftSlot : ActBlindSlot C
  rightSlot : ActBlindSlot C

private structure ActBlindState (C : ActCarriers) where
  issPending : List (Option (ActBlindIss C))
  pool : List (Option (ActBlindPool C))
  spendPending : List (Option (ActBlindSpend C))
  pairs : List (ActBlindPair C)

private structure ActSlimPair (C : ActCarriers) where
  pk : C.PK
  ctxIss : C.Context
  leftSlot : ActBlindSlot C × C.NfSecret
  rightSlot : ActBlindSlot C × C.NfSecret

private structure ActSlimState (C : ActCarriers) where
  issPending : List (Option (ActBlindIss C × C.NfSecret))
  pool : List (Option (ActBlindPool C × C.NfSecret))
  spendPending : List (Option (ActBlindSpend C × C.NfSecret))
  pairs : List (ActSlimPair C)

private def ActBlindPair.getSlot (cp : ActBlindPair C) : ACT.PairSlot → ActBlindSlot C
  | .left => cp.leftSlot | .right => cp.rightSlot

private def ActBlindPair.setSlot (cp : ActBlindPair C) (slot : ACT.PairSlot)
    (ss : ActBlindSlot C) : ActBlindPair C :=
  match slot with | .left => { cp with leftSlot := ss } | .right => { cp with rightSlot := ss }

private def ActSlimPair.getSlot (cp : ActSlimPair C) : ACT.PairSlot → ActBlindSlot C × C.NfSecret
  | .left => cp.leftSlot | .right => cp.rightSlot

private def ActSlimPair.setSlot (cp : ActSlimPair C) (slot : ACT.PairSlot)
    (ss : ActBlindSlot C × C.NfSecret) : ActSlimPair C :=
  match slot with | .left => { cp with leftSlot := ss } | .right => { cp with rightSlot := ss }

private def toSlimSlot (ss : ActUnlinkSimSlot C) : ActBlindSlot C × C.NfSecret :=
  match ss.status with
  | .live tok => (⟨none, ss.bal0, ss.bal1⟩, tok.nfSec)
  | .held p => (⟨some p.cNext, ss.bal0, ss.bal1⟩, p.nfSecNext)

private def toSlimPair (cp : ActUnlinkSimPair C) : ActSlimPair C where
  pk := cp.pk
  ctxIss := cp.ctxIss
  leftSlot := toSlimSlot cp.leftSlot
  rightSlot := toSlimSlot cp.rightSlot

private def toSlimState (st : ActUnlinkSimState C) : ActSlimState C where
  issPending := st.issPending.map
    (Option.map fun pi => (⟨pi.pk, pi.initialCredits, pi.ctxIss, pi.c⟩, pi.nfSec))
  pool := st.pool.map (Option.map fun pt => (⟨pt.pk, pt.bal, pt.tok.ctxIss⟩, pt.tok.nfSec))
  spendPending := st.spendPending.map
    (Option.map fun pps => (⟨pps.pk, pps.pend.ctxIss, pps.pend.tNext, pps.pend.cNext⟩,
      pps.pend.nfSecNext))
  pairs := st.pairs.map toSlimPair

private def actUnlinkSlimStep [DecidableEq C.PK] [DecidableEq C.Context]
    (cfg : ActConfig C) (dummyNfSec : C.NfSecret) (dummyCtx : C.Context) (b : Bool)
    (q : ACT.UnlinkQuery (actTypes C)) (st : ActSlimState C) :
    ProbComp (ACT.unlinkReply (actTypes C) q × ActSlimState C) :=
  let dm : ActComMsg C.NfSecret C.Context := ⟨dummyNfSec, dummyCtx, 0⟩
  match q with
  | .issueStart pk c₀ ctxIss =>
    if !decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit) then pure (none, st)
    else do
      let nfSec ← cfg.nfSecretGen
      let r ← cfg.mint.com.openSample
      let c := cfg.mint.com.eval dm r
      let pf ← cfg.mint.issueProof.simProve ⟨ctxIss, c₀, c⟩
      let iid := st.issPending.length
      return (some (iid, ⟨c, pf⟩),
        { st with issPending := st.issPending ++ [some (⟨pk, c₀, ctxIss, c⟩, nfSec)] })
  | .issueFinish iid resp =>
    match st.issPending[iid]? with
    | some (some (pi, nfSec)) =>
      let iss' := st.issPending.set iid none
      let attr := actIssueAttr cfg.proofFreeIssue pi.initialCredits pi.ctxIss
      if decide (resp.amount = pi.initialCredits) &&
          cfg.mint.sig.verify pi.pk (cfg.mint.tag pi.c attr) resp.sig then
        let tid := st.pool.length
        pure (some tid,
          { st with issPending := iss',
                    pool := st.pool ++ [some (⟨pi.pk, pi.initialCredits, pi.ctxIss⟩, nfSec)] })
      else pure (none, { st with issPending := iss' })
    | _ => pure (none, st)
  | .spend tid chal debit =>
    match st.pool[tid]? with
    | some (some (pt, nfOld)) =>
      if !decide (0 < debit ∧ debit ≤ pt.bal) then pure (none, st)
      else do
        let nfSecNext ← cfg.nfSecretGen
        let rNext ← cfg.mint.com.openSample
        let cNext := cfg.mint.com.eval dm rNext
        let nf := cfg.deriveNf nfOld
        let pf ← cfg.spendSys.simProve ⟨pt.pk, pt.ctxIss, chal, nf, debit, cNext⟩
        let psid := st.spendPending.length
        return (some (psid, ⟨nf, debit, cNext, pf⟩),
          { st with
            pool := st.pool.set tid none
            spendPending := st.spendPending ++
              [some (⟨pt.pk, pt.ctxIss, pt.bal - debit, cNext⟩, nfSecNext)] })
    | _ => pure (none, st)
  | .finalizeSpend psid resp =>
    match st.spendPending[psid]? with
    | some (some (pps, nfNext)) =>
      if decide (pps.tNext + resp.refund ≤ cfg.maxCredit) &&
          cfg.mint.sig.verify pps.pk
            (cfg.mint.tag pps.cNext ⟨false, resp.refund, pps.ctxIss⟩) resp.sig then
        let tid := st.pool.length
        pure (some tid,
          { st with
            spendPending := st.spendPending.set psid none
            pool := st.pool ++ [some (⟨pps.pk, pps.tNext + resp.refund, pps.ctxIss⟩, nfNext)] })
      else pure (none, st)
    | _ => pure (none, st)
  | .pair tid0 tid1 =>
    if decide (tid0 = tid1) then pure (none, st)
    else match st.pool[tid0]?, st.pool[tid1]? with
    | some (some (pt0, nf0)), some (some (pt1, nf1)) =>
      if !decide (pt0.pk = pt1.pk ∧ pt0.ctxIss = pt1.ctxIss) then pure (none, st)
      else
        let pid := st.pairs.length
        pure (some pid,
          { st with
            pool := (st.pool.set tid0 none).set tid1 none
            pairs := st.pairs ++ [⟨pt0.pk, pt0.ctxIss,
              (⟨none, pt0.bal, pt1.bal⟩, if b then nf1 else nf0),
              (⟨none, pt1.bal, pt0.bal⟩, if b then nf0 else nf1)⟩] })
    | _, _ => pure (none, st)
  | .pairSpend pid slot chal debit =>
    match st.pairs[pid]? with
    | none => pure (none, st)
    | some cp =>
      let (ss, nfOld) := cp.getSlot slot
      match ss.heldCom with
      | some _ => pure (none, st)
      | none =>
        if !decide (0 < debit ∧ debit ≤ ss.bal0 ∧ debit ≤ ss.bal1) then pure (none, st)
        else do
          let nfSecNext ← cfg.nfSecretGen
          let rNext ← cfg.mint.com.openSample
          let cNext := cfg.mint.com.eval dm rNext
          let nf := cfg.deriveNf nfOld
          let pf ← cfg.spendSys.simProve ⟨cp.pk, cp.ctxIss, chal, nf, debit, cNext⟩
          let ss' := (⟨some cNext, ss.bal0 - debit, ss.bal1 - debit⟩, nfSecNext)
          return (some ⟨nf, debit, cNext, pf⟩,
            { st with pairs := st.pairs.set pid (cp.setSlot slot ss') })
  | .pairFinalize pid slot resp =>
    match st.pairs[pid]? with
    | none => pure (false, st)
    | some cp =>
      let (ss, nfNext) := cp.getSlot slot
      match ss.heldCom with
      | none => pure (false, st)
      | some cNext =>
        if decide (ss.bal0 + resp.refund ≤ cfg.maxCredit ∧ ss.bal1 + resp.refund ≤ cfg.maxCredit) &&
            cfg.mint.sig.verify cp.pk
              (cfg.mint.tag cNext ⟨false, resp.refund, cp.ctxIss⟩) resp.sig then
          let ss' := (⟨none, ss.bal0 + resp.refund, ss.bal1 + resp.refund⟩, nfNext)
          pure (true, { st with pairs := st.pairs.set pid (cp.setSlot slot ss') })
        else pure (false, st)

private def actUnlinkBlindStep [DecidableEq C.PK] [DecidableEq C.Context]
    (cfg : ActConfig C) (dummyNfSec : C.NfSecret) (dummyCtx : C.Context)
    (q : ACT.UnlinkQuery (actTypes C)) (st : ActBlindState C) :
    ProbComp (ACT.unlinkReply (actTypes C) q × ActBlindState C) :=
  let dm : ActComMsg C.NfSecret C.Context := ⟨dummyNfSec, dummyCtx, 0⟩
  match q with
  | .issueStart pk c₀ ctxIss =>
    if !decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit) then pure (none, st)
    else do
      let r ← cfg.mint.com.openSample
      let c := cfg.mint.com.eval dm r
      let pf ← cfg.mint.issueProof.simProve ⟨ctxIss, c₀, c⟩
      let iid := st.issPending.length
      return (some (iid, ⟨c, pf⟩),
        { st with issPending := st.issPending ++ [some ⟨pk, c₀, ctxIss, c⟩] })
  | .issueFinish iid resp =>
    match st.issPending[iid]? with
    | some (some pi) =>
      let iss' := st.issPending.set iid none
      let attr := actIssueAttr cfg.proofFreeIssue pi.initialCredits pi.ctxIss
      if decide (resp.amount = pi.initialCredits) &&
          cfg.mint.sig.verify pi.pk (cfg.mint.tag pi.c attr) resp.sig then
        let tid := st.pool.length
        pure (some tid,
          { st with issPending := iss',
                    pool := st.pool ++ [some ⟨pi.pk, pi.initialCredits, pi.ctxIss⟩] })
      else pure (none, { st with issPending := iss' })
    | _ => pure (none, st)
  | .spend tid chal debit =>
    match st.pool[tid]? with
    | some (some pt) =>
      if !decide (0 < debit ∧ debit ≤ pt.bal) then pure (none, st)
      else do
        let nfSec ← cfg.nfSecretGen
        let rNext ← cfg.mint.com.openSample
        let cNext := cfg.mint.com.eval dm rNext
        let nf := cfg.deriveNf nfSec
        let pf ← cfg.spendSys.simProve ⟨pt.pk, pt.ctxIss, chal, nf, debit, cNext⟩
        let psid := st.spendPending.length
        return (some (psid, ⟨nf, debit, cNext, pf⟩),
          { st with
            pool := st.pool.set tid none
            spendPending := st.spendPending ++ [some ⟨pt.pk, pt.ctxIss, pt.bal - debit, cNext⟩] })
    | _ => pure (none, st)
  | .finalizeSpend psid resp =>
    match st.spendPending[psid]? with
    | some (some pps) =>
      if decide (pps.tNext + resp.refund ≤ cfg.maxCredit) &&
          cfg.mint.sig.verify pps.pk
            (cfg.mint.tag pps.cNext ⟨false, resp.refund, pps.ctxIss⟩) resp.sig then
        let tid := st.pool.length
        pure (some tid,
          { st with
            spendPending := st.spendPending.set psid none
            pool := st.pool ++ [some ⟨pps.pk, pps.tNext + resp.refund, pps.ctxIss⟩] })
      else pure (none, st)
    | _ => pure (none, st)
  | .pair tid0 tid1 =>
    if decide (tid0 = tid1) then pure (none, st)
    else match st.pool[tid0]?, st.pool[tid1]? with
    | some (some pt0), some (some pt1) =>
      if !decide (pt0.pk = pt1.pk ∧ pt0.ctxIss = pt1.ctxIss) then pure (none, st)
      else
        let pid := st.pairs.length
        pure (some pid,
          { st with
            pool := (st.pool.set tid0 none).set tid1 none
            pairs := st.pairs ++ [⟨pt0.pk, pt0.ctxIss,
              ⟨none, pt0.bal, pt1.bal⟩, ⟨none, pt1.bal, pt0.bal⟩⟩] })
    | _, _ => pure (none, st)
  | .pairSpend pid slot chal debit =>
    match st.pairs[pid]? with
    | none => pure (none, st)
    | some cp =>
      let ss := cp.getSlot slot
      match ss.heldCom with
      | some _ => pure (none, st)
      | none =>
        if !decide (0 < debit ∧ debit ≤ ss.bal0 ∧ debit ≤ ss.bal1) then pure (none, st)
        else do
          let nfSec ← cfg.nfSecretGen
          let rNext ← cfg.mint.com.openSample
          let cNext := cfg.mint.com.eval dm rNext
          let nf := cfg.deriveNf nfSec
          let pf ← cfg.spendSys.simProve ⟨cp.pk, cp.ctxIss, chal, nf, debit, cNext⟩
          let ss' : ActBlindSlot C := ⟨some cNext, ss.bal0 - debit, ss.bal1 - debit⟩
          return (some ⟨nf, debit, cNext, pf⟩,
            { st with pairs := st.pairs.set pid (cp.setSlot slot ss') })
  | .pairFinalize pid slot resp =>
    match st.pairs[pid]? with
    | none => pure (false, st)
    | some cp =>
      let ss := cp.getSlot slot
      match ss.heldCom with
      | none => pure (false, st)
      | some cNext =>
        if decide (ss.bal0 + resp.refund ≤ cfg.maxCredit ∧ ss.bal1 + resp.refund ≤ cfg.maxCredit) &&
            cfg.mint.sig.verify cp.pk
              (cfg.mint.tag cNext ⟨false, resp.refund, cp.ctxIss⟩) resp.sig then
          let ss' : ActBlindSlot C := ⟨none, ss.bal0 + resp.refund, ss.bal1 + resp.refund⟩
          pure (true, { st with pairs := st.pairs.set pid (cp.setSlot slot ss') })
        else pure (false, st)

private lemma toSlimPair_getSlot (cp : ActUnlinkSimPair C) (slot : ACT.PairSlot) :
    (toSlimPair cp).getSlot slot = toSlimSlot (cp.getSlot slot) := by
  cases slot <;> rfl

private lemma toSlimState_step [DecidableEq C.PK] [DecidableEq C.Context]
    (cfg : ActConfig C) (dummyNfSec : C.NfSecret) (dummyCtx : C.Context) (b : Bool)
    (q : ACT.UnlinkQuery (actTypes C)) (st : ActUnlinkSimState C) :
    (actUnlinkHideOracle cfg dummyNfSec dummyCtx b true q st).map (fun (a, s') =>
      (a, toSlimState s')) =
      (actUnlinkSlimStep cfg dummyNfSec dummyCtx b q (toSlimState st)).eval := by
  cases q <;> dsimp only [actUnlinkHideOracle, actUnlinkSimStep, actUnlinkSlimStep]
  · split <;> simp only [↓reduceIte, toSlimState, List.length_map, List.map_append,
      List.map_singleton, Option.map_some, pmf_norm]
  · rename_i iid resp
    rcases hget : st.issPending[iid]? with _ | _ | pi <;>
      simp only [toSlimState, List.getElem?_map, hget, Option.map_none, Option.map_some, pmf_norm]
    split <;> simp only [pmf_norm, List.map_set, Option.map_none, List.map_append,
      List.map_singleton, List.length_map, Option.map_some]
  · rename_i tid chal debit
    rcases hget : st.pool[tid]? with _ | _ | pt <;>
      simp only [toSlimState, List.getElem?_map, hget, Option.map_none, Option.map_some, pmf_norm]
    split <;> simp only [↓reduceIte, pmf_norm, List.map_set, Option.map_none, List.map_append,
      List.map_singleton, List.length_map, Option.map_some]
  · rename_i psid resp
    rcases hget : st.spendPending[psid]? with _ | _ | pps <;>
      simp only [toSlimState, List.getElem?_map, hget, Option.map_none, Option.map_some, pmf_norm]
    split <;> simp only [pmf_norm, List.map_set, Option.map_none, List.map_append,
      List.map_singleton, List.length_map, Option.map_some]
  · rename_i tid0 tid1
    split
    · simp only [pmf_norm]
    · rcases h0 : st.pool[tid0]? with _ | _ | pt0 <;>
        rcases h1 : st.pool[tid1]? with _ | _ | pt1 <;>
        simp only [toSlimState, List.getElem?_map, h0, h1, Option.map_none, Option.map_some,
          pmf_norm]
      split
      · simp only [pmf_norm]
      · simp only [pmf_norm, List.map_set, Option.map_none, List.map_append,
          List.map_singleton, List.length_map, toSlimPair, toSlimSlot]
        cases b <;> rfl
  · rename_i pid slot chal debit
    rcases hget : st.pairs[pid]? with _ | cp <;>
      simp only [toSlimState, List.getElem?_map, hget, Option.map_none, Option.map_some, pmf_norm]
    simp only [ActUnlinkSimPair.match_slot, toSlimPair_getSlot]
    rcases hstat : (cp.getSlot slot).status with tok | p <;> simp only [toSlimSlot, hstat, pmf_norm]
    split
    · simp only [pmf_norm]
    · simp only [↓reduceIte, pmf_norm, List.map_set]
      refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
        by cases slot <;> rfl)))
  · rename_i pid slot resp
    rcases hget : st.pairs[pid]? with _ | cp <;>
      simp only [toSlimState, List.getElem?_map, hget, Option.map_none, Option.map_some, pmf_norm]
    simp only [ActUnlinkSimPair.match_slot, toSlimPair_getSlot]
    rcases hstat : (cp.getSlot slot).status with tok | psp <;>
      simp only [toSlimPair, toSlimSlot, hstat, pmf_norm]
    split
    · cases slot <;>
        simp only [toSlimPair, toSlimSlot, ActSlimPair.setSlot, pmf_norm, List.map_set]
    · simp only [pmf_norm]

/-! #### Lazy `nfSec` sampling (`H₃ → H₂_slim(b)`) -/

private noncomputable def sampleOpt {α β : Type} (f : α → PMF β) : Option α → PMF (Option β)
  | none => PMF.pure none
  | some a => (f a).map some

private noncomputable def sampleList {α β : Type} (f : α → PMF β) : List α → PMF (List β)
  | [] => PMF.pure []
  | a :: xs => (f a).bind fun b => (sampleList f xs).map fun ys => b :: ys

private lemma sampleList_append {α β : Type} (f : α → PMF β) (xs ys : List α) :
    sampleList f (xs ++ ys) =
      (sampleList f xs).bind fun xs' => (sampleList f ys).map fun ys' => xs' ++ ys' := by
  induction xs with
  | nil => simp only [List.nil_append, sampleList, PMF.pure_bind, PMF.map, Function.comp_def,
      PMF.bind_pure]
  | cons a xs ih =>
    simp only [List.cons_append, sampleList, ih, PMF.map, Function.comp_def, PMF.bind_bind,
      PMF.pure_bind]

private lemma sampleList_length {α β : Type} {f : α → PMF β} {xs : List α} {ys : List β}
    (h : ys ∈ (sampleList f xs).support) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil =>
    rw [sampleList, PMF.mem_support_pure_iff] at h
    exact congrArg List.length h
  | cons a xs ih =>
    rw [sampleList] at h
    supp_cases h with ⟨_, _, zs, hzs, rfl⟩
    exact congrArg Nat.succ (ih hzs)

private lemma sampleList_opt_getElem?_none {α β : Type} {f : α → PMF β}
    {xs : List (Option α)} {ys : List (Option β)}
    (h : ys ∈ (sampleList (sampleOpt f) xs).support) {i : ℕ} (hi : xs[i]? = some none) :
    ys[i]? = some none := by
  induction xs generalizing ys i with
  | nil => simp only [List.getElem?_nil, reduceCtorEq] at hi
  | cons a xs ih =>
    rw [sampleList] at h
    supp_cases h with ⟨b, hb, zs, hzs, rfl⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      rw [sampleOpt, PMF.mem_support_pure_iff] at hb
      simp only [hb, List.getElem?_cons_zero]
    | succ j =>
      simp only [List.getElem?_cons_succ] at hi ⊢
      exact ih hzs hi

private lemma sampleList_opt_getElem?_miss {α β : Type} {f : α → PMF β}
    {xs : List (Option α)} {ys : List (Option β)}
    (h : ys ∈ (sampleList (sampleOpt f) xs).support) {i : ℕ} :
    (xs[i]? = none → ys[i]? = none) ∧ (xs[i]? = some none → ys[i]? = some none) :=
  ⟨fun hn => List.getElem?_eq_none (sampleList_length h ▸ List.getElem?_eq_none_iff.mp hn),
    sampleList_opt_getElem?_none h⟩

private lemma sampleList_split {α β : Type} (f : α → PMF β) {xs : List α} {i : ℕ} {a : α}
    (h : xs[i]? = some a) :
    sampleList f xs =
      (sampleList f (xs.take i)).bind fun pre =>
        (f a).bind fun b =>
          (sampleList f (xs.drop (i + 1))).map fun suf => pre ++ b :: suf := by
  have hlt : i < xs.length := (List.getElem?_eq_some_iff.mp h).1
  have hget : xs[i] = a := (List.getElem?_eq_some_iff.mp h).2
  have hxs : xs = xs.take i ++ a :: xs.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i xs]
    rw [List.drop_eq_getElem_cons hlt, hget]
  conv_lhs => rw [hxs]
  rw [sampleList_append]
  simp only [sampleList, PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]

private lemma sampleList_set_split {α β : Type} (f : α → PMF β) {xs : List α} {i : ℕ}
    (hlt : i < xs.length) (a' : α) :
    sampleList f (xs.set i a') =
      (sampleList f (xs.take i)).bind fun pre =>
        (f a').bind fun b' =>
          (sampleList f (xs.drop (i + 1))).map fun suf => pre ++ b' :: suf := by
  rw [List.set_eq_take_append_cons_drop, ite_eq_left_iff.mpr fun h => absurd hlt h,
    sampleList_append]
  simp only [sampleList, PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]

private lemma sampleList_opt_extract {α β : Type} (f : α → PMF β) {xs : List (Option α)} {i : ℕ}
    {a : α} (h : xs[i]? = some (some a)) :
    sampleList (sampleOpt f) xs =
      (f a).bind fun b =>
        (sampleList (sampleOpt f) (xs.set i none)).map fun ys => ys.set i (some b) := by
  have hlt : i < xs.length := (List.getElem?_eq_some_iff.mp h).1
  rw [sampleList_split (sampleOpt f) h, sampleList_set_split (sampleOpt f) hlt none]
  simp only [sampleOpt, PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
  pmf_hoist (sampleList (sampleOpt f) (xs.take i))
  refine Probability.PMF.bind_congr_on_support _ _ _ fun pre hpre => ?_
  have hlen : pre.length = i := by
    rw [sampleList_length hpre, List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt)]
  simp only [List.set_append, hlen, lt_self_iff_false, ↓reduceIte, Nat.sub_self, List.set_cons_zero]

private noncomputable def attachNf {α : Type} (cfg : ActConfig C) (a : α) : PMF (α × C.NfSecret) :=
  cfg.nfSecretGen.eval.map (a, ·)

private noncomputable def randSlimPair (cfg : ActConfig C) (cp : ActBlindPair C) :
    PMF (ActSlimPair C) :=
  cfg.nfSecretGen.eval.bind fun nfL =>
    cfg.nfSecretGen.eval.map fun nfR =>
      ⟨cp.pk, cp.ctxIss, (cp.leftSlot, nfL), (cp.rightSlot, nfR)⟩

private noncomputable def randSlimState (cfg : ActConfig C) (st : ActBlindState C) :
    PMF (ActSlimState C) :=
  (sampleList (sampleOpt (attachNf cfg)) st.issPending).bind fun iss =>
    (sampleList (sampleOpt (attachNf cfg)) st.pool).bind fun pool =>
      (sampleList (sampleOpt (attachNf cfg)) st.spendPending).bind fun sp =>
        (sampleList (randSlimPair cfg) st.pairs).map fun pairs => ⟨iss, pool, sp, pairs⟩

private abbrev mkSlimPair (cp : ActBlindPair C) (slot : ACT.PairSlot)
    (nfS nfO : C.NfSecret) : ActSlimPair C where
  pk := cp.pk
  ctxIss := cp.ctxIss
  leftSlot := (cp.leftSlot, match slot with | .left => nfS | .right => nfO)
  rightSlot := (cp.rightSlot, match slot with | .left => nfO | .right => nfS)

private lemma mkSlimPair_getSlot (cp : ActBlindPair C) (slot : ACT.PairSlot)
    (nfS nfO : C.NfSecret) :
    (mkSlimPair cp slot nfS nfO).getSlot slot = (cp.getSlot slot, nfS) := by
  cases slot <;> rfl

private lemma mkSlimPair_setSlot (cp : ActBlindPair C) (slot : ACT.PairSlot)
    (nfS nfO : C.NfSecret) (ss' : ActBlindSlot C) (nfS' : C.NfSecret) :
    (mkSlimPair cp slot nfS nfO).setSlot slot (ss', nfS') =
      mkSlimPair (cp.setSlot slot ss') slot nfS' nfO := by
  cases slot <;> rfl

private lemma randSlimPair_slot_split (cfg : ActConfig C) (cp : ActBlindPair C)
    (slot : ACT.PairSlot) :
    randSlimPair cfg cp =
      cfg.nfSecretGen.eval.bind fun nfS =>
        cfg.nfSecretGen.eval.map fun nfO => mkSlimPair cp slot nfS nfO := by
  cases slot
  · rfl
  · simp only [randSlimPair, mkSlimPair, PMF.map, Function.comp_def]
    exact PMF.bind_comm cfg.nfSecretGen.eval cfg.nfSecretGen.eval _

private lemma sampleList_opt_clear {α : Type} {cfg : ActConfig C}
    {xs : List (Option α)} {i : ℕ} {a : α} (h : xs[i]? = some (some a))
    {ys : List (Option (α × C.NfSecret))}
    (hys : ys ∈ (sampleList (sampleOpt (attachNf cfg)) (xs.set i none)).support) :
    i < ys.length ∧ ∀ nf, (ys.set i (some (a, nf))).set i none = ys := by
  have hlt : i < xs.length := (List.getElem?_eq_some_iff.mp h).1
  have hnone := sampleList_opt_getElem?_none hys (List.getElem?_set_self hlt)
  obtain ⟨hlt', heq⟩ := List.getElem?_eq_some_iff.mp hnone
  refine ⟨hlt', fun nf => ?_⟩
  rw [List.set_set, ← heq, List.set_getElem_self]

private lemma sampleList_opt_getElem?_some {α : Type} {cfg : ActConfig C}
    {xs : List (Option α)} {ys : List (Option (α × C.NfSecret))}
    (h : ys ∈ (sampleList (sampleOpt (attachNf cfg)) xs).support) {i : ℕ} {a : α}
    (hx : xs[i]? = some (some a)) : ∃ nf, ys[i]? = some (some (a, nf)) := by
  induction xs generalizing ys i with
  | nil => exact nomatch hx
  | cons x xs ih =>
    supp_cases h [sampleList] with ⟨y, hy, ys', hys', rfl⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx
      supp_cases hy [sampleOpt, attachNf] with ⟨_, ⟨nf, _, rfl⟩, rfl⟩
      exact ⟨nf, rfl⟩
    | succ j => exact ih hys' hx

private lemma sampleList_pairs_getElem?_some {cfg : ActConfig C} {ps : List (ActBlindPair C)}
    {pairs : List (ActSlimPair C)} (h : pairs ∈ (sampleList (randSlimPair cfg) ps).support)
    {pid : ℕ} {cp : ActBlindPair C} (hget : ps[pid]? = some cp) (slot : ACT.PairSlot) :
    ∃ nfS nfO, pairs[pid]? = some (mkSlimPair cp slot nfS nfO) := by
  induction ps generalizing pairs pid with
  | nil => exact nomatch hget
  | cons x xs ih =>
    supp_cases h [sampleList] with ⟨y, hy, ys', hys', rfl⟩
    cases pid with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      rw [randSlimPair_slot_split cfg x slot] at hy
      supp_cases hy with ⟨nfS, _, nfO, _, rfl⟩
      exact ⟨nfS, nfO, rfl⟩
    | succ j => exact ih hys' hget

private lemma mem_support_randSlimState {cfg : ActConfig C} {st : ActBlindState C}
    {s : ActSlimState C} (hs : s ∈ (randSlimState cfg st).support) :
    s.issPending ∈ (sampleList (sampleOpt (attachNf cfg)) st.issPending).support ∧
    s.pool ∈ (sampleList (sampleOpt (attachNf cfg)) st.pool).support ∧
    s.spendPending ∈ (sampleList (sampleOpt (attachNf cfg)) st.spendPending).support ∧
    s.pairs ∈ (sampleList (randSlimPair cfg) st.pairs).support := by
  supp_cases hs [randSlimState] with ⟨iss, hiss, pool, hpool, sp, hsp, pairs, hpairs, rfl⟩
  exact ⟨hiss, hpool, hsp, hpairs⟩

private lemma randSlimState_noop {α : Type} (cfg : ActConfig C) (st : ActBlindState C)
    (out : α) (f : ActSlimState C → PMF (α × ActSlimState C))
    (hf : ∀ s ∈ (randSlimState cfg st).support, f s = PMF.pure (out, s)) :
    (pure (out, st) : ProbComp _).eval.bind (fun (a, s') => (randSlimState cfg s').map (a, ·)) =
      (randSlimState cfg st).bind f := by
  simp only [PMF.map, pmf_norm]
  exact Probability.PMF.bind_congr_on_support _ _ _ fun s hs => (hf s hs).symm

private lemma sampleList_opt_move {α β γ : Type} {cfg : ActConfig C}
    {xs : List (Option α)} {ys : List (Option β)} {i : ℕ} {a : α} {b : β}
    (hget : xs[i]? = some (some a))
    (F : List (Option (α × C.NfSecret)) → List (Option (β × C.NfSecret)) → PMF γ)
    (G : List (Option (α × C.NfSecret)) → List (Option (β × C.NfSecret)) → PMF γ)
    (hFG : ∀ xs' ys' nf,
      xs' ∈ (sampleList (sampleOpt (attachNf cfg)) (xs.set i none)).support →
      ys' ∈ (sampleList (sampleOpt (attachNf cfg)) ys).support →
      i < xs'.length →
      F xs' (ys' ++ [some (b, nf)]) = G (xs'.set i (some (a, nf))) ys') :
    (sampleList (sampleOpt (attachNf cfg)) (xs.set i none)).bind (fun xs' =>
      (sampleList (sampleOpt (attachNf cfg)) (ys ++ [some b])).bind fun ys' => F xs' ys') =
    (sampleList (sampleOpt (attachNf cfg)) xs).bind (fun xs' =>
      (sampleList (sampleOpt (attachNf cfg)) ys).bind fun ys' => G xs' ys') := by
  simp only [sampleList_opt_extract (attachNf cfg) hget, attachNf, sampleList_append, sampleList,
    sampleOpt, PMF.map, pmf_norm]
  pmf_hoist (sampleList (sampleOpt (attachNf cfg)) (xs.set i none))
  refine Probability.PMF.bind_congr_on_support _ _ _ fun xs' hxs' => ?_
  obtain ⟨hlt', _⟩ := sampleList_opt_clear hget hxs'
  pmf_hoist (sampleList (sampleOpt (attachNf cfg)) ys)
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ys' hys' => ?_
  exact congrArg _ (funext fun nf => hFG xs' ys' nf hxs' hys' hlt')

private lemma randSlimState_pairs_split {α : Type} (cfg : ActConfig C)
    (st : ActBlindState C) {pid : ℕ} {cp : ActBlindPair C} (hget : st.pairs[pid]? = some cp)
    (slot : ACT.PairSlot)
    (f : ActSlimState C → PMF (α × ActSlimState C))
    (g : List (Option (ActBlindIss C × C.NfSecret)) →
      List (Option (ActBlindPool C × C.NfSecret)) →
      List (Option (ActBlindSpend C × C.NfSecret)) →
      List (ActSlimPair C) → C.NfSecret → C.NfSecret → List (ActSlimPair C) →
      PMF (α × ActSlimState C))
    (hf : ∀ iss pool sp pre nfS nfO suf, pre.length = pid →
      (pre ++ mkSlimPair cp slot nfS nfO :: suf)[pid]? = some (mkSlimPair cp slot nfS nfO) →
      f ⟨iss, pool, sp, pre ++ mkSlimPair cp slot nfS nfO :: suf⟩ =
        g iss pool sp pre nfS nfO suf) :
    (randSlimState cfg st).bind f =
      (sampleList (sampleOpt (attachNf cfg)) st.issPending).bind fun iss =>
        (sampleList (sampleOpt (attachNf cfg)) st.pool).bind fun pool =>
          (sampleList (sampleOpt (attachNf cfg)) st.spendPending).bind fun sp =>
            (sampleList (randSlimPair cfg) (st.pairs.take pid)).bind fun pre =>
              cfg.nfSecretGen.eval.bind fun nfS =>
                cfg.nfSecretGen.eval.bind fun nfO =>
                  (sampleList (randSlimPair cfg) (st.pairs.drop (pid + 1))).bind fun suf =>
                    g iss pool sp pre nfS nfO suf := by
  simp only [randSlimState, sampleList_split (randSlimPair cfg) hget,
    randSlimPair_slot_split cfg cp slot, PMF.map, pmf_norm]
  refine congrArg _ (funext fun iss => congrArg _ (funext fun pool => congrArg _ (funext fun sp =>
    Probability.PMF.bind_congr_on_support _ _ _ fun pre hpre => ?_)))
  have hlt : pid < st.pairs.length := (List.getElem?_eq_some_iff.mp hget).1
  have hlen : pre.length = pid := by
    rw [sampleList_length hpre, List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt)]
  refine congrArg _ (funext fun nfS => congrArg _ (funext fun nfO =>
    congrArg _ (funext fun suf => hf iss pool sp pre nfS nfO suf hlen (by
      simp only [List.getElem?_append_right (Nat.le_of_eq hlen), hlen, Nat.sub_self,
        List.getElem?_cons_zero]))))

private lemma randSlimState_issueStart [DecidableEq C.PK] [DecidableEq C.Context]
    (cfg : ActConfig C) (dummyNfSec : C.NfSecret) (dummyCtx : C.Context) (b : Bool)
    (st : ActBlindState C) (pk : C.PK) (c₀ : ℕ) (ctxIss : C.Context) :
    (actUnlinkBlindStep cfg dummyNfSec dummyCtx (.issueStart pk c₀ ctxIss) st).eval.bind
        (fun (a, s') => (randSlimState cfg s').map (a, ·)) =
      (randSlimState cfg st).bind (fun s =>
        (actUnlinkSlimStep cfg dummyNfSec dummyCtx b (.issueStart pk c₀ ctxIss) s).eval) := by
  dsimp only [actUnlinkBlindStep, actUnlinkSlimStep]
  split
  · simp only [PMF.map, pmf_norm]
  · simp only [randSlimState, sampleList_append, sampleList,
      sampleOpt, attachNf, PMF.map, pmf_norm]
    pmf_hoist (sampleList (sampleOpt (attachNf cfg)) st.issPending)
    refine Probability.PMF.bind_congr_on_support _ _ _ fun iss hiss => ?_
    rw [sampleList_length hiss]
    pmf_swap

private lemma randSlimState_issueFinish [DecidableEq C.PK] [DecidableEq C.Context]
    (cfg : ActConfig C) (dummyNfSec : C.NfSecret) (dummyCtx : C.Context) (b : Bool)
    (st : ActBlindState C) (iid : ℕ) (resp : ActIssueResponse C.Sig) :
    (actUnlinkBlindStep cfg dummyNfSec dummyCtx (.issueFinish iid resp) st).eval.bind
        (fun (a, s') => (randSlimState cfg s').map (a, ·)) =
      (randSlimState cfg st).bind (fun s =>
        (actUnlinkSlimStep cfg dummyNfSec dummyCtx b (.issueFinish iid resp) s).eval) := by
  dsimp only [actUnlinkBlindStep, actUnlinkSlimStep]
  rcases hget : st.issPending[iid]? with _ | _ | pi <;> dsimp only
  · exact randSlimState_noop cfg st none _ fun s hs => by
      obtain ⟨hiss, _, _, _⟩ := mem_support_randSlimState hs
      simp only [(sampleList_opt_getElem?_miss hiss).1 hget, pmf_norm]
  · exact randSlimState_noop cfg st none _ fun s hs => by
      obtain ⟨hiss, _, _, _⟩ := mem_support_randSlimState hs
      simp only [(sampleList_opt_getElem?_miss hiss).2 hget, pmf_norm]
  · split <;> rename_i hc
    · simp only [randSlimState, PMF.map, pmf_norm]
      refine sampleList_opt_move hget _ _ fun iss pool nf hiss hpool hlt' => ?_
      obtain ⟨_, hclr⟩ := sampleList_opt_clear hget hiss
      simp only [List.getElem?_set_self hlt', hc, ↓reduceIte, hclr, sampleList_length hpool,
        pmf_norm]
    · simp only [randSlimState, sampleList_opt_extract (attachNf cfg) hget, attachNf, PMF.map,
        pmf_norm]
      pmf_hoist (sampleList (sampleOpt (attachNf cfg)) (st.issPending.set iid none))
      refine Probability.PMF.bind_congr_on_support _ _ _ fun iss hiss => ?_
      obtain ⟨hlt', hclr⟩ := sampleList_opt_clear hget hiss
      simp only [List.getElem?_set_self hlt', hc, Bool.false_eq_true, ↓reduceIte, hclr, pmf_norm]
      pmf_swap

private lemma randSlimState_spend [DecidableEq C.PK] [DecidableEq C.Context]
    (cfg : ActConfig C) (dummyNfSec : C.NfSecret) (dummyCtx : C.Context) (b : Bool)
    (st : ActBlindState C) (tid : ℕ) (chal : C.Challenge) (debit : ℕ) :
    (actUnlinkBlindStep cfg dummyNfSec dummyCtx (.spend tid chal debit) st).eval.bind
        (fun (a, s') => (randSlimState cfg s').map (a, ·)) =
      (randSlimState cfg st).bind (fun s =>
        (actUnlinkSlimStep cfg dummyNfSec dummyCtx b (.spend tid chal debit) s).eval) := by
  dsimp only [actUnlinkBlindStep, actUnlinkSlimStep]
  rcases hget : st.pool[tid]? with _ | _ | pt <;> dsimp only
  · exact randSlimState_noop cfg st none _ fun s hs => by
      obtain ⟨_, hpool, _, _⟩ := mem_support_randSlimState hs
      simp only [(sampleList_opt_getElem?_miss hpool).1 hget, pmf_norm]
  · exact randSlimState_noop cfg st none _ fun s hs => by
      obtain ⟨_, hpool, _, _⟩ := mem_support_randSlimState hs
      simp only [(sampleList_opt_getElem?_miss hpool).2 hget, pmf_norm]
  · split <;> rename_i hc
    · exact randSlimState_noop cfg st none _ fun s hs => by
        obtain ⟨_, hpool, _, _⟩ := mem_support_randSlimState hs
        obtain ⟨nf, hget'⟩ := sampleList_opt_getElem?_some hpool hget
        simp only [hget', hc, ↓reduceIte, pmf_norm]
    · simp only [randSlimState, sampleList_opt_extract (attachNf cfg) hget, attachNf,
        sampleList_append, sampleList, sampleOpt, PMF.map, pmf_norm]
      pmf_hoist (sampleList (sampleOpt (attachNf cfg)) (st.pool.set tid none))
      refine Probability.PMF.bind_congr_on_support _ _ _ fun pool hpool => ?_
      obtain ⟨hlt', hclr⟩ := sampleList_opt_clear hget hpool
      simp only [List.getElem?_set_self hlt', hc, Bool.false_eq_true, ↓reduceIte, hclr, pmf_norm]
      pmf_hoist (sampleList (sampleOpt (attachNf cfg)) st.spendPending)
      refine Probability.PMF.bind_congr_on_support _ _ _ fun sp hsp => ?_
      rw [sampleList_length hsp]
      pmf_swap

private lemma randSlimState_finalizeSpend [DecidableEq C.PK] [DecidableEq C.Context]
    (cfg : ActConfig C) (dummyNfSec : C.NfSecret) (dummyCtx : C.Context) (b : Bool)
    (st : ActBlindState C) (psid : ℕ) (resp : ActSpendResponse C.Sig) :
    (actUnlinkBlindStep cfg dummyNfSec dummyCtx (.finalizeSpend psid resp) st).eval.bind
        (fun (a, s') => (randSlimState cfg s').map (a, ·)) =
      (randSlimState cfg st).bind (fun s =>
        (actUnlinkSlimStep cfg dummyNfSec dummyCtx b (.finalizeSpend psid resp) s).eval) := by
  dsimp only [actUnlinkBlindStep, actUnlinkSlimStep]
  rcases hget : st.spendPending[psid]? with _ | _ | pps <;> dsimp only
  · exact randSlimState_noop cfg st none _ fun s hs => by
      obtain ⟨_, _, hsp, _⟩ := mem_support_randSlimState hs
      simp only [(sampleList_opt_getElem?_miss hsp).1 hget, pmf_norm]
  · exact randSlimState_noop cfg st none _ fun s hs => by
      obtain ⟨_, _, hsp, _⟩ := mem_support_randSlimState hs
      simp only [(sampleList_opt_getElem?_miss hsp).2 hget, pmf_norm]
  · split <;> rename_i hc
    · simp only [randSlimState, PMF.map, pmf_norm]
      refine congrArg _ (funext fun iss => ?_)
      pmf_hoist (sampleList (sampleOpt (attachNf cfg)) (st.spendPending.set psid none))
      symm
      pmf_hoist (sampleList (sampleOpt (attachNf cfg)) st.spendPending)
      symm
      refine sampleList_opt_move hget _ _ fun sp pool nf hsp hpool hlt' => ?_
      obtain ⟨_, hclr⟩ := sampleList_opt_clear hget hsp
      simp only [List.getElem?_set_self hlt', hc, ↓reduceIte, hclr, sampleList_length hpool,
        pmf_norm]
    · exact randSlimState_noop cfg st none _ fun s hs => by
        obtain ⟨_, _, hsp, _⟩ := mem_support_randSlimState hs
        obtain ⟨nf, hget'⟩ := sampleList_opt_getElem?_some hsp hget
        simp only [hget', hc, Bool.false_eq_true, ↓reduceIte, pmf_norm]

private lemma actUnlinkSlimStep_pairSpend_at [DecidableEq C.PK] [DecidableEq C.Context]
    (cfg : ActConfig C) (dummyNfSec : C.NfSecret) (dummyCtx : C.Context) (b : Bool)
    (st : ActSlimState C) (pid : ℕ) (slot : ACT.PairSlot) (chal : C.Challenge) (debit : ℕ)
    (cp : ActSlimPair C) (hget : st.pairs[pid]? = some cp)
    (ss : ActBlindSlot C) (nfOld : C.NfSecret) (hslot : cp.getSlot slot = (ss, nfOld))
    (hheld : ss.heldCom = none) :
    (actUnlinkSlimStep cfg dummyNfSec dummyCtx b (.pairSpend pid slot chal debit) st).eval =
      if !decide (0 < debit ∧ debit ≤ ss.bal0 ∧ debit ≤ ss.bal1) then PMF.pure (none, st)
      else
        cfg.nfSecretGen.eval.bind fun nfSecNext =>
          cfg.mint.com.openSample.eval.bind fun rNext =>
            let cNext := cfg.mint.com.eval ⟨dummyNfSec, dummyCtx, 0⟩ rNext
            let nf := cfg.deriveNf nfOld
            (cfg.spendSys.simProve ⟨cp.pk, cp.ctxIss, chal, nf, debit, cNext⟩).eval.map fun pf =>
              (some ⟨nf, debit, cNext, pf⟩,
                { st with
                  pairs := st.pairs.set pid (cp.setSlot slot
                    (⟨some cNext, ss.bal0 - debit, ss.bal1 - debit⟩, nfSecNext)) }) := by
  dsimp only [actUnlinkSlimStep]
  simp only [hget, hslot, hheld]
  split <;> simp only [PMF.map, pmf_norm]

private lemma actUnlinkSlimStep_pairFinalize_at [DecidableEq C.PK] [DecidableEq C.Context]
    (cfg : ActConfig C) (dummyNfSec : C.NfSecret) (dummyCtx : C.Context) (b : Bool)
    (st : ActSlimState C) (pid : ℕ) (slot : ACT.PairSlot) (resp : ActSpendResponse C.Sig)
    (cp : ActSlimPair C) (hget : st.pairs[pid]? = some cp)
    (ss : ActBlindSlot C) (nfNext : C.NfSecret) (hslot : cp.getSlot slot = (ss, nfNext))
    (cNext : C.Com) (hheld : ss.heldCom = some cNext) :
    (actUnlinkSlimStep cfg dummyNfSec dummyCtx b (.pairFinalize pid slot resp) st).eval =
      if decide (ss.bal0 + resp.refund ≤ cfg.maxCredit ∧ ss.bal1 + resp.refund ≤ cfg.maxCredit) &&
          cfg.mint.sig.verify cp.pk
            (cfg.mint.tag cNext ⟨false, resp.refund, cp.ctxIss⟩) resp.sig then
        PMF.pure (true,
          { st with
            pairs := st.pairs.set pid (cp.setSlot slot
              (⟨none, ss.bal0 + resp.refund, ss.bal1 + resp.refund⟩, nfNext)) })
      else PMF.pure (false, st) := by
  dsimp only [actUnlinkSlimStep]
  simp only [hget, hslot, hheld]
  split <;> simp only [pmf_norm]

private lemma sampleList_opt_clear₂ {α : Type} {cfg : ActConfig C}
    {xs : List (Option α)} {i j : ℕ} {a b : α} (hne : i ≠ j)
    (hi : xs[i]? = some (some a)) (hj : xs[j]? = some (some b))
    {ys : List (Option (α × C.NfSecret))}
    (hys : ys ∈ (sampleList (sampleOpt (attachNf cfg)) ((xs.set i none).set j none)).support) :
    i < ys.length ∧ j < ys.length ∧
      ∀ nfa nfb, (((ys.set j (some (b, nfb))).set i (some (a, nfa))).set i none).set j none =
        ys := by
  have hlti : i < xs.length := (List.getElem?_eq_some_iff.mp hi).1
  have hltj : j < xs.length := (List.getElem?_eq_some_iff.mp hj).1
  have hlti' : i < ys.length := by
    rw [sampleList_length hys, List.length_set, List.length_set]
    exact hlti
  have hltj' : j < ys.length := by
    rw [sampleList_length hys, List.length_set, List.length_set]
    exact hltj
  have hni : ys[i]? = some none := sampleList_opt_getElem?_none hys (by
    rw [List.getElem?_set_ne hne.symm, List.getElem?_set_self hlti])
  have hnj : ys[j]? = some none := sampleList_opt_getElem?_none hys (by
    rw [List.getElem?_set_self (by simpa only [List.length_set] using hltj)])
  refine ⟨hlti', hltj', fun nfa nfb => ?_⟩
  apply List.ext_getElem?
  intro k
  rcases eq_or_ne k j with rfl | hkj
  · rw [List.getElem?_set_self (by simp [hltj']), hnj]
  · rw [List.getElem?_set_ne hkj.symm]
    rcases eq_or_ne k i with rfl | hki
    · rw [List.getElem?_set_self (by simp [hlti']), hni]
    · rw [List.getElem?_set_ne hki.symm, List.getElem?_set_ne hki.symm,
        List.getElem?_set_ne hkj.symm]

private lemma randSlimState_pair [DecidableEq C.PK] [DecidableEq C.Context]
    (cfg : ActConfig C) (dummyNfSec : C.NfSecret) (dummyCtx : C.Context) (b : Bool)
    (st : ActBlindState C) (tid0 tid1 : ℕ) :
    (actUnlinkBlindStep cfg dummyNfSec dummyCtx (.pair tid0 tid1) st).eval.bind
        (fun (a, s') => (randSlimState cfg s').map (a, ·)) =
      (randSlimState cfg st).bind
        (fun s => (actUnlinkSlimStep cfg dummyNfSec dummyCtx b (.pair tid0 tid1) s).eval) := by
  dsimp only [actUnlinkBlindStep, actUnlinkSlimStep]
  split
  · simp only [PMF.map, pmf_norm]
  · rename_i hne
    have hne' : tid0 ≠ tid1 := by simpa only [decide_eq_true_eq] using hne
    rcases h0 : st.pool[tid0]? with _ | _ | pt0
    · exact randSlimState_noop cfg st none _ fun s hs => by
        obtain ⟨_, hpool, _, _⟩ := mem_support_randSlimState hs
        simp only [(sampleList_opt_getElem?_miss hpool).1 h0, pmf_norm]
    · exact randSlimState_noop cfg st none _ fun s hs => by
        obtain ⟨_, hpool, _, _⟩ := mem_support_randSlimState hs
        simp only [(sampleList_opt_getElem?_miss hpool).2 h0, pmf_norm]
    · rcases h1 : st.pool[tid1]? with _ | _ | pt1
      · exact randSlimState_noop cfg st none _ fun s hs => by
          obtain ⟨_, hpool, _, _⟩ := mem_support_randSlimState hs
          simp only [(sampleList_opt_getElem?_miss hpool).1 h1, pmf_norm]
          cases s.pool[tid0]? with | none => rfl | some o => cases o <;> rfl
      · exact randSlimState_noop cfg st none _ fun s hs => by
          obtain ⟨_, hpool, _, _⟩ := mem_support_randSlimState hs
          simp only [(sampleList_opt_getElem?_miss hpool).2 h1, pmf_norm]
          cases s.pool[tid0]? with | none => rfl | some o => cases o <;> rfl
      · dsimp only
        split <;> rename_i hc
        · exact randSlimState_noop cfg st none _ fun s hs => by
            obtain ⟨_, hpool, _, _⟩ := mem_support_randSlimState hs
            obtain ⟨nf0, h0'⟩ := sampleList_opt_getElem?_some hpool h0
            obtain ⟨nf1, h1'⟩ := sampleList_opt_getElem?_some hpool h1
            simp only [h0', h1', hc, ↓reduceIte, pmf_norm]
        · have h1' : (st.pool.set tid0 none)[tid1]? = some (some pt1) := by
            rw [List.getElem?_set_ne hne', h1]
          simp only [randSlimState, sampleList_opt_extract (attachNf cfg) h0,
            sampleList_opt_extract (attachNf cfg) h1', attachNf, sampleList_append, sampleList,
            randSlimPair, PMF.map, pmf_norm]
          pmf_hoist (sampleList (sampleOpt (attachNf cfg)) ((st.pool.set tid0 none).set tid1 none))
          refine Probability.PMF.bind_congr_on_support _ _ _ fun pool hpool => ?_
          obtain ⟨hlt0, hlt1, hclr⟩ := sampleList_opt_clear₂ hne' h0 h1 hpool
          simp only [hc, Bool.false_eq_true, ↓reduceIte, List.getElem?_set, List.length_set,
            hlt0, hlt1, hne', eq_self, hclr, pmf_norm]
          pmf_hoist (sampleList (randSlimPair cfg) st.pairs)
          refine Probability.PMF.bind_congr_on_support _ _ _ fun pairs hpairs => ?_
          rw [sampleList_length hpairs]
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]
            pmf_swap
          · simp only [↓reduceIte]
            pmf_swap

private lemma randSlimState_pairSpend [DecidableEq C.PK] [DecidableEq C.Context]
    (cfg : ActConfig C) (dummyNfSec : C.NfSecret) (dummyCtx : C.Context) (b : Bool)
    (st : ActBlindState C) (pid : ℕ) (slot : ACT.PairSlot) (chal : C.Challenge) (debit : ℕ) :
    (actUnlinkBlindStep cfg dummyNfSec dummyCtx (.pairSpend pid slot chal debit) st).eval.bind
        (fun (a, s') => (randSlimState cfg s').map (a, ·)) =
      (randSlimState cfg st).bind (fun s =>
        (actUnlinkSlimStep cfg dummyNfSec dummyCtx b (.pairSpend pid slot chal debit) s).eval) := by
  dsimp only [actUnlinkBlindStep]
  rcases hget : st.pairs[pid]? with _ | cp <;> dsimp only
  · exact randSlimState_noop cfg st none _ fun s hs => by
      obtain ⟨_, _, _, hpairs⟩ := mem_support_randSlimState hs
      dsimp only [actUnlinkSlimStep]
      simp only [List.getElem?_eq_none
        (sampleList_length hpairs ▸ List.getElem?_eq_none_iff.mp hget), pmf_norm]
  · have hlt : pid < st.pairs.length := (List.getElem?_eq_some_iff.mp hget).1
    rcases hheld : (cp.getSlot slot).heldCom with _ | cNext <;> dsimp only
    · split <;> rename_i hc
      · exact randSlimState_noop cfg st none _ fun s hs => by
          obtain ⟨_, _, _, hpairs⟩ := mem_support_randSlimState hs
          obtain ⟨nfS, nfO, hget'⟩ := sampleList_pairs_getElem?_some hpairs hget slot
          rw [actUnlinkSlimStep_pairSpend_at _ _ _ _ _ _ _ _ _ _ hget' _ _
            (mkSlimPair_getSlot cp slot nfS nfO) hheld, ite_eq_left_iff.mpr fun h => absurd hc h]
      · rw [randSlimState_pairs_split cfg st hget slot _
          (fun iss pool sp pre nfS nfO suf =>
            cfg.nfSecretGen.eval.bind fun nfSecNext =>
              cfg.mint.com.openSample.eval.bind fun rNext =>
                let cNext := cfg.mint.com.eval ⟨dummyNfSec, dummyCtx, 0⟩ rNext
                let nf := cfg.deriveNf nfS
                (cfg.spendSys.simProve ⟨cp.pk, cp.ctxIss, chal, nf, debit, cNext⟩).eval.bind
                  fun pf => PMF.pure (some ⟨nf, debit, cNext, pf⟩,
                    ⟨iss, pool, sp, pre ++ mkSlimPair (cp.setSlot slot
                      ⟨some cNext, (cp.getSlot slot).bal0 - debit,
                        (cp.getSlot slot).bal1 - debit⟩) slot nfSecNext nfO :: suf⟩))]
        · simp only [randSlimState, sampleList_set_split (randSlimPair cfg) hlt,
            randSlimPair_slot_split cfg _ slot, PMF.map, pmf_norm]
          pmf_swap
        · intro iss pool sp pre nfS nfO suf hlen hget'
          rw [actUnlinkSlimStep_pairSpend_at _ _ _ _ _ _ _ _ _ _ hget' _ _
            (mkSlimPair_getSlot cp slot nfS nfO) hheld, ite_eq_right_iff.mpr fun h => absurd h hc]
          simp only [mkSlimPair_setSlot, List.set_append, hlen, lt_self_iff_false,
            Nat.sub_self, List.set_cons_zero, ↓reduceIte, PMF.map, pmf_norm]
    · exact randSlimState_noop cfg st none _ fun s hs => by
        obtain ⟨_, _, _, hpairs⟩ := mem_support_randSlimState hs
        obtain ⟨nfS, nfO, hget'⟩ := sampleList_pairs_getElem?_some hpairs hget slot
        dsimp only [actUnlinkSlimStep]
        simp only [hget', mkSlimPair_getSlot, hheld, pmf_norm]

private lemma randSlimState_pairFinalize [DecidableEq C.PK] [DecidableEq C.Context]
    (cfg : ActConfig C) (dummyNfSec : C.NfSecret) (dummyCtx : C.Context) (b : Bool)
    (st : ActBlindState C) (pid : ℕ) (slot : ACT.PairSlot) (resp : ActSpendResponse C.Sig) :
    (actUnlinkBlindStep cfg dummyNfSec dummyCtx (.pairFinalize pid slot resp) st).eval.bind
        (fun (a, s') => (randSlimState cfg s').map (a, ·)) =
      (randSlimState cfg st).bind (fun s =>
        (actUnlinkSlimStep cfg dummyNfSec dummyCtx b (.pairFinalize pid slot resp) s).eval) := by
  dsimp only [actUnlinkBlindStep]
  rcases hget : st.pairs[pid]? with _ | cp <;> dsimp only
  · exact randSlimState_noop cfg st false _ fun s hs => by
      obtain ⟨_, _, _, hpairs⟩ := mem_support_randSlimState hs
      dsimp only [actUnlinkSlimStep]
      simp only [List.getElem?_eq_none
        (sampleList_length hpairs ▸ List.getElem?_eq_none_iff.mp hget), pmf_norm]
  · have hlt : pid < st.pairs.length := (List.getElem?_eq_some_iff.mp hget).1
    rcases hheld : (cp.getSlot slot).heldCom with _ | cNext <;> dsimp only
    · exact randSlimState_noop cfg st false _ fun s hs => by
        obtain ⟨_, _, _, hpairs⟩ := mem_support_randSlimState hs
        obtain ⟨nfS, nfO, hget'⟩ := sampleList_pairs_getElem?_some hpairs hget slot
        dsimp only [actUnlinkSlimStep]
        simp only [hget', mkSlimPair_getSlot, hheld, pmf_norm]
    · split <;> rename_i hc
      · rw [randSlimState_pairs_split cfg st hget slot _
          (fun iss pool sp pre nfS nfO suf =>
            PMF.pure (true, ⟨iss, pool, sp, pre ++ mkSlimPair (cp.setSlot slot
              ⟨none, (cp.getSlot slot).bal0 + resp.refund,
                (cp.getSlot slot).bal1 + resp.refund⟩) slot nfS nfO :: suf⟩))]
        · simp only [randSlimState, sampleList_set_split (randSlimPair cfg) hlt,
            randSlimPair_slot_split cfg _ slot, PMF.map, pmf_norm]
        · intro iss pool sp pre nfS nfO suf hlen hget'
          rw [actUnlinkSlimStep_pairFinalize_at _ _ _ _ _ _ _ _ _ hget' _ _
            (mkSlimPair_getSlot cp slot nfS nfO) _ hheld,
            ite_eq_left_iff.mpr fun h => absurd hc h, mkSlimPair_setSlot]
          simp only [List.set_append, hlen, lt_self_iff_false, Nat.sub_self, List.set_cons_zero,
            ↓reduceIte]
      · exact randSlimState_noop cfg st false _ fun s hs => by
          obtain ⟨_, _, _, hpairs⟩ := mem_support_randSlimState hs
          obtain ⟨nfS, nfO, hget'⟩ := sampleList_pairs_getElem?_some hpairs hget slot
          rw [actUnlinkSlimStep_pairFinalize_at _ _ _ _ _ _ _ _ _ hget' _ _
            (mkSlimPair_getSlot cp slot nfS nfO) _ hheld,
            ite_eq_right_iff.mpr fun h => absurd h hc]

private lemma randSlimState_step [DecidableEq C.PK] [DecidableEq C.Context]
    (cfg : ActConfig C) (dummyNfSec : C.NfSecret) (dummyCtx : C.Context) (b : Bool)
    (q : ACT.UnlinkQuery (actTypes C)) (st : ActBlindState C) :
    (actUnlinkBlindStep cfg dummyNfSec dummyCtx q st).eval.bind
        (fun (a, s') => (randSlimState cfg s').map (a, ·)) =
      (randSlimState cfg st).bind (fun s =>
        (actUnlinkSlimStep cfg dummyNfSec dummyCtx b q s).eval) := by
  cases q with
  | issueStart pk c₀ ctxIss =>
    exact randSlimState_issueStart cfg dummyNfSec dummyCtx b st pk c₀ ctxIss
  | issueFinish iid resp =>
    exact randSlimState_issueFinish cfg dummyNfSec dummyCtx b st iid resp
  | spend tid chal debit =>
    exact randSlimState_spend cfg dummyNfSec dummyCtx b st tid chal debit
  | finalizeSpend psid resp =>
    exact randSlimState_finalizeSpend cfg dummyNfSec dummyCtx b st psid resp
  | pair tid0 tid1 =>
    exact randSlimState_pair cfg dummyNfSec dummyCtx b st tid0 tid1
  | pairSpend pid slot chal debit =>
    exact randSlimState_pairSpend cfg dummyNfSec dummyCtx b st pid slot chal debit
  | pairFinalize pid slot resp =>
    exact randSlimState_pairFinalize cfg dummyNfSec dummyCtx b st pid slot resp


/-! #### Multi-commitment evaluation and dummy-hybrid bit-independence -/

/-- Exact `PMF` evaluation of `multiCommitExperiment` on `actUnlinkHideProg` as a hidden-bit
game driven by `actUnlinkHideOracle`. -/
theorem eval_actUnlinkMultiCommit [DecidableEq C.PK] [DecidableEq C.Context]
    [DecidableEq C.Com] (cfg : ActConfig C) (dummyNfSec : C.NfSecret) (dummyCtx : C.Context)
    (A : ACT.UnlinkAdversary (actTypes C)) (useDummy : Bool) :
    (multiCommitExperiment cfg.mint.com.toCommitmentScheme
        (fun _ => actUnlinkHideProg cfg dummyNfSec dummyCtx A) useDummy).eval =
      (PMF.uniformOfFintype Bool).bind fun b =>
        ((ProbOracleComp.runWith (actUnlinkHideOracle cfg dummyNfSec dummyCtx b useDummy) A
            ⟨[], [], [], []⟩).map Prod.fst).map (· == b) := by
  rw [← eval_unifFin_one_map_decide, PMF.bind_map]
  simp only [multiCommitExperiment, BlindCom.toCommitmentScheme, Commitment.Scheme.commitment,
    actUnlinkHideProg, ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_pure,
    ProbOracleComp.run_simulateState, ProbOracleComp.eval_runState, pmf_norm]
  refine congrArg _ (funext fun coin => ?_)
  have horacle : (fun q s => ProbComp.eval
      ((StateT.run (actUnlinkSimStep cfg (decide (coin.val = 1))
        (ProbOracleComp.sample cfg.nfSecretGen)
        (fun m => (0, ·) <$> ProbOracleComp.query
          (⟨m, ⟨dummyNfSec, dummyCtx, 0⟩⟩ : MessagePair (ActComMsg C.NfSecret C.Context)))
        (fun _ s => some <$> ProbOracleComp.sample (cfg.mint.issueProof.simProve s))
        (fun _ _ s _ => some <$> ProbOracleComp.sample (cfg.spendSys.simProve s)) q) s).run
        fun p => Prod.fst <$> ((fun r => (cfg.mint.com.eval (p.select useDummy) r, r)) <$>
          cfg.mint.com.openSample))) =
      actUnlinkHideOracle cfg dummyNfSec dummyCtx (decide (coin.val = 1)) useDummy := by
    funext q s
    dsimp only [StateT.run]
    rw [run_actUnlinkSimStep]
    simp only [actUnlinkHideOracle, ProbOracleComp.run_sample, ProbOracleComp.run_map,
      ProbOracleComp.run_query, Functor.map_map]
    cases useDummy <;> rfl
  rw [horacle]
  simp only [PMF.map, pmf_norm]
  refine congrArg _ (funext fun x => ?_)
  cases x.1 <;> cases decide (coin.val = 1) <;> rfl

/-- Perfect bit-independence at the dummy-commitment hybrid (`H₂`): once all proofs are
witness-free and every commitment carries the fixed dummy message `⟨dummyNfSec, dummyCtx, 0⟩`,
`multiCommitExperiment` on `actUnlinkHideProg` outputs a uniform fair coin. -/
theorem eval_actUnlinkMultiCommit_dummy [DecidableEq C.PK] [DecidableEq C.Context]
    [DecidableEq C.Com] (cfg : ActConfig C) (dummyNfSec : C.NfSecret) (dummyCtx : C.Context)
    (A : ACT.UnlinkAdversary (actTypes C)) :
    (multiCommitExperiment cfg.mint.com.toCommitmentScheme
      (fun _ => actUnlinkHideProg cfg dummyNfSec dummyCtx A) true).eval =
      PMF.uniformOfFintype Bool := by
  rw [eval_actUnlinkMultiCommit]
  have hconst (b : Bool) :
      (ProbOracleComp.runWith (actUnlinkHideOracle cfg dummyNfSec dummyCtx b true) A
          ⟨[], [], [], []⟩).map Prod.fst =
        (ProbOracleComp.runWith (fun q s => (actUnlinkBlindStep cfg dummyNfSec dummyCtx q s).eval)
          A ⟨[], [], [], []⟩).map Prod.fst := by
    have h1 := ProbOracleComp.runWith_map_fst_of_invariant
      (actUnlinkHideOracle cfg dummyNfSec dummyCtx b true)
      (fun q s => (actUnlinkSlimStep cfg dummyNfSec dummyCtx b q s).eval)
      toSlimState (fun _ => True) (fun _ _ _ _ _ _ => trivial)
      (fun q s _ => toSlimState_step cfg dummyNfSec dummyCtx b q s) A ⟨[], [], [], []⟩ trivial
    have h2 := ProbOracleComp.runWith_map_fst_simulation_of_invariant
      (fun q s => (actUnlinkBlindStep cfg dummyNfSec dummyCtx q s).eval)
      (fun q s => (actUnlinkSlimStep cfg dummyNfSec dummyCtx b q s).eval)
      (randSlimState cfg) (fun _ => True) (fun _ _ _ _ _ _ => trivial)
      (fun q s _ => randSlimState_step cfg dummyNfSec dummyCtx b q s) A ⟨[], [], [], []⟩ trivial
    simp only [toSlimState, List.map_nil] at h1
    simp only [randSlimState, sampleList, PMF.pure_map, PMF.pure_bind] at h2
    exact h1.trans h2.symm
  simp_rw [hconst]
  exact Game.uniform_bool_bind_map_beq_const _


end UnlinkabilityHops

end Cslib.Crypto.AnonymousToken.MintPresent
