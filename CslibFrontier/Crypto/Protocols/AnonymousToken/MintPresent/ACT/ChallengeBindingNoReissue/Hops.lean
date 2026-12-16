/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.ACT.ChallengeBinding
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.ACT.Conservation
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.SuppCases

/-!
# Latched-State Reductions and Events 1–4 for Non-Reissue ACT Challenge Binding

Defines the no-reissue query predicate (`isNotColludingIssue`), latched first-fresh-spend state
(`ActNoReissueState`), parameterized transition (`actNoReissueStep`), and explicit reduction
programs (`actNoReissueSimExtAdv`, `actNoReissueSigForger`, `actNoReissueTagCollider`,
`actNoReissueComBinder`, `actNoReissueOpenInverter`), together with their query/credit bounds, the
ghost-to-latched coupling, and the per-event bounds for Sim-Ext, signature EUF-CMA, tag collision,
and commitment binding.

## Scope

All security bounds in this module are **original concrete, finite-query reduction lemmas**
(`Adv(A) ≤ ∑ Adv(B_A)`) over `ProbComp` and `ProbOracleComp` with explicit reduction programs and
explicit `IsQueryBounded` query bounds. They are **not** asymptotic PPT security theorems (no
Turing-machine runtime certificates; tracked under `#7068`). The top-level 7-term non-reissue
challenge-binding theorem combining these four events with opening inversion is proved in
`MintPresent.ACT.ChallengeBindingNoReissue`.

## Main definitions

* `Cslib.Crypto.AnonymousToken.MintPresent.isNotColludingIssue`: query predicate ruling out
  colluding `.issue` queries in `ACT.chalBindExperiment`.
* `Cslib.Crypto.AnonymousToken.MintPresent.ActNoReissueState`,
  `Cslib.Crypto.AnonymousToken.MintPresent.actNoReissueStep`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ActNoReissueState.pickFresh`: latched first-fresh-spend
  state, parameterized transition, and fresh-statement extractor.
* `Cslib.Crypto.AnonymousToken.MintPresent.actNoReissueSimExtAdv`,
  `Cslib.Crypto.AnonymousToken.MintPresent.actNoReissueSigForger`,
  `Cslib.Crypto.AnonymousToken.MintPresent.actNoReissueTagCollider`,
  `Cslib.Crypto.AnonymousToken.MintPresent.actNoReissueComBinder`,
  `Cslib.Crypto.AnonymousToken.MintPresent.actNoReissueOpenInverter`: explicit Sim-Ext, EUF-CMA,
  tag-collision, commitment-binding, and opening-inversion reductions.

## Main results

* `Cslib.Crypto.AnonymousToken.MintPresent.actNoReissueSimExtAdv_queryBound`,
  `Cslib.Crypto.AnonymousToken.MintPresent.actNoReissueSigForger_queryBound`: explicit `Q`-query
  bounds on the Sim-Ext and EUF-CMA reductions.
* `Cslib.Crypto.AnonymousToken.MintPresent.actNoReissueComBinder_credits_le`: every binding
  collision candidate emitted by `actNoReissueComBinder` carries credits `≤ cfg.maxCredit` on both
  sides.
* `Cslib.Crypto.AnonymousToken.MintPresent.succProb_simExt_le_noReissue_pickFresh`: ghost-to-latched
  coupling showing that every no-reissue adversary win in `G₂'` triggers `pickFresh`.
* `Cslib.Crypto.AnonymousToken.MintPresent.succProb_noReissue_simExt_le`,
  `Cslib.Crypto.AnonymousToken.MintPresent.succProb_noReissue_sig_le`,
  `Cslib.Crypto.AnonymousToken.MintPresent.succProb_noReissue_tag_le`,
  `Cslib.Crypto.AnonymousToken.MintPresent.succProb_noReissue_bind_le`: concrete event bounds for
  Sim-Ext failure, signature EUF-CMA forgery, tag-commitment collision, and commitment binding.

## References

* [*VOLE-ACT*][VOLEACT2026], Protocol Specification (`#issuance`, `#spending`).
* [C. Patton, T. Zhang, *vole-mole*][VoleMole2026], generic commit-and-prove ACT challenge binding.
-/

public section

namespace Cslib.Crypto.AnonymousToken.MintPresent

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.ProbOracleComp (simulateState)
open scoped ENNReal NNReal

section ChalBindNoReissueHops

variable {C : ActCarriers}

/-! ### Non-reissue spend challenge binding (`ACT-ChalBind-NoReissue`) -/

/-- Query predicate characterizing the non-colluding-issuance setting (`ACT-ChalBind-NoReissue`):
the adversary makes no colluding `.issue` queries (it may still make arbitrary `.spend`, `.refund`,
`.clientIssue`, `.clientSpend`, and `.clientFinalize` queries). Note: even a *single*
pre-challenge `.issue` query allows a raw-`nf` attack by choosing `nf_next := nf₀` in a subsequent
`.spend` + `.refund`. -/
@[expose] def isNotColludingIssue {T : ACT.Types} : ACT.ChalBindQuery T → Prop
  | .issue _ _ _ => False
  | _ => True

/-- State for the latched first-fresh-spend `G₂` execution used in `ACT-ChalBind-NoReissue`. Once
`firstFresh` is set, no further signing or simulation calls are issued, guaranteeing every signed
target was formed from an honest dummy commitment in `honestComs`. -/
structure ActNoReissueState (C : ActCarriers) where
  /-- Base simulated challenge-binding state. -/
  base : ActChalBindSimState C
  /-- All statements passed to `spendSys.simProve` so far. -/
  simStmts : List (ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com)
  /-- All honest dummy commitments `(c_i, r_i)` allocated so far (in allocation order). -/
  honestComs : List (C.Com × C.Opening)
  /-- All `(c, attr)` pairs submitted to the signing oracle before `firstFresh` latched. -/
  signed : List (ActTagPair C.Com C.Context)
  /-- First verifying `.spend` whose statement was absent from `simStmts`. -/
  firstFresh : Option (ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com × C.SpendProof)

/-- Latched `G₂` step parameterized by abstract signing and `spendSim` effects (so the Sim-Ext,
EUF-CMA, tag-collision, commitment-binding, and opening-inversion reductions share one exact
transition). -/
@[expose] def actNoReissueStep {m : Type → Type} [Monad m]
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (dummyMsg : ActComMsg C.NfSecret C.Context) (pk : C.PK)
    (liftSample : ∀ {α : Type}, ProbComp α → m α)
    (doSign : C.Target → m C.Sig)
    (doSimSpend : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com → m C.SpendProof)
    (allocCom : ℕ → m (C.Com × C.Opening))
    (q : ACT.ChalBindQuery (actTypes C)) (st : ActNoReissueState C) :
    m (ACT.chalBindReply (actTypes C) q × ActNoReissueState C) :=
  if st.firstFresh.isSome then
    match q with
    | .issue _ _ _ | .spend _ _ _ | .refund _ _ | .clientIssue _ _
    | .clientSpend _ _ _ | .clientFinalize _ _ => pure (none, st)
  else match q with
  | .issue _ _ _ => pure (none, st)
  | .spend req ctxIss chal =>
    let stmt : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com :=
      ⟨pk, ctxIss, chal, req.nf, req.debit, req.cNext⟩
    if !(decide (req.debit ≤ cfg.maxCredit) && cfg.spendSys.verify stmt req.proof) then
      pure (none, st)
    else if decide (stmt ∈ st.simStmts) then
      let rid := st.base.pendingRef.length
      pure (some ⟨req.nf, req.debit, rid⟩,
        { st with base := { st.base with
            pendingRef := st.base.pendingRef ++ [some ⟨req.cNext, ctxIss⟩] } })
    else
      pure (none, { st with firstFresh := some (stmt, req.proof) })
  | .refund rid amount =>
    match st.base.pendingRef[rid]? with
    | some (some refSt) =>
      let st' := { st with base := { st.base with pendingRef := st.base.pendingRef.set rid none } }
      if !decide (amount ≤ cfg.maxCredit) then pure (none, st')
      else do
        let attr : ActTagAttr C.Context := ⟨false, amount, refSt.ctxIss⟩
        let σ ← doSign (cfg.mint.tag refSt.cNext attr)
        return (some ⟨amount, σ⟩, { st' with signed := ⟨refSt.cNext, attr⟩ :: st'.signed })
    | _ => pure (none, st)
  | .clientIssue c₀ ctxIss =>
    if !(decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit) && actValidInitCredit cfg c₀) then pure (none, st)
    else do
      let (c, r) ← allocCom st.honestComs.length
      let stC := { st with honestComs := st.honestComs ++ [(c, r)] }
      let pf ← liftSample (cfg.mint.issueProof.simProve ⟨ctxIss, c₀, c⟩)
      if !cfg.mint.issueProof.verify ⟨ctxIss, c₀, c⟩ pf then return (none, stC)
      let attr := actIssueAttr cfg.proofFreeIssue c₀ ctxIss
      let σ ← doSign (cfg.mint.tag c attr)
      let stS := { stC with signed := ⟨c, attr⟩ :: stC.signed }
      if !cfg.mint.sig.verify pk (cfg.mint.tag c attr) σ then return (none, stS)
      let tInit := if cfg.proofFreeIssue then 0 else c₀
      let xInit := if cfg.proofFreeIssue then c₀ else 0
      let tid := stS.base.tokens.length
      return (some ⟨tid, ⟨c, pf⟩, ⟨c₀, σ⟩⟩,
        { stS with base := { stS.base with tokens := stS.base.tokens ++
            [some ⟨0, ctxIss, dummyMsg.nfSec, tInit, xInit, cfg.proofFreeIssue, c, σ⟩] } })
  | .clientSpend tid chal debit =>
    match st.base.tokens[tid]? with
    | some (some ht) =>
      if !decide (debit ≤ cfg.maxCredit ∧ debit ≤ ht.t + ht.x ∧
          ht.t + ht.x - debit ≤ cfg.maxCredit) then pure (none, st)
      else do
        let nfSec ← liftSample cfg.nfSecretGen
        let (cNext, rNext) ← allocCom st.honestComs.length
        let tNext := ht.t + ht.x - debit
        let nf := cfg.deriveNf nfSec
        let stmt : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com :=
          ⟨pk, ht.ctxIss, chal, nf, debit, cNext⟩
        let pf ← doSimSpend stmt
        let psid := st.base.pendingSpends.length
        return (some (psid, ⟨nf, debit, cNext, pf⟩),
          { st with
            honestComs := st.honestComs ++ [(cNext, rNext)]
            simStmts := stmt :: st.simStmts
            base := { st.base with
              tokens := st.base.tokens.set tid none
              pendingSpends := st.base.pendingSpends ++
                [some ⟨0, ht.ctxIss, dummyMsg.nfSec, tNext, cNext⟩]
              honestNullifiers := nf :: st.base.honestNullifiers
              logged := ⟨nf, ht.ctxIss, chal, debit⟩ :: st.base.logged } })
    | _ => pure (none, st)
  | .clientFinalize psid resp =>
    match st.base.pendingSpends[psid]? with
    | some (some hps) =>
      if decide (resp.refund ≤ cfg.maxCredit) &&
          cfg.mint.sig.verify pk
            (cfg.mint.tag hps.cNext ⟨false, resp.refund, hps.ctxIss⟩) resp.sig then
        let tid := st.base.tokens.length
        pure (some tid,
          { st with base := { st.base with
              pendingSpends := st.base.pendingSpends.set psid none
              tokens := st.base.tokens ++ [some ⟨0, hps.ctxIss, dummyMsg.nfSec, hps.tNext,
                resp.refund, false, hps.cNext, resp.sig⟩] } })
      else pure (none, st)
    | _ => pure (none, st)

/-- Extract the first fresh verifying `(stmt, proof)` from a completed latched `NoReissue` run. -/
@[expose] def ActNoReissueState.pickFresh
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (pk : C.PK) (st : ActNoReissueState C)
    (out : ACT.ChalBindOutput (actTypes C)) :
    Option (ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com × C.SpendProof) :=
  match st.firstFresh with
  | some sp => some sp
  | none =>
    let stmt : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com :=
      ⟨pk, out.ctxIss, out.chal, out.req.nf, out.req.debit, out.req.cNext⟩
    if decide (out.req.debit ≤ cfg.maxCredit) && cfg.spendSys.verify stmt out.req.proof &&
        decide (stmt ∉ st.simStmts) then
      some (stmt, out.req.proof)
    else none

/-- Extractor-independent Sim-Ext adversary for `ACT-ChalBind-NoReissue`. -/
@[expose] def actNoReissueSimExtAdv
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (mode : ACT.VerifiabilityMode)
    (dummyNfSec : C.NfSecret) (dummyCtx : C.Context)
    (A : ACT.ChalBindAdversary (actTypes C)) :
    ProbOracleComp
      (fun _ : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com => C.SpendProof)
      (Option (ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com × C.SpendProof)) := do
  let (pk, sk) ← ProbOracleComp.sample cfg.mint.sig.keyGen
  let vk? : Option C.PK := match mode with | .pub => some pk | .priv => none
  let dm : ActComMsg C.NfSecret C.Context := ⟨dummyNfSec, dummyCtx, 0⟩
  let (out, st) ← (simulateState
    (actNoReissueStep cfg dm pk ProbOracleComp.sample
      (fun t => ProbOracleComp.sample (cfg.mint.sig.sign sk t))
      ProbOracleComp.query
      (fun _ => ProbOracleComp.sample ((fun r => (cfg.mint.com.eval dm r, r)) <$>
        cfg.mint.com.openSample)))
    (A pk vk?)).run ⟨⟨[], [], [], [], []⟩, [], [], [], none⟩
  return st.pickFresh cfg pk out

/-- Explicit EUF-CMA forger for `ACT-ChalBind-NoReissue`. -/
@[expose] def actNoReissueSigForger
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com] [Inhabited C.Target] [Inhabited C.Sig]
    (cfg : ActConfig C) (mode : ACT.VerifiabilityMode)
    (dummyNfSec : C.NfSecret) (dummyCtx : C.Context)
    (spendExtract : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com →
      C.SpendProof → Option (ActSpendWit C.NfSecret C.Opening C.Com C.Sig))
    (A : ACT.ChalBindAdversary (actTypes C)) :
    Signature.Forger C.PK C.Target C.Sig := fun pk => do
  let vk? : Option C.PK := match mode with | .pub => some pk | .priv => none
  let dm : ActComMsg C.NfSecret C.Context := ⟨dummyNfSec, dummyCtx, 0⟩
  let (out, st) ← (simulateState
    (actNoReissueStep cfg dm pk ProbOracleComp.sample
      ProbOracleComp.query
      (fun s => ProbOracleComp.sample (cfg.spendSys.simProve s))
      (fun _ => ProbOracleComp.sample ((fun r => (cfg.mint.com.eval dm r, r)) <$>
        cfg.mint.com.openSample)))
    (A pk vk?)).run ⟨⟨[], [], [], [], []⟩, [], [], [], none⟩
  match (st.pickFresh cfg pk out).bind (fun sp => (spendExtract sp.1 sp.2).map (sp.1, ·)) with
  | some (stmt, w) => return (cfg.mint.tag w.c ⟨w.isInit, w.x, stmt.ctxIss⟩, w.s)
  | none => return (default, default)

/-- Explicit tag-commitment collision reduction for `ACT-ChalBind-NoReissue`. -/
@[expose] def actNoReissueTagCollider
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com] [DecidableEq C.Target]
    (cfg : ActConfig C) (mode : ACT.VerifiabilityMode)
    (dummyNfSec : C.NfSecret) (dummyCtx : C.Context)
    (spendExtract : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com →
      C.SpendProof → Option (ActSpendWit C.NfSecret C.Opening C.Com C.Sig))
    (A : ACT.ChalBindAdversary (actTypes C)) :
    ProbComp (Option (ActTagPair C.Com C.Context × ActTagPair C.Com C.Context)) := do
  let (pk, sk) ← cfg.mint.sig.keyGen
  let vk? : Option C.PK := match mode with | .pub => some pk | .priv => none
  let dm : ActComMsg C.NfSecret C.Context := ⟨dummyNfSec, dummyCtx, 0⟩
  let (out, st) ← ((A pk vk?).runState
    (actNoReissueStep cfg dm pk id (cfg.mint.sig.sign sk) cfg.spendSys.simProve
      (fun _ => (fun r => (cfg.mint.com.eval dm r, r)) <$> cfg.mint.com.openSample))).run
    ⟨⟨[], [], [], [], []⟩, [], [], [], none⟩
  match (st.pickFresh cfg pk out).bind (fun sp => (spendExtract sp.1 sp.2).map (sp.1, ·)) with
  | none => return none
  | some (stmt, w) =>
    let p₂ : ActTagPair C.Com C.Context := ⟨w.c, ⟨w.isInit, w.x, stmt.ctxIss⟩⟩
    return (st.signed.find? fun p₁ =>
      actTagDistinctCom p₁ p₂ &&
        decide (cfg.mint.tag p₁.c p₁.attr = cfg.mint.tag p₂.c p₂.attr)).map (·, p₂)

/-- Explicit commitment-binding reduction for `ACT-ChalBind-NoReissue`. -/
@[expose] def actNoReissueComBinder
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (mode : ACT.VerifiabilityMode)
    (dummyNfSec : C.NfSecret) (dummyCtx : C.Context)
    (spendExtract : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com →
      C.SpendProof → Option (ActSpendWit C.NfSecret C.Opening C.Com C.Sig))
    (A : ACT.ChalBindAdversary (actTypes C)) :
    Unit → ProbComp (Commitment.BindingCollision
      (ActComMsg C.NfSecret C.Context) C.Com C.Opening) := fun _ => do
  let (pk, sk) ← cfg.mint.sig.keyGen
  let vk? : Option C.PK := match mode with | .pub => some pk | .priv => none
  let dm : ActComMsg C.NfSecret C.Context := ⟨dummyNfSec, dummyCtx, 0⟩
  let (out, st) ← ((A pk vk?).runState
    (actNoReissueStep cfg dm pk id (cfg.mint.sig.sign sk) cfg.spendSys.simProve
      (fun _ => (fun r => (cfg.mint.com.eval dm r, r)) <$> cfg.mint.com.openSample))).run
    ⟨⟨[], [], [], [], []⟩, [], [], [], none⟩
  match (st.pickFresh cfg pk out).bind (fun sp => (spendExtract sp.1 sp.2).map (sp.1, ·)) with
  | some (stmt, w) =>
    match st.honestComs.find? (fun cr => decide (cr.1 = w.c)) with
    | some (ci, ri) =>
      if checkActSpendRel cfg.maxCredit cfg.proofFreeIssue cfg.deriveNf cfg.mint.com
          cfg.mint.tag cfg.mint.sig stmt w then
        return ⟨ci, dm, ri, ⟨w.nfSec, stmt.ctxIss, w.t⟩, w.r⟩
      else
        return ⟨ci, dm, ri, dm, ri⟩
    | none =>
      let r₀ ← cfg.mint.com.openSample
      return ⟨cfg.mint.com.eval dm r₀, dm, r₀, dm, r₀⟩
  | none =>
    let r₀ ← cfg.mint.com.openSample
    return ⟨cfg.mint.com.eval dm r₀, dm, r₀, dm, r₀⟩

/-- Explicit opening-inversion reduction for `ACT-ChalBind-NoReissue`: plants challenge commitment
`cStar = Com(dummyMsg, r*)` at a uniformly guessed honest commitment slot `j* < Q` and outputs the
extracted opening `w.r`. -/
@[expose] def actNoReissueOpenInverter
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (mode : ACT.VerifiabilityMode)
    (dummyNfSec : C.NfSecret) (dummyCtx : C.Context) (Q : ℕ)
    (spendExtract : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com →
      C.SpendProof → Option (ActSpendWit C.NfSecret C.Opening C.Com C.Sig))
    (A : ACT.ChalBindAdversary (actTypes C)) (cStar : C.Com) :
    ProbComp C.Opening :=
  match Q with
  | 0 => cfg.mint.com.openSample
  | q + 1 => do
    let jStar ← ProbComp.unifFin q
    let (pk, sk) ← cfg.mint.sig.keyGen
    let vk? : Option C.PK := match mode with | .pub => some pk | .priv => none
    let dm : ActComMsg C.NfSecret C.Context := ⟨dummyNfSec, dummyCtx, 0⟩
    let (out, st) ← ((A pk vk?).runState
      (actNoReissueStep cfg dm pk id (cfg.mint.sig.sign sk) cfg.spendSys.simProve
        (fun idx => do
          let r ← cfg.mint.com.openSample
          return (if idx = jStar.val then cStar else cfg.mint.com.eval dm r, r)))).run
      ⟨⟨[], [], [], [], []⟩, [], [], [], none⟩
    match (st.pickFresh cfg pk out).bind (fun sp => spendExtract sp.1 sp.2) with
    | some w => return w.r
    | none => cfg.mint.com.openSample

/-! #### Query bounds and binding-collision credit bounds -/

private lemma actNoReissueStep_isQueryBounded {Query' : Type} {spec' : Query' → Type}
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (dm : ActComMsg C.NfSecret C.Context) (pk : C.PK)
    (doSign : C.Target → ProbOracleComp spec' C.Sig)
    (doSimSpend : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com →
      ProbOracleComp spec' C.SpendProof)
    (allocCom : ℕ → ProbOracleComp spec' (C.Com × C.Opening))
    {kSign kSim : ℕ}
    (hSign : ∀ t, (doSign t).IsQueryBounded kSign)
    (hSim : ∀ s, (doSimSpend s).IsQueryBounded kSim)
    (hAlloc : ∀ n, (allocCom n).IsQueryBounded 0)
    (q : ACT.ChalBindQuery (actTypes C)) (st : ActNoReissueState C) :
    (actNoReissueStep cfg dm pk ProbOracleComp.sample doSign doSimSpend allocCom q
      st).IsQueryBounded (max kSign kSim) := by
  cases hff : st.firstFresh.isSome
  · cases q with
    | issue _ _ _ =>
      simp only [actNoReissueStep, hff, Bool.false_eq_true, ↓reduceIte]; exact .pure _ _
    | spend _ _ _ =>
      dsimp only [actNoReissueStep]
      simp only [hff, Bool.false_eq_true, ↓reduceIte]
      split
      · exact .pure _ _
      · split <;> exact .pure _ _
    | refund rid _ =>
      dsimp only [actNoReissueStep]
      simp only [hff, Bool.false_eq_true, ↓reduceIte]
      rcases st.base.pendingRef[rid]? with _ | _ | _
      · exact .pure _ _
      · exact .pure _ _
      · dsimp only
        split
        · exact .pure _ _
        · exact ((hSign _).bind_zero_right fun _ => .pure _ 0).mono (Nat.le_max_left _ _)
    | clientIssue _ _ =>
      dsimp only [actNoReissueStep]
      simp only [hff, Bool.false_eq_true, ↓reduceIte]
      split
      · exact .pure _ _
      · refine (hAlloc _).bind_zero_left fun _ =>
          ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
        split
        · exact .pure _ _
        · refine ((hSign _).bind_zero_right fun _ => ?_).mono (Nat.le_max_left _ _)
          split <;> exact .pure _ 0
    | clientSpend tid _ _ =>
      dsimp only [actNoReissueStep]
      simp only [hff, Bool.false_eq_true, ↓reduceIte]
      rcases st.base.tokens[tid]? with _ | _ | _
      · exact .pure _ _
      · exact .pure _ _
      · dsimp only
        split
        · exact .pure _ _
        · exact ProbOracleComp.isCostBounded_sample_bind fun _ =>
            (hAlloc _).bind_zero_left fun _ =>
              ((hSim _).bind_zero_right fun _ => .pure _ 0).mono (Nat.le_max_right _ _)
    | clientFinalize psid _ =>
      dsimp only [actNoReissueStep]
      simp only [hff, Bool.false_eq_true, ↓reduceIte]
      rcases st.base.pendingSpends[psid]? with _ | _ | _
      · exact .pure _ _
      · exact .pure _ _
      · dsimp only
        split <;> exact .pure _ _
  · cases q <;> (simp only [actNoReissueStep, hff, ↓reduceIte]; exact .pure _ _)


private lemma actNoReissue_simulate_qb {Query' : Type} {spec' : Query' → Type}
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (dm : ActComMsg C.NfSecret C.Context) (pk : C.PK)
    (signM : C.Target → ProbOracleComp spec' C.Sig)
    (simM : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com →
      ProbOracleComp spec' C.SpendProof)
    (kSign kSim : ℕ) (hmax : max kSign kSim = 1)
    (hSign : ∀ t, (signM t).IsQueryBounded kSign)
    (hSim : ∀ s, (simM s).IsQueryBounded kSim)
    {Q : ℕ}
    {prog : ProbOracleComp (ACT.chalBindReply (actTypes C)) (ACT.ChalBindOutput (actTypes C))}
    (hQ : prog.IsQueryBounded Q) :
    ((simulateState (actNoReissueStep cfg dm pk ProbOracleComp.sample signM simM
        (fun _ => ProbOracleComp.sample ((fun r => (cfg.mint.com.eval dm r, r)) <$>
          cfg.mint.com.openSample))) prog).run
        ⟨⟨[], [], [], [], []⟩, [], [], [], none⟩).IsQueryBounded Q := by
  have hstep := actNoReissueStep_isQueryBounded cfg dm pk signM simM
    (fun _ => ProbOracleComp.sample ((fun r => (cfg.mint.com.eval dm r, r)) <$>
      cfg.mint.com.openSample))
    (kSign := kSign) (kSim := kSim) hSign hSim (fun _ => ProbOracleComp.isCostBounded_sample _ _)
  have hsim := ProbOracleComp.simulateState_isQueryBounded _ hstep hQ
    ⟨⟨[], [], [], [], []⟩, [], [], [], none⟩
  rwa [hmax, one_mul] at hsim

/-- `actNoReissueSimExtAdv` makes at most `Q` simulation queries to `spendSys.simProve`. -/
theorem actNoReissueSimExtAdv_queryBound
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (mode : ACT.VerifiabilityMode)
    (dummyNfSec : C.NfSecret) (dummyCtx : C.Context)
    (A : ACT.ChalBindAdversary (actTypes C)) {Q : ℕ}
    (hQ : ∀ pk vk?, (A pk vk?).IsQueryBounded Q) :
    (actNoReissueSimExtAdv cfg mode dummyNfSec dummyCtx A).IsQueryBounded Q := by
  dsimp only [actNoReissueSimExtAdv]
  refine ProbOracleComp.isCostBounded_sample_bind fun kp => ?_
  exact (actNoReissue_simulate_qb cfg ⟨dummyNfSec, dummyCtx, 0⟩ kp.1
    (fun t => ProbOracleComp.sample (cfg.mint.sig.sign kp.2 t)) ProbOracleComp.query
    0 1 (Nat.max_eq_right (Nat.zero_le 1))
    (fun _ => ProbOracleComp.isCostBounded_sample _ _)
    (fun _ => ProbOracleComp.isCostBounded_query _ _)
    (hQ kp.1
      (match (generalizing := false) mode with | .pub => some kp.1 | .priv => none))).bind_pure

/-- `actNoReissueSigForger` makes at most `Q` signing queries to `mint.sig.sign`. -/
theorem actNoReissueSigForger_queryBound
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com] [Inhabited C.Target] [Inhabited C.Sig]
    (cfg : ActConfig C) (mode : ACT.VerifiabilityMode)
    (dummyNfSec : C.NfSecret) (dummyCtx : C.Context)
    (spendExtract : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com →
      C.SpendProof → Option (ActSpendWit C.NfSecret C.Opening C.Com C.Sig))
    (A : ACT.ChalBindAdversary (actTypes C)) {Q : ℕ}
    (hQ : ∀ pk vk?, (A pk vk?).IsQueryBounded Q) (pk : C.PK) :
    (actNoReissueSigForger cfg mode dummyNfSec dummyCtx spendExtract A pk).IsQueryBounded Q := by
  dsimp only [actNoReissueSigForger]
  have hsim := actNoReissue_simulate_qb cfg ⟨dummyNfSec, dummyCtx, 0⟩ pk
    ProbOracleComp.query (fun s => ProbOracleComp.sample (cfg.spendSys.simProve s))
    1 0 (Nat.max_eq_left (Nat.zero_le 1))
    (fun _ => ProbOracleComp.isCostBounded_query _ _)
    (fun _ => ProbOracleComp.isCostBounded_sample _ _)
    (hQ pk (match (generalizing := false) mode with | .pub => some pk | .priv => none))
  refine hsim.bind_zero_right fun ⟨out, st⟩ => ?_
  cases (st.pickFresh cfg pk out).bind (fun sp => (spendExtract sp.1 sp.2).map (sp.1, ·)) <;>
    exact .pure _ 0

/-- Every `BindingCollision` in the support of `actNoReissueComBinder` carries credits
`≤ cfg.maxCredit` on both sides (since `dummyMsg.credit = 0` and `w` passes `checkActSpendRel`). -/
theorem actNoReissueComBinder_credits_le
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (mode : ACT.VerifiabilityMode)
    (dummyNfSec : C.NfSecret) (dummyCtx : C.Context)
    (spendExtract : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com →
      C.SpendProof → Option (ActSpendWit C.NfSecret C.Opening C.Com C.Sig))
    (A : ACT.ChalBindAdversary (actTypes C))
    {col : Commitment.BindingCollision (ActComMsg C.NfSecret C.Context) C.Com C.Opening}
    (hmem : col ∈ (ProbComp.eval
      (actNoReissueComBinder cfg mode dummyNfSec dummyCtx spendExtract A ())).support) :
    col.msg₀.credit ≤ cfg.maxCredit ∧ col.msg₁.credit ≤ cfg.maxCredit := by
  supp_cases hmem [actNoReissueComBinder] with ⟨kp, _, ⟨out, st⟩, _, hmem⟩
  cases hopt : (st.pickFresh cfg kp.1 out).bind
      (fun sp => (spendExtract sp.1 sp.2).map (sp.1, ·)) with
  | none =>
    simp only [hopt] at hmem
    supp_cases hmem
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | some sw =>
    rcases sw with ⟨stmt, w⟩
    simp only [hopt] at hmem
    cases hfind : st.honestComs.find? (fun cr => decide (cr.1 = w.c)) with
    | none =>
      simp only [hfind] at hmem
      supp_cases hmem
      exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    | some cr =>
      rcases cr with ⟨ci, ri⟩
      simp only [hfind] at hmem
      cases hchk : checkActSpendRel cfg.maxCredit cfg.proofFreeIssue cfg.deriveNf cfg.mint.com
          cfg.mint.tag cfg.mint.sig stmt w
      · simp only [hchk, Bool.false_eq_true, ↓reduceIte] at hmem
        supp_cases hmem
        exact ⟨Nat.zero_le _, Nat.zero_le _⟩
      · simp only [hchk, ↓reduceIte] at hmem
        supp_cases hmem
        exact ⟨Nat.zero_le _, ((checkActSpendRel_eq_true_iff ..).mp hchk).t_le⟩


/-! #### Ghost-to-latched coupling and `ActNoReissueState` invariants -/

/-- Concrete `PMF` transition oracle for the latched non-reissue state machine
`actNoReissueStep` instantiated with real signing, simulated spend proofs, and dummy-message
honest commitments. -/
@[expose] noncomputable def actNoReissueOracle
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (dm : ActComMsg C.NfSecret C.Context) (pk : C.PK) (sk : C.SK)
    (q : ACT.ChalBindQuery (actTypes C)) (st : ActNoReissueState C) :
    PMF (ACT.chalBindReply (actTypes C) q × ActNoReissueState C) :=
  ProbComp.eval (actNoReissueStep cfg dm pk id (cfg.mint.sig.sign sk) cfg.spendSys.simProve
    (fun _ => (fun r => (cfg.mint.com.eval dm r, r)) <$> cfg.mint.com.openSample) q st)

/-- Joint key-generation and latched oracle execution distribution for
`ACT-ChalBind-NoReissue`. -/
@[expose] noncomputable def actNoReissueRun
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (mode : ACT.VerifiabilityMode)
    (dummyNfSec : C.NfSecret) (dummyCtx : C.Context)
    (A : ACT.ChalBindAdversary (actTypes C)) :
    PMF ((C.PK × C.SK) × (ACT.ChalBindOutput (actTypes C) × ActNoReissueState C)) :=
  let dm : ActComMsg C.NfSecret C.Context := ⟨dummyNfSec, dummyCtx, 0⟩
  cfg.mint.sig.keyGen.eval.bind fun kp =>
    (ProbOracleComp.runWith (actNoReissueOracle cfg dm kp.1 kp.2)
      (A kp.1 (match (generalizing := false) mode with | .pub => some kp.1 | .priv => none))
      ⟨⟨[], [], [], [], []⟩, [], [], [], none⟩).map (kp, ·)

private noncomputable def actNoReissueGhostOracle
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (dm : ActComMsg C.NfSecret C.Context) (pk : C.PK) (sk : C.SK)
    (q : ACT.ChalBindQuery (actTypes C)) (st : ActNoReissueState C) :
    PMF (ACT.chalBindReply (actTypes C) q × ActNoReissueState C) :=
  match q with
  | .spend req ctxIss chal =>
    let stmt : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com :=
      ⟨pk, ctxIss, chal, req.nf, req.debit, req.cNext⟩
    if !(decide (req.debit ≤ cfg.maxCredit) && cfg.spendSys.verify stmt req.proof) then
      PMF.pure (none, st)
    else
      let rid := st.base.pendingRef.length
      let ff := if decide (stmt ∈ st.simStmts) then st.firstFresh
        else st.firstFresh.orElse fun _ => some (stmt, req.proof)
      PMF.pure (some ⟨req.nf, req.debit, rid⟩,
        { st with
          firstFresh := ff
          base := { st.base with
            pendingRef := st.base.pendingRef ++ [some ⟨req.cNext, ctxIss⟩] } })
  | other =>
    (actNoReissueOracle cfg dm pk sk other { st with firstFresh := none }).map
      fun ⟨a, s'⟩ => (a, { s' with firstFresh := st.firstFresh })

private lemma actNoReissueGhost_proj_step
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (dm : ActComMsg C.NfSecret C.Context) (pk : C.PK) (sk : C.SK)
    (q : ACT.ChalBindQuery (actTypes C)) (st : ActNoReissueState C)
    (hq : isNotColludingIssue q) :
    (actNoReissueGhostOracle cfg dm pk sk q st).bind
        (fun x => (PMF.pure x.2.base).map (x.1, ·)) =
      (PMF.pure st.base).bind (fun s =>
        ProbComp.eval (((actChalBindSimExtHandler cfg dm pk sk q).run s).run
          cfg.spendSys.simProve)) := by
  simp only [PMF.pure_map, PMF.pure_bind]
  cases q with
  | issue _ _ _ => exact False.elim hq
  | spend req ctxIss chal =>
    dsimp only [actNoReissueGhostOracle, actChalBindSimExtHandler, StateT.run]
    cases decide (req.debit ≤ cfg.maxCredit) &&
        cfg.spendSys.verify ⟨pk, ctxIss, chal, req.nf, req.debit, req.cNext⟩ req.proof <;>
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        ProbOracleComp.run_pure, pmf_norm]
  | refund rid amount =>
    dsimp only [actNoReissueGhostOracle, actNoReissueOracle, actNoReissueStep,
      actChalBindSimExtHandler, StateT.run]
    rcases st.base.pendingRef[rid]? with _ | _ | refSt <;>
      try (simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_pure,
        pmf_norm]; done)
    cases decide (amount ≤ cfg.maxCredit) <;>
      simp only [Option.isSome_none, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_pure, pmf_norm]
  | clientIssue c₀ ctxIss =>
    dsimp only [actNoReissueGhostOracle, actNoReissueOracle, actNoReissueStep,
      actChalBindSimExtHandler, StateT.run]
    cases decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit) && actValidInitCredit cfg c₀
    · simp only [Option.isSome_none, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        ProbOracleComp.run_pure, pmf_norm]
    · simp only [Option.isSome_none, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        ProbOracleComp.run_bind, ProbOracleComp.run_sample, id_eq, pmf_norm]
      refine congrArg _ (funext fun r => congrArg _ (funext fun pf => ?_))
      cases cfg.mint.issueProof.verify ⟨ctxIss, c₀, cfg.mint.com.eval dm r⟩ pf
      · simp only [Bool.not_false, ↓reduceIte, ProbOracleComp.run_pure, pmf_norm]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_bind,
          ProbOracleComp.run_sample, pmf_norm]
        refine congrArg _ (funext fun σ => ?_)
        cases cfg.mint.sig.verify pk (cfg.mint.tag (cfg.mint.com.eval dm r)
            (actIssueAttr cfg.proofFreeIssue c₀ ctxIss)) σ <;>
          simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            ProbOracleComp.run_pure, pmf_norm]
  | clientSpend tid chal debit =>
    dsimp only [actNoReissueGhostOracle, actNoReissueOracle, actNoReissueStep,
      actChalBindSimExtHandler, StateT.run]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rcases hget : st.base.tokens[tid]? with _ | _ | ht <;>
      try (simp only [ProbOracleComp.run_pure, pmf_norm]; done)
    cases hc : decide (debit ≤ cfg.maxCredit ∧ debit ≤ ht.t + ht.x ∧
        ht.t + ht.x - debit ≤ cfg.maxCredit) <;>
      simp only [hc, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_query,
        ProbOracleComp.run_pure, id_eq, pmf_norm]
  | clientFinalize psid resp =>
    dsimp only [actNoReissueGhostOracle, actNoReissueOracle, actNoReissueStep,
      actChalBindSimExtHandler, StateT.run]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rcases hget : st.base.pendingSpends[psid]? with _ | _ | hps <;>
      try (simp only [ProbOracleComp.run_pure, pmf_norm]; done)
    cases hc : decide (resp.refund ≤ cfg.maxCredit) &&
        cfg.mint.sig.verify pk (cfg.mint.tag hps.cNext ⟨false, resp.refund, hps.ctxIss⟩)
          resp.sig <;>
      simp only [hc, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_pure, pmf_norm]

private lemma actNoReissueGhost_simStmts_logged
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (dm : ActComMsg C.NfSecret C.Context) (pk : C.PK) (sk : C.SK)
    (q : ACT.ChalBindQuery (actTypes C)) (st : ActNoReissueState C)
    (hinv : ∀ s ∈ st.simStmts,
      (⟨s.nf, s.ctxIss, s.chal, s.debit⟩ : ACT.ChalBindEntry (actTypes C)) ∈ st.base.logged)
    (a : ACT.chalBindReply (actTypes C) q) (st' : ActNoReissueState C)
    (hstep : (a, st') ∈ (actNoReissueGhostOracle cfg dm pk sk q st).support) :
    ∀ s ∈ st'.simStmts,
      (⟨s.nf, s.ctxIss, s.chal, s.debit⟩ : ACT.ChalBindEntry (actTypes C)) ∈ st'.base.logged := by
  cases q with
  | spend req ctxIss chal =>
    dsimp only [actNoReissueGhostOracle] at hstep
    split at hstep <;> supp_cases hstep <;> exact hinv
  | issue _ _ _ =>
    simp only [actNoReissueGhostOracle, actNoReissueOracle, actNoReissueStep, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte] at hstep
    supp_cases hstep
    exact hinv
  | refund rid _ =>
    supp_cases hstep [actNoReissueGhostOracle, actNoReissueOracle, actNoReissueStep,
      Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      with ⟨⟨_, _⟩, hstep, rfl, rfl⟩
    rcases hget : st.base.pendingRef[rid]? with _ | _ | _ <;> simp only [hget] at hstep
    · supp_cases hstep
      exact hinv
    · supp_cases hstep
      exact hinv
    · split at hstep <;> supp_cases hstep <;> exact hinv
  | clientIssue _ _ =>
    supp_cases hstep [actNoReissueGhostOracle, actNoReissueOracle, actNoReissueStep,
      Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      with ⟨⟨_, _⟩, hstep, rfl, rfl⟩
    split at hstep
    · supp_cases hstep
      exact hinv
    · supp_cases hstep with ⟨_, _, _, _, hstep⟩
      split at hstep
      · supp_cases hstep
        exact hinv
      · supp_cases hstep with ⟨_, _, hstep⟩
        split at hstep <;> supp_cases hstep <;> exact hinv
  | clientSpend tid _ _ =>
    supp_cases hstep [actNoReissueGhostOracle, actNoReissueOracle, actNoReissueStep,
      Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      with ⟨⟨_, _⟩, hstep, rfl, rfl⟩
    rcases hget : st.base.tokens[tid]? with _ | _ | _ <;> simp only [hget] at hstep
    · supp_cases hstep
      exact hinv
    · supp_cases hstep
      exact hinv
    · split at hstep
      · supp_cases hstep
        exact hinv
      · supp_cases hstep
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hs'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hinv s hs')
  | clientFinalize psid _ =>
    supp_cases hstep [actNoReissueGhostOracle, actNoReissueOracle, actNoReissueStep,
      Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      with ⟨⟨_, _⟩, hstep, rfl, rfl⟩
    rcases hget : st.base.pendingSpends[psid]? with _ | _ | _ <;> simp only [hget] at hstep
    · supp_cases hstep
      exact hinv
    · supp_cases hstep
      exact hinv
    · split at hstep <;> supp_cases hstep <;> exact hinv


private lemma actNoReissueOracle_preserves_firstFresh
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (dm : ActComMsg C.NfSecret C.Context) (pk : C.PK) (sk : C.SK)
    (q : ACT.ChalBindQuery (actTypes C)) (st : ActNoReissueState C)
    (hff : st.firstFresh.isSome = true)
    (a : ACT.chalBindReply (actTypes C) q) (st' : ActNoReissueState C)
    (hstep : (a, st') ∈ (actNoReissueOracle cfg dm pk sk q st).support) :
    st'.firstFresh.isSome = true := by
  cases q <;> (simp only [actNoReissueOracle, actNoReissueStep, hff, ↓reduceIte] at hstep
               supp_cases hstep
               exact hff)

private lemma actNoReissueGhost_preserves_firstFresh
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (dm : ActComMsg C.NfSecret C.Context) (pk : C.PK) (sk : C.SK)
    (q : ACT.ChalBindQuery (actTypes C)) (st : ActNoReissueState C)
    (hff : st.firstFresh.isSome = true)
    (a : ACT.chalBindReply (actTypes C) q) (st' : ActNoReissueState C)
    (hstep : (a, st') ∈ (actNoReissueGhostOracle cfg dm pk sk q st).support) :
    st'.firstFresh.isSome = true := by
  cases q with
  | spend req ctxIss chal =>
    dsimp only [actNoReissueGhostOracle] at hstep
    split at hstep
    · supp_cases hstep; exact hff
    · supp_cases hstep
      obtain ⟨sp, hsp⟩ := Option.isSome_iff_exists.mp hff
      split <;> simp only [hsp, Option.orElse_some, Option.isSome_some]
  | issue _ _ _ | refund _ _ | clientIssue _ _ | clientSpend _ _ _ | clientFinalize _ _ =>
    dsimp only [actNoReissueGhostOracle] at hstep
    supp_cases hstep
    exact hff

private lemma runWith_pickFresh_of_firstFresh
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (pk : C.PK)
    (oracle : (q : ACT.ChalBindQuery (actTypes C)) →
      StateT (ActNoReissueState C) PMF (ACT.chalBindReply (actTypes C) q))
    (hpres : ∀ q s, s.firstFresh.isSome = true →
      ∀ a s', (a, s') ∈ (oracle q s).support → s'.firstFresh.isSome = true)
    (prog : ProbOracleComp (ACT.chalBindReply (actTypes C)) (ACT.ChalBindOutput (actTypes C)))
    (s : ActNoReissueState C) (hs : s.firstFresh.isSome = true) :
    (ProbOracleComp.runWith oracle prog s).map
        (fun x => (x.2.pickFresh cfg pk x.1).isSome) = PMF.pure true := by
  rw [PMF.map]
  refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun ⟨out, s'⟩ hm =>
    ?_).trans (PMF.bind_const _ _)
  have hs' := ProbOracleComp.runWith_invariant oracle (fun t => t.firstFresh.isSome = true)
    hpres prog s hs out s' hm
  obtain ⟨sp, hsp⟩ := Option.isSome_iff_exists.mp hs'
  simp only [Function.comp_def, ActNoReissueState.pickFresh, hsp, Option.isSome_some]


private lemma actNoReissueOracle_firstFresh_none
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (dm : ActComMsg C.NfSecret C.Context) (pk : C.PK) (sk : C.SK)
    (q : ACT.ChalBindQuery (actTypes C)) (hne : ∀ req ctxIss chal, q ≠ .spend req ctxIss chal)
    (s : ActNoReissueState C) (hnone : s.firstFresh = none)
    (a : ACT.chalBindReply (actTypes C) q) (s' : ActNoReissueState C)
    (hm : (a, s') ∈ (actNoReissueOracle cfg dm pk sk q s).support) : s'.firstFresh = none := by
  cases q with
  | spend req ctxIss chal => exact (hne req ctxIss chal rfl).elim
  | issue _ _ _ =>
    simp only [actNoReissueOracle, actNoReissueStep, hnone, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte] at hm
    supp_cases hm
    exact hnone
  | refund rid _ =>
    simp only [actNoReissueOracle, actNoReissueStep, hnone, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte] at hm
    rcases hget : s.base.pendingRef[rid]? with _ | _ | _ <;> simp only [hget] at hm
    · supp_cases hm
      exact hnone
    · supp_cases hm
      exact hnone
    · split at hm <;> supp_cases hm <;> rfl
  | clientIssue _ _ =>
    simp only [actNoReissueOracle, actNoReissueStep, hnone, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte] at hm
    split at hm
    · supp_cases hm
      exact hnone
    · supp_cases hm with ⟨_, _, _, _, hm⟩
      split at hm
      · supp_cases hm
        rfl
      · supp_cases hm with ⟨_, _, hm⟩
        split at hm <;> supp_cases hm <;> rfl
  | clientSpend tid _ _ =>
    simp only [actNoReissueOracle, actNoReissueStep, hnone, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte] at hm
    rcases hget : s.base.tokens[tid]? with _ | _ | _ <;> simp only [hget] at hm
    · supp_cases hm
      exact hnone
    · supp_cases hm
      exact hnone
    · split at hm
      · supp_cases hm
        exact hnone
      · supp_cases hm
        rfl
  | clientFinalize psid _ =>
    simp only [actNoReissueOracle, actNoReissueStep, hnone, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte] at hm
    rcases hget : s.base.pendingSpends[psid]? with _ | _ | _ <;> simp only [hget] at hm
    · supp_cases hm
      exact hnone
    · supp_cases hm
      exact hnone
    · split at hm
      · supp_cases hm
        rfl
      · supp_cases hm
        exact hnone

private lemma actNoReissueGhost_eq_oracle_nonSpend
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (dm : ActComMsg C.NfSecret C.Context) (pk : C.PK) (sk : C.SK)
    (q : ACT.ChalBindQuery (actTypes C)) (hne : ∀ req ctxIss chal, q ≠ .spend req ctxIss chal)
    (s : ActNoReissueState C) (hnone : s.firstFresh = none) :
    actNoReissueGhostOracle cfg dm pk sk q s = actNoReissueOracle cfg dm pk sk q s := by
  have hself : { s with firstFresh := none } = s := by
    cases s
    dsimp only at hnone
    subst hnone
    rfl
  cases q with
  | spend req ctxIss chal => exact (hne req ctxIss chal rfl).elim
  | issue _ _ _ =>
    simp only [actNoReissueGhostOracle, actNoReissueOracle, actNoReissueStep, hnone, hself,
      Option.isSome_none, Bool.false_eq_true, ↓reduceIte, pmf_norm]
  | refund _ _ | clientIssue _ _ | clientSpend _ _ _ | clientFinalize _ _ =>
    simp only [actNoReissueGhostOracle, hself, PMF.map]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun x => PMF.pure x)
      fun ⟨a, s'⟩ hm => ?_).trans (PMF.bind_pure _)
    have hs' := actNoReissueOracle_firstFresh_none cfg dm pk sk _ hne s hnone a s' hm
    cases s'
    dsimp only at hs'
    subst hs'
    simp only [Function.comp_def, hnone]

private lemma runWith_ghost_pickFresh_eq_latched
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (dm : ActComMsg C.NfSecret C.Context) (pk : C.PK) (sk : C.SK)
    (prog : ProbOracleComp (ACT.chalBindReply (actTypes C)) (ACT.ChalBindOutput (actTypes C)))
    (hNoIssue : prog.QueriesSatisfy isNotColludingIssue) (s : ActNoReissueState C) :
    (ProbOracleComp.runWith (actNoReissueGhostOracle cfg dm pk sk) prog s).map
        (fun x => (x.2.pickFresh cfg pk x.1).isSome) =
      (ProbOracleComp.runWith (actNoReissueOracle cfg dm pk sk) prog s).map
        (fun x => (x.2.pickFresh cfg pk x.1).isSome) := by
  induction prog using OracleComp.induction generalizing s with
  | pure a => simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind] at hNoIssue ⊢
    have hq := OracleComp.QueriesSatisfy.liftBind_iff.mp hNoIssue
    rcases q with k | q
    · simp only [← ProbOracleComp.sample_unifFin, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_sample, PMF.map_bind, PMF.bind_map]
      exact congrArg _ (funext fun r => ih r (hq.2 r) s)
    · by_cases hff : s.firstFresh.isSome = true
      · rw [runWith_pickFresh_of_firstFresh cfg pk _
            (actNoReissueGhost_preserves_firstFresh cfg dm pk sk) _ s hff,
          runWith_pickFresh_of_firstFresh cfg pk _
            (actNoReissueOracle_preserves_firstFresh cfg dm pk sk) _ s hff]
      · have hnone : s.firstFresh = none := Option.not_isSome_iff_eq_none.mp hff
        have hstepEq (heq : actNoReissueGhostOracle cfg dm pk sk q s =
            actNoReissueOracle cfg dm pk sk q s) :
            (ProbOracleComp.runWith (actNoReissueGhostOracle cfg dm pk sk)
              (OracleComp.query (.inr q) >>= cont) s).map
                (fun x => (x.2.pickFresh cfg pk x.1).isSome) =
              (ProbOracleComp.runWith (actNoReissueOracle cfg dm pk sk)
                (OracleComp.query (.inr q) >>= cont) s).map
                (fun x => (x.2.pickFresh cfg pk x.1).isSome) := by
          rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind,
            show ProbOracleComp.runWith (actNoReissueGhostOracle cfg dm pk sk)
                (OracleComp.query (.inr q)) s = actNoReissueGhostOracle cfg dm pk sk q s from
              ProbOracleComp.runWith_query _ q s,
            show ProbOracleComp.runWith (actNoReissueOracle cfg dm pk sk)
                (OracleComp.query (.inr q)) s = actNoReissueOracle cfg dm pk sk q s from
              ProbOracleComp.runWith_query _ q s,
            heq, PMF.map_bind, PMF.map_bind]
          exact congrArg _ (funext fun ⟨r, s'⟩ => ih r (hq.2 r) s')
        cases q with
        | issue _ _ _ => exact False.elim hq.1
        | spend req ctxIss chal =>
          let stmt : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com :=
            ⟨pk, ctxIss, chal, req.nf, req.debit, req.cNext⟩
          cases hg : decide (req.debit ≤ cfg.maxCredit) && cfg.spendSys.verify stmt req.proof
          · exact hstepEq (by
              simp only [actNoReissueGhostOracle, actNoReissueOracle, actNoReissueStep, hnone,
                Option.isSome_none, Bool.false_eq_true, ↓reduceIte, stmt, hg, Bool.not_false,
                pmf_norm])
          · cases hmem : decide (stmt ∈ s.simStmts)
            · rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind,
                show ProbOracleComp.runWith (actNoReissueGhostOracle cfg dm pk sk)
                    (OracleComp.query (.inr _)) s = _ from ProbOracleComp.runWith_query _ _ s,
                show ProbOracleComp.runWith (actNoReissueOracle cfg dm pk sk)
                    (OracleComp.query (.inr _)) s = _ from ProbOracleComp.runWith_query _ _ s]
              simp only [actNoReissueGhostOracle, actNoReissueOracle, actNoReissueStep, hnone,
                Option.isSome_none, Bool.false_eq_true, ↓reduceIte, stmt, hg, hmem, Bool.not_true,
                pmf_norm]
              rw [runWith_pickFresh_of_firstFresh cfg pk _
                  (actNoReissueGhost_preserves_firstFresh cfg dm pk sk) _ _ rfl,
                runWith_pickFresh_of_firstFresh cfg pk _
                  (actNoReissueOracle_preserves_firstFresh cfg dm pk sk) _ _ rfl]
            · exact hstepEq (by
                simp only [actNoReissueGhostOracle, actNoReissueOracle, actNoReissueStep, hnone,
                  Option.isSome_none, Bool.false_eq_true, ↓reduceIte, stmt, hg, hmem, Bool.not_true,
                  pmf_norm])
        | refund _ _ | clientIssue _ _ | clientSpend _ _ _ | clientFinalize _ _ =>
          exact hstepEq (actNoReissueGhost_eq_oracle_nonSpend cfg dm pk sk _
            (fun _ _ _ h => by cases h) s hnone)


/-- Ghost-to-latched coupling: for any adversary making zero colluding `.issue` queries,
winning the `G₂'` simulated challenge-binding game occurs with probability at most the
probability that the latched `actNoReissueRun` triggers `pickFresh`. -/
theorem succProb_simExt_le_noReissue_pickFresh
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (mode : ACT.VerifiabilityMode)
    (dummyNfSec : C.NfSecret) (dummyCtx : C.Context)
    (A : ACT.ChalBindAdversary (actTypes C))
    (hNoIssue : ∀ pk vk?, (A pk vk?).QueriesSatisfy isNotColludingIssue) :
    Experiment.succProbability (do
        let (pk, sk) ← cfg.mint.sig.keyGen
        let vk? : Option C.PK := match mode with | .pub => some pk | .priv => none
        let (out, st) ←
          ((simulateState (actChalBindSimExtHandler cfg ⟨dummyNfSec, dummyCtx, 0⟩ pk sk)
            (A pk vk?)).run ⟨[], [], [], [], []⟩).run cfg.spendSys.simProve
        return decide (out.req.debit ≤ cfg.maxCredit) &&
          cfg.spendSys.verify ⟨pk, out.ctxIss, out.chal, out.req.nf, out.req.debit, out.req.cNext⟩
            out.req.proof &&
          decide (out.req.nf ∈ st.honestNullifiers ∧
            (⟨out.req.nf, out.ctxIss, out.chal, out.req.debit⟩ : ACT.ChalBindEntry (actTypes C)) ∉
              st.logged)) ≤
      Game.succProbability ((actNoReissueRun cfg mode dummyNfSec dummyCtx A).map
        fun ⟨⟨pk, _⟩, out, st⟩ => (st.pickFresh cfg pk out).isSome) := by
  let dm : ActComMsg C.NfSecret C.Context := ⟨dummyNfSec, dummyCtx, 0⟩
  let init : ActNoReissueState C := ⟨⟨[], [], [], [], []⟩, [], [], [], none⟩
  refine Game.succProbability_mono ?_
  simp only [actNoReissueRun, ProbOracleComp.run_simulateState, ProbOracleComp.eval_runState,
    PMF.map_bind, PMF.map_comp, Function.comp_def, pmf_norm]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun kp _ => ?_
  have hsim := ProbOracleComp.runWith_simulation_of_queries
    (actNoReissueGhostOracle cfg dm kp.1 kp.2)
    (fun q s => ProbComp.eval (((actChalBindSimExtHandler cfg dm kp.1 kp.2 q).run s).run
      cfg.spendSys.simProve))
    (fun s => PMF.pure s.base) isNotColludingIssue (fun _ => True)
    (fun _ _ _ _ _ _ _ => trivial)
    (fun q s hq _ => actNoReissueGhost_proj_step cfg dm kp.1 kp.2 q s hq)
    (A kp.1 (match (generalizing := false) mode with | .pub => some kp.1 | .priv => none))
    init (hNoIssue kp.1 _) trivial
  simp only [init, PMF.pure_map, PMF.pure_bind] at hsim
  rw [← hsim, PMF.bind_bind]
  have hlatch := runWith_ghost_pickFresh_eq_latched cfg dm kp.1 kp.2
    (A kp.1 (match (generalizing := false) mode with | .pub => some kp.1 | .priv => none))
    (hNoIssue kp.1 _) init
  rw [← hlatch, PMF.map]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun ⟨out, st⟩ hm => ?_
  simp only [PMF.pure_bind, Function.comp_def]
  have hlog := ProbOracleComp.runWith_invariant (actNoReissueGhostOracle cfg dm kp.1 kp.2)
    (fun t => ∀ s ∈ t.simStmts,
      (⟨s.nf, s.ctxIss, s.chal, s.debit⟩ : ACT.ChalBindEntry (actTypes C)) ∈ t.base.logged)
    (actNoReissueGhost_simStmts_logged cfg dm kp.1 kp.2) _ init
    (fun _ h => nomatch h) out st hm
  cases hw : decide (out.req.debit ≤ cfg.maxCredit) &&
      cfg.spendSys.verify ⟨kp.1, out.ctxIss, out.chal, out.req.nf, out.req.debit, out.req.cNext⟩
        out.req.proof &&
      decide (out.req.nf ∈ st.base.honestNullifiers ∧
        (⟨out.req.nf, out.ctxIss, out.chal, out.req.debit⟩ : ACT.ChalBindEntry (actTypes C)) ∉
          st.base.logged)
  · simp only [PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
    have hfresh : (⟨kp.1, out.ctxIss, out.chal, out.req.nf, out.req.debit, out.req.cNext⟩ :
        ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com) ∉ st.simStmts :=
      fun hmem => hw.2.2 (hlog _ hmem)
    cases hff : st.firstFresh <;>
      simp only [ActNoReissueState.pickFresh, hff, hw.1.1, hw.1.2, hfresh, not_false_eq_true,
        decide_true, Bool.and_true, ↓reduceIte, Option.isSome_some, le_refl]


/-! #### Latched state invariant and honest-commitment count bound -/

/-- State invariant preserved by `actNoReissueOracle`: every pending refund commitment, simulated
spend output commitment, and signed commitment belongs to `honestComs` with valid opening under
`dm` and bounded signed delta, and any latched `firstFresh` statement is verified and fresh. -/
structure ActNoReissueInv (cfg : ActConfig C) (dm : ActComMsg C.NfSecret C.Context) (pk : C.PK)
    (st : ActNoReissueState C) : Prop where
  /-- Every open pending refund commitment was honestly created under `dm`. -/
  pendingRef_honest :
    ∀ refSt, some refSt ∈ st.base.pendingRef → ∃ r, (refSt.cNext, r) ∈ st.honestComs
  /-- Every simulated spend statement's output commitment was honestly created under `dm`. -/
  simStmts_honest : ∀ s ∈ st.simStmts, ∃ r, (s.cNext, r) ∈ st.honestComs
  /-- Every issuer-signed `(c, attr)` pair uses an honest commitment and delta `≤ cfg.maxCredit`. -/
  signed_ok : ∀ p ∈ st.signed, (∃ r, (p.c, r) ∈ st.honestComs) ∧ p.attr.delta ≤ cfg.maxCredit
  /-- Every recorded `(c, r)` in `honestComs` satisfies `com.eval dm r = c`. -/
  honestComs_eval : ∀ cr ∈ st.honestComs, cfg.mint.com.eval dm cr.2 = cr.1
  /-- Any latched `firstFresh` pair is well-formed, verifies, and was never simulated. -/
  firstFresh_ok : ∀ sp, st.firstFresh = some sp →
    sp.1.pk = pk ∧ sp.1.debit ≤ cfg.maxCredit ∧ cfg.spendSys.verify sp.1 sp.2 = true ∧
      sp.1 ∉ st.simStmts

private lemma actNoReissueInv_extend_coms (cfg : ActConfig C)
    (dm : ActComMsg C.NfSecret C.Context) (pk : C.PK) {st : ActNoReissueState C}
    (hinv : ActNoReissueInv cfg dm pk st) (r : C.Opening) :
    ActNoReissueInv cfg dm pk
      { st with honestComs := st.honestComs ++ [(cfg.mint.com.eval dm r, r)] } := by
  refine ⟨fun refSt h => ?_, fun s h => ?_, fun p h => ?_, fun cr h => ?_, hinv.firstFresh_ok⟩
  · obtain ⟨r', hr'⟩ := hinv.pendingRef_honest refSt h
    exact ⟨r', List.mem_append_left _ hr'⟩
  · obtain ⟨r', hr'⟩ := hinv.simStmts_honest s h
    exact ⟨r', List.mem_append_left _ hr'⟩
  · obtain ⟨⟨r', hr'⟩, hd⟩ := hinv.signed_ok p h
    exact ⟨⟨r', List.mem_append_left _ hr'⟩, hd⟩
  · rcases List.mem_append.mp h with h1 | h2
    · exact hinv.honestComs_eval cr h1
    · rw [List.mem_singleton.mp h2]

private lemma actNoReissueInv_step_clientIssue
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (dm : ActComMsg C.NfSecret C.Context) (pk : C.PK) (sk : C.SK)
    (c₀ : ℕ) (ctxIss : C.Context) (st : ActNoReissueState C) (hnone : st.firstFresh = none)
    (hinv : ActNoReissueInv cfg dm pk st)
    (a : ACT.chalBindReply (actTypes C) (.clientIssue c₀ ctxIss)) (st' : ActNoReissueState C)
    (hstep : (a, st') ∈ (actNoReissueOracle cfg dm pk sk (.clientIssue c₀ ctxIss) st).support) :
    ActNoReissueInv cfg dm pk st' := by
  simp only [actNoReissueOracle, actNoReissueStep, hnone, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte] at hstep
  cases hg : decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit) && actValidInitCredit cfg c₀
  · simp only [hg, Bool.not_false, ↓reduceIte] at hstep
    supp_cases hstep
    exact hinv
  · simp only [hg, Bool.not_true, Bool.false_eq_true, ↓reduceIte, id_eq] at hstep
    supp_cases hstep [pmf_norm] with ⟨r, _, pf, _, hstep⟩
    have hC := actNoReissueInv_extend_coms cfg dm pk hinv r
    split at hstep
    · supp_cases hstep
      exact ⟨hC.pendingRef_honest, hC.simStmts_honest, hC.signed_ok, hC.honestComs_eval,
        fun _ h => nomatch h⟩
    · supp_cases hstep with ⟨σ, _, hstep⟩
      have hd : (actIssueAttr cfg.proofFreeIssue c₀ ctxIss).delta ≤ cfg.maxCredit := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
        cases cfg.proofFreeIssue
        · exact Nat.zero_le _
        · exact hg.1.2
      have hS : ActNoReissueInv cfg dm pk
          { st with
            honestComs := st.honestComs ++ [(cfg.mint.com.eval dm r, r)]
            signed := ⟨cfg.mint.com.eval dm r, actIssueAttr cfg.proofFreeIssue c₀ ctxIss⟩ ::
              st.signed
            firstFresh := none } :=
        ⟨hC.pendingRef_honest, hC.simStmts_honest, fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact ⟨⟨r, List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩, hd⟩
          · exact hC.signed_ok p hp', hC.honestComs_eval, fun _ h => nomatch h⟩
      split at hstep
      · supp_cases hstep
        exact hS
      · supp_cases hstep
        exact ⟨hS.pendingRef_honest, hS.simStmts_honest, hS.signed_ok, hS.honestComs_eval,
          hS.firstFresh_ok⟩

private lemma actNoReissueInv_step_spend
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (dm : ActComMsg C.NfSecret C.Context) (pk : C.PK) (sk : C.SK)
    (req : ActSpendRequest C.Nullifier C.Com C.SpendProof) (ctxIss : C.Context)
    (chal : C.Challenge) (st : ActNoReissueState C) (hnone : st.firstFresh = none)
    (hinv : ActNoReissueInv cfg dm pk st)
    (a : ACT.chalBindReply (actTypes C) (.spend req ctxIss chal)) (st' : ActNoReissueState C)
    (hstep : (a, st') ∈ (actNoReissueOracle cfg dm pk sk (.spend req ctxIss chal) st).support) :
    ActNoReissueInv cfg dm pk st' := by
  simp only [actNoReissueOracle, actNoReissueStep, hnone, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte] at hstep
  cases hg : decide (req.debit ≤ cfg.maxCredit) &&
      cfg.spendSys.verify ⟨pk, ctxIss, chal, req.nf, req.debit, req.cNext⟩ req.proof
  · simp only [hg, Bool.not_false, ↓reduceIte] at hstep
    supp_cases hstep
    exact hinv
  · simp only [hg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
    by_cases hm : (⟨pk, ctxIss, chal, req.nf, req.debit, req.cNext⟩ :
        ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com) ∈ st.simStmts
    · simp only [hm, decide_true, ↓reduceIte] at hstep
      supp_cases hstep
      exact ⟨fun refSt hr => by
          rcases List.mem_append.mp hr with h1 | h2
          · exact hinv.pendingRef_honest refSt h1
          · cases Option.some.inj (List.mem_singleton.mp h2)
            exact hinv.simStmts_honest _ hm,
        hinv.simStmts_honest, hinv.signed_ok, hinv.honestComs_eval, fun _ h => nomatch h⟩
    · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte] at hstep
      supp_cases hstep
      exact ⟨hinv.pendingRef_honest, hinv.simStmts_honest, hinv.signed_ok, hinv.honestComs_eval,
        fun _ h => by
          cases Option.some.inj h
          exact ⟨rfl, hg.1, hg.2, hm⟩⟩

private lemma actNoReissueInv_step
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (dm : ActComMsg C.NfSecret C.Context) (pk : C.PK) (sk : C.SK)
    (q : ACT.ChalBindQuery (actTypes C)) (st : ActNoReissueState C)
    (hinv : ActNoReissueInv cfg dm pk st)
    (a : ACT.chalBindReply (actTypes C) q) (st' : ActNoReissueState C)
    (hstep : (a, st') ∈ (actNoReissueOracle cfg dm pk sk q st).support) :
    ActNoReissueInv cfg dm pk st' := by
  by_cases hff : st.firstFresh.isSome = true
  · cases q <;> simp only [actNoReissueOracle, actNoReissueStep, hff, ↓reduceIte] at hstep <;>
      supp_cases hstep <;> exact hinv
  · have hnone : st.firstFresh = none := Option.not_isSome_iff_eq_none.mp hff
    cases q with
    | clientIssue c₀ ctxIss =>
      exact actNoReissueInv_step_clientIssue cfg dm pk sk c₀ ctxIss st hnone hinv a st' hstep
    | spend req ctxIss chal =>
      exact actNoReissueInv_step_spend cfg dm pk sk req ctxIss chal st hnone hinv a st' hstep
    | issue _ _ _ =>
      simp only [actNoReissueOracle, actNoReissueStep, hnone, Option.isSome_none,
        Bool.false_eq_true, ↓reduceIte] at hstep
      supp_cases hstep
      exact hinv
    | refund rid amount =>
      simp only [actNoReissueOracle, actNoReissueStep, hnone, Option.isSome_none,
        Bool.false_eq_true, ↓reduceIte] at hstep
      rcases hget : st.base.pendingRef[rid]? with _ | _ | refSt <;> simp only [hget] at hstep
      · supp_cases hstep
        exact hinv
      · supp_cases hstep
        exact hinv
      · have hset : ∀ x, some x ∈ st.base.pendingRef.set rid none →
            ∃ r, (x.cNext, r) ∈ st.honestComs := fun x hx =>
          hinv.pendingRef_honest x (mem_of_mem_set_none hx)
        cases ha : decide (amount ≤ cfg.maxCredit)
        · simp only [ha, Bool.not_false, ↓reduceIte] at hstep
          supp_cases hstep
          exact ⟨hset, hinv.simStmts_honest, hinv.signed_ok, hinv.honestComs_eval,
            fun _ h => nomatch h⟩
        · simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
          supp_cases hstep
          refine ⟨hset, hinv.simStmts_honest, fun p hp => ?_, hinv.honestComs_eval,
            fun _ h => nomatch h⟩
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact ⟨hinv.pendingRef_honest refSt (List.mem_of_getElem? hget), of_decide_eq_true ha⟩
          · exact hinv.signed_ok p hp'
    | clientSpend tid _ _ =>
      simp only [actNoReissueOracle, actNoReissueStep, hnone, Option.isSome_none,
        Bool.false_eq_true, ↓reduceIte] at hstep
      rcases hget : st.base.tokens[tid]? with _ | _ | _ <;> simp only [hget] at hstep
      · supp_cases hstep
        exact hinv
      · supp_cases hstep
        exact hinv
      · split at hstep
        · supp_cases hstep
          exact hinv
        · supp_cases hstep [pmf_norm] with ⟨_, _, rNext, _, _, _, rfl, rfl⟩
          have hC := actNoReissueInv_extend_coms cfg dm pk hinv rNext
          refine ⟨hC.pendingRef_honest, fun s hs => ?_, hC.signed_ok, hC.honestComs_eval,
            fun _ h => nomatch h⟩
          rcases List.mem_cons.mp hs with rfl | hs'
          · exact ⟨rNext, List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩
          · exact hC.simStmts_honest s hs'
    | clientFinalize psid _ =>
      simp only [actNoReissueOracle, actNoReissueStep, hnone, Option.isSome_none,
        Bool.false_eq_true, ↓reduceIte] at hstep
      rcases hget : st.base.pendingSpends[psid]? with _ | _ | _ <;> simp only [hget] at hstep
      · supp_cases hstep
        exact hinv
      · supp_cases hstep
        exact hinv
      · split at hstep
        · supp_cases hstep
          exact ⟨hinv.pendingRef_honest, hinv.simStmts_honest, hinv.signed_ok,
            hinv.honestComs_eval, fun _ h => nomatch h⟩
        · supp_cases hstep
          exact hinv

/-- Every final state reachable from the empty state under `actNoReissueOracle` satisfies
`ActNoReissueInv`. -/
theorem actNoReissue_run_inv
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com]
    {cfg : ActConfig C} {dm : ActComMsg C.NfSecret C.Context} {pk : C.PK} {sk : C.SK}
    {prog : ProbOracleComp (ACT.chalBindReply (actTypes C)) (ACT.ChalBindOutput (actTypes C))}
    {out : ACT.ChalBindOutput (actTypes C)} {st : ActNoReissueState C}
    (hmem : (out, st) ∈ (ProbOracleComp.runWith (actNoReissueOracle cfg dm pk sk) prog
      ⟨⟨[], [], [], [], []⟩, [], [], [], none⟩).support) :
    ActNoReissueInv cfg dm pk st :=
  ProbOracleComp.runWith_invariant (actNoReissueOracle cfg dm pk sk)
    (ActNoReissueInv cfg dm pk) (actNoReissueInv_step cfg dm pk sk) prog
    ⟨⟨[], [], [], [], []⟩, [], [], [], none⟩
    ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h),
     (fun _ h => nomatch h), (fun _ h => nomatch h)⟩ out st hmem

/-- Whenever `ActNoReissueInv` holds and `st.pickFresh cfg pk out = some (stmt, pf)`, the picked
statement carries public key `pk`, bounded debit, a valid spend proof, and is not in `simStmts`. -/
theorem actNoReissue_pickFresh_ok
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com]
    {cfg : ActConfig C} {dm : ActComMsg C.NfSecret C.Context} {pk : C.PK}
    {st : ActNoReissueState C} (hinv : ActNoReissueInv cfg dm pk st)
    {out : ACT.ChalBindOutput (actTypes C)}
    {stmt : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com} {pf : C.SpendProof}
    (hpick : st.pickFresh cfg pk out = some (stmt, pf)) :
    stmt.pk = pk ∧ stmt.debit ≤ cfg.maxCredit ∧ cfg.spendSys.verify stmt pf = true ∧
      stmt ∉ st.simStmts := by
  dsimp only [ActNoReissueState.pickFresh] at hpick
  cases hff : st.firstFresh with
  | some sp =>
    simp only [hff, Option.some.injEq] at hpick
    subst hpick
    exact hinv.firstFresh_ok (stmt, pf) hff
  | none =>
    simp only [hff] at hpick
    split at hpick
    · rename_i hcond
      cases Option.some.inj hpick
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact ⟨rfl, hcond.1.1, hcond.1.2, hcond.2⟩
    · cases hpick

private lemma actNoReissue_honestComs_step
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (dm : ActComMsg C.NfSecret C.Context) (pk : C.PK) (sk : C.SK)
    (q : ACT.ChalBindQuery (actTypes C)) (st : ActNoReissueState C)
    (a : ACT.chalBindReply (actTypes C) q) (st' : ActNoReissueState C)
    (hstep : (a, st') ∈ (actNoReissueOracle cfg dm pk sk q st).support) :
    st'.honestComs.length ≤ st.honestComs.length + 1 := by
  have hle : st.honestComs.length ≤ st.honestComs.length + 1 := Nat.le_succ _
  have happ (x : C.Com × C.Opening) : (st.honestComs ++ [x]).length ≤ st.honestComs.length + 1 := by
    simp only [List.length_append, List.length_singleton, le_refl]
  cases hff : st.firstFresh.isSome
  · cases q with
    | issue _ _ _ =>
      simp only [actNoReissueOracle, actNoReissueStep, hff, Bool.false_eq_true, ↓reduceIte] at hstep
      supp_cases hstep
      exact hle
    | spend _ _ _ =>
      simp only [actNoReissueOracle, actNoReissueStep, hff, Bool.false_eq_true, ↓reduceIte] at hstep
      split at hstep
      · supp_cases hstep
        exact hle
      · split at hstep <;> supp_cases hstep <;> exact hle
    | refund rid _ =>
      simp only [actNoReissueOracle, actNoReissueStep, hff, Bool.false_eq_true, ↓reduceIte] at hstep
      rcases hget : st.base.pendingRef[rid]? with _ | _ | _ <;> simp only [hget] at hstep
      · supp_cases hstep
        exact hle
      · supp_cases hstep
        exact hle
      · split at hstep <;> supp_cases hstep <;> exact hle
    | clientIssue _ _ =>
      simp only [actNoReissueOracle, actNoReissueStep, hff, Bool.false_eq_true, ↓reduceIte] at hstep
      split at hstep
      · supp_cases hstep
        exact hle
      · supp_cases hstep with ⟨_, _, _, _, hstep⟩
        split at hstep
        · supp_cases hstep
          exact happ _
        · supp_cases hstep with ⟨_, _, hstep⟩
          split at hstep <;> supp_cases hstep <;> exact happ _
    | clientSpend tid _ _ =>
      simp only [actNoReissueOracle, actNoReissueStep, hff, Bool.false_eq_true, ↓reduceIte] at hstep
      rcases hget : st.base.tokens[tid]? with _ | _ | _ <;> simp only [hget] at hstep
      · supp_cases hstep
        exact hle
      · supp_cases hstep
        exact hle
      · split at hstep
        · supp_cases hstep
          exact hle
        · supp_cases hstep
          exact happ _
    | clientFinalize psid _ =>
      simp only [actNoReissueOracle, actNoReissueStep, hff, Bool.false_eq_true, ↓reduceIte] at hstep
      rcases hget : st.base.pendingSpends[psid]? with _ | _ | _ <;> simp only [hget] at hstep
      · supp_cases hstep
        exact hle
      · supp_cases hstep
        exact hle
      · split at hstep <;> supp_cases hstep <;> exact hle
  · cases q <;> simp only [actNoReissueOracle, actNoReissueStep, hff, ↓reduceIte] at hstep <;>
      supp_cases hstep <;> exact hle

/-- Every `Q`-query program executed against `actNoReissueOracle` from the empty state records at
most `Q` honest commitments in `st.honestComs`. -/
theorem actNoReissue_honestComs_len_le
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (dm : ActComMsg C.NfSecret C.Context) (pk : C.PK) (sk : C.SK)
    {Q : ℕ}
    {prog : ProbOracleComp (ACT.chalBindReply (actTypes C)) (ACT.ChalBindOutput (actTypes C))}
    (hQ : prog.IsQueryBounded Q) {out : ACT.ChalBindOutput (actTypes C)}
    {st : ActNoReissueState C}
    (hmem : (out, st) ∈ (ProbOracleComp.runWith (actNoReissueOracle cfg dm pk sk) prog
      ⟨⟨[], [], [], [], []⟩, [], [], [], none⟩).support) :
    st.honestComs.length ≤ Q := by
  rw [ProbOracleComp.runWith_eq_run_interpret] at hmem
  have h := hQ.run_interpret_invariant (actNoReissueOracle cfg dm pk sk)
    (fun rem s => s.honestComs.length + rem ≤ Q)
    (fun _ _ hr => by omega)
    (fun rem q s hrem ans s' hstep => by
      have hlen := actNoReissue_honestComs_step cfg dm pk sk q s ans s' hstep
      omega)
    (by simp only [List.length_nil, zero_add, le_refl]) out st hmem
  omega

/-! #### Event 1 (Sim-Ext) and Event 2 (EUF-CMA) logging reductions -/

private lemma runWith_log_map_fst {Q R α : Type} (o : Q → ProbComp R)
    (prog : ProbOracleComp (fun _ : Q => R) α) (l : List (Q × R)) :
    (ProbOracleComp.runWith (fun q log => (o q).eval.map fun r => (r, log ++ [(q, r)]))
      prog l).map Prod.fst = ProbComp.eval (prog.run o) := by
  rw [ProbOracleComp.runWith_map_fst_of_reply _ (fun q => (o q).eval)
    (fun q _ => by rw [PMF.map_comp]; exact PMF.map_id _)]
  rw [ProbOracleComp.eval_run, OracleComp.evalWith_eq_interpret]

private lemma actNoReissueStep_run_eq {Query : Type} {spec : Query → Type}
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (dm : ActComMsg C.NfSecret C.Context) (pk : C.PK) (sk : C.SK)
    (o : (q : Query) → ProbComp (spec q))
    (signM : C.Target → ProbOracleComp spec C.Sig)
    (simM : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com →
      ProbOracleComp spec C.SpendProof)
    (hsign : ∀ t, (signM t).run o = cfg.mint.sig.sign sk t)
    (hsim : ∀ s, (simM s).run o = cfg.spendSys.simProve s)
    (q : ACT.ChalBindQuery (actTypes C)) (st : ActNoReissueState C) :
    ProbComp.eval ((actNoReissueStep cfg dm pk ProbOracleComp.sample signM simM
        (fun _ => ProbOracleComp.sample ((fun r => (cfg.mint.com.eval dm r, r)) <$>
          cfg.mint.com.openSample)) q st).run o) =
      actNoReissueOracle cfg dm pk sk q st := by
  cases hff : st.firstFresh.isSome
  · cases q with
    | issue _ _ _ =>
      simp only [actNoReissueOracle, actNoReissueStep, hff, Bool.false_eq_true, ↓reduceIte,
        ProbOracleComp.run_pure]
    | spend _ _ _ =>
      dsimp only [actNoReissueOracle, actNoReissueStep]
      simp only [hff, Bool.false_eq_true, ↓reduceIte]
      split
      · simp only [ProbOracleComp.run_pure]
      · split <;> simp only [ProbOracleComp.run_pure]
    | refund rid amount =>
      dsimp only [actNoReissueOracle, actNoReissueStep]
      simp only [hff, Bool.false_eq_true, ↓reduceIte]
      rcases hget : st.base.pendingRef[rid]? with _ | _ | _ <;>
        try (simp only [ProbOracleComp.run_pure]; done)
      cases decide (amount ≤ cfg.maxCredit) <;>
        simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          ProbOracleComp.run_bind, hsign, ProbOracleComp.run_pure]
    | clientIssue c₀ ctxIss =>
      dsimp only [actNoReissueOracle, actNoReissueStep]
      simp only [hff, Bool.false_eq_true, ↓reduceIte]
      split
      · simp only [ProbOracleComp.run_pure]
      · simp only [ProbOracleComp.run_bind, ProbOracleComp.run_sample, id_eq, pmf_norm]
        refine congrArg _ (funext fun r => congrArg _ (funext fun pf => ?_))
        split
        · simp only [ProbOracleComp.run_pure]
        · simp only [ProbOracleComp.run_bind, hsign, pmf_norm]
          refine congrArg _ (funext fun σ => ?_)
          split <;> simp only [ProbOracleComp.run_pure]
    | clientSpend tid chal debit =>
      dsimp only [actNoReissueOracle, actNoReissueStep]
      simp only [hff, Bool.false_eq_true, ↓reduceIte]
      rcases hget : st.base.tokens[tid]? with _ | _ | ht <;>
        try (simp only [ProbOracleComp.run_pure]; done)
      cases hc : decide (debit ≤ cfg.maxCredit ∧ debit ≤ ht.t + ht.x ∧
          ht.t + ht.x - debit ≤ cfg.maxCredit) <;>
        simp only [hc, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          ProbOracleComp.run_bind, ProbOracleComp.run_sample, hsim, ProbOracleComp.run_pure, id_eq]
    | clientFinalize psid resp =>
      dsimp only [actNoReissueOracle, actNoReissueStep]
      simp only [hff, Bool.false_eq_true, ↓reduceIte]
      rcases hget : st.base.pendingSpends[psid]? with _ | _ | hps <;>
        try (simp only [ProbOracleComp.run_pure]; done)
      cases hc : decide (resp.refund ≤ cfg.maxCredit) &&
          cfg.mint.sig.verify pk (cfg.mint.tag hps.cNext ⟨false, resp.refund, hps.ctxIss⟩)
            resp.sig <;>
        simp only [hc, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_pure]
  · cases q <;>
      simp only [actNoReissueOracle, actNoReissueStep, hff, ↓reduceIte, ProbOracleComp.run_pure]

private lemma actNoReissueLogJoint_inv {Q R : Type}
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (dm : ActComMsg C.NfSecret C.Context) (pk : C.PK)
    (logO : Q → List (Q × R) → PMF (R × List (Q × R)))
    (signM : C.Target → ProbOracleComp (fun _ : Q => R) C.Sig)
    (simM : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com →
      ProbOracleComp (fun _ : Q => R) C.SpendProof)
    (inv : ActNoReissueState C → List (Q × R) → Prop)
    (hpure : ∀ s s' l, s'.simStmts = s.simStmts → s'.signed = s.signed → inv s l → inv s' l)
    (hsign : ∀ s l t σ l', (σ, l') ∈ (ProbOracleComp.runWith logO (signM t) l).support → inv s l →
      ∀ s', s'.simStmts = s.simStmts → (∀ p ∈ s.signed, p ∈ s'.signed) →
        (∃ c attr, ⟨c, attr⟩ ∈ s'.signed ∧ cfg.mint.tag c attr = t) → inv s' l')
    (hsim : ∀ s l stmt pf l', (pf, l') ∈ (ProbOracleComp.runWith logO (simM stmt) l).support →
      inv s l → ∀ s', s'.signed = s.signed → (∀ x ∈ s.simStmts, x ∈ s'.simStmts) →
        stmt ∈ s'.simStmts → inv s' l')
    (q : ACT.ChalBindQuery (actTypes C)) (st : ActNoReissueState C × List (Q × R))
    (hinv : inv st.1 st.2) (a : ACT.chalBindReply (actTypes C) q)
    (st' : ActNoReissueState C × List (Q × R))
    (hstep : (a, st') ∈ ((ProbOracleComp.runWith logO
      (actNoReissueStep cfg dm pk ProbOracleComp.sample signM simM
        (fun _ => ProbOracleComp.sample ((fun r => (cfg.mint.com.eval dm r, r)) <$>
          cfg.mint.com.openSample)) q st.1) st.2).map fun ⟨⟨a, s'⟩, l'⟩ => (a, s', l')).support) :
    inv st'.1 st'.2 := by
  rcases st with ⟨s, l⟩
  dsimp only at hinv
  supp_cases hstep with ⟨⟨⟨a', s₁⟩, l₁⟩, hstep, rfl, rfl⟩
  dsimp only
  cases hff : s.firstFresh.isSome
  · cases q with
    | issue _ _ _ =>
      simp only [actNoReissueStep, hff, Bool.false_eq_true, ↓reduceIte] at hstep
      supp_cases hstep [ProbOracleComp.runWith_pure]
      exact hinv
    | spend _ _ _ =>
      simp only [actNoReissueStep, hff, Bool.false_eq_true, ↓reduceIte] at hstep
      split at hstep
      · supp_cases hstep [ProbOracleComp.runWith_pure]
        exact hinv
      · split at hstep <;> supp_cases hstep [ProbOracleComp.runWith_pure] <;>
          exact hpure s _ _ rfl rfl hinv
    | refund rid _ =>
      simp only [actNoReissueStep, hff, Bool.false_eq_true, ↓reduceIte] at hstep
      rcases hget : s.base.pendingRef[rid]? with _ | _ | refSt <;> simp only [hget] at hstep
      · supp_cases hstep [ProbOracleComp.runWith_pure]
        exact hinv
      · supp_cases hstep [ProbOracleComp.runWith_pure]
        exact hinv
      · split at hstep
        · supp_cases hstep [ProbOracleComp.runWith_pure]
          exact hpure s _ _ rfl rfl hinv
        · supp_cases hstep [ProbOracleComp.runWith_bind] with ⟨⟨σ, l'⟩, hσ, hstep⟩
          supp_cases hstep [ProbOracleComp.runWith_pure]
          exact hsign s _ _ _ _ hσ hinv _ rfl (fun _ h => List.mem_cons_of_mem _ h)
            ⟨_, _, List.mem_cons_self, rfl⟩
    | clientIssue c₀ ctxIss =>
      simp only [actNoReissueStep, hff, Bool.false_eq_true, ↓reduceIte] at hstep
      split at hstep
      · supp_cases hstep [ProbOracleComp.runWith_pure]
        exact hinv
      · supp_cases hstep [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, pmf_norm]
          with ⟨r, _, pf, _, hstep⟩
        split at hstep
        · supp_cases hstep [ProbOracleComp.runWith_pure]
          exact hpure s _ _ rfl rfl hinv
        · supp_cases hstep [ProbOracleComp.runWith_bind] with ⟨⟨σ, l'⟩, hσ, hstep⟩
          split at hstep <;> supp_cases hstep [ProbOracleComp.runWith_pure] <;>
            exact hsign s _ _ _ _ hσ hinv _ rfl (fun _ h => List.mem_cons_of_mem _ h)
              ⟨_, _, List.mem_cons_self, rfl⟩
    | clientSpend tid _ _ =>
      simp only [actNoReissueStep, hff, Bool.false_eq_true, ↓reduceIte] at hstep
      rcases hget : s.base.tokens[tid]? with _ | _ | _ <;> simp only [hget] at hstep
      · supp_cases hstep [ProbOracleComp.runWith_pure]
        exact hinv
      · supp_cases hstep [ProbOracleComp.runWith_pure]
        exact hinv
      · split at hstep
        · supp_cases hstep [ProbOracleComp.runWith_pure]
          exact hinv
        · supp_cases hstep [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, pmf_norm]
            with ⟨_, _, _, _, ⟨pf, l'⟩, hpf, hstep⟩
          supp_cases hstep [ProbOracleComp.runWith_pure]
          exact hsim s _ _ _ _ hpf hinv _ rfl (fun _ h => List.mem_cons_of_mem _ h)
            List.mem_cons_self
    | clientFinalize psid _ =>
      simp only [actNoReissueStep, hff, Bool.false_eq_true, ↓reduceIte] at hstep
      rcases hget : s.base.pendingSpends[psid]? with _ | _ | _ <;> simp only [hget] at hstep
      · supp_cases hstep [ProbOracleComp.runWith_pure]
        exact hinv
      · supp_cases hstep [ProbOracleComp.runWith_pure]
        exact hinv
      · split at hstep
        · supp_cases hstep [ProbOracleComp.runWith_pure]
          exact hpure s _ _ rfl rfl hinv
        · supp_cases hstep [ProbOracleComp.runWith_pure]
          exact hinv
  · cases q <;> simp only [actNoReissueStep, hff, ↓reduceIte] at hstep <;>
      supp_cases hstep [ProbOracleComp.runWith_pure] <;> exact hinv

private noncomputable def actNoReissueSimJointOracle
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (dm : ActComMsg C.NfSecret C.Context) (pk : C.PK) (sk : C.SK)
    (q : ACT.ChalBindQuery (actTypes C))
    (st : ActNoReissueState C ×
      List (ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com × C.SpendProof)) :
    PMF (ACT.chalBindReply (actTypes C) q ×
      (ActNoReissueState C ×
        List (ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com × C.SpendProof))) :=
  (ProbOracleComp.runWith
    (fun s l => (cfg.spendSys.simProve s).eval.map fun pf => (pf, l ++ [(s, pf)]))
    (actNoReissueStep cfg dm pk ProbOracleComp.sample
      (fun t => ProbOracleComp.sample (cfg.mint.sig.sign sk t))
      ProbOracleComp.query
      (fun _ => ProbOracleComp.sample ((fun r => (cfg.mint.com.eval dm r, r)) <$>
        cfg.mint.com.openSample)) q st.1) st.2).map fun ⟨⟨a, s'⟩, l'⟩ => (a, s', l')

/-- Event 1 (Sim-Ext): the probability that `actNoReissueRun` picks a fresh statement on which
`spendExtract` fails to return a valid witness is bounded by `simExtractFailExperiment` of
`actNoReissueSimExtAdv`. -/
theorem succProb_noReissue_simExt_le
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (mode : ACT.VerifiabilityMode)
    (dummyNfSec : C.NfSecret) (dummyCtx : C.Context)
    (spendExtract : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com →
      C.SpendProof → Option (ActSpendWit C.NfSecret C.Opening C.Com C.Sig))
    (A : ACT.ChalBindAdversary (actTypes C)) :
    Game.succProbability ((actNoReissueRun cfg mode dummyNfSec dummyCtx A).map
        fun ⟨⟨pk, _⟩, out, st⟩ =>
          match st.pickFresh cfg pk out with
          | none => false
          | some (stmt, pf) =>
            match spendExtract stmt pf with
            | none => true
            | some w => !@decide (cfg.spendSys.rel stmt w) (Classical.propDecidable _)) ≤
      Experiment.succProbability (simExtractFailExperiment cfg.spendSys spendExtract
        (actNoReissueSimExtAdv cfg mode dummyNfSec dummyCtx A)) := by
  let dm : ActComMsg C.NfSecret C.Context := ⟨dummyNfSec, dummyCtx, 0⟩
  let init : ActNoReissueState C := ⟨⟨[], [], [], [], []⟩, [], [], [], none⟩
  refine Game.succProbability_mono ?_
  simp only [simExtractFailExperiment, actNoReissueSimExtAdv, actNoReissueRun,
    ProbOracleComp.runLog, ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
    StateT.run_bind, StateT.run_lift, ProbOracleComp.runState_simulateState,
    ProbOracleComp.eval_runState, PMF.map_bind, PMF.map_comp, Function.comp_def, pmf_norm]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun kp _ => ?_
  have hproj := ProbOracleComp.runWith_map_state
    (actNoReissueSimJointOracle cfg dm kp.1 kp.2) (actNoReissueOracle cfg dm kp.1 kp.2) Prod.fst
    (fun q ⟨s, l⟩ => by
      dsimp only [actNoReissueSimJointOracle]
      rw [PMF.map_comp]
      exact (runWith_log_map_fst cfg.spendSys.simProve _ l).trans
        (actNoReissueStep_run_eq cfg dm kp.1 kp.2 cfg.spendSys.simProve _ _
          (fun _ => ProbOracleComp.run_sample _ _) (fun _ => ProbOracleComp.run_query _ _) q s))
    (A kp.1 (match (generalizing := false) mode with | .pub => some kp.1 | .priv => none))
    (init, [])
  have hrunEq : (fun q (st : ActNoReissueState C ×
        List (ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com × C.SpendProof)) =>
      PMF.map (fun ⟨⟨a, s'⟩, l'⟩ => (a, s', l'))
        (ProbOracleComp.runWith
          (fun q' l => PMF.map (fun r => (r, l ++ [(q', r)])) (cfg.spendSys.simProve q').eval)
          (StateT.run (actNoReissueStep cfg ⟨dummyNfSec, dummyCtx, 0⟩ kp.1 ProbOracleComp.sample
            (fun t => ProbOracleComp.sample (cfg.mint.sig.sign kp.2 t))
            ProbOracleComp.query
            (fun _ => ProbOracleComp.sample ((fun r =>
              (cfg.mint.com.eval ⟨dummyNfSec, dummyCtx, 0⟩ r, r)) <$>
              cfg.mint.com.openSample)) q) st.1) st.2)) =
      actNoReissueSimJointOracle cfg dm kp.1 kp.2 := rfl
  simp only [dm] at hproj
  rw [hrunEq, ← hproj]
  simp only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun ⟨out, st, log⟩ hm => ?_
  have hlog := ProbOracleComp.runWith_invariant (actNoReissueSimJointOracle cfg dm kp.1 kp.2)
    (fun p => ∀ s ∈ p.2.map Prod.fst, s ∈ p.1.simStmts)
    (actNoReissueLogJoint_inv cfg dm kp.1 _ _ _ (fun s l => ∀ x ∈ l.map Prod.fst, x ∈ s.simStmts)
      (fun _ _ _ hs _ h x hx => hs ▸ h x hx)
      (fun _ _ _ _ _ hσ h _ hs _ _ x hx => by
        supp_cases hσ [ProbOracleComp.runWith_sample]
        exact hs ▸ h x hx)
      (fun _ _ _ _ _ hpf h _ _ hsub hmem x hx => by
        supp_cases hpf [ProbOracleComp.runWith_query]
        simp only [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton] at hx
        rcases hx with h1 | rfl
        · exact hsub x (h x h1)
        · exact hmem))
    _ (init, []) (fun _ h => nomatch h) out (st, log) hm
  have hinv := actNoReissue_run_inv (by
    rw [← hproj, PMF.mem_support_map_iff]
    exact ⟨(out, st, log), hm, rfl⟩)
  cases hpick : st.pickFresh cfg kp.1 out with
  | none => simp only [PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]
  | some sp =>
    obtain ⟨_, _, hver, hfreshSt⟩ := actNoReissue_pickFresh_ok hinv hpick
    have hfresh : sp.1 ∉ log.map Prod.fst := fun h => hfreshSt (hlog sp.1 h)
    simp only [ProbOracleComp.runWith_pure, pmf_norm, hver, hfresh, not_false_eq_true,
      decide_true, Bool.true_and]
    cases spendExtract sp.1 sp.2 with
    | none => exact le_refl _
    | some w =>
      by_cases hrel : cfg.spendSys.rel sp.1 w <;>
        simp only [hrel, decide_true, decide_false, le_refl]

private noncomputable def actNoReissueSigJointOracle
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (dm : ActComMsg C.NfSecret C.Context) (pk : C.PK) (sk : C.SK)
    (q : ACT.ChalBindQuery (actTypes C))
    (st : ActNoReissueState C × List (C.Target × C.Sig)) :
    PMF (ACT.chalBindReply (actTypes C) q × (ActNoReissueState C × List (C.Target × C.Sig))) :=
  (ProbOracleComp.runWith
    (fun t l => (cfg.mint.sig.sign sk t).eval.map fun σ => (σ, l ++ [(t, σ)]))
    (actNoReissueStep cfg dm pk ProbOracleComp.sample
      ProbOracleComp.query
      (fun s => ProbOracleComp.sample (cfg.spendSys.simProve s))
      (fun _ => ProbOracleComp.sample ((fun r => (cfg.mint.com.eval dm r, r)) <$>
        cfg.mint.com.openSample)) q st.1) st.2).map fun ⟨⟨a, s'⟩, l'⟩ => (a, s', l')

/-- Event 2 (EUF-CMA): the probability that `actNoReissueRun` picks a fresh statement whose
extracted witness carries a valid signature on an unsigned tag is bounded by `eufCmaExperiment`
of `actNoReissueSigForger`. -/
theorem succProb_noReissue_sig_le
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com] [DecidableEq C.Target]
    [Inhabited C.Target] [Inhabited C.Sig]
    (cfg : ActConfig C) (mode : ACT.VerifiabilityMode)
    (dummyNfSec : C.NfSecret) (dummyCtx : C.Context)
    (spendExtract : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com →
      C.SpendProof → Option (ActSpendWit C.NfSecret C.Opening C.Com C.Sig))
    (A : ACT.ChalBindAdversary (actTypes C)) :
    Game.succProbability ((actNoReissueRun cfg mode dummyNfSec dummyCtx A).map
        fun ⟨⟨pk, _⟩, out, st⟩ =>
          match st.pickFresh cfg pk out with
          | none => false
          | some (stmt, pf) =>
            match spendExtract stmt pf with
            | none => false
            | some w =>
              decide (cfg.mint.sig.verify pk
                  (cfg.mint.tag w.c ⟨w.isInit, w.x, stmt.ctxIss⟩) w.s = true ∧
                cfg.mint.tag w.c ⟨w.isInit, w.x, stmt.ctxIss⟩ ∉
                  st.signed.map fun p => cfg.mint.tag p.c p.attr)) ≤
      Experiment.succProbability (cfg.mint.sig.eufCmaExperiment
        (actNoReissueSigForger cfg mode dummyNfSec dummyCtx spendExtract A)) := by
  let dm : ActComMsg C.NfSecret C.Context := ⟨dummyNfSec, dummyCtx, 0⟩
  let init : ActNoReissueState C := ⟨⟨[], [], [], [], []⟩, [], [], [], none⟩
  refine Game.succProbability_mono ?_
  simp only [Signature.Scheme.eufCmaExperiment, forgeExperiment, ProbOracleComp.runLogWith,
    ProbOracleComp.logOracle, Signer.ofSign, actNoReissueSigForger, actNoReissueRun,
    ProbOracleComp.runState_bind, StateT.run_bind, ProbOracleComp.runState_simulateState,
    ProbOracleComp.eval_runState, PMF.map_bind, PMF.map_comp, Function.comp_def, pmf_norm]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun kp _ => ?_
  have hproj := ProbOracleComp.runWith_map_state
    (actNoReissueSigJointOracle cfg dm kp.1 kp.2) (actNoReissueOracle cfg dm kp.1 kp.2) Prod.fst
    (fun q ⟨s, l⟩ => by
      dsimp only [actNoReissueSigJointOracle]
      rw [PMF.map_comp]
      exact (runWith_log_map_fst (cfg.mint.sig.sign kp.2) _ l).trans
        (actNoReissueStep_run_eq cfg dm kp.1 kp.2 (cfg.mint.sig.sign kp.2) _ _
          (fun _ => ProbOracleComp.run_query _ _) (fun _ => ProbOracleComp.run_sample _ _) q s))
    (A kp.1 (match (generalizing := false) mode with | .pub => some kp.1 | .priv => none))
    (init, [])
  have hrunEq : (fun q (st : ActNoReissueState C × List (C.Target × C.Sig)) =>
      PMF.map (fun ⟨⟨a, s'⟩, l'⟩ => (a, s', l'))
        (ProbOracleComp.runWith
          (fun q' l => PMF.map (fun r => (r, l ++ [(q', r)])) (cfg.mint.sig.sign kp.2 q').eval)
          (StateT.run (actNoReissueStep cfg ⟨dummyNfSec, dummyCtx, 0⟩ kp.1 ProbOracleComp.sample
            ProbOracleComp.query
            (fun s => ProbOracleComp.sample (cfg.spendSys.simProve s))
            (fun _ => ProbOracleComp.sample ((fun r =>
              (cfg.mint.com.eval ⟨dummyNfSec, dummyCtx, 0⟩ r, r)) <$>
              cfg.mint.com.openSample)) q) st.1) st.2)) =
      actNoReissueSigJointOracle cfg dm kp.1 kp.2 := rfl
  simp only [dm] at hproj
  rw [hrunEq, ← hproj]
  simp only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun ⟨out, st, log⟩ hm => ?_
  have hlog := ProbOracleComp.runWith_invariant (actNoReissueSigJointOracle cfg dm kp.1 kp.2)
    (fun p => ∀ t ∈ p.2.map Prod.fst, t ∈ p.1.signed.map fun q => cfg.mint.tag q.c q.attr)
    (actNoReissueLogJoint_inv cfg dm kp.1 _ _ _
      (fun s l => ∀ t ∈ l.map Prod.fst, t ∈ s.signed.map fun q => cfg.mint.tag q.c q.attr)
      (fun _ _ _ _ hsg h t ht => hsg ▸ h t ht)
      (fun _ _ _ _ _ hσ h _ _ hsub ⟨c, attr, hmem, hteq⟩ t ht => by
        supp_cases hσ [ProbOracleComp.runWith_query]
        simp only [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton] at ht
        rcases ht with h1 | rfl
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (h t h1)
          exact List.mem_map.mpr ⟨p, hsub p hp, rfl⟩
        · exact List.mem_map.mpr ⟨⟨c, attr⟩, hmem, hteq⟩)
      (fun _ _ _ _ _ hpf h _ hsg _ _ t ht => by
        supp_cases hpf [ProbOracleComp.runWith_sample]
        exact hsg ▸ h t ht))
    _ (init, []) (fun _ h => nomatch h) out (st, log) hm
  cases hpick : st.pickFresh cfg kp.1 out with
  | none => simp only [PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]
  | some sp =>
    cases hext : spendExtract sp.1 sp.2 with
    | none => simp only [hext, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]
    | some w =>
      by_cases hgood : cfg.mint.sig.verify kp.1
          (cfg.mint.tag w.c ⟨w.isInit, w.x, sp.1.ctxIss⟩) w.s = true ∧
          cfg.mint.tag w.c ⟨w.isInit, w.x, sp.1.ctxIss⟩ ∉
            st.signed.map fun p => cfg.mint.tag p.c p.attr
      · have hfresh : cfg.mint.tag w.c ⟨w.isInit, w.x, sp.1.ctxIss⟩ ∉ log.map Prod.fst :=
          fun h => hgood.2 (hlog _ h)
        simp only [hext, Option.bind_some, Option.map_some, ProbOracleComp.runWith_pure,
          pmf_norm, freshMessage, hgood.1, hgood.2, hfresh, not_false_eq_true, and_self,
          decide_true, Bool.and_true, le_refl]
      · simp only [hext, hgood, decide_false, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
          zero_le]


/-! #### Event 3 (Tag collision) and Event 4 (Commitment binding) reductions -/

/-- Event 3 (Tag collision): the probability that `actNoReissueRun` picks a fresh statement whose
extracted witness collides with a previously signed tag on a distinct commitment is bounded by
`actTagCollisionExperiment` of `actNoReissueTagCollider`. -/
theorem succProb_noReissue_tag_le
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com] [DecidableEq C.Target]
    (cfg : ActConfig C) (mode : ACT.VerifiabilityMode)
    (dummyNfSec : C.NfSecret) (dummyCtx : C.Context)
    (spendExtract : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com →
      C.SpendProof → Option (ActSpendWit C.NfSecret C.Opening C.Com C.Sig))
    (A : ACT.ChalBindAdversary (actTypes C)) :
    Game.succProbability ((actNoReissueRun cfg mode dummyNfSec dummyCtx A).map
        fun ⟨⟨pk, _⟩, out, st⟩ =>
          match st.pickFresh cfg pk out with
          | none => false
          | some (stmt, pf) =>
            match spendExtract stmt pf with
            | none => false
            | some w =>
              let p₂ : ActTagPair C.Com C.Context := ⟨w.c, ⟨w.isInit, w.x, stmt.ctxIss⟩⟩
              decide (w.x ≤ cfg.maxCredit ∧
                ∃ p₁ ∈ st.signed, actTagDistinctCom p₁ p₂ = true ∧
                  cfg.mint.tag p₁.c p₁.attr = cfg.mint.tag p₂.c p₂.attr)) ≤
      Experiment.succProbability
        (actTagCollisionExperiment cfg.maxCredit cfg.mint.tag actTagDistinctCom
          (actNoReissueTagCollider cfg mode dummyNfSec dummyCtx spendExtract A)) := by
  refine Game.succProbability_mono ?_
  simp only [actTagCollisionExperiment, actNoReissueTagCollider, actNoReissueRun,
    ProbOracleComp.eval_runState, PMF.map, Function.comp_def, pmf_norm]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun kp _ => ?_
  refine Probability.PMF.bind_apply_mono_on_support _ true fun ⟨out, st⟩ hm => ?_
  have hinv := actNoReissue_run_inv hm
  cases hpick : st.pickFresh cfg kp.1 out with
  | none => simp only [PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]
  | some sp =>
    cases hext : spendExtract sp.1 sp.2 with
    | none => simp only [hext, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]
    | some w =>
      let p₂ : ActTagPair C.Com C.Context := ⟨w.c, ⟨w.isInit, w.x, sp.1.ctxIss⟩⟩
      by_cases hcol : w.x ≤ cfg.maxCredit ∧
          ∃ p₁ ∈ st.signed, actTagDistinctCom p₁ p₂ = true ∧
            cfg.mint.tag p₁.c p₁.attr = cfg.mint.tag p₂.c p₂.attr
      · obtain ⟨hx, p₁, hp₁, hdist, hteq⟩ := hcol
        cases hfind : st.signed.find? (fun p => actTagDistinctCom p p₂ &&
            decide (cfg.mint.tag p.c p.attr = cfg.mint.tag p₂.c p₂.attr)) with
        | none =>
          have hno := List.find?_eq_none.mp hfind p₁ hp₁
          simp only [hdist, hteq, decide_true, Bool.and_true, not_true_eq_false] at hno
        | some q₁ =>
          have hpred := List.find?_some hfind
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
          have hd₁ := (hinv.signed_ok q₁ (List.mem_of_find?_eq_some hfind)).2
          simp only [hext, Option.bind_some, Option.map_some, p₂, hfind, hpred.1, hpred.2,
            hd₁, hx, and_self, decide_true, Bool.and_true, pmf_norm, PMF.pure_apply, ↓reduceIte]
          split <;> simp only [zero_le, le_refl]
      · simp only [p₂] at hcol
        simp only [hext, hcol, decide_false, PMF.pure_apply, Bool.true_eq_false,
          ↓reduceIte, zero_le]

/-- Event 4 (Commitment binding): the probability that `actNoReissueRun` picks a fresh statement
whose extracted witness opens an honest dummy commitment to a distinct message is bounded by
`bindingExperiment` of `actNoReissueComBinder`. -/
theorem succProb_noReissue_bind_le
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.NfSecret] [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (mode : ACT.VerifiabilityMode)
    (dummyNfSec : C.NfSecret) (dummyCtx : C.Context)
    (spendExtract : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com →
      C.SpendProof → Option (ActSpendWit C.NfSecret C.Opening C.Com C.Sig))
    (A : ACT.ChalBindAdversary (actTypes C)) :
    Game.succProbability ((actNoReissueRun cfg mode dummyNfSec dummyCtx A).map
        fun ⟨⟨pk, _⟩, out, st⟩ =>
          match st.pickFresh cfg pk out with
          | none => false
          | some (stmt, pf) =>
            match spendExtract stmt pf with
            | none => false
            | some w =>
              checkActSpendRel cfg.maxCredit cfg.proofFreeIssue cfg.deriveNf cfg.mint.com
                cfg.mint.tag cfg.mint.sig stmt w &&
              decide (w.c ∈ st.honestComs.map Prod.fst ∧
                (⟨dummyNfSec, dummyCtx, 0⟩ : ActComMsg C.NfSecret C.Context) ≠
                  ⟨w.nfSec, stmt.ctxIss, w.t⟩)) ≤
      Experiment.succProbability
        (cfg.mint.com.toCommitmentScheme.bindingExperiment
          (actNoReissueComBinder cfg mode dummyNfSec dummyCtx spendExtract A)) := by
  let dm : ActComMsg C.NfSecret C.Context := ⟨dummyNfSec, dummyCtx, 0⟩
  refine Game.succProbability_mono ?_
  simp only [Commitment.Scheme.bindingExperiment, Commitment.Scheme.isBindingCollision,
    BlindCom.toCommitmentScheme, actNoReissueComBinder, actNoReissueRun,
    ProbOracleComp.eval_runState, PMF.map, Function.comp_def, pmf_norm]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun kp _ => ?_
  refine Probability.PMF.bind_apply_mono_on_support _ true fun ⟨out, st⟩ hm => ?_
  have hinv := actNoReissue_run_inv hm
  cases hpick : st.pickFresh cfg kp.1 out with
  | none => simp only [PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]
  | some sp =>
    cases hext : spendExtract sp.1 sp.2 with
    | none => simp only [hext, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]
    | some w =>
      cases hchk : checkActSpendRel cfg.maxCredit cfg.proofFreeIssue cfg.deriveNf cfg.mint.com
          cfg.mint.tag cfg.mint.sig sp.1 w
      · simp only [hext, hchk, Bool.false_and, PMF.pure_apply, Bool.true_eq_false,
          ↓reduceIte, zero_le]
      · by_cases hbc : w.c ∈ st.honestComs.map Prod.fst ∧ dm ≠ ⟨w.nfSec, sp.1.ctxIss, w.t⟩
        · obtain ⟨⟨ci0, ri0⟩, hcr, hci0⟩ := List.mem_map.mp hbc.1
          dsimp only at hci0
          have hne := hbc.2
          cases hfind : st.honestComs.find? (fun cr => decide (cr.1 = w.c)) with
          | none =>
            have hno := List.find?_eq_none.mp hfind (ci0, ri0) hcr
            exact (hno (decide_eq_true hci0)).elim
          | some cr =>
            rcases cr with ⟨ci, ri⟩
            have hci : ci = w.c := of_decide_eq_true
              (List.find?_some (p := fun cr : C.Com × C.Opening => decide (cr.1 = w.c)) hfind)
            have hev0 : cfg.mint.com.eval dm ri = ci :=
              hinv.honestComs_eval (ci, ri) (List.mem_of_find?_eq_some hfind)
            have hev1 : cfg.mint.com.eval ⟨w.nfSec, sp.1.ctxIss, w.t⟩ w.r = ci :=
              hci ▸ ((checkActSpendRel_eq_true_iff ..).mp hchk).com_eq
            simp only [hext, Option.bind_some, Option.map_some, hfind, hchk, ↓reduceIte,
              Bool.true_and, dm, hbc.1, hne, hev0, hev1, ne_eq, not_false_eq_true, decide_true,
              and_self, pmf_norm, le_refl]
        · simp only [dm] at hbc
          simp only [hext, hchk, hbc, decide_false, Bool.and_false, PMF.pure_apply,
            Bool.true_eq_false, ↓reduceIte, zero_le]

end ChalBindNoReissueHops

end Cslib.Crypto.AnonymousToken.MintPresent

end
