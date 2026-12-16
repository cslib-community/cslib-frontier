/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Commitment.MultiHiding
public import CslibFrontier.Crypto.Primitives.PRF.MultiKeyLazy
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.Common
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.IHAT.Common
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.IHAT.Scheme
public import CslibFrontier.Languages.Probabilistic.Oracle.SimulateState
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# `IHAT-ChalBind` Reduction Definitions, Query Bounds, and ZK Game Hops

Supporting definitions, explicit reduction adversaries, query-budget and query-predicate
certificates, and the initial secret-opening zero-knowledge game hops (`G₀ = G₀'` and `G₁ = G₁'`)
for the Commit-and-Prove IHAT redemption challenge-binding reduction in
`CslibFrontier/Crypto/Protocols/AnonymousToken/MintPresent/IHAT/ChallengeBinding.lean`.

## Scope

All definitions and theorems here are **original concrete, finite, query-bounded reduction
building blocks** over `ProbComp` and `ProbOracleComp`, without asymptotic PPT runtime
certificates (tracked under `#7068`).

## Main definitions

* `Cslib.Crypto.AnonymousToken.MintPresent.deriveTargetPreimageExperiment`: uniform-target preimage
  experiment for `cfg.deriveNf` respecting `cfg.maxShowsCap`.
* `Cslib.Crypto.AnonymousToken.MintPresent.IhatChalBindSimState`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ihatChalBindSimAccept`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ihatChalBindSimStep`,
  `Cslib.Crypto.AnonymousToken.MintPresent.IhatChalBindG3State`: shared state, acceptance check,
  and parameterized oracle step for `IHAT-ChalBind` hybrids.
* `Cslib.Crypto.AnonymousToken.MintPresent.ihatChalBindZKDist`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ihatChalBindHideProg`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ihatChalBindHideDist`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ihatChalBindPrfProg`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ihatChalBindPrfDist`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ihatChalBindSimExtAdv`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ihatChalBindPreimageAdv`: explicit reductions for the
  five challenge-binding security terms.

## Main results

* `Cslib.Crypto.AnonymousToken.MintPresent.ihatRedeemStmt_fresh_of_not_perm_match`: `List.Perm`
  non-matching implies strict freshness of `IhatRedeemStmt.ofParams` against all logged honest
  redemptions.
* `Cslib.Crypto.AnonymousToken.MintPresent.ihatChalBindZKDist_queryBound`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ihatChalBindHideProg_queryBound`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ihatChalBindPrfDist_queryBound`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ihatChalBindSimExtAdv_queryBound`: exact query-budget
  preservation for every oracle reduction.
* `Cslib.Crypto.AnonymousToken.MintPresent.ihatChalBindPrfDist_queriesSatisfy`: every PRF query of
  `ihatChalBindPrfDist` satisfies `belowCap cfg.maxShowsCap arg.showIndex`.
* `Cslib.Crypto.AnonymousToken.MintPresent.IhatChalBind.ihatChalBindPrfProg_queriesSatisfy`,
  `Cslib.Crypto.AnonymousToken.MintPresent.IhatChalBind.eval_chalBind_eq_zkReal`,
  `Cslib.Crypto.AnonymousToken.MintPresent.IhatChalBind.eval_zkSim_eq_multiCommitFalse`:
  multi-key PRF query-predicate certificate and `G₀`/`G₁` ZK game-hop equivalences consumed by the
  main challenge-binding reduction.

## References

* [*VOLE-IHAT*][VOLEIHAT2026], Security / Redemption Challenge Binding (`IHAT-ChalBind`).
* [*vole-mole*][VoleMole2026], Concrete bounded-wire IHAT challenge-binding parameters.
-/

public section

namespace Cslib.Crypto.AnonymousToken.MintPresent

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.ProbOracleComp (simulateState)
open Cslib.Crypto.Commitment (MultiCommitCont slotHidingReduction)
open Cslib.Crypto.PRF (MultiKeyPrfQuery multiKeyPrfReduction prfAdvantage)
open scoped ENNReal NNReal

section ChalBind

variable {C : IhatCarriers} [DecidableEq C.PK]

/-- Uniform-target preimage experiment for `cfg.deriveNf`: draws a uniform nullifier `nf*`, runs
`I nf*`, and accepts iff `I` returns `some ⟨nfKey, ctxRed, showIndex⟩` with `showIndex` strictly
below `cfg.maxShowsCap` and `deriveNf nfKey ctxRed showIndex = nf*`. -/
@[expose] noncomputable def deriveTargetPreimageExperiment
    [DecidableEq C.Nullifier] [Fintype C.Nullifier] [Nonempty C.Nullifier]
    (cfg : IhatConfig C)
    (I : C.Nullifier → ProbComp (Option (IhatDerivePreimage C.NfKey C.Context))) : Experiment := do
  let nfStar ← ProbComp.uniform C.Nullifier
  match ← I nfStar with
  | none => return false
  | some p =>
    return decide (belowCap cfg.maxShowsCap p.showIndex) &&
      decide (cfg.deriveNf p.nfKey p.ctxRed p.showIndex = nfStar)

/-- `List.Perm` freshness bridge: if `out` is not matched up to `List.Perm` by any entry of
`logged`, then `IhatRedeemStmt.ofParams out.params nf` is strictly distinct from every logged
honest redemption statement. -/
theorem ihatRedeemStmt_fresh_of_not_perm_match
    [DecidableEq C.Context] [DecidableEq C.Challenge] [DecidableEq C.Nullifier]
    {logged : List (IHAT.ChalBindEntry (ihatTypes C))}
    {params : IHAT.RedeemParams (ihatTypes C)} {nf : C.Nullifier}
    (h : (logged.any fun e =>
      decide (e.nf = nf ∧ e.params.anchors.Perm params.anchors ∧
        e.params.ctxIss = params.ctxIss ∧ e.params.ctxRed = params.ctxRed ∧
        e.params.chal = params.chal ∧ e.params.maxShows = params.maxShows)) = false) :
    IhatRedeemStmt.ofParams params nf ∉
      logged.map (fun e => IhatRedeemStmt.ofParams e.params e.nf) := by
  intro hmem
  obtain ⟨e, he, heq⟩ := List.mem_map.mp hmem
  simp only [IhatRedeemStmt.ofParams, IhatRedeemStmt.mk.injEq] at heq
  rcases heq with ⟨ha, hci, hcr, hch, hms, hnf⟩
  exact List.any_eq_false.mp h e he
    (decide_eq_true ⟨hnf, ha ▸ List.Perm.refl _, hci, hcr, hch, hms⟩)

/-- State for `IHAT-ChalBind` hybrid reductions. -/
structure IhatChalBindSimState (C : IhatCarriers) where
  /-- Finalized honest client tokens (indexed by `tid`). -/
  tokens : List (IhatSimToken C)
  /-- Nullifiers emitted by honest `clientRedeem` calls. -/
  honestNullifiers : List C.Nullifier
  /-- Logged honest redemption entries `(nf, params)`. -/
  logged : List (IHAT.ChalBindEntry (ihatTypes C))

/-- Winning check on `IhatChalBindSimState` matching `IHAT.chalBindAccept`. -/
@[expose] def ihatChalBindSimAccept
    [DecidableEq C.Context] [DecidableEq C.Challenge] [DecidableEq C.Nullifier]
    (cfg : IhatConfig C) {N : ℕ} (pks : Fin N → C.PK)
    (st : IhatChalBindSimState C) (out : IHAT.ChalBindOutput (ihatTypes C)) : Bool :=
  IHAT.validAnchorSet out.params.anchors &&
  IHAT.allHonestAnchors pks out.params.anchors &&
  cfg.withinCaps out.params &&
  decide (1 ≤ out.params.maxShows) &&
  cfg.redeemSys.verify (IhatRedeemStmt.ofParams out.params out.req.nf) out.req.proof &&
  decide (out.req.nf ∈ st.honestNullifiers) &&
  !(st.logged.any fun e =>
    decide (e.nf = out.req.nf ∧ e.params.anchors.Perm out.params.anchors ∧
      e.params.ctxIss = out.params.ctxIss ∧ e.params.ctxRed = out.params.ctxRed ∧
      e.params.chal = out.params.chal ∧ e.params.maxShows = out.params.maxShows))

/-- Shared `IHAT-ChalBind` reduction step parameterized by `sampleKey`, `doCommit`, `doIssueProve`,
`doDerive`, and `doRedeemProve`. -/
@[expose] def ihatChalBindSimStep {m : Type → Type} [Monad m]
    (cfg : IhatConfig C) {N : ℕ} (keys : Fin N → C.PK × C.SK)
    (liftSample : ∀ {α : Type}, ProbComp α → m α)
    (sampleKey : m C.NfKey)
    (doCommit : IhatComMsg C.NfKey C.Context → m (ℕ × C.Com))
    (doIssueProve : ℕ → IhatIssueStmt C.Context C.Com → m (Option C.IssueProof))
    (doDerive : ℕ → C.NfKey → IhatDeriveArg C.Context → m C.Nullifier)
    (doRedeemProve : ℕ → IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier →
      IhatRedeemAux C → m (Option C.RedeemProof))
    (q : IHAT.ChalBindQuery (ihatTypes C) N) (st : IhatChalBindSimState C) :
    m (IHAT.chalBindReply (ihatTypes C) q × IhatChalBindSimState C) :=
  match q with
  | .issue anchor req ctxIss =>
    if !cfg.mint.issueProof.verify ⟨ctxIss, req.c⟩ req.proof then pure (none, st)
    else do
      let σ ← liftSample (cfg.mint.sig.sign (keys anchor).2 (cfg.mint.tag req.c ctxIss))
      return (some σ, st)
  | .clientIssue anchor ctxIss => do
    let kp := keys anchor
    let nfKey ← sampleKey
    let (cid, c) ← doCommit ⟨nfKey, ctxIss⟩
    let some pf ← doIssueProve cid ⟨ctxIss, c⟩ | return (none, st)
    if !cfg.mint.issueProof.verify ⟨ctxIss, c⟩ pf then return (none, st)
    let σ ← liftSample (cfg.mint.sig.sign kp.2 (cfg.mint.tag c ctxIss))
    if !cfg.mint.sig.verify kp.1 (cfg.mint.tag c ctxIss) σ then return (none, st)
    let tid := st.tokens.length
    return (some ⟨tid, ⟨c, pf⟩, σ⟩,
      { st with tokens := st.tokens ++ [⟨cid, kp.1, ctxIss, nfKey, c, σ⟩] })
  | .clientRedeem tid anchors ctxRed chal showIndex maxShows =>
    match st.tokens[tid]? with
    | none => pure (none, st)
    | some ht =>
      let params : IHAT.RedeemParams (ihatTypes C) := ⟨anchors, ht.ctxIss, ctxRed, chal, maxShows⟩
      if !(IHAT.validAnchorSet anchors && cfg.withinCaps params &&
          decide (showIndex < maxShows)) then pure (none, st)
      else
        let tgt := cfg.mint.tag ht.c ht.ctxIss
        match List.findLastMatchIdx? (fun pk => cfg.mint.sig.verify pk tgt ht.sig) anchors with
        | none => pure (none, st)
        | some idx => do
          let nf ← doDerive tid ht.nfKey ⟨ctxRed, showIndex⟩
          let stmt := IhatRedeemStmt.ofParams params nf
          let some pf ← doRedeemProve ht.cid stmt ⟨idx, showIndex, ht.sig⟩ | return (none, st)
          return (some ⟨nf, pf⟩,
            { st with
              honestNullifiers := nf :: st.honestNullifiers
              logged := ⟨nf, params⟩ :: st.logged })

/-- Explicit `SecretOpeningZK` distinguisher for `IHAT.chalBindExperiment` (hop `G₀' → G₁`). -/
@[expose] def ihatChalBindZKDist
    [DecidableEq C.Context] [DecidableEq C.Challenge] [DecidableEq C.Nullifier]
    (cfg : IhatConfig C) (N : ℕ) (A : IHAT.ChalBindAdversary (ihatTypes C) N) :
    ProbOracleComp (IhatZKSpec C) Bool := do
  let keys ← ProbOracleComp.sample (OracleComp.replicateFin N cfg.mint.sig.keyGen)
  let pks : Fin N → C.PK := fun k => (keys k).1
  let (out, st) ← (simulateState
    (ihatChalBindSimStep cfg keys ProbOracleComp.sample
      (ProbOracleComp.sample cfg.nfKeyGen)
      (fun m => ProbOracleComp.query (SecretOpeningZKQuery.commit m))
      (fun cid s => do
        match ← ProbOracleComp.query (SecretOpeningZKQuery.prove [cid] (.inl s) (.inl ())) with
        | some (.inl pf) => return some pf
        | _ => return none)
      (fun _ k arg => pure (cfg.deriveEval k arg))
      (fun cid s aux => do
        match ← ProbOracleComp.query (SecretOpeningZKQuery.prove [cid] (.inr s) (.inr aux)) with
        | some (.inr pf) => return some pf
        | _ => return none))
    (A pks)).run ⟨[], [], []⟩
  return ihatChalBindSimAccept cfg pks st out

/-- Adaptive `Q`-slot commitment-pair program for `IHAT.chalBindExperiment` (hop `G₁ → G₂`). -/
@[expose] def ihatChalBindHideProg
    [DecidableEq C.Context] [DecidableEq C.Challenge] [DecidableEq C.Nullifier]
    (cfg : IhatConfig C) (N : ℕ) (dummyMsg : IhatComMsg C.NfKey C.Context)
    (A : IHAT.ChalBindAdversary (ihatTypes C) N) :
    ProbOracleComp (fun _ : MessagePair (IhatComMsg C.NfKey C.Context) => C.Com) Bool := do
  let keys ← ProbOracleComp.sample (OracleComp.replicateFin N cfg.mint.sig.keyGen)
  let pks : Fin N → C.PK := fun k => (keys k).1
  let (out, st) ← (simulateState
    (ihatChalBindSimStep cfg keys ProbOracleComp.sample
      (ProbOracleComp.sample cfg.nfKeyGen)
      (fun m => (0, ·) <$> ProbOracleComp.query ⟨m, dummyMsg⟩)
      (fun _ s => some <$> ProbOracleComp.sample (cfg.mint.issueProof.simProve s))
      (fun _ k arg => pure (cfg.deriveEval k arg))
      (fun _ s _ => some <$> ProbOracleComp.sample (cfg.redeemSys.simProve s)))
    (A pks)).run ⟨[], [], []⟩
  return ihatChalBindSimAccept cfg pks st out

/-- Single-slot `TwoStage` commitment-hiding reduction for `IHAT.chalBindExperiment`. -/
@[expose] def ihatChalBindHideDist
    [DecidableEq C.Context] [DecidableEq C.Challenge] [DecidableEq C.Nullifier]
    [DecidableEq C.Com]
    (cfg : IhatConfig C) (N : ℕ) (dummyMsg : IhatComMsg C.NfKey C.Context) (Q : ℕ)
    (A : IHAT.ChalBindAdversary (ihatTypes C) N) :
    TwoStage Unit (MessagePair (IhatComMsg C.NfKey C.Context)) C.Com Bool
      (MultiCommitCont C.Com) :=
  slotHidingReduction cfg.mint.com.toCommitmentScheme dummyMsg Q
    (fun _ => ihatChalBindHideProg cfg N dummyMsg A)

/-- Multi-key PRF program for `IHAT.chalBindExperiment` (hop `G₂ → G₃`). Guards `tid < Q` (always
true on supported paths of a `Q`-query `A`) so `QueriesSatisfy (·.slot < Q)` holds syntactically. -/
@[expose] def ihatChalBindPrfProg
    [DecidableEq C.Context] [DecidableEq C.Challenge] [DecidableEq C.Nullifier]
    (cfg : IhatConfig C) (N : ℕ) (dummyMsg : IhatComMsg C.NfKey C.Context) (Q : ℕ)
    (A : IHAT.ChalBindAdversary (ihatTypes C) N) :
    ProbOracleComp (fun _ : MultiKeyPrfQuery (IhatDeriveArg C.Context) => C.Nullifier) Bool := do
  let keys ← ProbOracleComp.sample (OracleComp.replicateFin N cfg.mint.sig.keyGen)
  let pks : Fin N → C.PK := fun k => (keys k).1
  let (out, st) ← (simulateState
    (ihatChalBindSimStep cfg keys ProbOracleComp.sample
      (pure dummyMsg.nfKey)
      (fun _ => (fun r => (0, cfg.mint.com.eval dummyMsg r)) <$>
        ProbOracleComp.sample cfg.mint.com.openSample)
      (fun _ s => some <$> ProbOracleComp.sample (cfg.mint.issueProof.simProve s))
      (fun tid _ arg =>
        if tid < Q then ProbOracleComp.query ⟨tid, arg⟩
        else pure (cfg.deriveEval dummyMsg.nfKey arg))
      (fun _ s _ => some <$> ProbOracleComp.sample (cfg.redeemSys.simProve s)))
    (A pks)).run ⟨[], [], []⟩
  return ihatChalBindSimAccept cfg pks st out

/-- Single-key PRF distinguisher for `IHAT.chalBindExperiment`. -/
@[expose] noncomputable def ihatChalBindPrfDist
    [DecidableEq C.Context] [DecidableEq C.Challenge] [DecidableEq C.Nullifier]
    [Fintype C.Nullifier] [Nonempty C.Nullifier]
    (cfg : IhatConfig C) (N : ℕ) (dummyMsg : IhatComMsg C.NfKey C.Context) (Q : ℕ)
    (A : IHAT.ChalBindAdversary (ihatTypes C) N) :
    ProbOracleComp (fun _ : IhatDeriveArg C.Context => C.Nullifier) Bool :=
  multiKeyPrfReduction cfg.nfKeyGen cfg.deriveEval Q (ihatChalBindPrfProg cfg N dummyMsg Q A)

/-- Combined state of `G₃` (simulated proofs, dummy commitments, lazy uniform RF for nullifiers). -/
structure IhatChalBindG3State (C : IhatCarriers) where
  /-- Base challenge-binding simulation state. -/
  base : IhatChalBindSimState C
  /-- Lazy uniform RF cache mapping `(tid, ctxRed, showIndex)` to sampled `Nullifier`. -/
  rfCache : List (MultiKeyPrfQuery (IhatDeriveArg C.Context) × C.Nullifier)

/-- Extractor-independent fresh-statement Sim-Ext adversary for `IHAT.chalBindExperiment`
in `G₃`. -/
@[expose] noncomputable def ihatChalBindSimExtAdv
    [DecidableEq C.Context] [DecidableEq C.Challenge] [DecidableEq C.Nullifier]
    [Fintype C.Nullifier] [Nonempty C.Nullifier]
    (cfg : IhatConfig C) (N : ℕ) (dummyMsg : IhatComMsg C.NfKey C.Context)
    (A : IHAT.ChalBindAdversary (ihatTypes C) N) :
    ProbOracleComp
      (fun _ : IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier => C.RedeemProof)
      (Option (IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier × C.RedeemProof)) := do
  let keys ← ProbOracleComp.sample (OracleComp.replicateFin N cfg.mint.sig.keyGen)
  let pks : Fin N → C.PK := fun k => (keys k).1
  let handler : (q : IHAT.ChalBindQuery (ihatTypes C) N) →
      StateT (IhatChalBindG3State C)
        (ProbOracleComp
          (fun _ : IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier => C.RedeemProof))
        (IHAT.chalBindReply (ihatTypes C) q) := fun q st => do
    let ((rep, base'), cache') ←
      (ihatChalBindSimStep
        (m := StateT (List (MultiKeyPrfQuery (IhatDeriveArg C.Context) × C.Nullifier))
          (ProbOracleComp
            (fun _ : IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier => C.RedeemProof)))
        cfg keys
        (fun p => StateT.lift (ProbOracleComp.sample p))
        (pure dummyMsg.nfKey)
        (fun _ => StateT.lift ((fun r => (0, cfg.mint.com.eval dummyMsg r)) <$>
          ProbOracleComp.sample cfg.mint.com.openSample))
        (fun _ s => StateT.lift (some <$> ProbOracleComp.sample (cfg.mint.issueProof.simProve s)))
        (fun tid _ arg => fun cache =>
          match cache.lookup ⟨tid, arg⟩ with
          | some nf => pure (nf, cache)
          | none => do
            let nf ← ProbOracleComp.sample (ProbComp.uniform C.Nullifier)
            return (nf, (⟨tid, arg⟩, nf) :: cache))
        (fun _ s _ => StateT.lift (some <$> ProbOracleComp.query s))
        q st.base).run st.rfCache
    return (rep, ⟨base', cache'⟩)
  let (out, st) ← (simulateState handler (A pks)).run ⟨⟨[], [], []⟩, []⟩
  if ihatChalBindSimAccept cfg pks st.base out then
    return some (IhatRedeemStmt.ofParams out.params out.req.nf, out.req.proof)
  else return none

/-- Explicit uniform-target preimage reduction for `IHAT.chalBindExperiment`: guesses a uniform
fresh-RF-draw index `j* < Q`, plants the challenge `nfStar` at the `j*`-th cache miss in `G₃`,
extracts `w` from `out`, and outputs `some ⟨w.nfKey, out.params.ctxRed, w.showIndex⟩`. -/
@[expose] noncomputable def ihatChalBindPreimageAdv
    [DecidableEq C.Context] [Fintype C.Nullifier] [Nonempty C.Nullifier]
    (cfg : IhatConfig C) (N : ℕ) (dummyMsg : IhatComMsg C.NfKey C.Context) (Q : ℕ)
    (redExtract : IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier →
      C.RedeemProof → Option (IhatRedeemWit C.NfKey C.Opening C.Sig))
    (A : IHAT.ChalBindAdversary (ihatTypes C) N) (nfStar : C.Nullifier) :
    ProbComp (Option (IhatDerivePreimage C.NfKey C.Context)) :=
  match Q with
  | 0 => pure none
  | q + 1 => do
    let jStar ← ProbComp.unifFin q
    let keys ← OracleComp.replicateFin N cfg.mint.sig.keyGen
    let pks : Fin N → C.PK := fun k => (keys k).1
    let handler : (qry : IHAT.ChalBindQuery (ihatTypes C) N) →
        StateT (IhatChalBindG3State C) ProbComp (IHAT.chalBindReply (ihatTypes C) qry) :=
      fun qry st => do
        let ((rep, base'), cache') ←
          (ihatChalBindSimStep
            (m := StateT (List (MultiKeyPrfQuery (IhatDeriveArg C.Context) × C.Nullifier)) ProbComp)
            cfg keys StateT.lift (pure dummyMsg.nfKey)
            (fun _ => StateT.lift ((fun r => (0, cfg.mint.com.eval dummyMsg r)) <$>
              cfg.mint.com.openSample))
            (fun _ s => StateT.lift (some <$> cfg.mint.issueProof.simProve s))
            (fun tid _ arg => fun cache =>
              match cache.lookup ⟨tid, arg⟩ with
              | some nf => pure (nf, cache)
              | none => do
                let nf ← if cache.length = jStar.val then pure nfStar
                         else ProbComp.uniform C.Nullifier
                return (nf, (⟨tid, arg⟩, nf) :: cache))
            (fun _ s _ => StateT.lift (some <$> cfg.redeemSys.simProve s))
            qry st.base).run st.rfCache
        return (rep, ⟨base', cache'⟩)
    let (out, _) ← ((A pks).runState handler).run ⟨⟨[], [], []⟩, []⟩
    let stmt := IhatRedeemStmt.ofParams out.params out.req.nf
    return (redExtract stmt out.req.proof).map fun w =>
      ⟨w.nfKey, out.params.ctxRed, w.showIndex⟩

/-! ### Query-budget and query-predicate certificates -/

private lemma belowCap_of_withinCap_lt {cap : Option ℕ} {i m : ℕ}
    (hc : withinCap cap m = true) (hlt : i < m) : belowCap cap i := by
  cases cap with
  | none => trivial
  | some k => exact Nat.lt_of_lt_of_le hlt (of_decide_eq_true hc)

private lemma ihatChalBindSimStep_isQueryBounded {Query : Type} {spec : Query → Type}
    (cfg : IhatConfig C) {N k kCom kIss kDer kRed : ℕ} (keys : Fin N → C.PK × C.SK)
    {sampleKey : ProbOracleComp spec C.NfKey}
    {doCommit : IhatComMsg C.NfKey C.Context → ProbOracleComp spec (ℕ × C.Com)}
    {doIssueProve : ℕ → IhatIssueStmt C.Context C.Com → ProbOracleComp spec (Option C.IssueProof)}
    {doDerive : ℕ → C.NfKey → IhatDeriveArg C.Context → ProbOracleComp spec C.Nullifier}
    {doRedeemProve : ℕ → IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier →
      IhatRedeemAux C → ProbOracleComp spec (Option C.RedeemProof)}
    (hKey : sampleKey.IsQueryBounded 0)
    (hCom : ∀ m, (doCommit m).IsQueryBounded kCom)
    (hIss : ∀ cid s, (doIssueProve cid s).IsQueryBounded kIss)
    (hDer : ∀ tid nfKey arg, (doDerive tid nfKey arg).IsQueryBounded kDer)
    (hRed : ∀ cid s aux, (doRedeemProve cid s aux).IsQueryBounded kRed)
    (hCI : kCom + kIss ≤ k) (hCR : kDer + kRed ≤ k)
    (q : IHAT.ChalBindQuery (ihatTypes C) N) (st : IhatChalBindSimState C) :
    (ihatChalBindSimStep cfg keys ProbOracleComp.sample sampleKey doCommit doIssueProve
      doDerive doRedeemProve q st).IsQueryBounded k := by
  cases q with
  | issue anchor req ctxIss =>
    dsimp only [ihatChalBindSimStep]
    split_ifs
    · exact .pure _ k
    · exact (ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0).mono (Nat.zero_le k)
  | clientIssue anchor ctxIss =>
    dsimp only [ihatChalBindSimStep]
    refine (hKey.bind_zero_left fun nfKey => (hCom _).bind fun (cid, c) =>
      (hIss cid _).bind_zero_right fun pf? => ?_).mono hCI
    cases pf? with
    | none => exact .pure _ 0
    | some pf =>
      dsimp only
      split_ifs
      · exact .pure _ 0
      · exact ProbOracleComp.isCostBounded_sample_bind fun _ => by split_ifs <;> exact .pure _ 0
  | clientRedeem tid anchors ctxRed chal showIndex maxShows =>
    dsimp only [ihatChalBindSimStep]
    cases st.tokens[tid]? with
    | none => exact .pure _ k
    | some ht =>
      dsimp only
      split_ifs
      · exact .pure _ k
      · cases List.findLastMatchIdx? _ anchors with
        | none => exact .pure _ k
        | some idx =>
          dsimp only
          refine ((hDer tid ht.nfKey _).bind fun nf =>
            (hRed ht.cid _ _).bind_zero_right fun pf? => by
              cases pf? <;> exact .pure _ 0).mono hCR

/-- Query bound for the `SecretOpeningZK` distinguisher `ihatChalBindZKDist` (`2 * Q` queries:
each `clientIssue` makes one commit and one issue-proof query; each `clientRedeem` makes one
redemption-proof query). -/
theorem ihatChalBindZKDist_queryBound
    [DecidableEq C.Context] [DecidableEq C.Challenge] [DecidableEq C.Nullifier]
    (cfg : IhatConfig C) (N : ℕ) (A : IHAT.ChalBindAdversary (ihatTypes C) N) {Q : ℕ}
    (hQ : ∀ pks, (A pks).IsQueryBounded Q) :
    (ihatChalBindZKDist cfg N A).IsQueryBounded (2 * Q) := by
  refine ProbOracleComp.isCostBounded_sample_bind fun keys =>
    (ProbOracleComp.simulateState_isQueryBounded _
      (ihatChalBindSimStep_isQueryBounded (k := 2) (kCom := 1) (kIss := 1) (kDer := 0) (kRed := 1)
        cfg keys (ProbOracleComp.IsQueryBounded.sample _)
        (fun _ => ProbOracleComp.IsQueryBounded.query _)
        (fun _ _ => (ProbOracleComp.IsQueryBounded.query _).bind_zero_right fun pf? => by
          cases pf? with | none => exact .pure _ 0 | some x => cases x <;> exact .pure _ 0)
        (fun _ _ _ => .pure _ 0)
        (fun _ _ _ => (ProbOracleComp.IsQueryBounded.query _).bind_zero_right fun pf? => by
          cases pf? with | none => exact .pure _ 0 | some x => cases x <;> exact .pure _ 0)
        le_rfl (by omega))
      (hQ _) ⟨[], [], []⟩).bind_pure

/-- Query bound for the adaptive commitment-hiding program `ihatChalBindHideProg` (`Q` queries:
at most one commitment query per `clientIssue`). -/
theorem ihatChalBindHideProg_queryBound
    [DecidableEq C.Context] [DecidableEq C.Challenge] [DecidableEq C.Nullifier]
    (cfg : IhatConfig C) (N : ℕ) (dummyMsg : IhatComMsg C.NfKey C.Context)
    (A : IHAT.ChalBindAdversary (ihatTypes C) N) {Q : ℕ}
    (hQ : ∀ pks, (A pks).IsQueryBounded Q) :
    (ihatChalBindHideProg cfg N dummyMsg A).IsQueryBounded Q := by
  refine ProbOracleComp.isCostBounded_sample_bind fun keys => ?_
  simpa only [Nat.one_mul] using
    (ProbOracleComp.simulateState_isQueryBounded _
      (ihatChalBindSimStep_isQueryBounded (k := 1) (kCom := 1) (kIss := 0) (kDer := 0) (kRed := 0)
        cfg keys (ProbOracleComp.IsQueryBounded.sample _)
        (fun _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr
          (ProbOracleComp.IsQueryBounded.query _))
        (fun _ _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr
          (ProbOracleComp.IsQueryBounded.sample _))
        (fun _ _ _ => .pure _ 0)
        (fun _ _ _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr
          (ProbOracleComp.IsQueryBounded.sample _))
        le_rfl (by omega))
      (hQ _) ⟨[], [], []⟩).bind_pure

private lemma ihatChalBindPrfProg_queryBound
    [DecidableEq C.Context] [DecidableEq C.Challenge] [DecidableEq C.Nullifier]
    (cfg : IhatConfig C) (N : ℕ) (dummyMsg : IhatComMsg C.NfKey C.Context)
    (A : IHAT.ChalBindAdversary (ihatTypes C) N) {Q : ℕ}
    (hQ : ∀ pks, (A pks).IsQueryBounded Q) :
    (ihatChalBindPrfProg cfg N dummyMsg Q A).IsQueryBounded Q := by
  refine ProbOracleComp.isCostBounded_sample_bind fun keys => ?_
  simpa only [Nat.one_mul] using
    (ProbOracleComp.simulateState_isQueryBounded _
      (ihatChalBindSimStep_isQueryBounded (k := 1) (kCom := 0) (kIss := 0) (kDer := 1) (kRed := 0)
        cfg keys (.pure _ 0)
        (fun _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr
          (ProbOracleComp.IsQueryBounded.sample _))
        (fun _ _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr
          (ProbOracleComp.IsQueryBounded.sample _))
        (fun tid _ _ => by
          split_ifs
          · exact ProbOracleComp.IsQueryBounded.query _
          · exact .pure _ 1)
        (fun _ _ _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr
          (ProbOracleComp.IsQueryBounded.sample _))
        (by omega) le_rfl)
      (hQ _) ⟨[], [], []⟩).bind_pure

/-- Query bound for the single-key PRF distinguisher `ihatChalBindPrfDist` (`Q` queries:
at most one PRF query per `clientRedeem`). -/
theorem ihatChalBindPrfDist_queryBound
    [DecidableEq C.Context] [DecidableEq C.Challenge] [DecidableEq C.Nullifier]
    [Fintype C.Nullifier] [Nonempty C.Nullifier]
    (cfg : IhatConfig C) (N : ℕ) (dummyMsg : IhatComMsg C.NfKey C.Context)
    (A : IHAT.ChalBindAdversary (ihatTypes C) N) {Q : ℕ}
    (hQ : ∀ pks, (A pks).IsQueryBounded Q) :
    (ihatChalBindPrfDist cfg N dummyMsg Q A).IsQueryBounded Q :=
  PRF.multiKeyPrfReduction_queryBound cfg.nfKeyGen cfg.deriveEval Q
    (ihatChalBindPrfProg_queryBound cfg N dummyMsg A hQ)

private lemma queriesSatisfy_map {Query : Type} {spec : Query → Type} {α β : Type}
    {p : Query → Prop} (f : α → β) {c : ProbOracleComp spec α} (h : c.QueriesSatisfy p) :
    (f <$> c).QueriesSatisfy p :=
  (OracleComp.isCostBounded_map_iff f c 0).mpr h

/-- Generalized query-predicate certificate for `ihatChalBindPrfProg`: every multi-key PRF
query has `tid < Q` and `belowCap cfg.maxShowsCap arg.showIndex`. -/
theorem IhatChalBind.ihatChalBindPrfProg_queriesSatisfy
    [DecidableEq C.Context] [DecidableEq C.Challenge] [DecidableEq C.Nullifier]
    (cfg : IhatConfig C) (N : ℕ) (dummyMsg : IhatComMsg C.NfKey C.Context) (Q : ℕ)
    (A : IHAT.ChalBindAdversary (ihatTypes C) N)
    {p : MultiKeyPrfQuery (IhatDeriveArg C.Context) → Prop}
    (hp : ∀ tid arg, tid < Q → belowCap cfg.maxShowsCap arg.showIndex → p ⟨tid, arg⟩) :
    (ihatChalBindPrfProg cfg N dummyMsg Q A).QueriesSatisfy p := by
  refine (ProbOracleComp.QueriesSatisfy.sample _).bind fun keys => ?_
  refine (ProbOracleComp.simulateState_queriesSatisfy _ (fun q st => ?_) (A _)
    (⟨[], [], []⟩ : IhatChalBindSimState C)).bind fun _ => OracleComp.QueriesSatisfy.pure _
  cases q with
  | issue anchor req ctxIss =>
    dsimp only [ihatChalBindSimStep]
    split_ifs
    · exact OracleComp.QueriesSatisfy.pure _
    · exact (ProbOracleComp.QueriesSatisfy.sample _).bind fun _ => OracleComp.QueriesSatisfy.pure _
  | clientIssue anchor ctxIss =>
    dsimp only [ihatChalBindSimStep]
    refine (OracleComp.QueriesSatisfy.pure _).bind fun _ =>
      (queriesSatisfy_map _ (ProbOracleComp.QueriesSatisfy.sample _)).bind fun _ =>
      (queriesSatisfy_map _ (ProbOracleComp.QueriesSatisfy.sample _)).bind fun pf? => ?_
    cases pf? with
    | none => exact OracleComp.QueriesSatisfy.pure _
    | some _ =>
      dsimp only
      split_ifs
      · exact OracleComp.QueriesSatisfy.pure _
      · exact (ProbOracleComp.QueriesSatisfy.sample _).bind fun _ => by
          split_ifs <;> exact OracleComp.QueriesSatisfy.pure _
  | clientRedeem tid anchors ctxRed chal showIndex maxShows =>
    dsimp only [ihatChalBindSimStep]
    cases st.tokens[tid]? with
    | none => exact OracleComp.QueriesSatisfy.pure _
    | some ht =>
      dsimp only
      cases hcond : (IHAT.validAnchorSet anchors &&
          cfg.withinCaps ⟨anchors, ht.ctxIss, ctxRed, chal, maxShows⟩ &&
          decide (showIndex < maxShows)) with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        exact OracleComp.QueriesSatisfy.pure _
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        simp only [Bool.and_eq_true, IhatConfig.withinCaps, decide_eq_true_eq] at hcond
        rcases hcond with ⟨⟨_, hms, _⟩, hshow⟩
        have hbelow := belowCap_of_withinCap_lt hms hshow
        cases List.findLastMatchIdx?
            (fun pk => cfg.mint.sig.verify pk (cfg.mint.tag ht.c ht.ctxIss) ht.sig) anchors with
        | none => exact OracleComp.QueriesSatisfy.pure _
        | some _ =>
          dsimp only
          have hder : (if tid < Q then ProbOracleComp.query
              (⟨tid, ⟨ctxRed, showIndex⟩⟩ : MultiKeyPrfQuery (IhatDeriveArg C.Context))
              else (pure (cfg.deriveEval dummyMsg.nfKey ⟨ctxRed, showIndex⟩) :
                ProbOracleComp (fun _ : MultiKeyPrfQuery (IhatDeriveArg C.Context) =>
                  C.Nullifier) C.Nullifier)).QueriesSatisfy p := by
            split_ifs with hlt
            · exact ProbOracleComp.QueriesSatisfy.query (hp tid ⟨ctxRed, showIndex⟩ hlt hbelow)
            · exact OracleComp.QueriesSatisfy.pure _
          exact hder.bind fun _ =>
            (queriesSatisfy_map _ (ProbOracleComp.QueriesSatisfy.sample _)).bind fun pf? => by
              cases pf? <;> exact OracleComp.QueriesSatisfy.pure _

/-- Every PRF query made by `ihatChalBindPrfDist` has `showIndex` strictly below `cfg.maxShowsCap`
(allowing restriction to fixed-width `showIndex` encodings under a finite `maxShowsCap`). -/
theorem ihatChalBindPrfDist_queriesSatisfy
    [DecidableEq C.Context] [DecidableEq C.Challenge] [DecidableEq C.Nullifier]
    [Fintype C.Nullifier] [Nonempty C.Nullifier]
    (cfg : IhatConfig C) (N : ℕ) (dummyMsg : IhatComMsg C.NfKey C.Context) (Q : ℕ)
    (A : IHAT.ChalBindAdversary (ihatTypes C) N) :
    (ihatChalBindPrfDist cfg N dummyMsg Q A).QueriesSatisfy
      (fun arg => belowCap cfg.maxShowsCap arg.showIndex) :=
  PRF.multiKeyPrfReduction_queriesSatisfy cfg.nfKeyGen cfg.deriveEval Q
    (IhatChalBind.ihatChalBindPrfProg_queriesSatisfy cfg N dummyMsg Q A fun _ _ _ hb => hb)

private lemma stateT_pure_apply {σ : Type} {m : Type → Type} [Monad m] {α : Type}
    (a : α) (s : σ) : (pure a : StateT σ m α) s = pure (a, s) := rfl

private lemma stateT_bind_apply {σ : Type} {m : Type → Type} [Monad m] {α β : Type}
    (x : StateT σ m α) (f : α → StateT σ m β) (s : σ) :
    (x >>= f) s = x s >>= fun p => f p.1 p.2 := rfl

private lemma stateT_lift_apply {σ : Type} {m : Type → Type} [Monad m] {α : Type}
    (x : m α) (s : σ) :
    (StateT.lift x : StateT σ m α) s = x >>= fun a => pure (a, s) := rfl

private lemma stateT_run_pure_qb {Query σ α β : Type} {spec : Query → Type}
    (a : α) (s : σ) (f : α × σ → β) (k : ℕ) :
    (((pure a : StateT σ (ProbOracleComp spec) α).run s) >>=
      fun p => pure (f p)).IsQueryBounded k := by
  simp only [StateT.run_pure, pure_bind]
  exact .pure _ k

/-- Query bound for the fresh-statement simulation-extractability adversary
`ihatChalBindSimExtAdv` (`Q` queries: at most one `simProve` query per `clientRedeem`). -/
theorem ihatChalBindSimExtAdv_queryBound
    [DecidableEq C.Context] [DecidableEq C.Challenge] [DecidableEq C.Nullifier]
    [Fintype C.Nullifier] [Nonempty C.Nullifier]
    (cfg : IhatConfig C) (N : ℕ) (dummyMsg : IhatComMsg C.NfKey C.Context)
    (A : IHAT.ChalBindAdversary (ihatTypes C) N) {Q : ℕ}
    (hQ : ∀ pks, (A pks).IsQueryBounded Q) :
    (ihatChalBindSimExtAdv cfg N dummyMsg A).IsQueryBounded Q := by
  refine ProbOracleComp.isCostBounded_sample_bind fun keys => ?_
  refine (show (_ : ProbOracleComp _ _).IsQueryBounded Q from ?_).bind_zero_right fun p => by
    dsimp only
    split_ifs <;> exact .pure _ 0
  rw [← Nat.one_mul Q]
  refine ProbOracleComp.simulateState_isQueryBounded _ (fun q st => ?_) (hQ fun k => (keys k).1)
    (⟨⟨[], [], []⟩, []⟩ : IhatChalBindG3State C)
  cases q with
  | issue anchor req ctxIss =>
    dsimp only [ihatChalBindSimStep]
    split_ifs
    · exact stateT_run_pure_qb _ _ _ 1
    · simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind]
      exact (ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0).mono (Nat.zero_le 1)
  | clientIssue anchor ctxIss =>
    simp only [ihatChalBindSimStep, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind,
      map_eq_pure_bind]
    refine (ProbOracleComp.isCostBounded_sample_bind fun _ =>
      ProbOracleComp.isCostBounded_sample_bind fun _ => by
        split_ifs
        · exact stateT_run_pure_qb _ _ _ 0
        · simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
          exact ProbOracleComp.isCostBounded_sample_bind fun _ => by
            split_ifs <;> exact stateT_run_pure_qb _ _ _ 0).mono (Nat.zero_le 1)
  | clientRedeem tid anchors ctxRed chal showIndex maxShows =>
    dsimp only [ihatChalBindSimStep]
    cases st.base.tokens[tid]? with
    | none => exact stateT_run_pure_qb _ _ _ 1
    | some ht =>
      dsimp only
      split_ifs
      · exact stateT_run_pure_qb _ _ _ 1
      · cases List.findLastMatchIdx? _ anchors with
        | none => exact stateT_run_pure_qb _ _ _ 1
        | some _ =>
          dsimp only
          simp only [StateT.run, stateT_bind_apply, stateT_lift_apply, stateT_pure_apply,
            bind_assoc, pure_bind, map_eq_pure_bind]
          cases st.rfCache.lookup ⟨tid, ⟨ctxRed, showIndex⟩⟩ with
          | some _ =>
            simp only [pure_bind]
            exact (ProbOracleComp.IsQueryBounded.query _).bind_zero_right fun _ => .pure _ 0
          | none =>
            simp only [bind_assoc, pure_bind]
            exact ProbOracleComp.isCostBounded_sample_bind fun _ =>
              (ProbOracleComp.IsQueryBounded.query _).bind_zero_right fun _ => .pure _ 0


private lemma chalBindAccept_eq_simAccept
    [DecidableEq C.Context] [DecidableEq C.Challenge] [DecidableEq C.Nullifier]
    (cfg : IhatConfig C) {N : ℕ} (pks : Fin N → C.PK)
    (toks : List (IHAT.HonestToken (ihatTypes C)))
    (st : IhatChalBindSimState C) (out : IHAT.ChalBindOutput (ihatTypes C)) :
    IHAT.chalBindAccept (commitProveIHAT cfg) pks ⟨toks, st.honestNullifiers, st.logged⟩ out =
      ihatChalBindSimAccept cfg pks st out := by
  dsimp only [IHAT.chalBindAccept, ihatChalBindSimAccept, commitProveIHAT]
  cases IHAT.validAnchorSet out.params.anchors <;>
    cases IHAT.allHonestAnchors pks out.params.anchors <;>
    cases cfg.withinCaps out.params <;>
    cases decide (1 ≤ out.params.maxShows) <;>
    cases cfg.redeemSys.verify (IhatRedeemStmt.ofParams out.params out.req.nf) out.req.proof <;>
    simp only [Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true, Bool.not_false,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]

/-! ### Hops `G₀ = G₀'` and `G₁ = G₁'` (`SecretOpeningZK`) -/

private def zkTokensInv (cfg : IhatConfig C) (toks : List (IhatSimToken C))
    (zkSt : List (IhatComMsg C.NfKey C.Context × C.Opening)) : Prop :=
  ∀ ht ∈ toks, ∃ r,
    zkSt[ht.cid]? = some (⟨ht.nfKey, ht.ctxIss⟩, r) ∧
      cfg.mint.com.eval ⟨ht.nfKey, ht.ctxIss⟩ r = ht.c

private lemma zkTokensInv_append_zkSt {cfg : IhatConfig C} {toks : List (IhatSimToken C)}
    {zkSt : List (IhatComMsg C.NfKey C.Context × C.Opening)}
    (hinv : zkTokensInv cfg toks zkSt) (entry : IhatComMsg C.NfKey C.Context × C.Opening) :
    zkTokensInv cfg toks (zkSt ++ [entry]) := fun ht hmem => by
  obtain ⟨r, hget, heval⟩ := hinv ht hmem
  have hlt : ht.cid < zkSt.length := (List.getElem?_eq_some_iff.mp hget).1
  exact ⟨r, by rw [List.getElem?_append_left hlt, hget], heval⟩

private lemma ihatRedeemRel_of_guard (cfg : IhatConfig C)
    {anchors : List C.PK} {ctxIss ctxRed : C.Context} {chal : C.Challenge}
    {showIndex maxShows idx : ℕ} {nfKey : C.NfKey} {r : C.Opening} {c : C.Com} {sig : C.Sig}
    (hval : IHAT.validAnchorSet anchors = true)
    (hcaps : cfg.withinCaps ⟨anchors, ctxIss, ctxRed, chal, maxShows⟩ = true)
    (hshow : showIndex < maxShows) (hc : cfg.mint.com.eval ⟨nfKey, ctxIss⟩ r = c)
    (hidx : List.findLastMatchIdx? (fun pk => cfg.mint.sig.verify pk (cfg.mint.tag c ctxIss) sig)
      anchors = some idx) :
    cfg.redeemSys.rel
      (IhatRedeemStmt.ofParams ⟨anchors, ctxIss, ctxRed, chal, maxShows⟩
        (cfg.deriveNf nfKey ctxRed showIndex))
      ⟨idx, nfKey, r, showIndex, sig⟩ := by
  obtain ⟨hi, hsig, _⟩ := List.findLastMatchIdx?_eq_some_iff.mp hidx
  have hcaps' := Bool.and_eq_true _ _ |>.mp hcaps
  exact (cfg.redeemRel_iff _ _).mpr ⟨hval, hcaps'.1, hcaps'.2, hi, hshow, rfl, hc.symm ▸ hsig⟩

private def zkReprTokens (toks : List (IhatSimToken C))
    (zkSt : List (IhatComMsg C.NfKey C.Context × C.Opening)) :
    List (IHAT.HonestToken (ihatTypes C)) :=
  toks.filterMap fun ht =>
    (zkSt[ht.cid]?).map fun entry => ⟨ht.pk, ht.ctxIss, ⟨ht.nfKey, entry.2, ht.sig⟩⟩

private def zkRepr (st : IhatChalBindSimState C)
    (zkSt : List (IhatComMsg C.NfKey C.Context × C.Opening)) :
    IHAT.ChalBindState (ihatTypes C) :=
  ⟨zkReprTokens st.tokens zkSt, st.honestNullifiers, st.logged⟩

private lemma zkReprTokens_append_zkSt {cfg : IhatConfig C}
    {zkSt : List (IhatComMsg C.NfKey C.Context × C.Opening)} :
    ∀ {toks : List (IhatSimToken C)}, zkTokensInv cfg toks zkSt →
      ∀ entry, zkReprTokens toks (zkSt ++ [entry]) = zkReprTokens toks zkSt
  | [], _, _ => rfl
  | ht :: rest, hinv, entry => by
    obtain ⟨r, hget, _⟩ := hinv ht List.mem_cons_self
    have hlt : ht.cid < zkSt.length := (List.getElem?_eq_some_iff.mp hget).1
    simp only [zkReprTokens, List.filterMap_cons, List.getElem?_append_left hlt, hget,
      Option.map_some]
    exact congrArg _ (zkReprTokens_append_zkSt (fun x hx => hinv x (List.mem_cons_of_mem _ hx)) _)

private lemma zkReprTokens_getElem? {cfg : IhatConfig C}
    {zkSt : List (IhatComMsg C.NfKey C.Context × C.Opening)} :
    ∀ {toks : List (IhatSimToken C)}, zkTokensInv cfg toks zkSt → ∀ (tid : ℕ),
      (zkReprTokens toks zkSt)[tid]? =
        (toks[tid]?).bind fun ht : IhatSimToken C =>
          (zkSt[ht.cid]?).map fun entry =>
            (⟨ht.pk, ht.ctxIss, ⟨ht.nfKey, entry.2, ht.sig⟩⟩ : IHAT.HonestToken (ihatTypes C))
  | [], _, _ => by simp only [zkReprTokens, List.filterMap_nil, List.getElem?_nil, Option.bind_none]
  | ht :: rest, hinv, tid => by
    obtain ⟨r, hget, _⟩ := hinv ht List.mem_cons_self
    simp only [zkReprTokens, List.filterMap_cons, hget, Option.map_some]
    cases tid with
    | zero => simp only [List.getElem?_cons_zero, Option.bind_some, hget, Option.map_some]
    | succ tid =>
      simp only [List.getElem?_cons_succ]
      exact zkReprTokens_getElem? (fun x hx => hinv x (List.mem_cons_of_mem _ hx)) tid

private lemma zkReprTokens_length {cfg : IhatConfig C}
    {zkSt : List (IhatComMsg C.NfKey C.Context × C.Opening)} :
    ∀ {toks : List (IhatSimToken C)}, zkTokensInv cfg toks zkSt →
      (zkReprTokens toks zkSt).length = toks.length
  | [], _ => rfl
  | ht :: rest, hinv => by
    obtain ⟨r, hget, _⟩ := hinv ht List.mem_cons_self
    simp only [zkReprTokens, List.filterMap_cons, hget, Option.map_some, List.length_cons]
    exact congrArg Nat.succ (zkReprTokens_length fun x hx => hinv x (List.mem_cons_of_mem _ hx))

private abbrev ZKJoint (C : IhatCarriers) :=
  IhatChalBindSimState C × List (IhatComMsg C.NfKey C.Context × C.Opening)

private noncomputable def zkJointStep (cfg : IhatConfig C) {N : ℕ} (keys : Fin N → C.PK × C.SK)
    (useSim : Bool) (q : IHAT.ChalBindQuery (ihatTypes C) N) (s : ZKJoint C) :
    PMF (IHAT.chalBindReply (ihatTypes C) q × ZKJoint C) :=
  ProbComp.eval ((fun ⟨⟨r, st'⟩, z'⟩ => (r, st', z')) <$>
    ((ihatChalBindSimStep (m := ProbOracleComp (IhatZKSpec C)) cfg keys ProbOracleComp.sample
      (ProbOracleComp.sample cfg.nfKeyGen)
      (fun m => ProbOracleComp.query (SecretOpeningZKQuery.commit m))
      (fun cid s => do
        match ← ProbOracleComp.query (SecretOpeningZKQuery.prove [cid] (.inl s) (.inl ())) with
        | some (.inl pf) => return some pf
        | _ => return none)
      (fun _ k arg => pure (cfg.deriveEval k arg))
      (fun cid s aux => do
        match ← ProbOracleComp.query (SecretOpeningZKQuery.prove [cid] (.inr s) (.inr aux)) with
        | some (.inr pf) => return some pf
        | _ => return none)
      q s.1).runState
        (secretOpeningZKOracle cfg.mint.com (ihatCombinedSys cfg) ihatMkWit useSim)).run s.2)

private lemma zkJointStep_clientIssue_eq (cfg : IhatConfig C) {N : ℕ} (keys : Fin N → C.PK × C.SK)
    (useSim : Bool) (anchor : Fin N) (ctxIss : C.Context) (st : IhatChalBindSimState C)
    (zkSt : List (IhatComMsg C.NfKey C.Context × C.Opening)) :
    zkJointStep cfg keys useSim (.clientIssue anchor ctxIss) (st, zkSt) =
      cfg.nfKeyGen.eval.bind fun nfKey =>
      cfg.mint.com.openSample.eval.bind fun r =>
      let c := cfg.mint.com.eval ⟨nfKey, ctxIss⟩ r
      let zkSt' := zkSt ++ [(⟨nfKey, ctxIss⟩, r)]
      (if useSim then cfg.mint.issueProof.simProve ⟨ctxIss, c⟩
       else cfg.mint.issueProof.prove ⟨ctxIss, c⟩ ⟨nfKey, r⟩).eval.bind fun pf =>
        if !cfg.mint.issueProof.verify ⟨ctxIss, c⟩ pf then PMF.pure (none, st, zkSt')
        else (cfg.mint.sig.sign (keys anchor).2 (cfg.mint.tag c ctxIss)).eval.bind fun σ =>
          if !cfg.mint.sig.verify (keys anchor).1 (cfg.mint.tag c ctxIss) σ then
            PMF.pure (none, st, zkSt')
          else
            let tok : IhatSimToken C := ⟨zkSt.length, (keys anchor).1, ctxIss, nfKey, c, σ⟩
            PMF.pure (some ⟨st.tokens.length, ⟨c, pf⟩, σ⟩,
              { st with tokens := st.tokens ++ [tok] }, zkSt') := by
  simp only [zkJointStep, ihatChalBindSimStep, ProbOracleComp.runState_bind,
    ProbOracleComp.runState_sample, ProbOracleComp.runState_query,
    StateT.run_bind, StateT.run_lift, pmf_norm]
  refine congrArg _ (funext fun nfKey => ?_)
  simp only [StateT.run, secretOpeningZKOracle, pmf_norm]
  refine congrArg _ (funext fun r => ?_)
  have hrel : cfg.mint.issueProof.rel ⟨ctxIss, cfg.mint.com.eval ⟨nfKey, ctxIss⟩ r⟩ ⟨nfKey, r⟩ :=
    (cfg.issueRel_iff _ _).mpr (by
      cases cfg.proofFreeIssue <;> simp only [IhatIssueRel, ↓reduceIte, Bool.false_eq_true])
  simp only [List.mapM_cons, List.mapM_nil, List.getElem?_append_right (le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, Option.bind_some, Option.pure_def, Option.bind_eq_bind, ihatMkWit,
    ihatCombinedSys, PresentationSystem.sum, hrel, ↓reduceIte]
  cases useSim <;> simp only [Bool.false_eq_true, ↓reduceIte, stateT_pure_apply,
      ProbOracleComp.runState_pure, pmf_norm] <;>
    refine congrArg _ (funext fun pf => ?_) <;>
    cases cfg.mint.issueProof.verify ⟨ctxIss, cfg.mint.com.eval ⟨nfKey, ctxIss⟩ r⟩ pf <;>
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, ProbOracleComp.runState_pure,
      stateT_bind_apply, stateT_lift_apply, stateT_pure_apply, pmf_norm] <;>
    refine congrArg _ (funext fun σ => ?_) <;>
    cases cfg.mint.sig.verify (keys anchor).1 _ σ <;>
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      ProbOracleComp.runState_pure, stateT_pure_apply, pmf_norm]

private lemma zkJointStep_clientRedeem_none (cfg : IhatConfig C) {N : ℕ}
    (keys : Fin N → C.PK × C.SK) (useSim : Bool) (tid : ℕ) (anchors : List C.PK)
    (ctxRed : C.Context) (chal : C.Challenge) (showIndex maxShows : ℕ)
    {st : IhatChalBindSimState C} {zkSt : List (IhatComMsg C.NfKey C.Context × C.Opening)}
    (htok : st.tokens[tid]? = none) :
    zkJointStep cfg keys useSim (.clientRedeem tid anchors ctxRed chal showIndex maxShows)
        (st, zkSt) = PMF.pure (none, st, zkSt) := by
  simp only [zkJointStep, ihatChalBindSimStep, htok, ProbOracleComp.runState_pure,
    StateT.run_pure, pmf_norm]

private lemma zkJointStep_clientRedeem_some (cfg : IhatConfig C) {N : ℕ}
    (keys : Fin N → C.PK × C.SK) (useSim : Bool) (tid : ℕ) (anchors : List C.PK)
    (ctxRed : C.Context) (chal : C.Challenge) (showIndex maxShows : ℕ)
    {st : IhatChalBindSimState C} {zkSt : List (IhatComMsg C.NfKey C.Context × C.Opening)}
    {ht : IhatSimToken C} {r : C.Opening}
    (htok : st.tokens[tid]? = some ht)
    (hr : zkSt[ht.cid]? = some (⟨ht.nfKey, ht.ctxIss⟩, r))
    (hc : cfg.mint.com.eval ⟨ht.nfKey, ht.ctxIss⟩ r = ht.c) :
    zkJointStep cfg keys useSim (.clientRedeem tid anchors ctxRed chal showIndex maxShows)
        (st, zkSt) =
      let params : IHAT.RedeemParams (ihatTypes C) := ⟨anchors, ht.ctxIss, ctxRed, chal, maxShows⟩
      if !(IHAT.validAnchorSet anchors && cfg.withinCaps params &&
          decide (showIndex < maxShows)) then PMF.pure (none, st, zkSt)
      else
        let tgt := cfg.mint.tag ht.c ht.ctxIss
        match List.findLastMatchIdx? (fun pk => cfg.mint.sig.verify pk tgt ht.sig) anchors with
        | none => PMF.pure (none, st, zkSt)
        | some idx =>
          let nf := cfg.deriveNf ht.nfKey ctxRed showIndex
          let stmt := IhatRedeemStmt.ofParams params nf
          (if useSim then cfg.redeemSys.simProve stmt
           else cfg.redeemSys.prove stmt ⟨idx, ht.nfKey, r, showIndex, ht.sig⟩).eval.map
            fun pf => (some ⟨nf, pf⟩,
              { st with
                honestNullifiers := nf :: st.honestNullifiers
                logged := ⟨nf, params⟩ :: st.logged }, zkSt) := by
  simp only [zkJointStep, ihatChalBindSimStep, htok]
  set params : IHAT.RedeemParams (ihatTypes C) := ⟨anchors, ht.ctxIss, ctxRed, chal, maxShows⟩
  cases hguard : (IHAT.validAnchorSet anchors && cfg.withinCaps params &&
      decide (showIndex < maxShows)) with
  | false =>
    simp only [Bool.not_false, ↓reduceIte, ProbOracleComp.runState_pure, StateT.run_pure, pmf_norm]
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hidx : List.findLastMatchIdx?
        (fun pk => cfg.mint.sig.verify pk (cfg.mint.tag ht.c ht.ctxIss) ht.sig) anchors with
    | none => simp only [ProbOracleComp.runState_pure, StateT.run_pure, pmf_norm]
    | some idx =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
      rcases hguard with ⟨⟨hval, hcaps⟩, hshow⟩
      have hrel : cfg.redeemSys.rel
          (IhatRedeemStmt.ofParams params (cfg.deriveNf ht.nfKey ctxRed showIndex))
          ⟨idx, ht.nfKey, r, showIndex, ht.sig⟩ :=
        ihatRedeemRel_of_guard cfg hval hcaps hshow hc hidx
      simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_pure,
        ProbOracleComp.runState_query, StateT.run, secretOpeningZKOracle, IhatConfig.deriveEval]
      cases useSim <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mapM_cons, List.mapM_nil,
        hr, Option.bind_some, Option.pure_def, Option.bind_eq_bind, ihatMkWit, ihatCombinedSys,
        PresentationSystem.sum, hrel, stateT_bind_apply, stateT_pure_apply,
        ProbOracleComp.runState_pure, pmf_norm, PMF.map]

private lemma zkJointStep_clientIssue_preserves_inv (cfg : IhatConfig C) {N : ℕ}
    (keys : Fin N → C.PK × C.SK) (useSim : Bool) (anchor : Fin N) (ctxIss : C.Context)
    (st : IhatChalBindSimState C) (zkSt : List (IhatComMsg C.NfKey C.Context × C.Opening))
    (hinv : zkTokensInv cfg st.tokens zkSt)
    {a : IHAT.chalBindReply (ihatTypes C) (.clientIssue anchor ctxIss)} {s' : ZKJoint C}
    (hm : (a, s') ∈ (zkJointStep cfg keys useSim (.clientIssue anchor ctxIss) (st, zkSt)).support) :
    zkTokensInv cfg s'.1.tokens s'.2 := by
  rw [zkJointStep_clientIssue_eq] at hm
  simp only [PMF.mem_support_bind_iff] at hm
  obtain ⟨nfKey, _, r, _, pf, _, hpost⟩ := hm
  split_ifs at hpost
  · supp_cases hpost
    exact zkTokensInv_append_zkSt hinv _
  · simp only [PMF.mem_support_bind_iff] at hpost
    obtain ⟨σ, _, hpost2⟩ := hpost
    split_ifs at hpost2
    · supp_cases hpost2
      exact zkTokensInv_append_zkSt hinv _
    · supp_cases hpost2
      intro ht hmem
      rcases List.mem_append.mp hmem with hmem | hmem
      · exact zkTokensInv_append_zkSt hinv _ ht hmem
      · cases List.mem_singleton.mp hmem
        exact ⟨r, by simp only [List.getElem?_append_right (le_refl _), Nat.sub_self,
          List.getElem?_cons_zero], rfl⟩

private lemma zkJointStep_preserves_inv (cfg : IhatConfig C) {N : ℕ} (keys : Fin N → C.PK × C.SK)
    (useSim : Bool) (q : IHAT.ChalBindQuery (ihatTypes C) N) (s : ZKJoint C)
    (hinv : zkTokensInv cfg s.1.tokens s.2) (a : IHAT.chalBindReply (ihatTypes C) q)
    (s' : ZKJoint C) (hm : (a, s') ∈ (zkJointStep cfg keys useSim q s).support) :
    zkTokensInv cfg s'.1.tokens s'.2 := by
  rcases s with ⟨st, zkSt⟩
  cases q with
  | issue anchor req ctxIss =>
    simp only [zkJointStep, ihatChalBindSimStep] at hm
    split_ifs at hm
    · simp only [ProbOracleComp.runState_pure, StateT.run_pure] at hm
      supp_cases hm
      exact hinv
    · simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
        ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_lift, StateT.run_pure] at hm
      supp_cases hm
      exact hinv
  | clientIssue anchor ctxIss =>
    exact zkJointStep_clientIssue_preserves_inv cfg keys useSim anchor ctxIss st zkSt hinv hm
  | clientRedeem tid anchors ctxRed chal showIndex maxShows =>
    cases htok : st.tokens[tid]? with
    | none =>
      rw [zkJointStep_clientRedeem_none cfg keys useSim tid anchors ctxRed chal showIndex maxShows
        htok] at hm
      supp_cases hm
      exact hinv
    | some ht =>
      obtain ⟨r, hr, hc⟩ := hinv ht (List.mem_of_getElem? htok)
      rw [zkJointStep_clientRedeem_some cfg keys useSim tid anchors ctxRed chal showIndex maxShows
        htok hr hc] at hm
      dsimp only at hm
      cases hguard : (IHAT.validAnchorSet anchors &&
          cfg.withinCaps ⟨anchors, ht.ctxIss, ctxRed, chal, maxShows⟩ &&
          decide (showIndex < maxShows)) with
      | false =>
        simp only [hguard, Bool.not_false, ↓reduceIte] at hm
        supp_cases hm
        exact hinv
      | true =>
        simp only [hguard, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hm
        cases hidx : List.findLastMatchIdx?
            (fun pk => cfg.mint.sig.verify pk (cfg.mint.tag ht.c ht.ctxIss) ht.sig) anchors with
        | none =>
          simp only [hidx] at hm
          supp_cases hm
          exact hinv
        | some _ =>
          simp only [hidx] at hm
          supp_cases hm
          exact hinv

private lemma eval_zkExperiment_eq_runWith
    [DecidableEq C.Context] [DecidableEq C.Challenge] [DecidableEq C.Nullifier]
    (cfg : IhatConfig C) (N : ℕ) (A : IHAT.ChalBindAdversary (ihatTypes C) N) (useSim : Bool) :
    (secretOpeningZKExperiment cfg.mint.com (ihatCombinedSys cfg) ihatMkWit
        (ihatChalBindZKDist cfg N A) useSim).eval =
      (ProbComp.eval (OracleComp.replicateFin N cfg.mint.sig.keyGen)).bind fun keys =>
        (ProbOracleComp.runWith (zkJointStep cfg keys useSim) (A fun k => (keys k).1)
          (⟨[], [], []⟩, [])).map fun ⟨out, st, _⟩ =>
            ihatChalBindSimAccept cfg (fun k => (keys k).1) st out := by
  simp only [secretOpeningZKExperiment, ihatChalBindZKDist, ProbOracleComp.runState_bind,
    ProbOracleComp.runState_sample, ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_lift,
    StateT.run_pure, ProbOracleComp.runState_simulateState, pmf_norm]
  refine congrArg _ (funext fun keys => ?_)
  rw [ProbOracleComp.eval_runState]
  rfl

private lemma zkReal_clientRedeem_map (cfg : IhatConfig C) (hRed : cfg.redeemSys.Complete) {N : ℕ}
    (keys : Fin N → C.PK × C.SK) (tid : ℕ) (anchors : List C.PK) (ctxRed : C.Context)
    (chal : C.Challenge) (showIndex maxShows : ℕ) (st : IhatChalBindSimState C)
    (zkSt : List (IhatComMsg C.NfKey C.Context × C.Opening))
    (hinv : zkTokensInv cfg st.tokens zkSt) :
    (zkJointStep cfg keys false (.clientRedeem tid anchors ctxRed chal showIndex maxShows)
        (st, zkSt)).map (fun (a, s') => (a, zkRepr s'.1 s'.2)) =
      (IHAT.chalBindOracle (commitProveIHAT cfg) (fun k => ⟨(keys k).1, (keys k).2⟩)
        (.clientRedeem tid anchors ctxRed chal showIndex maxShows) (zkRepr st zkSt)).eval := by
  cases htok : st.tokens[tid]? with
  | none =>
    rw [zkJointStep_clientRedeem_none cfg keys false tid anchors ctxRed chal showIndex maxShows
      htok]
    cases hval : IHAT.validAnchorSet anchors with
    | false =>
      simp only [IHAT.chalBindOracle, hval, Bool.not_false, ↓reduceIte, stateT_pure_apply,
        pmf_norm]
    | true =>
      simp only [IHAT.chalBindOracle, hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        commitProveIHAT, stateT_bind_apply, get, set, getThe,
        MonadStateOf.get, MonadStateOf.set, StateT.get, pure_bind, zkRepr, pmf_norm]
      rw [zkReprTokens_getElem? hinv]
      simp only [htok, Option.bind_none, stateT_pure_apply, pmf_norm]
  | some ht =>
    obtain ⟨r, hr, hc⟩ := hinv ht (List.mem_of_getElem? htok)
    rw [zkJointStep_clientRedeem_some cfg keys false tid anchors ctxRed chal showIndex maxShows
      htok hr hc]
    cases hval : IHAT.validAnchorSet anchors with
    | false =>
      simp only [IHAT.chalBindOracle, hval, Bool.false_and, Bool.not_false, ↓reduceIte,
        stateT_pure_apply, pmf_norm]
    | true =>
      simp only [IHAT.chalBindOracle, hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        commitProveIHAT, stateT_bind_apply, get, set, getThe,
        MonadStateOf.get, MonadStateOf.set, StateT.get, pure_bind, zkRepr]
      rw [zkReprTokens_getElem? hinv]
      simp only [htok, Option.bind_some, hr, hc, Option.map_some, Bool.true_and]
      cases hguard : (cfg.withinCaps ⟨anchors, ht.ctxIss, ctxRed, chal, maxShows⟩ &&
          decide (showIndex < maxShows)) with
      | false =>
        simp only [Bool.not_false, ↓reduceIte, stateT_bind_apply, stateT_lift_apply,
          stateT_pure_apply, pmf_norm]
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases hidx : List.findLastMatchIdx?
            (fun pk => cfg.mint.sig.verify pk (cfg.mint.tag ht.c ht.ctxIss) ht.sig) anchors with
        | none => simp only [stateT_bind_apply, stateT_lift_apply, stateT_pure_apply, pmf_norm]
        | some idx =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
          rcases hguard with ⟨hcaps, hshow⟩
          have hrel := ihatRedeemRel_of_guard cfg hval hcaps hshow hc hidx
          have hge1 : 1 ≤ maxShows :=
            Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hshow)
          simp only [stateT_bind_apply, stateT_lift_apply, pmf_norm, PMF.map]
          refine Probability.PMF.bind_congr_on_support _ _ _ fun pf hpf => ?_
          have hpfV := hRed _ _ hrel pf hpf
          simp only [hcaps, hge1, decide_true, hpfV, Bool.and_self, ↓reduceIte,
            stateT_bind_apply, StateT.set, stateT_pure_apply, pure_bind, pmf_norm]

private lemma zkReal_step_map (cfg : IhatConfig C) (hRed : cfg.redeemSys.Complete) {N : ℕ}
    (keys : Fin N → C.PK × C.SK) (q : IHAT.ChalBindQuery (ihatTypes C) N)
    (st : IhatChalBindSimState C) (zkSt : List (IhatComMsg C.NfKey C.Context × C.Opening))
    (hinv : zkTokensInv cfg st.tokens zkSt) :
    (zkJointStep cfg keys false q (st, zkSt)).map (fun (a, s') => (a, zkRepr s'.1 s'.2)) =
      (IHAT.chalBindOracle (commitProveIHAT cfg) (fun k => ⟨(keys k).1, (keys k).2⟩) q
        (zkRepr st zkSt)).eval := by
  cases q with
  | issue anchor req ctxIss =>
    simp only [zkJointStep, ihatChalBindSimStep, IHAT.chalBindOracle, commitProveIHAT]
    cases cfg.mint.issueProof.verify ⟨ctxIss, req.c⟩ req.proof <;>
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        ProbOracleComp.runState_pure, ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
        StateT.run_pure, StateT.run_bind, StateT.run_lift, stateT_lift_apply, pmf_norm]
  | clientIssue anchor ctxIss =>
    rw [zkJointStep_clientIssue_eq]
    simp only [IHAT.chalBindOracle, commitProveIHAT, stateT_bind_apply, stateT_lift_apply,
      get, set, getThe, MonadStateOf.get, MonadStateOf.set, pmf_norm, PMF.map_bind,
      Bool.false_eq_true, ↓reduceIte]
    refine congrArg _ (funext fun nfKey => congrArg _ (funext fun r =>
      congrArg _ (funext fun pf => ?_)))
    cases cfg.mint.issueProof.verify ⟨ctxIss, cfg.mint.com.eval ⟨nfKey, ctxIss⟩ r⟩ pf with
    | false =>
      simp only [Bool.not_false, ↓reduceIte, stateT_pure_apply, pmf_norm, zkRepr,
        zkReprTokens_append_zkSt hinv]
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pmf_norm]
      refine congrArg _ (funext fun σ => ?_)
      cases cfg.mint.sig.verify (keys anchor).1 _ σ with
      | false =>
        simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, stateT_pure_apply, pmf_norm,
          zkRepr, zkReprTokens_append_zkSt hinv]
      | true =>
        have hkeep := zkReprTokens_append_zkSt hinv (⟨nfKey, ctxIss⟩, r)
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, stateT_bind_apply, StateT.get,
          StateT.set, stateT_pure_apply, pmf_norm, zkRepr, zkReprTokens_length hinv]
        simp only [zkReprTokens, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
          List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
          Option.map_some]
        rw [show List.filterMap _ st.tokens = zkReprTokens st.tokens zkSt from hkeep]
        rfl
  | clientRedeem tid anchors ctxRed chal showIndex maxShows =>
    exact zkReal_clientRedeem_map cfg hRed keys tid anchors ctxRed chal showIndex maxShows st zkSt
      hinv

/-- Hop `G₀ = G₀'`: the real `IHAT.chalBindExperiment` agrees in law with the real-prover
world (`useSim = false`) of `secretOpeningZKExperiment` on `ihatChalBindZKDist`. -/
theorem IhatChalBind.eval_chalBind_eq_zkReal
    [DecidableEq C.Context] [DecidableEq C.Challenge] [DecidableEq C.Nullifier]
    (cfg : IhatConfig C) (hRed : cfg.redeemSys.Complete) (N : ℕ)
    (A : IHAT.ChalBindAdversary (ihatTypes C) N) :
    (IHAT.chalBindExperiment (commitProveIHAT cfg) N A).eval =
      (secretOpeningZKExperiment cfg.mint.com (ihatCombinedSys cfg) ihatMkWit
        (ihatChalBindZKDist cfg N A) false).eval := by
  have hkg : (commitProveIHAT cfg).keyGen = (fun kp => ⟨kp.1, kp.2⟩) <$> cfg.mint.sig.keyGen := rfl
  rw [eval_zkExperiment_eq_runWith]
  simp only [IHAT.chalBindExperiment, hkg, ProbComp.eval_replicateFin_map_coords,
    ProbOracleComp.eval_runState, pmf_norm]
  refine congrArg _ (funext fun keys => ?_)
  have hmap := ProbOracleComp.runWith_map_state_of_invariant
    (oracle := zkJointStep cfg keys false)
    (oracle' := fun q st => (IHAT.chalBindOracle (commitProveIHAT cfg)
      (fun k => ⟨(keys k).1, (keys k).2⟩) q st).eval)
    (represent := fun s : ZKJoint C => zkRepr s.1 s.2)
    (invariant := fun s => zkTokensInv cfg s.1.tokens s.2)
    (zkJointStep_preserves_inv cfg keys false)
    (fun q ⟨st, zkSt⟩ hinv => zkReal_step_map cfg hRed keys q st zkSt hinv)
    (A fun k => (keys k).1) (⟨[], [], []⟩, []) (fun _ h => nomatch h)
  simp only [zkRepr, zkReprTokens, List.filterMap_nil] at hmap
  rw [show (ProbOracleComp.runWith (fun q st => (IHAT.chalBindOracle (commitProveIHAT cfg)
      (fun k => ⟨(keys k).1, (keys k).2⟩) q st).eval) (A fun k => (keys k).1) ⟨[], [], []⟩).bind
      (fun x => PMF.pure (IHAT.chalBindAccept (commitProveIHAT cfg) (fun k => (keys k).1)
        x.2 x.1)) =
      (ProbOracleComp.runWith (fun q st => (IHAT.chalBindOracle (commitProveIHAT cfg)
        (fun k => ⟨(keys k).1, (keys k).2⟩) q st).eval) (A fun k => (keys k).1) ⟨[], [], []⟩).map
        (fun x => IHAT.chalBindAccept (commitProveIHAT cfg) (fun k => (keys k).1) x.2 x.1) from rfl,
    ← hmap, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun ⟨out, st, zkSt⟩ => ?_)
  exact chalBindAccept_eq_simAccept cfg (fun k => (keys k).1) (zkReprTokens st.tokens zkSt) st out

private lemma zkSim_step_map (cfg : IhatConfig C) {N : ℕ} (keys : Fin N → C.PK × C.SK)
    (dummyMsg : IhatComMsg C.NfKey C.Context) (q : IHAT.ChalBindQuery (ihatTypes C) N)
    (s : ZKJoint C) (hinv : zkTokensInv cfg s.1.tokens s.2) :
    (zkJointStep cfg keys true q s).map (fun (a, s') =>
        (a, { s'.1 with tokens := s'.1.tokens.map fun ht => { ht with cid := 0 } })) =
      ProbComp.eval ((ihatChalBindSimStep
        (m := ProbOracleComp (fun _ : MessagePair (IhatComMsg C.NfKey C.Context) => C.Com))
        cfg keys ProbOracleComp.sample (ProbOracleComp.sample cfg.nfKeyGen)
        (fun m => (0, ·) <$> ProbOracleComp.query ⟨m, dummyMsg⟩)
        (fun _ s => some <$> ProbOracleComp.sample (cfg.mint.issueProof.simProve s))
        (fun _ k arg => pure (cfg.deriveEval k arg))
        (fun _ s _ => some <$> ProbOracleComp.sample (cfg.redeemSys.simProve s)) q
        { s.1 with tokens := s.1.tokens.map fun ht => { ht with cid := 0 } }).run
          fun p => (fun r => cfg.mint.com.eval p.msg₀ r) <$> cfg.mint.com.openSample) := by
  rcases s with ⟨st, zkSt⟩
  cases q with
  | issue anchor req ctxIss =>
    simp only [zkJointStep, ihatChalBindSimStep]
    cases cfg.mint.issueProof.verify ⟨ctxIss, req.c⟩ req.proof <;>
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        ProbOracleComp.runState_pure, ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
        ProbOracleComp.run_pure, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
        StateT.run_pure, StateT.run_bind, StateT.run_lift, pmf_norm]
  | clientIssue anchor ctxIss =>
    rw [zkJointStep_clientIssue_eq]
    simp only [ihatChalBindSimStep, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
      ProbOracleComp.run_map, ProbOracleComp.run_query, ↓reduceIte, pmf_norm]
    refine congrArg _ (funext fun nfKey => congrArg _ (funext fun r =>
      congrArg _ (funext fun pf => ?_)))
    cases cfg.mint.issueProof.verify ⟨ctxIss, cfg.mint.com.eval ⟨nfKey, ctxIss⟩ r⟩ pf <;>
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        ProbOracleComp.run_pure, ProbOracleComp.run_bind, ProbOracleComp.run_sample, pmf_norm]
    refine congrArg _ (funext fun σ => ?_)
    cases cfg.mint.sig.verify (keys anchor).1 _ σ <;>
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        ProbOracleComp.run_pure, pmf_norm, List.length_map, List.map_append, List.map_cons,
        List.map_nil]
  | clientRedeem tid anchors ctxRed chal showIndex maxShows =>
    cases htok : st.tokens[tid]? with
    | none =>
      rw [zkJointStep_clientRedeem_none cfg keys true tid anchors ctxRed chal showIndex maxShows
        htok]
      simp only [ihatChalBindSimStep, List.getElem?_map, htok, Option.map_none,
        ProbOracleComp.run_pure, pmf_norm]
    | some ht =>
      obtain ⟨r, hr, hc⟩ := hinv ht (List.mem_of_getElem? htok)
      rw [zkJointStep_clientRedeem_some cfg keys true tid anchors ctxRed chal showIndex maxShows
        htok hr hc]
      simp only [ihatChalBindSimStep, List.getElem?_map, htok, Option.map_some, ↓reduceIte]
      split_ifs
      · simp only [ProbOracleComp.run_pure, pmf_norm]
      · cases List.findLastMatchIdx? _ anchors with
        | none => simp only [ProbOracleComp.run_pure, pmf_norm]
        | some _ =>
          simp only [ProbOracleComp.run_bind, ProbOracleComp.run_pure, ProbOracleComp.run_map,
            ProbOracleComp.run_sample, IhatConfig.deriveEval, pmf_norm, PMF.map]

/-- Hop `G₁ = G₁'`: the simulated-prover world (`useSim = true`) of
`secretOpeningZKExperiment` on `ihatChalBindZKDist` agrees in law with the real-commitment
world (`b = false`) of `Commitment.multiCommitExperiment` on `ihatChalBindHideProg`. -/
theorem IhatChalBind.eval_zkSim_eq_multiCommitFalse
    [DecidableEq C.Context] [DecidableEq C.Challenge] [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : IhatConfig C) (N : ℕ) (dummyMsg : IhatComMsg C.NfKey C.Context)
    (A : IHAT.ChalBindAdversary (ihatTypes C) N) :
    (secretOpeningZKExperiment cfg.mint.com (ihatCombinedSys cfg) ihatMkWit
        (ihatChalBindZKDist cfg N A) true).eval =
      (Commitment.multiCommitExperiment cfg.mint.com.toCommitmentScheme
        (fun _ => ihatChalBindHideProg cfg N dummyMsg A) false).eval := by
  rw [eval_zkExperiment_eq_runWith]
  simp only [Commitment.multiCommitExperiment, BlindCom.toCommitmentScheme,
    Commitment.Scheme.commitment, ihatChalBindHideProg, ProbOracleComp.run_bind,
    ProbOracleComp.run_sample, ProbOracleComp.run_pure, ProbOracleComp.run_simulateState,
    ProbOracleComp.eval_runState, MessagePair.select_false, Functor.map_map, pmf_norm]
  refine congrArg _ (funext fun keys => ?_)
  have hmap := ProbOracleComp.runWith_map_state_of_invariant
    (oracle := zkJointStep cfg keys true)
    (oracle' := fun q st => ProbComp.eval ((ihatChalBindSimStep
      (m := ProbOracleComp (fun _ : MessagePair (IhatComMsg C.NfKey C.Context) => C.Com))
      cfg keys ProbOracleComp.sample (ProbOracleComp.sample cfg.nfKeyGen)
      (fun m => (0, ·) <$> ProbOracleComp.query ⟨m, dummyMsg⟩)
      (fun _ s => some <$> ProbOracleComp.sample (cfg.mint.issueProof.simProve s))
      (fun _ k arg => pure (cfg.deriveEval k arg))
      (fun _ s _ => some <$> ProbOracleComp.sample (cfg.redeemSys.simProve s)) q st).run
        fun p => (fun r => cfg.mint.com.eval p.msg₀ r) <$> cfg.mint.com.openSample))
    (represent := fun s : ZKJoint C =>
      { s.1 with tokens := s.1.tokens.map fun ht => { ht with cid := 0 } })
    (invariant := fun s => zkTokensInv cfg s.1.tokens s.2)
    (zkJointStep_preserves_inv cfg keys true) (zkSim_step_map cfg keys dummyMsg)
    (A fun k => (keys k).1) (⟨[], [], []⟩, []) (fun _ h => nomatch h)
  simp only [List.map_nil] at hmap
  simp only [StateT.run]
  rw [← hmap, PMF.bind_map, PMF.map]
  rfl


end ChalBind

end Cslib.Crypto.AnonymousToken.MintPresent
