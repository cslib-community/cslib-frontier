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
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Simulation-Hiding Hybrid Hops for Commit-and-Prove ACT Challenge Binding

Defines the shared opening-free simulated state, hybrid handlers, query bounds, and two-hop
reduction (`G₀ → G₁ → G₂ → G₂'`) from `ACT.chalBindExperiment (commitProveACT cfg)` to the
lazy-nullifier simulated execution `actChalBindSimExtHandler` run against `cfg.spendSys.simProve`.

## Scope

All security bounds in this module are **original concrete, finite-query reduction lemmas**
(`Adv(A) ≤ ∑ Adv(B_A)`) over `ProbComp` and `ProbOracleComp` with explicit reduction programs and
explicit `IsQueryBounded` query bounds. They are **not** asymptotic PPT security theorems (no
Turing-machine runtime certificates; tracked under `#7068`). Both the one-way `deriveNf` reduction
in `MintPresent.ACT.ChallengeBinding` and the no-reissue reduction in
`MintPresent.ACT.ChallengeBindingNoReissue` build on this shared two-hop bridge.

## Main definitions

* `Cslib.Crypto.AnonymousToken.MintPresent.ActChalBindSimState`: opening-free simulated state
  record for challenge-binding hybrids (reusing `ActSimToken` and `ActSimPending` from
  `ACT.Scheme`).
* `Cslib.Crypto.AnonymousToken.MintPresent.actChalBindZKHandler`,
  `Cslib.Crypto.AnonymousToken.MintPresent.actChalBindZKDist`,
  `Cslib.Crypto.AnonymousToken.MintPresent.actChalBindHideHandler`,
  `Cslib.Crypto.AnonymousToken.MintPresent.actChalBindHideProg`,
  `Cslib.Crypto.AnonymousToken.MintPresent.actChalBindHideDist`,
  `Cslib.Crypto.AnonymousToken.MintPresent.actChalBindSimExtHandler`,
  `Cslib.Crypto.AnonymousToken.MintPresent.actChalBindSimExtAdv`: explicit secret-opening ZK,
  multi-commitment hiding, and Sim-Ext reductions.

## Main results

* `Cslib.Crypto.AnonymousToken.MintPresent.actChalBindZKDist_queryBound`,
  `Cslib.Crypto.AnonymousToken.MintPresent.actChalBindHideProg_queryBound`,
  `Cslib.Crypto.AnonymousToken.MintPresent.actChalBindSimExtAdv_queryBound`: explicit `2 * Q` and
  `Q` oracle query bounds on the ZK, hiding, and Sim-Ext reductions.
* `Cslib.Crypto.AnonymousToken.MintPresent.commitProveACT_chalBindExperiment_le_zk_add_hide_add_sim`
  — shared two-hop ZK-and-hiding bridge to the lazy-nullifier simulated execution.

## References

* [*VOLE-ACT*][VOLEACT2026], Protocol Specification (`#issuance`, `#spending`).
* [C. Patton, T. Zhang, *vole-mole*][VoleMole2026], generic commit-and-prove ACT challenge binding.
-/

public section

namespace Cslib.Crypto.AnonymousToken.MintPresent

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Commitment (MultiCommitCont slotHidingReduction)
open Cslib.ProbOracleComp (simulateState)
open scoped ENNReal NNReal

section ChalBindHops

variable {C : ActCarriers}

private lemma stateT_run_lift_bind {σ α β : Type} (p : ProbComp α)
    (f : α → StateT σ ProbComp β) (s : σ) :
    ((StateT.lift p >>= f).run s) = p >>= fun a => (f a).run s := by
  simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]

private lemma stateT_run_get_bind {σ β : Type} (f : σ → StateT σ ProbComp β) (s : σ) :
    ((get >>= f).run s) = (f s).run s := by
  simp only [StateT.run_bind, StateT.run_get, pure_bind]

private lemma stateT_run_set_bind {σ β : Type} (s' : σ) (f : Unit → StateT σ ProbComp β) (s : σ) :
    ((set s' >>= f).run s) = (f ()).run s' := by
  simp only [StateT.run_bind, StateT.run_set, pure_bind]

private lemma stateT_pure_apply {σ α : Type} (a : α) (s : σ) :
    (pure a : StateT σ ProbComp α) s = pure (a, s) := rfl

private lemma stateT_bind_apply {σ α β : Type} (x : StateT σ ProbComp α)
    (f : α → StateT σ ProbComp β) (s : σ) :
    (x >>= f) s = x s >>= fun p => f p.1 p.2 := rfl

private lemma stateT_lift_apply {σ α : Type} (p : ProbComp α) (s : σ) :
    (StateT.lift p : StateT σ ProbComp α) s = p >>= fun a => pure (a, s) := rfl

private lemma runState_freePure {Query σ α : Type} {spec : Query → Type}
    (a : α) (O : (q : Query) → StateT σ ProbComp (spec q)) :
    ProbOracleComp.runState (PFunctor.FreeM.pure a : ProbOracleComp spec α) O = pure a := rfl

private lemma runState_freeBind {Query σ α β : Type} {spec : Query → Type}
    (p : ProbOracleComp spec α) (k : α → ProbOracleComp spec β)
    (O : (q : Query) → StateT σ ProbComp (spec q)) :
    ProbOracleComp.runState (PFunctor.FreeM.bind p k : ProbOracleComp spec β) O =
      ProbOracleComp.runState p O >>= fun a => ProbOracleComp.runState (k a) O :=
  ProbOracleComp.runState_bind p k O


private lemma eval_freePure {α : Type} (a : α) :
    ProbComp.eval (PFunctor.FreeM.pure a) = PMF.pure a := rfl

private lemma isQB_ite_sample {Q : Type} {S : Q → Type} {α β : Type} {k : ℕ} (b : Bool)
    (a : β) (d : ProbComp α) (f : α → β) :
    (if b then (pure a : ProbOracleComp S β)
      else ProbOracleComp.sample d >>= fun x => pure (f x)).IsQueryBounded k := by
  cases b
  · exact ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ k
  · exact .pure _ k

private lemma list_set_eq_self {α : Type} :
    ∀ (xs : List α) (i : ℕ) (a : α), xs[i]? = some a → xs.set i a = xs
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases Option.some.inj h; rfl
  | _ :: xs, i + 1, a, h => by simp only [List.set_cons_succ, list_set_eq_self xs i a h]


/-! ### Hybrid states and reduction definitions for one-way `deriveNf` challenge binding -/

/-- State for the `ACT-ChalBind` ZK and hiding reductions. -/
structure ActChalBindSimState (C : ActCarriers) where
  /-- One-shot refund handles from `.spend`. -/
  pendingRef : List (Option (ActRefundState C.Com C.Context))
  /-- Live honest client tokens. -/
  tokens : List (Option (ActSimToken C))
  /-- Pending honest client spends. -/
  pendingSpends : List (Option (ActSimPending C))
  /-- Honest nullifiers emitted by `clientSpend`. -/
  honestNullifiers : List C.Nullifier
  /-- Logged `(nf, ctxIss, chal, spent)` entries (one per accepted `clientSpend`). -/
  logged : List (ACT.ChalBindEntry (actTypes C))

/-- Handler for `actChalBindZKDist` (hop `G₀' → G₁`): holds `(pk, sk)` locally and routes every
honest commitment and proof through `secretOpeningZKOracle`. -/
@[expose] def actChalBindZKHandler (cfg : ActConfig C) (pk : C.PK) (sk : C.SK)
    (q : ACT.ChalBindQuery (actTypes C)) :
    StateT (ActChalBindSimState C) (ProbOracleComp (ActZKSpec C))
      (ACT.chalBindReply (actTypes C) q) := fun st =>
  match q with
  | .issue req c₀ ctxIss =>
    if !(decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit) && actValidInitCredit cfg c₀ &&
        cfg.mint.issueProof.verify ⟨ctxIss, c₀, req.c⟩ req.proof) then
      pure (none, st)
    else do
      let σ ← ProbOracleComp.sample
        (cfg.mint.sig.sign sk (cfg.mint.tag req.c (actIssueAttr cfg.proofFreeIssue c₀ ctxIss)))
      return (some ⟨c₀, σ⟩, st)
  | .spend req ctxIss chal =>
    if decide (req.debit ≤ cfg.maxCredit) &&
        cfg.spendSys.verify ⟨pk, ctxIss, chal, req.nf, req.debit, req.cNext⟩ req.proof then
      let rid := st.pendingRef.length
      pure (some ⟨req.nf, req.debit, rid⟩,
        { st with pendingRef := st.pendingRef ++ [some ⟨req.cNext, ctxIss⟩] })
    else pure (none, st)
  | .refund rid amount =>
    match st.pendingRef[rid]? with
    | some (some refSt) =>
      let st' := { st with pendingRef := st.pendingRef.set rid none }
      if !decide (amount ≤ cfg.maxCredit) then pure (none, st')
      else do
        let σ ← ProbOracleComp.sample
          (cfg.mint.sig.sign sk (cfg.mint.tag refSt.cNext ⟨false, amount, refSt.ctxIss⟩))
        return (some ⟨amount, σ⟩, st')
    | _ => pure (none, st)
  | .clientIssue c₀ ctxIss =>
    if !(decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit) && actValidInitCredit cfg c₀) then
      pure (none, st)
    else do
      let nfSec ← ProbOracleComp.sample cfg.nfSecretGen
      let tInit := if cfg.proofFreeIssue then 0 else c₀
      let (cid, c) ← ProbOracleComp.query (SecretOpeningZKQuery.commit ⟨nfSec, ctxIss, tInit⟩)
      let pf? ← ProbOracleComp.query
        (SecretOpeningZKQuery.prove [cid] (Sum.inl ⟨ctxIss, c₀, c⟩) (Sum.inl ()))
      let some (Sum.inl pf) := pf? | return (none, st)
      if !cfg.mint.issueProof.verify ⟨ctxIss, c₀, c⟩ pf then return (none, st)
      let attr := actIssueAttr cfg.proofFreeIssue c₀ ctxIss
      let σ ← ProbOracleComp.sample (cfg.mint.sig.sign sk (cfg.mint.tag c attr))
      if !cfg.mint.sig.verify pk (cfg.mint.tag c attr) σ then return (none, st)
      let xInit := if cfg.proofFreeIssue then c₀ else 0
      let tid := st.tokens.length
      let tok : ActSimToken C := ⟨cid, ctxIss, nfSec, tInit, xInit, cfg.proofFreeIssue, c, σ⟩
      return (some ⟨tid, ⟨c, pf⟩, ⟨c₀, σ⟩⟩, { st with tokens := st.tokens ++ [some tok] })
  | .clientSpend tid chal debit =>
    match st.tokens[tid]? with
    | some (some ht) =>
      if !decide (debit ≤ cfg.maxCredit ∧ debit ≤ ht.t + ht.x ∧
          ht.t + ht.x - debit ≤ cfg.maxCredit) then
        pure (none, st)
      else do
        let nfSecNext ← ProbOracleComp.sample cfg.nfSecretGen
        let tNext := ht.t + ht.x - debit
        let (cidNext, cNext) ← ProbOracleComp.query
          (SecretOpeningZKQuery.commit ⟨nfSecNext, ht.ctxIss, tNext⟩)
        let nf := cfg.deriveNf ht.nfSec
        let stmt : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com :=
          ⟨pk, ht.ctxIss, chal, nf, debit, cNext⟩
        let pf? ← ProbOracleComp.query (SecretOpeningZKQuery.prove [ht.cid, cidNext]
          (Sum.inr stmt) (Sum.inr ⟨ht.x, ht.isInit, ht.c, ht.s⟩))
        let some (Sum.inr pf) := pf? | return (none, st)
        let psid := st.pendingSpends.length
        let st' : ActChalBindSimState C :=
          { st with
            tokens := st.tokens.set tid none
            pendingSpends :=
              st.pendingSpends ++ [some ⟨cidNext, ht.ctxIss, nfSecNext, tNext, cNext⟩]
            honestNullifiers := nf :: st.honestNullifiers
            logged := ⟨nf, ht.ctxIss, chal, debit⟩ :: st.logged }
        return (some (psid, ⟨nf, debit, cNext, pf⟩), st')
    | _ => pure (none, st)
  | .clientFinalize psid resp =>
    match st.pendingSpends[psid]? with
    | some (some hps) =>
      if decide (resp.refund ≤ cfg.maxCredit) &&
          cfg.mint.sig.verify pk
            (cfg.mint.tag hps.cNext ⟨false, resp.refund, hps.ctxIss⟩) resp.sig then
        let tid := st.tokens.length
        let tok' : ActSimToken C :=
          ⟨hps.cidNext, hps.ctxIss, hps.nfSecNext, hps.tNext, resp.refund, false, hps.cNext,
            resp.sig⟩
        pure (some tid,
          { st with
            pendingSpends := st.pendingSpends.set psid none
            tokens := st.tokens ++ [some tok'] })
      else pure (none, st)
    | _ => pure (none, st)

/-- Explicit `SecretOpeningZK` distinguisher for `ACT.chalBindExperiment` (independent of
`spendExtract`). -/
@[expose] def actChalBindZKDist
    [DecidableEq C.Context] [DecidableEq C.Challenge] [DecidableEq C.Nullifier]
    (cfg : ActConfig C) (mode : ACT.VerifiabilityMode)
    (A : ACT.ChalBindAdversary (actTypes C)) :
    ProbOracleComp (ActZKSpec C) Bool := do
  let (pk, sk) ← ProbOracleComp.sample cfg.mint.sig.keyGen
  let vk? : Option C.PK := match mode with | .pub => some pk | .priv => none
  let (out, st) ←
    (simulateState (actChalBindZKHandler cfg pk sk) (A pk vk?)).run ⟨[], [], [], [], []⟩
  return decide (out.req.debit ≤ cfg.maxCredit) &&
    cfg.spendSys.verify ⟨pk, out.ctxIss, out.chal, out.req.nf, out.req.debit, out.req.cNext⟩
      out.req.proof &&
    decide (out.req.nf ∈ st.honestNullifiers ∧
      (⟨out.req.nf, out.ctxIss, out.chal, out.req.debit⟩ : ACT.ChalBindEntry (actTypes C)) ∉
        st.logged)

/-- `actChalBindZKDist` makes at most `2 * Q` queries to the `SecretOpeningZK` oracle. -/
theorem actChalBindZKDist_queryBound
    [DecidableEq C.Context] [DecidableEq C.Challenge] [DecidableEq C.Nullifier]
    (cfg : ActConfig C) (mode : ACT.VerifiabilityMode)
    (A : ACT.ChalBindAdversary (actTypes C)) {Q : ℕ}
    (hQ : ∀ pk vk?, (A pk vk?).IsQueryBounded Q) :
    (actChalBindZKDist cfg mode A).IsQueryBounded (2 * Q) := by
  dsimp only [actChalBindZKDist]
  refine ProbOracleComp.isCostBounded_sample_bind fun kp => ?_
  have hh (q : ACT.ChalBindQuery (actTypes C)) (st : ActChalBindSimState C) :
      (actChalBindZKHandler cfg kp.1 kp.2 q st).IsQueryBounded 2 := by
    cases q with
    | issue _ _ _ => dsimp only [actChalBindZKHandler]; exact isQB_ite_sample _ _ _ _
    | spend _ _ _ => dsimp only [actChalBindZKHandler]; split <;> exact .pure _ 2
    | refund rid _ =>
      dsimp only [actChalBindZKHandler]
      rcases st.pendingRef[rid]? with _ | _ | _ <;>
        first | exact .pure _ 2 | exact isQB_ite_sample _ _ _ _
    | clientIssue _ _ =>
      dsimp only [actChalBindZKHandler]
      split
      · exact .pure _ 2
      · refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
          ProbOracleComp.isCostBounded_query_bind fun _ =>
          ProbOracleComp.isCostBounded_query_bind fun pf? => ?_
        rcases pf? with _ | _ | _
        · exact .pure _ 0
        · dsimp only
          split
          · exact .pure _ 0
          · refine ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
            split <;> exact .pure _ 0
        · exact .pure _ 0
    | clientSpend tid _ _ =>
      dsimp only [actChalBindZKHandler]
      rcases st.tokens[tid]? with _ | _ | _
      · exact .pure _ 2
      · exact .pure _ 2
      · dsimp only
        split
        · exact .pure _ 2
        · refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
            ProbOracleComp.isCostBounded_query_bind fun _ =>
            ProbOracleComp.isCostBounded_query_bind fun pf? => ?_
          rcases pf? with _ | _ | _ <;> exact .pure _ 0
    | clientFinalize psid _ =>
      dsimp only [actChalBindZKHandler]
      rcases st.pendingSpends[psid]? with _ | _ | _ <;>
        first | exact .pure _ 2 | (dsimp only; split <;> exact .pure _ 2)
  exact (ProbOracleComp.simulateState_isQueryBounded (actChalBindZKHandler cfg kp.1 kp.2) hh
    (hQ kp.1 _) ⟨[], [], [], [], []⟩).bind_pure

/-- Handler for the `ACT-ChalBind` adaptive multi-commitment hiding program (`G₁ → G₂`), replacing
every honest commitment with `Com(dummyMsg, r)` where `dummyMsg = ⟨dummyNfSec, dummyCtx, 0⟩`. -/
@[expose] def actChalBindHideHandler (cfg : ActConfig C)
    (dummyMsg : ActComMsg C.NfSecret C.Context) (pk : C.PK) (sk : C.SK)
    (q : ACT.ChalBindQuery (actTypes C)) :
    StateT (ActChalBindSimState C)
      (ProbOracleComp (fun _ : MessagePair (ActComMsg C.NfSecret C.Context) => C.Com))
      (ACT.chalBindReply (actTypes C) q) := fun st =>
  match q with
  | .issue req c₀ ctxIss =>
    if !(decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit) && actValidInitCredit cfg c₀ &&
        cfg.mint.issueProof.verify ⟨ctxIss, c₀, req.c⟩ req.proof) then pure (none, st)
    else do
      let σ ← ProbOracleComp.sample
        (cfg.mint.sig.sign sk (cfg.mint.tag req.c (actIssueAttr cfg.proofFreeIssue c₀ ctxIss)))
      return (some ⟨c₀, σ⟩, st)
  | .spend req ctxIss chal =>
    if decide (req.debit ≤ cfg.maxCredit) &&
        cfg.spendSys.verify ⟨pk, ctxIss, chal, req.nf, req.debit, req.cNext⟩ req.proof then
      pure (some ⟨req.nf, req.debit, st.pendingRef.length⟩,
        { st with pendingRef := st.pendingRef ++ [some ⟨req.cNext, ctxIss⟩] })
    else pure (none, st)
  | .refund rid amount =>
    match st.pendingRef[rid]? with
    | some (some refSt) =>
      let st' := { st with pendingRef := st.pendingRef.set rid none }
      if !decide (amount ≤ cfg.maxCredit) then pure (none, st')
      else do
        let σ ← ProbOracleComp.sample
          (cfg.mint.sig.sign sk (cfg.mint.tag refSt.cNext ⟨false, amount, refSt.ctxIss⟩))
        return (some ⟨amount, σ⟩, st')
    | _ => pure (none, st)
  | .clientIssue c₀ ctxIss =>
    if !(decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit) && actValidInitCredit cfg c₀) then pure (none, st)
    else do
      let nfSec ← ProbOracleComp.sample cfg.nfSecretGen
      let tInit := if cfg.proofFreeIssue then 0 else c₀
      let c ← ProbOracleComp.query ⟨⟨nfSec, ctxIss, tInit⟩, dummyMsg⟩
      let pf ← ProbOracleComp.sample (cfg.mint.issueProof.simProve ⟨ctxIss, c₀, c⟩)
      if !cfg.mint.issueProof.verify ⟨ctxIss, c₀, c⟩ pf then return (none, st)
      let attr := actIssueAttr cfg.proofFreeIssue c₀ ctxIss
      let σ ← ProbOracleComp.sample (cfg.mint.sig.sign sk (cfg.mint.tag c attr))
      if !cfg.mint.sig.verify pk (cfg.mint.tag c attr) σ then return (none, st)
      let xInit := if cfg.proofFreeIssue then c₀ else 0
      let tid := st.tokens.length
      return (some ⟨tid, ⟨c, pf⟩, ⟨c₀, σ⟩⟩,
        { st with tokens := st.tokens ++ [some ⟨0, ctxIss, nfSec, tInit, xInit,
            cfg.proofFreeIssue, c, σ⟩] })
  | .clientSpend tid chal debit =>
    match st.tokens[tid]? with
    | some (some ht) =>
      if !decide (debit ≤ cfg.maxCredit ∧ debit ≤ ht.t + ht.x ∧
          ht.t + ht.x - debit ≤ cfg.maxCredit) then pure (none, st)
      else do
        let nfSecNext ← ProbOracleComp.sample cfg.nfSecretGen
        let tNext := ht.t + ht.x - debit
        let cNext ← ProbOracleComp.query ⟨⟨nfSecNext, ht.ctxIss, tNext⟩, dummyMsg⟩
        let nf := cfg.deriveNf ht.nfSec
        let pf ← ProbOracleComp.sample
          (cfg.spendSys.simProve ⟨pk, ht.ctxIss, chal, nf, debit, cNext⟩)
        let psid := st.pendingSpends.length
        return (some (psid, ⟨nf, debit, cNext, pf⟩),
          { st with
            tokens := st.tokens.set tid none
            pendingSpends := st.pendingSpends ++ [some ⟨0, ht.ctxIss, nfSecNext, tNext, cNext⟩]
            honestNullifiers := nf :: st.honestNullifiers
            logged := ⟨nf, ht.ctxIss, chal, debit⟩ :: st.logged })
    | _ => pure (none, st)
  | .clientFinalize psid resp =>
    match st.pendingSpends[psid]? with
    | some (some hps) =>
      if decide (resp.refund ≤ cfg.maxCredit) &&
          cfg.mint.sig.verify pk
            (cfg.mint.tag hps.cNext ⟨false, resp.refund, hps.ctxIss⟩) resp.sig then
        let tid := st.tokens.length
        pure (some tid,
          { st with
            pendingSpends := st.pendingSpends.set psid none
            tokens := st.tokens ++ [some ⟨0, hps.ctxIss, hps.nfSecNext, hps.tNext,
              resp.refund, false, hps.cNext, resp.sig⟩] })
      else pure (none, st)
    | _ => pure (none, st)

/-- Adaptive `Q`-slot commitment-pair program for `ACT.chalBindExperiment` (independent of
`spendExtract`). -/
@[expose] def actChalBindHideProg
    [DecidableEq C.Context] [DecidableEq C.Challenge] [DecidableEq C.Nullifier]
    (cfg : ActConfig C) (mode : ACT.VerifiabilityMode)
    (dummyNfSec : C.NfSecret) (dummyCtx : C.Context)
    (A : ACT.ChalBindAdversary (actTypes C)) :
    ProbOracleComp (fun _ : MessagePair (ActComMsg C.NfSecret C.Context) => C.Com) Bool := do
  let (pk, sk) ← ProbOracleComp.sample cfg.mint.sig.keyGen
  let vk? : Option C.PK := match mode with | .pub => some pk | .priv => none
  let (out, st) ←
    (simulateState (actChalBindHideHandler cfg ⟨dummyNfSec, dummyCtx, 0⟩ pk sk) (A pk vk?)).run
      ⟨[], [], [], [], []⟩
  return decide (out.req.debit ≤ cfg.maxCredit) &&
    cfg.spendSys.verify ⟨pk, out.ctxIss, out.chal, out.req.nf, out.req.debit, out.req.cNext⟩
      out.req.proof &&
    decide (out.req.nf ∈ st.honestNullifiers ∧
      (⟨out.req.nf, out.ctxIss, out.chal, out.req.debit⟩ : ACT.ChalBindEntry (actTypes C)) ∉
        st.logged)

/-- `actChalBindHideProg` makes at most `Q` commitment queries. -/
theorem actChalBindHideProg_queryBound
    [DecidableEq C.Context] [DecidableEq C.Challenge] [DecidableEq C.Nullifier]
    (cfg : ActConfig C) (mode : ACT.VerifiabilityMode)
    (dummyNfSec : C.NfSecret) (dummyCtx : C.Context)
    (A : ACT.ChalBindAdversary (actTypes C)) {Q : ℕ}
    (hQ : ∀ pk vk?, (A pk vk?).IsQueryBounded Q) :
    (actChalBindHideProg cfg mode dummyNfSec dummyCtx A).IsQueryBounded Q := by
  dsimp only [actChalBindHideProg]
  refine ProbOracleComp.isCostBounded_sample_bind fun kp => ?_
  have hh (q : ACT.ChalBindQuery (actTypes C)) (st : ActChalBindSimState C) :
      (actChalBindHideHandler cfg ⟨dummyNfSec, dummyCtx, 0⟩ kp.1 kp.2 q st).IsQueryBounded 1 := by
    cases q with
    | issue _ _ _ => dsimp only [actChalBindHideHandler]; exact isQB_ite_sample _ _ _ _
    | spend _ _ _ => dsimp only [actChalBindHideHandler]; split <;> exact .pure _ 1
    | refund rid _ =>
      dsimp only [actChalBindHideHandler]
      rcases st.pendingRef[rid]? with _ | _ | _ <;>
        first | exact .pure _ 1 | exact isQB_ite_sample _ _ _ _
    | clientIssue _ _ =>
      dsimp only [actChalBindHideHandler]
      split
      · exact .pure _ 1
      · refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
          ProbOracleComp.isCostBounded_query_bind fun _ =>
          ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
        split
        · exact .pure _ 0
        · refine ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
          split <;> exact .pure _ 0
    | clientSpend tid _ _ =>
      dsimp only [actChalBindHideHandler]
      rcases st.tokens[tid]? with _ | _ | _
      · exact .pure _ 1
      · exact .pure _ 1
      · dsimp only
        split
        · exact .pure _ 1
        · exact ProbOracleComp.isCostBounded_sample_bind fun _ =>
            ProbOracleComp.isCostBounded_query_bind fun _ =>
            ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0
    | clientFinalize psid _ =>
      dsimp only [actChalBindHideHandler]
      rcases st.pendingSpends[psid]? with _ | _ | _ <;>
        first | exact .pure _ 1 | (dsimp only; split <;> exact .pure _ 1)
  have hsim := ProbOracleComp.simulateState_isQueryBounded
    (actChalBindHideHandler cfg ⟨dummyNfSec, dummyCtx, 0⟩ kp.1 kp.2) hh
    (hQ kp.1 (match mode with | .pub => some kp.1 | .priv => none)) ⟨[], [], [], [], []⟩
  rw [Nat.one_mul] at hsim
  exact hsim.bind_pure

/-- Single-slot `TwoStage` commitment-hiding reduction for `ACT.chalBindExperiment`. -/
@[expose] def actChalBindHideDist
    [DecidableEq C.Context] [DecidableEq C.Challenge] [DecidableEq C.Nullifier]
    [DecidableEq C.Com]
    (cfg : ActConfig C) (mode : ACT.VerifiabilityMode)
    (dummyNfSec : C.NfSecret) (dummyCtx : C.Context) (Q : ℕ)
    (A : ACT.ChalBindAdversary (actTypes C)) :
    TwoStage Unit (MessagePair (ActComMsg C.NfSecret C.Context)) C.Com Bool
      (MultiCommitCont C.Com) :=
  slotHidingReduction cfg.mint.com.toCommitmentScheme ⟨dummyNfSec, dummyCtx, 0⟩ Q
    (fun _ => actChalBindHideProg cfg mode dummyNfSec dummyCtx A)

/-- Handler for `actChalBindSimExtAdv` (runs `G₂` forwarding `clientSpend` simulations to the
external `spendSys.simProve` oracle). -/
@[expose] def actChalBindSimExtHandler (cfg : ActConfig C)
    (dummyMsg : ActComMsg C.NfSecret C.Context) (pk : C.PK) (sk : C.SK)
    (q : ACT.ChalBindQuery (actTypes C)) :
    StateT (ActChalBindSimState C)
      (ProbOracleComp (fun _ : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com =>
        C.SpendProof))
      (ACT.chalBindReply (actTypes C) q) := fun st =>
  match q with
  | .issue req c₀ ctxIss =>
    if !(decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit) && actValidInitCredit cfg c₀ &&
        cfg.mint.issueProof.verify ⟨ctxIss, c₀, req.c⟩ req.proof) then pure (none, st)
    else do
      let σ ← ProbOracleComp.sample
        (cfg.mint.sig.sign sk (cfg.mint.tag req.c (actIssueAttr cfg.proofFreeIssue c₀ ctxIss)))
      return (some ⟨c₀, σ⟩, st)
  | .spend req ctxIss chal =>
    if decide (req.debit ≤ cfg.maxCredit) &&
        cfg.spendSys.verify ⟨pk, ctxIss, chal, req.nf, req.debit, req.cNext⟩ req.proof then
      pure (some ⟨req.nf, req.debit, st.pendingRef.length⟩,
        { st with pendingRef := st.pendingRef ++ [some ⟨req.cNext, ctxIss⟩] })
    else pure (none, st)
  | .refund rid amount =>
    match st.pendingRef[rid]? with
    | some (some refSt) =>
      let st' := { st with pendingRef := st.pendingRef.set rid none }
      if !decide (amount ≤ cfg.maxCredit) then pure (none, st')
      else do
        let σ ← ProbOracleComp.sample
          (cfg.mint.sig.sign sk (cfg.mint.tag refSt.cNext ⟨false, amount, refSt.ctxIss⟩))
        return (some ⟨amount, σ⟩, st')
    | _ => pure (none, st)
  | .clientIssue c₀ ctxIss =>
    if !(decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit) && actValidInitCredit cfg c₀) then pure (none, st)
    else do
      let r ← ProbOracleComp.sample cfg.mint.com.openSample
      let c := cfg.mint.com.eval dummyMsg r
      let pf ← ProbOracleComp.sample (cfg.mint.issueProof.simProve ⟨ctxIss, c₀, c⟩)
      if !cfg.mint.issueProof.verify ⟨ctxIss, c₀, c⟩ pf then return (none, st)
      let attr := actIssueAttr cfg.proofFreeIssue c₀ ctxIss
      let σ ← ProbOracleComp.sample (cfg.mint.sig.sign sk (cfg.mint.tag c attr))
      if !cfg.mint.sig.verify pk (cfg.mint.tag c attr) σ then return (none, st)
      let tInit := if cfg.proofFreeIssue then 0 else c₀
      let xInit := if cfg.proofFreeIssue then c₀ else 0
      let tid := st.tokens.length
      return (some ⟨tid, ⟨c, pf⟩, ⟨c₀, σ⟩⟩,
        { st with tokens := st.tokens ++ [some ⟨0, ctxIss, dummyMsg.nfSec, tInit, xInit,
            cfg.proofFreeIssue, c, σ⟩] })
  | .clientSpend tid chal debit =>
    match st.tokens[tid]? with
    | some (some ht) =>
      if !decide (debit ≤ cfg.maxCredit ∧ debit ≤ ht.t + ht.x ∧
          ht.t + ht.x - debit ≤ cfg.maxCredit) then pure (none, st)
      else do
        let nfSec ← ProbOracleComp.sample cfg.nfSecretGen
        let rNext ← ProbOracleComp.sample cfg.mint.com.openSample
        let tNext := ht.t + ht.x - debit
        let cNext := cfg.mint.com.eval dummyMsg rNext
        let nf := cfg.deriveNf nfSec
        let stmt : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com :=
          ⟨pk, ht.ctxIss, chal, nf, debit, cNext⟩
        let pf ← ProbOracleComp.query stmt
        let psid := st.pendingSpends.length
        return (some (psid, ⟨nf, debit, cNext, pf⟩),
          { st with
            tokens := st.tokens.set tid none
            pendingSpends := st.pendingSpends ++
              [some ⟨0, ht.ctxIss, dummyMsg.nfSec, tNext, cNext⟩]
            honestNullifiers := nf :: st.honestNullifiers
            logged := ⟨nf, ht.ctxIss, chal, debit⟩ :: st.logged })
    | _ => pure (none, st)
  | .clientFinalize psid resp =>
    match st.pendingSpends[psid]? with
    | some (some hps) =>
      if decide (resp.refund ≤ cfg.maxCredit) &&
          cfg.mint.sig.verify pk
            (cfg.mint.tag hps.cNext ⟨false, resp.refund, hps.ctxIss⟩) resp.sig then
        let tid := st.tokens.length
        pure (some tid,
          { st with
            pendingSpends := st.pendingSpends.set psid none
            tokens := st.tokens ++ [some ⟨0, hps.ctxIss, dummyMsg.nfSec, hps.tNext,
              resp.refund, false, hps.cNext, resp.sig⟩] })
      else pure (none, st)
    | _ => pure (none, st)

/-- Extractor-independent fresh-statement Sim-Ext adversary for `ACT.chalBindExperiment`. -/
@[expose] def actChalBindSimExtAdv
    [DecidableEq C.Context] [DecidableEq C.Challenge] [DecidableEq C.Nullifier]
    (cfg : ActConfig C) (mode : ACT.VerifiabilityMode)
    (dummyNfSec : C.NfSecret) (dummyCtx : C.Context)
    (A : ACT.ChalBindAdversary (actTypes C)) :
    ProbOracleComp
      (fun _ : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com => C.SpendProof)
      (Option (ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com × C.SpendProof)) := do
  let (pk, sk) ← ProbOracleComp.sample cfg.mint.sig.keyGen
  let vk? : Option C.PK := match mode with | .pub => some pk | .priv => none
  let (out, st) ←
    (simulateState (actChalBindSimExtHandler cfg ⟨dummyNfSec, dummyCtx, 0⟩ pk sk) (A pk vk?)).run
      ⟨[], [], [], [], []⟩
  let stmt : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com :=
    ⟨pk, out.ctxIss, out.chal, out.req.nf, out.req.debit, out.req.cNext⟩
  if decide (out.req.debit ≤ cfg.maxCredit) &&
      decide (out.req.nf ∈ st.honestNullifiers ∧
        (⟨out.req.nf, out.ctxIss, out.chal, out.req.debit⟩ : ACT.ChalBindEntry (actTypes C)) ∉
          st.logged) then
    return some (stmt, out.req.proof)
  else return none

/-- `actChalBindSimExtAdv` makes at most `Q` simulation queries to `spendSys.simProve`. -/
theorem actChalBindSimExtAdv_queryBound
    [DecidableEq C.Context] [DecidableEq C.Challenge] [DecidableEq C.Nullifier]
    (cfg : ActConfig C) (mode : ACT.VerifiabilityMode)
    (dummyNfSec : C.NfSecret) (dummyCtx : C.Context)
    (A : ACT.ChalBindAdversary (actTypes C)) {Q : ℕ}
    (hQ : ∀ pk vk?, (A pk vk?).IsQueryBounded Q) :
    (actChalBindSimExtAdv cfg mode dummyNfSec dummyCtx A).IsQueryBounded Q := by
  dsimp only [actChalBindSimExtAdv]
  refine ProbOracleComp.isCostBounded_sample_bind fun kp => ?_
  have hh (q : ACT.ChalBindQuery (actTypes C)) (st : ActChalBindSimState C) :
      (actChalBindSimExtHandler cfg ⟨dummyNfSec, dummyCtx, 0⟩ kp.1 kp.2 q st).IsQueryBounded 1 := by
    cases q with
    | issue _ _ _ => dsimp only [actChalBindSimExtHandler]; exact isQB_ite_sample _ _ _ _
    | spend _ _ _ => dsimp only [actChalBindSimExtHandler]; split <;> exact .pure _ 1
    | refund rid _ =>
      dsimp only [actChalBindSimExtHandler]
      rcases st.pendingRef[rid]? with _ | _ | _ <;>
        first | exact .pure _ 1 | exact isQB_ite_sample _ _ _ _
    | clientIssue _ _ =>
      dsimp only [actChalBindSimExtHandler]
      split
      · exact .pure _ 1
      · refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
          ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
        split
        · exact .pure _ 1
        · refine ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
          split <;> exact .pure _ 1
    | clientSpend tid _ _ =>
      dsimp only [actChalBindSimExtHandler]
      rcases st.tokens[tid]? with _ | _ | _
      · exact .pure _ 1
      · exact .pure _ 1
      · dsimp only
        split
        · exact .pure _ 1
        · exact ProbOracleComp.isCostBounded_sample_bind fun _ =>
            ProbOracleComp.isCostBounded_sample_bind fun _ =>
            ProbOracleComp.isCostBounded_query_bind fun _ => .pure _ 0
    | clientFinalize psid _ =>
      dsimp only [actChalBindSimExtHandler]
      rcases st.pendingSpends[psid]? with _ | _ | _ <;>
        first | exact .pure _ 1 | (dsimp only; split <;> exact .pure _ 1)
  have hsim := ProbOracleComp.simulateState_isQueryBounded
    (actChalBindSimExtHandler cfg ⟨dummyNfSec, dummyCtx, 0⟩ kp.1 kp.2) hh
    (hQ kp.1 (match mode with | .pub => some kp.1 | .priv => none)) ⟨[], [], [], [], []⟩
  rw [Nat.one_mul] at hsim
  refine hsim.bind_zero_right fun _ => ?_
  split <;> exact .pure _ 0


/-! ### Shared ZK, hiding, and lazy-nullifier game-hop couplings -/

private lemma lt_length_of_getElem?_eq_some {α : Type*} {l : List α} {i : ℕ} {a : α}
    (h : l[i]? = some a) : i < l.length := by
  by_contra hge
  rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h
  cases h

/-- Clearing one slot of an option list to `none` preserves membership of every remaining
`some a` entry in the original list. -/
theorem mem_of_mem_set_none {α : Type} {l : List (Option α)} {i : ℕ} {a : α}
    (h : some a ∈ l.set i none) : some a ∈ l := by
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp h
  rw [List.length_set] at hk
  rcases eq_or_ne k i with rfl | hne
  · rw [List.getElem_set_self hk] at hget; cases hget
  · rw [List.getElem_set_ne (Ne.symm hne)] at hget
    exact hget ▸ List.getElem_mem hk

private structure ActZKInv (cfg : ActConfig C) (pk : C.PK) (st : ActChalBindSimState C)
    (zk : List (ActComMsg C.NfSecret C.Context × C.Opening)) : Prop where
  tokens_ok : ∀ ht, some ht ∈ st.tokens →
    ∃ r, zk[ht.cid]? = some (⟨ht.nfSec, ht.ctxIss, ht.t⟩, r) ∧
      ht.t ≤ cfg.maxCredit ∧ ht.x ≤ cfg.maxCredit ∧
      (if cfg.proofFreeIssue then ht.isInit = true → ht.t = 0 else ht.isInit = false) ∧
      cfg.mint.com.eval ⟨ht.nfSec, ht.ctxIss, ht.t⟩ r = ht.c ∧
      cfg.mint.sig.verify pk (cfg.mint.tag ht.c ⟨ht.isInit, ht.x, ht.ctxIss⟩) ht.s = true
  pending_ok : ∀ hps, some hps ∈ st.pendingSpends →
    ∃ r, zk[hps.cidNext]? = some (⟨hps.nfSecNext, hps.ctxIss, hps.tNext⟩, r) ∧
      hps.tNext ≤ cfg.maxCredit ∧
      cfg.mint.com.eval ⟨hps.nfSecNext, hps.ctxIss, hps.tNext⟩ r = hps.cNext

private noncomputable def actZKJointOracle (cfg : ActConfig C) (useSim : Bool) (pk : C.PK)
    (sk : C.SK) (q : ACT.ChalBindQuery (actTypes C))
    (st : ActChalBindSimState C × List (ActComMsg C.NfSecret C.Context × C.Opening)) :
    PMF (ACT.chalBindReply (actTypes C) q ×
      (ActChalBindSimState C × List (ActComMsg C.NfSecret C.Context × C.Opening))) :=
  (ProbComp.eval (((actChalBindZKHandler cfg pk sk q st.1).runState
    (secretOpeningZKOracle cfg.mint.com (actCombinedSys cfg) actMkWit useSim)).run st.2)).map
    fun ⟨⟨r, s'⟩, t'⟩ => (r, s', t')

private lemma actZKJoint_pure (cfg : ActConfig C) (useSim : Bool) {α : Type}
    (x : α × ActChalBindSimState C) (zk : List (ActComMsg C.NfSecret C.Context × C.Opening)) :
    (ProbComp.eval (((pure x : ProbOracleComp (ActZKSpec C) _).runState
        (secretOpeningZKOracle cfg.mint.com (actCombinedSys cfg) actMkWit useSim)).run zk)).map
        (fun ⟨⟨a, s'⟩, t'⟩ => (a, s', t')) =
      PMF.pure (x.1, x.2, zk) := by
  simp only [ProbOracleComp.runState_pure, StateT.run_pure, pmf_norm]

private lemma actZKJoint_sample (cfg : ActConfig C) (useSim : Bool) {α β : Type}
    (p : ProbComp β) (f : β → α × ActChalBindSimState C)
    (zk : List (ActComMsg C.NfSecret C.Context × C.Opening)) :
    (ProbComp.eval (((ProbOracleComp.sample p >>= fun b =>
          (pure (f b) : ProbOracleComp (ActZKSpec C) _)).runState
        (secretOpeningZKOracle cfg.mint.com (actCombinedSys cfg) actMkWit useSim)).run zk)).map
        (fun ⟨⟨a, s'⟩, t'⟩ => (a, s', t')) =
      p.eval.map fun b => ((f b).1, (f b).2, zk) := by
  simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
    ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_lift, StateT.run_pure, PMF.map,
    pmf_norm]

private lemma actZKJoint_clientIssue (cfg : ActConfig C) (useSim : Bool) (pk : C.PK) (sk : C.SK)
    (c₀ : ℕ) (ctxIss : C.Context) (st : ActChalBindSimState C)
    (zk : List (ActComMsg C.NfSecret C.Context × C.Opening))
    (hguard : (decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit) && actValidInitCredit cfg c₀) = true) :
    actZKJointOracle cfg useSim pk sk (.clientIssue c₀ ctxIss) (st, zk) =
      cfg.nfSecretGen.eval.bind fun nfSec => cfg.mint.com.openSample.eval.bind fun r =>
        let tInit := if cfg.proofFreeIssue then 0 else c₀
        let c := cfg.mint.com.eval ⟨nfSec, ctxIss, tInit⟩ r
        let zk' := zk ++ [(⟨nfSec, ctxIss, tInit⟩, r)]
        (if useSim then cfg.mint.issueProof.simProve ⟨ctxIss, c₀, c⟩
          else cfg.mint.issueProof.prove ⟨ctxIss, c₀, c⟩ ⟨nfSec, r⟩).eval.bind fun pf =>
          if !cfg.mint.issueProof.verify ⟨ctxIss, c₀, c⟩ pf then PMF.pure (none, (st, zk'))
          else (cfg.mint.sig.sign sk
              (cfg.mint.tag c (actIssueAttr cfg.proofFreeIssue c₀ ctxIss))).eval.bind fun σ =>
            if !cfg.mint.sig.verify pk
                (cfg.mint.tag c (actIssueAttr cfg.proofFreeIssue c₀ ctxIss)) σ then
              PMF.pure (none, (st, zk'))
            else
              let xInit := if cfg.proofFreeIssue then c₀ else 0
              let tok : ActSimToken C :=
                ⟨zk.length, ctxIss, nfSec, tInit, xInit, cfg.proofFreeIssue, c, σ⟩
              PMF.pure (some ⟨st.tokens.length, ⟨c, pf⟩, ⟨c₀, σ⟩⟩,
                ({ st with tokens := st.tokens ++ [some tok] }, zk')) := by
  have hc₀_le : c₀ ≤ cfg.maxCredit := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
    exact hguard.1.2
  have hrel (nfSec : C.NfSecret) (r : C.Opening) :
      (actCombinedSys cfg).rel
        (.inl ⟨ctxIss, c₀,
          cfg.mint.com.eval ⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩ r⟩)
        (.inl ⟨nfSec, r⟩) := by
    simp only [actCombinedSys, PresentationSystem.sum, cfg.issueRel_iff]
    cases cfg.proofFreeIssue
    · exact ⟨hc₀_le, rfl⟩
    · trivial
  dsimp only [actZKJointOracle, actChalBindZKHandler]
  rw [hguard]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runState_bind,
    ProbOracleComp.runState_sample, ProbOracleComp.runState_query, StateT.run_bind,
    StateT.run_lift]
  simp only [StateT.run, secretOpeningZKOracle, PMF.map, pmf_norm]
  refine congrArg _ (funext fun nfSec => congrArg _ (funext fun r => ?_))
  have hget : (zk ++ [(⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩, r)])[zk.length]? =
      some (⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩, r) := by
    rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
  simp only [List.mapM_cons, List.mapM_nil, hget, Option.bind_some, Option.pure_def,
    Option.bind_eq_bind, actMkWit, hrel nfSec r, ↓reduceIte]
  cases useSim <;> simp only [actCombinedSys, PresentationSystem.sum, Bool.false_eq_true,
    ↓reduceIte, pmf_norm] <;>
    refine congrArg _ (funext fun pf => ?_) <;>
    (cases cfg.mint.issueProof.verify
        ⟨ctxIss, c₀, cfg.mint.com.eval ⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩ r⟩ pf
     · simp only [Bool.not_false, ↓reduceIte, runState_freePure, eval_freePure, StateT.pure,
         Pure.pure, pmf_norm]
     · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, runState_freeBind,
         ProbOracleComp.runState_sample, StateT.bind, StateT.lift, Bind.bind,
         ProbComp.eval_freeMBind, pmf_norm]
       refine congrArg _ (funext fun σ => ?_)
       cases cfg.mint.sig.verify pk
           (cfg.mint.tag (cfg.mint.com.eval ⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩ r)
             (actIssueAttr cfg.proofFreeIssue c₀ ctxIss)) σ <;>
         simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
           runState_freePure, eval_freePure, StateT.pure, Pure.pure, pmf_norm])

private lemma actZKJoint_clientSpend (cfg : ActConfig C) (useSim : Bool) (pk : C.PK) (sk : C.SK)
    (tid : ℕ) (chal : C.Challenge) (debit : ℕ) (st : ActChalBindSimState C)
    (zk : List (ActComMsg C.NfSecret C.Context × C.Opening)) (ht : ActSimToken C)
    (hget : st.tokens[tid]? = some (some ht)) (hinv : ActZKInv cfg pk st zk)
    (hguard : decide (debit ≤ cfg.maxCredit ∧ debit ≤ ht.t + ht.x ∧
      ht.t + ht.x - debit ≤ cfg.maxCredit) = true) :
    ∃ rOld, zk[ht.cid]? = some (⟨ht.nfSec, ht.ctxIss, ht.t⟩, rOld) ∧
      actZKJointOracle cfg useSim pk sk (.clientSpend tid chal debit) (st, zk) =
        cfg.nfSecretGen.eval.bind fun nfSecNext => cfg.mint.com.openSample.eval.bind fun rNext =>
          let tNext := ht.t + ht.x - debit
          let cNext := cfg.mint.com.eval ⟨nfSecNext, ht.ctxIss, tNext⟩ rNext
          let nf := cfg.deriveNf ht.nfSec
          let stmt : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com :=
            ⟨pk, ht.ctxIss, chal, nf, debit, cNext⟩
          let wit : ActSpendWit C.NfSecret C.Opening C.Com C.Sig :=
            ⟨ht.nfSec, ht.t, rOld, ht.x, ht.isInit, ht.c, ht.s, nfSecNext, tNext, rNext⟩
          (if useSim then cfg.spendSys.simProve stmt else cfg.spendSys.prove stmt wit).eval.bind
            fun pf =>
              PMF.pure (some (st.pendingSpends.length, ⟨nf, debit, cNext, pf⟩),
                ({ st with
                    tokens := st.tokens.set tid none
                    pendingSpends := st.pendingSpends ++
                      [some ⟨zk.length, ht.ctxIss, nfSecNext, tNext, cNext⟩]
                    honestNullifiers := nf :: st.honestNullifiers
                    logged := ⟨nf, ht.ctxIss, chal, debit⟩ :: st.logged },
                  zk ++ [(⟨nfSecNext, ht.ctxIss, tNext⟩, rNext)])) := by
  obtain ⟨rOld, hzkOld, ht_le, hx_le, hinit, hcom, hsig⟩ :=
    hinv.tokens_ok ht (List.mem_of_getElem? hget)
  have hlt : ht.cid < zk.length := lt_length_of_getElem?_eq_some hzkOld
  obtain ⟨hd_le, hd_bal, htNext_le⟩ := of_decide_eq_true hguard
  refine ⟨rOld, hzkOld, ?_⟩
  dsimp only [actZKJointOracle, actChalBindZKHandler]
  simp only [hget, hguard, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, ProbOracleComp.runState_query,
    StateT.run_bind, StateT.run_lift]
  simp only [StateT.run, secretOpeningZKOracle, PMF.map, pmf_norm]
  refine congrArg _ (funext fun nfSecNext => congrArg _ (funext fun rNext => ?_))
  have h1 : (zk ++ [(⟨nfSecNext, ht.ctxIss, ht.t + ht.x - debit⟩, rNext)])[ht.cid]? =
      some (⟨ht.nfSec, ht.ctxIss, ht.t⟩, rOld) := by
    rw [List.getElem?_append_left hlt, hzkOld]
  have h2 : (zk ++ [(⟨nfSecNext, ht.ctxIss, ht.t + ht.x - debit⟩, rNext)])[zk.length]? =
      some (⟨nfSecNext, ht.ctxIss, ht.t + ht.x - debit⟩, rNext) := by
    rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
  have hrel : (actCombinedSys cfg).rel
      (.inr ⟨pk, ht.ctxIss, chal, cfg.deriveNf ht.nfSec, debit,
        cfg.mint.com.eval ⟨nfSecNext, ht.ctxIss, ht.t + ht.x - debit⟩ rNext⟩)
      (.inr ⟨ht.nfSec, ht.t, rOld, ht.x, ht.isInit, ht.c, ht.s, nfSecNext,
        ht.t + ht.x - debit, rNext⟩) := by
    simp only [actCombinedSys, PresentationSystem.sum, cfg.spendRel_iff]
    exact ⟨ht_le, hx_le, htNext_le, hd_le, by dsimp only; omega, hinit, rfl, hcom, hsig, rfl⟩
  simp only [List.mapM_cons, List.mapM_nil, h1, h2, Option.bind_some, Option.pure_def,
    Option.bind_eq_bind, actMkWit, hrel, ↓reduceIte]
  cases useSim <;> simp only [actCombinedSys, PresentationSystem.sum, Bool.false_eq_true,
    ↓reduceIte, runState_freePure, eval_freePure, StateT.pure, Pure.pure, pmf_norm]

private lemma actZKInv_extend_zk {cfg : ActConfig C} {pk : C.PK} {st : ActChalBindSimState C}
    {zk : List (ActComMsg C.NfSecret C.Context × C.Opening)}
    (hinv : ActZKInv cfg pk st zk) (e : ActComMsg C.NfSecret C.Context × C.Opening) :
    ActZKInv cfg pk st (zk ++ [e]) := by
  have hget {i : ℕ} {v : ActComMsg C.NfSecret C.Context × C.Opening} (h : zk[i]? = some v) :
      (zk ++ [e])[i]? = some v := by
    rw [List.getElem?_append_left (lt_length_of_getElem?_eq_some h), h]
  refine ⟨fun ht hmem => ?_, fun hps hmem => ?_⟩
  · obtain ⟨r, hz, h1, h2, h3, h4, h5⟩ := hinv.tokens_ok ht hmem
    exact ⟨r, hget hz, h1, h2, h3, h4, h5⟩
  · obtain ⟨r, hz, h1, h2⟩ := hinv.pending_ok hps hmem
    exact ⟨r, hget hz, h1, h2⟩

private lemma actZKInv_step_clientIssue (cfg : ActConfig C) (useSim : Bool) (pk : C.PK) (sk : C.SK)
    (c₀ : ℕ) (ctxIss : C.Context) (st : ActChalBindSimState C)
    (zk : List (ActComMsg C.NfSecret C.Context × C.Opening)) (hinv : ActZKInv cfg pk st zk)
    (a : ACT.chalBindReply (actTypes C) (.clientIssue c₀ ctxIss))
    (st' : ActChalBindSimState C × List (ActComMsg C.NfSecret C.Context × C.Opening))
    (hstep : (a, st') ∈
      (actZKJointOracle cfg useSim pk sk (.clientIssue c₀ ctxIss) (st, zk)).support) :
    ActZKInv cfg pk st'.1 st'.2 := by
  cases hg : decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit) && actValidInitCredit cfg c₀
  · simp only [actZKJointOracle, actChalBindZKHandler, hg, Bool.not_false, ↓reduceIte,
      actZKJoint_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hstep
    exact hstep.2 ▸ hinv
  · rw [actZKJoint_clientIssue cfg useSim pk sk c₀ ctxIss st zk hg] at hstep
    have hc₀_le : c₀ ≤ cfg.maxCredit := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hg; exact hg.1.2
    simp only [PMF.mem_support_bind_iff] at hstep
    obtain ⟨nfSec, _, r, _, pf, _, hstep⟩ := hstep
    have hext := actZKInv_extend_zk hinv (⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩, r)
    cases hv : cfg.mint.issueProof.verify
        ⟨ctxIss, c₀, cfg.mint.com.eval ⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩ r⟩ pf
    · simp only [hv, Bool.not_false, ↓reduceIte, PMF.mem_support_pure_iff] at hstep
      exact (Prod.mk.inj hstep).2 ▸ hext
    · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        PMF.mem_support_bind_iff] at hstep
      obtain ⟨σ, _, hstep⟩ := hstep
      cases hsig : cfg.mint.sig.verify pk
          (cfg.mint.tag
            (cfg.mint.com.eval ⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩ r)
            (actIssueAttr cfg.proofFreeIssue c₀ ctxIss)) σ
      · simp only [hsig, Bool.not_false, ↓reduceIte, PMF.mem_support_pure_iff] at hstep
        exact (Prod.mk.inj hstep).2 ▸ hext
      · simp only [hsig, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          PMF.mem_support_pure_iff] at hstep
        obtain ⟨_, rfl⟩ := Prod.mk.inj hstep
        refine ⟨fun ht hmem => (List.mem_append.mp hmem).elim (hext.tokens_ok ht) fun hm => ?_,
          hext.pending_ok⟩
        rw [List.mem_singleton, Option.some.injEq] at hm
        subst hm
        refine ⟨r, by rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero],
          ?_, ?_, ?_, rfl, ?_⟩ <;> cases hpf : cfg.proofFreeIssue <;>
          simp only [hpf, actIssueAttr, Bool.false_eq_true, ↓reduceIte, Nat.zero_le, hc₀_le,
            true_implies] at hsig ⊢ <;> exact hsig

private lemma actZKInv_step_clientSpend (cfg : ActConfig C) (useSim : Bool) (pk : C.PK) (sk : C.SK)
    (tid : ℕ) (chal : C.Challenge) (debit : ℕ) (st : ActChalBindSimState C)
    (zk : List (ActComMsg C.NfSecret C.Context × C.Opening)) (hinv : ActZKInv cfg pk st zk)
    (a : ACT.chalBindReply (actTypes C) (.clientSpend tid chal debit))
    (st' : ActChalBindSimState C × List (ActComMsg C.NfSecret C.Context × C.Opening))
    (hstep : (a, st') ∈
      (actZKJointOracle cfg useSim pk sk (.clientSpend tid chal debit) (st, zk)).support) :
    ActZKInv cfg pk st'.1 st'.2 := by
  cases hget : st.tokens[tid]? with
  | none =>
    simp only [actZKJointOracle, actChalBindZKHandler, hget, actZKJoint_pure,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at hstep
    exact hstep.2 ▸ hinv
  | some slot =>
    cases slot with
    | none =>
      simp only [actZKJointOracle, actChalBindZKHandler, hget, actZKJoint_pure,
        PMF.mem_support_pure_iff, Prod.mk.injEq] at hstep
      exact hstep.2 ▸ hinv
    | some ht =>
      cases hg : decide (debit ≤ cfg.maxCredit ∧ debit ≤ ht.t + ht.x ∧
          ht.t + ht.x - debit ≤ cfg.maxCredit)
      · simp only [actZKJointOracle, actChalBindZKHandler, hget, hg, Bool.not_false, ↓reduceIte,
          actZKJoint_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hstep
        exact hstep.2 ▸ hinv
      · obtain ⟨_, _, hEq⟩ := actZKJoint_clientSpend cfg useSim pk sk tid chal debit st zk ht
          hget hinv hg
        rw [hEq] at hstep
        supp_cases hstep with ⟨nfSecNext, _, rNext, _, pf, _, _, rfl⟩
        have hext := actZKInv_extend_zk hinv (⟨nfSecNext, ht.ctxIss, ht.t + ht.x - debit⟩, rNext)
        refine ⟨fun tok hmem => hext.tokens_ok tok (mem_of_mem_set_none hmem),
          fun hps hmem => (List.mem_append.mp hmem).elim (hext.pending_ok hps) fun hm => ?_⟩
        rw [List.mem_singleton, Option.some.injEq] at hm
        subst hm
        exact ⟨rNext,
          by rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero],
          (of_decide_eq_true hg).2.2, rfl⟩

private lemma actZKInv_step (cfg : ActConfig C) (useSim : Bool) (pk : C.PK) (sk : C.SK)
    (q : ACT.ChalBindQuery (actTypes C))
    (st : ActChalBindSimState C × List (ActComMsg C.NfSecret C.Context × C.Opening))
    (hinv : ActZKInv cfg pk st.1 st.2) (a : ACT.chalBindReply (actTypes C) q)
    (st' : ActChalBindSimState C × List (ActComMsg C.NfSecret C.Context × C.Opening))
    (hstep : (a, st') ∈ (actZKJointOracle cfg useSim pk sk q st).support) :
    ActZKInv cfg pk st'.1 st'.2 := by
  rcases st with ⟨s, zk⟩
  cases q with
  | clientIssue c₀ ctxIss =>
    exact actZKInv_step_clientIssue cfg useSim pk sk c₀ ctxIss s zk hinv a st' hstep
  | clientSpend tid chal debit =>
    exact actZKInv_step_clientSpend cfg useSim pk sk tid chal debit s zk hinv a st' hstep
  | issue _ _ _ =>
    dsimp only [actZKJointOracle, actChalBindZKHandler] at hstep
    split at hstep
    · rw [actZKJoint_pure, PMF.mem_support_pure_iff] at hstep
      exact (Prod.mk.inj hstep).2 ▸ hinv
    · rw [actZKJoint_sample, PMF.mem_support_map_iff] at hstep
      obtain ⟨_, _, hEq⟩ := hstep
      exact (Prod.mk.inj hEq).2 ▸ hinv
  | spend _ _ _ =>
    dsimp only [actZKJointOracle, actChalBindZKHandler] at hstep
    split at hstep
    · rw [actZKJoint_pure, PMF.mem_support_pure_iff] at hstep
      obtain ⟨_, rfl⟩ := Prod.mk.inj hstep
      exact ⟨hinv.tokens_ok, hinv.pending_ok⟩
    · rw [actZKJoint_pure, PMF.mem_support_pure_iff] at hstep
      exact (Prod.mk.inj hstep).2 ▸ hinv
  | refund rid _ =>
    dsimp only [actZKJointOracle, actChalBindZKHandler] at hstep
    split at hstep
    · split at hstep
      · rw [actZKJoint_pure, PMF.mem_support_pure_iff] at hstep
        obtain ⟨_, rfl⟩ := Prod.mk.inj hstep
        exact ⟨hinv.tokens_ok, hinv.pending_ok⟩
      · rw [actZKJoint_sample, PMF.mem_support_map_iff] at hstep
        obtain ⟨_, _, hEq⟩ := hstep
        obtain ⟨_, rfl⟩ := Prod.mk.inj hEq
        exact ⟨hinv.tokens_ok, hinv.pending_ok⟩
    · rw [actZKJoint_pure, PMF.mem_support_pure_iff] at hstep
      exact (Prod.mk.inj hstep).2 ▸ hinv
  | clientFinalize psid resp =>
    dsimp only [actZKJointOracle, actChalBindZKHandler] at hstep
    split at hstep
    · rename_i hps hget
      split at hstep
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        rw [actZKJoint_pure, PMF.mem_support_pure_iff] at hstep
        obtain ⟨_, rfl⟩ := Prod.mk.inj hstep
        obtain ⟨r, hz, ht_le, hcom⟩ := hinv.pending_ok hps (List.mem_of_getElem? hget)
        refine ⟨fun tok hmem => (List.mem_append.mp hmem).elim (hinv.tokens_ok tok) fun hm => ?_,
          fun p hp => hinv.pending_ok p (mem_of_mem_set_none hp)⟩
        rw [List.mem_singleton, Option.some.injEq] at hm
        subst hm
        exact ⟨r, hz, ht_le, hc.1, by cases cfg.proofFreeIssue <;> simp, hcom, hc.2⟩
      · rw [actZKJoint_pure, PMF.mem_support_pure_iff] at hstep
        exact (Prod.mk.inj hstep).2 ▸ hinv
    · rw [actZKJoint_pure, PMF.mem_support_pure_iff] at hstep
      exact (Prod.mk.inj hstep).2 ▸ hinv

private def zkToChalBindState
    (st : ActChalBindSimState C × List (ActComMsg C.NfSecret C.Context × C.Opening)) :
    ACT.ChalBindState (actTypes C) where
  pendingRef := st.1.pendingRef
  tokens := st.1.tokens.map fun o => o.bind fun ht =>
    (st.2[ht.cid]?).map fun entry => ⟨ht.ctxIss, ⟨ht.nfSec, ht.t, entry.2, ht.x, ht.isInit,
      ht.c, ht.s⟩⟩
  pendingSpends := st.1.pendingSpends.map fun o => o.bind fun hps =>
    (st.2[hps.cidNext]?).map fun entry => ⟨hps.ctxIss, ⟨hps.nfSecNext, hps.tNext, entry.2,
      hps.ctxIss, hps.cNext⟩⟩
  honestNullifiers := st.1.honestNullifiers
  logged := st.1.logged

private lemma zkToChalBindState_extend {cfg : ActConfig C} {pk : C.PK} {s : ActChalBindSimState C}
    {zk : List (ActComMsg C.NfSecret C.Context × C.Opening)} (hinv : ActZKInv cfg pk s zk)
    (e : ActComMsg C.NfSecret C.Context × C.Opening) :
    zkToChalBindState (s, zk ++ [e]) = zkToChalBindState (s, zk) := by
  simp only [zkToChalBindState, ACT.ChalBindState.mk.injEq, true_and, and_true]
  refine ⟨List.map_congr_left fun o ho => ?_, List.map_congr_left fun o ho => ?_⟩
  · cases o with
    | none => rfl
    | some ht =>
      obtain ⟨_, hz, _⟩ := hinv.tokens_ok ht ho
      simp only [Option.bind_some, List.getElem?_append_left (lt_length_of_getElem?_eq_some hz)]
  · cases o with
    | none => rfl
    | some hps =>
      obtain ⟨_, hz, _⟩ := hinv.pending_ok hps ho
      simp only [Option.bind_some, List.getElem?_append_left (lt_length_of_getElem?_eq_some hz)]

private lemma zkToChalBind_step_clientSpend [DecidableEq C.Context] [DecidableEq C.Com]
    (cfg : ActConfig C) (hSpend : cfg.spendSys.Complete) (pk : C.PK) (sk : C.SK)
    (tid : ℕ) (chal : C.Challenge) (debit : ℕ) (s : ActChalBindSimState C)
    (zk : List (ActComMsg C.NfSecret C.Context × C.Opening)) (hinv : ActZKInv cfg pk s zk) :
    (actZKJointOracle cfg false pk sk (.clientSpend tid chal debit) (s, zk)).map
        (fun x => (x.1, zkToChalBindState x.2)) =
      ProbComp.eval (ACT.chalBindOracle (commitProveACT cfg) ⟨pk, pk, sk⟩
        (.clientSpend tid chal debit) (zkToChalBindState (s, zk))) := by
  change _ = ProbComp.eval ((ACT.chalBindOracle (commitProveACT cfg) ⟨pk, pk, sk⟩
    (.clientSpend tid chal debit)).run (zkToChalBindState (s, zk)))
  rcases hget : s.tokens[tid]? with _ | _ | ht
  · simp only [actZKJointOracle, actChalBindZKHandler, hget, actZKJoint_pure, ACT.chalBindOracle,
      stateT_run_get_bind, zkToChalBindState, List.getElem?_map, Option.map_none, StateT.run_pure,
      pmf_norm]
  · simp only [actZKJointOracle, actChalBindZKHandler, hget, actZKJoint_pure, ACT.chalBindOracle,
      stateT_run_get_bind, zkToChalBindState, List.getElem?_map, Option.map_some, Option.bind_none,
      StateT.run_pure, pmf_norm]
  · obtain ⟨rOld, hzkOld, ht_le, hx_le, hinit, hcom, hsig⟩ :=
      hinv.tokens_ok ht (List.mem_of_getElem? hget)
    have hinitB : (if cfg.proofFreeIssue then !ht.isInit || decide (ht.t = 0)
        else !ht.isInit) = true := by
      cases hpf : cfg.proofFreeIssue <;> cases his : ht.isInit <;>
        simp only [hpf, his, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Bool.not_false,
          Bool.not_true, Bool.false_or, Bool.true_or, decide_eq_true_eq, true_implies] at hinit ⊢
      exact hinit
    have hgetCB : (zkToChalBindState (s, zk)).tokens[tid]? =
        some (some ⟨ht.ctxIss, ⟨ht.nfSec, ht.t, rOld, ht.x, ht.isInit, ht.c, ht.s⟩⟩) := by
      simp only [zkToChalBindState, List.getElem?_map, hget, Option.map_some, Option.bind_some,
        hzkOld]
    cases hg : decide (debit ≤ cfg.maxCredit ∧ debit ≤ ht.t + ht.x ∧
        ht.t + ht.x - debit ≤ cfg.maxCredit)
    · have hguardF : (decide (ht.t ≤ cfg.maxCredit ∧ ht.x ≤ cfg.maxCredit ∧
            debit ≤ cfg.maxCredit ∧ debit ≤ ht.t + ht.x ∧
            ht.t + ht.x - debit ≤ cfg.maxCredit) &&
          (if cfg.proofFreeIssue then !ht.isInit || decide (ht.t = 0) else !ht.isInit) &&
          decide (cfg.mint.com.eval ⟨ht.nfSec, ht.ctxIss, ht.t⟩ rOld = ht.c) &&
          cfg.mint.sig.verify pk (cfg.mint.tag ht.c ⟨ht.isInit, ht.x, ht.ctxIss⟩) ht.s) =
          false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at hg ⊢
        exact Or.inl (Or.inl (Or.inl fun ⟨_, _, h1, h2, h3⟩ => hg ⟨h1, h2, h3⟩))
      simp only [actZKJointOracle, actChalBindZKHandler, hget, hg, Bool.not_false, ↓reduceIte,
        actZKJoint_pure, ACT.chalBindOracle, stateT_run_get_bind, hgetCB, stateT_run_lift_bind,
        commitProveACT, hguardF, StateT.run_pure, pmf_norm]
    · obtain ⟨hd_le, hd_bal, htNext_le⟩ := of_decide_eq_true hg
      obtain ⟨rOld', hzkOld', hEq⟩ := actZKJoint_clientSpend cfg false pk sk tid chal debit s zk
        ht hget hinv hg
      rw [hzkOld] at hzkOld'
      obtain rfl : rOld' = rOld := (Prod.mk.inj (Option.some.inj hzkOld')).2.symm
      rw [hEq]
      simp only [ht_le, hx_le, hd_le, hd_bal, htNext_le, hinitB, hcom, hsig, and_self, decide_true,
        Bool.and_true, Bool.false_eq_true, ↓reduceIte, ACT.chalBindOracle, stateT_run_get_bind,
        hgetCB, stateT_run_lift_bind, commitProveACT, Bool.not_true, PMF.map, pmf_norm]
      refine congrArg _ (funext fun nfSecNext => congrArg _ (funext fun rNext => ?_))
      refine Probability.PMF.bind_congr_on_support _ _ _ fun pf hpf => ?_
      have hver : cfg.spendSys.verify ⟨pk, ht.ctxIss, chal, cfg.deriveNf ht.nfSec, debit,
            cfg.mint.com.eval ⟨nfSecNext, ht.ctxIss, ht.t + ht.x - debit⟩ rNext⟩ pf = true :=
        hSpend _ _ ((cfg.spendRel_iff _ _).mpr
          ⟨ht_le, hx_le, htNext_le, hd_le, by dsimp only; omega, hinit, rfl, hcom, hsig, rfl⟩)
          pf hpf
      have hext := zkToChalBindState_extend hinv
        (⟨nfSecNext, ht.ctxIss, ht.t + ht.x - debit⟩, rNext)
      have htokEq := congrArg (fun l => l.set tid none) (congrArg ACT.ChalBindState.tokens hext)
      have hpendEq := congrArg ACT.ChalBindState.pendingSpends hext
      simp only [hver, Bool.and_true, ↓reduceIte, stateT_run_set_bind,
        StateT.run_pure, zkToChalBindState, List.length_map, List.map_set, Option.bind_none,
        List.map_append, List.map_singleton, Option.bind_some, List.getElem?_append_right le_rfl,
        Nat.sub_self, List.getElem?_cons_zero, Option.map_some, pmf_norm] at htokEq hpendEq ⊢
      rw [htokEq, hpendEq]

private lemma zkToChalBind_step_clientIssue [DecidableEq C.Context] [DecidableEq C.Com]
    (cfg : ActConfig C) (pk : C.PK) (sk : C.SK) (c₀ : ℕ) (ctxIss : C.Context)
    (s : ActChalBindSimState C) (zk : List (ActComMsg C.NfSecret C.Context × C.Opening))
    (hinv : ActZKInv cfg pk s zk) :
    (actZKJointOracle cfg false pk sk (.clientIssue c₀ ctxIss) (s, zk)).map
        (fun x => (x.1, zkToChalBindState x.2)) =
      ProbComp.eval (ACT.chalBindOracle (commitProveACT cfg) ⟨pk, pk, sk⟩
        (.clientIssue c₀ ctxIss) (zkToChalBindState (s, zk))) := by
  change _ = ProbComp.eval ((ACT.chalBindOracle (commitProveACT cfg) ⟨pk, pk, sk⟩
    (.clientIssue c₀ ctxIss)).run (zkToChalBindState (s, zk)))
  have hmax : (commitProveACT cfg).maxCredit = cfg.maxCredit := rfl
  cases hg1 : decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit)
  · simp only [actZKJointOracle, actChalBindZKHandler, hg1, Bool.false_and, Bool.not_false,
      ↓reduceIte, actZKJoint_pure, ACT.chalBindOracle, hmax, StateT.run_pure, pmf_norm]
  · cases hg2 : actValidInitCredit cfg c₀
    · simp only [actZKJointOracle, actChalBindZKHandler, hg1, hg2, Bool.and_false, Bool.not_false,
        ↓reduceIte, actZKJoint_pure, ACT.chalBindOracle, Bool.not_true, Bool.false_eq_true,
        stateT_run_lift_bind, commitProveACT, StateT.run_pure, pmf_norm]
    · have hg : (decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit) && actValidInitCredit cfg c₀) = true := by
        simp only [hg1, hg2, Bool.and_true]
      rw [actZKJoint_clientIssue cfg false pk sk c₀ ctxIss s zk hg]
      simp only [Bool.false_eq_true, ↓reduceIte, ACT.chalBindOracle, hg1, Bool.not_true,
        stateT_run_lift_bind, commitProveACT, hg2, PMF.map, pmf_norm]
      refine congrArg _ (funext fun nfSec => congrArg _ (funext fun r =>
        congrArg _ (funext fun pf => ?_)))
      have hext := zkToChalBindState_extend hinv
        (⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩, r)
      cases hv : cfg.mint.issueProof.verify
          ⟨ctxIss, c₀, cfg.mint.com.eval ⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩ r⟩ pf
      · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, pmf_norm, hext]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pmf_norm]
        refine congrArg _ (funext fun σ => ?_)
        cases hs : cfg.mint.sig.verify pk
            (cfg.mint.tag
              (cfg.mint.com.eval ⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩ r)
              (actIssueAttr cfg.proofFreeIssue c₀ ctxIss)) σ
        · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, Bool.and_false,
            StateT.run_pure, pmf_norm, hext]
        · have htokEq := congrArg ACT.ChalBindState.tokens hext
          have hpendEq := congrArg ACT.ChalBindState.pendingSpends hext
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, and_self, decide_true,
            Bool.and_true, stateT_run_get_bind, stateT_run_set_bind, StateT.run_pure,
            zkToChalBindState, List.length_map, List.map_append, List.map_singleton,
            Option.bind_some, List.getElem?_append_right le_rfl, Nat.sub_self,
            List.getElem?_cons_zero, Option.map_some, pmf_norm] at htokEq hpendEq ⊢
          rw [htokEq, hpendEq]

private lemma zkToChalBind_step [DecidableEq C.Context] [DecidableEq C.Com]
    (cfg : ActConfig C) (hSpend : cfg.spendSys.Complete) (pk : C.PK) (sk : C.SK)
    (q : ACT.ChalBindQuery (actTypes C))
    (st : ActChalBindSimState C × List (ActComMsg C.NfSecret C.Context × C.Opening))
    (hinv : ActZKInv cfg pk st.1 st.2) :
    (actZKJointOracle cfg false pk sk q st).map (fun x => (x.1, zkToChalBindState x.2)) =
      ProbComp.eval (ACT.chalBindOracle (commitProveACT cfg) ⟨pk, pk, sk⟩ q
        (zkToChalBindState st)) := by
  rcases st with ⟨s, zk⟩
  cases q with
  | clientIssue c₀ ctxIss => exact zkToChalBind_step_clientIssue cfg pk sk c₀ ctxIss s zk hinv
  | clientSpend tid chal debit =>
    exact zkToChalBind_step_clientSpend cfg hSpend pk sk tid chal debit s zk hinv
  | issue req c₀ ctxIss =>
    change _ = ProbComp.eval ((ACT.chalBindOracle (commitProveACT cfg) ⟨pk, pk, sk⟩
      (.issue req c₀ ctxIss)).run (zkToChalBindState (s, zk)))
    dsimp only [actZKJointOracle, actChalBindZKHandler, ACT.chalBindOracle, commitProveACT]
    cases decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit) <;> cases actValidInitCredit cfg c₀ <;>
      cases cfg.mint.issueProof.verify ⟨ctxIss, c₀, req.c⟩ req.proof <;>
      simp only [Bool.and_false, Bool.and_true, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, ProbOracleComp.runState_pure, ProbOracleComp.runState_bind,
        ProbOracleComp.runState_sample, StateT.run_pure, StateT.run_bind, StateT.run_lift,
        PMF.map, Function.comp_def, pmf_norm]
  | spend req ctxIss chal =>
    change _ = ProbComp.eval ((ACT.chalBindOracle (commitProveACT cfg) ⟨pk, pk, sk⟩
      (.spend req ctxIss chal)).run (zkToChalBindState (s, zk)))
    dsimp only [actZKJointOracle, actChalBindZKHandler, ACT.chalBindOracle, commitProveACT]
    cases decide (req.debit ≤ cfg.maxCredit) &&
        cfg.spendSys.verify ⟨pk, ctxIss, chal, req.nf, req.debit, req.cNext⟩ req.proof <;>
      simp only [Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runState_pure, StateT.run_pure,
        stateT_run_get_bind, stateT_run_set_bind, zkToChalBindState, pmf_norm]
  | refund rid amount =>
    change _ = ProbComp.eval ((ACT.chalBindOracle (commitProveACT cfg) ⟨pk, pk, sk⟩
      (.refund rid amount)).run (zkToChalBindState (s, zk)))
    dsimp only [actZKJointOracle, actChalBindZKHandler, ACT.chalBindOracle, commitProveACT]
    simp only [stateT_run_get_bind, zkToChalBindState]
    rcases s.pendingRef[rid]? with _ | _ | refSt <;>
      try (simp only [ProbOracleComp.runState_pure, StateT.run_pure, pmf_norm]; done)
    cases decide (amount ≤ cfg.maxCredit) <;>
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        ProbOracleComp.runState_pure, ProbOracleComp.runState_bind,
        ProbOracleComp.runState_sample, StateT.run_pure, StateT.run_bind, StateT.run_lift,
        StateT.run_set, PMF.map, Function.comp_def, pure_bind, pmf_norm]
  | clientFinalize psid resp =>
    change _ = ProbComp.eval ((ACT.chalBindOracle (commitProveACT cfg) ⟨pk, pk, sk⟩
      (.clientFinalize psid resp)).run (zkToChalBindState (s, zk)))
    dsimp only [actZKJointOracle, actChalBindZKHandler, ACT.chalBindOracle, commitProveACT]
    simp only [stateT_run_get_bind]
    rcases hget : s.pendingSpends[psid]? with _ | _ | hps <;>
      try (simp only [zkToChalBindState, List.getElem?_map, hget, Option.map_none,
        Option.map_some, Option.bind_none, ProbOracleComp.runState_pure, StateT.run_pure,
        pmf_norm]; done)
    obtain ⟨r, hz, _, _⟩ := hinv.pending_ok hps (List.mem_of_getElem? hget)
    simp only [zkToChalBindState, List.getElem?_map, hget, Option.map_some, Option.bind_some, hz]
    cases hcond : decide (resp.refund ≤ cfg.maxCredit) &&
        cfg.mint.sig.verify pk (cfg.mint.tag hps.cNext ⟨false, resp.refund, hps.ctxIss⟩) resp.sig
    · simp only [true_and, hcond, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runState_pure,
        StateT.run_pure, pmf_norm]
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      simp only [hcond.1, hcond.2, and_self, decide_true, Bool.and_true, ↓reduceIte,
        ProbOracleComp.runState_pure, StateT.run_pure, stateT_run_set_bind, List.length_map,
        List.map_set, Option.bind_none, List.map_append, List.map_singleton, Option.bind_some,
        hz, Option.map_some, pmf_norm]

private lemma actZKJointOracle_eq_runWith (cfg : ActConfig C) (useSim : Bool) (pk : C.PK)
    (sk : C.SK) :
    (fun q (st : ActChalBindSimState C × List (ActComMsg C.NfSecret C.Context × C.Opening)) =>
      PMF.map (fun ⟨⟨a, s'⟩, t'⟩ => (a, s', t'))
        (ProbOracleComp.runWith
          (fun q' t =>
            (secretOpeningZKOracle cfg.mint.com (actCombinedSys cfg) actMkWit useSim q' t).eval)
          ((actChalBindZKHandler cfg pk sk q).run st.1) st.2)) =
      actZKJointOracle cfg useSim pk sk := by
  funext q st
  simp only [actZKJointOracle, ProbOracleComp.eval_runState]
  rfl

private lemma eval_chalBind_eq_zk_false [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (hSpend : cfg.spendSys.Complete) (mode : ACT.VerifiabilityMode)
    (A : ACT.ChalBindAdversary (actTypes C)) :
    ProbComp.eval (ACT.chalBindExperiment (commitProveACT cfg) mode A) =
      ProbComp.eval (secretOpeningZKExperiment cfg.mint.com (actCombinedSys cfg) actMkWit
        (actChalBindZKDist cfg mode A) false) := by
  simp only [ACT.chalBindExperiment, secretOpeningZKExperiment, actChalBindZKDist,
    show (commitProveACT cfg).keyGen = (fun kp => ⟨kp.1, kp.1, kp.2⟩) <$> cfg.mint.sig.keyGen
      from rfl,
    ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, ProbOracleComp.runState_pure,
    StateT.run_bind, StateT.run_lift, StateT.run_pure, ProbOracleComp.runState_simulateState,
    ProbOracleComp.eval_runState, pmf_norm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun kp _ => ?_
  have hvk : mode.exposedKey ⟨kp.1, kp.1, kp.2⟩ =
      match (generalizing := false) mode with | .pub => some kp.1 | .priv => none := by
    cases mode <;> rfl
  rw [hvk, actZKJointOracle_eq_runWith]
  have hsim := ProbOracleComp.runWith_map_state_of_invariant
    (actZKJointOracle cfg false kp.1 kp.2)
    (fun q st => ProbComp.eval (ACT.chalBindOracle (commitProveACT cfg) ⟨kp.1, kp.1, kp.2⟩ q st))
    zkToChalBindState (fun st => ActZKInv cfg kp.1 st.1 st.2)
    (actZKInv_step cfg false kp.1 kp.2) (zkToChalBind_step cfg hSpend kp.1 kp.2)
    (A kp.1 (match (generalizing := false) mode with | .pub => some kp.1 | .priv => none))
    (⟨[], [], [], [], []⟩, []) ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  have hmap := congrArg (PMF.map fun x => ACT.chalBindAccept (commitProveACT cfg) kp.1 x.2 x.1) hsim
  simp only [zkToChalBindState, List.map_nil, PMF.map, Function.comp_def, PMF.bind_bind,
    PMF.pure_bind] at hmap
  rw [← hmap]
  refine congrArg _ (funext fun ⟨out, s, zk⟩ => congrArg PMF.pure ?_)
  dsimp only [ACT.chalBindAccept, commitProveACT, zkToChalBindState]
  cases decide (out.req.debit ≤ cfg.maxCredit) &&
      cfg.spendSys.verify ⟨kp.1, out.ctxIss, out.chal, out.req.nf, out.req.debit, out.req.cNext⟩
        out.req.proof <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.true_and]

private def clearCid (st : ActChalBindSimState C) : ActChalBindSimState C where
  pendingRef := st.pendingRef
  tokens := st.tokens.map fun o => o.map fun ht => { ht with cid := 0 }
  pendingSpends := st.pendingSpends.map fun o => o.map fun hps => { hps with cidNext := 0 }
  honestNullifiers := st.honestNullifiers
  logged := st.logged

private lemma zkTrueToHide_step_clientIssue [DecidableEq C.Com] (cfg : ActConfig C)
    (dm : ActComMsg C.NfSecret C.Context) (pk : C.PK) (sk : C.SK)
    (c₀ : ℕ) (ctxIss : C.Context) (s : ActChalBindSimState C)
    (zk : List (ActComMsg C.NfSecret C.Context × C.Opening)) :
    (actZKJointOracle cfg true pk sk (.clientIssue c₀ ctxIss) (s, zk)).map
        (fun x => (x.1, clearCid x.2.1)) =
      ProbComp.eval (((actChalBindHideHandler cfg dm pk sk (.clientIssue c₀ ctxIss)).run
        (clearCid s)).run fun p =>
          cfg.mint.com.toCommitmentScheme.commitment () (p.select false)) := by
  cases hg : decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit) && actValidInitCredit cfg c₀
  · simp only [actZKJointOracle, actChalBindZKHandler, actChalBindHideHandler, hg,
      Bool.not_false, ↓reduceIte, StateT.run, stateT_pure_apply, ProbOracleComp.runState_pure,
      ProbOracleComp.run_pure, pmf_norm]
  · rw [actZKJoint_clientIssue cfg true pk sk c₀ ctxIss s zk hg]
    simp only [↓reduceIte, actChalBindHideHandler, hg, Bool.not_true, Bool.false_eq_true,
      StateT.run, ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_query,
      Commitment.Scheme.commitment, BlindCom.toCommitmentScheme, MessagePair.select_false,
      PMF.map, pmf_norm]
    refine congrArg _ (funext fun nfSec => congrArg _ (funext fun r =>
      congrArg _ (funext fun pf => ?_)))
    cases cfg.mint.issueProof.verify
        ⟨ctxIss, c₀, cfg.mint.com.eval ⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩ r⟩ pf
    · simp only [Bool.not_false, ↓reduceIte, ProbOracleComp.run_pure, pmf_norm]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_bind,
        ProbOracleComp.run_sample, pmf_norm]
      refine congrArg _ (funext fun σ => ?_)
      cases cfg.mint.sig.verify pk (cfg.mint.tag (cfg.mint.com.eval
          ⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩ r)
          (actIssueAttr cfg.proofFreeIssue c₀ ctxIss)) σ <;>
        simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          ProbOracleComp.run_pure, clearCid, List.length_map, List.map_append,
          List.map_singleton, Option.map_some, pmf_norm]

private lemma zkTrueToHide_step_clientSpend [DecidableEq C.Com] (cfg : ActConfig C)
    (dm : ActComMsg C.NfSecret C.Context) (pk : C.PK) (sk : C.SK)
    (tid : ℕ) (chal : C.Challenge) (debit : ℕ) (s : ActChalBindSimState C)
    (zk : List (ActComMsg C.NfSecret C.Context × C.Opening)) (hinv : ActZKInv cfg pk s zk) :
    (actZKJointOracle cfg true pk sk (.clientSpend tid chal debit) (s, zk)).map
        (fun x => (x.1, clearCid x.2.1)) =
      ProbComp.eval (((actChalBindHideHandler cfg dm pk sk (.clientSpend tid chal debit)).run
        (clearCid s)).run fun p =>
          cfg.mint.com.toCommitmentScheme.commitment () (p.select false)) := by
  rcases hget : s.tokens[tid]? with _ | _ | ht <;>
    try (simp only [actZKJointOracle, actChalBindZKHandler, actChalBindHideHandler, clearCid,
      List.getElem?_map, hget, Option.map_none, Option.map_some, StateT.run, stateT_pure_apply,
      ProbOracleComp.runState_pure, ProbOracleComp.run_pure, pmf_norm]; done)
  cases hg : decide (debit ≤ cfg.maxCredit ∧ debit ≤ ht.t + ht.x ∧
      ht.t + ht.x - debit ≤ cfg.maxCredit)
  · simp only [actZKJointOracle, actChalBindZKHandler, actChalBindHideHandler, clearCid,
      List.getElem?_map, hget, Option.map_some, hg, Bool.not_false, ↓reduceIte, StateT.run,
      stateT_pure_apply, ProbOracleComp.runState_pure, ProbOracleComp.run_pure, pmf_norm]
  · obtain ⟨_, _, hEq⟩ := actZKJoint_clientSpend cfg true pk sk tid chal debit s zk ht hget hinv hg
    rw [hEq]
    simp only [↓reduceIte, actChalBindHideHandler, clearCid, List.getElem?_map, hget,
      Option.map_some, hg, Bool.not_true, Bool.false_eq_true, StateT.run,
      ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_query,
      ProbOracleComp.run_pure, Commitment.Scheme.commitment, BlindCom.toCommitmentScheme,
      MessagePair.select_false, List.length_map, List.map_set, Option.map_none,
      List.map_append, List.map_singleton, PMF.map, pmf_norm]

private lemma zkTrueToHide_step [DecidableEq C.Com] (cfg : ActConfig C)
    (dm : ActComMsg C.NfSecret C.Context) (pk : C.PK) (sk : C.SK)
    (q : ACT.ChalBindQuery (actTypes C))
    (st : ActChalBindSimState C × List (ActComMsg C.NfSecret C.Context × C.Opening))
    (hinv : ActZKInv cfg pk st.1 st.2) :
    (actZKJointOracle cfg true pk sk q st).map (fun x => (x.1, clearCid x.2.1)) =
      ProbComp.eval (((actChalBindHideHandler cfg dm pk sk q).run (clearCid st.1)).run
        fun p => cfg.mint.com.toCommitmentScheme.commitment () (p.select false)) := by
  rcases st with ⟨s, zk⟩
  cases q with
  | clientIssue c₀ ctxIss =>
    exact zkTrueToHide_step_clientIssue cfg dm pk sk c₀ ctxIss s zk
  | clientSpend tid chal debit =>
    exact zkTrueToHide_step_clientSpend cfg dm pk sk tid chal debit s zk hinv
  | issue req c₀ ctxIss =>
    cases hg : decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit) && actValidInitCredit cfg c₀ &&
        cfg.mint.issueProof.verify ⟨ctxIss, c₀, req.c⟩ req.proof <;>
      simp only [actZKJointOracle, actChalBindZKHandler, actChalBindHideHandler, hg,
        Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run,
        ProbOracleComp.runState_pure, ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
        stateT_pure_apply, stateT_bind_apply, stateT_lift_apply, ProbOracleComp.run_bind,
        ProbOracleComp.run_sample, ProbOracleComp.run_pure, PMF.map, Function.comp_def, pmf_norm]
  | spend req ctxIss chal =>
    cases hg : decide (req.debit ≤ cfg.maxCredit) &&
        cfg.spendSys.verify ⟨pk, ctxIss, chal, req.nf, req.debit, req.cNext⟩ req.proof <;>
      simp only [actZKJointOracle, actChalBindZKHandler, actChalBindHideHandler, clearCid, hg,
        Bool.false_eq_true, ↓reduceIte, StateT.run, stateT_pure_apply,
        ProbOracleComp.runState_pure, ProbOracleComp.run_pure, pmf_norm]
  | refund rid amount =>
    rcases hget : s.pendingRef[rid]? with _ | _ | _ <;>
      try (simp only [actZKJointOracle, actChalBindZKHandler, actChalBindHideHandler, clearCid,
        hget, StateT.run, stateT_pure_apply, ProbOracleComp.runState_pure, ProbOracleComp.run_pure,
        pmf_norm]; done)
    cases hg : decide (amount ≤ cfg.maxCredit) <;>
      simp only [actZKJointOracle, actChalBindZKHandler, actChalBindHideHandler, clearCid, hget,
        hg, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run,
        ProbOracleComp.runState_pure, ProbOracleComp.runState_bind,
        ProbOracleComp.runState_sample, stateT_pure_apply, stateT_bind_apply, stateT_lift_apply,
        ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_pure, PMF.map,
        Function.comp_def, pmf_norm]
  | clientFinalize psid resp =>
    rcases hget : s.pendingSpends[psid]? with _ | _ | hps <;>
      try (simp only [actZKJointOracle, actChalBindZKHandler, actChalBindHideHandler, clearCid,
        List.getElem?_map, hget, Option.map_none, Option.map_some, StateT.run, stateT_pure_apply,
        ProbOracleComp.runState_pure, ProbOracleComp.run_pure, pmf_norm]; done)
    cases hg : decide (resp.refund ≤ cfg.maxCredit) &&
        cfg.mint.sig.verify pk (cfg.mint.tag hps.cNext ⟨false, resp.refund, hps.ctxIss⟩)
          resp.sig <;>
      simp only [actZKJointOracle, actChalBindZKHandler, actChalBindHideHandler, clearCid,
        List.getElem?_map, hget, Option.map_some, hg, Bool.false_eq_true, ↓reduceIte, StateT.run,
        stateT_pure_apply, ProbOracleComp.runState_pure, ProbOracleComp.run_pure,
        List.length_map, List.map_set, Option.map_none, List.map_append, List.map_singleton,
        pmf_norm]

private lemma eval_zk_true_eq_hide_false [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (mode : ACT.VerifiabilityMode) (dummyNfSec : C.NfSecret)
    (dummyCtx : C.Context) (A : ACT.ChalBindAdversary (actTypes C)) :
    ProbComp.eval (secretOpeningZKExperiment cfg.mint.com (actCombinedSys cfg) actMkWit
        (actChalBindZKDist cfg mode A) true) =
      ProbComp.eval (Commitment.multiCommitExperiment cfg.mint.com.toCommitmentScheme
        (fun _ => actChalBindHideProg cfg mode dummyNfSec dummyCtx A) false) := by
  simp only [secretOpeningZKExperiment, actChalBindZKDist, Commitment.multiCommitExperiment,
    BlindCom.toCommitmentScheme, actChalBindHideProg, ProbOracleComp.runState_bind,
    ProbOracleComp.runState_sample, ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_lift,
    StateT.run_pure, ProbOracleComp.runState_simulateState, ProbOracleComp.run_bind,
    ProbOracleComp.run_sample, ProbOracleComp.run_pure, ProbOracleComp.run_simulateState,
    ProbOracleComp.eval_runState, pmf_norm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun kp _ => ?_
  rw [actZKJointOracle_eq_runWith]
  have hsim := ProbOracleComp.runWith_map_state_of_invariant
    (actZKJointOracle cfg true kp.1 kp.2)
    (fun q st => ProbComp.eval (((actChalBindHideHandler cfg ⟨dummyNfSec, dummyCtx, 0⟩
      kp.1 kp.2 q).run st).run fun p =>
        cfg.mint.com.toCommitmentScheme.commitment () (p.select false)))
    (fun x => clearCid x.1) (fun st => ActZKInv cfg kp.1 st.1 st.2)
    (actZKInv_step cfg true kp.1 kp.2)
    (zkTrueToHide_step cfg ⟨dummyNfSec, dummyCtx, 0⟩ kp.1 kp.2)
    (A kp.1 (match (generalizing := false) mode with | .pub => some kp.1 | .priv => none))
    (⟨[], [], [], [], []⟩, []) ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  have hmap := congrArg (PMF.map fun x => decide (x.1.req.debit ≤ cfg.maxCredit) &&
      cfg.spendSys.verify ⟨kp.1, x.1.ctxIss, x.1.chal, x.1.req.nf, x.1.req.debit, x.1.req.cNext⟩
        x.1.req.proof &&
      decide (x.1.req.nf ∈ x.2.honestNullifiers ∧
        (⟨x.1.req.nf, x.1.ctxIss, x.1.chal, x.1.req.debit⟩ : ACT.ChalBindEntry (actTypes C)) ∉
          x.2.logged)) hsim
  simp only [clearCid, List.map_nil, PMF.map, Function.comp_def, PMF.bind_bind,
    PMF.pure_bind] at hmap
  exact hmap

/-! #### Lazy `nfSec` resampling kernel (`Hide(true) = SimExt(simProve)`) -/

private noncomputable def resampleList {α : Type} (setSeed : α → C.NfSecret → α)
    (gen : ProbComp C.NfSecret) : List (Option α) → PMF (List (Option α))
  | [] => PMF.pure []
  | none :: xs => (resampleList setSeed gen xs).map (none :: ·)
  | some a :: xs => gen.eval.bind fun s =>
      (resampleList setSeed gen xs).map (some (setSeed a s) :: ·)

private lemma resampleList_length {α : Type} (setSeed : α → C.NfSecret → α)
    (gen : ProbComp C.NfSecret) (xs : List (Option α)) :
    ∀ ys ∈ (resampleList setSeed gen xs).support, ys.length = xs.length := by
  induction xs with
  | nil =>
    intro ys h
    supp_cases h [resampleList]
    rfl
  | cons o xs ih =>
    cases o with
    | none =>
      intro ys h
      supp_cases h [resampleList] with ⟨tl, htl, rfl⟩
      simp only [List.length_cons, ih tl htl]
    | some _ =>
      intro ys h
      supp_cases h [resampleList] with ⟨_, _, tl, htl, rfl⟩
      simp only [List.length_cons, ih tl htl]

private lemma resampleList_append_some {α : Type} (setSeed : α → C.NfSecret → α)
    (gen : ProbComp C.NfSecret) (xs : List (Option α)) (a : α) :
    resampleList setSeed gen (xs ++ [some a]) =
      gen.eval.bind fun s =>
        (resampleList setSeed gen xs).map fun ys => ys ++ [some (setSeed a s)] := by
  induction xs with
  | nil => simp only [List.nil_append, resampleList, PMF.pure_map]
  | cons o xs ih =>
    cases o with
    | none =>
      simp only [List.cons_append, resampleList, ih, PMF.map_bind, PMF.map_comp, Function.comp_def]
    | some _ =>
      simp only [List.cons_append, resampleList, ih, PMF.map_bind, PMF.map_comp, Function.comp_def]
      exact PMF.bind_comm _ _ _

private lemma resampleList_getElem?_none {α : Type} (setSeed : α → C.NfSecret → α)
    (gen : ProbComp C.NfSecret) {xs : List (Option α)} {i : ℕ} (h : xs[i]? = none) :
    ∀ ys ∈ (resampleList setSeed gen xs).support, ys[i]? = none := fun ys hys =>
  List.getElem?_eq_none ((resampleList_length setSeed gen xs ys hys).symm ▸
    List.getElem?_eq_none_iff.mp h)

private lemma resampleList_getElem?_some_none {α : Type} (setSeed : α → C.NfSecret → α)
    (gen : ProbComp C.NfSecret) :
    ∀ (xs : List (Option α)) (i : ℕ), xs[i]? = some none →
      ∀ ys ∈ (resampleList setSeed gen xs).support, ys[i]? = some none
  | [], _, h, _, _ => by cases h
  | none :: xs, 0, _, ys, hys => by
    supp_cases hys [resampleList]
    rfl
  | some _ :: _, 0, h, _, _ => by cases h
  | none :: xs, i + 1, h, ys, hys => by
    supp_cases hys [resampleList] with ⟨tl, htl, rfl⟩
    exact resampleList_getElem?_some_none setSeed gen xs i h tl htl
  | some _ :: xs, i + 1, h, ys, hys => by
    supp_cases hys [resampleList] with ⟨_, _, tl, htl, rfl⟩
    exact resampleList_getElem?_some_none setSeed gen xs i h tl htl

private lemma resampleList_split_some {α : Type} (setSeed : α → C.NfSecret → α)
    (gen : ProbComp C.NfSecret) :
    ∀ (xs : List (Option α)) (i : ℕ) (a : α), xs[i]? = some (some a) →
      resampleList setSeed gen xs =
        gen.eval.bind fun s => (resampleList setSeed gen (xs.set i none)).map
          fun ys => ys.set i (some (setSeed a s))
  | [], _, _, h => by cases h
  | none :: _, 0, _, h => by cases h
  | some _ :: xs, 0, a, h => by
    cases Option.some.inj (Option.some.inj h)
    simp only [resampleList, List.set_cons_zero, PMF.map_comp, Function.comp_def]
  | none :: xs, i + 1, a, h => by
    simp only [resampleList, List.set_cons_succ, resampleList_split_some setSeed gen xs i a h,
      PMF.map_bind, PMF.map_comp, Function.comp_def]
  | some _ :: xs, i + 1, a, h => by
    simp only [resampleList, List.set_cons_succ, resampleList_split_some setSeed gen xs i a h,
      PMF.map_bind, PMF.map_comp, Function.comp_def]
    exact PMF.bind_comm _ _ _

private noncomputable def resampleSimState (cfg : ActConfig C) (st : ActChalBindSimState C) :
    PMF (ActChalBindSimState C) :=
  (resampleList (fun (ht : ActSimToken C) s => { ht with nfSec := s }) cfg.nfSecretGen
      st.tokens).bind fun toks =>
    (resampleList (fun (hps : ActSimPending C) s => { hps with nfSecNext := s }) cfg.nfSecretGen
      st.pendingSpends).map fun pends =>
      { st with tokens := toks, pendingSpends := pends }

private lemma resampleSimState_step_clientSpend [DecidableEq C.Com] (cfg : ActConfig C)
    (dm : ActComMsg C.NfSecret C.Context) (pk : C.PK) (sk : C.SK)
    (tid : ℕ) (chal : C.Challenge) (debit : ℕ) (st : ActChalBindSimState C) :
    (ProbComp.eval (((actChalBindSimExtHandler cfg dm pk sk (.clientSpend tid chal debit)).run
          st).run cfg.spendSys.simProve)).bind
        (fun x => (resampleSimState cfg x.2).map (x.1, ·)) =
      (resampleSimState cfg st).bind fun st' =>
        ProbComp.eval (((actChalBindHideHandler cfg dm pk sk (.clientSpend tid chal debit)).run
          st').run fun p => cfg.mint.com.toCommitmentScheme.commitment () (p.select true)) := by
  rcases hget : st.tokens[tid]? with _ | _ | ht
  · simp only [actChalBindSimExtHandler, hget, StateT.run, ProbOracleComp.run_pure, pmf_norm,
      resampleSimState]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun toks htoks =>
      Probability.PMF.bind_congr_on_support _ _ _ fun _ _ => ?_
    simp only [actChalBindHideHandler, resampleList_getElem?_none _ _ hget toks htoks,
      ProbOracleComp.run_pure, pmf_norm]
  · simp only [actChalBindSimExtHandler, hget, StateT.run, ProbOracleComp.run_pure, pmf_norm,
      resampleSimState]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun toks htoks =>
      Probability.PMF.bind_congr_on_support _ _ _ fun _ _ => ?_
    simp only [actChalBindHideHandler,
      resampleList_getElem?_some_none _ _ st.tokens tid hget toks htoks,
      ProbOracleComp.run_pure, pmf_norm]
  · have hlt : tid < st.tokens.length := lt_length_of_getElem?_eq_some hget
    cases hg : decide (debit ≤ cfg.maxCredit ∧ debit ≤ ht.t + ht.x ∧
        ht.t + ht.x - debit ≤ cfg.maxCredit)
    · simp only [actChalBindSimExtHandler, hget, hg, Bool.not_false, ↓reduceIte, StateT.run,
        ProbOracleComp.run_pure, pmf_norm, resampleSimState]
      rw [resampleList_split_some _ _ st.tokens tid ht hget]
      simp only [PMF.map, pmf_norm]
      refine congrArg _ (funext fun _ => Probability.PMF.bind_congr_on_support _ _ _
        fun toks htoks => Probability.PMF.bind_congr_on_support _ _ _ fun _ _ => ?_)
      have hlen := List.length_set ▸ resampleList_length _ _ (st.tokens.set tid none) toks htoks
      simp only [actChalBindHideHandler, List.getElem?_set_self (hlen.symm ▸ hlt), hg,
        Bool.not_false, ↓reduceIte, ProbOracleComp.run_pure, pmf_norm]
    · simp only [actChalBindSimExtHandler, hget, hg, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, StateT.run, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
        ProbOracleComp.run_query, ProbOracleComp.run_pure, resampleSimState,
        resampleList_append_some, PMF.map, pmf_norm]
      rw [resampleList_split_some _ _ st.tokens tid ht hget]
      simp only [PMF.map, pmf_norm]
      refine congrArg _ (funext fun nfSec => ?_)
      pmf_hoist (resampleList _ cfg.nfSecretGen (st.tokens.set tid none))
      refine Probability.PMF.bind_congr_on_support _ _ _ fun toks htoks => ?_
      have hlen := List.length_set ▸ resampleList_length _ _ (st.tokens.set tid none) toks htoks
      have hself : (toks.set tid (some { ht with nfSec := nfSec }))[tid]? =
          some (some { ht with nfSec := nfSec }) := List.getElem?_set_self (hlen.symm ▸ hlt)
      have hreset : (toks.set tid (some { ht with nfSec := nfSec })).set tid none = toks := by
        rw [List.set_set, list_set_eq_self _ _ _ (resampleList_getElem?_some_none _ _
          (st.tokens.set tid none) tid (List.getElem?_set_self hlt) toks htoks)]
      pmf_hoist (resampleList _ cfg.nfSecretGen st.pendingSpends)
      refine Probability.PMF.bind_congr_on_support _ _ _ fun pends hpends => ?_
      have hplen := resampleList_length _ _ st.pendingSpends pends hpends
      simp only [actChalBindHideHandler, hself, hg, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_query,
        ProbOracleComp.run_pure, Commitment.Scheme.commitment, BlindCom.toCommitmentScheme,
        MessagePair.select_true, hreset, hplen, pmf_norm]
      pmf_swap

private lemma resampleSimState_step_clientFinalize [DecidableEq C.Com] (cfg : ActConfig C)
    (dm : ActComMsg C.NfSecret C.Context) (pk : C.PK) (sk : C.SK)
    (psid : ℕ) (resp : ActSpendResponse C.Sig) (st : ActChalBindSimState C) :
    (ProbComp.eval (((actChalBindSimExtHandler cfg dm pk sk (.clientFinalize psid resp)).run
          st).run cfg.spendSys.simProve)).bind
        (fun x => (resampleSimState cfg x.2).map (x.1, ·)) =
      (resampleSimState cfg st).bind fun st' =>
        ProbComp.eval (((actChalBindHideHandler cfg dm pk sk (.clientFinalize psid resp)).run
          st').run fun p => cfg.mint.com.toCommitmentScheme.commitment () (p.select true)) := by
  cases hget : st.pendingSpends[psid]? with
  | none =>
    simp only [actChalBindSimExtHandler, hget, StateT.run, ProbOracleComp.run_pure, pmf_norm,
      resampleSimState]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun _ _ =>
      Probability.PMF.bind_congr_on_support _ _ _ fun pends hpends => ?_
    simp only [actChalBindHideHandler, resampleList_getElem?_none _ _ hget pends hpends,
      ProbOracleComp.run_pure, pmf_norm]
  | some slot =>
    cases slot with
    | none =>
      simp only [actChalBindSimExtHandler, hget, StateT.run, ProbOracleComp.run_pure, pmf_norm,
        resampleSimState]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun _ _ =>
        Probability.PMF.bind_congr_on_support _ _ _ fun pends hpends => ?_
      simp only [actChalBindHideHandler,
        resampleList_getElem?_some_none _ _ st.pendingSpends psid hget pends hpends,
        ProbOracleComp.run_pure, pmf_norm]
    | some hps =>
      have hlt : psid < st.pendingSpends.length := lt_length_of_getElem?_eq_some hget
      cases hc : decide (resp.refund ≤ cfg.maxCredit) &&
          cfg.mint.sig.verify pk (cfg.mint.tag hps.cNext ⟨false, resp.refund, hps.ctxIss⟩)
            resp.sig
      · simp only [actChalBindSimExtHandler, hget, hc, Bool.false_eq_true, ↓reduceIte, StateT.run,
          ProbOracleComp.run_pure, pmf_norm, resampleSimState]
        rw [resampleList_split_some _ _ st.pendingSpends psid hps hget]
        simp only [PMF.map, pmf_norm]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun _ _ =>
          congrArg _ (funext fun _ => Probability.PMF.bind_congr_on_support _ _ _
            fun pends hpends => ?_)
        have hlen :=
          List.length_set ▸ resampleList_length _ _ (st.pendingSpends.set psid none) pends hpends
        simp only [actChalBindHideHandler, List.getElem?_set_self (hlen.symm ▸ hlt), hc,
          Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_pure, pmf_norm]
      · simp only [actChalBindSimExtHandler, hget, hc, ↓reduceIte, StateT.run,
          ProbOracleComp.run_pure, resampleSimState, resampleList_append_some, PMF.map, pmf_norm]
        rw [resampleList_split_some _ _ st.pendingSpends psid hps hget]
        simp only [PMF.map, pmf_norm]
        rw [PMF.bind_comm cfg.nfSecretGen.eval]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun toks htoks => ?_
        have htlen := resampleList_length _ _ st.tokens toks htoks
        refine congrArg _ (funext fun s => Probability.PMF.bind_congr_on_support _ _ _
          fun pends hpends => ?_)
        have hplen :=
          List.length_set ▸ resampleList_length _ _ (st.pendingSpends.set psid none) pends hpends
        have hself : (pends.set psid (some { hps with nfSecNext := s }))[psid]? =
            some (some { hps with nfSecNext := s }) := List.getElem?_set_self (hplen.symm ▸ hlt)
        have hreset : (pends.set psid (some { hps with nfSecNext := s })).set psid none =
            pends := by
          have hnone := resampleList_getElem?_some_none _ _ (st.pendingSpends.set psid none) psid
            (List.getElem?_set_self hlt) pends hpends
          rw [List.set_set, list_set_eq_self _ _ _ hnone]
        simp only [actChalBindHideHandler, hself, hc, ↓reduceIte, ProbOracleComp.run_pure, htlen,
          hreset, pmf_norm]

private lemma resampleSimState_step [DecidableEq C.Com] (cfg : ActConfig C)
    (dm : ActComMsg C.NfSecret C.Context) (pk : C.PK) (sk : C.SK)
    (q : ACT.ChalBindQuery (actTypes C)) (st : ActChalBindSimState C) :
    (ProbComp.eval (((actChalBindSimExtHandler cfg dm pk sk q).run st).run
          cfg.spendSys.simProve)).bind
        (fun x => (resampleSimState cfg x.2).map (x.1, ·)) =
      (resampleSimState cfg st).bind fun st' =>
        ProbComp.eval (((actChalBindHideHandler cfg dm pk sk q).run st').run
          fun p => cfg.mint.com.toCommitmentScheme.commitment () (p.select true)) := by
  cases q with
  | clientSpend tid chal debit =>
    exact resampleSimState_step_clientSpend cfg dm pk sk tid chal debit st
  | clientFinalize psid resp =>
    exact resampleSimState_step_clientFinalize cfg dm pk sk psid resp st
  | clientIssue c₀ ctxIss =>
    dsimp only [actChalBindSimExtHandler, actChalBindHideHandler, StateT.run]
    cases decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit) && actValidInitCredit cfg c₀
    · simp only [Bool.not_false, ↓reduceIte, ProbOracleComp.run_pure, PMF.map, pmf_norm]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_bind,
        ProbOracleComp.run_sample, ProbOracleComp.run_query, Commitment.Scheme.commitment,
        BlindCom.toCommitmentScheme, MessagePair.select_true, pmf_norm]
      pmf_hoist cfg.mint.com.openSample.eval
      refine congrArg _ (funext fun r => ?_)
      pmf_hoist (cfg.mint.issueProof.simProve _).eval
      refine congrArg _ (funext fun pf => ?_)
      cases cfg.mint.issueProof.verify ⟨ctxIss, c₀, cfg.mint.com.eval dm r⟩ pf
      · simp only [Bool.not_false, ↓reduceIte, ProbOracleComp.run_pure, PMF.map, pmf_norm,
          PMF.bind_const]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_bind,
          ProbOracleComp.run_sample, pmf_norm]
        pmf_hoist (cfg.mint.sig.sign sk _).eval
        refine congrArg _ (funext fun σ => ?_)
        cases cfg.mint.sig.verify pk (cfg.mint.tag (cfg.mint.com.eval dm r)
            (actIssueAttr cfg.proofFreeIssue c₀ ctxIss)) σ
        · simp only [Bool.not_false, ↓reduceIte, ProbOracleComp.run_pure, PMF.map, pmf_norm,
            PMF.bind_const]
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_pure,
            resampleSimState, resampleList_append_some, PMF.map, pmf_norm]
          pmf_hoist (resampleList _ cfg.nfSecretGen st.tokens)
          refine Probability.PMF.bind_congr_on_support _ _ _ fun toks htoks => ?_
          rw [resampleList_length _ _ st.tokens toks htoks]
          pmf_swap
  | issue req c₀ ctxIss =>
    dsimp only [actChalBindSimExtHandler, actChalBindHideHandler, StateT.run]
    cases decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit) && actValidInitCredit cfg c₀ &&
        cfg.mint.issueProof.verify ⟨ctxIss, c₀, req.c⟩ req.proof
    · simp only [Bool.not_false, ↓reduceIte, ProbOracleComp.run_pure, PMF.map, pmf_norm]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_bind,
        ProbOracleComp.run_sample, ProbOracleComp.run_pure, PMF.map, pmf_norm]
      pmf_swap
  | spend req ctxIss chal =>
    dsimp only [actChalBindSimExtHandler, actChalBindHideHandler, StateT.run]
    cases decide (req.debit ≤ cfg.maxCredit) &&
        cfg.spendSys.verify ⟨pk, ctxIss, chal, req.nf, req.debit, req.cNext⟩ req.proof <;>
      simp only [Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_pure, resampleSimState,
        PMF.map, pmf_norm]
  | refund rid amount =>
    dsimp only [actChalBindSimExtHandler, actChalBindHideHandler, StateT.run]
    rcases hget : st.pendingRef[rid]? with _ | _ | refSt
    · simp only [resampleSimState, hget, ProbOracleComp.run_pure, PMF.map, pmf_norm]
    · simp only [resampleSimState, hget, ProbOracleComp.run_pure, PMF.map, pmf_norm]
    · cases decide (amount ≤ cfg.maxCredit)
      · simp only [resampleSimState, hget, Bool.not_false, ↓reduceIte, ProbOracleComp.run_pure,
          PMF.map, pmf_norm]
      · simp only [resampleSimState, hget, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_pure, PMF.map,
          pmf_norm]
        pmf_swap

private lemma eval_hide_true_eq_simExt_sim [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (mode : ACT.VerifiabilityMode) (dummyNfSec : C.NfSecret)
    (dummyCtx : C.Context) (A : ACT.ChalBindAdversary (actTypes C)) :
    ProbComp.eval (Commitment.multiCommitExperiment cfg.mint.com.toCommitmentScheme
        (fun _ => actChalBindHideProg cfg mode dummyNfSec dummyCtx A) true) =
      ProbComp.eval (do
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
              st.logged)) := by
  have hkg : cfg.mint.com.toCommitmentScheme.keyGen = pure () := rfl
  simp only [Commitment.multiCommitExperiment, hkg, actChalBindHideProg,
    ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_pure,
    ProbOracleComp.run_simulateState, ProbOracleComp.eval_runState, pmf_norm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun kp _ => ?_
  have hsim := ProbOracleComp.runWith_simulation
    (fun q st => ProbComp.eval (((actChalBindSimExtHandler cfg ⟨dummyNfSec, dummyCtx, 0⟩
      kp.1 kp.2 q).run st).run cfg.spendSys.simProve))
    (fun q st => ProbComp.eval (((actChalBindHideHandler cfg ⟨dummyNfSec, dummyCtx, 0⟩
      kp.1 kp.2 q).run st).run fun p =>
        cfg.mint.com.toCommitmentScheme.commitment () (p.select true)))
    (resampleSimState cfg) (resampleSimState_step cfg ⟨dummyNfSec, dummyCtx, 0⟩ kp.1 kp.2)
    (A kp.1 (match (generalizing := false) mode with | .pub => some kp.1 | .priv => none))
    ⟨[], [], [], [], []⟩
  have hinit : resampleSimState cfg ⟨[], [], [], [], []⟩ = PMF.pure ⟨[], [], [], [], []⟩ := by
    simp only [resampleSimState, resampleList, PMF.pure_bind, PMF.pure_map]
  rw [hinit, PMF.pure_bind] at hsim
  have hmap := congrArg (PMF.map fun ⟨out, st⟩ => decide (out.req.debit ≤ cfg.maxCredit) &&
      cfg.spendSys.verify ⟨kp.1, out.ctxIss, out.chal, out.req.nf, out.req.debit, out.req.cNext⟩
        out.req.proof &&
      decide (out.req.nf ∈ st.honestNullifiers ∧
        (⟨out.req.nf, out.ctxIss, out.chal, out.req.debit⟩ : ACT.ChalBindEntry (actTypes C)) ∉
          st.logged)) hsim
  simp only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind] at hmap
  rw [← hmap]
  refine congrArg _ (funext fun ⟨_, _⟩ => ?_)
  refine (Probability.PMF.bind_congr_on_support (resampleSimState cfg _) _ (fun _ => PMF.pure _)
    fun _ hs => ?_).trans (PMF.bind_const _ _)
  supp_cases hs [resampleSimState]
  rfl

/-- Shared two-hop bridge (`G₀ → G₁ → G₂ → G₂'`): reduces `ACT.chalBindExperiment` to
`SecretOpeningZK`, `Q`-slot commitment hiding, and the lazy-nullifier simulated execution
`actChalBindSimExtHandler` run against `cfg.spendSys.simProve`. Shared by both the one-way
`deriveNf` reduction (`commitProveACT_chalBindExperiment_succProbability_le`) and the no-reissue
reduction in `ChallengeBindingNoReissue`. -/
theorem commitProveACT_chalBindExperiment_le_zk_add_hide_add_sim
    [DecidableEq C.Context] [DecidableEq C.Challenge] [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (hSpend : cfg.spendSys.Complete)
    (mode : ACT.VerifiabilityMode) (dummyNfSec : C.NfSecret) (dummyCtx : C.Context)
    (A : ACT.ChalBindAdversary (actTypes C)) {Q : ℕ}
    (hQ : ∀ pk vk?, (A pk vk?).IsQueryBounded Q) :
    Experiment.succProbability (ACT.chalBindExperiment (commitProveACT cfg) mode A) ≤
      secretOpeningZKAdvantage cfg.mint.com (actCombinedSys cfg) actMkWit
        (actChalBindZKDist cfg mode A) +
      (Q : ℝ≥0) * Experiment.advantage
        (cfg.mint.com.toCommitmentScheme.hidingExperiment
          (actChalBindHideDist cfg mode dummyNfSec dummyCtx Q A) false)
        (cfg.mint.com.toCommitmentScheme.hidingExperiment
          (actChalBindHideDist cfg mode dummyNfSec dummyCtx Q A) true) +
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
              st.logged)) := by
  have hzk := Game.succProbability_le_add_of_advantage_le
    (g₀ := (secretOpeningZKExperiment cfg.mint.com (actCombinedSys cfg) actMkWit
      (actChalBindZKDist cfg mode A) false).eval)
    (g₁ := (secretOpeningZKExperiment cfg.mint.com (actCombinedSys cfg) actMkWit
      (actChalBindZKDist cfg mode A) true).eval) le_rfl
  have hhideAdv := Commitment.adaptiveMultiCommit_hiding_eq cfg.mint.com.toCommitmentScheme
    ⟨dummyNfSec, dummyCtx, 0⟩ (fun _ => actChalBindHideProg cfg mode dummyNfSec dummyCtx A)
    (fun _ _ => actChalBindHideProg_queryBound cfg mode dummyNfSec dummyCtx A hQ)
  have hhide := Game.succProbability_le_add_of_advantage_le
    (g₀ := (Commitment.multiCommitExperiment cfg.mint.com.toCommitmentScheme
      (fun _ => actChalBindHideProg cfg mode dummyNfSec dummyCtx A) false).eval)
    (g₁ := (Commitment.multiCommitExperiment cfg.mint.com.toCommitmentScheme
      (fun _ => actChalBindHideProg cfg mode dummyNfSec dummyCtx A) true).eval)
    (le_of_eq hhideAdv)
  rw [Experiment.succProbability, eval_chalBind_eq_zk_false cfg hSpend mode A]
  calc Game.succProbability _
      ≤ Game.succProbability _ + secretOpeningZKAdvantage cfg.mint.com (actCombinedSys cfg)
          actMkWit (actChalBindZKDist cfg mode A) := hzk
    _ = Game.succProbability
          (Commitment.multiCommitExperiment cfg.mint.com.toCommitmentScheme
            (fun _ => actChalBindHideProg cfg mode dummyNfSec dummyCtx A) false).eval +
        secretOpeningZKAdvantage cfg.mint.com (actCombinedSys cfg) actMkWit
          (actChalBindZKDist cfg mode A) := by
        rw [eval_zk_true_eq_hide_false cfg mode dummyNfSec dummyCtx A]
    _ ≤ (Game.succProbability
          (Commitment.multiCommitExperiment cfg.mint.com.toCommitmentScheme
            (fun _ => actChalBindHideProg cfg mode dummyNfSec dummyCtx A) true).eval +
        (Q : ℝ≥0) * Experiment.advantage
          (cfg.mint.com.toCommitmentScheme.hidingExperiment
            (actChalBindHideDist cfg mode dummyNfSec dummyCtx Q A) false)
          (cfg.mint.com.toCommitmentScheme.hidingExperiment
            (actChalBindHideDist cfg mode dummyNfSec dummyCtx Q A) true)) +
        secretOpeningZKAdvantage cfg.mint.com (actCombinedSys cfg) actMkWit
          (actChalBindZKDist cfg mode A) := add_le_add hhide le_rfl
    _ = _ := by
        rw [eval_hide_true_eq_simExt_sim cfg mode dummyNfSec dummyCtx A]
        abel


/-- Uniform-slot union bound: if every accepting execution of `d` satisfies at least one slot
predicate `slotPred j` bounded by `slotGame j`, then `Game.succProbability (d.map P)` is at
most `(q + 1)` times the success probability of the uniform-slot experiment `exp`. -/
theorem succProb_le_card_mul_unif {α : Type} {q : ℕ} (d : PMF α) (P : α → Bool)
    (atSlot : Fin (q + 1) → α → Bool) (slotGame : Fin (q + 1) → Game) (exp : Experiment)
    (hcov : ∀ z ∈ d.support, P z = true →
      ∃ j ∈ (Finset.univ : Finset (Fin (q + 1))), atSlot j z = true)
    (hslot : ∀ j : Fin (q + 1), (d.map (atSlot j)) true ≤ (slotGame j) true)
    (hexp : exp.eval = (PMF.uniformOfFintype (Fin (q + 1))).bind slotGame) :
    Game.succProbability (d.map P) ≤ ((q + 1 : ℕ) : ℝ≥0) * Experiment.succProbability exp := by
  have hle : (d.map P) true ≤ ((q + 1 : ℕ) : ℝ≥0∞) * exp.eval true := by
    refine (Probability.PMF.map_true_le_sum d Finset.univ hcov).trans ?_
    refine (Finset.sum_le_sum fun j _ => hslot j).trans_eq ?_
    rw [hexp, PMF.bind_apply, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, ← Finset.mul_sum, ← mul_assoc,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero q))
        (ENNReal.natCast_ne_top _), one_mul]
  ennreal_to_nnreal [Experiment.succProbability, Game.succProbability] using hle

end ChalBindHops

end Cslib.Crypto.AnonymousToken.MintPresent

end
