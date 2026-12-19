/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Commitment.MultiHiding
public import CslibFrontier.Crypto.Primitives.PRF.MultiKeyLazy
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.IHAT.Common
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.IHAT.Scheme
public import CslibFrontier.Languages.Probabilistic.Oracle.SimulateState
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Tactic.SuppCases

/-!
# `IHAT-UNLINK` Reduction Definitions, Query Bounds, and Hop `H₀ → H₁`

Supporting definitions, explicit ZK/commitment-hiding/PRF reductions, shared step naturality and
invariant-preservation lemmas, query-budget and domain-restriction certificates, and the
secret-opening zero-knowledge game hops (`H₀ → H₁`) for Commit-and-Prove IHAT unlinkability and
issuer-hiding in
`CslibFrontier/Crypto/Protocols/AnonymousToken/MintPresent/IHAT/Unlinkability.lean`.

## Scope

All definitions and theorems here are **original concrete, finite, query-bounded reduction
building blocks** over `ProbComp` and `ProbOracleComp`, without asymptotic PPT runtime
certificates (tracked under `#7068`).

## Main definitions

* `Cslib.Crypto.AnonymousToken.MintPresent.IhatUnlinkSimPending`,
  `Cslib.Crypto.AnonymousToken.MintPresent.IhatUnlinkSimState`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ihatUnlinkSimStep`: shared opening-free state and
  parameterized reduction step for `IHAT-UNLINK`.
* `Cslib.Crypto.AnonymousToken.MintPresent.ihatUnlinkZKDist`: explicit `SecretOpeningZK`
  distinguisher (`H₀ → H₁`).
* `Cslib.Crypto.AnonymousToken.MintPresent.ihatUnlinkHideProg`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ihatUnlinkHideDist`: adaptive multi-commitment program
  and single-slot `TwoStage` hiding reduction (`H₁ → H₂`).
* `Cslib.Crypto.AnonymousToken.MintPresent.ihatUnlinkPrfProg`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ihatUnlinkPrfDist`: multi-key PRF program and
  single-key PRF distinguisher (`H₂ → H₃`).
* `Cslib.Crypto.AnonymousToken.MintPresent.IhatUnlink.ChalAdm`,
  `Cslib.Crypto.AnonymousToken.MintPresent.IhatUnlink.chalAdmBool`,
  `Cslib.Crypto.AnonymousToken.MintPresent.IhatUnlink.sigPred`,
  `Cslib.Crypto.AnonymousToken.MintPresent.IhatUnlink.bitGame`,
  `Cslib.Crypto.AnonymousToken.MintPresent.IhatUnlink.hideOracle`: cross-module helper predicates,
  hidden-bit wrapper, and hiding-hybrid oracle for the remaining unlinkability hops.

## Main results

* `Cslib.Crypto.AnonymousToken.MintPresent.ihatUnlinkZKDist_queryBound`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ihatUnlinkHideProg_queryBound`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ihatUnlinkPrfDist_queryBound`: query-budget
  certificates (`2 * Q`, `Q`, and `Q`) for all three `IHAT-UNLINK` reductions.
* `Cslib.Crypto.AnonymousToken.MintPresent.ihatUnlinkPrfDist_queriesSatisfy`: every PRF query
  made by `ihatUnlinkPrfDist` satisfies `belowCap cfg.maxShowsCap arg.showIndex`.
* `Cslib.Crypto.AnonymousToken.MintPresent.IhatUnlink.eval_zkDist_false`,
  `Cslib.Crypto.AnonymousToken.MintPresent.IhatUnlink.eval_multiCommit_hideProg`,
  `Cslib.Crypto.AnonymousToken.MintPresent.IhatUnlink.eval_zkDist_true`: `H₀`/`H₁` ZK and
  multi-commitment hiding bridge equivalences consumed by the main unlinkability reduction.

## References

* [*VOLE-IHAT*][VOLEIHAT2026], Security / Unlinkability and Issuer-Hiding (`IHAT-UNLINK`).
* [*vole-mole*][VoleMole2026], Commit-and-Prove IHAT construction and concrete wire caps.
-/

public section

namespace Cslib.Crypto.AnonymousToken.MintPresent

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Commitment (MultiCommitCont slotHidingReduction)
open Cslib.Crypto.PRF (MultiKeyPrfQuery multiKeyPrfReduction prfAdvantage)
open Cslib.ProbOracleComp (simulateState)
open scoped ENNReal NNReal

section Unlinkability

variable {C : IhatCarriers} [DecidableEq C.PK]

/-- Opening-free pending issuance record for `IHAT-UNLINK` reductions. -/
structure IhatUnlinkSimPending (C : IhatCarriers) where
  /-- Opaque commitment handle `cid`. -/
  cid : ℕ
  /-- Adversary-chosen Anchor public key. -/
  pk : C.PK
  /-- Adversary-chosen issuance context. -/
  ctxIss : C.Context
  /-- Secret nullifier key (unused once switched to the PRF oracle). -/
  nfKey : C.NfKey
  /-- Public commitment `c`. -/
  c : C.Com

/-- State for `IHAT-UNLINK` ZK, commitment-hiding, and PRF reductions. -/
structure IhatUnlinkSimState (C : IhatCarriers) where
  /-- One-shot pending issuances (`none` once consumed by `issueFinish`). -/
  pending : List (Option (IhatUnlinkSimPending C))
  /-- Finalized honest client tokens indexed by `tid`. -/
  tokens : List (IhatSimToken C)
  /-- Executed normal `redeem` records. -/
  normQueries : List (IHAT.UnlinkNormRecord (ihatTypes C))
  /-- Admitted `challenge` records. -/
  chalQueries : List (IHAT.UnlinkChalRecord (ihatTypes C))

/-- Shared `IHAT-UNLINK` reduction step parameterized by `sampleKey`, `doCommit`, `doIssueProve`,
`doDerive`, and `doRedeemProve`. -/
@[expose] def ihatUnlinkSimStep {m : Type → Type} [Monad m] [DecidableEq C.Context]
    (cfg : IhatConfig C) (b : Bool)
    (sampleKey : m C.NfKey)
    (doCommit : IhatComMsg C.NfKey C.Context → m (ℕ × C.Com))
    (doIssueProve : ℕ → IhatIssueStmt C.Context C.Com → m C.IssueProof)
    (doDerive : ℕ → C.NfKey → IhatDeriveArg C.Context → m C.Nullifier)
    (doRedeemProve : ℕ → IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier →
      IhatRedeemAux C → m (Option C.RedeemProof))
    (q : IHAT.UnlinkQuery (ihatTypes C)) (st : IhatUnlinkSimState C) :
    m (IHAT.unlinkReply (ihatTypes C) q × IhatUnlinkSimState C) :=
  match q with
  | .issueStart pk ctxIss => do
    let nfKey ← sampleKey
    let (cid, c) ← doCommit ⟨nfKey, ctxIss⟩
    let pf ← doIssueProve cid ⟨ctxIss, c⟩
    let pid := st.pending.length
    return ((pid, ⟨c, pf⟩),
      { st with pending := st.pending ++ [some ⟨cid, pk, ctxIss, nfKey, c⟩] })
  | .issueFinish pid resp =>
    match st.pending[pid]? with
    | some (some pend) =>
      let pending' := st.pending.set pid none
      if cfg.mint.sig.verify pend.pk (cfg.mint.tag pend.c pend.ctxIss) resp then
        let tid := st.tokens.length
        pure (some tid,
          { st with
            pending := pending'
            tokens := st.tokens ++ [⟨pend.cid, pend.pk, pend.ctxIss, pend.nfKey, pend.c, resp⟩] })
      else pure (none, { st with pending := pending' })
    | _ => pure (none, st)
  | .redeem tid anchors ctxRed chal showIndex maxShows =>
    match st.tokens[tid]? with
    | none => pure (none, st)
    | some ht =>
      if IHAT.collidesWithChallenge st.chalQueries tid ctxRed showIndex then pure (none, st)
      else
        let params : IHAT.RedeemParams (ihatTypes C) :=
          ⟨anchors, ht.ctxIss, ctxRed, chal, maxShows⟩
        if !(IHAT.validAnchorSet anchors && cfg.withinCaps params &&
            decide (showIndex < maxShows)) then pure (none, st)
        else
          let tgt := cfg.mint.tag ht.c ht.ctxIss
          match List.findLastMatchIdx? (fun pk => cfg.mint.sig.verify pk tgt ht.sig) anchors with
          | none => pure (none, st)
          | some idx => do
            let nf ← doDerive tid ht.nfKey ⟨ctxRed, showIndex⟩
            let some pf ← doRedeemProve ht.cid (IhatRedeemStmt.ofParams params nf)
                ⟨idx, showIndex, ht.sig⟩ | return (none, st)
            return (some ⟨nf, pf⟩,
              { st with normQueries := ⟨tid, ctxRed, showIndex⟩ :: st.normQueries })
  | .challenge tid0 tid1 anchors ctxRed chal showIndex0 showIndex1 maxShows =>
    match st.tokens[tid0]?, st.tokens[tid1]? with
    | some ht0, some ht1 =>
      let adm : Bool :=
        decide (ht0.ctxIss = ht1.ctxIss) &&
        IHAT.validAnchorSet anchors &&
        decide (ht0.pk ∈ anchors ∧ ht1.pk ∈ anchors) &&
        decide (showIndex0 < maxShows) &&
        decide (showIndex1 < maxShows) &&
        decide ((⟨tid0, ctxRed, showIndex0⟩ : IHAT.UnlinkNormRecord (ihatTypes C)) ∉
          st.normQueries) &&
        decide ((⟨tid1, ctxRed, showIndex1⟩ : IHAT.UnlinkNormRecord (ihatTypes C)) ∉
          st.normQueries) &&
        IHAT.preservesChallengePattern st.chalQueries tid0 tid1 ctxRed showIndex0 showIndex1
      if !adm then pure (none, st)
      else
        let st' := { st with
          chalQueries := ⟨tid0, tid1, ctxRed, showIndex0, showIndex1⟩ :: st.chalQueries }
        let params : IHAT.RedeemParams (ihatTypes C) :=
          ⟨anchors, ht0.ctxIss, ctxRed, chal, maxShows⟩
        if !cfg.withinCaps params then pure (none, st')
        else
          let tid := if b then tid1 else tid0
          let ht := if b then ht1 else ht0
          let showIdx := if b then showIndex1 else showIndex0
          let tgt := cfg.mint.tag ht.c ht.ctxIss
          match List.findLastMatchIdx? (fun pk => cfg.mint.sig.verify pk tgt ht.sig) anchors with
          | none => pure (none, st')
          | some idx => do
            let nf ← doDerive tid ht.nfKey ⟨ctxRed, showIdx⟩
            let some pf ← doRedeemProve ht.cid (IhatRedeemStmt.ofParams params nf)
                ⟨idx, showIdx, ht.sig⟩ | return (none, st')
            return (some ⟨nf, pf⟩, st')
    | _, _ => pure (none, st)

/-- Explicit `SecretOpeningZK` distinguisher for `IHAT.unlinkExperiment` (hop `H₀ → H₁`).
On the unreachable `none` branch of `issueStart`'s `.prove` call, falls back to
`cfg.mint.issueProof.simProve s` (avoiding any extra `Inhabited` hypothesis). -/
@[expose] def ihatUnlinkZKDist [DecidableEq C.Context]
    (cfg : IhatConfig C) (A : IHAT.UnlinkAdversary (ihatTypes C)) :
    ProbOracleComp (IhatZKSpec C) Bool := do
  let coin ← ProbOracleComp.sample (ProbComp.unifFin 1)
  let b : Bool := decide (coin.val = 1)
  let (guess, _) ← (simulateState
    (ihatUnlinkSimStep cfg b
      (ProbOracleComp.sample cfg.nfKeyGen)
      (fun m => ProbOracleComp.query (SecretOpeningZKQuery.commit m))
      (fun cid s => do
        match ← ProbOracleComp.query (SecretOpeningZKQuery.prove [cid] (.inl s) (.inl ())) with
        | some (.inl pf) => return pf
        | _ => ProbOracleComp.sample (cfg.mint.issueProof.simProve s))
      (fun _ k arg => pure (cfg.deriveEval k arg))
      (fun cid s aux => do
        match ← ProbOracleComp.query (SecretOpeningZKQuery.prove [cid] (.inr s) (.inr aux)) with
        | some (.inr pf) => return some pf
        | _ => return none))
    A).run ⟨[], [], [], []⟩
  return decide (guess = b)

/-- Adaptive `Q`-slot commitment-pair program for `IHAT.unlinkExperiment` (hop `H₁ → H₂`). -/
@[expose] def ihatUnlinkHideProg [DecidableEq C.Context]
    (cfg : IhatConfig C) (dummyMsg : IhatComMsg C.NfKey C.Context)
    (A : IHAT.UnlinkAdversary (ihatTypes C)) :
    ProbOracleComp (fun _ : MessagePair (IhatComMsg C.NfKey C.Context) => C.Com) Bool := do
  let coin ← ProbOracleComp.sample (ProbComp.unifFin 1)
  let b : Bool := decide (coin.val = 1)
  let (guess, _) ← (simulateState
    (ihatUnlinkSimStep cfg b
      (ProbOracleComp.sample cfg.nfKeyGen)
      (fun m => (0, ·) <$> ProbOracleComp.query ⟨m, dummyMsg⟩)
      (fun _ s => ProbOracleComp.sample (cfg.mint.issueProof.simProve s))
      (fun _ k arg => pure (cfg.deriveEval k arg))
      (fun _ s _ => some <$> ProbOracleComp.sample (cfg.redeemSys.simProve s)))
    A).run ⟨[], [], [], []⟩
  return decide (guess = b)

/-- Single-slot `TwoStage` commitment-hiding reduction for `IHAT.unlinkExperiment`. -/
@[expose] def ihatUnlinkHideDist [DecidableEq C.Context] [DecidableEq C.Com]
    (cfg : IhatConfig C) (dummyMsg : IhatComMsg C.NfKey C.Context) (Q : ℕ)
    (A : IHAT.UnlinkAdversary (ihatTypes C)) :
    TwoStage Unit (MessagePair (IhatComMsg C.NfKey C.Context)) C.Com Bool
      (MultiCommitCont C.Com) :=
  slotHidingReduction cfg.mint.com.toCommitmentScheme dummyMsg Q
    (fun _ => ihatUnlinkHideProg cfg dummyMsg A)

/-- Multi-key PRF program for `IHAT.unlinkExperiment` (hop `H₂ → H₃`). -/
@[expose] def ihatUnlinkPrfProg [DecidableEq C.Context]
    (cfg : IhatConfig C) (dummyMsg : IhatComMsg C.NfKey C.Context) (Q : ℕ)
    (A : IHAT.UnlinkAdversary (ihatTypes C)) :
    ProbOracleComp (fun _ : MultiKeyPrfQuery (IhatDeriveArg C.Context) => C.Nullifier) Bool := do
  let coin ← ProbOracleComp.sample (ProbComp.unifFin 1)
  let b : Bool := decide (coin.val = 1)
  let (guess, _) ← (simulateState
    (ihatUnlinkSimStep cfg b
      (pure dummyMsg.nfKey)
      (fun _ => (fun r => (0, cfg.mint.com.eval dummyMsg r)) <$>
        ProbOracleComp.sample cfg.mint.com.openSample)
      (fun _ s => ProbOracleComp.sample (cfg.mint.issueProof.simProve s))
      (fun tid _ arg =>
        if tid < Q then ProbOracleComp.query ⟨tid, arg⟩
        else pure (cfg.deriveEval dummyMsg.nfKey arg))
      (fun _ s _ => some <$> ProbOracleComp.sample (cfg.redeemSys.simProve s)))
    A).run ⟨[], [], [], []⟩
  return decide (guess = b)

/-- Single-key PRF distinguisher for `IHAT.unlinkExperiment`. -/
@[expose] noncomputable def ihatUnlinkPrfDist [DecidableEq C.Context]
    [Fintype C.Nullifier] [Nonempty C.Nullifier]
    (cfg : IhatConfig C) (dummyMsg : IhatComMsg C.NfKey C.Context) (Q : ℕ)
    (A : IHAT.UnlinkAdversary (ihatTypes C)) :
    ProbOracleComp (fun _ : IhatDeriveArg C.Context => C.Nullifier) Bool :=
  multiKeyPrfReduction cfg.nfKeyGen cfg.deriveEval Q (ihatUnlinkPrfProg cfg dummyMsg Q A)

/-! ### Shared guard unpackers and monad-homomorphism naturality for `ihatUnlinkSimStep` -/

private structure RedeemGuard (cfg : IhatConfig C)
    (params : IHAT.RedeemParams (ihatTypes C)) (showIndex : ℕ) : Prop where
  validAnchors : IHAT.validAnchorSet params.anchors = true
  withinCaps : cfg.withinCaps params = true
  showIndex_lt : showIndex < params.maxShows

private lemma redeemGuard_of_eq_true {cfg : IhatConfig C}
    {params : IHAT.RedeemParams (ihatTypes C)} {showIndex : ℕ}
    (h : (IHAT.validAnchorSet params.anchors && cfg.withinCaps params &&
      decide (showIndex < params.maxShows)) = true) :
    RedeemGuard cfg params showIndex := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hval, hcaps⟩, hlt⟩
  exact ⟨hval, hcaps, hlt⟩

/-- Unpacked admissibility conditions for a `challenge` query in `ihatUnlinkSimStep`. -/
structure IhatUnlink.ChalAdm [DecidableEq C.Context] (st : IhatUnlinkSimState C)
    (ht0 ht1 : IhatSimToken C) (tid0 tid1 : ℕ) (anchors : List C.PK) (ctxRed : C.Context)
    (showIndex0 showIndex1 maxShows : ℕ) : Prop where
  /-- Both challenged tokens share the same issuance context. -/
  ctxIss_eq : ht0.ctxIss = ht1.ctxIss
  /-- The Anchor set is valid (`IHAT.validAnchorSet`). -/
  validAnchors : IHAT.validAnchorSet anchors = true
  /-- Token 0's issuer public key lies in `anchors`. -/
  pk0_mem : ht0.pk ∈ anchors
  /-- Token 1's issuer public key lies in `anchors`. -/
  pk1_mem : ht1.pk ∈ anchors
  /-- Token 0's show index is strictly below `maxShows`. -/
  show0_lt : showIndex0 < maxShows
  /-- Token 1's show index is strictly below `maxShows`. -/
  show1_lt : showIndex1 < maxShows
  /-- Token 0's `(tid0, ctxRed, showIndex0)` tuple was not previously redeemed normally. -/
  not_norm0 : (⟨tid0, ctxRed, showIndex0⟩ : IHAT.UnlinkNormRecord (ihatTypes C)) ∉ st.normQueries
  /-- Token 1's `(tid1, ctxRed, showIndex1)` tuple was not previously redeemed normally. -/
  not_norm1 : (⟨tid1, ctxRed, showIndex1⟩ : IHAT.UnlinkNormRecord (ihatTypes C)) ∉ st.normQueries
  /-- The challenge query preserves the pairwise challenge pattern. -/
  pattern : IHAT.preservesChallengePattern st.chalQueries tid0 tid1 ctxRed showIndex0 showIndex1 =
    true

open IhatUnlink

/-- Boolean admissibility predicate for a `challenge` query in `ihatUnlinkSimStep`. -/
@[expose] def IhatUnlink.chalAdmBool [DecidableEq C.Context] (st : IhatUnlinkSimState C)
    (ht0 ht1 : IhatSimToken C) (tid0 tid1 : ℕ) (anchors : List C.PK) (ctxRed : C.Context)
    (showIndex0 showIndex1 maxShows : ℕ) : Bool :=
  decide (ht0.ctxIss = ht1.ctxIss) && IHAT.validAnchorSet anchors &&
    decide (ht0.pk ∈ anchors ∧ ht1.pk ∈ anchors) &&
    decide (showIndex0 < maxShows) && decide (showIndex1 < maxShows) &&
    decide ((⟨tid0, ctxRed, showIndex0⟩ : IHAT.UnlinkNormRecord (ihatTypes C)) ∉
      st.normQueries) &&
    decide ((⟨tid1, ctxRed, showIndex1⟩ : IHAT.UnlinkNormRecord (ihatTypes C)) ∉
      st.normQueries) &&
    IHAT.preservesChallengePattern st.chalQueries tid0 tid1 ctxRed showIndex0 showIndex1

/-- Definitional rewrite folding the inline `challenge` guard into `IhatUnlink.chalAdmBool`. -/
lemma IhatUnlink.chalAdmBool_eq [DecidableEq C.Context] (st : IhatUnlinkSimState C)
    (ht0 ht1 : IhatSimToken C) (tid0 tid1 : ℕ) (anchors : List C.PK) (ctxRed : C.Context)
    (showIndex0 showIndex1 maxShows : ℕ) :
    (decide (ht0.ctxIss = ht1.ctxIss) && IHAT.validAnchorSet anchors &&
      decide (ht0.pk ∈ anchors ∧ ht1.pk ∈ anchors) &&
      decide (showIndex0 < maxShows) && decide (showIndex1 < maxShows) &&
      decide ((⟨tid0, ctxRed, showIndex0⟩ : IHAT.UnlinkNormRecord (ihatTypes C)) ∉
        st.normQueries) &&
      decide ((⟨tid1, ctxRed, showIndex1⟩ : IHAT.UnlinkNormRecord (ihatTypes C)) ∉
        st.normQueries) &&
      IHAT.preservesChallengePattern st.chalQueries tid0 tid1 ctxRed showIndex0 showIndex1) =
    chalAdmBool st ht0 ht1 tid0 tid1 anchors ctxRed showIndex0 showIndex1 maxShows := rfl

/-- Unpacks `IhatUnlink.chalAdmBool ... = true` into `IhatUnlink.ChalAdm`. -/
lemma IhatUnlink.chalAdm_of_eq_true [DecidableEq C.Context] {st : IhatUnlinkSimState C}
    {ht0 ht1 : IhatSimToken C} {tid0 tid1 : ℕ} {anchors : List C.PK} {ctxRed : C.Context}
    {showIndex0 showIndex1 maxShows : ℕ}
    (h : chalAdmBool st ht0 ht1 tid0 tid1 anchors ctxRed showIndex0 showIndex1 maxShows = true) :
    ChalAdm st ht0 ht1 tid0 tid1 anchors ctxRed showIndex0 showIndex1 maxShows := by
  simp only [chalAdmBool, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hctx, hval⟩, ⟨hp0, hp1⟩⟩, hs0⟩, hs1⟩, hn0⟩, hn1⟩, hpat⟩
  exact ⟨hctx, hval, hp0, hp1, hs0, hs1, hn0, hn1, hpat⟩

private lemma belowCap_of_lt_of_withinCap {cap : Option ℕ} {i m : ℕ}
    (hm : withinCap cap m = true) (hlt : i < m) : belowCap cap i := by
  cases cap with
  | none => trivial
  | some c =>
    simp only [withinCap, decide_eq_true_eq] at hm
    exact Nat.lt_of_lt_of_le hlt hm

/-- Application rule for `pure` in `StateT σ PMF`. -/
lemma IhatUnlink.stateT_pmf_pure {σ α : Type} (a : α) (s : σ) :
    (pure a : StateT σ PMF α) s = PMF.pure (a, s) := rfl

/-- Application rule for `bind` in `StateT σ PMF`. -/
lemma IhatUnlink.stateT_pmf_bind {σ α β : Type} (x : StateT σ PMF α)
    (f : α → StateT σ PMF β) (s : σ) :
    (x >>= f) s = (x s).bind fun p => f p.1 p.2 := rfl

/-- Application rule for `StateT.lift` in `StateT σ PMF`. -/
-- game-spelling: exempt[raw-statet-lift] (internal StateT σ PMF helper across IHAT hops)
lemma IhatUnlink.stateT_pmf_lift {σ α : Type} (m : PMF α) (s : σ) :
    (StateT.lift m : StateT σ PMF α) s = m.map (·, s) := by
  change (m.bind fun a => PMF.pure (a, s)) = _
  exact (PMF.bind_pure_comp _ _).symm

private lemma map_ihatUnlinkSimStep {m₁ m₂ : Type → Type} [Monad m₁] [Monad m₂]
    (φ : ∀ {α}, m₁ α → m₂ α)
    (hPure : ∀ {α} (a : α), φ (pure a) = pure a)
    (hBind : ∀ {α β} (x : m₁ α) (f : α → m₁ β), φ (x >>= f) = φ x >>= fun a => φ (f a))
    [DecidableEq C.Context] (cfg : IhatConfig C) (b : Bool)
    (sampleKey : m₁ C.NfKey)
    (doCommit : IhatComMsg C.NfKey C.Context → m₁ (ℕ × C.Com))
    (doIssueProve : ℕ → IhatIssueStmt C.Context C.Com → m₁ C.IssueProof)
    (doDerive : ℕ → C.NfKey → IhatDeriveArg C.Context → m₁ C.Nullifier)
    (doRedeemProve : ℕ → IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier →
      IhatRedeemAux C → m₁ (Option C.RedeemProof))
    (q : IHAT.UnlinkQuery (ihatTypes C)) (st : IhatUnlinkSimState C) :
    φ (ihatUnlinkSimStep cfg b sampleKey doCommit doIssueProve doDerive doRedeemProve q st) =
      ihatUnlinkSimStep cfg b (φ sampleKey) (fun m => φ (doCommit m))
        (fun cid s => φ (doIssueProve cid s)) (fun tid k arg => φ (doDerive tid k arg))
        (fun cid s aux => φ (doRedeemProve cid s aux)) q st := by
  cases q with
  | issueStart pk ctxIss =>
    simp only [ihatUnlinkSimStep, hBind, hPure]
  | issueFinish pid resp =>
    dsimp only [ihatUnlinkSimStep]
    cases st.pending[pid]? with
    | none => exact hPure _
    | some pend? => cases pend? with
      | none => exact hPure _
      | some pend => dsimp only; split <;> exact hPure _
  | redeem tid anchors ctxRed chal showIndex maxShows =>
    dsimp only [ihatUnlinkSimStep]
    cases st.tokens[tid]? with
    | none => exact hPure _
    | some ht =>
      dsimp only
      split
      · exact hPure _
      · split
        · exact hPure _
        · cases List.findLastMatchIdx? _ anchors with
          | none => exact hPure _
          | some idx =>
            simp only [hBind]
            exact congrArg _ (funext fun _ => congrArg _ (funext fun pf? => by
              cases pf? <;> exact hPure _))
  | challenge tid0 tid1 anchors ctxRed chal showIndex0 showIndex1 maxShows =>
    dsimp only [ihatUnlinkSimStep]
    cases st.tokens[tid0]? with
    | none => exact hPure _
    | some ht0 => cases st.tokens[tid1]? with
      | none => exact hPure _
      | some ht1 =>
        dsimp only
        split
        · exact hPure _
        · split
          · exact hPure _
          · cases List.findLastMatchIdx? _ anchors with
            | none => exact hPure _
            | some idx =>
              simp only [hBind]
              exact congrArg _ (funext fun _ => congrArg _ (funext fun pf? => by
                cases pf? <;> exact hPure _))

/-- Commutes `ProbOracleComp.runState` and `ProbComp.eval` past `ihatUnlinkSimStep`. -/
lemma IhatUnlink.runState_eval_ihatUnlinkSimStep {Query' : Type} {spec' : Query' → Type} {τ : Type}
    [DecidableEq C.Context] (O : (q : Query') → StateT τ ProbComp (spec' q))
    (cfg : IhatConfig C) (b : Bool)
    (sk : ProbOracleComp spec' C.NfKey)
    (dc : IhatComMsg C.NfKey C.Context → ProbOracleComp spec' (ℕ × C.Com))
    (di : ℕ → IhatIssueStmt C.Context C.Com → ProbOracleComp spec' C.IssueProof)
    (dd : ℕ → C.NfKey → IhatDeriveArg C.Context → ProbOracleComp spec' C.Nullifier)
    (dr : ℕ → IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier →
      IhatRedeemAux C → ProbOracleComp spec' (Option C.RedeemProof))
    (q : IHAT.UnlinkQuery (ihatTypes C)) (st : IhatUnlinkSimState C) (t : τ) :
    (((ihatUnlinkSimStep cfg b sk dc di dd dr q st).runState O).run t).eval =
      ihatUnlinkSimStep (m := StateT τ PMF) cfg b
        (fun o => ((sk.runState O).run o).eval)
        (fun m o => (((dc m).runState O).run o).eval)
        (fun cid s o => (((di cid s).runState O).run o).eval)
        (fun tid k arg o => (((dd tid k arg).runState O).run o).eval)
        (fun cid s aux o => (((dr cid s aux).runState O).run o).eval) q st t :=
  congrFun (map_ihatUnlinkSimStep (m₁ := ProbOracleComp spec') (m₂ := StateT τ PMF)
    (fun p o => ((p.runState O).run o).eval)
    (fun a => funext fun o => by
      simp only [ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure]; rfl)
    (fun x f => funext fun o => by
      simp only [ProbOracleComp.runState_bind, StateT.run_bind, ProbComp.eval_bind]; rfl)
    cfg b sk dc di dd dr q st) t

/-- Issuer signature verification predicate for an honest simulated token `ht`. -/
abbrev IhatUnlink.sigPred (cfg : IhatConfig C) (ht : IhatSimToken C) (pk : C.PK) : Bool :=
  cfg.mint.sig.verify pk (cfg.mint.tag ht.c ht.ctxIss) ht.sig

private lemma stateT_pure_elim {τ α β : Type} {P : β → τ → Prop} {a a' : α} {b b' : β} {t t' : τ}
    (hP : P b t) (h : ((a', b'), t') ∈ ((pure (a, b) : StateT τ PMF (α × β)) t).support) :
    P b' t' := by
  simp only [stateT_pmf_pure] at h
  supp_cases h
  exact hP

/-- Case-split invariant preservation lemma for `ihatUnlinkSimStep` over `StateT τ PMF`. -/
lemma IhatUnlink.ihatUnlinkSimStep_stateT_preserve {τ : Type} [DecidableEq C.Context]
    (cfg : IhatConfig C) (b : Bool) (P : IhatUnlinkSimState C → τ → Prop)
    {sk : StateT τ PMF C.NfKey}
    {dc : IhatComMsg C.NfKey C.Context → StateT τ PMF (ℕ × C.Com)}
    {di : ℕ → IhatIssueStmt C.Context C.Com → StateT τ PMF C.IssueProof}
    {dd : ℕ → C.NfKey → IhatDeriveArg C.Context → StateT τ PMF C.Nullifier}
    {dr : ℕ → IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier →
      IhatRedeemAux C → StateT τ PMF (Option C.RedeemProof)}
    {q : IHAT.UnlinkQuery (ihatTypes C)} {st st' : IhatUnlinkSimState C} {t t' : τ}
    {res : IHAT.unlinkReply (ihatTypes C) q} (hP : P st t)
    (hsupp : ((res, st'), t') ∈ (ihatUnlinkSimStep cfg b sk dc di dd dr q st t).support)
    (hStart : ∀ pk ctxIss k t₁ cid c t₂ pf t₃, (k, t₁) ∈ (sk t).support →
      ((cid, c), t₂) ∈ (dc ⟨k, ctxIss⟩ t₁).support → (pf, t₃) ∈ (di cid ⟨ctxIss, c⟩ t₂).support →
      P { st with pending := st.pending ++ [some ⟨cid, pk, ctxIss, k, c⟩] } t₃)
    (hFin : ∀ pid resp pend, st.pending[pid]? = some (some pend) →
      (cfg.mint.sig.verify pend.pk (cfg.mint.tag pend.c pend.ctxIss) resp = true →
        P { st with
            pending := st.pending.set pid none,
            tokens := st.tokens ++ [⟨pend.cid, pend.pk, pend.ctxIss, pend.nfKey, pend.c, resp⟩] }
          t) ∧
      (cfg.mint.sig.verify pend.pk (cfg.mint.tag pend.c pend.ctxIss) resp = false →
        P { st with pending := st.pending.set pid none } t))
    (hRed : ∀ tid anchors ctxRed chal showIndex maxShows ht idx nf t₁ pf? t₂,
      st.tokens[tid]? = some ht →
      IHAT.collidesWithChallenge st.chalQueries tid ctxRed showIndex = false →
      (nf, t₁) ∈ (dd tid ht.nfKey ⟨ctxRed, showIndex⟩ t).support →
      (pf?, t₂) ∈ (dr ht.cid (IhatRedeemStmt.ofParams ⟨anchors, ht.ctxIss, ctxRed, chal, maxShows⟩
        nf) ⟨idx, showIndex, ht.sig⟩ t₁).support →
      (pf? = none → P st t₂) ∧
      (∀ pf, pf? = some pf →
        P { st with normQueries := ⟨tid, ctxRed, showIndex⟩ :: st.normQueries } t₂))
    (hChal : ∀ tid0 tid1 anchors ctxRed chal showIndex0 showIndex1 maxShows ht0 ht1,
      st.tokens[tid0]? = some ht0 → st.tokens[tid1]? = some ht1 →
      ChalAdm st ht0 ht1 tid0 tid1 anchors ctxRed showIndex0 showIndex1 maxShows →
      let stC := { st with
        chalQueries := ⟨tid0, tid1, ctxRed, showIndex0, showIndex1⟩ :: st.chalQueries }
      P stC t ∧ ∀ idx nf t₁ pf? t₂,
        (nf, t₁) ∈ (dd (if b then tid1 else tid0) (if b then ht1 else ht0).nfKey
          ⟨ctxRed, if b then showIndex1 else showIndex0⟩ t).support →
        (pf?, t₂) ∈ (dr (if b then ht1 else ht0).cid
          (IhatRedeemStmt.ofParams ⟨anchors, ht0.ctxIss, ctxRed, chal, maxShows⟩ nf)
          ⟨idx, if b then showIndex1 else showIndex0, (if b then ht1 else ht0).sig⟩ t₁).support →
        P stC t₂) :
    P st' t' := by
  cases q with
  | issueStart pk ctxIss =>
    simp only [ihatUnlinkSimStep, stateT_pmf_bind, stateT_pmf_pure, pmf_norm] at hsupp
    supp_cases hsupp with ⟨⟨k, t₁⟩, h1, ⟨⟨cid, c⟩, t₂⟩, h2, ⟨pf, t₃⟩, h3, ⟨rfl, rfl⟩, rfl⟩
    exact hStart pk ctxIss k t₁ cid c t₂ pf t' h1 h2 h3
  | issueFinish pid resp =>
    dsimp only [ihatUnlinkSimStep] at hsupp
    rcases hp : st.pending[pid]? with _ | _ | pend
    · exact stateT_pure_elim hP (by simpa only [hp] using hsupp)
    · exact stateT_pure_elim hP (by simpa only [hp] using hsupp)
    · simp only [hp] at hsupp
      cases hv : cfg.mint.sig.verify pend.pk (cfg.mint.tag pend.c pend.ctxIss) resp
      · exact stateT_pure_elim ((hFin pid resp pend hp).2 hv)
          (by simpa only [hv, Bool.false_eq_true, ↓reduceIte] using hsupp)
      · exact stateT_pure_elim ((hFin pid resp pend hp).1 hv)
          (by simpa only [hv, ↓reduceIte] using hsupp)
  | redeem tid anchors ctxRed chal showIndex maxShows =>
    dsimp only [ihatUnlinkSimStep] at hsupp
    cases htok : st.tokens[tid]? with
    | none => exact stateT_pure_elim hP (by simpa only [htok] using hsupp)
    | some ht =>
      simp only [htok] at hsupp
      cases hcol : IHAT.collidesWithChallenge st.chalQueries tid ctxRed showIndex with
      | true => exact stateT_pure_elim hP (by simpa only [hcol, ↓reduceIte] using hsupp)
      | false =>
        simp only [hcol, Bool.false_eq_true, ↓reduceIte] at hsupp
        split at hsupp
        · exact stateT_pure_elim hP hsupp
        · cases hidx : List.findLastMatchIdx? (sigPred cfg ht) anchors with
          | none => exact stateT_pure_elim hP (by simpa only [hidx] using hsupp)
          | some idx =>
            simp only [hidx, stateT_pmf_bind, pmf_norm] at hsupp
            supp_cases hsupp with ⟨⟨nf, t₁⟩, h1, ⟨pf?, t₂⟩, h2, h3⟩
            have hR := hRed tid anchors ctxRed chal showIndex maxShows ht idx nf t₁ pf? t₂
              htok hcol h1 h2
            cases pf?
            · exact stateT_pure_elim (hR.1 rfl) h3
            · exact stateT_pure_elim (hR.2 _ rfl) h3
  | challenge tid0 tid1 anchors ctxRed chal showIndex0 showIndex1 maxShows =>
    dsimp only [ihatUnlinkSimStep] at hsupp
    cases h0 : st.tokens[tid0]? with
    | none => exact stateT_pure_elim hP (by simpa only [h0] using hsupp)
    | some ht0 => cases h1 : st.tokens[tid1]? with
      | none => exact stateT_pure_elim hP (by simpa only [h0, h1] using hsupp)
      | some ht1 =>
        simp only [h0, h1, chalAdmBool_eq] at hsupp
        cases hadm : chalAdmBool st ht0 ht1 tid0 tid1 anchors ctxRed showIndex0 showIndex1 maxShows
        · exact stateT_pure_elim hP (by simpa only [hadm, Bool.not_false, ↓reduceIte] using hsupp)
        · simp only [hadm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hsupp
          have hC := hChal tid0 tid1 anchors ctxRed chal showIndex0 showIndex1 maxShows ht0 ht1
            h0 h1 (chalAdm_of_eq_true hadm)
          split at hsupp
          · exact stateT_pure_elim hC.1 hsupp
          · cases hidx : List.findLastMatchIdx? (sigPred cfg (if b then ht1 else ht0)) anchors with
            | none => exact stateT_pure_elim hC.1 (by simpa only [hidx] using hsupp)
            | some idx =>
              simp only [hidx, stateT_pmf_bind, pmf_norm] at hsupp
              supp_cases hsupp with ⟨⟨nf, t₁⟩, hd, ⟨pf?, t₂⟩, hr, hpost⟩
              cases pf? <;> exact stateT_pure_elim (hC.2 idx nf t₁ _ t₂ hd hr) hpost

/-! ### Query-bound and domain-restriction certificates -/

private lemma ihatUnlinkSimStep_isQueryBounded {Query' : Type} {spec' : Query' → Type}
    [DecidableEq C.Context] (cfg : IhatConfig C) (b : Bool)
    {sampleKey : ProbOracleComp spec' C.NfKey}
    {doCommit : IhatComMsg C.NfKey C.Context → ProbOracleComp spec' (ℕ × C.Com)}
    {doIssueProve : ℕ → IhatIssueStmt C.Context C.Com → ProbOracleComp spec' C.IssueProof}
    {doDerive : ℕ → C.NfKey → IhatDeriveArg C.Context → ProbOracleComp spec' C.Nullifier}
    {doRedeemProve : ℕ → IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier →
      IhatRedeemAux C → ProbOracleComp spec' (Option C.RedeemProof)}
    {k₁ k₂ k₃ k₄ k₅ k : ℕ}
    (hs : sampleKey.IsQueryBounded k₁)
    (hc : ∀ m, (doCommit m).IsQueryBounded k₂)
    (hi : ∀ cid s, (doIssueProve cid s).IsQueryBounded k₃)
    (hd : ∀ tid nfKey arg, (doDerive tid nfKey arg).IsQueryBounded k₄)
    (hr : ∀ cid s aux, (doRedeemProve cid s aux).IsQueryBounded k₅)
    (hiss : k₁ + k₂ + k₃ ≤ k) (hred : k₄ + k₅ ≤ k)
    (q : IHAT.UnlinkQuery (ihatTypes C)) (st : IhatUnlinkSimState C) :
    (ihatUnlinkSimStep cfg b sampleKey doCommit doIssueProve doDerive doRedeemProve q
      st).IsQueryBounded k := by
  cases q with
  | issueStart pk ctxIss =>
    exact (hs.bind fun _ => (hc _).bind fun _ => (hi _ _).bind_pure).mono (by omega)
  | issueFinish pid resp =>
    dsimp only [ihatUnlinkSimStep]
    cases st.pending[pid]? with
    | none => exact .pure _ k
    | some pend? => cases pend? with
      | none => exact .pure _ k
      | some pend => dsimp only; split <;> exact .pure _ k
  | redeem tid anchors ctxRed chal showIndex maxShows =>
    dsimp only [ihatUnlinkSimStep]
    cases st.tokens[tid]? with
    | none => exact .pure _ k
    | some ht =>
      dsimp only
      split
      · exact .pure _ k
      · split
        · exact .pure _ k
        · cases List.findLastMatchIdx? _ anchors with
          | none => exact .pure _ k
          | some idx =>
            refine ((hd _ _ _).bind fun _ => (hr _ _ _).bind_zero_right fun pf? => ?_).mono hred
            cases pf? <;> exact .pure _ 0
  | challenge tid0 tid1 anchors ctxRed chal showIndex0 showIndex1 maxShows =>
    dsimp only [ihatUnlinkSimStep]
    cases st.tokens[tid0]? with
    | none => exact .pure _ k
    | some ht0 => cases st.tokens[tid1]? with
      | none => exact .pure _ k
      | some ht1 =>
        dsimp only
        split
        · exact .pure _ k
        · split
          · exact .pure _ k
          · cases List.findLastMatchIdx? _ anchors with
            | none => exact .pure _ k
            | some idx =>
              refine ((hd _ _ _).bind fun _ => (hr _ _ _).bind_zero_right fun pf? => ?_).mono hred
              cases pf? <;> exact .pure _ 0

/-- `ihatUnlinkZKDist` makes at most `2 * Q` queries to `IhatZKSpec` for any `Q`-query adversary. -/
theorem ihatUnlinkZKDist_queryBound [DecidableEq C.Context]
    (cfg : IhatConfig C) (A : IHAT.UnlinkAdversary (ihatTypes C)) {Q : ℕ}
    (hQ : A.IsQueryBounded Q) :
    (ihatUnlinkZKDist cfg A).IsQueryBounded (2 * Q) := by
  refine ProbOracleComp.isCostBounded_sample_bind fun coin => ?_
  refine (ProbOracleComp.simulateState_isQueryBounded _ (k := 2) (fun q st =>
    ihatUnlinkSimStep_isQueryBounded cfg _ (k₁ := 0) (k₂ := 1) (k₃ := 1) (k₄ := 0) (k₅ := 1)
      (ProbOracleComp.IsQueryBounded.sample _)
      (fun _ => ProbOracleComp.IsQueryBounded.query _)
      (fun _ _ => (ProbOracleComp.IsQueryBounded.query _).bind_zero_right fun pf? => by
        cases pf? with
        | none => exact ProbOracleComp.IsQueryBounded.sample _
        | some x => cases x with
          | inl pf => exact .pure pf 0
          | inr _ => exact ProbOracleComp.IsQueryBounded.sample _)
      (fun _ _ _ => .pure _ 0)
      (fun _ _ _ => (ProbOracleComp.IsQueryBounded.query _).bind_zero_right fun pf? => by
        cases pf? with
        | none => exact .pure none 0
        | some x => cases x with
          | inl _ => exact .pure none 0
          | inr pf => exact .pure (some pf) 0)
      (by omega) (by omega) q st) hQ _).bind_pure

/-- `ihatUnlinkHideProg` makes at most `Q` commitment queries for any `Q`-query adversary. -/
theorem ihatUnlinkHideProg_queryBound [DecidableEq C.Context]
    (cfg : IhatConfig C) (dummyMsg : IhatComMsg C.NfKey C.Context)
    (A : IHAT.UnlinkAdversary (ihatTypes C)) {Q : ℕ} (hQ : A.IsQueryBounded Q) :
    (ihatUnlinkHideProg cfg dummyMsg A).IsQueryBounded Q := by
  refine ProbOracleComp.isCostBounded_sample_bind fun coin => ?_
  rw [← Nat.one_mul Q]
  refine (ProbOracleComp.simulateState_isQueryBounded _ (k := 1) (fun q st =>
    ihatUnlinkSimStep_isQueryBounded cfg _ (k₁ := 0) (k₂ := 1) (k₃ := 0) (k₄ := 0) (k₅ := 0)
      (ProbOracleComp.IsQueryBounded.sample _)
      (fun _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (ProbOracleComp.IsQueryBounded.query _))
      (fun _ _ => ProbOracleComp.IsQueryBounded.sample _)
      (fun _ _ _ => .pure _ 0)
      (fun _ _ _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (ProbOracleComp.IsQueryBounded.sample _))
      (by omega) (by omega) q st) hQ _).bind_pure

private lemma ihatUnlinkPrfProg_queryBound [DecidableEq C.Context]
    (cfg : IhatConfig C) (dummyMsg : IhatComMsg C.NfKey C.Context)
    (A : IHAT.UnlinkAdversary (ihatTypes C)) {Q : ℕ} (hQ : A.IsQueryBounded Q) :
    (ihatUnlinkPrfProg cfg dummyMsg Q A).IsQueryBounded Q := by
  refine ProbOracleComp.isCostBounded_sample_bind fun coin => ?_
  rw [← Nat.one_mul Q]
  refine (ProbOracleComp.simulateState_isQueryBounded _ (k := 1) (fun q st =>
    ihatUnlinkSimStep_isQueryBounded cfg _ (k₁ := 0) (k₂ := 0) (k₃ := 0) (k₄ := 1) (k₅ := 0)
      (.pure _ 0)
      (fun _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (ProbOracleComp.IsQueryBounded.sample _))
      (fun _ _ => ProbOracleComp.IsQueryBounded.sample _)
      (fun tid _ _ => by
        split
        · exact ProbOracleComp.IsQueryBounded.query _
        · exact .pure _ 1)
      (fun _ _ _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (ProbOracleComp.IsQueryBounded.sample _))
      (by omega) (by omega) q st) hQ _).bind_pure

/-- `ihatUnlinkPrfDist` makes at most `Q` PRF queries for any `Q`-query adversary. -/
theorem ihatUnlinkPrfDist_queryBound [DecidableEq C.Context]
    [Fintype C.Nullifier] [Nonempty C.Nullifier]
    (cfg : IhatConfig C) (dummyMsg : IhatComMsg C.NfKey C.Context)
    (A : IHAT.UnlinkAdversary (ihatTypes C)) {Q : ℕ} (hQ : A.IsQueryBounded Q) :
    (ihatUnlinkPrfDist cfg dummyMsg Q A).IsQueryBounded Q :=
  PRF.multiKeyPrfReduction_queryBound cfg.nfKeyGen cfg.deriveEval Q
    (ihatUnlinkPrfProg_queryBound cfg dummyMsg A hQ)

private lemma ihatUnlinkSimStep_queriesSatisfy_derive {Query' : Type} {spec' : Query' → Type}
    [DecidableEq C.Context] {p : Query' → Prop} (cfg : IhatConfig C) (b : Bool)
    {sampleKey : ProbOracleComp spec' C.NfKey}
    {doCommit : IhatComMsg C.NfKey C.Context → ProbOracleComp spec' (ℕ × C.Com)}
    {doIssueProve : ℕ → IhatIssueStmt C.Context C.Com → ProbOracleComp spec' C.IssueProof}
    {doDerive : ℕ → C.NfKey → IhatDeriveArg C.Context → ProbOracleComp spec' C.Nullifier}
    {doRedeemProve : ℕ → IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier →
      IhatRedeemAux C → ProbOracleComp spec' (Option C.RedeemProof)}
    (hs : sampleKey.QueriesSatisfy p) (hc : ∀ m, (doCommit m).QueriesSatisfy p)
    (hi : ∀ cid s, (doIssueProve cid s).QueriesSatisfy p)
    (hd : ∀ tid nfKey arg, belowCap cfg.maxShowsCap arg.showIndex →
      (doDerive tid nfKey arg).QueriesSatisfy p)
    (hr : ∀ cid s aux, (doRedeemProve cid s aux).QueriesSatisfy p)
    (q : IHAT.UnlinkQuery (ihatTypes C)) (st : IhatUnlinkSimState C) :
    (ihatUnlinkSimStep cfg b sampleKey doCommit doIssueProve doDerive doRedeemProve q
      st).QueriesSatisfy p := by
  have hret : ∀ {α} (a : α), (pure a : ProbOracleComp spec' α).QueriesSatisfy p :=
    fun a => OracleComp.QueriesSatisfy.pure a
  cases q with
  | issueStart pk ctxIss =>
    exact hs.bind fun _ => (hc _).bind fun _ => (hi _ _).bind fun _ => hret _
  | issueFinish pid resp =>
    dsimp only [ihatUnlinkSimStep]
    split
    · split <;> exact hret _
    · exact hret _
  | redeem tid anchors ctxRed chal showIndex maxShows =>
    dsimp only [ihatUnlinkSimStep]
    split
    · exact hret _
    · rename_i ht _
      split
      · exact hret _
      · cases hok : (IHAT.validAnchorSet anchors &&
            cfg.withinCaps ⟨anchors, ht.ctxIss, ctxRed, chal, maxShows⟩ &&
            decide (showIndex < maxShows)) with
        | false => simp only [Bool.not_false, ↓reduceIte]; exact hret _
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hg := redeemGuard_of_eq_true hok
          cases List.findLastMatchIdx? _ anchors with
          | none => exact hret _
          | some idx =>
            have hbc := belowCap_of_lt_of_withinCap
              (Bool.and_eq_true _ _ |>.mp hg.withinCaps).1 hg.showIndex_lt
            exact (hd _ _ _ hbc).bind fun _ => (hr _ _ _).bind fun pf? => by
              cases pf? <;> exact hret _
  | challenge tid0 tid1 anchors ctxRed chal showIndex0 showIndex1 maxShows =>
    dsimp only [ihatUnlinkSimStep]
    split
    · rename_i ht0 ht1 _ _
      rw [chalAdmBool_eq]
      cases hadm : chalAdmBool st ht0 ht1 tid0 tid1 anchors ctxRed showIndex0 showIndex1 maxShows
      · simp only [Bool.not_false, ↓reduceIte]; exact hret _
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have ha := chalAdm_of_eq_true hadm
        cases hcaps : cfg.withinCaps ⟨anchors, ht0.ctxIss, ctxRed, chal, maxShows⟩ with
        | false => simp only [Bool.not_false, ↓reduceIte]; exact hret _
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hlt : (if b then showIndex1 else showIndex0) < maxShows := by
            cases b <;> [exact ha.show0_lt; exact ha.show1_lt]
          cases List.findLastMatchIdx? _ anchors with
          | none => exact hret _
          | some idx =>
            have hbc := belowCap_of_lt_of_withinCap (Bool.and_eq_true _ _ |>.mp hcaps).1 hlt
            exact (hd _ _ _ hbc).bind fun _ => (hr _ _ _).bind fun pf? => by
              cases pf? <;> exact hret _
    · exact hret _

/-- Generalized query-predicate certificate for `ihatUnlinkPrfProg`: every PRF query has
`q.slot < Q` and `belowCap cfg.maxShowsCap q.input.showIndex`. -/
lemma IhatUnlink.ihatUnlinkPrfProg_queriesSatisfy_gen [DecidableEq C.Context]
    (cfg : IhatConfig C) (dummyMsg : IhatComMsg C.NfKey C.Context) (Q : ℕ)
    (A : IHAT.UnlinkAdversary (ihatTypes C)) :
    (ihatUnlinkPrfProg cfg dummyMsg Q A).QueriesSatisfy
      (fun q => q.slot < Q ∧ belowCap cfg.maxShowsCap q.input.showIndex) := by
  refine (ProbOracleComp.QueriesSatisfy.sample _).bind fun coin => ?_
  refine (ProbOracleComp.simulateState_queriesSatisfy _ (fun q st =>
    ihatUnlinkSimStep_queriesSatisfy_derive cfg _
      (OracleComp.QueriesSatisfy.pure _)
      (fun _ =>
        (OracleComp.queriesSatisfy_map_iff _ _).mpr (ProbOracleComp.QueriesSatisfy.sample _))
      (fun _ _ => ProbOracleComp.QueriesSatisfy.sample _)
      (fun tid _ arg hbc => by
        split
        · rename_i hlt; exact ProbOracleComp.QueriesSatisfy.query ⟨hlt, hbc⟩
        · exact OracleComp.QueriesSatisfy.pure _)
      (fun _ _ _ =>
        (OracleComp.queriesSatisfy_map_iff _ _).mpr (ProbOracleComp.QueriesSatisfy.sample _))
      q st) A _).bind fun _ => OracleComp.QueriesSatisfy.pure _

/-- Every PRF query made by `ihatUnlinkPrfDist` has `showIndex` strictly below `cfg.maxShowsCap`,
so finite-domain PRF bounds apply to `IhatDeriveArg` whenever `cfg.maxShowsCap` is finite. -/
theorem ihatUnlinkPrfDist_queriesSatisfy [DecidableEq C.Context]
    [Fintype C.Nullifier] [Nonempty C.Nullifier]
    (cfg : IhatConfig C) (dummyMsg : IhatComMsg C.NfKey C.Context) (Q : ℕ)
    (A : IHAT.UnlinkAdversary (ihatTypes C)) :
    (ihatUnlinkPrfDist cfg dummyMsg Q A).QueriesSatisfy
      (fun arg => belowCap cfg.maxShowsCap arg.showIndex) :=
  PRF.multiKeyPrfReduction_queriesSatisfy cfg.nfKeyGen cfg.deriveEval Q
    ((ihatUnlinkPrfProg_queriesSatisfy_gen cfg dummyMsg Q A).mono fun _ h => h.2)

/-! ### Coin-flip bit-guessing helper -/

/-- Hidden-bit guessing game wrapper for a Boolean-indexed family of games. -/
@[expose] noncomputable def IhatUnlink.bitGame (g : Bool → Game) : Game :=
  (PMF.uniformOfFintype Bool).bind fun b => (g b).map fun guess => guess == b

private example : IhatUnlink.bitGame (fun b => PMF.pure b) = PMF.pure true := by
  simp only [IhatUnlink.bitGame, PMF.pure_map, beq_self_eq_true, PMF.bind_const]

/-- Rewrites the `ProbComp.unifFin 1` coin flip in `IHAT-UNLINK` reductions as `bitGame`. -/
lemma IhatUnlink.eval_coinFlip_eq_bitGame (g : Bool → Game) :
    (ProbComp.unifFin 1).eval.bind (fun coin =>
      (g (decide (coin.val = 1))).map fun guess => decide (guess = decide (coin.val = 1))) =
      bitGame g := by
  have hdec (a b : Bool) : decide (a = b) = (a == b) := by cases a <;> cases b <;> rfl
  ext r
  simp only [bitGame, hdec, ProbComp.eval_unifFin, PMF.bind_apply, tsum_fintype,
    Fin.sum_univ_succ, Fin.sum_univ_zero, Fintype.sum_bool, PMF.uniformOfFintype_apply,
    Fintype.card_fin, Fintype.card_bool, Fin.val_zero, Fin.val_succ, zero_add,
    Nat.zero_ne_one, decide_false, decide_true, show (1 + 1 : ℕ) = 2 from rfl, add_comm]

/-! ### Hop 1 (`H₀ → H₁`): Secret-opening zero-knowledge -/

private abbrev ZKOps (C : IhatCarriers) : Type := List (IhatComMsg C.NfKey C.Context × C.Opening)

private structure ZKState (C : IhatCarriers) where
  sim : IhatUnlinkSimState C
  openings : ZKOps C

private def zkHandler [DecidableEq C.Context] (cfg : IhatConfig C) (b : Bool) :
    (q : IHAT.UnlinkQuery (ihatTypes C)) →
      StateT (IhatUnlinkSimState C) (ProbOracleComp (IhatZKSpec C))
        (IHAT.unlinkReply (ihatTypes C) q) :=
  ihatUnlinkSimStep cfg b
    (ProbOracleComp.sample cfg.nfKeyGen)
    (fun m => ProbOracleComp.query (SecretOpeningZKQuery.commit m))
    (fun cid s => do
      match ← ProbOracleComp.query (SecretOpeningZKQuery.prove [cid] (.inl s) (.inl ())) with
      | some (.inl pf) => return pf
      | _ => ProbOracleComp.sample (cfg.mint.issueProof.simProve s))
    (fun _ k arg => pure (cfg.deriveEval k arg))
    (fun cid s aux => do
      match ← ProbOracleComp.query (SecretOpeningZKQuery.prove [cid] (.inr s) (.inr aux)) with
      | some (.inr pf) => return some pf
      | _ => return none)

private noncomputable def zkJointOracle [DecidableEq C.Context] (cfg : IhatConfig C)
    (useSim b : Bool) (q : IHAT.UnlinkQuery (ihatTypes C)) (z : ZKState C) :
    PMF (IHAT.unlinkReply (ihatTypes C) q × ZKState C) :=
  ((((zkHandler cfg b q).run z.sim).runState
      (secretOpeningZKOracle cfg.mint.com (ihatCombinedSys cfg) ihatMkWit useSim)).run
        z.openings).eval.map fun ⟨⟨r, s'⟩, ops'⟩ => (r, ⟨s', ops'⟩)

private noncomputable def zkSimOracle [DecidableEq C.Context] (cfg : IhatConfig C)
    (useSim b : Bool) (q : IHAT.UnlinkQuery (ihatTypes C)) (st : IhatUnlinkSimState C) :
    StateT (ZKOps C) PMF (IHAT.unlinkReply (ihatTypes C) q × IhatUnlinkSimState C) :=
  let O := secretOpeningZKOracle cfg.mint.com (ihatCombinedSys cfg) ihatMkWit useSim
  ihatUnlinkSimStep (m := StateT (ZKOps C) PMF) cfg b
    (StateT.lift cfg.nfKeyGen.eval)
    (fun m o => (O (.commit m) o).eval)
    (fun cid s o => ((O (.prove [cid] (.inl s) (.inl ())) o).eval).bind fun ⟨pf?, o'⟩ =>
      match pf? with
      | some (.inl pf) => PMF.pure (pf, o')
      | _ => (cfg.mint.issueProof.simProve s).eval.map (·, o'))
    (fun _ k arg => pure (cfg.deriveEval k arg))
    (fun cid s aux o => ((O (.prove [cid] (.inr s) (.inr aux)) o).eval).map fun ⟨pf?, o'⟩ =>
      match pf? with
      | some (.inr pf) => (some pf, o')
      | _ => (none, o'))
    q st

private lemma zkJointOracle_eq_simStep [DecidableEq C.Context] (cfg : IhatConfig C)
    (useSim b : Bool) (q : IHAT.UnlinkQuery (ihatTypes C)) (z : ZKState C) :
    zkJointOracle cfg useSim b q z =
      (zkSimOracle cfg useSim b q z.sim z.openings).map fun ⟨⟨r, s'⟩, o'⟩ => (r, ⟨s', o'⟩) := by
  let O := secretOpeningZKOracle cfg.mint.com (ihatCombinedSys cfg) ihatMkWit useSim
  let di : ℕ → IhatIssueStmt C.Context C.Com → ProbOracleComp (IhatZKSpec C) C.IssueProof :=
    fun cid s => do
      match ← ProbOracleComp.query (SecretOpeningZKQuery.prove [cid] (.inl s) (.inl ())) with
      | some (.inl pf) => return pf
      | _ => ProbOracleComp.sample (cfg.mint.issueProof.simProve s)
  let dr : ℕ → IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier → IhatRedeemAux C →
      ProbOracleComp (IhatZKSpec C) (Option C.RedeemProof) :=
    fun cid s aux => do
      match ← ProbOracleComp.query (SecretOpeningZKQuery.prove [cid] (.inr s) (.inr aux)) with
      | some (.inr pf) => return some pf
      | _ => return none
  have hnat := runState_eval_ihatUnlinkSimStep O cfg b (ProbOracleComp.sample cfg.nfKeyGen)
    (fun m => ProbOracleComp.query (SecretOpeningZKQuery.commit m)) di
    (fun _ k arg => pure (cfg.deriveEval k arg)) dr q z.sim z.openings
  dsimp only [zkJointOracle, zkHandler]
  refine congrArg (PMF.map
    fun (x : (IHAT.unlinkReply (ihatTypes C) q × IhatUnlinkSimState C) × ZKOps C) =>
      match x with | ⟨⟨r, s'⟩, o'⟩ => (r, (⟨s', o'⟩ : ZKState C))) (hnat.trans ?_)
  dsimp only [zkSimOracle]
  refine congrFun (congrFun (congrFun ?_ q) z.sim) z.openings
  congr 1
  · funext o
    simp only [ProbOracleComp.runState_sample, StateT.run_lift, StateT.lift, pmf_norm]
  · funext m o
    simp only [ProbOracleComp.runState_query]
    rfl
  · funext cid s o
    simp only [di, ProbOracleComp.runState_bind, ProbOracleComp.runState_query, StateT.run_bind,
      ProbComp.eval_bind]
    refine congrArg _ (funext fun ⟨pf?, o'⟩ => ?_)
    cases pf? with
    | none => simp only [ProbOracleComp.runState_sample, StateT.run_lift, PMF.map,
        Function.comp_def, pmf_norm]
    | some x => cases x with
      | inl pf => simp only [ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure]
      | inr _ => simp only [ProbOracleComp.runState_sample, StateT.run_lift, PMF.map,
          Function.comp_def, pmf_norm]
  · funext cid s aux o
    simp only [dr, ProbOracleComp.runState_bind, ProbOracleComp.runState_query, StateT.run_bind,
      ProbComp.eval_bind, PMF.map, Function.comp_def]
    refine congrArg _ (funext fun ⟨pf?, o'⟩ => ?_)
    cases pf? with
    | none => simp only [ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure]
    | some x => cases x <;>
        simp only [ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure]

private structure ZKInv (cfg : IhatConfig C) (z : ZKState C) : Prop where
  pending_ok : ∀ o ∈ z.sim.pending, ∀ p, o = some p →
    ∃ r, z.openings[p.cid]? = some (⟨p.nfKey, p.ctxIss⟩, r) ∧
      cfg.mint.com.eval ⟨p.nfKey, p.ctxIss⟩ r = p.c
  tokens_ok : ∀ ht ∈ z.sim.tokens,
    ∃ r, z.openings[ht.cid]? = some (⟨ht.nfKey, ht.ctxIss⟩, r) ∧
      cfg.mint.com.eval ⟨ht.nfKey, ht.ctxIss⟩ r = ht.c

private lemma zkOracle_issueProve_eval (cfg : IhatConfig C) (useSim : Bool) (ops : ZKOps C)
    (nfKey : C.NfKey) (ctxIss : C.Context) (r : C.Opening) :
    let c := cfg.mint.com.eval ⟨nfKey, ctxIss⟩ r
    let ops' := ops ++ [(⟨nfKey, ctxIss⟩, r)]
    (secretOpeningZKOracle cfg.mint.com (ihatCombinedSys cfg) ihatMkWit useSim
      (.prove [ops.length] (.inl ⟨ctxIss, c⟩) (.inl ())) ops').eval =
      ((if useSim then cfg.mint.issueProof.simProve ⟨ctxIss, c⟩
        else cfg.mint.issueProof.prove ⟨ctxIss, c⟩ ⟨nfKey, r⟩).eval).map
        fun pf => (some (Sum.inl pf), ops') := by
  intro c ops'
  have hrel : cfg.mint.issueProof.rel ⟨ctxIss, c⟩ ⟨nfKey, r⟩ :=
    (cfg.issueRel_iff _ _).mpr (by
      cases cfg.proofFreeIssue <;> simp only [IhatIssueRel, ↓reduceIte, Bool.false_eq_true, c])
  simp only [secretOpeningZKOracle, List.mapM_cons, List.mapM_nil, ops',
    List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, ihatMkWit, ihatCombinedSys,
    PresentationSystem.sum, hrel, ↓reduceIte]
  cases useSim <;> simp only [Bool.false_eq_true, ↓reduceIte, pmf_norm]

private lemma zkOracle_redeemProve_eval (cfg : IhatConfig C) (useSim : Bool) (ops : ZKOps C)
    {cid idx showIndex : ℕ} {nfKey : C.NfKey} {ctxIss : C.Context} {r : C.Opening} {sig : C.Sig}
    {params : IHAT.RedeemParams (ihatTypes C)}
    (hget : ops[cid]? = some (⟨nfKey, ctxIss⟩, r)) (hctx : params.ctxIss = ctxIss)
    (hg : RedeemGuard cfg params showIndex)
    (hidx : List.findLastMatchIdx? (fun pk =>
      cfg.mint.sig.verify pk (cfg.mint.tag (cfg.mint.com.eval ⟨nfKey, ctxIss⟩ r) ctxIss) sig)
      params.anchors = some idx) :
    let nf := cfg.deriveEval nfKey ⟨params.ctxRed, showIndex⟩
    let stmt := IhatRedeemStmt.ofParams params nf
    let wit : IhatRedeemWit C.NfKey C.Opening C.Sig := ⟨idx, nfKey, r, showIndex, sig⟩
    (secretOpeningZKOracle cfg.mint.com (ihatCombinedSys cfg) ihatMkWit useSim
      (.prove [cid] (.inr stmt) (.inr ⟨idx, showIndex, sig⟩)) ops).eval =
      ((if useSim then cfg.redeemSys.simProve stmt else cfg.redeemSys.prove stmt wit).eval).map
        fun pf => (some (Sum.inr pf), ops) := by
  intro nf stmt wit
  obtain ⟨hi, hsig, _⟩ := List.findLastMatchIdx?_eq_some_iff.mp hidx
  have hcaps := Bool.and_eq_true _ _ |>.mp hg.withinCaps
  have hrel : cfg.redeemSys.rel stmt wit :=
    (cfg.redeemRel_iff _ _).mpr ⟨hg.validAnchors, hcaps.1, hcaps.2, hi, hg.showIndex_lt, rfl, by
      simpa only [stmt, IhatRedeemStmt.ofParams, hctx] using hsig⟩
  simp only [secretOpeningZKOracle, List.mapM_cons, List.mapM_nil, hget, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def, ihatMkWit, ihatCombinedSys, PresentationSystem.sum,
    show cfg.redeemSys.rel stmt ⟨idx, nfKey, r, showIndex, sig⟩ from hrel, ↓reduceIte]
  cases useSim <;> simp only [Bool.false_eq_true, ↓reduceIte, pmf_norm, wit]

private lemma zkOracle_prove_ops_eq (cfg : IhatConfig C) (useSim : Bool)
    (handles : List ℕ) (s : IhatZKStmt C) (aux : IhatZKAux C) (ops ops' : ZKOps C)
    (pf? : Option (IhatZKProof C))
    (h : (pf?, ops') ∈ (secretOpeningZKOracle cfg.mint.com (ihatCombinedSys cfg) ihatMkWit useSim
      (.prove handles s aux) ops).eval.support) : ops' = ops := by
  dsimp only [secretOpeningZKOracle] at h
  split at h
  · supp_cases h; rfl
  · split at h <;> supp_cases h <;> rfl

private lemma zkOracle_commit_eval (cfg : IhatConfig C) (useSim : Bool) (ops : ZKOps C)
    (m : IhatComMsg C.NfKey C.Context) :
    (secretOpeningZKOracle cfg.mint.com (ihatCombinedSys cfg) ihatMkWit useSim
      (.commit m) ops).eval =
      cfg.mint.com.openSample.eval.map fun r =>
        ((ops.length, cfg.mint.com.eval m r), ops ++ [(m, r)]) := by
  simp only [secretOpeningZKOracle, pmf_norm]

private lemma zkJointOracle_issueStart_step [DecidableEq C.Context] (cfg : IhatConfig C)
    (useSim b : Bool) (z : ZKState C) (pk : C.PK) (ctxIss : C.Context) :
    zkJointOracle cfg useSim b (.issueStart pk ctxIss) z =
      cfg.nfKeyGen.eval.bind fun nfKey =>
        cfg.mint.com.openSample.eval.bind fun r =>
          let c := cfg.mint.com.eval ⟨nfKey, ctxIss⟩ r
          let cid := z.openings.length
          ((if useSim then cfg.mint.issueProof.simProve ⟨ctxIss, c⟩
            else cfg.mint.issueProof.prove ⟨ctxIss, c⟩ ⟨nfKey, r⟩).eval).map fun pf =>
            ((z.sim.pending.length, ⟨c, pf⟩),
              ⟨{ z.sim with pending := z.sim.pending ++ [some ⟨cid, pk, ctxIss, nfKey, c⟩] },
                z.openings ++ [(⟨nfKey, ctxIss⟩, r)]⟩) := by
  rw [zkJointOracle_eq_simStep cfg useSim b]
  simp only [zkSimOracle, ihatUnlinkSimStep, stateT_pmf_bind, stateT_pmf_lift, stateT_pmf_pure,
    pmf_norm]
  refine congrArg _ (funext fun nfKey => ?_)
  rw [zkOracle_commit_eval cfg useSim z.openings ⟨nfKey, ctxIss⟩]
  simp only [pmf_norm]
  refine congrArg _ (funext fun r => ?_)
  rw [zkOracle_issueProve_eval cfg useSim z.openings nfKey ctxIss r]
  simp only [PMF.map, Function.comp_def, pmf_norm]

private lemma zkSimOracle_redeemProve_ops_eq (cfg : IhatConfig C) (useSim : Bool)
    {cid : ℕ} {s : IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier}
    {aux : IhatRedeemAux C} {o o' : ZKOps C} {pf? : Option C.RedeemProof}
    (h : (pf?, o') ∈ (((secretOpeningZKOracle cfg.mint.com (ihatCombinedSys cfg) ihatMkWit useSim
        (.prove [cid] (.inr s) (.inr aux)) o).eval).map fun ⟨r?, o₁⟩ =>
          match r? with | some (.inr pf) => (some pf, o₁) | _ => (none, o₁)).support) :
    o' = o := by
  supp_cases h with ⟨⟨r?, o₁⟩, hq, h'⟩
  obtain rfl := zkOracle_prove_ops_eq cfg useSim _ _ _ _ _ _ hq
  cases r? with
  | none =>
    cases h'
    rfl
  | some x =>
    cases x with
    | inl _ =>
      cases h'
      rfl
    | inr _ =>
      cases h'
      rfl

private lemma zkInv_preserve [DecidableEq C.Context] (cfg : IhatConfig C) (useSim b : Bool)
    (q : IHAT.UnlinkQuery (ihatTypes C)) (z : ZKState C) (hz : ZKInv cfg z)
    (res : IHAT.unlinkReply (ihatTypes C) q) (z' : ZKState C)
    (hsupp : (res, z') ∈ (zkJointOracle cfg useSim b q z).support) :
    ZKInv cfg z' := by
  rw [zkJointOracle_eq_simStep cfg useSim b] at hsupp
  supp_cases hsupp with ⟨⟨⟨_, s'⟩, o'⟩, hstep, _, rfl⟩
  dsimp only [zkSimOracle] at hstep
  refine ihatUnlinkSimStep_stateT_preserve cfg b (fun s o => ZKInv cfg ⟨s, o⟩) hz hstep
    (fun pk ctxIss k t₁ cid c t₂ pf t₃ h1 h2 h3 => ?_)
    (fun pid resp pend hp => ?_)
    (fun _ _ _ _ _ _ _ _ _ t₁ _ t₂ _ _ h1 h2 => ?_)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_)
  · simp only [stateT_pmf_lift] at h1
    supp_cases h1 with ⟨nfKey, _, rfl, rfl⟩
    rw [zkOracle_commit_eval] at h2
    supp_cases h2 with ⟨r, _, ⟨rfl, rfl⟩, rfl⟩
    supp_cases h3 with ⟨⟨pf?, o''⟩, hq, h3'⟩
    obtain rfl := zkOracle_prove_ops_eq cfg useSim _ _ _ _ _ _ hq
    have ho : t₃ = z.openings ++ [(⟨nfKey, ctxIss⟩, r)] := by
      cases pf? with
      | none =>
        supp_cases h3'
        rfl
      | some x => cases x <;> supp_cases h3' <;> rfl
    subst ho
    refine ⟨fun o ho p hp => (List.mem_append.mp ho).elim (fun h => ?_) (fun h => ?_),
      fun ht hht => ?_⟩
    · obtain ⟨r', hget, hev⟩ := hz.pending_ok o h p hp
      exact ⟨r', by
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hget).1, hget], hev⟩
    · cases Option.some.inj ((List.mem_singleton.mp h).symm.trans hp)
      exact ⟨r, by simp only [List.getElem?_append_right (le_refl _), Nat.sub_self,
        List.getElem?_cons_zero], rfl⟩
    · obtain ⟨r', hget, hev⟩ := hz.tokens_ok ht hht
      exact ⟨r', by
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hget).1, hget], hev⟩
  · have hsetOk : ∀ o ∈ z.sim.pending.set pid none, ∀ p, o = some p →
        ∃ r, z.openings[p.cid]? = some (⟨p.nfKey, p.ctxIss⟩, r) ∧
          cfg.mint.com.eval ⟨p.nfKey, p.ctxIss⟩ r = p.c := fun o ho p heq =>
      (List.mem_or_eq_of_mem_set ho).elim (fun h => hz.pending_ok o h p heq)
        (fun h => nomatch h.symm.trans heq)
    exact ⟨fun _ => ⟨hsetOk, fun ht hht => (List.mem_append.mp hht).elim (hz.tokens_ok ht) fun h =>
      (by cases List.mem_singleton.mp h
          exact hz.pending_ok (some pend) (List.mem_of_getElem? hp) pend rfl)⟩,
      fun _ => ⟨hsetOk, hz.tokens_ok⟩⟩
  · simp only [stateT_pmf_pure] at h1
    supp_cases h1
    obtain rfl := zkSimOracle_redeemProve_ops_eq cfg useSim h2
    exact ⟨fun _ => hz, fun _ _ => ⟨hz.pending_ok, hz.tokens_ok⟩⟩
  · refine ⟨⟨hz.pending_ok, hz.tokens_ok⟩, fun _ _ t₁ _ t₂ h1 h2 => ?_⟩
    simp only [stateT_pmf_pure] at h1
    supp_cases h1
    obtain rfl := zkSimOracle_redeemProve_ops_eq cfg useSim h2
    exact ⟨hz.pending_ok, hz.tokens_ok⟩

private def zkToRealState (r₀ : C.Opening) (z : ZKState C) :
    IHAT.UnlinkState (ihatTypes C) where
  pending := z.sim.pending.map fun o => o.map fun p =>
    ⟨p.pk, p.ctxIss, ⟨p.nfKey, (z.openings[p.cid]?.map Prod.snd).getD r₀, p.c⟩⟩
  tokens := z.sim.tokens.map fun ht =>
    ⟨ht.pk, ht.ctxIss, ⟨ht.nfKey, (z.openings[ht.cid]?.map Prod.snd).getD r₀, ht.sig⟩⟩
  normQueries := z.sim.normQueries
  chalQueries := z.sim.chalQueries

private lemma zkToRealState_append_openings (cfg : IhatConfig C) (r₀ : C.Opening)
    (z : ZKState C) (hz : ZKInv cfg z) (e : IhatComMsg C.NfKey C.Context × C.Opening) :
    (zkToRealState r₀ ⟨z.sim, z.openings ++ [e]⟩).pending = (zkToRealState r₀ z).pending ∧
    (zkToRealState r₀ ⟨z.sim, z.openings ++ [e]⟩).tokens = (zkToRealState r₀ z).tokens := by
  refine ⟨List.map_congr_left fun o ho => ?_, List.map_congr_left fun ht hht => ?_⟩
  · cases o with
    | none => rfl
    | some p =>
      obtain ⟨r, hget, _⟩ := hz.pending_ok (some p) ho p rfl
      simp only [Option.map_some, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hget).1]
  · obtain ⟨r, hget, _⟩ := hz.tokens_ok ht hht
    simp only [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hget).1]

private lemma zkToRealState_challenge_step [DecidableEq C.Context] (cfg : IhatConfig C) (b : Bool)
    (r₀ : C.Opening) (z : ZKState C) (hz : ZKInv cfg z)
    (tid0 tid1 : ℕ) (anchors : List (ihatTypes C).PK) (ctxRed : (ihatTypes C).Context)
    (chal : (ihatTypes C).Challenge) (showIndex0 showIndex1 maxShows : ℕ) :
    (zkJointOracle cfg false b
        (.challenge tid0 tid1 anchors ctxRed chal showIndex0 showIndex1 maxShows) z).map
        (fun (a, z') => (a, zkToRealState r₀ z')) =
      (IHAT.unlinkOracle (commitProveIHAT cfg) b
        (.challenge tid0 tid1 anchors ctxRed chal showIndex0 showIndex1 maxShows)
        (zkToRealState r₀ z)).eval := by
  rw [zkJointOracle_eq_simStep cfg false b]
  dsimp only [zkSimOracle, ihatUnlinkSimStep, IHAT.unlinkOracle, IHAT.challengeAdmissible,
    commitProveIHAT, zkToRealState]
  simp only [List.getElem?_map]
  cases h0 : z.sim.tokens[tid0]? with
  | none => simp only [Option.map_none, stateT_pmf_pure, pmf_norm]
  | some ht0 => cases h1 : z.sim.tokens[tid1]? with
    | none => simp only [Option.map_some, Option.map_none, stateT_pmf_pure, pmf_norm]
    | some ht1 =>
      simp only [Option.map_some, chalAdmBool_eq]
      rcases (Bool.eq_false_or_eq_true (chalAdmBool z.sim ht0 ht1 tid0 tid1 anchors ctxRed
          showIndex0 showIndex1 maxShows)).symm with hadm | hadm
      · simp only [hadm, Bool.not_false, ↓reduceIte, stateT_pmf_pure, pmf_norm]
      · simp only [hadm, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have ha := chalAdm_of_eq_true hadm
        cases hcaps : cfg.withinCaps ⟨anchors, ht0.ctxIss, ctxRed, chal, maxShows⟩ with
        | false =>
          simp only [Bool.not_false, Bool.and_false, Bool.false_and, ↓reduceIte,
            stateT_pmf_pure, pmf_norm]
        | true =>
          have hshow : (if b then showIndex1 else showIndex0) < maxShows := by
            cases b <;> [exact ha.show0_lt; exact ha.show1_lt]
          have hmem : (if b then ht1 else ht0) ∈ z.sim.tokens := by
            cases b <;> exact List.mem_of_getElem? (by assumption)
          obtain ⟨r, hget, hev⟩ := hz.tokens_ok _ hmem
          have hctx : ht0.ctxIss = (if b then ht1 else ht0).ctxIss := by
            cases b <;> [rfl; exact ha.ctxIss_eq]
          have htokSel : (if b then (⟨ht1.nfKey, (z.openings[ht1.cid]?.map Prod.snd).getD r₀,
                ht1.sig⟩ : IhatToken C.NfKey C.Opening C.Sig)
              else ⟨ht0.nfKey, (z.openings[ht0.cid]?.map Prod.snd).getD r₀, ht0.sig⟩) =
              ⟨(if b then ht1 else ht0).nfKey, r, (if b then ht1 else ht0).sig⟩ := by
            cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hget ⊢ <;>
              simp only [hget, Option.map_some, Option.getD_some]
          simp only [ha.validAnchors, hshow, decide_true, Bool.and_self, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte, htokSel, hctx, hev]
          cases hidx : List.findLastMatchIdx? (fun pk =>
              cfg.mint.sig.verify pk
                (cfg.mint.tag (if b = true then ht1 else ht0).c
                  (if b = true then ht1 else ht0).ctxIss)
                (if b = true then ht1 else ht0).sig) anchors with
          | none => simp only [stateT_pmf_pure, pmf_norm]
          | some idx =>
            have hpr := zkOracle_redeemProve_eval cfg false z.openings hget hctx
              ⟨ha.validAnchors, hcaps, hshow⟩ (hev.symm ▸ hidx)
            dsimp only [IhatConfig.deriveEval] at hpr
            simp only [stateT_pmf_bind, stateT_pmf_pure, hpr, hctx, Bool.false_eq_true, ↓reduceIte,
              IhatConfig.deriveEval, pmf_norm]

private lemma zkToRealState_step [DecidableEq C.Context] (cfg : IhatConfig C) (b : Bool)
    (r₀ : C.Opening) (q : IHAT.UnlinkQuery (ihatTypes C)) (z : ZKState C) (hz : ZKInv cfg z) :
    (zkJointOracle cfg false b q z).map (fun (a, z') => (a, zkToRealState r₀ z')) =
      (IHAT.unlinkOracle (commitProveIHAT cfg) b q (zkToRealState r₀ z)).eval := by
  cases q with
  | issueStart pk ctxIss =>
    rw [zkJointOracle_issueStart_step]
    simp only [IHAT.unlinkOracle, commitProveIHAT, zkToRealState, List.length_map,
      Bool.false_eq_true, ↓reduceIte, pmf_norm]
    refine congrArg _ (funext fun nfKey => congrArg _ (funext fun r => ?_))
    have ⟨hpa, hta⟩ := zkToRealState_append_openings cfg r₀ z hz (⟨nfKey, ctxIss⟩, r)
    simp only [zkToRealState] at hpa hta
    simp only [PMF.map, Function.comp_def, List.map_append, List.map_cons, List.map_nil,
      Option.map_some, hpa, hta, List.getElem?_append_right (le_refl _), Nat.sub_self,
      List.getElem?_cons_zero, Option.getD_some]
  | issueFinish pid resp =>
    rw [zkJointOracle_eq_simStep cfg false b]
    dsimp only [zkSimOracle, ihatUnlinkSimStep, IHAT.unlinkOracle, commitProveIHAT]
    simp only [zkToRealState, List.getElem?_map, List.length_map]
    cases hp : z.sim.pending[pid]? with
    | none => simp only [Option.map_none, stateT_pmf_pure, pmf_norm]
    | some pend? => cases pend? with
      | none => simp only [Option.map_some, Option.map_none, stateT_pmf_pure, pmf_norm]
      | some pend =>
        simp only [Option.map_some]
        split <;> simp only [stateT_pmf_pure, List.map_set, Option.map_none, List.map_append,
          List.map_cons, List.map_nil, pmf_norm]
  | redeem tid anchors ctxRed chal showIndex maxShows =>
    rw [zkJointOracle_eq_simStep cfg false b]
    dsimp only [zkSimOracle, ihatUnlinkSimStep, IHAT.unlinkOracle, commitProveIHAT]
    simp only [zkToRealState, List.getElem?_map]
    cases htok : z.sim.tokens[tid]? with
    | none => simp only [Option.map_none, stateT_pmf_pure, pmf_norm]
    | some ht =>
      obtain ⟨r, hget, hev⟩ := hz.tokens_ok ht (List.mem_of_getElem? htok)
      simp only [Option.map_some, hget, Option.getD_some, hev]
      cases hcol : IHAT.collidesWithChallenge z.sim.chalQueries tid ctxRed showIndex with
      | true => simp only [↓reduceIte, stateT_pmf_pure, pmf_norm]
      | false =>
        cases hok : (IHAT.validAnchorSet anchors &&
            cfg.withinCaps ⟨anchors, ht.ctxIss, ctxRed, chal, maxShows⟩ &&
            decide (showIndex < maxShows)) with
        | false => simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte, stateT_pmf_pure,
            pmf_norm]
        | true =>
          simp only [Bool.false_eq_true, Bool.not_true, ↓reduceIte]
          cases hidx : List.findLastMatchIdx? _ anchors with
          | none => simp only [stateT_pmf_pure, pmf_norm]
          | some idx =>
            have hpr := zkOracle_redeemProve_eval cfg false z.openings hget rfl
              (redeemGuard_of_eq_true hok) (hev.symm ▸ hidx)
            dsimp only [IhatConfig.deriveEval] at hpr
            simp only [stateT_pmf_bind, stateT_pmf_pure, hpr, Bool.false_eq_true, ↓reduceIte,
              IhatConfig.deriveEval, pmf_norm]
  | challenge tid0 tid1 anchors ctxRed chal showIndex0 showIndex1 maxShows =>
    exact zkToRealState_challenge_step cfg b r₀ z hz tid0 tid1 anchors ctxRed chal
      showIndex0 showIndex1 maxShows

private lemma eval_zkDist_eq_coinFlip [DecidableEq C.Context] (cfg : IhatConfig C)
    (A : IHAT.UnlinkAdversary (ihatTypes C)) (useSim : Bool) :
    (secretOpeningZKExperiment cfg.mint.com (ihatCombinedSys cfg) ihatMkWit
        (ihatUnlinkZKDist cfg A) useSim).eval =
      bitGame fun b =>
        (ProbOracleComp.runWith (zkJointOracle cfg useSim b) A ⟨⟨[], [], [], []⟩, []⟩).map
          Prod.fst := by
  rw [← eval_coinFlip_eq_bitGame]
  have hprog : ihatUnlinkZKDist cfg A = do
      let coin ← ProbOracleComp.sample (ProbComp.unifFin 1)
      let b : Bool := decide (coin.val = 1)
      let (guess, _) ← (simulateState (zkHandler cfg b) A).run ⟨[], [], [], []⟩
      return decide (guess = b) := rfl
  rw [hprog]
  simp only [secretOpeningZKExperiment, ProbOracleComp.runState_bind,
    ProbOracleComp.runState_sample, ProbOracleComp.runState_pure, StateT.run_bind,
    StateT.run_lift, StateT.run_pure, ProbOracleComp.runState_simulateState,
    ProbOracleComp.eval_runState, pmf_norm]
  refine congrArg _ (funext fun coin => ?_)
  have hmap := ProbOracleComp.runWith_map_state
    (oracle := fun q (p : IhatUnlinkSimState C × ZKOps C) =>
      (ProbOracleComp.runWith
        (fun q' o => (secretOpeningZKOracle cfg.mint.com (ihatCombinedSys cfg) ihatMkWit useSim
          q' o).eval)
        ((zkHandler cfg (decide (coin.val = 1)) q).run p.1) p.2).map
        fun ⟨⟨r, s'⟩, o'⟩ => (r, s', o'))
    (oracle' := zkJointOracle cfg useSim (decide (coin.val = 1)))
    (fun ⟨s, o⟩ => (⟨s, o⟩ : ZKState C))
    (fun q ⟨s, o⟩ => by simp only [zkJointOracle, ProbOracleComp.eval_runState, pmf_norm])
    A (⟨[], [], [], []⟩, [])
  have hfst := congrArg (·.map fun (guess, _) => decide (guess = decide (coin.val = 1))) hmap
  simpa only [PMF.map_comp, PMF.map, Function.comp_def, pmf_norm] using hfst

/-- Hop `H₀`: the real-prover world (`useSim = false`) of `secretOpeningZKExperiment` on
`ihatUnlinkZKDist` agrees in law with `bitGame` of `IHAT.unlinkExperiment`. -/
lemma IhatUnlink.eval_zkDist_false [DecidableEq C.Context] (cfg : IhatConfig C)
    (A : IHAT.UnlinkAdversary (ihatTypes C)) :
    (secretOpeningZKExperiment cfg.mint.com (ihatCombinedSys cfg) ihatMkWit
        (ihatUnlinkZKDist cfg A) false).eval =
      bitGame fun b => (IHAT.unlinkExperiment (commitProveIHAT cfg) A b).eval := by
  obtain ⟨r₀, _⟩ := PMF.support_nonempty cfg.mint.com.openSample.eval
  rw [eval_zkDist_eq_coinFlip]
  refine congrArg bitGame (funext fun b => ?_)
  have hsim := ProbOracleComp.runWith_map_fst_of_invariant
    (zkJointOracle cfg false b)
    (fun q st => (IHAT.unlinkOracle (commitProveIHAT cfg) b q st).eval)
    (zkToRealState r₀) (ZKInv cfg) (zkInv_preserve cfg false b) (zkToRealState_step cfg b r₀)
    A ⟨⟨[], [], [], []⟩, []⟩ ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  simpa only [IHAT.unlinkExperiment, ProbComp.eval_map, ProbOracleComp.eval_runState,
    zkToRealState, List.map_nil] using hsim

private def eraseCid (st : IhatUnlinkSimState C) : IhatUnlinkSimState C where
  pending := st.pending.map fun o => o.map fun p => { p with cid := 0 }
  tokens := st.tokens.map fun ht => { ht with cid := 0 }
  normQueries := st.normQueries
  chalQueries := st.chalQueries

/-- Commitment-hiding hybrid oracle (`bHide = false` = `H₁`, `bHide = true` = `H₂`). -/
@[expose] noncomputable def IhatUnlink.hideOracle [DecidableEq C.Context]
    (cfg : IhatConfig C) (dummyMsg : IhatComMsg C.NfKey C.Context) (bHide b : Bool)
    (q : IHAT.UnlinkQuery (ihatTypes C)) (st : IhatUnlinkSimState C) :
    PMF (IHAT.unlinkReply (ihatTypes C) q × IhatUnlinkSimState C) :=
  ihatUnlinkSimStep (m := PMF) cfg b
    cfg.nfKeyGen.eval
    (fun m => cfg.mint.com.openSample.eval.map fun r =>
      (0, cfg.mint.com.eval (if bHide then dummyMsg else m) r))
    (fun _ s => (cfg.mint.issueProof.simProve s).eval)
    (fun _ k arg => PMF.pure (cfg.deriveEval k arg))
    (fun _ s _ => (cfg.redeemSys.simProve s).eval.map some)
    q st

/-- Evaluates `Commitment.multiCommitExperiment` on `ihatUnlinkHideProg` as `bitGame` of
`hideOracle`. -/
lemma IhatUnlink.eval_multiCommit_hideProg [DecidableEq C.Context] [DecidableEq C.Com]
    (cfg : IhatConfig C) (dummyMsg : IhatComMsg C.NfKey C.Context)
    (A : IHAT.UnlinkAdversary (ihatTypes C)) (bHide : Bool) :
    (Commitment.multiCommitExperiment cfg.mint.com.toCommitmentScheme
        (fun _ => ihatUnlinkHideProg cfg dummyMsg A) bHide).eval =
      bitGame fun b =>
        (ProbOracleComp.runWith (hideOracle cfg dummyMsg bHide b) A ⟨[], [], [], []⟩).map
          Prod.fst := by
  rw [← eval_coinFlip_eq_bitGame]
  simp only [Commitment.multiCommitExperiment, BlindCom.toCommitmentScheme, ihatUnlinkHideProg,
    ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_pure,
    ProbOracleComp.run_simulateState, ProbOracleComp.eval_runState, pmf_norm]
  refine congrArg _ (funext fun coin => congrArg (PMF.map _) ?_)
  refine congrArg (fun o => ProbOracleComp.runWith o A (⟨[], [], [], []⟩ : IhatUnlinkSimState C))
    (funext fun q => funext fun st => ?_)
  let O : MessagePair (IhatComMsg C.NfKey C.Context) → ProbComp C.Com :=
    fun p => cfg.mint.com.toCommitmentScheme.commitment () (p.select bHide)
  have hnat := map_ihatUnlinkSimStep (m₁ := ProbOracleComp _) (m₂ := PMF)
    (fun p => (p.run O).eval)
    (fun a => by simp only [ProbOracleComp.run_pure, ProbComp.eval_pure]; rfl)
    (fun x f => by simp only [ProbOracleComp.run_bind, ProbComp.eval_bind]; rfl)
    cfg (decide (coin.val = 1))
    (ProbOracleComp.sample cfg.nfKeyGen)
    (fun m => (0, ·) <$> ProbOracleComp.query ⟨m, dummyMsg⟩)
    (fun _ s => ProbOracleComp.sample (cfg.mint.issueProof.simProve s))
    (fun _ k arg => pure (cfg.deriveEval k arg))
    (fun _ s _ => some <$> ProbOracleComp.sample (cfg.redeemSys.simProve s))
    q st
  refine hnat.trans ?_
  have hdc : (fun m => (((0, ·) <$> ProbOracleComp.query ⟨m, dummyMsg⟩).run O).eval) =
      fun m => cfg.mint.com.openSample.eval.map fun r =>
        (0, cfg.mint.com.eval (if bHide then dummyMsg else m) r) := funext fun m => by
    cases bHide <;>
      simp only [O, Commitment.Scheme.commitment, BlindCom.toCommitmentScheme,
        MessagePair.select_false, MessagePair.select_true, ProbOracleComp.run_map,
        ProbOracleComp.run_query, Bool.false_eq_true, ↓reduceIte, pmf_norm]
  have hsk : ((ProbOracleComp.sample cfg.nfKeyGen).run O).eval = cfg.nfKeyGen.eval := by
    simp only [ProbOracleComp.run_sample]
  have hdi : (fun (_ : ℕ) s =>
      ((ProbOracleComp.sample (cfg.mint.issueProof.simProve s)).run O).eval) =
      fun _ s => (cfg.mint.issueProof.simProve s).eval := funext fun _ => funext fun _ => by
    simp only [ProbOracleComp.run_sample]
  have hdd : (fun (_ : ℕ) (k : C.NfKey) (arg : IhatDeriveArg C.Context) =>
      ((pure (cfg.deriveEval k arg) :
        ProbOracleComp (fun _ : MessagePair (IhatComMsg C.NfKey C.Context) => C.Com)
          C.Nullifier).run O).eval) =
      fun _ k arg => PMF.pure (cfg.deriveEval k arg) := funext fun _ => funext fun _ =>
    funext fun _ => by simp only [ProbOracleComp.run_pure, ProbComp.eval_pure]
  have hdr : (fun (_ : ℕ) s (_ : IhatRedeemAux C) =>
      ((some <$> ProbOracleComp.sample (cfg.redeemSys.simProve s)).run O).eval) =
      fun _ s _ => (cfg.redeemSys.simProve s).eval.map some := funext fun _ => funext fun _ =>
    funext fun _ => by simp only [ProbOracleComp.run_map, ProbOracleComp.run_sample, pmf_norm]
  simp only [hideOracle, hsk, hdc, hdi, hdd, hdr]

private lemma eraseCid_challenge_step [DecidableEq C.Context] (cfg : IhatConfig C)
    (dummyMsg : IhatComMsg C.NfKey C.Context) (b : Bool) (z : ZKState C) (hz : ZKInv cfg z)
    (tid0 tid1 : ℕ) (anchors : List (ihatTypes C).PK) (ctxRed : (ihatTypes C).Context)
    (chal : (ihatTypes C).Challenge) (showIndex0 showIndex1 maxShows : ℕ) :
    (zkJointOracle cfg true b
        (.challenge tid0 tid1 anchors ctxRed chal showIndex0 showIndex1 maxShows) z).map
        (fun (a, z') => (a, eraseCid z'.sim)) =
      hideOracle cfg dummyMsg false b
        (.challenge tid0 tid1 anchors ctxRed chal showIndex0 showIndex1 maxShows)
        (eraseCid z.sim) := by
  rw [zkJointOracle_eq_simStep cfg true b]
  dsimp only [zkSimOracle, hideOracle, ihatUnlinkSimStep, eraseCid]
  simp only [List.getElem?_map]
  cases h0 : z.sim.tokens[tid0]? with
  | none => simp only [Option.map_none, stateT_pmf_pure, pmf_norm]
  | some ht0 => cases h1 : z.sim.tokens[tid1]? with
    | none => simp only [Option.map_some, Option.map_none, stateT_pmf_pure, pmf_norm]
    | some ht1 =>
      simp only [Option.map_some, chalAdmBool_eq]
      rcases (Bool.eq_false_or_eq_true (chalAdmBool z.sim ht0 ht1 tid0 tid1 anchors ctxRed
          showIndex0 showIndex1 maxShows)).symm with hadm | hadm
      · simp only [hadm, Bool.not_false, ↓reduceIte, stateT_pmf_pure, pmf_norm]
      · simp only [hadm, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have ha := chalAdm_of_eq_true hadm
        cases hcaps : cfg.withinCaps ⟨anchors, ht0.ctxIss, ctxRed, chal, maxShows⟩ with
        | false => simp only [Bool.not_false, ↓reduceIte, stateT_pmf_pure, pmf_norm]
        | true =>
          have hsel : (if b then { ht1 with cid := 0 } else { ht0 with cid := 0 }) =
              { (if b then ht1 else ht0) with cid := 0 } := by cases b <;> rfl
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsel]
          cases hidx : List.findLastMatchIdx? (fun pk =>
              cfg.mint.sig.verify pk
                (cfg.mint.tag (if b = true then ht1 else ht0).c
                  (if b = true then ht1 else ht0).ctxIss)
                (if b = true then ht1 else ht0).sig) anchors with
          | none => simp only [stateT_pmf_pure, pmf_norm]
          | some idx =>
            have hshow : (if b then showIndex1 else showIndex0) < maxShows := by
              cases b <;> [exact ha.show0_lt; exact ha.show1_lt]
            have hmem : (if b then ht1 else ht0) ∈ z.sim.tokens := by
              cases b <;> exact List.mem_of_getElem? (by assumption)
            obtain ⟨r, hget, hev⟩ := hz.tokens_ok _ hmem
            have hctx : ht0.ctxIss = (if b then ht1 else ht0).ctxIss := by
              cases b <;> [rfl; exact ha.ctxIss_eq]
            have hpr := zkOracle_redeemProve_eval cfg true z.openings hget hctx
              ⟨ha.validAnchors, hcaps, hshow⟩ (hev.symm ▸ hidx)
            simp only [stateT_pmf_bind, stateT_pmf_pure, hpr, ↓reduceIte, pmf_norm]

private lemma eraseCid_step [DecidableEq C.Context] (cfg : IhatConfig C)
    (dummyMsg : IhatComMsg C.NfKey C.Context) (b : Bool)
    (q : IHAT.UnlinkQuery (ihatTypes C)) (z : ZKState C) (hz : ZKInv cfg z) :
    (zkJointOracle cfg true b q z).map (fun (a, z') => (a, eraseCid z'.sim)) =
      hideOracle cfg dummyMsg false b q (eraseCid z.sim) := by
  cases q with
  | issueStart pk ctxIss =>
    rw [zkJointOracle_issueStart_step]
    simp only [hideOracle, ihatUnlinkSimStep, eraseCid, List.length_map, List.map_append,
      List.map_cons, List.map_nil, Option.map_some, Bool.false_eq_true, ↓reduceIte, pmf_norm,
      PMF.map]
  | issueFinish pid resp =>
    rw [zkJointOracle_eq_simStep cfg true b]
    dsimp only [zkSimOracle, hideOracle, ihatUnlinkSimStep]
    simp only [eraseCid, List.getElem?_map, List.length_map]
    cases z.sim.pending[pid]? with
    | none => simp only [Option.map_none, stateT_pmf_pure, pmf_norm]
    | some pend? => cases pend? with
      | none => simp only [Option.map_some, Option.map_none, stateT_pmf_pure, pmf_norm]
      | some pend =>
        simp only [Option.map_some]
        split <;> simp only [stateT_pmf_pure, List.map_set, Option.map_none, List.map_append,
          List.map_cons, List.map_nil, pmf_norm]
  | redeem tid anchors ctxRed chal showIndex maxShows =>
    rw [zkJointOracle_eq_simStep cfg true b]
    dsimp only [zkSimOracle, hideOracle, ihatUnlinkSimStep]
    simp only [eraseCid, List.getElem?_map]
    cases htok : z.sim.tokens[tid]? with
    | none => simp only [Option.map_none, stateT_pmf_pure, pmf_norm]
    | some ht =>
      simp only [Option.map_some]
      cases hcol : IHAT.collidesWithChallenge z.sim.chalQueries tid ctxRed showIndex with
      | true => simp only [↓reduceIte, stateT_pmf_pure, pmf_norm]
      | false =>
        cases hok : (IHAT.validAnchorSet anchors &&
            cfg.withinCaps ⟨anchors, ht.ctxIss, ctxRed, chal, maxShows⟩ &&
            decide (showIndex < maxShows)) with
        | false => simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte, stateT_pmf_pure,
            pmf_norm]
        | true =>
          simp only [Bool.false_eq_true, Bool.not_true, ↓reduceIte]
          cases hidx : List.findLastMatchIdx? _ anchors with
          | none => simp only [stateT_pmf_pure, pmf_norm]
          | some idx =>
            obtain ⟨r, hget, hev⟩ := hz.tokens_ok ht (List.mem_of_getElem? htok)
            have hpr := zkOracle_redeemProve_eval cfg true z.openings hget rfl
              (redeemGuard_of_eq_true hok) (hev.symm ▸ hidx)
            simp only [stateT_pmf_bind, stateT_pmf_pure, hpr, ↓reduceIte, pmf_norm]
  | challenge tid0 tid1 anchors ctxRed chal showIndex0 showIndex1 maxShows =>
    exact eraseCid_challenge_step cfg dummyMsg b z hz tid0 tid1 anchors ctxRed chal
      showIndex0 showIndex1 maxShows

/-- Hop `H₁`: the simulated-prover world (`useSim = true`) of `secretOpeningZKExperiment` on
`ihatUnlinkZKDist` agrees in law with the real-commitment world (`bHide = false`) of
`Commitment.multiCommitExperiment` on `ihatUnlinkHideProg`. -/
lemma IhatUnlink.eval_zkDist_true [DecidableEq C.Context] [DecidableEq C.Com]
    (cfg : IhatConfig C) (dummyMsg : IhatComMsg C.NfKey C.Context)
    (A : IHAT.UnlinkAdversary (ihatTypes C)) :
    (secretOpeningZKExperiment cfg.mint.com (ihatCombinedSys cfg) ihatMkWit
        (ihatUnlinkZKDist cfg A) true).eval =
      (Commitment.multiCommitExperiment cfg.mint.com.toCommitmentScheme
        (fun _ => ihatUnlinkHideProg cfg dummyMsg A) false).eval := by
  rw [eval_zkDist_eq_coinFlip, eval_multiCommit_hideProg]
  refine congrArg bitGame (funext fun b => ?_)
  exact ProbOracleComp.runWith_map_fst_of_invariant
    (zkJointOracle cfg true b) (hideOracle cfg dummyMsg false b)
    (fun z => eraseCid z.sim) (ZKInv cfg) (zkInv_preserve cfg true b)
    (eraseCid_step cfg dummyMsg b) A ⟨⟨[], [], [], []⟩, []⟩
    ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩


end Unlinkability

end Cslib.Crypto.AnonymousToken.MintPresent
