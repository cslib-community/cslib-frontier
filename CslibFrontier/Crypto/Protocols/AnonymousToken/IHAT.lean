/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game.Experiment
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Bind

/-!
# Abstract syntax and game-based security for Issuer-Hiding Anonymous Tokens (IHAT)

This module defines a scheme-agnostic syntax for 1-RTT, multishow, unbounded-anchor-set
Issuer-Hiding Anonymous Tokens (`IHAT.Scheme`) together with three game-based security and privacy
experiments built on `Cslib.Crypto.Experiment` and `Cslib.ProbOracleComp.runState`:

* **Multishow one-more unforgeability (`omufExperiment`, `OneMoreUnforgeable`)**: across `N`
  honest Anchors, a corrupt-Client adversary wins if it produces `m` redemptions verifying with
  pairwise distinct nullifiers under an honest Anchor Set `A*`, contexts `(ctxIss*, ctxRed*)`, and
  show limit `M* ≥ 1` such that `m > M* * ∑_{k ∈ A*} q_iss[k, ctxIss*]`. This single inequality
  enforces unforgeability, the per-context multishow bound, issuance-context isolation, and
  Anchor-Set isolation.
* **Redemption challenge binding (`chalBindExperiment`, `ChallengeBinding`)**: even with access to
  its own Anchor issuance oracle (colluding Clients), a network adversary cannot produce an
  accepting redemption reusing an honest Client's nullifier under any `(A*, ctxIss*, ctxRed*,
  chal*, M*)` tuple that the honest Client never redeemed.
* **Unified unlinkability and issuer-hiding (`unlinkExperiment`, `Unlinkable`)**: a malicious
  Anchor/Moderator adversary chooses all Anchor keys, answers all issuance requests, and adaptively
  queries normal and left-or-right challenge redemptions across arbitrary Clients, Anchor Sets,
  redemption contexts, and show indices. Admissibility guards prevent trivial split-view Anchor-Set
  probes, out-of-range `maxShows` probes, and mismatched nullifier-repetition patterns.

Single-issuer, single-show anonymous tokens (such as `VOLE-AT`) correspond to the restriction
`|anchors| = 1`, `maxShows = 1`, `showIndex = 0`. These definitions are original abstract game
specifications for the MOLE protocol family (tracked under #7068); concrete reductions from
`VOLE-IHAT` to VOLEitH zero-knowledge, commitment binding, and UOV/one-more-UOV remain open.

## Main definitions

* `Cslib.Crypto.AnonymousToken.IHAT.KeyPair`, `Cslib.Crypto.AnonymousToken.IHAT.Scheme`,
  `Cslib.Crypto.AnonymousToken.IHAT.validAnchorSet`: abstract 6-operation IHAT syntax and valid
  Anchor Set predicate.
* `Cslib.Crypto.AnonymousToken.IHAT.Scheme.Correct`,
  `Cslib.Crypto.AnonymousToken.IHAT.Scheme.NullifierDeterministic`: correctness and nullifier
  determinism across Anchor Sets, challenges, and show limits.
* `Cslib.Crypto.AnonymousToken.IHAT.omufExperiment`,
  `Cslib.Crypto.AnonymousToken.IHAT.OneMoreUnforgeable`: multishow one-more unforgeability game.
* `Cslib.Crypto.AnonymousToken.IHAT.chalBindExperiment`,
  `Cslib.Crypto.AnonymousToken.IHAT.ChallengeBinding`: redemption challenge-binding game.
* `Cslib.Crypto.AnonymousToken.IHAT.unlinkExperiment`,
  `Cslib.Crypto.AnonymousToken.IHAT.Unlinkable`: unified malicious-Anchor/Moderator unlinkability
  and issuer-hiding game.

## Main results

* `Cslib.Crypto.AnonymousToken.IHAT.omufState_issuedLog_length_le`: a `q`-query-bounded OMUF
  adversary records at most `q` successful issuances in its final oracle state.
* `Cslib.Crypto.AnonymousToken.IHAT.succProbability_omufExperiment_eq_zero_of_no_verify`: if
  redemption verification never accepts, the OMUF success probability is zero.
* `Cslib.Crypto.AnonymousToken.IHAT.advantage_unlinkExperiment_eq_zero_of_redeem_indep`: if
  `redeemReq` has identical output distributions on every admissible token and show index, every
  adversary has zero distinguishing advantage in `unlinkExperiment`.

## References

* [*VOLE-IHAT*][VOLEIHAT2026], Protocol / Issuance and Redemption (`#redemption`).
-/

@[expose] public section

namespace Cslib.Crypto.AnonymousToken.IHAT

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Abstract syntax and correctness -/

/-- An Anchor key pair consisting of a public verification key and a secret signing key. -/
structure KeyPair (PK SK : Type) where
  /-- Public Anchor key included in Moderator Anchor Sets. -/
  pk : PK
  /-- Secret Anchor signing key used during issuance. -/
  sk : SK
  deriving DecidableEq

/-- A non-empty, duplicate-free Anchor Set. -/
def validAnchorSet {PK : Type} [DecidableEq PK] (anchors : List PK) : Bool :=
  !anchors.isEmpty && decide anchors.Nodup

/-- Abstract 1-RTT, multishow, unbounded-anchor-set IHAT scheme. -/
structure Scheme (PK SK Context Challenge Nullifier PendingToken Token
    IssueRequest IssueResponse RedeemRequest : Type) where
  /-- Generate an Anchor key pair. -/
  keyGen : ProbComp (KeyPair PK SK)
  /-- Client generates a one-shot issuance state and blinded request for `ctxIss`. -/
  issueReq : Context → ProbComp (PendingToken × IssueRequest)
  /-- Stateless Anchor signs a valid issuance request under `ctxIss`. -/
  issueResp : SK → IssueRequest → Context → ProbComp (Option IssueResponse)
  /-- Client verifies the Anchor response and produces an immutable, reusable token. -/
  finalizeIssue : PendingToken → PK → Context → IssueResponse → Option Token
  /-- Client proves possession of a token issued by some Anchor in `anchors` for `(ctxIss,
  ctxRed, chal)` at `showIndex < maxShows`. -/
  redeemReq : Token → List PK → Context → Context → Challenge → ℕ → ℕ →
    ProbComp (Option RedeemRequest)
  /-- Public verification of a redemption request returning its nullifier on acceptance. -/
  verifyRedeem : List PK → RedeemRequest → Context → Context → Challenge → ℕ → Option Nullifier

namespace Scheme

variable {PK SK Context Challenge Nullifier PendingToken Token
  IssueRequest IssueResponse RedeemRequest : Type}

/-- Every honestly generated token verifies when redeemed under any valid Anchor Set containing
its issuer and any `showIndex < maxShows`. -/
def Correct [DecidableEq PK]
    (S : Scheme PK SK Context Challenge Nullifier PendingToken Token
      IssueRequest IssueResponse RedeemRequest) : Prop :=
  ∀ kp ∈ (ProbComp.eval S.keyGen).support,
    ∀ (ctxIss ctxRed : Context) (chal : Challenge) (anchors : List PK) (showIndex maxShows : ℕ),
      validAnchorSet anchors = true → kp.pk ∈ anchors → showIndex < maxShows →
      ∀ p ∈ (ProbComp.eval (S.issueReq ctxIss)).support,
        ∀ resp? ∈ (ProbComp.eval (S.issueResp kp.sk p.2 ctxIss)).support,
          ∃ resp, resp? = some resp ∧
            ∃ tok, S.finalizeIssue p.1 kp.pk ctxIss resp = some tok ∧
              ∀ rreq? ∈ (ProbComp.eval
                  (S.redeemReq tok anchors ctxIss ctxRed chal showIndex maxShows)).support,
                ∃ rreq nf, rreq? = some rreq ∧
                  S.verifyRedeem anchors rreq ctxIss ctxRed chal maxShows = some nf

/-- Two accepting redemptions of the same token under the same `(ctxIss, ctxRed, showIndex)` yield
the same nullifier, regardless of Anchor Set, challenge, or `maxShows` bound. -/
def NullifierDeterministic
    (S : Scheme PK SK Context Challenge Nullifier PendingToken Token
      IssueRequest IssueResponse RedeemRequest) : Prop :=
  ∀ (tok : Token) (ctxIss ctxRed : Context) (showIndex : ℕ)
    (anchors₁ anchors₂ : List PK) (chal₁ chal₂ : Challenge) (maxShows₁ maxShows₂ : ℕ)
    (rreq₁ rreq₂ : RedeemRequest) (nf₁ nf₂ : Nullifier),
    some rreq₁ ∈ (ProbComp.eval
      (S.redeemReq tok anchors₁ ctxIss ctxRed chal₁ showIndex maxShows₁)).support →
    some rreq₂ ∈ (ProbComp.eval
      (S.redeemReq tok anchors₂ ctxIss ctxRed chal₂ showIndex maxShows₂)).support →
    S.verifyRedeem anchors₁ rreq₁ ctxIss ctxRed chal₁ maxShows₁ = some nf₁ →
    S.verifyRedeem anchors₂ rreq₂ ctxIss ctxRed chal₂ maxShows₂ = some nf₂ →
    nf₁ = nf₂

end Scheme

/-! ### Game 1: Multishow One-More Unforgeability (`IHAT-OMUF`) -/

section OMUF

variable {PK SK Context Challenge Nullifier PendingToken Token
  IssueRequest IssueResponse RedeemRequest : Type}

/-- Issuance oracle query in `IHAT-OMUF`, targeting one of `N` honest Anchors. -/
structure OmufQuery (N : ℕ) (Context IssueRequest : Type) where
  /-- Index of the honest Anchor queried. -/
  anchor : Fin N
  /-- Blinded issuance request. -/
  req : IssueRequest
  /-- Issuance context (for example, epoch). -/
  ctxIss : Context
  deriving DecidableEq

/-- A single redemption request paired with the challenge under which it is verified. -/
structure OmufRedemption (Challenge RedeemRequest : Type) where
  /-- Redemption request submitted to `verifyRedeem`. -/
  req : RedeemRequest
  /-- Challenge bound into the redemption proof. -/
  chal : Challenge
  deriving DecidableEq

/-- Final output of an `IHAT-OMUF` adversary: a target configuration and candidate redemptions. -/
structure OmufOutput (PK Context Challenge RedeemRequest : Type) where
  /-- Target Anchor Set (must consist entirely of honest Anchor public keys). -/
  anchors : List PK
  /-- Target issuance context. -/
  ctxIss : Context
  /-- Target redemption context. -/
  ctxRed : Context
  /-- Target per-context show limit `M* ≥ 1`. -/
  maxShows : ℕ
  /-- Candidate `(req, chal)` pairs whose verified nullifiers must be pairwise distinct. -/
  redemptions : List (OmufRedemption Challenge RedeemRequest)
  deriving DecidableEq

/-- Oracle specification for `IHAT-OMUF`: issuance responses from the `N` honest Anchors. -/
abbrev OmufSpec (N : ℕ) (Context IssueRequest IssueResponse : Type) :
    OracleSpec (OmufQuery N Context IssueRequest) :=
  fun _ => Option IssueResponse

/-- An adaptive `IHAT-OMUF` adversary receiving the `N` honest Anchor public keys. -/
abbrev OmufAdversary
    (N : ℕ) (PK Context Challenge IssueRequest IssueResponse RedeemRequest : Type) :=
  (Fin N → PK) →
    ProbOracleComp (OmufSpec N Context IssueRequest IssueResponse)
      (OmufOutput PK Context Challenge RedeemRequest)

/-- Challenger state tracking every successful issuance `(anchor, ctxIss)`. -/
structure OmufState (N : ℕ) (Context : Type) where
  /-- Log of `(anchor, ctxIss)` pairs for which `issueResp` returned `some _`. -/
  issuedLog : List (Fin N × Context)
  deriving DecidableEq

/-- Count of successful issuances by honest Anchor `k` under issuance context `ctxIss`. -/
def OmufState.issuedCount {N : ℕ} [DecidableEq Context]
    (st : OmufState N Context) (k : Fin N) (ctxIss : Context) : ℕ :=
  st.issuedLog.count (k, ctxIss)

/-- Total honest issuances under `ctxIss` across all honest Anchors whose public key lies in
`anchors`. -/
def OmufState.budgetOn {N : ℕ} [DecidableEq PK] [DecidableEq Context]
    (st : OmufState N Context) (pks : Fin N → PK) (anchors : List PK) (ctxIss : Context) : ℕ :=
  (((List.finRange N).filter fun k => decide (pks k ∈ anchors)).map
    fun k => st.issuedCount k ctxIss).sum

/-- Stateful issuance oracle for `IHAT-OMUF`. -/
def omufOracle
    (S : Scheme PK SK Context Challenge Nullifier PendingToken Token
      IssueRequest IssueResponse RedeemRequest)
    {N : ℕ} (keys : Fin N → KeyPair PK SK)
    (q : OmufQuery N Context IssueRequest) :
    StateT (OmufState N Context) ProbComp (Option IssueResponse) := fun st => do
  let resp? ← S.issueResp (keys q.anchor).sk q.req q.ctxIss
  match resp? with
  | none => return (none, st)
  | some resp => return (some resp, { st with issuedLog := (q.anchor, q.ctxIss) :: st.issuedLog })

/-- Sample `N` independent honest Anchor key pairs. -/
def sampleKeyPairs (keyGen : ProbComp (KeyPair PK SK)) :
    (N : ℕ) → ProbComp (Fin N → KeyPair PK SK)
  | 0 => pure Fin.elim0
  | N + 1 => do
    let kp ← keyGen
    let rest ← sampleKeyPairs keyGen N
    return Fin.cons kp rest

/-- Winning predicate for `IHAT-OMUF`: all Anchors in `out.anchors` are honest, `out.maxShows ≥ 1`,
every redemption verifies with a distinct nullifier, and the count exceeds
`out.maxShows * budgetOn`. -/
def omufAccept [DecidableEq PK] [DecidableEq Context] [DecidableEq Nullifier]
    (S : Scheme PK SK Context Challenge Nullifier PendingToken Token
      IssueRequest IssueResponse RedeemRequest)
    {N : ℕ} (pks : Fin N → PK) (st : OmufState N Context)
    (out : OmufOutput PK Context Challenge RedeemRequest) : Bool :=
  let allHonest := out.anchors.all fun pk =>
    (List.finRange N).any fun k => decide (pks k = pk)
  if !(validAnchorSet out.anchors && allHonest && decide (1 ≤ out.maxShows)) then
    false
  else
    match out.redemptions.mapM fun r =>
        S.verifyRedeem out.anchors r.req out.ctxIss out.ctxRed r.chal out.maxShows with
    | none => false
    | some nfs =>
      decide (nfs.Nodup ∧
        out.maxShows * st.budgetOn pks out.anchors out.ctxIss < out.redemptions.length)

/-- The `IHAT-OMUF` security experiment against `N` honest Anchors. -/
def omufExperiment [DecidableEq PK] [DecidableEq Context] [DecidableEq Nullifier]
    (S : Scheme PK SK Context Challenge Nullifier PendingToken Token
      IssueRequest IssueResponse RedeemRequest)
    (N : ℕ)
    (A : OmufAdversary N PK Context Challenge IssueRequest IssueResponse RedeemRequest) :
    Experiment := do
  let keys ← sampleKeyPairs S.keyGen N
  let pks : Fin N → PK := fun k => (keys k).pk
  let (out, st) ← ((A pks).runState (omufOracle S keys)).run ⟨[]⟩
  return omufAccept S pks st out

/-- Asymptotic `IHAT-OMUF` security over a family of schemes indexed by security parameter `n`. -/
def OneMoreUnforgeable
    {PK SK Context Challenge Nullifier PendingToken Token
      IssueRequest IssueResponse RedeemRequest : ℕ → Type}
    [∀ n, DecidableEq (PK n)] [∀ n, DecidableEq (Context n)] [∀ n, DecidableEq (Nullifier n)]
    (F : ∀ n, Scheme (PK n) (SK n) (Context n) (Challenge n) (Nullifier n)
      (PendingToken n) (Token n) (IssueRequest n) (IssueResponse n) (RedeemRequest n))
    (N : ℕ → ℕ)
    {Adversary : Type*}
    (toAdv : Adversary → ∀ n,
      OmufAdversary (N n) (PK n) (Context n) (Challenge n)
        (IssueRequest n) (IssueResponse n) (RedeemRequest n))
    (Admissible : Adversary → Prop) : Prop :=
  Game.Indistinguishable
    (fun A n => ProbComp.eval (omufExperiment (F n) (N n) (toAdv A n)))
    (fun _ _ => PMF.pure false)
    Admissible

/-- Every query to `omufOracle` increases `issuedLog.length` by at most `1`, so a `q`-query-bounded
adversary leaves at most `q` recorded issuances in every supported execution. -/
theorem omufState_issuedLog_length_le
    (S : Scheme PK SK Context Challenge Nullifier PendingToken Token
      IssueRequest IssueResponse RedeemRequest)
    {N : ℕ} (keys : Fin N → KeyPair PK SK)
    (A : OmufAdversary N PK Context Challenge IssueRequest IssueResponse RedeemRequest)
    {q : ℕ} (hA : (A fun k => (keys k).pk).IsQueryBounded q)
    {out : OmufOutput PK Context Challenge RedeemRequest} {st : OmufState N Context}
    (hmem : (out, st) ∈ (ProbComp.eval
      (((A fun k => (keys k).pk).runState (omufOracle S keys)).run ⟨[]⟩)).support) :
    st.issuedLog.length ≤ q := by
  have hstep :
      ∀ (query : OmufQuery N Context IssueRequest) (s : OmufState N Context)
        (z : Option IssueResponse × OmufState N Context),
        z ∈ (ProbComp.eval ((omufOracle S keys query).run s)).support →
        z.2.issuedLog.length ≤ s.issuedLog.length + 1 := by
    intro query s z hsupp
    change z ∈ (ProbComp.eval (omufOracle S keys query s)).support at hsupp
    simp only [omufOracle, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hsupp
    rcases hsupp with ⟨resp?, _, hpost⟩
    cases resp? with
    | none =>
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hpost
      subst hpost
      dsimp only
      omega
    | some resp =>
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hpost
      subst hpost
      simp only [List.length_cons]
      omega
  have hbound := ProbOracleComp.measure_runState_le hA (omufOracle S keys)
    (fun s : OmufState N Context => s.issuedLog.length) hstep ⟨[]⟩ (out, st) hmem
  simpa using hbound

/-- If `verifyRedeem` never accepts, no adversary can win `omufExperiment`. -/
theorem succProbability_omufExperiment_eq_zero_of_no_verify
    [DecidableEq PK] [DecidableEq Context] [DecidableEq Nullifier]
    (S : Scheme PK SK Context Challenge Nullifier PendingToken Token
      IssueRequest IssueResponse RedeemRequest)
    (hnone : ∀ anchors req ctxIss ctxRed chal maxShows,
      S.verifyRedeem anchors req ctxIss ctxRed chal maxShows = none)
    (N : ℕ)
    (A : OmufAdversary N PK Context Challenge IssueRequest IssueResponse RedeemRequest) :
    Experiment.succProbability (omufExperiment S N A) = 0 := by
  have hacc : ∀ (pks : Fin N → PK) (st : OmufState N Context)
      (out : OmufOutput PK Context Challenge RedeemRequest),
      omufAccept S pks st out = false := by
    intro pks st out
    unfold omufAccept
    dsimp only
    split_ifs with hpre
    · rfl
    · cases hred : out.redemptions with
      | nil =>
        simp only [List.mapM_nil, Option.pure_def, decide_eq_false_iff_not, not_and,
          not_lt]
        intro _
        exact Nat.zero_le _
      | cons r rs =>
        simp [hnone]
  have hfalse : ProbComp.eval (omufExperiment S N A) = PMF.pure false := by
    ext b
    simp only [omufExperiment, hacc, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_const, PMF.pure_apply]
  simp [Experiment.succProbability, Game.succProbability, hfalse]

end OMUF

/-! ### Game 2: Redemption Challenge Binding (`IHAT-ChalBind`) -/

section ChalBind

variable {PK SK Context Challenge Nullifier PendingToken Token
  IssueRequest IssueResponse RedeemRequest : Type}

/-- An honest client's finalized IHAT token together with its issuer key and issuance context. -/
structure HonestToken (PK Context Token : Type) where
  /-- Public key of the Anchor that issued the token. -/
  pk : PK
  /-- Issuance context bound into the token. -/
  ctxIss : Context
  /-- Client's finalized token. -/
  token : Token

/-- A logged honest-client redemption tuple `(nf, anchors, ctxIss, ctxRed, chal, maxShows)`. -/
structure ChalBindEntry (PK Context Challenge Nullifier : Type) where
  /-- Verified nullifier emitted by the honest redemption. -/
  nf : Nullifier
  /-- Anchor Set under which the honest client redeemed. -/
  anchors : List PK
  /-- Issuance context of the honest token. -/
  ctxIss : Context
  /-- Redemption context of the honest redemption. -/
  ctxRed : Context
  /-- Challenge bound into the honest redemption. -/
  chal : Challenge
  /-- Show limit `M` used for the honest redemption. -/
  maxShows : ℕ
  deriving DecidableEq

/-- Queries available to the `IHAT-ChalBind` adversary: colluding-client issuance plus honest
client issuance and redemption. -/
inductive ChalBindQuery (N : ℕ) (PK Context Challenge IssueRequest : Type) where
  /-- Adversary obtains an issuance response for its own request from honest Anchor `anchor`. -/
  | issue (anchor : Fin N) (req : IssueRequest) (ctxIss : Context)
  /-- Trigger an honest client to issue a token from honest Anchor `anchor` under `ctxIss`. -/
  | clientIssue (anchor : Fin N) (ctxIss : Context)
  /-- Trigger honest client token `tid` to redeem under `(anchors, ctxRed, chal, showIndex,
  maxShows)`. -/
  | clientRedeem (tid : ℕ) (anchors : List PK) (ctxRed : Context) (chal : Challenge)
      (showIndex maxShows : ℕ)

/-- Oracle reply type for `ChalBindQuery`. -/
abbrev chalBindReply (IssueRequest IssueResponse RedeemRequest : Type)
    {N : ℕ} {PK Context Challenge : Type} :
    ChalBindQuery N PK Context Challenge IssueRequest → Type
  | .issue _ _ _ => Option IssueResponse
  | .clientIssue _ _ => Option (ℕ × IssueRequest × IssueResponse)
  | .clientRedeem _ _ _ _ _ _ => Option RedeemRequest

/-- Final output of an `IHAT-ChalBind` adversary attempting to hijack an honest nullifier under a
fresh configuration or challenge. -/
structure ChalBindOutput (PK Context Challenge RedeemRequest : Type) where
  /-- Target Anchor Set (must consist of honest Anchors). -/
  anchors : List PK
  /-- Target issuance context. -/
  ctxIss : Context
  /-- Target redemption context. -/
  ctxRed : Context
  /-- Target challenge. -/
  chal : Challenge
  /-- Target show limit `M* ≥ 1`. -/
  maxShows : ℕ
  /-- Candidate redemption request. -/
  req : RedeemRequest

/-- An adaptive `IHAT-ChalBind` adversary. -/
abbrev ChalBindAdversary
    (N : ℕ) (PK Context Challenge IssueRequest IssueResponse RedeemRequest : Type) :=
  (Fin N → PK) →
    ProbOracleComp (chalBindReply IssueRequest IssueResponse RedeemRequest
      (N := N) (PK := PK) (Context := Context) (Challenge := Challenge))
      (ChalBindOutput PK Context Challenge RedeemRequest)

/-- Challenger state for `IHAT-ChalBind`. -/
structure ChalBindState (PK Context Challenge Nullifier Token : Type) where
  /-- Finalized honest client tokens indexed by position (`tid`). -/
  tokens : List (HonestToken PK Context Token)
  /-- Nullifiers observed from honest client redemptions. -/
  honestNullifiers : List Nullifier
  /-- Exact tuples honestly redeemed by honest clients. -/
  logged : List (ChalBindEntry PK Context Challenge Nullifier)

/-- Stateful challenger oracle for `IHAT-ChalBind`. -/
def chalBindOracle
    (S : Scheme PK SK Context Challenge Nullifier PendingToken Token
      IssueRequest IssueResponse RedeemRequest)
    {N : ℕ} (keys : Fin N → KeyPair PK SK)
    (q : ChalBindQuery N PK Context Challenge IssueRequest) :
    StateT (ChalBindState PK Context Challenge Nullifier Token) ProbComp
      (chalBindReply IssueRequest IssueResponse RedeemRequest q) :=
  match q with
  | .issue anchor req ctxIss =>
    StateT.lift (S.issueResp (keys anchor).sk req ctxIss)
  | .clientIssue anchor ctxIss => do
    let kp := keys anchor
    let (pending, req) ← StateT.lift (S.issueReq ctxIss)
    let resp? ← StateT.lift (S.issueResp kp.sk req ctxIss)
    match resp? with
    | none => return none
    | some resp =>
      match S.finalizeIssue pending kp.pk ctxIss resp with
      | none => return none
      | some tok =>
        let st ← get
        let tid := st.tokens.length
        set { st with tokens := st.tokens ++ [HonestToken.mk kp.pk ctxIss tok] }
        return some (tid, req, resp)
  | .clientRedeem tid anchors ctxRed chal showIndex maxShows => do
    let st ← get
    match st.tokens[tid]? with
    | none => return none
    | some ht =>
      let rreq? ← StateT.lift
        (S.redeemReq ht.token anchors ht.ctxIss ctxRed chal showIndex maxShows)
      match rreq? with
      | none => return none
      | some rreq =>
        match S.verifyRedeem anchors rreq ht.ctxIss ctxRed chal maxShows with
        | none => return some rreq
        | some nf =>
          let entry : ChalBindEntry PK Context Challenge Nullifier :=
            ⟨nf, anchors, ht.ctxIss, ctxRed, chal, maxShows⟩
          set { st with
            honestNullifiers := nf :: st.honestNullifiers
            logged := entry :: st.logged }
          return some rreq

/-- Winning predicate for `IHAT-ChalBind`: the candidate verifies under honest Anchors and
`maxShows ≥ 1`, its nullifier belongs to an honest client redemption, and the exact verification
tuple was never emitted by `clientRedeem`. -/
def chalBindAccept [DecidableEq PK] [DecidableEq Context] [DecidableEq Challenge]
    [DecidableEq Nullifier]
    (S : Scheme PK SK Context Challenge Nullifier PendingToken Token
      IssueRequest IssueResponse RedeemRequest)
    {N : ℕ} (pks : Fin N → PK)
    (st : ChalBindState PK Context Challenge Nullifier Token)
    (out : ChalBindOutput PK Context Challenge RedeemRequest) : Bool :=
  let allHonest := out.anchors.all fun pk =>
    (List.finRange N).any fun k => decide (pks k = pk)
  if !(validAnchorSet out.anchors && allHonest && decide (1 ≤ out.maxShows)) then
    false
  else
    match S.verifyRedeem out.anchors out.req out.ctxIss out.ctxRed out.chal out.maxShows with
    | none => false
    | some nf =>
      let entry : ChalBindEntry PK Context Challenge Nullifier :=
        ⟨nf, out.anchors, out.ctxIss, out.ctxRed, out.chal, out.maxShows⟩
      decide (nf ∈ st.honestNullifiers ∧ entry ∉ st.logged)

/-- The `IHAT-ChalBind` experiment against `N` honest Anchors. -/
def chalBindExperiment [DecidableEq PK] [DecidableEq Context] [DecidableEq Challenge]
    [DecidableEq Nullifier]
    (S : Scheme PK SK Context Challenge Nullifier PendingToken Token
      IssueRequest IssueResponse RedeemRequest)
    (N : ℕ)
    (A : ChalBindAdversary N PK Context Challenge IssueRequest IssueResponse RedeemRequest) :
    Experiment := do
  let keys ← sampleKeyPairs S.keyGen N
  let pks : Fin N → PK := fun k => (keys k).pk
  let (out, st) ← ((A pks).runState (chalBindOracle S keys)).run ⟨[], [], []⟩
  return chalBindAccept S pks st out

/-- Asymptotic `IHAT-ChalBind` security over a family of schemes. -/
def ChallengeBinding
    {PK SK Context Challenge Nullifier PendingToken Token
      IssueRequest IssueResponse RedeemRequest : ℕ → Type}
    [∀ n, DecidableEq (PK n)] [∀ n, DecidableEq (Context n)] [∀ n, DecidableEq (Challenge n)]
    [∀ n, DecidableEq (Nullifier n)]
    (F : ∀ n, Scheme (PK n) (SK n) (Context n) (Challenge n) (Nullifier n)
      (PendingToken n) (Token n) (IssueRequest n) (IssueResponse n) (RedeemRequest n))
    (N : ℕ → ℕ)
    {Adversary : Type*}
    (toAdv : Adversary → ∀ n,
      ChalBindAdversary (N n) (PK n) (Context n) (Challenge n)
        (IssueRequest n) (IssueResponse n) (RedeemRequest n))
    (Admissible : Adversary → Prop) : Prop :=
  Game.Indistinguishable
    (fun A n => ProbComp.eval (chalBindExperiment (F n) (N n) (toAdv A n)))
    (fun _ _ => PMF.pure false)
    Admissible

end ChalBind

/-! ### Game 3: Unified Malicious-Anchor/Moderator Unlinkability & Issuer-Hiding (`IHAT-UNLINK`) -/

section Unlink

variable {PK SK Context Challenge Nullifier PendingToken Token
  IssueRequest IssueResponse RedeemRequest : Type}

/-- Pending one-shot client issuance record awaiting an Anchor response. -/
structure UnlinkPending (PK Context PendingToken : Type) where
  /-- Anchor public key chosen by the adversary. -/
  pk : PK
  /-- Issuance context chosen by the adversary. -/
  ctxIss : Context
  /-- Client's one-shot pending issuance state. -/
  pending : PendingToken

/-- Record of an admitted left-or-right challenge query, tracking both worlds' `(tid, ctxRed,
showIndex)` tuples so later queries maintain matching nullifier-equality structure. -/
structure UnlinkChalRecord (Context : Type) where
  /-- Left-world token handle. -/
  tid0 : ℕ
  /-- Right-world token handle. -/
  tid1 : ℕ
  /-- Redemption context of the challenge query. -/
  ctxRed : Context
  /-- Left-world show index. -/
  showIndex0 : ℕ
  /-- Right-world show index. -/
  showIndex1 : ℕ
  deriving DecidableEq

/-- Challenger state for `IHAT-UNLINK`. -/
structure UnlinkState (PK Context PendingToken Token : Type) where
  /-- Pending one-shot issuance handles (`none` once consumed by `issueFinish`). -/
  pending : List (Option (UnlinkPending PK Context PendingToken))
  /-- Finalized honest client tokens indexed by `tid`. -/
  tokens : List (HonestToken PK Context Token)
  /-- Tuples `(tid, ctxRed, showIndex)` already redeemed via the normal `redeem` oracle. -/
  normQueries : List (ℕ × Context × ℕ)
  /-- Admitted challenge queries in order. -/
  chalQueries : List (UnlinkChalRecord Context)

/-- Queries available to the malicious-Anchor/Moderator `IHAT-UNLINK` adversary. -/
inductive UnlinkQuery (PK Context Challenge IssueResponse : Type) where
  /-- Start an honest client issuance against adversary-chosen `(pk, ctxIss)`. -/
  | issueStart (pk : PK) (ctxIss : Context)
  /-- Deliver Anchor response `resp` to one-shot pending issuance `pid`. -/
  | issueFinish (pid : ℕ) (resp : IssueResponse)
  /-- Trigger a normal redemption of token `tid`. -/
  | redeem (tid : ℕ) (anchors : List PK) (ctxRed : Context) (chal : Challenge)
      (showIndex maxShows : ℕ)
  /-- Left-or-right challenge redemption choosing `tid0` (`b = false`) or `tid1` (`b = true`). -/
  | challenge (tid0 tid1 : ℕ) (anchors : List PK) (ctxRed : Context) (chal : Challenge)
      (showIndex0 showIndex1 maxShows : ℕ)

/-- Oracle reply type for `UnlinkQuery`. -/
abbrev unlinkReply (IssueRequest RedeemRequest : Type)
    {PK Context Challenge IssueResponse : Type} :
    UnlinkQuery PK Context Challenge IssueResponse → Type
  | .issueStart _ _ => ℕ × IssueRequest
  | .issueFinish _ _ => Option ℕ
  | .redeem _ _ _ _ _ _ => Option RedeemRequest
  | .challenge _ _ _ _ _ _ _ _ => Option RedeemRequest

/-- An adaptive `IHAT-UNLINK` adversary outputting a Boolean guess `b'`. -/
abbrev UnlinkAdversary
    (PK Context Challenge IssueRequest IssueResponse RedeemRequest : Type) :=
  ProbOracleComp (unlinkReply IssueRequest RedeemRequest (PK := PK) (Context := Context)
    (Challenge := Challenge) (IssueResponse := IssueResponse)) Bool

/-- Whether `(tid, ctxRed, showIndex)` collides with either world of any prior challenge query. -/
def collidesWithChallenge [DecidableEq Context]
    (chalQueries : List (UnlinkChalRecord Context))
    (tid : ℕ) (ctxRed : Context) (showIndex : ℕ) : Bool :=
  chalQueries.any fun r =>
    decide ((tid = r.tid0 ∧ ctxRed = r.ctxRed ∧ showIndex = r.showIndex0) ∨
      (tid = r.tid1 ∧ ctxRed = r.ctxRed ∧ showIndex = r.showIndex1))

/-- Whether a new challenge pair preserves identical nullifier-equality structure across all prior
challenge queries in both worlds. -/
def preservesChallengePattern [DecidableEq Context]
    (chalQueries : List (UnlinkChalRecord Context))
    (tid0 tid1 : ℕ) (ctxRed : Context) (showIndex0 showIndex1 : ℕ) : Bool :=
  chalQueries.all fun r =>
    decide (
      (tid0 = r.tid0 ∧ ctxRed = r.ctxRed ∧ showIndex0 = r.showIndex0) ↔
      (tid1 = r.tid1 ∧ ctxRed = r.ctxRed ∧ showIndex1 = r.showIndex1))

/-- Stateful oracle for `IHAT-UNLINK` parameterized by challenge bit `b`. -/
def unlinkOracle [DecidableEq PK] [DecidableEq Context]
    (S : Scheme PK SK Context Challenge Nullifier PendingToken Token
      IssueRequest IssueResponse RedeemRequest)
    (b : Bool)
    (q : UnlinkQuery PK Context Challenge IssueResponse) :
    StateT (UnlinkState PK Context PendingToken Token) ProbComp
      (unlinkReply IssueRequest RedeemRequest q) := fun st =>
  match q with
  | .issueStart pk ctxIss => do
    let (pending, req) ← S.issueReq ctxIss
    let pid := st.pending.length
    let entry : UnlinkPending PK Context PendingToken := ⟨pk, ctxIss, pending⟩
    return ((pid, req), { st with pending := st.pending ++ [some entry] })
  | .issueFinish pid resp =>
    match st.pending[pid]? with
    | some (some pend) =>
      let pending' := st.pending.set pid none
      match S.finalizeIssue pend.pending pend.pk pend.ctxIss resp with
      | none => pure (none, { st with pending := pending' })
      | some tok =>
        let tid := st.tokens.length
        let ht : HonestToken PK Context Token := ⟨pend.pk, pend.ctxIss, tok⟩
        pure (some tid, { st with pending := pending', tokens := st.tokens ++ [ht] })
    | _ => pure (none, st)
  | .redeem tid anchors ctxRed chal showIndex maxShows =>
    match st.tokens[tid]? with
    | none => pure (none, st)
    | some ht =>
      if collidesWithChallenge st.chalQueries tid ctxRed showIndex then
        pure (none, st)
      else do
        let rreq? ← S.redeemReq ht.token anchors ht.ctxIss ctxRed chal showIndex maxShows
        match rreq? with
        | none => return (none, st)
        | some rreq =>
          return (some rreq, { st with normQueries := (tid, ctxRed, showIndex) :: st.normQueries })
  | .challenge tid0 tid1 anchors ctxRed chal showIndex0 showIndex1 maxShows =>
    match st.tokens[tid0]?, st.tokens[tid1]? with
    | some ht0, some ht1 =>
      let admissible :=
        decide (ht0.ctxIss = ht1.ctxIss) &&
        validAnchorSet anchors &&
        decide (ht0.pk ∈ anchors ∧ ht1.pk ∈ anchors) &&
        decide (showIndex0 < maxShows ∧ showIndex1 < maxShows) &&
        decide ((tid0, ctxRed, showIndex0) ∉ st.normQueries) &&
        decide ((tid1, ctxRed, showIndex1) ∉ st.normQueries) &&
        preservesChallengePattern st.chalQueries tid0 tid1 ctxRed showIndex0 showIndex1
      if !admissible then
        pure (none, st)
      else do
        let entry : UnlinkChalRecord Context := ⟨tid0, tid1, ctxRed, showIndex0, showIndex1⟩
        let st' := { st with chalQueries := entry :: st.chalQueries }
        let tok := if b then ht1.token else ht0.token
        let showIdx := if b then showIndex1 else showIndex0
        let rreq? ← S.redeemReq tok anchors ht0.ctxIss ctxRed chal showIdx maxShows
        return (rreq?, st')
    | _, _ => pure (none, st)

/-- The `IHAT-UNLINK` distinguishing experiment for challenge bit `b`. -/
def unlinkExperiment [DecidableEq PK] [DecidableEq Context]
    (S : Scheme PK SK Context Challenge Nullifier PendingToken Token
      IssueRequest IssueResponse RedeemRequest)
    (A : UnlinkAdversary PK Context Challenge IssueRequest IssueResponse RedeemRequest)
    (b : Bool) : Experiment :=
  Prod.fst <$> ((A.runState (unlinkOracle S b)).run ⟨[], [], [], []⟩)

/-- Asymptotic `IHAT-UNLINK` privacy (simultaneously capturing Grant↔Redeem unlinkability,
issuer-hiding, and cross-moderator / multishow unlinkability). -/
def Unlinkable
    {PK SK Context Challenge Nullifier PendingToken Token
      IssueRequest IssueResponse RedeemRequest : ℕ → Type}
    [∀ n, DecidableEq (PK n)] [∀ n, DecidableEq (Context n)]
    (F : ∀ n, Scheme (PK n) (SK n) (Context n) (Challenge n) (Nullifier n)
      (PendingToken n) (Token n) (IssueRequest n) (IssueResponse n) (RedeemRequest n))
    {Adversary : Type*}
    (toAdv : Adversary → ∀ n,
      UnlinkAdversary (PK n) (Context n) (Challenge n)
        (IssueRequest n) (IssueResponse n) (RedeemRequest n))
    (Admissible : Adversary → Prop) : Prop :=
  Game.Indistinguishable
    (fun A n => ProbComp.eval (unlinkExperiment (F n) (toAdv A n) false))
    (fun A n => ProbComp.eval (unlinkExperiment (F n) (toAdv A n) true))
    Admissible

/-- Idealized zero-knowledge / hiding condition: `redeemReq` has the same output distribution for
any two tokens and valid show indices under identical public parameters. -/
def RedeemDistIndep
    (S : Scheme PK SK Context Challenge Nullifier PendingToken Token
      IssueRequest IssueResponse RedeemRequest) : Prop :=
  ∀ (tok₀ tok₁ : Token) (anchors : List PK) (ctxIss ctxRed : Context) (chal : Challenge)
    (i₀ i₁ maxShows : ℕ),
    i₀ < maxShows → i₁ < maxShows →
    ProbComp.eval (S.redeemReq tok₀ anchors ctxIss ctxRed chal i₀ maxShows) =
      ProbComp.eval (S.redeemReq tok₁ anchors ctxIss ctxRed chal i₁ maxShows)

private theorem eval_unlinkOracle_eq_of_redeemDistIndep [DecidableEq PK] [DecidableEq Context]
    (S : Scheme PK SK Context Challenge Nullifier PendingToken Token
      IssueRequest IssueResponse RedeemRequest)
    (hind : RedeemDistIndep S)
    (q : UnlinkQuery PK Context Challenge IssueResponse)
    (st : UnlinkState PK Context PendingToken Token) :
    ProbComp.eval ((unlinkOracle S false q).run st) =
      ProbComp.eval ((unlinkOracle S true q).run st) := by
  cases q with
  | issueStart pk ctxIss => rfl
  | issueFinish pid resp => rfl
  | redeem tid anchors ctxRed chal showIndex maxShows => rfl
  | challenge tid0 tid1 anchors ctxRed chal showIndex0 showIndex1 maxShows =>
    change ProbComp.eval (unlinkOracle S false _ st) = ProbComp.eval (unlinkOracle S true _ st)
    simp only [unlinkOracle]
    cases h0 : st.tokens[tid0]? with
    | none => rfl
    | some ht0 =>
      cases h1 : st.tokens[tid1]? with
      | none => rfl
      | some ht1 =>
        dsimp only
        simp only [Bool.false_eq_true, ↓reduceIte]
        split_ifs with hadm
        · rfl
        · simp only [Bool.not_eq_true', Bool.eq_false_iff, not_not, Bool.and_eq_true,
            decide_eq_true_eq] at hadm
          have hi : showIndex0 < maxShows ∧ showIndex1 < maxShows := hadm.1.1.1.2
          simp only [ProbComp.eval_bind]
          rw [hind ht0.token ht1.token anchors ht0.ctxIss ctxRed chal showIndex0 showIndex1
            maxShows hi.1 hi.2]

/-- If `redeemReq` is distributionally independent of `(tok, showIndex)` on admissible inputs,
every adversary has zero distinguishing advantage in `unlinkExperiment`. -/
theorem advantage_unlinkExperiment_eq_zero_of_redeemDistIndep
    [DecidableEq PK] [DecidableEq Context]
    (S : Scheme PK SK Context Challenge Nullifier PendingToken Token
      IssueRequest IssueResponse RedeemRequest)
    (hind : RedeemDistIndep S)
    (A : UnlinkAdversary PK Context Challenge IssueRequest IssueResponse RedeemRequest) :
    Experiment.advantage (unlinkExperiment S A false) (unlinkExperiment S A true) = 0 := by
  have heq :
      ∀ {α : Type}
        (p : ProbOracleComp (unlinkReply IssueRequest RedeemRequest
          (PK := PK) (Context := Context) (Challenge := Challenge)
          (IssueResponse := IssueResponse)) α)
        (st : UnlinkState PK Context PendingToken Token),
        ProbComp.eval ((p.runState (unlinkOracle S false)).run st) =
          ProbComp.eval ((p.runState (unlinkOracle S true)).run st) := by
    intro α p
    induction p with
    | pure a =>
      intro st
      rfl
    | liftBind op k ih =>
      intro st
      cases op with
      | inl n =>
        change ProbComp.eval
            (((StateT.lift (ProbComp.unifFin n) >>=
                fun x => ProbOracleComp.runState (k x) (unlinkOracle S false)).run st)) =
          ProbComp.eval
            (((StateT.lift (ProbComp.unifFin n) >>=
                fun x => ProbOracleComp.runState (k x) (unlinkOracle S true)).run st))
        simp only [StateT.run_bind, StateT.run_lift, ProbComp.eval_bind]
        congr 1
        funext ⟨x, st'⟩
        exact ih x st'
      | inr q =>
        change ProbComp.eval
            (((unlinkOracle S false q >>=
                fun r => ProbOracleComp.runState (k r) (unlinkOracle S false)).run st)) =
          ProbComp.eval
            (((unlinkOracle S true q >>=
                fun r => ProbOracleComp.runState (k r) (unlinkOracle S true)).run st))
        simp only [StateT.run_bind, ProbComp.eval_bind]
        rw [eval_unlinkOracle_eq_of_redeemDistIndep S hind q st]
        congr 1
        funext ⟨r, st'⟩
        exact ih r st'
  have heval : ProbComp.eval (unlinkExperiment S A false) =
      ProbComp.eval (unlinkExperiment S A true) := by
    simp only [unlinkExperiment, ProbComp.eval_map]
    rw [heq A ⟨[], [], [], []⟩]
  simp [Experiment.advantage, heval]

end Unlink

end Cslib.Crypto.AnonymousToken.IHAT
