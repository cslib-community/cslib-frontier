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
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.SuppCases

/-!
# Abstract syntax and game-based security for Anonymous Credit Tokens (ACT)

This module defines a scheme-agnostic syntax for Anonymous Credit Tokens (`ACT.Types`,
`ACT.Scheme`) aligned with the MOLE primitive interface and `vole-mole-rs` design decisions:

* **Optional public vs. private verifiability (`KeyTriple`, `VerifiabilityMode`)**: `keyGen`
  outputs `(pk, vk, sk)`, where `pk` is given to Clients, `vk` verifies spend requests, and `sk`
  signs initial tokens and refunds. Publicly verifiable schemes (`VOLE-ACT`) set `vk = pk`;
  privately verifiable schemes (`EC-ACT`) set `vk = sk` (or a keyed-verification share).
* **Client-known initial balance `c₀` and per-spend challenge binding `chal`**: `issueReq` /
  `issueResp` commit and validate `0 < c₀ ≤ maxCredit` under `ctxIss`, and `spendReq` /
  `verifySpend` bind a per-spend challenge `chal` (such as `H(spend_challenge)`).
* **Split spend verification and optional/delayed refund (`verifySpend` / `issueRefund`)**:
  `verifySpend` verifies the spend proof and emits `(nf, spent, refundState)`; the caller
  atomically checks and records `(ctxIss, nf)` before accepting or optionally invoking
  `issueRefund` (omitted for `ACCEPTED_NO_UPDATE` or delayed asynchronously).

On top of this syntax, the module defines modular multi-round correctness and three game-based
security and privacy experiments using `Cslib.Crypto.Experiment` and
`Cslib.ProbOracleComp.runState`:

* **Modular multi-round correctness (`Scheme.ReachableToken`, `Scheme.IssueCorrect`,
  `Scheme.SpendCorrect`, `Scheme.RefundCorrect`, `Scheme.Correct`)**: splits correctness across
  the full iterative token lifecycle (issuance followed by arbitrary spend-and-refund rounds).
* **Credit conservation (`consExperiment`, `CreditConserving`)**: parameterized by
  `mode : VerifiabilityMode` (`pub` gives the adversary `some vk`, `priv` gives `none`), enforces
  `totalSpent ctx ≤ totalIssued ctx + totalRefunded ctx` for every issuance context `ctx`, with
  atomic double-spend tracking and a one-shot server-side `pendingRef` handle table capturing the
  trusted-origin boundary of `refundState`.
* **Spend challenge binding (`chalBindExperiment`, `ChallengeBinding`,
  `chalBindNoIssueExperiment`)**:
  in full `chalBindExperiment` (exposing colluding `(issue, spend, refund)` alongside honest client
  queries), a network adversary cannot produce an accepting, unspent spend reusing an honest
  Client's context-scoped `(ctxIss, nf)` pair under a fresh `(ctxIss*, chal*, spent*)` tuple.
  Because colluding `.issue` is exposed, full `ChallengeBinding` simultaneously blocks
  nullifier-squatting and therefore requires non-invertible nullifier derivation (such as a one-way
  `deriveNf`) or issuer-contributed nullifier randomness; it fails with probability `1` on
  `Scheme.Correct` direct-nullifier (`deriveNf = id`) schemes (such as `VoleAct.voleActConfig`,
  `ACTMQ.actCom`, and `Unlinkability.validStatement`). For direct-nullifier schemes where only
  spend-proof malleation / challenge hijacking is intended, `chalBindNoIssueExperiment` disables
  colluding `.issue` queries via `chalBindNoIssueOracle`.
* **Presentation, update, and balance unlinkability (`unlinkExperiment`, `Unlinkable`)**: a
  malicious Moderator interacts with arbitrary single honest tokens and paired left-or-right
  swapped tokens (`left` / `right` slots), supporting multi-round spends, concurrent stalling
  (`held` status / `NoUpdate`), and balance-hiding with dual-world admissibility and `maxCredit`
  overflow guards.

These definitions are original abstract game specifications for the MOLE protocol family (tracked
under #7068); concrete reductions from `VOLE-ACT` remain in the companion extracted-witness and
ROM bridge modules under `CslibFrontier/Crypto/Protocols/AnonymousToken/`.

## Main definitions

* `Cslib.Crypto.AnonymousToken.ACT.Scheme.ClientPlan`, `ValidRounds`, and `StatefulCorrect`:
  persistent-replay correctness for multi-round clients; concrete scheme proofs are tracked in
  [#17934](https://github.com/cslib-community/cslib-frontier/issues/17934).
* `Cslib.Crypto.AnonymousToken.ACT.Types`,
  `Cslib.Crypto.AnonymousToken.ACT.VerifiabilityMode`,
  `Cslib.Crypto.AnonymousToken.ACT.KeyTriple`,
  `Cslib.Crypto.AnonymousToken.ACT.VerifiedSpend`,
  `Cslib.Crypto.AnonymousToken.ACT.Scheme`: bundled carrier types and abstract ACT syntax.
* `Cslib.Crypto.AnonymousToken.ACT.Scheme.ReachableToken`,
  `Cslib.Crypto.AnonymousToken.ACT.Scheme.ReachablePendingSpend`,
  `Cslib.Crypto.AnonymousToken.ACT.Scheme.IssueCorrect`,
  `Cslib.Crypto.AnonymousToken.ACT.Scheme.SpendCorrect`,
  `Cslib.Crypto.AnonymousToken.ACT.Scheme.RefundCorrect`,
  `Cslib.Crypto.AnonymousToken.ACT.Scheme.Correct`: local multi-round ACT correctness.
* `Cslib.Crypto.AnonymousToken.ACT.Scheme.StatefulCorrect`: correctness with a replay database
  shared by independently issued tokens and their refreshes.
* `Cslib.Crypto.AnonymousToken.ACT.consExperiment`,
  `Cslib.Crypto.AnonymousToken.ACT.CreditConserving`: adaptive credit-conservation game.
* `Cslib.Crypto.AnonymousToken.ACT.chalBindExperiment`,
  `Cslib.Crypto.AnonymousToken.ACT.ChallengeBinding`: spend challenge-binding game (blocking both
  spend-proof hijacking and colluding nullifier-squatting).
* `Cslib.Crypto.AnonymousToken.ACT.chalBindNoIssueOracle`,
  `Cslib.Crypto.AnonymousToken.ACT.chalBindNoIssueExperiment`: spend-hijacking / malleation-only
  variant disabling colluding `.issue` queries for direct-nullifier (`deriveNf = id`) schemes.
* `Cslib.Crypto.AnonymousToken.ACT.unlinkExperiment`,
  `Cslib.Crypto.AnonymousToken.ACT.Unlinkable`: malicious-Moderator paired-swap unlinkability
  and balance-hiding game.

## Main results

* `Cslib.Crypto.AnonymousToken.ACT.Scheme.Correct.balance_eq_of_reachable`: every reachable token
  of a correct ACT scheme carries its exact inductively tracked credit balance after any number of
  spend-and-refund rounds.
* `Cslib.Crypto.AnonymousToken.ACT.creditConserving_priv_of_pub`: publicly verifiable credit
  conservation implies privately verifiable credit conservation with zero loss.
* `Cslib.Crypto.AnonymousToken.ACT.challengeBinding_priv_of_pub`: publicly verifiable spend
  challenge binding implies privately verifiable spend challenge binding with zero loss.
* `Cslib.Crypto.AnonymousToken.ACT.consOracle_refund_oneShot`: a second refund query on the same
  handle `rid` always returns `none` and leaves the state unchanged.

## Implementation notes

* All 14 carrier types are bundled into `Types : Type 1`, while `Scheme (T : Types)` lives in
  `Type 0`. This avoids 14-parameter type signatures across every definition and theorem while
  ensuring hybrid or modified schemes over the same `T : Types` share identical oracle and
  adversary types. Define concrete `Types` instances with `abbrev` so typeclass search reduces
  carrier projections transparently.
* Correctness is split into three independent phase predicates (`IssueCorrect`, `SpendCorrect`,
  `RefundCorrect`) connected by `ReachableToken` and `ReachablePendingSpend`, so concrete
  constructions prove each protocol phase separately and obtain multi-round correctness by
  induction rather than proving a single deeply nested one-round formula.

## References

* [*VOLE-ACT*][VOLEACT2026], Protocol Specification (`#issuance`, `#spending`, `#proof-status`).
-/

@[expose] public section

namespace Cslib.Crypto.AnonymousToken.ACT

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal BigOperators

/-! ### Abstract syntax -/

/-- Carrier types for an ACT scheme, bundled separately from algorithms so hybrid schemes over the
same wire interface share identical oracle and adversary types. -/
structure Types : Type 1 where
  /-- Public key given to Clients. -/
  PK : Type
  /-- Key used by `verifySpend` (`VK = PK` for publicly verifiable schemes). -/
  VK : Type
  /-- Secret signing key used by `issueResp` and `issueRefund`. -/
  SK : Type
  /-- Issuance context separating epochs or policies. -/
  Context : Type
  /-- Per-spend challenge bound into the spend proof. -/
  Challenge : Type
  /-- Unlinkable per-spend nullifier for atomic double-spend tracking. -/
  Nullifier : Type
  /-- Client's one-shot pending issuance state awaiting an issuer response. -/
  PendingToken : Type
  /-- Client's one-shot credit token holding a hidden credit balance. -/
  Token : Type
  /-- Client's one-shot pending spend state awaiting an optional refund response. -/
  PendingSpend : Type
  /-- Authenticated server-side state passed from `verifySpend` to `issueRefund`. -/
  RefundState : Type
  /-- Blinded initial issuance request sent from Client to Issuer. -/
  IssueRequest : Type
  /-- Signed initial issuance response returned by the Issuer. -/
  IssueResponse : Type
  /-- Spend proof submitted to `verifySpend`. -/
  SpendRequest : Type
  /-- Signed refund response returned by `issueRefund`. -/
  SpendResponse : Type

/-- Whether spend verification uses a public key (`pub`, as in `VOLE-ACT`) or a secret
verification key (`priv`, as in `EC-ACT`). -/
inductive VerifiabilityMode where
  /-- Edge verifiers receive `vk` publicly (`vk = pk`). -/
  | pub
  /-- Spend verification requires a private key kept hidden from Clients (`vk = sk`). -/
  | priv
  deriving DecidableEq

/-- Key triple generated by `ACT.Scheme.keyGen`. -/
structure KeyTriple (PK VK SK : Type) where
  /-- Public key given to Clients. -/
  pk : PK
  /-- Key used by `verifySpend` (`vk = pk` for publicly verifiable schemes). -/
  vk : VK
  /-- Secret signing key used by `issueResp` and `issueRefund`. -/
  sk : SK
  deriving DecidableEq

/-- Verification key exposed to an adversary under `mode`: `some kt.vk` for `.pub`, `none` for
`.priv`. -/
def VerifiabilityMode.exposedKey {PK VK SK : Type} (kt : KeyTriple PK VK SK) :
    VerifiabilityMode → Option VK
  | .pub => some kt.vk
  | .priv => none

/-- Output of `ACT.Scheme.verifySpend`: nullifier, spent debit, and one-shot refund handle. -/
structure VerifiedSpend (T : Types) where
  /-- Revealed nullifier for atomic double-spend tracking. -/
  nf : T.Nullifier
  /-- Positive credit amount debited by the spend request. -/
  spent : ℕ
  /-- Authenticated server-side refund state passed to `issueRefund` (or discarded for
  `ACCEPTED_NO_UPDATE`). -/
  refundState : T.RefundState

/-- Public oracle reply to an accepted `.spend` query in `ACT-CONS` and `ACT-ChalBind`, pairing
the revealed nullifier and debited amount with the one-shot server-side refund handle index. -/
structure SpendReply (T : Types) where
  /-- Revealed nullifier accepted by `verifySpend`. -/
  nf : T.Nullifier
  /-- Positive credit amount debited by the spend request. -/
  spent : ℕ
  /-- One-shot server-side handle index (`rid`) for a subsequent `.refund` query. -/
  rid : ℕ

/-- Abstract Anonymous Credit Token (ACT) scheme over carrier types `T`, supporting optional public
verifiability, per-spend challenge binding, and split spend verification / refund issuance. -/
structure Scheme (T : Types) where
  /-- Maximum representable credit amount, per component or for the whole balance. -/
  maxCredit : ℕ
  /-- The credit limit is at least `1`, ensuring the issuable range
  `0 < c₀ ≤ maxCredit` is nonempty. -/
  maxCredit_pos : 1 ≤ maxCredit
  /-- Separate limits for debit, remaining balance and refund. The default caps their
  recombined balance after a refund. -/
  componentwise : Bool := false
  /-- Generate `(pk, vk, sk)`. -/
  keyGen : ProbComp (KeyTriple T.PK T.VK T.SK)
  /-- Client generates a one-shot issuance state and request for initial credits `c₀` under
  `ctxIss`. -/
  issueReq : ℕ → T.Context → ProbComp (Option (T.PendingToken × T.IssueRequest))
  /-- Issuer validates `req` against `(c₀, ctxIss)` and signs the initial token. -/
  issueResp : T.SK → T.IssueRequest → ℕ → T.Context → ProbComp (Option T.IssueResponse)
  /-- Client verifies `resp` and obtains a one-shot token with initial balance `c₀`. -/
  finalizeIssue : T.PendingToken → T.PK → ℕ → T.Context → T.IssueResponse → Option T.Token
  /-- Inspect the current credit balance of a token. -/
  balance : T.Token → ℕ
  /-- Client consumes `tok` to generate a one-shot pending spend state and spend proof for debit
  `debit` bound to `(pk, ctxIss, chal)`. -/
  spendReq : T.Token → T.PK → T.Context → T.Challenge → ℕ →
    ProbComp (Option (T.PendingSpend × T.SpendRequest))
  /-- Verify a spend proof under `(vk, ctxIss, chal)`. -/
  verifySpend : T.VK → T.SpendRequest → T.Context → T.Challenge → Option (VerifiedSpend T)
  /-- Optionally sign refund `refund` onto the client's next-token commitment stored in
  `refundState`. Concrete schemes are responsible for rejecting out-of-range refund amounts (such
  as `refund > maxCredit`) by returning `none`. On a reachable pending spend,
  `RefundCorrect` requires acceptance when the refund fits the chosen policy. The default
  caps `remBal + refund` at `maxCredit`, while componentwise schemes cap `refund` itself. -/
  issueRefund : T.SK → T.RefundState → ℕ → ProbComp (Option T.SpendResponse)
  /-- Extract the public refund amount encoded in `SpendResponse`. -/
  parseRefund : T.SpendResponse → Option ℕ
  /-- Client consumes `pendingSpend` and verifies `resp` to obtain the updated token. -/
  finalizeSpend : T.PendingSpend → T.PK → T.Context → T.SpendResponse → Option T.Token

/-! ### Modular multi-round correctness -/

namespace Scheme

variable {T : Types}

/-- The debit and the resulting change must both fit, even with a componentwise balance. -/
abbrev DebitFits (S : Scheme T) (bal debit : ℕ) : Prop :=
  debit ≤ bal ∧ debit ≤ S.maxCredit ∧ bal - debit ≤ S.maxCredit

/-- A componentwise token stores the refund separately from the already bounded change. -/
abbrev RefundFits (S : Scheme T) (remaining refund : ℕ) : Prop :=
  (if S.componentwise then refund else remaining + refund) ≤ S.maxCredit

/-- `S.ReachableToken kt ctxIss bal tok` holds when `tok` can be produced from an honest key triple
`kt` under `ctxIss` by initial issuance followed by zero or more honest spend-and-refund rounds,
with inductively tracked credit balance `bal`. -/
inductive ReachableToken (S : Scheme T) (kt : KeyTriple T.PK T.VK T.SK) (ctxIss : T.Context) :
    ℕ → T.Token → Prop where
  /-- Initial token produced by an honest issuance run for `0 < c₀ ≤ S.maxCredit`. -/
  | of_issue {c₀ : ℕ} {pending : T.PendingToken} {req : T.IssueRequest}
      {resp : T.IssueResponse} {tok : T.Token}
      (hkey : kt ∈ (ProbComp.eval S.keyGen).support)
      (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ S.maxCredit)
      (hreq : some (pending, req) ∈ (ProbComp.eval (S.issueReq c₀ ctxIss)).support)
      (hresp : some resp ∈ (ProbComp.eval (S.issueResp kt.sk req c₀ ctxIss)).support)
      (hfin : S.finalizeIssue pending kt.pk c₀ ctxIss resp = some tok) :
      ReachableToken S kt ctxIss c₀ tok
  /-- Updated token produced by spending `debit` from a reachable token and finalizing an honest
  refund of `refund` credits satisfying `RefundFits`. -/
  | of_spend_refund {bal debit refund : ℕ} {chal : T.Challenge}
      {tok tok' : T.Token} {psp : T.PendingSpend} {sreq : T.SpendRequest}
      {vs : VerifiedSpend T} {sresp : T.SpendResponse}
      (htok : ReachableToken S kt ctxIss bal tok)
      (hdebit_pos : 0 < debit) (hdebit_le : S.DebitFits bal debit)
      (hcap : S.RefundFits (bal - debit) refund)
      (hsreq : some (psp, sreq) ∈ (ProbComp.eval (S.spendReq tok kt.pk ctxIss chal debit)).support)
      (hver : S.verifySpend kt.vk sreq ctxIss chal = some vs)
      (href : some sresp ∈ (ProbComp.eval (S.issueRefund kt.sk vs.refundState refund)).support)
      (hfin : S.finalizeSpend psp kt.pk ctxIss sresp = some tok') :
      ReachableToken S kt ctxIss (bal - debit + refund) tok'

/-- `S.ReachablePendingSpend kt ctxIss remBal psp refSt` witnesses a client pending spend state
`psp` and matching server refund state `refSt` obtained by an honest verified spend of a reachable
token, leaving `remBal` unrefunded credits. -/
inductive ReachablePendingSpend (S : Scheme T) (kt : KeyTriple T.PK T.VK T.SK)
    (ctxIss : T.Context) : ℕ → T.PendingSpend → T.RefundState → Prop where
  | intro {bal debit : ℕ} {chal : T.Challenge} {tok : T.Token}
      {psp : T.PendingSpend} {sreq : T.SpendRequest} {vs : VerifiedSpend T}
      (htok : ReachableToken S kt ctxIss bal tok)
      (hdebit_pos : 0 < debit) (hdebit_le : S.DebitFits bal debit)
      (hsreq : some (psp, sreq) ∈ (ProbComp.eval (S.spendReq tok kt.pk ctxIss chal debit)).support)
      (hver : S.verifySpend kt.vk sreq ctxIss chal = some vs) :
      ReachablePendingSpend S kt ctxIss (bal - debit) psp vs.refundState

/-- Issuance-phase correctness: honest issuance for `0 < c₀ ≤ S.maxCredit` always succeeds and
yields a token of balance `c₀`. -/
structure IssueCorrect (S : Scheme T) : Prop where
  /-- `issueReq` succeeds whenever `0 < c₀ ≤ S.maxCredit`. -/
  issueReq_isSome :
    ∀ {c₀ ctxIss ireq?},
      0 < c₀ → c₀ ≤ S.maxCredit →
      ireq? ∈ (ProbComp.eval (S.issueReq c₀ ctxIss)).support →
      ∃ pending req, ireq? = some (pending, req)
  /-- `issueResp` accepts every honestly generated issuance request under an honest key triple. -/
  issueResp_isSome :
    ∀ {kt c₀ ctxIss pending req iresp?},
      kt ∈ (ProbComp.eval S.keyGen).support →
      0 < c₀ → c₀ ≤ S.maxCredit →
      some (pending, req) ∈ (ProbComp.eval (S.issueReq c₀ ctxIss)).support →
      iresp? ∈ (ProbComp.eval (S.issueResp kt.sk req c₀ ctxIss)).support →
      ∃ iresp, iresp? = some iresp
  /-- `finalizeIssue` succeeds on every honest issuance response and produces balance `c₀`. -/
  finalizeIssue_eq :
    ∀ {kt c₀ ctxIss pending req iresp},
      kt ∈ (ProbComp.eval S.keyGen).support →
      0 < c₀ → c₀ ≤ S.maxCredit →
      some (pending, req) ∈ (ProbComp.eval (S.issueReq c₀ ctxIss)).support →
      some iresp ∈ (ProbComp.eval (S.issueResp kt.sk req c₀ ctxIss)).support →
      ∃ tok, S.finalizeIssue pending kt.pk c₀ ctxIss iresp = some tok ∧ S.balance tok = c₀

/-- Spend-phase correctness: any reachable token with tracked balance `bal` can spend any
`0 < debit` and `S.DebitFits bal debit`, and `verifySpend` reports `vs.spent = debit`. -/
structure SpendCorrect (S : Scheme T) : Prop where
  /-- `spendReq` succeeds on reachable tokens when `0 < debit` and `S.DebitFits bal debit`. -/
  spendReq_isSome :
    ∀ {kt ctxIss bal tok chal debit sreq?},
      S.ReachableToken kt ctxIss bal tok →
      0 < debit → S.DebitFits bal debit →
      sreq? ∈ (ProbComp.eval (S.spendReq tok kt.pk ctxIss chal debit)).support →
      ∃ psp sreq, sreq? = some (psp, sreq)
  /-- `verifySpend` accepts every honest spend request and reports `vs.spent = debit`. -/
  verifySpend_eq :
    ∀ {kt ctxIss bal tok chal debit psp sreq},
      S.ReachableToken kt ctxIss bal tok →
      0 < debit → S.DebitFits bal debit →
      some (psp, sreq) ∈ (ProbComp.eval (S.spendReq tok kt.pk ctxIss chal debit)).support →
      ∃ vs, S.verifySpend kt.vk sreq ctxIss chal = some vs ∧ vs.spent = debit

/-- Refund-phase correctness: any reachable pending spend with remaining balance `remBal` accepts
any honest refund with `S.RefundFits remBal refund`, parses `refund`, and finalizes to a token
of balance `remBal + refund`. -/
structure RefundCorrect (S : Scheme T) : Prop where
  /-- `issueRefund` succeeds whenever `S.RefundFits remBal refund`. -/
  issueRefund_isSome :
    ∀ {kt ctxIss remBal psp refSt refund sresp?},
      S.ReachablePendingSpend kt ctxIss remBal psp refSt →
      S.RefundFits remBal refund →
      sresp? ∈ (ProbComp.eval (S.issueRefund kt.sk refSt refund)).support →
      ∃ sresp, sresp? = some sresp
  /-- `parseRefund` recovers the exact refund amount from every honest `issueRefund` output. -/
  parseRefund_eq :
    ∀ {kt ctxIss remBal psp refSt refund sresp},
      S.ReachablePendingSpend kt ctxIss remBal psp refSt →
      S.RefundFits remBal refund →
      some sresp ∈ (ProbComp.eval (S.issueRefund kt.sk refSt refund)).support →
      S.parseRefund sresp = some refund
  /-- `finalizeSpend` succeeds and produces an updated token with balance `remBal + refund`. -/
  finalizeSpend_eq :
    ∀ {kt ctxIss remBal psp refSt refund sresp},
      S.ReachablePendingSpend kt ctxIss remBal psp refSt →
      S.RefundFits remBal refund →
      some sresp ∈ (ProbComp.eval (S.issueRefund kt.sk refSt refund)).support →
      ∃ tok', S.finalizeSpend psp kt.pk ctxIss sresp = some tok' ∧
        S.balance tok' = remBal + refund

/-- Local multi-round ACT correctness. This checks balances and verification before server
replay filtering. `StatefulCorrect` also checks fresh nullifiers across honest clients. -/
structure Correct (S : Scheme T) : Prop
    extends IssueCorrect S, SpendCorrect S, RefundCorrect S

/-- Every reachable token of a correct ACT scheme carries its exact inductively tracked credit
balance after any number of spend-and-refund rounds. -/
theorem Correct.balance_eq_of_reachable {S : Scheme T} (hC : S.Correct)
    {kt : KeyTriple T.PK T.VK T.SK} {ctxIss : T.Context} {bal : ℕ} {tok : T.Token}
    (htok : S.ReachableToken kt ctxIss bal tok) :
    S.balance tok = bal := by
  cases htok with
  | of_issue hkey hc₀_pos hc₀_le hreq hresp hfin =>
    obtain ⟨tok₀, hfin₀, hbal⟩ := hC.finalizeIssue_eq hkey hc₀_pos hc₀_le hreq hresp
    rw [hfin] at hfin₀
    cases hfin₀
    exact hbal
  | of_spend_refund hprev hd_pos hd_le hcap hsreq hver href hfin =>
    have hpend : S.ReachablePendingSpend kt ctxIss _ _ _ :=
      .intro hprev hd_pos hd_le hsreq hver
    obtain ⟨tok', hfin', hbal⟩ := hC.finalizeSpend_eq hpend hcap href
    rw [hfin] at hfin'
    cases hfin'
    exact hbal

/-- A single client's issuance context, initial balance, and sequence of
`(challenge, debit, refund)` rounds. -/
structure ClientPlan (T : Types) where
  /-- Context used throughout the token's lifetime. -/
  context : T.Context
  /-- Credits at issuance. -/
  initial : ℕ
  /-- Successive spend and refresh operations. -/
  rounds : List (T.Challenge × ℕ × ℕ)

/-- Arithmetic validity of every prefix under the scheme's credit policy. -/
def ValidRounds (S : Scheme T) : ℕ → List (T.Challenge × ℕ × ℕ) → Prop
  | _, [] => True
  | bal, (_, debit, refund) :: rs =>
    0 < debit ∧ S.DebitFits bal debit ∧ S.RefundFits (bal - debit) refund ∧
      ValidRounds S (bal - debit + refund) rs

/-- Run a client through each spend, threading the replay database shared by all clients.
A failed operation or a duplicate spend returns `none`. -/
def runRounds [DecidableEq T.Context] [DecidableEq T.Nullifier] (S : Scheme T)
    (kt : KeyTriple T.PK T.VK T.SK) (ctx : T.Context) :
    T.Token → List (T.Challenge × ℕ × ℕ) → List (T.Context × T.Nullifier) →
      ProbComp (Option (List (T.Context × T.Nullifier)))
  | _, [], seen => pure (some seen)
  | tok, (chal, debit, refund) :: rs, seen => do
    let some (psp, req) ← S.spendReq tok kt.pk ctx chal debit | return none
    let some vs := S.verifySpend kt.vk req ctx chal | return none
    if (ctx, vs.nf) ∈ seen then return none
    let some resp ← S.issueRefund kt.sk vs.refundState refund | return none
    let some next := S.finalizeSpend psp kt.pk ctx resp | return none
    runRounds S kt ctx next rs ((ctx, vs.nf) :: seen)

/-- Independent honest issuances under one server key and one persistent replay database.
The experiment returns `true` at the first failed operation. -/
def clientsFail [DecidableEq T.Context] [DecidableEq T.Nullifier] (S : Scheme T)
    (kt : KeyTriple T.PK T.VK T.SK) :
    List (ClientPlan T) → List (T.Context × T.Nullifier) → Experiment
  | [], _ => pure false
  | p :: ps, seen => do
    let some (pending, req) ← S.issueReq p.initial p.context | return true
    let some resp ← S.issueResp kt.sk req p.initial p.context | return true
    let some tok := S.finalizeIssue pending kt.pk p.initial p.context resp | return true
    let some seen' ← S.runRounds kt p.context tok p.rounds seen | return true
    clientsFail S kt ps seen'

/-- Local correctness plus a bound on honest replay failures for all fixed workloads of at
most `budget` issuances and spends in total. This includes collisions across refreshed tokens. -/
def StatefulCorrect [DecidableEq T.Context] [DecidableEq T.Nullifier]
    (S : Scheme T) (budget : ℕ) (ε : ℝ≥0) : Prop :=
  S.Correct ∧ ∀ ps : List (ClientPlan T),
    ps.length + (ps.map fun p => p.rounds.length).sum ≤ budget →
    (∀ p ∈ ps, 0 < p.initial ∧ p.initial ≤ S.maxCredit ∧ S.ValidRounds p.initial p.rounds) →
    Experiment.succProbability (do
      let kt ← S.keyGen
      S.clientsFail kt ps []) ≤ ε

end Scheme

/-! ### Game 1: Credit Conservation / One-More Unforgeability (`ACT-CONS`) -/

section Cons

variable {T : Types}

/-- Queries available to the `ACT-CONS` adversary: issuance, split spend verification, and
one-shot refund issuance via server handles. -/
inductive ConsQuery (T : Types) where
  /-- Request initial issuance of `initialCredits` under `ctxIss`. -/
  | issue (req : T.IssueRequest) (initialCredits : ℕ) (ctxIss : T.Context)
  /-- Submit a spend request for verification and atomic double-spend recording. -/
  | spend (req : T.SpendRequest) (ctxIss : T.Context) (chal : T.Challenge)
  /-- Request a refund of `amount` credits on one-shot handle `rid` returned by `spend`. -/
  | refund (rid : ℕ) (amount : ℕ)

/-- Oracle reply type for `ConsQuery`. -/
abbrev consReply (T : Types) : ConsQuery T → Type
  | .issue _ _ _ => Option T.IssueResponse
  | .spend _ _ _ => Option (SpendReply T)
  | .refund _ _ => Option T.SpendResponse

/-- An adaptive `ACT-CONS` adversary receiving `(pk, some vk)` in `pub` mode and `(pk, none)` in
`priv` mode. -/
abbrev ConsAdversary (T : Types) := T.PK → Option T.VK → ProbOracleComp (consReply T) Unit

/-- Challenger state for `ACT-CONS`. -/
structure ConsState (T : Types) where
  /-- Accepted issuance amounts `(ctxIss, c₀)`. -/
  issued : List (T.Context × ℕ)
  /-- Accepted spend debits `(ctxIss, spent)`. -/
  spent : List (T.Context × ℕ)
  /-- Accepted refund amounts `(ctxIss, refund)`. -/
  refunded : List (T.Context × ℕ)
  /-- Double-spend store of accepted `(ctxIss, nf)` pairs. -/
  spentNfs : List (T.Context × T.Nullifier)
  /-- One-shot trusted-origin refund handles (`none` once consumed by `refund`). -/
  pendingRef : List (Option (T.Context × T.RefundState))

/-- Sum of credit amounts logged for `ctx` in an accounting list. -/
def sumForCtx {Context : Type} [DecidableEq Context]
    (entries : List (Context × ℕ)) (ctx : Context) : ℕ :=
  ((entries.filter fun e => decide (e.1 = ctx)).map Prod.snd).sum

/-- Reversing the accounting list does not change `sumForCtx`. -/
@[simp, scoped grind =] theorem sumForCtx_reverse {Context : Type} [DecidableEq Context]
    (xs : List (Context × ℕ)) (ctx : Context) :
    sumForCtx xs.reverse ctx = sumForCtx xs ctx := by
  simp only [sumForCtx, List.filter_reverse, List.map_reverse, List.sum_reverse]

/-- Rewrites `sumForCtx` over a mapped list as a filtered `Finset` sum over list indices. -/
theorem sumForCtx_eq_fin_sum {Context α : Type} [DecidableEq Context] (xs : List α)
    (ctxOf : α → Context) (valOf : α → ℕ) (ctx : Context) :
    sumForCtx (xs.map fun a => (ctxOf a, valOf a)) ctx =
      ∑ i ∈ Finset.univ.filter (fun i : Fin xs.length => ctxOf (xs.get i) = ctx),
        valOf (xs.get i) := by
  induction xs with
  | nil => simp [sumForCtx]
  | cons a xs ih =>
    change sumForCtx ((ctxOf a, valOf a) :: xs.map fun b => (ctxOf b, valOf b)) ctx =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (xs.length + 1) => ctxOf ((a :: xs).get i) = ctx),
        valOf ((a :: xs).get i)
    rw [Finset.sum_filter, Fin.sum_univ_succ, ← Finset.sum_filter]
    change sumForCtx ((ctxOf a, valOf a) :: xs.map fun b => (ctxOf b, valOf b)) ctx =
      (if ctxOf a = ctx then valOf a else 0) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin xs.length => ctxOf (xs.get i) = ctx),
          valOf (xs.get i)
    rw [← ih]
    by_cases hc : ctxOf a = ctx <;> simp [sumForCtx, hc]

/-- An injection `g` from `S` into `T` with pointwise `wA a ≤ wB (g a)` bounds `∑ a ∈ S, wA a`
by `∑ b ∈ T, wB b`. -/
theorem sum_attach_le_of_inj {α β : Type} {S : Finset α} {T : Finset β}
    (g : {a // a ∈ S} → β) (wA : α → ℕ) (wB : β → ℕ)
    (hmem : ∀ a : {a // a ∈ S}, g a ∈ T)
    (hinj : Function.Injective g)
    (hle : ∀ a : {a // a ∈ S}, wA a.val ≤ wB (g a)) :
    ∑ a ∈ S, wA a ≤ ∑ b ∈ T, wB b := by
  classical
  calc ∑ a ∈ S, wA a
      = ∑ a : {a // a ∈ S}, wA a.val := (Finset.sum_attach S wA).symm
    _ ≤ ∑ a : {a // a ∈ S}, wB (g a) := Finset.sum_le_sum fun a _ => hle a
    _ = ∑ b ∈ Finset.univ.image g, wB b :=
        (Finset.sum_image (f := wB) fun _ _ _ _ h => hinj h).symm
    _ ≤ ∑ b ∈ T, wB b :=
        Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr fun a _ => hmem a)

/-- Total credits issued in context `ctx`. -/
def ConsState.totalIssued [DecidableEq T.Context] (st : ConsState T) (ctx : T.Context) : ℕ :=
  sumForCtx st.issued ctx

/-- Total credits accepted in spends in context `ctx`. -/
def ConsState.totalSpent [DecidableEq T.Context] (st : ConsState T) (ctx : T.Context) : ℕ :=
  sumForCtx st.spent ctx

/-- Total credits refunded in context `ctx`. -/
def ConsState.totalRefunded [DecidableEq T.Context] (st : ConsState T) (ctx : T.Context) : ℕ :=
  sumForCtx st.refunded ctx

/-- Stateful challenger oracle for `ACT-CONS`. -/
def consOracle [DecidableEq T.Context] [DecidableEq T.Nullifier]
    (S : Scheme T) (kt : KeyTriple T.PK T.VK T.SK) (q : ConsQuery T) :
    StateT (ConsState T) ProbComp (consReply T q) := fun st =>
  match q with
  | .issue req c₀ ctxIss =>
    if !(decide (0 < c₀ ∧ c₀ ≤ S.maxCredit)) then
      pure (none, st)
    else do
      match ← S.issueResp kt.sk req c₀ ctxIss with
      | none => return (none, st)
      | some resp => return (some resp, { st with issued := (ctxIss, c₀) :: st.issued })
  | .spend req ctxIss chal =>
    match S.verifySpend kt.vk req ctxIss chal with
    | none => pure (none, st)
    | some vs =>
      if decide ((ctxIss, vs.nf) ∈ st.spentNfs) then
        pure (none, st)
      else
        let rid := st.pendingRef.length
        let st' := { st with
          spent := (ctxIss, vs.spent) :: st.spent
          spentNfs := (ctxIss, vs.nf) :: st.spentNfs
          pendingRef := st.pendingRef ++ [some (ctxIss, vs.refundState)] }
        pure (some ⟨vs.nf, vs.spent, rid⟩, st')
  | .refund rid amount =>
    match st.pendingRef[rid]? with
    | some (some (ctxIss, refSt)) => do
      let stConsumed := { st with pendingRef := st.pendingRef.set rid none }
      match ← S.issueRefund kt.sk refSt amount with
      | none => return (none, stConsumed)
      | some resp =>
        return (some resp, { stConsumed with refunded := (ctxIss, amount) :: stConsumed.refunded })
    | _ => pure (none, st)

/-- Winning predicate for `ACT-CONS`: there exists some context `ctx` with accepted spends where
`totalSpent ctx > totalIssued ctx + totalRefunded ctx`. -/
def consAccept [DecidableEq T.Context] (st : ConsState T) : Bool :=
  (st.spent.map Prod.fst).any fun ctx =>
    decide (st.totalIssued ctx + st.totalRefunded ctx < st.totalSpent ctx)

/-- The `ACT-CONS` security experiment in verifiability mode `mode`. -/
def consExperiment [DecidableEq T.Context] [DecidableEq T.Nullifier]
    (S : Scheme T) (mode : VerifiabilityMode) (A : ConsAdversary T) : Experiment := do
  let kt ← S.keyGen
  let (_, st) ← ((A kt.pk (mode.exposedKey kt)).runState (consOracle S kt)).run ⟨[], [], [], [], []⟩
  return consAccept st

/-- Asymptotic `ACT-CONS` credit-conservation security over a family of schemes in verifiability
mode `mode`, novel to this library. No formal security game is stated in [VOLEACT2026]; this
definition states an original abstract primitive-level game over caller-supplied `(F, toAdv,
Admissible)` (modeling computational security only when `Admissible` captures efficient
adversaries), so it neither follows from nor implies a standard hardness assumption here (concrete
protocol reductions remain open under #7068), while `.pub` implies `.priv` via
`creditConserving_priv_of_pub`. Plausible: trivially satisfied by an always-rejecting scheme
(`verifySpend := fun _ _ _ _ => none`) and falsified on insecure schemes (`toyActScheme` in
`CslibFrontierTests.Crypto.AnonymousTokenGames`). -/
def CreditConserving {T : ℕ → Types}
    [∀ n, DecidableEq (T n).Context] [∀ n, DecidableEq (T n).Nullifier]
    (F : ∀ n, Scheme (T n)) (mode : VerifiabilityMode)
    {Adversary : Type*} (toAdv : Adversary → ∀ n, ConsAdversary (T n))
    (Admissible : Adversary → Prop) : Prop :=
  Game.Indistinguishable
    (fun A n => ProbComp.eval (consExperiment (F n) mode (toAdv A n)))
    (fun _ _ => PMF.pure false)
    Admissible

/-- Lift a privately verifiable `ACT-CONS` adversary to a publicly verifiable one by ignoring the
extra `Option T.VK` input. -/
def liftPrivConsAdversary (A : ConsAdversary T) : ConsAdversary T :=
  fun pk _ => A pk none

/-- Publicly verifiable `ACT-CONS` security implies privately verifiable `ACT-CONS` security
whenever the adversary class is closed under ignoring `vk`. -/
theorem creditConserving_priv_of_pub {T : ℕ → Types}
    [∀ n, DecidableEq (T n).Context] [∀ n, DecidableEq (T n).Nullifier]
    (F : ∀ n, Scheme (T n))
    {Adversary : Type*} (toAdv : Adversary → ∀ n, ConsAdversary (T n))
    (Admissible : Adversary → Prop)
    (hlift : ∀ A, Admissible A → ∃ B, Admissible B ∧
      ∀ n, toAdv B n = liftPrivConsAdversary (toAdv A n))
    (hpub : CreditConserving F .pub toAdv Admissible) :
    CreditConserving F .priv toAdv Admissible := by
  intro A hA
  rcases hlift A hA with ⟨B, hB, hEq⟩
  refine (hpub B hB).congr fun n => ?_
  dsimp only
  rw [hEq n]
  rfl

/-- Refund handles are strictly one-shot: after any supported `consOracle ... (.refund rid a₁)`
transition, a second `.refund rid a₂` immediately returns `none` without modifying the state. -/
theorem consOracle_refund_oneShot [DecidableEq T.Context] [DecidableEq T.Nullifier]
    (S : Scheme T) (kt : KeyTriple T.PK T.VK T.SK)
    (rid a₁ a₂ : ℕ) (st st₁ : ConsState T) (r₁ : Option T.SpendResponse)
    (h1 : (r₁, st₁) ∈ (ProbComp.eval ((consOracle S kt (.refund rid a₁)).run st)).support) :
    ProbComp.eval ((consOracle S kt (.refund rid a₂)).run st₁) = PMF.pure (none, st₁) := by
  change (r₁, st₁) ∈ (ProbComp.eval (consOracle S kt (.refund rid a₁) st)).support at h1
  -- After the first `.refund rid`, slot `rid` is either out of bounds or cleared to `some none`.
  have hslot : st₁.pendingRef[rid]? = none ∨ st₁.pendingRef[rid]? = some none := by
    simp only [consOracle] at h1
    cases hget : st.pendingRef[rid]? with
    | none =>
      simp only [hget, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at h1
      obtain ⟨_, rfl⟩ := h1
      exact Or.inl hget
    | some slot =>
      cases slot with
      | none =>
        simp only [hget, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at h1
        obtain ⟨_, rfl⟩ := h1
        exact Or.inr hget
      | some entry =>
        rcases entry with ⟨ctxIss, refSt⟩
        have hlt : rid < st.pendingRef.length := by
          by_contra hge
          have hnone : st.pendingRef[rid]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge)
          rw [hnone] at hget
          cases hget
        simp only [hget, ProbComp.eval_bind, PMF.mem_support_bind_iff] at h1
        rcases h1 with ⟨resp?, _, hpost⟩
        cases resp? with
        | none | some _ =>
          simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hpost
          obtain ⟨_, rfl⟩ := hpost
          exact Or.inr (by simp [List.getElem?_set_self hlt])
  -- A second `.refund rid` sees the cleared slot and immediately returns `(none, st₁)`.
  change ProbComp.eval (consOracle S kt (.refund rid a₂) st₁) = PMF.pure (none, st₁)
  simp only [consOracle]
  rcases hslot with hnone | hsomenone
  · simp [hnone]
  · simp [hsomenone]

end Cons

/-! ### Game 2: Spend Challenge Binding (`ACT-ChalBind`) -/

section ChalBind

variable {T : Types}

/-- An honest client's live ACT token with its issuance context. -/
structure HonestToken (T : Types) where
  /-- Issuance context bound into the token. -/
  ctxIss : T.Context
  /-- Client's one-shot ACT token. -/
  token : T.Token

/-- An honest client's pending spend awaiting an optional refund response. -/
structure HonestPendingSpend (T : Types) where
  /-- Issuance context of the spent token. -/
  ctxIss : T.Context
  /-- One-shot pending spend state. -/
  pending : T.PendingSpend

/-- Logged honest spend tuple `(nf, ctxIss, chal, spent)`. -/
structure ChalBindEntry (T : Types) where
  /-- Nullifier revealed by the honest spend. -/
  nf : T.Nullifier
  /-- Issuance context of the honest spend. -/
  ctxIss : T.Context
  /-- Challenge bound into the honest spend. -/
  chal : T.Challenge
  /-- Credit debit of the honest spend. -/
  spent : ℕ

instance [DecidableEq T.Context] [DecidableEq T.Challenge] [DecidableEq T.Nullifier] :
    DecidableEq (ChalBindEntry T) := fun e₁ e₂ =>
  match e₁, e₂ with
  | ⟨nf₁, ci₁, ch₁, s₁⟩, ⟨nf₂, ci₂, ch₂, s₂⟩ =>
    if h : nf₁ = nf₂ ∧ ci₁ = ci₂ ∧ ch₁ = ch₂ ∧ s₁ = s₂ then
      isTrue (by rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl)
    else
      isFalse (by rintro ⟨⟩; exact h ⟨rfl, rfl, rfl, rfl⟩)

/-- Queries available to the `ACT-ChalBind` adversary: colluding-client `(issue, spend, refund)`
plus honest-client issuance, spend, and refund finalization. -/
inductive ChalBindQuery (T : Types) where
  /-- Colluding-client issuance query. -/
  | issue (req : T.IssueRequest) (initialCredits : ℕ) (ctxIss : T.Context)
  /-- Colluding-client spend verification query. -/
  | spend (req : T.SpendRequest) (ctxIss : T.Context) (chal : T.Challenge)
  /-- Colluding-client refund query on handle `rid`. -/
  | refund (rid : ℕ) (amount : ℕ)
  /-- Trigger an honest client to issue a token with `initialCredits` under `ctxIss`. -/
  | clientIssue (initialCredits : ℕ) (ctxIss : T.Context)
  /-- Trigger honest client token `tid` to spend `debit` under `chal`. -/
  | clientSpend (tid : ℕ) (chal : T.Challenge) (debit : ℕ)
  /-- Deliver `resp` to honest client pending spend `psid`. -/
  | clientFinalize (psid : ℕ) (resp : T.SpendResponse)

/-- Reply to `ChalBindQuery.clientIssue`, returning the newly issued honest client token handle
and issuance transcript `(req, resp)`. -/
structure ClientIssueReply (T : Types) where
  /-- Handle (`tid`) assigned to the newly issued honest client token. -/
  tid : ℕ
  /-- Blinded issuance request sent by the honest client. -/
  req : T.IssueRequest
  /-- Issuance response returned by the issuer. -/
  resp : T.IssueResponse

/-- Oracle reply type for `ACT.ChalBindQuery`. -/
abbrev chalBindReply (T : Types) : ChalBindQuery T → Type
  | .issue _ _ _ => Option T.IssueResponse
  | .spend _ _ _ => Option (SpendReply T)
  | .refund _ _ => Option T.SpendResponse
  | .clientIssue _ _ => Option (ClientIssueReply T)
  | .clientSpend _ _ _ => Option (ℕ × T.SpendRequest)
  | .clientFinalize _ _ => Option ℕ

/-- Final output of an `ACT-ChalBind` adversary attempting to hijack an honest nullifier under a
fresh `(ctxIss, chal, spent)` tuple. -/
structure ChalBindOutput (T : Types) where
  /-- Target spend request. -/
  req : T.SpendRequest
  /-- Target issuance context. -/
  ctxIss : T.Context
  /-- Target spend challenge. -/
  chal : T.Challenge

/-- An adaptive `ACT-ChalBind` adversary. -/
abbrev ChalBindAdversary (T : Types) :=
  T.PK → Option T.VK → ProbOracleComp (chalBindReply T) (ChalBindOutput T)

/-- Challenger state for `ACT-ChalBind`. -/
structure ChalBindState (T : Types) where
  /-- One-shot server refund handles for colluding-client spends. -/
  pendingRef : List (Option T.RefundState)
  /-- Accepted context/nullifier pairs for server spends. -/
  spentNfs : List (T.Context × T.Nullifier)
  /-- Honest client live tokens (`none` once consumed by `clientSpend`). -/
  tokens : List (Option (HonestToken T))
  /-- Honest client pending spends (`none` once finalized by `clientFinalize`). -/
  pendingSpends : List (Option (HonestPendingSpend T))
  /-- Context-scoped `(ctxIss, nf)` pairs emitted by honest client spends. -/
  honestNullifiers : List (T.Context × T.Nullifier)
  /-- Exact `(nf, ctxIss, chal, spent)` tuples emitted by honest client spends. -/
  logged : List (ChalBindEntry T)

/-- Stateful challenger oracle for `ACT-ChalBind`. -/
def chalBindOracle [DecidableEq T.Context] [DecidableEq T.Nullifier]
    (S : Scheme T) (kt : KeyTriple T.PK T.VK T.SK) (q : ChalBindQuery T) :
    StateT (ChalBindState T) ProbComp (chalBindReply T q) :=
  match q with
  | .issue req c₀ ctxIss =>
    if !(decide (0 < c₀ ∧ c₀ ≤ S.maxCredit)) then
      return none
    else
      StateT.lift (S.issueResp kt.sk req c₀ ctxIss)
  | .spend req ctxIss chal => do
    let some vs := S.verifySpend kt.vk req ctxIss chal | return none
    let st ← get
    if decide ((ctxIss, vs.nf) ∈ st.spentNfs) then return none
    let rid := st.pendingRef.length
    set { st with
      spentNfs := (ctxIss, vs.nf) :: st.spentNfs
      pendingRef := st.pendingRef ++ [some vs.refundState] }
    return some ⟨vs.nf, vs.spent, rid⟩
  | .refund rid amount => do
    let st ← get
    let some (some refSt) := st.pendingRef[rid]? | return none
    set { st with pendingRef := st.pendingRef.set rid none }
    StateT.lift (S.issueRefund kt.sk refSt amount)
  | .clientIssue c₀ ctxIss => do
    if !(decide (0 < c₀ ∧ c₀ ≤ S.maxCredit)) then return none
    let some (pending, req) ← StateT.lift (S.issueReq c₀ ctxIss) | return none
    let some resp ← StateT.lift (S.issueResp kt.sk req c₀ ctxIss) | return none
    let some tok := S.finalizeIssue pending kt.pk c₀ ctxIss resp | return none
    let st ← get
    let tid := st.tokens.length
    set { st with tokens := st.tokens ++ [some (HonestToken.mk ctxIss tok)] }
    return some ⟨tid, req, resp⟩
  | .clientSpend tid chal debit => do
    let st ← get
    let some (some ht) := st.tokens[tid]? | return none
    let some (psp, sreq) ← StateT.lift (S.spendReq ht.token kt.pk ht.ctxIss chal debit)
      | return none
    let psid := st.pendingSpends.length
    let tokens' := st.tokens.set tid none
    let pendingSpends' := st.pendingSpends ++ [some (HonestPendingSpend.mk ht.ctxIss psp)]
    match S.verifySpend kt.vk sreq ht.ctxIss chal with
    | none =>
      set { st with tokens := tokens', pendingSpends := pendingSpends' }
      return some (psid, sreq)
    | some vs =>
      set { st with
        tokens := tokens'
        pendingSpends := pendingSpends'
        honestNullifiers := (ht.ctxIss, vs.nf) :: st.honestNullifiers
        logged := ⟨vs.nf, ht.ctxIss, chal, vs.spent⟩ :: st.logged }
      return some (psid, sreq)
  | .clientFinalize psid resp => do
    let st ← get
    let some (some hps) := st.pendingSpends[psid]? | return none
    let some tok' := S.finalizeSpend hps.pending kt.pk hps.ctxIss resp | return none
    let tid := st.tokens.length
    set { st with
      pendingSpends := st.pendingSpends.set psid none
      tokens := st.tokens ++ [some (HonestToken.mk hps.ctxIss tok')] }
    return some tid

/-- Winning predicate for `ACT-ChalBind`: the submitted spend verifies, reuses a context-scoped
honest `(ctxIss, nf)` pair that has not already been spent at the server (`∉ st.spentNfs`), and
differs from every logged honest `(nf, ctxIss, chal, spent)` tuple. -/
def chalBindAccept [DecidableEq T.Context] [DecidableEq T.Challenge] [DecidableEq T.Nullifier]
    (S : Scheme T) (vk : T.VK) (st : ChalBindState T) (out : ChalBindOutput T) : Bool :=
  match S.verifySpend vk out.req out.ctxIss out.chal with
  | none => false
  | some vs =>
    let entry : ChalBindEntry T := ⟨vs.nf, out.ctxIss, out.chal, vs.spent⟩
    decide ((out.ctxIss, vs.nf) ∈ st.honestNullifiers ∧
      (out.ctxIss, vs.nf) ∉ st.spentNfs ∧ entry ∉ st.logged)

/-- The `ACT-ChalBind` experiment in verifiability mode `mode`. -/
def chalBindExperiment [DecidableEq T.Context] [DecidableEq T.Challenge] [DecidableEq T.Nullifier]
    (S : Scheme T) (mode : VerifiabilityMode) (A : ChalBindAdversary T) : Experiment := do
  let kt ← S.keyGen
  let (out, st) ←
    ((A kt.pk (mode.exposedKey kt)).runState (chalBindOracle S kt)).run ⟨[], [], [], [], [], []⟩
  return chalBindAccept S kt.vk st out

/-- Oracle adapter for spend-hijacking / malleation-only challenge binding: disables colluding
`.issue` queries (`return none`) while keeping `.spend`, `.refund`, and all honest-client queries.
Used for direct-nullifier (`deriveNf = id`) schemes where colluding `.issue` trivially enables
nullifier-squatting. -/
def chalBindNoIssueOracle [DecidableEq T.Context] [DecidableEq T.Nullifier]
    (S : Scheme T) (kt : KeyTriple T.PK T.VK T.SK) (q : ChalBindQuery T) :
    StateT (ChalBindState T) ProbComp (chalBindReply T q) :=
  match q with
  | .issue _ _ _ => return none
  | .spend req ctxIss chal => chalBindOracle S kt (.spend req ctxIss chal)
  | .refund rid amount => chalBindOracle S kt (.refund rid amount)
  | .clientIssue c₀ ctxIss => chalBindOracle S kt (.clientIssue c₀ ctxIss)
  | .clientSpend tid chal debit => chalBindOracle S kt (.clientSpend tid chal debit)
  | .clientFinalize psid resp => chalBindOracle S kt (.clientFinalize psid resp)

/-- Spend-hijacking / malleation-only `ACT-ChalBind` experiment: identical to `chalBindExperiment`
except colluding `.issue` queries are disabled via `chalBindNoIssueOracle`, so freshly minted
colluding tokens reusing an observed honest nullifier are excluded. -/
def chalBindNoIssueExperiment [DecidableEq T.Context] [DecidableEq T.Challenge]
    [DecidableEq T.Nullifier]
    (S : Scheme T) (mode : VerifiabilityMode) (A : ChalBindAdversary T) : Experiment := do
  let kt ← S.keyGen
  let (out, st) ←
    ((A kt.pk (mode.exposedKey kt)).runState (chalBindNoIssueOracle S kt)).run
      ⟨[], [], [], [], [], []⟩
  return chalBindAccept S kt.vk st out

/-- Asymptotic `ACT-ChalBind` spend challenge-binding security over a family of schemes in
verifiability mode `mode`, novel to this library. No formal security game is stated in
[VOLEACT2026]; this definition states an original abstract primitive-level game over
caller-supplied `(F, toAdv, Admissible)` (modeling computational security only when `Admissible`
captures efficient adversaries), so it neither follows from nor implies a standard hardness
assumption here (concrete protocol reductions remain open under #7068), while `.pub` implies
`.priv` via `challengeBinding_priv_of_pub`.

Because `chalBindOracle` exposes colluding-client `.issue` queries, `ChallengeBinding` enforces
both spend-proof challenge binding and resistance to nullifier-squatting: it requires
non-invertible nullifier derivation (such as a one-way `deriveNf`) or issuer-contributed nullifier
randomness, and fails with probability `1` on `Scheme.Correct` direct-nullifier (`deriveNf = id`)
schemes (including `VoleAct.voleActConfig`, `ACTMQ.actCom`, and `Unlinkability.validStatement`).
`chalBindAccept` scopes honest nullifiers by `ctxIss` and requires `(out.ctxIss, vs.nf) ∉ spentNfs`,
blocking cross-context reuse and post-`.spend` replays. For direct-nullifier schemes targeting only
spend-proof malleation / challenge hijacking without colluding `.issue`, use
`chalBindNoIssueExperiment`.

Plausible: satisfied by the always-rejecting scheme `verifySpend := none` for arbitrary adversary
classes and by `Scheme.Correct` one-way-derived-nullifier schemes (witnessed below for the fixed
3-query squatting-adversary template `lamportSquatAdv (post n)`, conditional on preimage resistance
of `f`), while falsified both on challenge-ignoring schemes (`malleableActScheme` in
`CslibFrontierTests.Crypto.AnonymousTokenGames`) and on `Scheme.Correct` authenticated
direct-nullifier (`deriveNf = id`) schemes via nullifier-squatting.

The class must contain an admissible adversary. An adversary family outputs a context, a challenge
and a spend request at every `n`, so a single `n` where one of these types is empty leaves no
adversary families; the property then fails instead of holding for every scheme family. -/
def ChallengeBinding {T : ℕ → Types}
    [∀ n, DecidableEq (T n).Context] [∀ n, DecidableEq (T n).Challenge]
    [∀ n, DecidableEq (T n).Nullifier]
    (F : ∀ n, Scheme (T n)) (mode : VerifiabilityMode)
    {Adversary : Type*} (toAdv : Adversary → ∀ n, ChalBindAdversary (T n))
    (Admissible : Adversary → Prop) : Prop :=
  (∃ A, Admissible A) ∧ Game.Indistinguishable
    (fun A n => ProbComp.eval (chalBindExperiment (F n) mode (toAdv A n)))
    (fun _ _ => PMF.pure false)
    Admissible

/-- Lift a `priv`-mode `ACT-ChalBind` adversary to `pub` mode. -/
def liftPrivChalBindAdversary (A : ChalBindAdversary T) : ChalBindAdversary T :=
  fun pk _ => A pk none

/-- Publicly verifiable `ACT-ChalBind` implies privately verifiable `ACT-ChalBind` whenever the
adversary class is closed under ignoring `vk`. -/
theorem challengeBinding_priv_of_pub {T : ℕ → Types}
    [∀ n, DecidableEq (T n).Context] [∀ n, DecidableEq (T n).Challenge]
    [∀ n, DecidableEq (T n).Nullifier]
    (F : ∀ n, Scheme (T n))
    {Adversary : Type*} (toAdv : Adversary → ∀ n, ChalBindAdversary (T n))
    (Admissible : Adversary → Prop)
    (hlift : ∀ A, Admissible A → ∃ B, Admissible B ∧
      ∀ n, toAdv B n = liftPrivChalBindAdversary (toAdv A n))
    (hpub : ChallengeBinding F .pub toAdv Admissible) :
    ChallengeBinding F .priv toAdv Admissible := by
  refine ⟨hpub.1, fun A hA => ?_⟩
  rcases hlift A hA with ⟨B, hB, hEq⟩
  refine (hpub.2 B hB).congr fun n => ?_
  dsimp only
  rw [hEq n]
  rfl

/-! #### Challenge-binding soundness witnesses (direct-`nf`, replay/context guards, one-way `nf`) -/

private structure DirectNfAuth (PK VK SK Sig Y : Type) where
  keyGen : ProbComp (KeyTriple PK VK SK)
  sign : SK → ℕ × (Y × Y) × ℕ → ProbComp Sig
  verify : VK → ℕ × (Y × Y) × ℕ → Sig → Bool
  correct : ∀ kt ∈ (ProbComp.eval keyGen).support, ∀ m σ,
    σ ∈ (ProbComp.eval (sign kt.sk m)).support → verify kt.vk m σ = true

private structure DirectNfPend (X : Type) where
  nf : ℕ
  r₀ : X
  r₁ : X
  ctx : ℕ
  bal : ℕ

private structure DirectNfTok (Sig X : Type) where
  nf : ℕ
  r₀ : X
  r₁ : X
  ctx : ℕ
  bal : ℕ
  sig : Sig

private structure DirectNfSReq (Sig X Y : Type) where
  nf : ℕ
  com : Y × Y
  ctx : ℕ
  chal : Bool
  debit : ℕ
  sig : Option Sig
  wit : X
  nextCom : Y × Y

private abbrev directNfTypes (PK VK SK Sig X Y : Type) : Types where
  PK := PK
  VK := VK
  SK := SK
  Context := ℕ
  Challenge := Bool
  Nullifier := ℕ
  PendingToken := DirectNfPend X
  Token := DirectNfTok Sig X
  PendingSpend := DirectNfPend X
  RefundState := ℕ × (Y × Y) × ℕ
  IssueRequest := ℕ × (Y × Y)
  IssueResponse := ℕ × (Y × Y) × ℕ × Sig
  SpendRequest := DirectNfSReq Sig X Y
  SpendResponse := ℕ × Sig

private noncomputable def directNfScheme {PK VK SK Sig X Y : Type} [DecidableEq Y]
    (auth : DirectNfAuth PK VK SK Sig Y) (sampleX : ProbComp X) (f : X → Y) :
    Scheme (directNfTypes PK VK SK Sig X Y) where
  maxCredit := 10
  maxCredit_pos := by decide
  keyGen := auth.keyGen
  issueReq c₀ ctx :=
    if 0 < c₀ ∧ c₀ ≤ 10 then do
      let r₀ ← sampleX
      let r₁ ← sampleX
      return some (⟨0, r₀, r₁, ctx, c₀⟩, (0, (f r₀, f r₁)))
    else pure none
  issueResp sk req c₀ ctx :=
    if 0 < c₀ ∧ c₀ ≤ 10 then do
      let σ ← auth.sign sk (req.1, req.2, ctx)
      return some (req.1, req.2, c₀, σ)
    else pure none
  finalizeIssue pend _ c₀ ctx resp :=
    if pend.nf = resp.1 ∧ (f pend.r₀, f pend.r₁) = resp.2.1 ∧
        pend.ctx = ctx ∧ resp.2.2.1 = c₀ ∧ 0 < c₀ ∧ c₀ ≤ 10 then
      some ⟨resp.1, pend.r₀, pend.r₁, ctx, c₀, resp.2.2.2⟩
    else none
  balance tok := tok.bal
  spendReq tok _ ctx chal debit :=
    if tok.ctx = ctx ∧ 0 < debit ∧ debit ≤ tok.bal ∧ debit ≤ 10 then do
      let r₀' ← sampleX
      let r₁' ← sampleX
      return some (⟨tok.nf + 1, r₀', r₁', ctx, tok.bal - debit⟩,
        ⟨tok.nf, (f tok.r₀, f tok.r₁), ctx, chal, debit, some tok.sig,
          if chal then tok.r₁ else tok.r₀, (f r₀', f r₁')⟩)
    else pure none
  verifySpend vk sreq ctx chal :=
    match sreq.sig with
    | none => none
    | some σ =>
      if auth.verify vk (sreq.nf, sreq.com, ctx) σ ∧
          sreq.ctx = ctx ∧ sreq.chal = chal ∧ 0 < sreq.debit ∧ sreq.debit ≤ 10 ∧
          (if chal then f sreq.wit = sreq.com.2 else f sreq.wit = sreq.com.1) then
        some ⟨sreq.nf, sreq.debit, (sreq.nf + 1, sreq.nextCom, ctx)⟩
      else none
  issueRefund sk refSt refund :=
    if refund ≤ 10 then do
      let σ' ← auth.sign sk refSt
      return some (refund, σ')
    else pure none
  parseRefund resp := some resp.1
  finalizeSpend psp _ ctx resp :=
    if psp.ctx = ctx ∧ psp.bal + resp.1 ≤ 10 then
      some ⟨psp.nf, psp.r₀, psp.r₁, ctx, psp.bal + resp.1, resp.2⟩
    else none

private theorem directNfScheme_reachable {PK VK SK Sig X Y : Type} [DecidableEq Y]
    (auth : DirectNfAuth PK VK SK Sig Y) (sampleX : ProbComp X) (f : X → Y) {kt ctx bal tok}
    (htok : (directNfScheme auth sampleX f).ReachableToken kt ctx bal tok) :
    kt ∈ (ProbComp.eval auth.keyGen).support ∧ tok.ctx = ctx ∧ tok.bal = bal ∧ bal ≤ 10 ∧
      auth.verify kt.vk (tok.nf, (f tok.r₀, f tok.r₁), ctx) tok.sig = true := by
  induction htok with
  | of_issue hkey hpos hle hreq hresp hfin =>
    simp only [directNfScheme] at hkey hle
    supp_cases hreq [directNfScheme, hpos, hle, and_self, ↓reduceIte] with ⟨r₀, _, r₁, _, rfl, rfl⟩
    supp_cases hresp [directNfScheme, hpos, hle, and_self, ↓reduceIte, Option.some.injEq] with
      ⟨σ, hσ, rfl⟩
    simp only [directNfScheme, hpos, hle, and_self, ↓reduceIte, Option.some.injEq] at hfin
    subst hfin
    exact ⟨hkey, rfl, rfl, hle, auth.correct kt hkey _ σ hσ⟩
  | of_spend_refund _ hd_pos hd_le hcap hsreq hver href hfin ih =>
    obtain ⟨hkey, hctx, hbal, _, hsig⟩ := ih
    simp only [directNfScheme, Scheme.DebitFits, Scheme.RefundFits, Bool.false_eq_true,
      ↓reduceIte] at hd_le hcap
    have hrl : _ ≤ 10 := Nat.le_trans (Nat.le_add_left _ _) hcap
    supp_cases hsreq [directNfScheme, hctx, hbal, hd_pos, hd_le.1, hd_le.2.1, and_self,
      ↓reduceIte] with ⟨r₀', _, r₁', _, rfl, rfl⟩
    have hvs : _ = some _ := hver
    cases ‹Bool› <;>
      simp only [directNfScheme, hsig, hd_pos, hd_le.2.1, and_self, Bool.false_eq_true,
        ↓reduceIte, Option.some.injEq] at hvs <;>
      subst hvs <;>
      (supp_cases href [directNfScheme, hrl, ↓reduceIte, Option.some.injEq] with ⟨σ', hσ', rfl⟩) <;>
      simp only [directNfScheme, hcap, and_self, ↓reduceIte, Option.some.injEq] at hfin <;>
      subst hfin <;>
      exact ⟨hkey, rfl, rfl, hcap, auth.correct kt hkey _ σ' hσ'⟩

private theorem directNfScheme_correct {PK VK SK Sig X Y : Type} [DecidableEq Y]
    (auth : DirectNfAuth PK VK SK Sig Y) (sampleX : ProbComp X) (f : X → Y) :
    (directNfScheme auth sampleX f).Correct where
  issueReq_isSome hpos hle hmem := by
    simp only [directNfScheme] at hle
    supp_cases hmem [directNfScheme, hpos, hle, and_self, ↓reduceIte] with ⟨r₀, _, r₁, _, rfl⟩
    exact ⟨_, _, rfl⟩
  issueResp_isSome _ hpos hle _ hmem := by
    simp only [directNfScheme] at hle
    supp_cases hmem [directNfScheme, hpos, hle, and_self, ↓reduceIte] with ⟨σ, _, rfl⟩
    exact ⟨_, rfl⟩
  finalizeIssue_eq _ hpos hle hreq hresp := by
    simp only [directNfScheme] at hle
    supp_cases hreq [directNfScheme, hpos, hle, and_self, ↓reduceIte] with ⟨r₀, _, r₁, _, rfl, rfl⟩
    supp_cases hresp [directNfScheme, hpos, hle, and_self, ↓reduceIte, Option.some.injEq] with
      ⟨σ, _, rfl⟩
    simp [directNfScheme, hpos, hle]
  spendReq_isSome htok hd_pos hd_le hmem := by
    obtain ⟨_, hctx, hbal, _, _⟩ := directNfScheme_reachable auth sampleX f htok
    simp only [directNfScheme, Scheme.DebitFits] at hd_le
    supp_cases hmem [directNfScheme, hctx, hbal, hd_pos, hd_le.1, hd_le.2.1, and_self,
      ↓reduceIte] with ⟨_, _, _, _, rfl⟩
    exact ⟨_, _, rfl⟩
  verifySpend_eq htok hd_pos hd_le hsreq := by
    obtain ⟨_, hctx, hbal, _, hsig⟩ := directNfScheme_reachable auth sampleX f htok
    simp only [directNfScheme, Scheme.DebitFits] at hd_le
    supp_cases hsreq [directNfScheme, hctx, hbal, hd_pos, hd_le.1, hd_le.2.1, and_self,
      ↓reduceIte] with ⟨_, _, _, _, _, rfl⟩
    cases ‹Bool› <;> simp [directNfScheme, hsig, hd_pos, hd_le.2.1]
  issueRefund_isSome _ hcap hmem := by
    simp only [directNfScheme, Scheme.RefundFits, Bool.false_eq_true, ↓reduceIte] at hcap
    have hrl : _ ≤ 10 := Nat.le_trans (Nat.le_add_left _ _) hcap
    supp_cases hmem [directNfScheme, hrl, ↓reduceIte] with ⟨_, _, rfl⟩
    exact ⟨_, rfl⟩
  parseRefund_eq _ hcap href := by
    simp only [directNfScheme, Scheme.RefundFits, Bool.false_eq_true, ↓reduceIte] at hcap
    have hrl : _ ≤ 10 := Nat.le_trans (Nat.le_add_left _ _) hcap
    supp_cases href [directNfScheme, hrl, ↓reduceIte, Option.some.injEq] with ⟨_, _, rfl⟩
    rfl
  finalizeSpend_eq hpend hcap href := by
    cases hpend with
    | intro htok hd_pos hd_le hsreq _ =>
      obtain ⟨_, hctx, hbal, _, _⟩ := directNfScheme_reachable auth sampleX f htok
      simp only [directNfScheme, Scheme.DebitFits, Scheme.RefundFits, Bool.false_eq_true,
        ↓reduceIte] at hd_le hcap
      have hrl : _ ≤ 10 := Nat.le_trans (Nat.le_add_left _ _) hcap
      supp_cases hsreq [directNfScheme, hctx, hbal, hd_pos, hd_le.1, hd_le.2.1, and_self,
        ↓reduceIte] with ⟨_, _, _, _, rfl, _⟩
      supp_cases href [directNfScheme, hrl, ↓reduceIte, Option.some.injEq] with ⟨_, _, rfl⟩
      simp [directNfScheme, hcap]

private abbrev macDirectNfTypes : Types :=
  directNfTypes Unit (Fin 2) (Fin 2) (Fin 2 × (ℕ × (Bool × Bool) × ℕ)) Bool Bool

private noncomputable def macAuth :
    DirectNfAuth Unit (Fin 2) (Fin 2) (Fin 2 × (ℕ × (Bool × Bool) × ℕ)) Bool where
  keyGen := (fun k => ⟨(), k, k⟩) <$> ProbComp.unifFin 1
  sign k m := pure (k, m)
  verify k m σ := decide (σ = (k, m))
  correct kt hkt m σ hσ := by
    supp_cases hkt with ⟨k, _, rfl⟩
    supp_cases hσ
    simp

private theorem macAuth_keyGen_vk_eq_sk {kt} (h : kt ∈ (ProbComp.eval macAuth.keyGen).support) :
    kt.vk = kt.sk := by
  supp_cases h [macAuth] with ⟨k, _, rfl⟩
  rfl

private theorem macAuth_sign (k : Fin 2) (m : ℕ × (Bool × Bool) × ℕ) :
    macAuth.sign k m = pure (k, m) := rfl

private theorem macAuth_verify (k : Fin 2) (m : ℕ × (Bool × Bool) × ℕ)
    (σ : Fin 2 × (ℕ × (Bool × Bool) × ℕ)) :
    macAuth.verify k m σ = decide (σ = (k, m)) := rfl

private noncomputable def malleableDirectNf {PK VK SK Sig X Y : Type} [DecidableEq Y]
    (auth : DirectNfAuth PK VK SK Sig Y) (sampleX : ProbComp X) (f : X → Y) :
    Scheme (directNfTypes PK VK SK Sig X Y) :=
  { directNfScheme auth sampleX f with
    verifySpend := fun vk sreq ctx _ =>
      match sreq.sig with
      | none => none
      | some σ =>
        if auth.verify vk (sreq.nf, sreq.com, ctx) σ ∧
            sreq.ctx = ctx ∧ 0 < sreq.debit ∧ sreq.debit ≤ 10 ∧
            (if sreq.chal then f sreq.wit = sreq.com.2 else f sreq.wit = sreq.com.1) then
          some ⟨sreq.nf, sreq.debit, (sreq.nf + 1, sreq.nextCom, ctx)⟩
        else none }

/-- 3-query nullifier-squatting adversary against authenticated `directNfScheme` (works in both
`.pub` and `.priv` modes): triggers an honest issue + spend under `chal = false`, reads `nf0`,
mints a colluding authenticated token for `(nf0, (f default, f default))` via `.issue`, and spends
it under `chal = true`. Without `.issue` (in `chalBindNoIssueExperiment`), it obtains `none` and
fails verification (`prob = 0`). -/
private noncomputable def squatDirectNfAdv {PK VK SK Sig X Y : Type} [Inhabited X] [DecidableEq Y]
    (auth : DirectNfAuth PK VK SK Sig Y) (sampleX : ProbComp X) (f : X → Y) :
    ChalBindAdversary (directNfTypes PK VK SK Sig X Y) :=
  fun pk _ => do
    let _ ← ProbOracleComp.query
      (spec := chalBindReply (directNfTypes PK VK SK Sig X Y)) (.clientIssue 1 0)
    let sp? ← ProbOracleComp.query
      (spec := chalBindReply (directNfTypes PK VK SK Sig X Y)) (.clientSpend 0 false 1)
    let nf0 := match sp? with | some (_, sreq) => sreq.nf | none => 0
    let comAdv := (f default, f default)
    let resp? ← ProbOracleComp.query
      (spec := chalBindReply (directNfTypes PK VK SK Sig X Y)) (.issue (nf0, comAdv) 1 0)
    let sreqAdv : DirectNfSReq Sig X Y :=
      match resp? with
      | some resp =>
        match (directNfScheme auth sampleX f).finalizeIssue
            ⟨nf0, default, default, 0, 1⟩ pk 1 0 resp with
        | some tok => ⟨tok.nf, (f tok.r₀, f tok.r₁), 0, true, 1, some tok.sig, tok.r₁, comAdv⟩
        | none => ⟨0, comAdv, 0, false, 0, none, default, comAdv⟩
      | none => ⟨0, comAdv, 0, false, 0, none, default, comAdv⟩
    return { req := sreqAdv, ctxIss := 0, chal := true }

private noncomputable def mitmDirectNfAdv {PK VK SK Sig X Y : Type} [Inhabited X] [Inhabited Y] :
    ChalBindAdversary (directNfTypes PK VK SK Sig X Y) :=
  fun _ _ => do
    let _ ← ProbOracleComp.query
      (spec := chalBindReply (directNfTypes PK VK SK Sig X Y)) (.clientIssue 1 0)
    let sp? ← ProbOracleComp.query
      (spec := chalBindReply (directNfTypes PK VK SK Sig X Y)) (.clientSpend 0 false 1)
    let sreq := match sp? with
      | some (_, r) => r
      | none => ⟨0, (default, default), 0, false, 0, none, default, (default, default)⟩
    return { req := sreq, ctxIss := 0, chal := true }

-- Negative witness & separation: authenticated `directNfScheme` is `Scheme.Correct`, genuinely
-- checks issuer authentication (`auth.verify`), `ctxIss`, `chal`, and client blinding, yet
-- `squatDirectNfAdv` wins full `chalBindExperiment` with probability `1` in both `.pub` and `.priv`
-- modes (refuting `ChallengeBinding`), while both `squatDirectNfAdv` and `mitmDirectNfAdv` get
-- probability `0` in `chalBindNoIssueExperiment` (only the challenge-ignoring `malleableDirectNf`
-- loses `chalBindNoIssueExperiment` to `mitmDirectNfAdv` with probability `1`).
private example (mode : VerifiabilityMode) (sampleB : ProbComp Bool) :
    let S := directNfScheme macAuth sampleB id
    S.Correct ∧
    Experiment.succProbability (chalBindExperiment S mode (squatDirectNfAdv macAuth sampleB id)) =
      1 ∧
    ¬ ChallengeBinding (T := fun _ => macDirectNfTypes) (fun _ => S) mode
        (Adversary := ∀ _ : ℕ, ChalBindAdversary macDirectNfTypes) id (fun _ => True) ∧
    Experiment.succProbability
        (chalBindNoIssueExperiment S mode (squatDirectNfAdv macAuth sampleB id)) = 0 ∧
    Experiment.succProbability (chalBindNoIssueExperiment S mode mitmDirectNfAdv) = 0 := by
  intro S
  have h1 : ProbComp.eval (chalBindExperiment S mode (squatDirectNfAdv macAuth sampleB id)) =
      PMF.pure true := by
    simp only [chalBindExperiment, S, directNfScheme, ProbComp.eval_bind]
    refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun kt hkt => ?_
    have hvk := macAuth_keyGen_vk_eq_sk hkt
    simp [squatDirectNfAdv, directNfScheme, chalBindOracle, chalBindAccept, macAuth_sign,
      macAuth_verify, hvk, Function.comp_def, PMF.bind_const]
  have hprob : Experiment.succProbability
      (chalBindExperiment S mode (squatDirectNfAdv macAuth sampleB id)) = 1 := by
    simp [Experiment.succProbability, Game.succProbability, h1]
  have hno1 : ProbComp.eval
      (chalBindNoIssueExperiment S mode (squatDirectNfAdv macAuth sampleB id)) =
        PMF.pure false := by
    simp only [chalBindNoIssueExperiment, S, directNfScheme, ProbComp.eval_bind]
    refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun kt hkt => ?_
    have hvk := macAuth_keyGen_vk_eq_sk hkt
    simp [squatDirectNfAdv, chalBindNoIssueOracle, chalBindOracle, chalBindAccept, macAuth_sign,
      macAuth_verify, hvk, Function.comp_def, PMF.bind_const]
  have hno2 : ProbComp.eval (chalBindNoIssueExperiment S mode mitmDirectNfAdv) =
      PMF.pure false := by
    simp only [chalBindNoIssueExperiment, S, directNfScheme, ProbComp.eval_bind]
    refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun kt hkt => ?_
    have hvk := macAuth_keyGen_vk_eq_sk hkt
    simp [mitmDirectNfAdv, chalBindNoIssueOracle, chalBindOracle, chalBindAccept, macAuth_sign,
      macAuth_verify, hvk, Function.comp_def, PMF.bind_const]
  refine ⟨directNfScheme_correct macAuth sampleB id, hprob, fun hsec => ?_,
    by simp [Experiment.succProbability, Game.succProbability, hno1],
    by simp [Experiment.succProbability, Game.succProbability, hno2]⟩
  have hneg : Negligible fun _ => (1 : ℝ≥0) :=
    (hsec.2 (fun _ => squatDirectNfAdv macAuth sampleB id) trivial).congr fun _ => by
      simpa [Game.advantage_pure_false, Experiment.succProbability] using hprob
  have h0 : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 0) := by
    simpa using hneg 0
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h0)

-- Separation witness: dropping only `sreq.chal = chal` (`malleableDirectNf`) lets the no-`.issue`
-- MitM adversary `mitmDirectNfAdv` win `chalBindNoIssueExperiment` with probability `1`.
private example (mode : VerifiabilityMode) (sampleB : ProbComp Bool) :
    Experiment.succProbability
      (chalBindNoIssueExperiment (malleableDirectNf macAuth sampleB id) mode mitmDirectNfAdv) =
      1 := by
  have hmal : ProbComp.eval
      (chalBindNoIssueExperiment (malleableDirectNf macAuth sampleB id) mode mitmDirectNfAdv) =
      PMF.pure true := by
    simp only [chalBindNoIssueExperiment, malleableDirectNf, directNfScheme, ProbComp.eval_bind]
    refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun kt hkt => ?_
    have hvk := macAuth_keyGen_vk_eq_sk hkt
    simp [mitmDirectNfAdv, chalBindNoIssueOracle, chalBindOracle, chalBindAccept, macAuth_sign,
      macAuth_verify, hvk, Function.comp_def, PMF.bind_const]
  simp [Experiment.succProbability, Game.succProbability, hmal]

-- Regression witnesses for the tightened `chalBindAccept` checks on authenticated `directNfScheme`:
-- (1) once `(0, nf0)` has been spent at the server via `.spend`, re-submitting under `chal = true`
-- is rejected (`∉ st.spentNfs`); (2) squatting in a different context `ctxIss = 1 ≠ 0` is rejected
-- because `honestNullifiers` is context-scoped; (3) an unauthenticated no-`.issue` forging attempt
-- that swaps the commitment to a fresh `flippedCom` while reusing the honest issuer signature
-- fails `macAuth.verify` (`prob = 0`).
private example (sampleB : ProbComp Bool) :
    let S := directNfScheme macAuth sampleB id
    let postSpendAdv : ChalBindAdversary macDirectNfTypes := fun _ _ => do
      let _ ← ProbOracleComp.query (spec := chalBindReply macDirectNfTypes) (.clientIssue 1 0)
      let sp? ← ProbOracleComp.query (spec := chalBindReply macDirectNfTypes)
        (.clientSpend 0 false 1)
      let sreq0 := match sp? with
        | some (_, r) => r
        | none => ⟨0, (false, false), 0, false, 0, none, false, (false, false)⟩
      let _ ← ProbOracleComp.query (spec := chalBindReply macDirectNfTypes) (.spend sreq0 0 false)
      let resp? ← ProbOracleComp.query (spec := chalBindReply macDirectNfTypes)
        (.issue (sreq0.nf, (false, false)) 1 0)
      let sig? := resp?.map fun r => r.2.2.2
      return { req := ⟨sreq0.nf, (false, false), 0, true, 1, sig?, false, (false, false)⟩,
               ctxIss := 0, chal := true }
    let crossCtxAdv : ChalBindAdversary macDirectNfTypes := fun _ _ => do
      let _ ← ProbOracleComp.query (spec := chalBindReply macDirectNfTypes) (.clientIssue 1 0)
      let sp? ← ProbOracleComp.query (spec := chalBindReply macDirectNfTypes)
        (.clientSpend 0 false 1)
      let nf0 := match sp? with | some (_, r) => r.nf | none => 0
      let resp? ← ProbOracleComp.query (spec := chalBindReply macDirectNfTypes)
        (.issue (nf0, (false, false)) 1 1)
      let sig? := resp?.map fun r => r.2.2.2
      return { req := ⟨nf0, (false, false), 1, true, 1, sig?, false, (false, false)⟩,
               ctxIss := 1, chal := true }
    let forgedTagNoIssueAdv : ChalBindAdversary macDirectNfTypes := fun _ _ => do
      let _ ← ProbOracleComp.query (spec := chalBindReply macDirectNfTypes) (.clientIssue 1 0)
      let sp? ← ProbOracleComp.query (spec := chalBindReply macDirectNfTypes)
        (.clientSpend 0 false 1)
      let sreq0 := match sp? with
        | some (_, r) => r
        | none => ⟨0, (false, false), 0, false, 0, none, false, (false, false)⟩
      let flippedCom := (!sreq0.com.1, !sreq0.com.2)
      return { req := ⟨sreq0.nf, flippedCom, 0, true, 1, sreq0.sig, !sreq0.com.2, flippedCom⟩,
               ctxIss := 0, chal := true }
    Experiment.succProbability (chalBindExperiment S .priv postSpendAdv) = 0 ∧
    Experiment.succProbability (chalBindExperiment S .pub crossCtxAdv) = 0 ∧
    Experiment.succProbability (chalBindNoIssueExperiment S .pub forgedTagNoIssueAdv) = 0 := by
  intro S postSpendAdv crossCtxAdv forgedTagNoIssueAdv
  have h1 : ProbComp.eval (chalBindExperiment S .priv postSpendAdv) = PMF.pure false := by
    simp only [chalBindExperiment, S, directNfScheme, ProbComp.eval_bind]
    refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun kt hkt => ?_
    have hvk := macAuth_keyGen_vk_eq_sk hkt
    simp [postSpendAdv, chalBindOracle, chalBindAccept, macAuth_sign, macAuth_verify, hvk,
      Function.comp_def, PMF.bind_const]
  have h2 : ProbComp.eval (chalBindExperiment S .pub crossCtxAdv) = PMF.pure false := by
    simp only [chalBindExperiment, S, directNfScheme, ProbComp.eval_bind]
    refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun kt hkt => ?_
    have hvk := macAuth_keyGen_vk_eq_sk hkt
    simp [crossCtxAdv, chalBindOracle, chalBindAccept, macAuth_sign, macAuth_verify, hvk,
      Function.comp_def, PMF.bind_const]
  have h3 : ProbComp.eval (chalBindNoIssueExperiment S .pub forgedTagNoIssueAdv) =
      PMF.pure false := by
    simp only [chalBindNoIssueExperiment, S, directNfScheme, ProbComp.eval_bind]
    refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun kt hkt => ?_
    have hvk := macAuth_keyGen_vk_eq_sk hkt
    simp [forgedTagNoIssueAdv, chalBindNoIssueOracle, chalBindOracle, chalBindAccept, macAuth_sign,
      macAuth_verify, hvk, Function.comp_def, PMF.bind_const]
  simp [Experiment.succProbability, Game.succProbability, h1, h2, h3]

private abbrev lamportTypes (X Y : Type) : Types where
  PK := Unit
  VK := Unit
  SK := Unit
  Context := Unit
  Challenge := Bool
  Nullifier := Y × Y
  PendingToken := X × X
  Token := X × X × ℕ
  PendingSpend := X × X × ℕ
  RefundState := Unit
  IssueRequest := Y × Y
  IssueResponse := Y × Y
  SpendRequest := (Y × Y) × X
  SpendResponse := ℕ

private noncomputable def lamportActScheme {X Y : Type} [DecidableEq Y]
    (sampleX : ProbComp X) (f : X → Y) : Scheme (lamportTypes X Y) where
  maxCredit := 1
  maxCredit_pos := le_rfl
  keyGen := pure ⟨(), (), ()⟩
  issueReq c₀ _ :=
    if c₀ = 1 then do
      let x₀ ← sampleX
      let x₁ ← sampleX
      return some ((x₀, x₁), (f x₀, f x₁))
    else pure none
  issueResp _ req c₀ _ := if c₀ = 1 then pure (some req) else pure none
  finalizeIssue pend _ c₀ _ resp :=
    if c₀ = 1 ∧ resp = (f pend.1, f pend.2) then some (pend.1, pend.2, 1) else none
  balance tok := tok.2.2
  spendReq tok _ _ chal debit :=
    if debit = 1 ∧ tok.2.2 = 1 then do
      let y₀ ← sampleX
      let y₁ ← sampleX
      return some ((y₀, y₁, 0), ((f tok.1, f tok.2.1), if chal then tok.2.1 else tok.1))
    else pure none
  verifySpend _ sreq _ chal :=
    if (if chal then f sreq.2 = sreq.1.2 else f sreq.2 = sreq.1.1) then
      some ⟨sreq.1, 1, ()⟩
    else none
  issueRefund _ _ refund := if refund ≤ 1 then pure (some refund) else pure none
  parseRefund r := some r
  finalizeSpend psp _ _ r :=
    if psp.2.2 + r ≤ 1 then some (psp.1, psp.2.1, psp.2.2 + r) else none

private theorem lamportActScheme_reachable {X Y : Type} [DecidableEq Y]
    (sampleX : ProbComp X) (f : X → Y) {kt ctx bal tok}
    (htok : (lamportActScheme sampleX f).ReachableToken kt ctx bal tok) :
    tok.2.2 = bal ∧ bal ≤ 1 := by
  induction htok with
  | of_issue _ hpos hle _ _ hfin =>
    simp only [lamportActScheme] at hle
    have hc : _ = 1 := Nat.le_antisymm hle hpos
    simp only [lamportActScheme, hc, true_and, Option.ite_none_right_eq_some,
      Option.some.injEq] at hfin
    obtain ⟨_, rfl⟩ := hfin
    exact ⟨hc.symm, hle⟩
  | of_spend_refund _ hd_pos hd_le hcap hsreq _ href hfin ih =>
    obtain ⟨hbal, hle1⟩ := ih
    simp only [lamportActScheme, Scheme.DebitFits, Scheme.RefundFits, Bool.false_eq_true,
      ↓reduceIte] at hd_le hcap
    have hd : _ = 1 := Nat.le_antisymm hd_le.2.1 hd_pos
    have hb : _ = 1 := Nat.le_antisymm hle1 (hd ▸ hd_le.1)
    have hrl : _ ≤ 1 := Nat.le_trans (Nat.le_add_left _ _) hcap
    supp_cases hsreq [lamportActScheme, hd, hbal, hb, hrl, and_self, ↓reduceIte] with
      ⟨_, _, _, _, rfl, _⟩
    supp_cases href [lamportActScheme, hd, hbal, hb, hrl, and_self, ↓reduceIte]
    simp only [hb, hd, Nat.sub_self, zero_add] at hcap ⊢
    simp only [lamportActScheme, zero_add, hcap, ↓reduceIte, Option.some.injEq] at hfin
    subst hfin
    exact ⟨rfl, hcap⟩

private theorem lamportActScheme_correct {X Y : Type} [DecidableEq Y]
    (sampleX : ProbComp X) (f : X → Y) : (lamportActScheme sampleX f).Correct where
  issueReq_isSome hpos hle hmem := by
    have hc : _ = 1 := Nat.le_antisymm hle hpos
    supp_cases hmem [lamportActScheme, hc, ↓reduceIte] with ⟨x₀, _, x₁, _, rfl⟩
    exact ⟨(x₀, x₁), (f x₀, f x₁), rfl⟩
  issueResp_isSome _ hpos hle _ hmem := by
    have hc : _ = 1 := Nat.le_antisymm hle hpos
    supp_cases hmem [lamportActScheme, hc, ↓reduceIte]
    exact ⟨_, rfl⟩
  finalizeIssue_eq _ hpos hle hreq hresp := by
    have hc : _ = 1 := Nat.le_antisymm hle hpos
    supp_cases hreq [lamportActScheme, hc, ↓reduceIte] with ⟨x₀, _, x₁, _, rfl, rfl⟩
    supp_cases hresp [lamportActScheme, hc, ↓reduceIte]
    exact ⟨(x₀, x₁, 1), by simp [lamportActScheme, hc], hc.symm⟩
  spendReq_isSome htok hd_pos hd_le hmem := by
    obtain ⟨hbal, hle1⟩ := lamportActScheme_reachable sampleX f htok
    have hd : _ = 1 := Nat.le_antisymm hd_le.2.1 hd_pos
    have hb : _ = 1 := Nat.le_antisymm hle1 (hd ▸ hd_le.1)
    supp_cases hmem [lamportActScheme, hd, hbal, hb, and_self, ↓reduceIte] with ⟨_, _, _, _, rfl⟩
    exact ⟨_, _, rfl⟩
  verifySpend_eq htok hd_pos hd_le hsreq := by
    obtain ⟨hbal, hle1⟩ := lamportActScheme_reachable sampleX f htok
    have hd : _ = 1 := Nat.le_antisymm hd_le.2.1 hd_pos
    have hb : _ = 1 := Nat.le_antisymm hle1 (hd ▸ hd_le.1)
    supp_cases hsreq [lamportActScheme, hd, hbal, hb, and_self, ↓reduceIte] with
      ⟨_, _, _, _, _, rfl⟩
    cases ‹Bool› <;> simp [lamportActScheme, hd.symm]
  issueRefund_isSome _ hcap hmem := by
    simp only [lamportActScheme, Scheme.RefundFits, Bool.false_eq_true, ↓reduceIte] at hcap
    have hrl : _ ≤ 1 := Nat.le_trans (Nat.le_add_left _ _) hcap
    supp_cases hmem [lamportActScheme, hrl, ↓reduceIte]
    exact ⟨_, rfl⟩
  parseRefund_eq _ hcap href := by
    simp only [lamportActScheme, Scheme.RefundFits, Bool.false_eq_true, ↓reduceIte] at hcap
    have hrl : _ ≤ 1 := Nat.le_trans (Nat.le_add_left _ _) hcap
    supp_cases href [lamportActScheme, hrl, ↓reduceIte]
    rfl
  finalizeSpend_eq hpend hcap href := by
    cases hpend with
    | intro htok hd_pos hd_le hsreq _ =>
      obtain ⟨hbal, hle1⟩ := lamportActScheme_reachable sampleX f htok
      simp only [lamportActScheme, Scheme.DebitFits, Scheme.RefundFits, Bool.false_eq_true,
        ↓reduceIte] at hd_le hcap
      have hd : _ = 1 := Nat.le_antisymm hd_le.2.1 hd_pos
      have hb : _ = 1 := Nat.le_antisymm hle1 (hd ▸ hd_le.1)
      simp only [hb, hd, Nat.sub_self, zero_add] at hcap
      supp_cases hsreq [lamportActScheme, hd, hbal, hb, hcap, and_self, ↓reduceIte] with
        ⟨_, _, _, _, rfl, _⟩
      supp_cases href [lamportActScheme, hd, hbal, hb, hcap, and_self, ↓reduceIte]
      simp [lamportActScheme, hcap, hb, hd]

private noncomputable def lamportSquatAdv {X Y : Type} [Inhabited X] [Inhabited Y]
    (post : (Y × Y) → X → ProbComp (ChalBindOutput (lamportTypes X Y))) :
    ChalBindAdversary (lamportTypes X Y) :=
  fun _ _ => do
    let _ ← ProbOracleComp.query (spec := chalBindReply (lamportTypes X Y)) (.clientIssue 1 ())
    let sp? ← ProbOracleComp.query (spec := chalBindReply (lamportTypes X Y))
      (.clientSpend 0 false 1)
    match sp? with
    | some (_, (nf, x₀)) =>
      let _ ← ProbOracleComp.query (spec := chalBindReply (lamportTypes X Y)) (.issue nf 1 ())
      ProbOracleComp.sample (post nf x₀)
    | none => return { req := ((default, default), default), ctxIss := (), chal := true }

private noncomputable def lamportPreimageExp {X Y : Type} [DecidableEq Y]
    (sampleX : ProbComp X) (f : X → Y)
    (post : (Y × Y) → X → ProbComp (ChalBindOutput (lamportTypes X Y))) : Experiment := do
  let x₀ ← sampleX
  let x₁ ← sampleX
  let out ← post (f x₀, f x₁) x₀
  return decide (f out.req.2 = f x₁)

private theorem lamportSquat_succProbability_le_preimage {X Y : Type}
    [Inhabited X] [Inhabited Y] [DecidableEq Y]
    (sampleX : ProbComp X) (f : X → Y) (mode : VerifiabilityMode)
    (post : (Y × Y) → X → ProbComp (ChalBindOutput (lamportTypes X Y))) :
    Experiment.succProbability
        (chalBindExperiment (lamportActScheme sampleX f) mode (lamportSquatAdv post)) ≤
      Experiment.succProbability (lamportPreimageExp sampleX f post) := by
  have heval :
      ProbComp.eval
          (chalBindExperiment (lamportActScheme sampleX f) mode (lamportSquatAdv post)) =
        (ProbComp.eval sampleX).bind fun x₀ =>
          (ProbComp.eval sampleX).bind fun x₁ =>
            (ProbComp.eval (post (f x₀, f x₁) x₀)).bind fun out =>
              PMF.pure (out.chal && decide (out.req.1 = (f x₀, f x₁)) &&
                decide (f out.req.2 = f x₁)) := by
    have hraw :
        ProbComp.eval
            (chalBindExperiment (lamportActScheme sampleX f) mode (lamportSquatAdv post)) =
          (ProbComp.eval sampleX).bind fun x₀ =>
            (ProbComp.eval sampleX).bind fun x₁ =>
              (ProbComp.eval (post (f x₀, f x₁) x₀)).bind fun out =>
                PMF.pure (chalBindAccept (lamportActScheme sampleX f) ()
                  { pendingRef := []
                    spentNfs := []
                    tokens := [none]
                    pendingSpends := []
                    honestNullifiers := [((), (f x₀, f x₁))]
                    logged := [⟨(f x₀, f x₁), (), false, 1⟩] } out) := by
      simp [chalBindExperiment, lamportActScheme, lamportSquatAdv, chalBindOracle, chalBindAccept,
        PMF.bind_const, PMF.map, Function.comp_def]
    rw [hraw]
    refine congrArg (PMF.bind _) (funext fun x₀ => congrArg (PMF.bind _) (funext fun x₁ =>
      congrArg (PMF.bind _) (funext fun out => congrArg PMF.pure ?_)))
    cases hch : out.chal
    · simp only [chalBindAccept, lamportActScheme, hch, Bool.false_eq_true, ↓reduceIte,
        Bool.false_and]
      split_ifs <;> simp
    · simp only [chalBindAccept, lamportActScheme, hch, ↓reduceIte, Bool.true_and]
      split_ifs with hfx
      · by_cases hnf : out.req.1 = (f x₀, f x₁)
        · simp [hnf, hfx]
        · simp [hnf]
      · by_cases hnf : out.req.1 = (f x₀, f x₁)
        · rw [hnf] at hfx
          simp [hnf, hfx]
        · simp [hnf]
  have hle : ProbComp.eval
        (chalBindExperiment (lamportActScheme sampleX f) mode (lamportSquatAdv post)) true ≤
      ProbComp.eval (lamportPreimageExp sampleX f post) true := by
    rw [heval]
    simp only [lamportPreimageExp, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_apply]
    refine tsum_le_tsum fun x₀ => mul_le_mul' le_rfl ?_
    refine tsum_le_tsum fun x₁ => mul_le_mul' le_rfl ?_
    refine tsum_le_tsum fun out => mul_le_mul' le_rfl ?_
    by_cases hfx : f out.req.2 = f x₁
    · simp only [hfx, decide_true, Bool.and_true, PMF.pure_apply, eq_comm (a := true)]
      split_ifs <;> simp
    · simp [hfx]
  exact ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) hle

-- Positive `Scheme.Correct` witness for full `ACT.ChallengeBinding` (both `.pub` and `.priv`),
-- conditional on preimage resistance of `f` (replacing sole reliance on `verifySpend := none`).
private example {X Y : ℕ → Type} [∀ n, Inhabited (X n)] [∀ n, Inhabited (Y n)]
    [∀ n, DecidableEq (Y n)]
    (sampleX : ∀ n, ProbComp (X n)) (f : ∀ n, X n → Y n)
    (P : (∀ n, (Y n × Y n) → X n → ProbComp (ChalBindOutput (lamportTypes (X n) (Y n)))) → Prop)
    (hP_nonempty : ∃ post, P post)
    (hPreimage : ∀ post, P post →
      Negligible fun n =>
        Experiment.succProbability (lamportPreimageExp (sampleX n) (f n) (post n))) :
    (∀ n, (lamportActScheme (sampleX n) (f n)).Correct) ∧
    ChallengeBinding (fun n => lamportActScheme (sampleX n) (f n)) .pub
      (fun post n => lamportSquatAdv (post n)) P ∧
    ChallengeBinding (fun n => lamportActScheme (sampleX n) (f n)) .priv
      (fun post n => lamportSquatAdv (post n)) P := by
  have hpub : ChallengeBinding (fun n => lamportActScheme (sampleX n) (f n)) .pub
      (fun post n => lamportSquatAdv (post n)) P := by
    refine ⟨hP_nonempty, fun post hpost => ?_⟩
    refine negligible_of_le (hPreimage post hpost) fun n => ?_
    simpa [Game.advantage_pure_false, Experiment.succProbability] using
      lamportSquat_succProbability_le_preimage (sampleX n) (f n) .pub (post n)
  refine ⟨fun n => lamportActScheme_correct (sampleX n) (f n), hpub,
    challengeBinding_priv_of_pub _ _ _ (fun post hpost => ⟨post, hpost, fun _ => rfl⟩) hpub⟩

end ChalBind

/-! ### Game 3: Malicious-Moderator Unlinkability & Balance-Hiding (`ACT-UNLINK`) -/

section Unlink

variable {T : Types}

/-- Which slot (`left` or `right`) of a swapped challenge pair is being queried. -/
inductive PairSlot where
  /-- Left slot (holds `tid0` when `b = false`, `tid1` when `b = true`). -/
  | left
  /-- Right slot (holds `tid1` when `b = false`, `tid0` when `b = true`). -/
  | right
  deriving DecidableEq

/-- Lifecycle status of one slot inside a challenge pair. -/
inductive SlotStatus (T : Types) where
  /-- Token is live and available to spend. -/
  | live (tok : T.Token)
  /-- Token has been consumed in a spend and awaits an optional refund (`HeldForUpdate`). -/
  | held (pending : T.PendingSpend)

/-- State of one slot in a challenge pair, tracking the real-world object alongside the exact
deterministic balances of both worlds `(bal0, bal1)`. -/
structure PairSlotState (T : Types) where
  /-- Real-world token or pending spend for bit `b`. -/
  status : SlotStatus T
  /-- Arithmetic balance of this slot in world `b = false`. -/
  bal0 : ℕ
  /-- Arithmetic balance of this slot in world `b = true`. -/
  bal1 : ℕ

/-- A swapped challenge pair of two tokens sharing `(pk, ctxIss)`. -/
structure ChallengePair (T : Types) where
  /-- Shared Moderator public key. -/
  pk : T.PK
  /-- Shared issuance context. -/
  ctxIss : T.Context
  /-- Left slot state. -/
  leftSlot : PairSlotState T
  /-- Right slot state. -/
  rightSlot : PairSlotState T

/-- Read the selected slot of a `ChallengePair`. -/
def ChallengePair.getSlot (cp : ChallengePair T) : PairSlot → PairSlotState T
  | .left => cp.leftSlot
  | .right => cp.rightSlot

/-- Update the selected slot of a `ChallengePair`. -/
def ChallengePair.setSlot (cp : ChallengePair T) (slot : PairSlot) (st : PairSlotState T) :
    ChallengePair T :=
  match slot with
  | .left => { cp with leftSlot := st }
  | .right => { cp with rightSlot := st }

/-- Pending single-token issuance awaiting an adversary `IssueResponse`. -/
structure UnlinkPendingIssue (T : Types) where
  /-- Adversary-chosen Moderator public key. -/
  pk : T.PK
  /-- Initial credit amount `c₀`. -/
  initialCredits : ℕ
  /-- Issuance context. -/
  ctxIss : T.Context
  /-- Client's one-shot pending issuance state. -/
  pending : T.PendingToken

/-- Single finalized token in the open pool before pairing. -/
structure PoolToken (T : Types) where
  /-- Moderator public key under which this token was finalized. -/
  pk : T.PK
  /-- Issuance context. -/
  ctxIss : T.Context
  /-- Tracked credit balance of this token. -/
  bal : ℕ
  /-- Client's one-shot token. -/
  token : T.Token

/-- Single-token pending spend in the open pool. -/
structure PoolPendingSpend (T : Types) where
  /-- Moderator public key. -/
  pk : T.PK
  /-- Issuance context. -/
  ctxIss : T.Context
  /-- Remaining balance after debit (`oldBal - debit`). -/
  remainingBal : ℕ
  /-- Client's one-shot pending spend state. -/
  pending : T.PendingSpend

/-- Challenger state for `ACT-UNLINK`. -/
structure UnlinkState (T : Types) where
  /-- Pending single-token issuances (`none` once consumed). -/
  issPending : List (Option (UnlinkPendingIssue T))
  /-- Live single tokens in the open pool (`none` once spent or paired). -/
  pool : List (Option (PoolToken T))
  /-- Pending single-token spends (`none` once finalized). -/
  spendPending : List (Option (PoolPendingSpend T))
  /-- Swapped challenge pairs supporting multi-round spends and concurrent stalling. -/
  pairs : List (ChallengePair T)

/-- Queries available to the malicious-Moderator `ACT-UNLINK` adversary. -/
inductive UnlinkQuery (T : Types) where
  /-- Start issuing a single honest token under adversary-chosen `(pk, c₀, ctxIss)`. -/
  | issueStart (pk : T.PK) (initialCredits : ℕ) (ctxIss : T.Context)
  /-- Finish pending issuance `iid` with `resp`. -/
  | issueFinish (iid : ℕ) (resp : T.IssueResponse)
  /-- Spend single pool token `tid` by `debit` under `chal`. -/
  | spend (tid : ℕ) (chal : T.Challenge) (debit : ℕ)
  /-- Finalize single pending spend `psid` with `resp`. -/
  | finalizeSpend (psid : ℕ) (resp : T.SpendResponse)
  /-- Move two live pool tokens `(tid0, tid1)` sharing `(pk, ctxIss)` into a swapped challenge
  pair (`b = false`: `left = tid0, right = tid1`; `b = true`: `left = tid1, right = tid0`). -/
  | pair (tid0 tid1 : ℕ)
  /-- Spend `slot` of challenge pair `pid` by `debit` under `chal` (admissible iff feasible in
  both worlds). -/
  | pairSpend (pid : ℕ) (slot : PairSlot) (chal : T.Challenge) (debit : ℕ)
  /-- Finalize `slot` of challenge pair `pid` with `resp`. The parsed refund must
  satisfy `RefundFits` in both worlds. -/
  | pairFinalize (pid : ℕ) (slot : PairSlot) (resp : T.SpendResponse)

/-- Oracle reply type for `ACT.UnlinkQuery`. -/
abbrev unlinkReply (T : Types) : UnlinkQuery T → Type
  | .issueStart _ _ _ => Option (ℕ × T.IssueRequest)
  | .issueFinish _ _ => Option ℕ
  | .spend _ _ _ => Option (ℕ × T.SpendRequest)
  | .finalizeSpend _ _ => Option ℕ
  | .pair _ _ => Option ℕ
  | .pairSpend _ _ _ _ => Option T.SpendRequest
  | .pairFinalize _ _ _ => Bool

/-- An adaptive malicious-Moderator `ACT-UNLINK` adversary outputting a Boolean guess `b'`. -/
abbrev UnlinkAdversary (T : Types) := ProbOracleComp (unlinkReply T) Bool

/-- Stateful challenger oracle for `ACT-UNLINK` parameterized by challenge bit `b`. -/
def unlinkOracle [DecidableEq T.PK] [DecidableEq T.Context]
    (S : Scheme T) (b : Bool) (q : UnlinkQuery T) :
    StateT (UnlinkState T) ProbComp (unlinkReply T q) :=
  match q with
  | .issueStart pk c₀ ctxIss => do
    if !(decide (0 < c₀ ∧ c₀ ≤ S.maxCredit)) then return none
    let some (pending, req) ← StateT.lift (S.issueReq c₀ ctxIss) | return none
    let st ← get
    let iid := st.issPending.length
    set { st with
      issPending := st.issPending ++ [some (UnlinkPendingIssue.mk pk c₀ ctxIss pending)] }
    return some (iid, req)
  | .issueFinish iid resp => do
    let st ← get
    let some (some pi) := st.issPending[iid]? | return none
    let issPending' := st.issPending.set iid none
    match S.finalizeIssue pi.pending pi.pk pi.initialCredits pi.ctxIss resp with
    | none =>
      set { st with issPending := issPending' }
      return none
    | some tok =>
      let tid := st.pool.length
      set { st with
        issPending := issPending'
        pool := st.pool ++ [some (PoolToken.mk pi.pk pi.ctxIss pi.initialCredits tok)] }
      return some tid
  | .spend tid chal debit => do
    let st ← get
    let some (some pt) := st.pool[tid]? | return none
    if !(decide (0 < debit ∧ S.DebitFits pt.bal debit)) then return none
    let some (psp, sreq) ← StateT.lift (S.spendReq pt.token pt.pk pt.ctxIss chal debit)
      | return none
    let psid := st.spendPending.length
    set { st with
      pool := st.pool.set tid none
      spendPending := st.spendPending ++
        [some (PoolPendingSpend.mk pt.pk pt.ctxIss (pt.bal - debit) psp)] }
    return some (psid, sreq)
  | .finalizeSpend psid resp => do
    let st ← get
    let some (some pps) := st.spendPending[psid]? | return none
    let some r := S.parseRefund resp | return none
    if !(decide (S.RefundFits pps.remainingBal r)) then return none
    let some tok' := S.finalizeSpend pps.pending pps.pk pps.ctxIss resp | return none
    let tid := st.pool.length
    set { st with
      spendPending := st.spendPending.set psid none
      pool := st.pool ++ [some (PoolToken.mk pps.pk pps.ctxIss (pps.remainingBal + r) tok')] }
    return some tid
  | .pair tid0 tid1 => do
    let st ← get
    if decide (tid0 = tid1) then return none
    let some (some pt0) := st.pool[tid0]? | return none
    let some (some pt1) := st.pool[tid1]? | return none
    if !(decide (pt0.pk = pt1.pk ∧ pt0.ctxIss = pt1.ctxIss)) then return none
    let leftTok := if b then pt1.token else pt0.token
    let rightTok := if b then pt0.token else pt1.token
    let cp : ChallengePair T :=
      { pk := pt0.pk
        ctxIss := pt0.ctxIss
        leftSlot := ⟨.live leftTok, pt0.bal, pt1.bal⟩
        rightSlot := ⟨.live rightTok, pt1.bal, pt0.bal⟩ }
    let pid := st.pairs.length
    set { st with
      pool := (st.pool.set tid0 none).set tid1 none
      pairs := st.pairs ++ [cp] }
    return some pid
  | .pairSpend pid slot chal debit => do
    let st ← get
    let some cp := st.pairs[pid]? | return none
    let ss := cp.getSlot slot
    let .live tok := ss.status | return none
    if !(decide (0 < debit ∧ S.DebitFits ss.bal0 debit ∧ S.DebitFits ss.bal1 debit)) then
      return none
    let some (psp, sreq) ← StateT.lift (S.spendReq tok cp.pk cp.ctxIss chal debit) | return none
    let ss' : PairSlotState T := ⟨.held psp, ss.bal0 - debit, ss.bal1 - debit⟩
    set { st with pairs := st.pairs.set pid (cp.setSlot slot ss') }
    return some sreq
  | .pairFinalize pid slot resp => do
    let st ← get
    let some cp := st.pairs[pid]? | return false
    let ss := cp.getSlot slot
    let .held psp := ss.status | return false
    let some r := S.parseRefund resp | return false
    if !(decide (S.RefundFits ss.bal0 r ∧ S.RefundFits ss.bal1 r)) then return false
    let some tok' := S.finalizeSpend psp cp.pk cp.ctxIss resp | return false
    let ss' : PairSlotState T := ⟨.live tok', ss.bal0 + r, ss.bal1 + r⟩
    set { st with pairs := st.pairs.set pid (cp.setSlot slot ss') }
    return true

/-- The `ACT-UNLINK` distinguishing experiment for challenge bit `b`. -/
def unlinkExperiment [DecidableEq T.PK] [DecidableEq T.Context]
    (S : Scheme T) (A : UnlinkAdversary T) (b : Bool) : Experiment :=
  Prod.fst <$> ((A.runState (unlinkOracle S b)).run ⟨[], [], [], []⟩)

/-- Asymptotic `ACT-UNLINK` privacy over a family of schemes. -/
def Unlinkable {T : ℕ → Types}
    [∀ n, DecidableEq (T n).PK] [∀ n, DecidableEq (T n).Context]
    (F : ∀ n, Scheme (T n))
    {Adversary : Type*} (toAdv : Adversary → ∀ n, UnlinkAdversary (T n))
    (Admissible : Adversary → Prop) : Prop :=
  Game.Indistinguishable
    (fun A n => ProbComp.eval (unlinkExperiment (F n) (toAdv A n) false))
    (fun A n => ProbComp.eval (unlinkExperiment (F n) (toAdv A n) true))
    Admissible

end Unlink

end Cslib.Crypto.AnonymousToken.ACT
