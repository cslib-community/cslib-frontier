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
import CslibFrontier.Probability.PMF.Bind

/-!
# Abstract syntax and game-based security for Anonymous Credit Tokens (ACT)

This module defines a scheme-agnostic syntax for Anonymous Credit Tokens (`ACT.Scheme`) aligned
with the MOLE primitive interface and recent `vole-mole-rs` design decisions:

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

On top of this syntax, the module defines three game-based security and privacy experiments using
`Cslib.Crypto.Experiment` and `Cslib.ProbOracleComp.runState`:

* **Credit conservation (`consExperiment`, `CreditConserving`)**: parameterized by
  `mode : VerifiabilityMode` (`pub` gives the adversary `some vk`, `priv` gives `none`), enforces
  `totalSpent ctx ≤ totalIssued ctx + totalRefunded ctx` for every issuance context `ctx`, with
  atomic double-spend tracking and a one-shot server-side `pendingRef` handle table capturing the
  trusted-origin boundary of `refundState`.
* **Spend challenge binding (`chalBindExperiment`, `ChallengeBinding`)**: even with colluding
  tokens via `(issue, spend, refund)`, a network adversary cannot produce an accepting spend
  reusing an honest Client's nullifier under a fresh `(ctxIss*, chal*, spent*)` tuple.
* **Presentation, update, and balance unlinkability (`unlinkExperiment`, `Unlinkable`)**: a
  malicious Moderator interacts with arbitrary single honest tokens and paired left-or-right
  swapped tokens (`left` / `right` slots), supporting multi-round spends, concurrent stalling
  (`held` status / `NoUpdate`), and balance-hiding with dual-world admissibility and `maxCredit`
  overflow guards.

These definitions are original abstract game specifications for the MOLE protocol family (tracked
under #7068); concrete reductions from `VOLE-ACT` remain in the companion extracted-witness and
ROM bridge modules under `CslibFrontier/Crypto/Protocols/AnonymousToken/`.

## Main definitions

* `Cslib.Crypto.AnonymousToken.ACT.VerifiabilityMode`,
  `Cslib.Crypto.AnonymousToken.ACT.KeyTriple`,
  `Cslib.Crypto.AnonymousToken.ACT.VerifiedSpend`,
  `Cslib.Crypto.AnonymousToken.ACT.Scheme`,
  `Cslib.Crypto.AnonymousToken.ACT.Scheme.Correct`: abstract ACT syntax and correctness.
* `Cslib.Crypto.AnonymousToken.ACT.consExperiment`,
  `Cslib.Crypto.AnonymousToken.ACT.CreditConserving`: adaptive credit-conservation game.
* `Cslib.Crypto.AnonymousToken.ACT.chalBindExperiment`,
  `Cslib.Crypto.AnonymousToken.ACT.ChallengeBinding`: spend challenge-binding game.
* `Cslib.Crypto.AnonymousToken.ACT.unlinkExperiment`,
  `Cslib.Crypto.AnonymousToken.ACT.Unlinkable`: malicious-Moderator paired-swap unlinkability
  and balance-hiding game.

## Main results

* `Cslib.Crypto.AnonymousToken.ACT.succProbability_consExperiment_priv_eq_pub_lift` and
  `Cslib.Crypto.AnonymousToken.ACT.creditConserving_priv_of_pub`: publicly verifiable credit
  conservation implies privately verifiable credit conservation with zero loss.
* `Cslib.Crypto.AnonymousToken.ACT.succProbability_chalBindExperiment_priv_eq_pub_lift` and
  `Cslib.Crypto.AnonymousToken.ACT.challengeBinding_priv_of_pub`: publicly verifiable spend
  challenge binding implies privately verifiable spend challenge binding with zero loss.
* `Cslib.Crypto.AnonymousToken.ACT.consOracle_refund_oneShot`: a second refund query on the same
  handle `rid` always returns `none` and leaves the state unchanged.

## References

* [*VOLE-ACT*][VOLEACT2026], Protocol Specification (`#issuance`, `#spending`, `#proof-status`).
-/

@[expose] public section

namespace Cslib.Crypto.AnonymousToken.ACT

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Abstract syntax and correctness -/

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

/-- Output of `ACT.Scheme.verifySpend`: nullifier, spent debit, and one-shot refund handle. -/
structure VerifiedSpend (Nullifier RefundState : Type) where
  /-- Revealed nullifier for atomic double-spend tracking. -/
  nf : Nullifier
  /-- Positive credit amount debited by the spend request. -/
  spent : ℕ
  /-- Authenticated server-side refund state passed to `issueRefund` (or discarded for
  `ACCEPTED_NO_UPDATE`). -/
  refundState : RefundState
  deriving DecidableEq

/-- Abstract Anonymous Credit Token (ACT) scheme supporting optional public verifiability,
per-spend challenge binding, and split spend verification / refund issuance. -/
structure Scheme (PK VK SK Context Challenge Nullifier PendingToken Token PendingSpend
    RefundState IssueRequest IssueResponse SpendRequest SpendResponse : Type) where
  /-- Maximum representable credit balance `C_max` (for example, `2^64 - 1` or `2^L - 1`). -/
  maxCredit : ℕ
  /-- Generate `(pk, vk, sk)`. -/
  keyGen : ProbComp (KeyTriple PK VK SK)
  /-- Client generates a one-shot issuance state and request for initial credits `c₀` under
  `ctxIss`. -/
  issueReq : ℕ → Context → ProbComp (Option (PendingToken × IssueRequest))
  /-- Issuer validates `req` against `(c₀, ctxIss)` and signs the initial token. -/
  issueResp : SK → IssueRequest → ℕ → Context → ProbComp (Option IssueResponse)
  /-- Client verifies `resp` and obtains a one-shot token with initial balance `c₀`. -/
  finalizeIssue : PendingToken → PK → ℕ → Context → IssueResponse → Option Token
  /-- Inspect the current credit balance of a token. -/
  balance : Token → ℕ
  /-- Client consumes `tok` to generate a one-shot pending spend state and spend proof for debit
  `debit` bound to `(pk, ctxIss, chal)`. -/
  spendReq : Token → PK → Context → Challenge → ℕ → ProbComp (Option (PendingSpend × SpendRequest))
  /-- Verify a spend proof under `(vk, ctxIss, chal)`. -/
  verifySpend : VK → SpendRequest → Context → Challenge →
    Option (VerifiedSpend Nullifier RefundState)
  /-- Optionally sign refund `refund` onto the client's next-token commitment stored in
  `refundState`. -/
  issueRefund : SK → RefundState → ℕ → ProbComp (Option SpendResponse)
  /-- Extract the public refund amount encoded in `SpendResponse`. -/
  parseRefund : SpendResponse → Option ℕ
  /-- Client consumes `pendingSpend` and verifies `resp` to obtain the updated token. -/
  finalizeSpend : PendingSpend → PK → Context → SpendResponse → Option Token

namespace Scheme

variable {PK VK SK Context Challenge Nullifier PendingToken Token PendingSpend
  RefundState IssueRequest IssueResponse SpendRequest SpendResponse : Type}

/-- Honest issuance yields balance `c₀`, honest spend (`0 < debit ≤ c₀`) verifies with exact
`spent = debit`, and honest refund + `finalizeSpend` (when `c₀ - debit + refund ≤ maxCredit`)
parses `refund` and yields balance `c₀ - debit + refund`. -/
def Correct
    (S : Scheme PK VK SK Context Challenge Nullifier PendingToken Token PendingSpend
      RefundState IssueRequest IssueResponse SpendRequest SpendResponse) : Prop :=
  ∀ kt ∈ (ProbComp.eval S.keyGen).support,
    ∀ (ctxIss : Context) (chal : Challenge) (c₀ debit refund : ℕ),
      0 < c₀ → c₀ ≤ S.maxCredit → 0 < debit → debit ≤ c₀ →
      c₀ - debit + refund ≤ S.maxCredit →
      ∀ ireq? ∈ (ProbComp.eval (S.issueReq c₀ ctxIss)).support,
        ∃ pending req, ireq? = some (pending, req) ∧
          ∀ iresp? ∈ (ProbComp.eval (S.issueResp kt.sk req c₀ ctxIss)).support,
            ∃ iresp, iresp? = some iresp ∧
              ∃ tok, S.finalizeIssue pending kt.pk c₀ ctxIss iresp = some tok ∧
                S.balance tok = c₀ ∧
                ∀ sreq? ∈ (ProbComp.eval
                    (S.spendReq tok kt.pk ctxIss chal debit)).support,
                  ∃ psp sreq, sreq? = some (psp, sreq) ∧
                    ∃ vs, S.verifySpend kt.vk sreq ctxIss chal = some vs ∧
                      vs.spent = debit ∧
                      ∀ sresp? ∈ (ProbComp.eval
                          (S.issueRefund kt.sk vs.refundState refund)).support,
                        ∃ sresp, sresp? = some sresp ∧
                          S.parseRefund sresp = some refund ∧
                          ∃ tok', S.finalizeSpend psp kt.pk ctxIss sresp = some tok' ∧
                            S.balance tok' = c₀ - debit + refund

end Scheme

/-! ### Game 1: Credit Conservation / One-More Unforgeability (`ACT-CONS`) -/

section Cons

variable {PK VK SK Context Challenge Nullifier PendingToken Token PendingSpend
  RefundState IssueRequest IssueResponse SpendRequest SpendResponse : Type}

/-- Queries available to the `ACT-CONS` adversary: issuance, split spend verification, and
one-shot refund issuance via server handles. -/
inductive ConsQuery (Context Challenge IssueRequest SpendRequest : Type) where
  /-- Request initial issuance of `initialCredits` under `ctxIss`. -/
  | issue (req : IssueRequest) (initialCredits : ℕ) (ctxIss : Context)
  /-- Submit a spend request for verification and atomic double-spend recording. -/
  | spend (req : SpendRequest) (ctxIss : Context) (chal : Challenge)
  /-- Request a refund of `amount` credits on one-shot handle `rid` returned by `spend`. -/
  | refund (rid : ℕ) (amount : ℕ)

/-- Oracle reply type for `ConsQuery`. -/
abbrev consReply (Nullifier IssueResponse SpendResponse : Type)
    {Context Challenge IssueRequest SpendRequest : Type} :
    ConsQuery Context Challenge IssueRequest SpendRequest → Type
  | .issue _ _ _ => Option IssueResponse
  | .spend _ _ _ => Option (Nullifier × ℕ × ℕ)
  | .refund _ _ => Option SpendResponse

/-- An adaptive `ACT-CONS` adversary receiving `(pk, some vk)` in `pub` mode and `(pk, none)` in
`priv` mode. -/
abbrev ConsAdversary (PK VK Context Challenge Nullifier IssueRequest IssueResponse
    SpendRequest SpendResponse : Type) :=
  PK → Option VK →
    ProbOracleComp (consReply Nullifier IssueResponse SpendResponse
      (Context := Context) (Challenge := Challenge)
      (IssueRequest := IssueRequest) (SpendRequest := SpendRequest)) Unit

/-- Challenger state for `ACT-CONS`. -/
structure ConsState (Context Nullifier RefundState : Type) where
  /-- Accepted issuance amounts `(ctxIss, c₀)`. -/
  issued : List (Context × ℕ)
  /-- Accepted spend debits `(ctxIss, spent)`. -/
  spent : List (Context × ℕ)
  /-- Accepted refund amounts `(ctxIss, refund)`. -/
  refunded : List (Context × ℕ)
  /-- Double-spend store of accepted `(ctxIss, nf)` pairs. -/
  spentNfs : List (Context × Nullifier)
  /-- One-shot trusted-origin refund handles (`none` once consumed by `refund`). -/
  pendingRef : List (Option (Context × RefundState))

/-- Sum of credit amounts logged for `ctx` in an accounting list. -/
def sumForCtx {Context : Type} [DecidableEq Context]
    (entries : List (Context × ℕ)) (ctx : Context) : ℕ :=
  ((entries.filter fun e => decide (e.1 = ctx)).map Prod.snd).sum

/-- Total credits issued in context `ctx`. -/
def ConsState.totalIssued [DecidableEq Context]
    (st : ConsState Context Nullifier RefundState) (ctx : Context) : ℕ :=
  sumForCtx st.issued ctx

/-- Total credits accepted in spends in context `ctx`. -/
def ConsState.totalSpent [DecidableEq Context]
    (st : ConsState Context Nullifier RefundState) (ctx : Context) : ℕ :=
  sumForCtx st.spent ctx

/-- Total credits refunded in context `ctx`. -/
def ConsState.totalRefunded [DecidableEq Context]
    (st : ConsState Context Nullifier RefundState) (ctx : Context) : ℕ :=
  sumForCtx st.refunded ctx

/-- Stateful challenger oracle for `ACT-CONS`. -/
def consOracle [DecidableEq Context] [DecidableEq Nullifier]
    (S : Scheme PK VK SK Context Challenge Nullifier PendingToken Token PendingSpend
      RefundState IssueRequest IssueResponse SpendRequest SpendResponse)
    (kt : KeyTriple PK VK SK)
    (q : ConsQuery Context Challenge IssueRequest SpendRequest) :
    StateT (ConsState Context Nullifier RefundState) ProbComp
      (consReply Nullifier IssueResponse SpendResponse q) := fun st =>
  match q with
  | .issue req c₀ ctxIss =>
    if !(decide (0 < c₀ ∧ c₀ ≤ S.maxCredit)) then
      pure (none, st)
    else do
      let resp? ← S.issueResp kt.sk req c₀ ctxIss
      match resp? with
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
        pure (some (vs.nf, vs.spent, rid), st')
  | .refund rid amount =>
    match st.pendingRef[rid]? with
    | some (some (ctxIss, refSt)) => do
      let stConsumed := { st with pendingRef := st.pendingRef.set rid none }
      let resp? ← S.issueRefund kt.sk refSt amount
      match resp? with
      | none => return (none, stConsumed)
      | some resp =>
        return (some resp, { stConsumed with refunded := (ctxIss, amount) :: stConsumed.refunded })
    | _ => pure (none, st)

/-- Winning predicate for `ACT-CONS`: there exists some context `ctx` with accepted spends where
`totalSpent ctx > totalIssued ctx + totalRefunded ctx`. -/
def consAccept [DecidableEq Context]
    (st : ConsState Context Nullifier RefundState) : Bool :=
  (st.spent.map Prod.fst).any fun ctx =>
    decide (st.totalIssued ctx + st.totalRefunded ctx < st.totalSpent ctx)

/-- The `ACT-CONS` security experiment in verifiability mode `mode`. -/
def consExperiment [DecidableEq Context] [DecidableEq Nullifier]
    (S : Scheme PK VK SK Context Challenge Nullifier PendingToken Token PendingSpend
      RefundState IssueRequest IssueResponse SpendRequest SpendResponse)
    (mode : VerifiabilityMode)
    (A : ConsAdversary PK VK Context Challenge Nullifier IssueRequest IssueResponse
      SpendRequest SpendResponse) : Experiment := do
  let kt ← S.keyGen
  let vkIn : Option VK := match mode with | .pub => some kt.vk | .priv => none
  let (_, st) ← ((A kt.pk vkIn).runState (consOracle S kt)).run ⟨[], [], [], [], []⟩
  return consAccept st

/-- Asymptotic `ACT-CONS` security over a family of schemes in verifiability mode `mode`. -/
def CreditConserving
    {PK VK SK Context Challenge Nullifier PendingToken Token PendingSpend
      RefundState IssueRequest IssueResponse SpendRequest SpendResponse : ℕ → Type}
    [∀ n, DecidableEq (Context n)] [∀ n, DecidableEq (Nullifier n)]
    (F : ∀ n, Scheme (PK n) (VK n) (SK n) (Context n) (Challenge n) (Nullifier n)
      (PendingToken n) (Token n) (PendingSpend n) (RefundState n)
      (IssueRequest n) (IssueResponse n) (SpendRequest n) (SpendResponse n))
    (mode : VerifiabilityMode)
    {Adversary : Type*}
    (toAdv : Adversary → ∀ n,
      ConsAdversary (PK n) (VK n) (Context n) (Challenge n) (Nullifier n)
        (IssueRequest n) (IssueResponse n) (SpendRequest n) (SpendResponse n))
    (Admissible : Adversary → Prop) : Prop :=
  Game.Indistinguishable
    (fun A n => ProbComp.eval (consExperiment (F n) mode (toAdv A n)))
    (fun _ _ => PMF.pure false)
    Admissible

/-- Lift a privately verifiable `ACT-CONS` adversary to a publicly verifiable one by ignoring the
extra `Option VK` input. -/
def liftPrivConsAdversary
    (A : ConsAdversary PK VK Context Challenge Nullifier IssueRequest IssueResponse
      SpendRequest SpendResponse) :
    ConsAdversary PK VK Context Challenge Nullifier IssueRequest IssueResponse
      SpendRequest SpendResponse :=
  fun pk _ => A pk none

/-- Lifting a `priv`-mode adversary into `pub` mode preserves `consExperiment` identically. -/
theorem consExperiment_priv_eq_pub_lift [DecidableEq Context] [DecidableEq Nullifier]
    (S : Scheme PK VK SK Context Challenge Nullifier PendingToken Token PendingSpend
      RefundState IssueRequest IssueResponse SpendRequest SpendResponse)
    (A : ConsAdversary PK VK Context Challenge Nullifier IssueRequest IssueResponse
      SpendRequest SpendResponse) :
    consExperiment S .priv A = consExperiment S .pub (liftPrivConsAdversary A) := rfl

/-- Publicly verifiable `ACT-CONS` security implies privately verifiable `ACT-CONS` security
whenever the adversary class is closed under ignoring `vk`. -/
theorem creditConserving_priv_of_pub
    {PK VK SK Context Challenge Nullifier PendingToken Token PendingSpend
      RefundState IssueRequest IssueResponse SpendRequest SpendResponse : ℕ → Type}
    [∀ n, DecidableEq (Context n)] [∀ n, DecidableEq (Nullifier n)]
    (F : ∀ n, Scheme (PK n) (VK n) (SK n) (Context n) (Challenge n) (Nullifier n)
      (PendingToken n) (Token n) (PendingSpend n) (RefundState n)
      (IssueRequest n) (IssueResponse n) (SpendRequest n) (SpendResponse n))
    {Adversary : Type*}
    (toAdv : Adversary → ∀ n,
      ConsAdversary (PK n) (VK n) (Context n) (Challenge n) (Nullifier n)
        (IssueRequest n) (IssueResponse n) (SpendRequest n) (SpendResponse n))
    (Admissible : Adversary → Prop)
    (hlift : ∀ A, Admissible A → ∃ B, Admissible B ∧
      ∀ n, toAdv B n = liftPrivConsAdversary (toAdv A n))
    (hpub : CreditConserving F .pub toAdv Admissible) :
    CreditConserving F .priv toAdv Admissible := by
  intro A hA
  rcases hlift A hA with ⟨B, hB, hEq⟩
  refine (hpub B hB).congr fun n => ?_
  dsimp only
  rw [hEq n, ← consExperiment_priv_eq_pub_lift]

/-- Refund handles are strictly one-shot: after any supported `consOracle ... (.refund rid a₁)`
transition, a second `.refund rid a₂` immediately returns `none` without modifying the state. -/
theorem consOracle_refund_oneShot [DecidableEq Context] [DecidableEq Nullifier]
    (S : Scheme PK VK SK Context Challenge Nullifier PendingToken Token PendingSpend
      RefundState IssueRequest IssueResponse SpendRequest SpendResponse)
    (kt : KeyTriple PK VK SK)
    (rid a₁ a₂ : ℕ) (st st₁ : ConsState Context Nullifier RefundState)
    (r₁ : Option SpendResponse)
    (h1 : (r₁, st₁) ∈ (ProbComp.eval
      ((consOracle S kt (.refund rid a₁)).run st)).support) :
    ProbComp.eval ((consOracle S kt (.refund rid a₂)).run st₁) = PMF.pure (none, st₁) := by
  change (r₁, st₁) ∈ (ProbComp.eval (consOracle S kt (.refund rid a₁) st)).support at h1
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
        | none =>
          simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hpost
          obtain ⟨_, rfl⟩ := hpost
          exact Or.inr (by simp [List.getElem?_set_self hlt])
        | some resp =>
          simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hpost
          obtain ⟨_, rfl⟩ := hpost
          exact Or.inr (by simp [List.getElem?_set_self hlt])
  change ProbComp.eval (consOracle S kt (.refund rid a₂) st₁) = PMF.pure (none, st₁)
  simp only [consOracle]
  rcases hslot with hnone | hsomenone
  · simp [hnone]
  · simp [hsomenone]

end Cons

/-! ### Game 2: Spend Challenge Binding (`ACT-ChalBind`) -/

section ChalBind

variable {PK VK SK Context Challenge Nullifier PendingToken Token PendingSpend
  RefundState IssueRequest IssueResponse SpendRequest SpendResponse : Type}

/-- An honest client's live ACT token with its issuance context. -/
structure HonestToken (Context Token : Type) where
  /-- Issuance context bound into the token. -/
  ctxIss : Context
  /-- Client's one-shot ACT token. -/
  token : Token

/-- An honest client's pending spend awaiting an optional refund response. -/
structure HonestPendingSpend (Context PendingSpend : Type) where
  /-- Issuance context of the spent token. -/
  ctxIss : Context
  /-- One-shot pending spend state. -/
  pending : PendingSpend

/-- Logged honest spend tuple `(nf, ctxIss, chal, spent)`. -/
structure ChalBindEntry (Context Challenge Nullifier : Type) where
  /-- Nullifier revealed by the honest spend. -/
  nf : Nullifier
  /-- Issuance context of the honest spend. -/
  ctxIss : Context
  /-- Challenge bound into the honest spend. -/
  chal : Challenge
  /-- Credit debit of the honest spend. -/
  spent : ℕ
  deriving DecidableEq

/-- Queries available to the `ACT-ChalBind` adversary: colluding-client `(issue, spend, refund)`
plus honest-client issuance, spend, and refund finalization. -/
inductive ChalBindQuery (Context Challenge IssueRequest SpendRequest SpendResponse : Type) where
  /-- Colluding-client issuance query. -/
  | issue (req : IssueRequest) (initialCredits : ℕ) (ctxIss : Context)
  /-- Colluding-client spend verification query. -/
  | spend (req : SpendRequest) (ctxIss : Context) (chal : Challenge)
  /-- Colluding-client refund query on handle `rid`. -/
  | refund (rid : ℕ) (amount : ℕ)
  /-- Trigger an honest client to issue a token with `initialCredits` under `ctxIss`. -/
  | clientIssue (initialCredits : ℕ) (ctxIss : Context)
  /-- Trigger honest client token `tid` to spend `debit` under `chal`. -/
  | clientSpend (tid : ℕ) (chal : Challenge) (debit : ℕ)
  /-- Deliver `resp` to honest client pending spend `psid`. -/
  | clientFinalize (psid : ℕ) (resp : SpendResponse)

/-- Oracle reply type for `ACT.ChalBindQuery`. -/
abbrev chalBindReply (Nullifier IssueRequest IssueResponse SpendRequest SpendResponse : Type)
    {Context Challenge : Type} :
    ChalBindQuery Context Challenge IssueRequest SpendRequest SpendResponse → Type
  | .issue _ _ _ => Option IssueResponse
  | .spend _ _ _ => Option (Nullifier × ℕ × ℕ)
  | .refund _ _ => Option SpendResponse
  | .clientIssue _ _ => Option (ℕ × IssueRequest × IssueResponse)
  | .clientSpend _ _ _ => Option (ℕ × SpendRequest)
  | .clientFinalize _ _ => Option ℕ

/-- Final output of an `ACT-ChalBind` adversary attempting to hijack an honest nullifier under a
fresh `(ctxIss, chal, spent)` tuple. -/
structure ChalBindOutput (Context Challenge SpendRequest : Type) where
  /-- Target spend request. -/
  req : SpendRequest
  /-- Target issuance context. -/
  ctxIss : Context
  /-- Target spend challenge. -/
  chal : Challenge

/-- An adaptive `ACT-ChalBind` adversary. -/
abbrev ChalBindAdversary (PK VK Context Challenge Nullifier IssueRequest IssueResponse
    SpendRequest SpendResponse : Type) :=
  PK → Option VK →
    ProbOracleComp (chalBindReply Nullifier IssueRequest IssueResponse SpendRequest SpendResponse
      (Context := Context) (Challenge := Challenge))
      (ChalBindOutput Context Challenge SpendRequest)

/-- Challenger state for `ACT-ChalBind`. -/
structure ChalBindState (Context Challenge Nullifier Token PendingSpend RefundState : Type) where
  /-- One-shot server refund handles for colluding-client spends. -/
  pendingRef : List (Option RefundState)
  /-- Honest client live tokens (`none` once consumed by `clientSpend`). -/
  tokens : List (Option (HonestToken Context Token))
  /-- Honest client pending spends (`none` once finalized by `clientFinalize`). -/
  pendingSpends : List (Option (HonestPendingSpend Context PendingSpend))
  /-- Nullifiers emitted by honest client spends. -/
  honestNullifiers : List Nullifier
  /-- Exact `(nf, ctxIss, chal, spent)` tuples emitted by honest client spends. -/
  logged : List (ChalBindEntry Context Challenge Nullifier)

/-- Stateful challenger oracle for `ACT-ChalBind`. -/
def chalBindOracle
    (S : Scheme PK VK SK Context Challenge Nullifier PendingToken Token PendingSpend
      RefundState IssueRequest IssueResponse SpendRequest SpendResponse)
    (kt : KeyTriple PK VK SK)
    (q : ChalBindQuery Context Challenge IssueRequest SpendRequest SpendResponse) :
    StateT (ChalBindState Context Challenge Nullifier Token PendingSpend RefundState) ProbComp
      (chalBindReply Nullifier IssueRequest IssueResponse SpendRequest SpendResponse q) :=
  match q with
  | .issue req c₀ ctxIss =>
    if !(decide (0 < c₀ ∧ c₀ ≤ S.maxCredit)) then
      return none
    else
      StateT.lift (S.issueResp kt.sk req c₀ ctxIss)
  | .spend req ctxIss chal => do
    match S.verifySpend kt.vk req ctxIss chal with
    | none => return none
    | some vs =>
      let st ← get
      let rid := st.pendingRef.length
      set { st with pendingRef := st.pendingRef ++ [some vs.refundState] }
      return some (vs.nf, vs.spent, rid)
  | .refund rid amount => do
    let st ← get
    match st.pendingRef[rid]? with
    | some (some refSt) =>
      set { st with pendingRef := st.pendingRef.set rid none }
      StateT.lift (S.issueRefund kt.sk refSt amount)
    | _ => return none
  | .clientIssue c₀ ctxIss => do
    if !(decide (0 < c₀ ∧ c₀ ≤ S.maxCredit)) then
      return none
    else
      let req? ← StateT.lift (S.issueReq c₀ ctxIss)
      match req? with
      | none => return none
      | some (pending, req) =>
        let resp? ← StateT.lift (S.issueResp kt.sk req c₀ ctxIss)
        match resp? with
        | none => return none
        | some resp =>
          match S.finalizeIssue pending kt.pk c₀ ctxIss resp with
          | none => return none
          | some tok =>
            let st ← get
            let tid := st.tokens.length
            set { st with tokens := st.tokens ++ [some (HonestToken.mk ctxIss tok)] }
            return some (tid, req, resp)
  | .clientSpend tid chal debit => do
    let st ← get
    match st.tokens[tid]? with
    | some (some ht) =>
      let sreq? ← StateT.lift (S.spendReq ht.token kt.pk ht.ctxIss chal debit)
      match sreq? with
      | none => return none
      | some (psp, sreq) =>
        let psid := st.pendingSpends.length
        let tokens' := st.tokens.set tid none
        let pendingSpends' := st.pendingSpends ++ [some (HonestPendingSpend.mk ht.ctxIss psp)]
        match S.verifySpend kt.vk sreq ht.ctxIss chal with
        | none =>
          set { st with tokens := tokens', pendingSpends := pendingSpends' }
          return some (psid, sreq)
        | some vs =>
          let entry : ChalBindEntry Context Challenge Nullifier :=
            ⟨vs.nf, ht.ctxIss, chal, vs.spent⟩
          set { st with
            tokens := tokens'
            pendingSpends := pendingSpends'
            honestNullifiers := vs.nf :: st.honestNullifiers
            logged := entry :: st.logged }
          return some (psid, sreq)
    | _ => return none
  | .clientFinalize psid resp => do
    let st ← get
    match st.pendingSpends[psid]? with
    | some (some hps) =>
      match S.finalizeSpend hps.pending kt.pk hps.ctxIss resp with
      | none => return none
      | some tok' =>
        let tid := st.tokens.length
        set { st with
          pendingSpends := st.pendingSpends.set psid none
          tokens := st.tokens ++ [some (HonestToken.mk hps.ctxIss tok')] }
        return some tid
    | _ => return none

/-- Winning predicate for `ACT-ChalBind`. -/
def chalBindAccept [DecidableEq Context] [DecidableEq Challenge] [DecidableEq Nullifier]
    (S : Scheme PK VK SK Context Challenge Nullifier PendingToken Token PendingSpend
      RefundState IssueRequest IssueResponse SpendRequest SpendResponse)
    (vk : VK)
    (st : ChalBindState Context Challenge Nullifier Token PendingSpend RefundState)
    (out : ChalBindOutput Context Challenge SpendRequest) : Bool :=
  match S.verifySpend vk out.req out.ctxIss out.chal with
  | none => false
  | some vs =>
    let entry : ChalBindEntry Context Challenge Nullifier :=
      ⟨vs.nf, out.ctxIss, out.chal, vs.spent⟩
    decide (vs.nf ∈ st.honestNullifiers ∧ entry ∉ st.logged)

/-- The `ACT-ChalBind` experiment in verifiability mode `mode`. -/
def chalBindExperiment [DecidableEq Context] [DecidableEq Challenge] [DecidableEq Nullifier]
    (S : Scheme PK VK SK Context Challenge Nullifier PendingToken Token PendingSpend
      RefundState IssueRequest IssueResponse SpendRequest SpendResponse)
    (mode : VerifiabilityMode)
    (A : ChalBindAdversary PK VK Context Challenge Nullifier IssueRequest IssueResponse
      SpendRequest SpendResponse) : Experiment := do
  let kt ← S.keyGen
  let vkIn : Option VK := match mode with | .pub => some kt.vk | .priv => none
  let (out, st) ← ((A kt.pk vkIn).runState (chalBindOracle S kt)).run ⟨[], [], [], [], []⟩
  return chalBindAccept S kt.vk st out

/-- Asymptotic `ACT-ChalBind` security over a family of schemes. -/
def ChallengeBinding
    {PK VK SK Context Challenge Nullifier PendingToken Token PendingSpend
      RefundState IssueRequest IssueResponse SpendRequest SpendResponse : ℕ → Type}
    [∀ n, DecidableEq (Context n)] [∀ n, DecidableEq (Challenge n)]
    [∀ n, DecidableEq (Nullifier n)]
    (F : ∀ n, Scheme (PK n) (VK n) (SK n) (Context n) (Challenge n) (Nullifier n)
      (PendingToken n) (Token n) (PendingSpend n) (RefundState n)
      (IssueRequest n) (IssueResponse n) (SpendRequest n) (SpendResponse n))
    (mode : VerifiabilityMode)
    {Adversary : Type*}
    (toAdv : Adversary → ∀ n,
      ChalBindAdversary (PK n) (VK n) (Context n) (Challenge n) (Nullifier n)
        (IssueRequest n) (IssueResponse n) (SpendRequest n) (SpendResponse n))
    (Admissible : Adversary → Prop) : Prop :=
  Game.Indistinguishable
    (fun A n => ProbComp.eval (chalBindExperiment (F n) mode (toAdv A n)))
    (fun _ _ => PMF.pure false)
    Admissible

/-- Lift a `priv`-mode `ACT-ChalBind` adversary to `pub` mode. -/
def liftPrivChalBindAdversary
    (A : ChalBindAdversary PK VK Context Challenge Nullifier IssueRequest IssueResponse
      SpendRequest SpendResponse) :
    ChalBindAdversary PK VK Context Challenge Nullifier IssueRequest IssueResponse
      SpendRequest SpendResponse :=
  fun pk _ => A pk none

/-- Lifting a `priv`-mode `ACT-ChalBind` adversary into `pub` mode preserves the experiment
identically. -/
theorem chalBindExperiment_priv_eq_pub_lift [DecidableEq Context] [DecidableEq Challenge]
    [DecidableEq Nullifier]
    (S : Scheme PK VK SK Context Challenge Nullifier PendingToken Token PendingSpend
      RefundState IssueRequest IssueResponse SpendRequest SpendResponse)
    (A : ChalBindAdversary PK VK Context Challenge Nullifier IssueRequest IssueResponse
      SpendRequest SpendResponse) :
    chalBindExperiment S .priv A = chalBindExperiment S .pub (liftPrivChalBindAdversary A) := rfl

/-- Publicly verifiable `ACT-ChalBind` implies privately verifiable `ACT-ChalBind` whenever the
adversary class is closed under ignoring `vk`. -/
theorem challengeBinding_priv_of_pub
    {PK VK SK Context Challenge Nullifier PendingToken Token PendingSpend
      RefundState IssueRequest IssueResponse SpendRequest SpendResponse : ℕ → Type}
    [∀ n, DecidableEq (Context n)] [∀ n, DecidableEq (Challenge n)]
    [∀ n, DecidableEq (Nullifier n)]
    (F : ∀ n, Scheme (PK n) (VK n) (SK n) (Context n) (Challenge n) (Nullifier n)
      (PendingToken n) (Token n) (PendingSpend n) (RefundState n)
      (IssueRequest n) (IssueResponse n) (SpendRequest n) (SpendResponse n))
    {Adversary : Type*}
    (toAdv : Adversary → ∀ n,
      ChalBindAdversary (PK n) (VK n) (Context n) (Challenge n) (Nullifier n)
        (IssueRequest n) (IssueResponse n) (SpendRequest n) (SpendResponse n))
    (Admissible : Adversary → Prop)
    (hlift : ∀ A, Admissible A → ∃ B, Admissible B ∧
      ∀ n, toAdv B n = liftPrivChalBindAdversary (toAdv A n))
    (hpub : ChallengeBinding F .pub toAdv Admissible) :
    ChallengeBinding F .priv toAdv Admissible := by
  intro A hA
  rcases hlift A hA with ⟨B, hB, hEq⟩
  refine (hpub B hB).congr fun n => ?_
  dsimp only
  rw [hEq n, ← chalBindExperiment_priv_eq_pub_lift]

end ChalBind

/-! ### Game 3: Malicious-Moderator Unlinkability & Balance-Hiding (`ACT-UNLINK`) -/

section Unlink

variable {PK VK SK Context Challenge Nullifier PendingToken Token PendingSpend
  RefundState IssueRequest IssueResponse SpendRequest SpendResponse : Type}

/-- Which slot (`left` or `right`) of a swapped challenge pair is being queried. -/
inductive PairSlot where
  /-- Left slot (holds `tid0` when `b = false`, `tid1` when `b = true`). -/
  | left
  /-- Right slot (holds `tid1` when `b = false`, `tid0` when `b = true`). -/
  | right
  deriving DecidableEq

/-- Lifecycle status of one slot inside a challenge pair. -/
inductive SlotStatus (Token PendingSpend : Type) where
  /-- Token is live and available to spend. -/
  | live (tok : Token)
  /-- Token has been consumed in a spend and awaits an optional refund (`HeldForUpdate`). -/
  | held (pending : PendingSpend) (spent : ℕ)

/-- State of one slot in a challenge pair, tracking the real-world object alongside the exact
deterministic balances of both worlds `(bal0, bal1)`. -/
structure PairSlotState (Token PendingSpend : Type) where
  /-- Real-world token or pending spend for bit `b`. -/
  status : SlotStatus Token PendingSpend
  /-- Arithmetic balance of this slot in world `b = false`. -/
  bal0 : ℕ
  /-- Arithmetic balance of this slot in world `b = true`. -/
  bal1 : ℕ

/-- A swapped challenge pair of two tokens sharing `(pk, ctxIss)`. -/
structure ChallengePair (PK Context Token PendingSpend : Type) where
  /-- Shared Moderator public key. -/
  pk : PK
  /-- Shared issuance context. -/
  ctxIss : Context
  /-- Left slot state. -/
  leftSlot : PairSlotState Token PendingSpend
  /-- Right slot state. -/
  rightSlot : PairSlotState Token PendingSpend

/-- Pending single-token issuance awaiting an adversary `IssueResponse`. -/
structure UnlinkPendingIssue (PK Context PendingToken : Type) where
  /-- Adversary-chosen Moderator public key. -/
  pk : PK
  /-- Initial credit amount `c₀`. -/
  initialCredits : ℕ
  /-- Issuance context. -/
  ctxIss : Context
  /-- Client's one-shot pending issuance state. -/
  pending : PendingToken

/-- Single finalized token in the open pool before pairing. -/
structure PoolToken (PK Context Token : Type) where
  /-- Moderator public key under which this token was finalized. -/
  pk : PK
  /-- Issuance context. -/
  ctxIss : Context
  /-- Tracked credit balance of this token. -/
  bal : ℕ
  /-- Client's one-shot token. -/
  token : Token

/-- Single-token pending spend in the open pool. -/
structure PoolPendingSpend (PK Context PendingSpend : Type) where
  /-- Moderator public key. -/
  pk : PK
  /-- Issuance context. -/
  ctxIss : Context
  /-- Remaining balance after debit (`oldBal - debit`). -/
  remainingBal : ℕ
  /-- Client's one-shot pending spend state. -/
  pending : PendingSpend

/-- Challenger state for `ACT-UNLINK`. -/
structure UnlinkState (PK Context PendingToken Token PendingSpend : Type) where
  /-- Pending single-token issuances (`none` once consumed). -/
  issPending : List (Option (UnlinkPendingIssue PK Context PendingToken))
  /-- Live single tokens in the open pool (`none` once spent or paired). -/
  pool : List (Option (PoolToken PK Context Token))
  /-- Pending single-token spends (`none` once finalized). -/
  spendPending : List (Option (PoolPendingSpend PK Context PendingSpend))
  /-- Swapped challenge pairs supporting multi-round spends and concurrent stalling. -/
  pairs : List (ChallengePair PK Context Token PendingSpend)

/-- Queries available to the malicious-Moderator `ACT-UNLINK` adversary. -/
inductive UnlinkQuery (PK Context Challenge IssueResponse SpendResponse : Type) where
  /-- Start issuing a single honest token under adversary-chosen `(pk, c₀, ctxIss)`. -/
  | issueStart (pk : PK) (initialCredits : ℕ) (ctxIss : Context)
  /-- Finish pending issuance `iid` with `resp`. -/
  | issueFinish (iid : ℕ) (resp : IssueResponse)
  /-- Spend single pool token `tid` by `debit` under `chal`. -/
  | spend (tid : ℕ) (chal : Challenge) (debit : ℕ)
  /-- Finalize single pending spend `psid` with `resp`. -/
  | finalizeSpend (psid : ℕ) (resp : SpendResponse)
  /-- Move two live pool tokens `(tid0, tid1)` sharing `(pk, ctxIss)` into a swapped challenge
  pair (`b = false`: `left = tid0, right = tid1`; `b = true`: `left = tid1, right = tid0`). -/
  | pair (tid0 tid1 : ℕ)
  /-- Spend `slot` of challenge pair `pid` by `debit` under `chal` (admissible iff feasible in
  both worlds). -/
  | pairSpend (pid : ℕ) (slot : PairSlot) (chal : Challenge) (debit : ℕ)
  /-- Finalize `slot` of challenge pair `pid` with `resp` (admissible iff parsed refund does not
  overflow `maxCredit` in either world). -/
  | pairFinalize (pid : ℕ) (slot : PairSlot) (resp : SpendResponse)

/-- Oracle reply type for `ACT.UnlinkQuery`. -/
abbrev unlinkReply (IssueRequest SpendRequest : Type)
    {PK Context Challenge IssueResponse SpendResponse : Type} :
    UnlinkQuery PK Context Challenge IssueResponse SpendResponse → Type
  | .issueStart _ _ _ => Option (ℕ × IssueRequest)
  | .issueFinish _ _ => Option ℕ
  | .spend _ _ _ => Option (ℕ × SpendRequest)
  | .finalizeSpend _ _ => Option ℕ
  | .pair _ _ => Option ℕ
  | .pairSpend _ _ _ _ => Option SpendRequest
  | .pairFinalize _ _ _ => Bool

/-- An adaptive malicious-Moderator `ACT-UNLINK` adversary outputting a Boolean guess `b'`. -/
abbrev UnlinkAdversary
    (PK Context Challenge IssueRequest IssueResponse SpendRequest SpendResponse : Type) :=
  ProbOracleComp (unlinkReply IssueRequest SpendRequest (PK := PK) (Context := Context)
    (Challenge := Challenge) (IssueResponse := IssueResponse) (SpendResponse := SpendResponse)) Bool

/-- Read the selected slot of a `ChallengePair`. -/
def ChallengePair.getSlot (cp : ChallengePair PK Context Token PendingSpend) :
    PairSlot → PairSlotState Token PendingSpend
  | .left => cp.leftSlot
  | .right => cp.rightSlot

/-- Update the selected slot of a `ChallengePair`. -/
def ChallengePair.setSlot (cp : ChallengePair PK Context Token PendingSpend)
    (slot : PairSlot) (st : PairSlotState Token PendingSpend) :
    ChallengePair PK Context Token PendingSpend :=
  match slot with
  | .left => { cp with leftSlot := st }
  | .right => { cp with rightSlot := st }

/-- Stateful challenger oracle for `ACT-UNLINK` parameterized by challenge bit `b`. -/
def unlinkOracle [DecidableEq PK] [DecidableEq Context]
    (S : Scheme PK VK SK Context Challenge Nullifier PendingToken Token PendingSpend
      RefundState IssueRequest IssueResponse SpendRequest SpendResponse)
    (b : Bool)
    (q : UnlinkQuery PK Context Challenge IssueResponse SpendResponse) :
    StateT (UnlinkState PK Context PendingToken Token PendingSpend) ProbComp
      (unlinkReply IssueRequest SpendRequest q) :=
  match q with
  | .issueStart pk c₀ ctxIss => do
    if !(decide (0 < c₀ ∧ c₀ ≤ S.maxCredit)) then
      return none
    else
      let req? ← StateT.lift (S.issueReq c₀ ctxIss)
      match req? with
      | none => return none
      | some (pending, req) =>
        let st ← get
        let iid := st.issPending.length
        set { st with
          issPending := st.issPending ++ [some (UnlinkPendingIssue.mk pk c₀ ctxIss pending)] }
        return some (iid, req)
  | .issueFinish iid resp => do
    let st ← get
    match st.issPending[iid]? with
    | some (some pi) =>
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
    | _ => return none
  | .spend tid chal debit => do
    let st ← get
    match st.pool[tid]? with
    | some (some pt) =>
      if !(decide (0 < debit ∧ debit ≤ pt.bal)) then
        return none
      else
        let sreq? ← StateT.lift (S.spendReq pt.token pt.pk pt.ctxIss chal debit)
        match sreq? with
        | none => return none
        | some (psp, sreq) =>
          let psid := st.spendPending.length
          set { st with
            pool := st.pool.set tid none
            spendPending := st.spendPending ++
              [some (PoolPendingSpend.mk pt.pk pt.ctxIss (pt.bal - debit) psp)] }
          return some (psid, sreq)
    | _ => return none
  | .finalizeSpend psid resp => do
    let st ← get
    match st.spendPending[psid]? with
    | some (some pps) =>
      match S.parseRefund resp with
      | none => return none
      | some r =>
        if !(decide (pps.remainingBal + r ≤ S.maxCredit)) then
          return none
        else
          match S.finalizeSpend pps.pending pps.pk pps.ctxIss resp with
          | none => return none
          | some tok' =>
            let tid := st.pool.length
            let pt : PoolToken PK Context Token := ⟨pps.pk, pps.ctxIss, pps.remainingBal + r, tok'⟩
            set { st with
              spendPending := st.spendPending.set psid none
              pool := st.pool ++ [some pt] }
            return some tid
    | _ => return none
  | .pair tid0 tid1 => do
    let st ← get
    if decide (tid0 = tid1) then
      return none
    else
      match st.pool[tid0]?, st.pool[tid1]? with
      | some (some pt0), some (some pt1) =>
        if !(decide (pt0.pk = pt1.pk ∧ pt0.ctxIss = pt1.ctxIss)) then
          return none
        else
          let leftTok := if b then pt1.token else pt0.token
          let rightTok := if b then pt0.token else pt1.token
          let cp : ChallengePair PK Context Token PendingSpend :=
            { pk := pt0.pk
              ctxIss := pt0.ctxIss
              leftSlot := ⟨.live leftTok, pt0.bal, pt1.bal⟩
              rightSlot := ⟨.live rightTok, pt1.bal, pt0.bal⟩ }
          let pid := st.pairs.length
          let pool' := (st.pool.set tid0 none).set tid1 none
          set { st with pool := pool', pairs := st.pairs ++ [cp] }
          return some pid
      | _, _ => return none
  | .pairSpend pid slot chal debit => do
    let st ← get
    match st.pairs[pid]? with
    | none => return none
    | some cp =>
      let ss := cp.getSlot slot
      match ss.status with
      | .held _ _ => return none
      | .live tok =>
        if !(decide (0 < debit ∧ debit ≤ ss.bal0 ∧ debit ≤ ss.bal1)) then
          return none
        else
          let sreq? ← StateT.lift (S.spendReq tok cp.pk cp.ctxIss chal debit)
          match sreq? with
          | none => return none
          | some (psp, sreq) =>
            let ss' : PairSlotState Token PendingSpend :=
              ⟨.held psp debit, ss.bal0 - debit, ss.bal1 - debit⟩
            let cp' := cp.setSlot slot ss'
            set { st with pairs := st.pairs.set pid cp' }
            return some sreq
  | .pairFinalize pid slot resp => do
    let st ← get
    match st.pairs[pid]? with
    | none => return false
    | some cp =>
      let ss := cp.getSlot slot
      match ss.status with
      | .live _ => return false
      | .held psp _ =>
        match S.parseRefund resp with
        | none => return false
        | some r =>
          if !(decide (ss.bal0 + r ≤ S.maxCredit ∧ ss.bal1 + r ≤ S.maxCredit)) then
            return false
          else
            match S.finalizeSpend psp cp.pk cp.ctxIss resp with
            | none => return false
            | some tok' =>
              let ss' : PairSlotState Token PendingSpend :=
                ⟨.live tok', ss.bal0 + r, ss.bal1 + r⟩
              let cp' := cp.setSlot slot ss'
              set { st with pairs := st.pairs.set pid cp' }
              return true

/-- The `ACT-UNLINK` distinguishing experiment for challenge bit `b`. -/
def unlinkExperiment [DecidableEq PK] [DecidableEq Context]
    (S : Scheme PK VK SK Context Challenge Nullifier PendingToken Token PendingSpend
      RefundState IssueRequest IssueResponse SpendRequest SpendResponse)
    (A : UnlinkAdversary PK Context Challenge IssueRequest IssueResponse SpendRequest SpendResponse)
    (b : Bool) : Experiment :=
  Prod.fst <$> ((A.runState (unlinkOracle S b)).run ⟨[], [], [], []⟩)

/-- Asymptotic `ACT-UNLINK` privacy over a family of schemes. -/
def Unlinkable
    {PK VK SK Context Challenge Nullifier PendingToken Token PendingSpend
      RefundState IssueRequest IssueResponse SpendRequest SpendResponse : ℕ → Type}
    [∀ n, DecidableEq (PK n)] [∀ n, DecidableEq (Context n)]
    (F : ∀ n, Scheme (PK n) (VK n) (SK n) (Context n) (Challenge n) (Nullifier n)
      (PendingToken n) (Token n) (PendingSpend n) (RefundState n)
      (IssueRequest n) (IssueResponse n) (SpendRequest n) (SpendResponse n))
    {Adversary : Type*}
    (toAdv : Adversary → ∀ n,
      UnlinkAdversary (PK n) (Context n) (Challenge n)
        (IssueRequest n) (IssueResponse n) (SpendRequest n) (SpendResponse n))
    (Admissible : Adversary → Prop) : Prop :=
  Game.Indistinguishable
    (fun A n => ProbComp.eval (unlinkExperiment (F n) (toAdv A n) false))
    (fun A n => ProbComp.eval (unlinkExperiment (F n) (toAdv A n) true))
    Admissible

end Unlink

end Cslib.Crypto.AnonymousToken.ACT
