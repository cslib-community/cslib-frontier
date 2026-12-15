/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.IHAT
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.Basic
import CslibFrontier.Tactic.SuppCases

/-!
# Generic Commit-and-Prove Issuer-Hiding Anonymous Tokens (IHAT)

Instantiates `Cslib.Crypto.AnonymousToken.IHAT.Scheme` for 1-RTT, multishow, multi-anchor
Issuer-Hiding Anonymous Tokens from any `MintPresent.TagMint`, `MintPresent.PresentationSystem`,
and deterministic nullifier derivation `deriveNf : NfKey → Context → ℕ → Nullifier`.

The construction supports both:

* **Proof-bearing issuance (`proofFreeIssue = false`):** the issuance proof checks knowledge of an
  opening `(nfKey, r)` to `c = Com(nfKey, ctxIss, r)`, allowing `tag c _ := c`.
* **Proof-free tagged issuance (`proofFreeIssue = true`):** `IssueProof := Unit` and
  `IhatIssueRel` is `True`, with `tag c ctxIss` binding both the commitment digest and the issuance
  context.
* **Optional wire caps (`maxShowsCap`, `maxAnchorsCap : Option ℕ`):** `none, none` yields unbounded
  `IHAT.Scheme.Correct`, while concrete finite caps (such as `some 65535` and `some (2 ^ 30)`)
  yield bounded-wire correctness `commitProveIHAT_redeemCorrect_withinCaps` while remaining directly
  compatible with unmodified `IHAT.omufExperiment`, `IHAT.chalBindExperiment`, and
  `IHAT.unlinkExperiment`.

## Scope

This module provides the generic protocol construction, exact issuance and redemption relations,
correctness and nullifier-determinism theorems, and the combined secret-opening ZK interface
shared by downstream challenge-binding and unlinkability reductions. No running-time claims are
made; security reductions live in sibling modules (tracked under `#7068`).

## Main definitions

* `Cslib.Crypto.AnonymousToken.MintPresent.IhatCarriers`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ihatTypes`: bundled primitive carrier types and induced
  `IHAT.Types`.
* `Cslib.Crypto.AnonymousToken.MintPresent.findLastMatchIdx?`: constant-time-style last-match
  Anchor-set scanner.
* `Cslib.Crypto.AnonymousToken.MintPresent.IhatIssueRel`,
  `Cslib.Crypto.AnonymousToken.MintPresent.IhatRedeemRel`,
  `Cslib.Crypto.AnonymousToken.MintPresent.checkIhatRedeemRel`: issuance and redemption relations
  and computable redemption relation check.
* `Cslib.Crypto.AnonymousToken.MintPresent.IhatConfig`,
  `Cslib.Crypto.AnonymousToken.MintPresent.commitProveIHAT`: generic Commit-and-Prove IHAT
  configuration and `IHAT.Scheme` instantiation.
* `Cslib.Crypto.AnonymousToken.MintPresent.ihatCombinedSys`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ihatMkWit`,
  `Cslib.Crypto.AnonymousToken.MintPresent.IhatSimToken`: combined issuance-and-redemption
  `SecretOpeningZK` interface with reusable per-token opening handles.

## Main results

* `Cslib.Crypto.AnonymousToken.MintPresent.findLastMatchIdx?_some`,
  `Cslib.Crypto.AnonymousToken.MintPresent.findLastMatchIdx?_isSome_of_mem`: soundness and
  existence characterization of `findLastMatchIdx?`.
* `Cslib.Crypto.AnonymousToken.MintPresent.checkIhatRedeemRel_eq_true_iff`: equivalence between
  computable `checkIhatRedeemRel` and `IhatRedeemRel`.
* `Cslib.Crypto.AnonymousToken.MintPresent.commitProveIHAT_issueCorrect`,
  `Cslib.Crypto.AnonymousToken.MintPresent.commitProveIHAT_redeemCorrect_withinCaps`,
  `Cslib.Crypto.AnonymousToken.MintPresent.commitProveIHAT_redeemCorrect`,
  `Cslib.Crypto.AnonymousToken.MintPresent.commitProveIHAT_correct`: issuance, bounded-wire, and
  unbounded correctness of `commitProveIHAT`.
* `Cslib.Crypto.AnonymousToken.MintPresent.commitProveIHAT_nullifierDeterministic`: unconditional
  nullifier determinism of `commitProveIHAT`.

## References

* [*VOLE-IHAT*][VOLEIHAT2026], Protocol / Issuance and Redemption.
* [*vole-mole*][VoleMole2026], Commit-and-Prove IHAT construction and concrete wire caps.
-/

public section

namespace Cslib.Crypto.AnonymousToken.MintPresent

open Cslib Cslib.Crypto Cslib.Probability

/-! ### Carrier bundle, record types, and `IhatConfig` -/

/-- Bundled primitive carrier types for a Commit-and-Prove IHAT construction. Define concrete
instances with `abbrev` so typeclass search reduces projections transparently. -/
structure IhatCarriers : Type 1 where
  /-- Anchor public key included in Moderator Anchor Sets. -/
  PK : Type
  /-- Anchor secret signing key. -/
  SK : Type
  /-- Issuance and redemption context type. -/
  Context : Type
  /-- Per-redemption challenge bound into the redemption proof statement. -/
  Challenge : Type
  /-- Secret per-token nullifier derivation key `nf_key`. -/
  NfKey : Type
  /-- Deterministic per-`(token, ctxRed, showIndex)` nullifier. -/
  Nullifier : Type
  /-- Blind commitment digest type (`= Target` in proof-bearing mode where `tag c _ = c`). -/
  Com : Type
  /-- Secret commitment opening randomness `r`. -/
  Opening : Type
  /-- Target type signed by `mint.sig`. -/
  Target : Type
  /-- Anchor signature / trapdoor-preimage type. -/
  Sig : Type
  /-- Issuance proof type (`Unit` in proof-free tagged mode). -/
  IssueProof : Type
  /-- Redemption presentation proof type. -/
  RedeemProof : Type

/-- Semantic message committed inside an IHAT commitment `Com(nfKey, ctxIss, r)`. -/
structure IhatComMsg (NfKey Context : Type) where
  /-- Secret per-token nullifier key `nf_key`. -/
  nfKey : NfKey
  /-- Issuance context `ctx_iss`. -/
  ctxIss : Context
  deriving DecidableEq

/-- Public input to the per-token nullifier PRF `deriveNf nfKey ctxRed showIndex`. -/
structure IhatDeriveArg (Context : Type) where
  /-- Redemption context `ctx_red`. -/
  ctxRed : Context
  /-- Multishow index `show_index < max_shows`. -/
  showIndex : ℕ
  deriving DecidableEq

/-- Full preimage candidate `(nfKey, ctxRed, showIndex)` for nullifier target-preimage games. -/
structure IhatDerivePreimage (NfKey Context : Type) where
  /-- Candidate nullifier key. -/
  nfKey : NfKey
  /-- Candidate redemption context. -/
  ctxRed : Context
  /-- Candidate show index. -/
  showIndex : ℕ
  deriving DecidableEq

/-- Full input pair `(c, ctxIss)` to `mint.tag`. -/
structure IhatTagPair (Com Context : Type) where
  /-- Commitment digest `c`. -/
  c : Com
  /-- Issuance context `ctx_iss`. -/
  ctxIss : Context
  deriving DecidableEq

/-- Public statement for the IHAT issuance proof system. -/
structure IhatIssueStmt (Context Com : Type) where
  /-- Issuance context `ctx_iss`. -/
  ctxIss : Context
  /-- Blinded commitment `c`. -/
  c : Com
  deriving DecidableEq

/-- Private witness for the IHAT issuance proof system. -/
structure IhatIssueWit (NfKey Opening : Type) where
  /-- Secret nullifier key `nf_key`. -/
  nfKey : NfKey
  /-- Secret commitment opening `r`. -/
  r : Opening
  deriving DecidableEq

/-- Public statement for the IHAT redemption proof system; `anchors` is ordered and `chal` is
bound into the statement for fresh-statement simulation-extractability. -/
structure IhatRedeemStmt (PK Context Challenge Nullifier : Type) where
  /-- Ordered, non-empty, duplicate-free Anchor Set. -/
  anchors : List PK
  /-- Issuance context `ctx_iss`. -/
  ctxIss : Context
  /-- Redemption context `ctx_red`. -/
  ctxRed : Context
  /-- Per-redemption challenge bound into the proof statement. -/
  chal : Challenge
  /-- Per-context show limit `max_shows ≥ 1`. -/
  maxShows : ℕ
  /-- Revealed derived nullifier `nf`. -/
  nf : Nullifier
  deriving DecidableEq

/-- Private witness for the IHAT redemption proof system. -/
structure IhatRedeemWit (NfKey Opening Sig : Type) where
  /-- Index of the issuing Anchor in `stmt.anchors`. -/
  anchorIdx : ℕ
  /-- Secret nullifier key `nf_key`. -/
  nfKey : NfKey
  /-- Secret commitment opening `r`. -/
  r : Opening
  /-- Secret multishow index `show_index < stmt.maxShows`. -/
  showIndex : ℕ
  /-- Anchor signature / preimage certifying `tag (Com(nfKey, ctxIss, r)) ctxIss`. -/
  sig : Sig
  deriving DecidableEq

/-- Client one-shot pending issuance state. -/
structure IhatPendingToken (NfKey Com Opening : Type) where
  /-- Secret nullifier key `nf_key`. -/
  nfKey : NfKey
  /-- Secret commitment opening `r`. -/
  r : Opening
  /-- Cached commitment `c = Com(nfKey, ctxIss, r)`. -/
  c : Com
  deriving DecidableEq

/-- Immutable, reusable finalized client IHAT token. -/
structure IhatToken (NfKey Opening Sig : Type) where
  /-- Secret nullifier key `nf_key`. -/
  nfKey : NfKey
  /-- Secret commitment opening `r`. -/
  r : Opening
  /-- Anchor signature / preimage `s`. -/
  sig : Sig
  deriving DecidableEq

/-- Wire issuance request `(c, proof)`. -/
structure IhatIssueRequest (Com IssueProof : Type) where
  /-- Blinded commitment `c`. -/
  c : Com
  /-- Issuance proof (`Unit` in proof-free tagged mode). -/
  proof : IssueProof
  deriving DecidableEq

/-- Wire redemption request `(nf, proof)`. -/
structure IhatRedeemRequest (Nullifier RedeemProof : Type) where
  /-- Revealed derived nullifier `nf`. -/
  nf : Nullifier
  /-- Redemption presentation proof. -/
  proof : RedeemProof
  deriving DecidableEq

/-- `IHAT.Types` induced by `C : IhatCarriers`. -/
abbrev ihatTypes (C : IhatCarriers) : IHAT.Types where
  PK := C.PK
  SK := C.SK
  Context := C.Context
  Challenge := C.Challenge
  Nullifier := C.Nullifier
  PendingToken := IhatPendingToken C.NfKey C.Com C.Opening
  Token := IhatToken C.NfKey C.Opening C.Sig
  IssueRequest := IhatIssueRequest C.Com C.IssueProof
  IssueResponse := C.Sig
  RedeemRequest := IhatRedeemRequest C.Nullifier C.RedeemProof

/-- Convert `IHAT.RedeemParams` and a nullifier into `IhatRedeemStmt`. -/
@[expose] def IhatRedeemStmt.ofParams {C : IhatCarriers}
    (params : IHAT.RedeemParams (ihatTypes C)) (nf : C.Nullifier) :
    IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier :=
  ⟨params.anchors, params.ctxIss, params.ctxRed, params.chal, params.maxShows, nf⟩

/-- Optional inclusive upper-bound check (`none` = unbounded, `some m` = `n ≤ m`). -/
@[expose] def withinCap (cap : Option ℕ) (n : ℕ) : Bool :=
  match cap with
  | none => true
  | some m => decide (n ≤ m)

/-- Optional strict upper-bound predicate on `showIndex`
(`showIndex < maxShows ≤ m → showIndex < m`). -/
@[expose] def belowCap (cap : Option ℕ) (n : ℕ) : Prop :=
  match cap with
  | none => True
  | some m => n < m

instance (cap : Option ℕ) (n : ℕ) : Decidable (belowCap cap n) :=
  match cap with
  | none => isTrue trivial
  | some m => inferInstanceAs (Decidable (n < m))

/-- Return the last index `i < xs.length` where `p xs[i] = true`, modelling a constant-time scan
that overwrites the selected index on every match. -/
@[expose] def findLastMatchIdx? {α : Type} (p : α → Bool) (xs : List α) : Option ℕ :=
  (xs.foldl (fun (acc : ℕ × Option ℕ) x =>
    (acc.1 + 1, if p x then some acc.1 else acc.2)) (0, none)).2

private lemma foldl_findLastMatchIdx?_some {α : Type} (p : α → Bool) :
    ∀ (xs : List α) (k : ℕ) (cur : Option ℕ) {i : ℕ},
      (xs.foldl (fun (acc : ℕ × Option ℕ) x =>
        (acc.1 + 1, if p x then some acc.1 else acc.2)) (k, cur)).2 = some i →
      cur = some i ∨ ∃ (j : ℕ) (hj : j < xs.length), i = k + j ∧ p (xs[j]'hj) = true
  | [], _, _, _, h => Or.inl h
  | x :: xs, k, cur, i, h => by
    rcases foldl_findLastMatchIdx?_some p xs (k + 1) (if p x then some k else cur) h with
      hcur | ⟨j, hj, rfl, hpx⟩
    · cases hpx : p x with
      | true =>
        simp only [hpx, ↓reduceIte, Option.some.injEq] at hcur
        exact Or.inr ⟨0, Nat.zero_lt_succ xs.length, by omega, hpx⟩
      | false =>
        simp only [hpx, Bool.false_eq_true, ↓reduceIte] at hcur
        exact Or.inl hcur
    · exact Or.inr ⟨j + 1, Nat.succ_lt_succ hj, by omega, hpx⟩

/-- Any index returned by `findLastMatchIdx?` is in bounds and satisfies `p`. -/
theorem findLastMatchIdx?_some {α : Type} {p : α → Bool} {xs : List α} {i : ℕ}
    (h : findLastMatchIdx? p xs = some i) :
    ∃ hi : i < xs.length, p (xs[i]'hi) = true := by
  rcases foldl_findLastMatchIdx?_some p xs 0 none h with hnone | ⟨j, hj, rfl, hp⟩
  · exact nomatch hnone
  · simpa only [Nat.zero_add] using ⟨hj, hp⟩

private lemma foldl_findLastMatchIdx?_isSome {α : Type} (p : α → Bool) :
    ∀ (xs : List α) (k : ℕ) (cur : Option ℕ),
      (cur.isSome = true ∨ ∃ x ∈ xs, p x = true) →
      (xs.foldl (fun (acc : ℕ × Option ℕ) x =>
        (acc.1 + 1, if p x then some acc.1 else acc.2)) (k, cur)).2.isSome = true
  | [], _, cur, h => by
    rcases h with hcur | ⟨_, hx, _⟩
    · exact hcur
    · exact (List.not_mem_nil hx).elim
  | y :: ys, k, cur, h => by
    apply foldl_findLastMatchIdx?_isSome p ys (k + 1) (if p y then some k else cur)
    rcases h with hcur | ⟨x, hx, hpx⟩
    · cases hpy : p y
      · simp only [Bool.false_eq_true, ↓reduceIte, hcur, true_or]
      · simp only [↓reduceIte, Option.isSome_some, true_or]
    · rcases List.mem_cons.mp hx with rfl | hmem
      · simp only [hpx, ↓reduceIte, Option.isSome_some, true_or]
      · exact Or.inr ⟨x, hmem, hpx⟩

/-- If some element of `xs` satisfies `p`, then `findLastMatchIdx? p xs` returns `some i`. -/
theorem findLastMatchIdx?_isSome_of_mem {α : Type} {p : α → Bool} {xs : List α} {x : α}
    (hx : x ∈ xs) (hp : p x = true) :
    ∃ i, findLastMatchIdx? p xs = some i :=
  Option.isSome_iff_exists.mp <|
    foldl_findLastMatchIdx?_isSome p xs 0 none (Or.inr ⟨x, hx, hp⟩)

/-- Exact semantic IHAT issuance relation: `True` in proof-free tagged mode, and
`com.eval ⟨wit.nfKey, stmt.ctxIss⟩ wit.r = stmt.c` in proof-bearing mode. -/
@[expose] def IhatIssueRel {C : IhatCarriers} (proofFreeIssue : Bool)
    (com : BlindCom (IhatComMsg C.NfKey C.Context) C.Com C.Opening)
    (stmt : IhatIssueStmt C.Context C.Com) (wit : IhatIssueWit C.NfKey C.Opening) : Prop :=
  if proofFreeIssue then True
  else com.eval ⟨wit.nfKey, stmt.ctxIss⟩ wit.r = stmt.c

/-- Exact semantic IHAT redemption relation. Includes `maxShowsCap` and `maxAnchorsCap` so a
concrete bounded-degree circuit satisfies `redeemRel_iff` and `redeemSys.Complete` without
handling out-of-cap statements. -/
structure IhatRedeemRel {C : IhatCarriers} [DecidableEq C.PK]
    (maxShowsCap maxAnchorsCap : Option ℕ)
    (deriveNf : C.NfKey → C.Context → ℕ → C.Nullifier)
    (com : BlindCom (IhatComMsg C.NfKey C.Context) C.Com C.Opening)
    (tag : C.Com → C.Context → C.Target)
    (sig : Signature.Scheme C.PK C.SK C.Target C.Sig)
    (stmt : IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier)
    (wit : IhatRedeemWit C.NfKey C.Opening C.Sig) : Prop where
  /-- Anchor Set is non-empty and duplicate-free. -/
  validAnchors : IHAT.validAnchorSet stmt.anchors = true
  /-- `maxShows` obeys the optional wire cap. -/
  maxShows_cap : withinCap maxShowsCap stmt.maxShows = true
  /-- `anchors.length` obeys the optional wire cap. -/
  maxAnchors_cap : withinCap maxAnchorsCap stmt.anchors.length = true
  /-- Selected Anchor index is in bounds. -/
  anchorIdx_lt : wit.anchorIdx < stmt.anchors.length
  /-- Show index is strictly below `stmt.maxShows` (hence `1 ≤ stmt.maxShows`). -/
  showIndex_lt : wit.showIndex < stmt.maxShows
  /-- Derived nullifier equals the public statement nullifier. -/
  nf_eq : deriveNf wit.nfKey stmt.ctxRed wit.showIndex = stmt.nf
  /-- Selected Anchor's public key verifies `wit.sig` on `tag (Com(nfKey, ctxIss, r)) ctxIss`. -/
  sig_valid :
    sig.verify (stmt.anchors[wit.anchorIdx]'anchorIdx_lt)
      (tag (com.eval ⟨wit.nfKey, stmt.ctxIss⟩ wit.r) stmt.ctxIss) wit.sig = true

/-- Computable Boolean check equivalent to `IhatRedeemRel`. -/
@[expose] def checkIhatRedeemRel {C : IhatCarriers} [DecidableEq C.PK] [DecidableEq C.Nullifier]
    (maxShowsCap maxAnchorsCap : Option ℕ)
    (deriveNf : C.NfKey → C.Context → ℕ → C.Nullifier)
    (com : BlindCom (IhatComMsg C.NfKey C.Context) C.Com C.Opening)
    (tag : C.Com → C.Context → C.Target)
    (sig : Signature.Scheme C.PK C.SK C.Target C.Sig)
    (stmt : IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier)
    (wit : IhatRedeemWit C.NfKey C.Opening C.Sig) : Bool :=
  IHAT.validAnchorSet stmt.anchors &&
  withinCap maxShowsCap stmt.maxShows &&
  withinCap maxAnchorsCap stmt.anchors.length &&
  decide (wit.showIndex < stmt.maxShows) &&
  decide (deriveNf wit.nfKey stmt.ctxRed wit.showIndex = stmt.nf) &&
  match stmt.anchors[wit.anchorIdx]? with
  | none => false
  | some pk =>
    sig.verify pk (tag (com.eval ⟨wit.nfKey, stmt.ctxIss⟩ wit.r) stmt.ctxIss) wit.sig

/-- `checkIhatRedeemRel` returns `true` iff `IhatRedeemRel` holds. -/
theorem checkIhatRedeemRel_eq_true_iff {C : IhatCarriers}
    [DecidableEq C.PK] [DecidableEq C.Nullifier]
    (maxShowsCap maxAnchorsCap : Option ℕ)
    (deriveNf : C.NfKey → C.Context → ℕ → C.Nullifier)
    (com : BlindCom (IhatComMsg C.NfKey C.Context) C.Com C.Opening)
    (tag : C.Com → C.Context → C.Target)
    (sig : Signature.Scheme C.PK C.SK C.Target C.Sig)
    (stmt : IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier)
    (wit : IhatRedeemWit C.NfKey C.Opening C.Sig) :
    checkIhatRedeemRel maxShowsCap maxAnchorsCap deriveNf com tag sig stmt wit = true ↔
      IhatRedeemRel maxShowsCap maxAnchorsCap deriveNf com tag sig stmt wit := by
  unfold checkIhatRedeemRel
  constructor
  · intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨hval, hms⟩, hma⟩, hshow⟩, hnf⟩, hsig⟩
    cases hget : stmt.anchors[wit.anchorIdx]? with
    | none => simp only [hget, Bool.false_eq_true] at hsig
    | some pk =>
      simp only [hget] at hsig
      have ⟨hlt, hpk⟩ := List.getElem?_eq_some_iff.mp hget
      exact ⟨hval, hms, hma, hlt, hshow, hnf, hpk ▸ hsig⟩
  · rintro ⟨hval, hms, hma, hlt, hshow, hnf, hsig⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.getElem?_eq_getElem hlt]
    exact ⟨⟨⟨⟨⟨hval, hms⟩, hma⟩, hshow⟩, hnf⟩, hsig⟩

/-- Configuration bundle for the generic Commit-and-Prove IHAT scheme. -/
structure IhatConfig (C : IhatCarriers) [DecidableEq C.PK] where
  /-- Sampler for fresh secret per-token nullifier keys `nf_key`. -/
  nfKeyGen : ProbComp C.NfKey
  /-- Deterministic multishow nullifier derivation `Derive(nfKey, ctxRed, showIndex)`. -/
  deriveNf : C.NfKey → C.Context → ℕ → C.Nullifier
  /-- `false` for proof-bearing issuance; `true` for proof-free tagged issuance. -/
  proofFreeIssue : Bool := false
  /-- Optional wire cap on `maxShows` (`none` for unbounded). -/
  maxShowsCap : Option ℕ := none
  /-- Optional wire cap on `anchors.length` (`none` for unbounded). -/
  maxAnchorsCap : Option ℕ := none
  /-- Underlying commit-tag-sign-issue layer. -/
  mint : TagMint C.PK C.SK (IhatComMsg C.NfKey C.Context) C.Com C.Opening
    C.Context C.Target C.Sig
    (IhatIssueStmt C.Context C.Com) (IhatIssueWit C.NfKey C.Opening) C.IssueProof
  /-- Redemption presentation proof system. -/
  redeemSys : PresentationSystem
    (IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier)
    (IhatRedeemWit C.NfKey C.Opening C.Sig) C.RedeemProof
  /-- `mint.issueProof.rel` matches `IhatIssueRel` identically. -/
  issueRel_iff : ∀ stmt wit,
    mint.issueProof.rel stmt wit ↔ IhatIssueRel proofFreeIssue mint.com stmt wit
  /-- `redeemSys.rel` matches `IhatRedeemRel` identically. -/
  redeemRel_iff : ∀ stmt wit,
    redeemSys.rel stmt wit ↔
      IhatRedeemRel maxShowsCap maxAnchorsCap deriveNf mint.com mint.tag mint.sig stmt wit

/-- Uncurried PRF view of `cfg.deriveNf` on `IhatDeriveArg C.Context`. -/
@[expose] def IhatConfig.deriveEval {C : IhatCarriers} [DecidableEq C.PK]
    (cfg : IhatConfig C) (k : C.NfKey) (arg : IhatDeriveArg C.Context) : C.Nullifier :=
  cfg.deriveNf k arg.ctxRed arg.showIndex

/-- Whether `params` obeys both optional wire caps of `cfg`. -/
@[expose] def IhatConfig.withinCaps {C : IhatCarriers} [DecidableEq C.PK]
    (cfg : IhatConfig C) (params : IHAT.RedeemParams (ihatTypes C)) : Bool :=
  withinCap cfg.maxShowsCap params.maxShows &&
    withinCap cfg.maxAnchorsCap params.anchors.length

/-- Generic Commit-and-Prove IHAT construction directly instantiating
`IHAT.Scheme (ihatTypes C)`. -/
@[expose] def commitProveIHAT {C : IhatCarriers} [DecidableEq C.PK]
    (cfg : IhatConfig C) : IHAT.Scheme (ihatTypes C) where
  keyGen := (fun kp => ⟨kp.1, kp.2⟩) <$> cfg.mint.sig.keyGen
  issueReq ctxIss := do
    let nfKey ← cfg.nfKeyGen
    let r ← cfg.mint.com.openSample
    let c := cfg.mint.com.eval ⟨nfKey, ctxIss⟩ r
    let pf ← cfg.mint.issueProof.prove ⟨ctxIss, c⟩ ⟨nfKey, r⟩
    return (⟨nfKey, r, c⟩, ⟨c, pf⟩)
  issueResp sk req ctxIss :=
    if !cfg.mint.issueProof.verify ⟨ctxIss, req.c⟩ req.proof then pure none
    else some <$> cfg.mint.sig.sign sk (cfg.mint.tag req.c ctxIss)
  finalizeIssue pend pk ctxIss resp :=
    if cfg.mint.sig.verify pk (cfg.mint.tag pend.c ctxIss) resp then
      some ⟨pend.nfKey, pend.r, resp⟩
    else none
  redeemReq tok params showIndex :=
    if !(IHAT.validAnchorSet params.anchors && cfg.withinCaps params &&
        decide (showIndex < params.maxShows)) then
      pure none
    else
      let c := cfg.mint.com.eval ⟨tok.nfKey, params.ctxIss⟩ tok.r
      let tgt := cfg.mint.tag c params.ctxIss
      match findLastMatchIdx? (fun pk => cfg.mint.sig.verify pk tgt tok.sig) params.anchors with
      | none => pure none
      | some idx => do
        let nf := cfg.deriveNf tok.nfKey params.ctxRed showIndex
        let stmt := IhatRedeemStmt.ofParams params nf
        let wit : IhatRedeemWit C.NfKey C.Opening C.Sig :=
          ⟨idx, tok.nfKey, tok.r, showIndex, tok.sig⟩
        let pf ← cfg.redeemSys.prove stmt wit
        return some ⟨nf, pf⟩
  verifyRedeem params req :=
    if IHAT.validAnchorSet params.anchors && cfg.withinCaps params &&
        decide (1 ≤ params.maxShows) &&
        cfg.redeemSys.verify (IhatRedeemStmt.ofParams params req.nf) req.proof then
      some req.nf
    else none

/-! ### Modular correctness and nullifier determinism -/

section Correctness

variable {C : IhatCarriers} [DecidableEq C.PK]

/-- Issuance-phase correctness of `commitProveIHAT`. -/
theorem commitProveIHAT_issueCorrect (cfg : IhatConfig C)
    (hSig : cfg.mint.sig.Correct) (hIss : cfg.mint.issueProof.Complete) :
    (commitProveIHAT cfg).IssueCorrect where
  issueResp_isSome := by
    intro kp ctxIss pending req resp? _ hreq hresp
    dsimp only [commitProveIHAT] at hreq hresp
    supp_cases hreq with ⟨nfKey, _, r, _, pf, hpf, rfl, rfl⟩
    have hrel :
        cfg.mint.issueProof.rel ⟨ctxIss, cfg.mint.com.eval ⟨nfKey, ctxIss⟩ r⟩ ⟨nfKey, r⟩ :=
      (cfg.issueRel_iff _ _).mpr (by
        cases cfg.proofFreeIssue <;> simp only [IhatIssueRel, ↓reduceIte, Bool.false_eq_true])
    have hver := hIss _ _ hrel pf hpf
    simp only [hver, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hresp
    supp_cases hresp with ⟨σ, _, rfl⟩
    exact ⟨σ, rfl⟩
  finalizeIssue_isSome := by
    intro kp ctxIss pending req resp hkey hreq hresp
    dsimp only [commitProveIHAT] at hkey hreq hresp ⊢
    supp_cases hkey with ⟨kpair, hkpair, rfl⟩
    supp_cases hreq with ⟨nfKey, _, r, _, pf, _, rfl, rfl⟩
    cases hv : cfg.mint.issueProof.verify ⟨ctxIss, cfg.mint.com.eval ⟨nfKey, ctxIss⟩ r⟩ pf with
    | false =>
      simp only [hv, Bool.not_false, ↓reduceIte] at hresp
      supp_cases hresp
    | true =>
      simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hresp
      supp_cases hresp with ⟨σ, hσ, heq⟩
      cases Option.some.inj heq
      have hsig := hSig kpair hkpair
        (cfg.mint.tag (cfg.mint.com.eval ⟨nfKey, ctxIss⟩ r) ctxIss) resp hσ
      simp only [hsig, ↓reduceIte]
      exact ⟨⟨nfKey, r, resp⟩, rfl⟩

/-- Bounded-wire redemption correctness for concrete capped instantiations. -/
theorem commitProveIHAT_redeemCorrect_withinCaps (cfg : IhatConfig C)
    (hRed : cfg.redeemSys.Complete)
    {kp : IHAT.KeyPair C.PK C.SK} {ctxIss : C.Context}
    {tok : IhatToken C.NfKey C.Opening C.Sig}
    {params : IHAT.RedeemParams (ihatTypes C)} {showIndex : ℕ}
    (hiss : (commitProveIHAT cfg).HonestIssue kp ctxIss tok)
    (hval : params.Valid kp.pk ctxIss showIndex)
    (hcaps : cfg.withinCaps params = true) :
    (∀ rreq? ∈ (ProbComp.eval ((commitProveIHAT cfg).redeemReq tok params showIndex)).support,
      ∃ rreq, rreq? = some rreq ∧
        (commitProveIHAT cfg).verifyRedeem params rreq =
          some (cfg.deriveNf tok.nfKey params.ctxRed showIndex)) := by
  rcases hiss with ⟨_, hreq, _, hfin⟩
  dsimp only [commitProveIHAT] at hreq hfin
  supp_cases hreq with ⟨nfKey, _, r, _, _, _, rfl, rfl⟩
  split at hfin
  · rename_i hsig
    cases Option.some.inj hfin
    intro rreq? hrreq
    have hguard : (IHAT.validAnchorSet params.anchors && cfg.withinCaps params &&
        decide (showIndex < params.maxShows)) = true := by
      simp only [hval.validAnchors, hcaps, hval.showIndex_lt, decide_true, Bool.and_self]
    have hsig' := hval.ctxIss_eq ▸ hsig
    dsimp only at hsig'
    obtain ⟨idx, hidx⟩ := findLastMatchIdx?_isSome_of_mem
      (p := fun pk => cfg.mint.sig.verify pk
        (cfg.mint.tag (cfg.mint.com.eval ⟨nfKey, params.ctxIss⟩ r) params.ctxIss) _)
      hval.issuer_mem hsig'
    obtain ⟨hi, hsigIdx⟩ := findLastMatchIdx?_some hidx
    dsimp only [commitProveIHAT] at hrreq ⊢
    simp only [hguard, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hidx] at hrreq
    supp_cases hrreq with ⟨pf, hpf, rfl⟩
    have hcaps' := Bool.and_eq_true _ _ |>.mp hcaps
    have hrel := (cfg.redeemRel_iff
        (IhatRedeemStmt.ofParams params (cfg.deriveNf nfKey params.ctxRed showIndex))
        ⟨idx, nfKey, r, showIndex, _⟩).mpr
      ⟨hval.validAnchors, hcaps'.1, hcaps'.2, hi, hval.showIndex_lt, rfl, hsigIdx⟩
    have hpfVer := hRed _ _ hrel pf hpf
    have hge1 : 1 ≤ params.maxShows := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _)
      hval.showIndex_lt)
    refine ⟨⟨cfg.deriveNf nfKey params.ctxRed showIndex, pf⟩, rfl, ?_⟩
    simp only [hval.validAnchors, hcaps, hge1, decide_true, hpfVer, Bool.and_self, ↓reduceIte]
  · exact nomatch hfin

/-- Unbounded `IHAT.Scheme.RedeemCorrect` when both wire caps are `none`. -/
theorem commitProveIHAT_redeemCorrect (cfg : IhatConfig C)
    (hShows : cfg.maxShowsCap = none) (hAnchors : cfg.maxAnchorsCap = none)
    (hRed : cfg.redeemSys.Complete) :
    (commitProveIHAT cfg).RedeemCorrect where
  redeemReq_isSome := by
    intro kp ctxIss tok params showIndex rreq? hiss hval hrreq
    have hcaps : cfg.withinCaps params = true := by
      simp only [IhatConfig.withinCaps, withinCap, hShows, hAnchors, Bool.and_self]
    obtain ⟨rreq, hreq, _⟩ :=
      commitProveIHAT_redeemCorrect_withinCaps cfg hRed hiss hval hcaps rreq? hrreq
    exact ⟨rreq, hreq⟩
  verifyRedeem_isSome := by
    intro kp ctxIss tok params showIndex rreq hiss hval hrreq
    have hcaps : cfg.withinCaps params = true := by
      simp only [IhatConfig.withinCaps, withinCap, hShows, hAnchors, Bool.and_self]
    obtain ⟨rreq', hreq, hver⟩ :=
      commitProveIHAT_redeemCorrect_withinCaps cfg hRed hiss hval hcaps (some rreq) hrreq
    cases Option.some.inj hreq
    exact ⟨cfg.deriveNf tok.nfKey params.ctxRed showIndex, hver⟩

/-- Full unbounded `IHAT.Scheme.Correct` when both wire caps are `none`. -/
theorem commitProveIHAT_correct (cfg : IhatConfig C)
    (hShows : cfg.maxShowsCap = none) (hAnchors : cfg.maxAnchorsCap = none)
    (hSig : cfg.mint.sig.Correct) (hIss : cfg.mint.issueProof.Complete)
    (hRed : cfg.redeemSys.Complete) :
    (commitProveIHAT cfg).Correct :=
  { toIssueCorrect := commitProveIHAT_issueCorrect cfg hSig hIss
    toRedeemCorrect := commitProveIHAT_redeemCorrect cfg hShows hAnchors hRed }

private lemma commitProveIHAT_redeem_nf_eq (cfg : IhatConfig C)
    {tok : IhatToken C.NfKey C.Opening C.Sig} {params : IHAT.RedeemParams (ihatTypes C)}
    {showIndex : ℕ} {rreq : IhatRedeemRequest C.Nullifier C.RedeemProof} {nf : C.Nullifier}
    (hrreq :
      some rreq ∈ (ProbComp.eval ((commitProveIHAT cfg).redeemReq tok params showIndex)).support)
    (hver : (commitProveIHAT cfg).verifyRedeem params rreq = some nf) :
    nf = cfg.deriveNf tok.nfKey params.ctxRed showIndex := by
  dsimp only [commitProveIHAT] at hrreq hver
  split at hver
  · cases Option.some.inj hver
    split at hrreq
    · supp_cases hrreq
    · split at hrreq
      · supp_cases hrreq
      · supp_cases hrreq with ⟨pf, _, heq⟩
        cases Option.some.inj heq
        rfl
  · exact nomatch hver

/-- Nullifier determinism holds unconditionally (with or without wire caps, and without needing
`sig.Correct` or `redeemSys.Complete`). -/
theorem commitProveIHAT_nullifierDeterministic (cfg : IhatConfig C) :
    (commitProveIHAT cfg).NullifierDeterministic := by
  intro tok p₁ p₂ showIndex rreq₁ rreq₂ nf₁ nf₂ _ hctxRed h1 h2 hv1 hv2
  rw [commitProveIHAT_redeem_nf_eq cfg h1 hv1, commitProveIHAT_redeem_nf_eq cfg h2 hv2, hctxRed]

end Correctness

/-! ### Combined Secret-Opening ZK interface for IHAT -/

section CombinedZK

variable {C : IhatCarriers} [DecidableEq C.PK]

/-- Combined issuance-or-redemption statement type for IHAT `SecretOpeningZK`. -/
abbrev IhatZKStmt (C : IhatCarriers) : Type :=
  IhatIssueStmt C.Context C.Com ⊕ IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier

/-- Combined issuance-or-redemption witness type for IHAT `SecretOpeningZK`. -/
abbrev IhatZKWit (C : IhatCarriers) : Type :=
  IhatIssueWit C.NfKey C.Opening ⊕ IhatRedeemWit C.NfKey C.Opening C.Sig

/-- Combined issuance-or-redemption proof type for IHAT `SecretOpeningZK`. -/
abbrev IhatZKProof (C : IhatCarriers) : Type := C.IssueProof ⊕ C.RedeemProof

/-- Non-opening auxiliary witness supplied on an IHAT redemption `.prove` call. -/
structure IhatRedeemAux (C : IhatCarriers) where
  /-- Selected Anchor index in `stmt.anchors`. -/
  anchorIdx : ℕ
  /-- Multishow index `show_index`. -/
  showIndex : ℕ
  /-- Anchor signature `sig`. -/
  sig : C.Sig

/-- Auxiliary witness for `ihatMkWit`: `Unit` for issuance, `IhatRedeemAux` for redemption. -/
abbrev IhatZKAux (C : IhatCarriers) : Type := Unit ⊕ IhatRedeemAux C

/-- Combined issuance + redemption `PresentationSystem`. Each token's single handle `[cid]` is
reused across its `IssueProof` and arbitrarily many `RedeemProof`s (capturing multishow opening
reuse). -/
@[expose] def ihatCombinedSys (cfg : IhatConfig C) :
    PresentationSystem (IhatZKStmt C) (IhatZKWit C) (IhatZKProof C) :=
  cfg.mint.issueProof.sum cfg.redeemSys

/-- Witness assembler for IHAT `SecretOpeningZK` (always takes a 1-element handle list `[cid]`). -/
@[expose] def ihatMkWit :
    List (IhatComMsg C.NfKey C.Context × C.Opening) → IhatZKAux C → Option (IhatZKWit C)
  | [(m, r)], .inl () => some (.inl ⟨m.nfKey, r⟩)
  | [(m, r)], .inr aux => some (.inr ⟨aux.anchorIdx, m.nfKey, r, aux.showIndex, aux.sig⟩)
  | _, _ => none

/-- Oracle reply spec for IHAT `SecretOpeningZK` distinguishers. -/
abbrev IhatZKSpec (C : IhatCarriers) :=
  secretOpeningZKReply (IhatComMsg C.NfKey C.Context) C.Com
    (IhatZKStmt C) (IhatZKAux C) (IhatZKProof C)

/-- Opening-free honest token record shared by `IHAT-ChalBind` and `IHAT-UNLINK` reductions. -/
structure IhatSimToken (C : IhatCarriers) where
  /-- Opaque commitment handle `cid` (reused across `Issue` and every `Redeem`). -/
  cid : ℕ
  /-- Issuing Anchor public key. -/
  pk : C.PK
  /-- Issuance context. -/
  ctxIss : C.Context
  /-- Secret nullifier key (unused once switched to the PRF oracle). -/
  nfKey : C.NfKey
  /-- Public commitment `c` (used by `findLastMatchIdx?` without touching `r` or `nfKey`). -/
  c : C.Com
  /-- Anchor signature `sig`. -/
  sig : C.Sig

end CombinedZK

/-! ### Non-vacuity and boundary witnesses -/

private example :
    let C : IhatCarriers :=
      { PK := Bool
        SK := Bool
        Context := Bool
        Challenge := Unit
        NfKey := Bool
        Nullifier := Bool × ℕ
        Com := IhatComMsg Bool Bool
        Opening := Unit
        Target := IhatComMsg Bool Bool
        Sig := Bool × IhatComMsg Bool Bool
        IssueProof := IhatIssueWit Bool Unit
        RedeemProof := IhatRedeemWit Bool Unit (Bool × IhatComMsg Bool Bool) }
    let mkCfg (msCap maCap : Option ℕ) : IhatConfig C :=
      let com : BlindCom (IhatComMsg Bool Bool) (IhatComMsg Bool Bool) Unit :=
        ⟨pure (), fun m _ => m⟩
      let sig : Signature.Scheme Bool Bool (IhatComMsg Bool Bool) (Bool × IhatComMsg Bool Bool) :=
        ⟨pure (true, true), fun sk t => pure (sk, t), fun pk t s => decide (s = (pk, t))⟩
      { nfKeyGen := pure true
        deriveNf := fun k ctxRed idx => (xor k ctxRed, idx)
        proofFreeIssue := false
        maxShowsCap := msCap
        maxAnchorsCap := maCap
        mint :=
          { com := com
            tag := fun c _ => c
            sig := sig
            issueProof :=
              { rel := fun stmt wit => ⟨wit.nfKey, stmt.ctxIss⟩ = stmt.c
                prove := fun _ wit => pure wit
                verify := fun stmt pf => decide (⟨pf.nfKey, stmt.ctxIss⟩ = stmt.c)
                simProve := fun _ => pure ⟨false, ()⟩ } }
        redeemSys :=
          { rel := IhatRedeemRel msCap maCap (fun k ctxRed idx => (xor k ctxRed, idx))
              com (fun c _ => c) sig
            prove := fun _ wit => pure wit
            verify := fun stmt pf =>
              checkIhatRedeemRel msCap maCap (fun k ctxRed idx => (xor k ctxRed, idx))
                com (fun c _ => c) sig stmt pf
            simProve := fun _ => pure ⟨0, false, (), 0, (false, ⟨false, false⟩)⟩ }
        issueRel_iff := fun _ _ => Iff.rfl
        redeemRel_iff := fun _ _ => Iff.rfl }
    let cfgUnbounded := mkCfg none none
    let cfgCapped := mkCfg (some 2) (some 2)
    let pGood : IHAT.RedeemParams (ihatTypes C) := ⟨[false, true], false, true, (), 2⟩
    let pOverShows : IHAT.RedeemParams (ihatTypes C) := ⟨[false, true], false, true, (), 3⟩
    let pDupAnchors : IHAT.RedeemParams (ihatTypes C) := ⟨[true, true], false, true, (), 2⟩
    findLastMatchIdx? (fun b : Bool => b) [true, false, true, false] = some 2 ∧
    findLastMatchIdx? (fun b : Bool => b) [false, false] = none ∧
    withinCap (some 2) 2 = true ∧ withinCap (some 2) 3 = false ∧
    belowCap (some 2) 1 ∧ ¬ belowCap (some 2) 2 ∧
    cfgCapped.withinCaps pGood = true ∧
    cfgCapped.withinCaps pOverShows = false ∧
    IHAT.validAnchorSet pDupAnchors.anchors = false ∧
    (commitProveIHAT cfgUnbounded).Correct ∧
    (commitProveIHAT cfgCapped).NullifierDeterministic ∧
    (ihatMkWit (C := C) [] (.inl ()) = none) ∧
    (ihatMkWit (C := C) [(⟨true, false⟩, ())] (.inl ()) = some (.inl ⟨true, ()⟩)) := by
  intro C mkCfg cfgUnbounded cfgCapped pGood pOverShows pDupAnchors
  have hSig : cfgUnbounded.mint.sig.Correct := by
    intro kp hkp t σ hσ
    dsimp only [cfgUnbounded, mkCfg] at hkp hσ ⊢
    supp_cases hkp
    supp_cases hσ
    exact decide_eq_true rfl
  have hIss : cfgUnbounded.mint.issueProof.Complete := by
    intro stmt wit hrel pf hpf
    dsimp only [cfgUnbounded, mkCfg] at hrel hpf ⊢
    supp_cases hpf
    exact decide_eq_true hrel
  have hRed : cfgUnbounded.redeemSys.Complete := by
    intro stmt wit hrel pf hpf
    dsimp only [cfgUnbounded, mkCfg] at hrel hpf ⊢
    supp_cases hpf
    exact (checkIhatRedeemRel_eq_true_iff _ _ _ _ _ _ stmt pf).mpr hrel
  refine ⟨rfl, rfl, rfl, rfl, Nat.lt_succ_self 1, Nat.not_lt.mpr (le_refl 2), rfl, rfl, rfl,
    commitProveIHAT_correct cfgUnbounded rfl rfl hSig hIss hRed,
    commitProveIHAT_nullifierDeterministic cfgCapped, rfl, rfl⟩

end Cslib.Crypto.AnonymousToken.MintPresent
