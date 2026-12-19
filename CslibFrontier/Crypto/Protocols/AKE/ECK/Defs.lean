/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.AKE.Session
public import CslibFrontier.Crypto.Computational.DiffieHellman.Decodable
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Extended Canetti–Krawczyk (eCK) authenticated key exchange

Formalizes the Canetti–Krawczyk (`CKFresh`) and extended Canetti–Krawczyk (`ECKFresh`) freshness
predicates on the shared session layer `CslibFrontier.Crypto.Protocols.AKE.Session`, comparison
and separation theorems between `CKFresh`, `BR93Fresh`, and `ECKFresh` (capturing key-compromise
impersonation resistance, ephemeral-key leakage, and dual-static compromise on matching sessions),
an active single-session-pair eCK security game (`eckRealGame`, `eckIdealGame`, `eckAdvantage`,
`ECKSecure`), and a concrete 4-term split Diffie–Hellman protocol (`splitDH`) over any
`DecodablePrimeOrderGroupFamily` with certified DDH reductions `splitDHToDDH`.

Mathematical background context: R. Canetti and H. Krawczyk, *Analysis of Key-Exchange Protocols
and Their Use for Building Secure Channels*, EUROCRYPT 2001; B. LaMacchia, K. Lauter, and
A. Mityagin, *Stronger Security of Authenticated Key Exchange*, ProvSec 2007; compare
[BonehShoup2023], §21.9, pp. 885–888.

## Model scope

* **Freshness layer (`CKFresh`, `ECKFresh`)**: general multi-session predicates over arbitrary
  `Party`, `Msg`, `Key`, `SessionState`, `CompromiseRecord`, and `ArePartners`.
* **Active eCK security game (`eckRealGame`, `eckIdealGame`, `ECKSecure`)**: single-session-pair
  active experiment for two honest identities (Alice `.left` and Bob `.right`) with static keys
  `(pkA, skA)` and `(pkB, skB)`, arbitrary active share injection (`sendRespond`, `sendFinish`),
  long-term `corrupt`, ephemeral-state `ephemeralReveal` (both before and after `test`), and
  single `test` challenge masked by the full eCK freshness predicate `eckFreshBool` across all
  16 combinations of `(corruptA, ephRevealA, corruptB, ephRevealB)`. Restricting to a single
  session pair without cross-session `Reveal` reflects that raw group-element Diffie–Hellman
  combinations without a hash/PRF over the full transcript do not hide static-DH components across
  unrelated revealed sessions; under this model, `splitDH F` achieves concrete and asymptotic
  `ECKSecure` directly from `F.toPrimeOrderGroupFamily.DDH setup` with no random oracle and no
  extra setup computability assumption. Note also that `eckFreshBool`'s `peerMatched` check compares
  only the tested party's received share against the honest peer's outgoing share (more permissive
  than full two-sided transcript matching, so proving `ECKSecure` here yields a stronger security
  guarantee for `splitDH`).

## Main definitions

* `Cslib.Crypto.Protocols.AKE.CKFresh`, `Cslib.Crypto.Protocols.AKE.ECKFresh`: multi-session
  Canetti–Krawczyk and extended-CK freshness predicates.
* `Cslib.Crypto.Protocols.AKE.ECKProtocol`, `Cslib.Crypto.Protocols.AKE.ECKOp`,
  `Cslib.Crypto.Protocols.AKE.ECKState`, `Cslib.Crypto.Protocols.AKE.eckFreshBool`,
  `Cslib.Crypto.Protocols.AKE.eckRealGame`, `Cslib.Crypto.Protocols.AKE.eckIdealGame`,
  `Cslib.Crypto.Protocols.AKE.eckAdvantage`, `Cslib.Crypto.Protocols.AKE.ECKSecure`: active
  single-session-pair eCK security game and definition.
* `Cslib.Crypto.Protocols.AKE.splitDH`: 4-term split static+ephemeral Diffie–Hellman AKE over a
  `DecodablePrimeOrderGroupFamily` (validating incoming shares with `F.isElem`).
* `Cslib.Crypto.Protocols.AKE.splitDHToDDH`: 4-slot DDH distinguisher family parameterized by
  static-corruption pattern `slot : Fin 4`.

## Main results

* `Cslib.Crypto.Protocols.AKE.CKFresh.br93Fresh`,
  `Cslib.Crypto.Protocols.AKE.BR93Fresh.eckFresh`,
  `Cslib.Crypto.Protocols.AKE.CKFresh.eckFresh`: freshness implication hierarchy
  `CKFresh → BR93Fresh → ECKFresh`.
* `Cslib.Crypto.Protocols.AKE.ECKFresh.kci_preserved`,
  `Cslib.Crypto.Protocols.AKE.ECKFresh.ephemeral_reveal_preserved`,
  `Cslib.Crypto.Protocols.AKE.ECKFresh.dual_static_preserved`,
  `Cslib.Crypto.Protocols.AKE.ECKFresh.not_of_unpartnered_peer_corrupt`: KCI, ephemeral-leakage,
  dual-static PFS, and unpartnered-peer-corrupt characterizations.
* `Cslib.Crypto.Protocols.AKE.splitDH_correct`: honest execution key agreement for `splitDH F`.
* `Cslib.Crypto.Protocols.AKE.isPPT_splitDHToDDH`: uniform strict PPT efficiency certificate for
  each slot distinguisher `splitDHToDDH F slot adversary`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 10.5 (Attack Game 10.6, Definition 10.8, pp. 410–411) and
  Section 21.9 (pp. 885–888).
-/

public section

namespace Cslib.Crypto.Protocols.AKE

open Cslib Cslib.Crypto Cslib.Crypto.AKE Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Multi-session CK and eCK freshness predicates -/

/-- Canetti–Krawczyk (CK) freshness of session `s`: `s` has finished, neither `s` nor any
matching partner had its session key or ephemeral state revealed, and neither the owner nor the
intended peer was corrupted. -/
structure CKFresh {Party Msg Key : Type}
    (rec : CompromiseRecord Party) (sessions : List (SessionState Party Msg Key))
    (s : SessionState Party Msg Key) : Prop where
  /-- The session has finished. -/
  finished : s.phase = .finished
  /-- The session's own key has not been revealed. -/
  not_revealed_self : ¬ rec.isRevealed s.handle
  /-- No matching partner's session key has been revealed. -/
  not_revealed_partner : ∀ p ∈ sessions, ArePartners s p → ¬ rec.isRevealed p.handle
  /-- The owning party's long-term key has not been corrupted. -/
  not_corrupted_owner : ¬ rec.isCorrupted s.handle.owner
  /-- The intended peer's long-term key has not been corrupted. -/
  not_corrupted_peer : ¬ rec.isCorrupted s.peer
  /-- The session's own ephemeral secret state has not been revealed. -/
  not_ephemeral_self : ¬ rec.isEphemeralRevealed s.handle
  /-- No matching partner's ephemeral secret state has been revealed. -/
  not_ephemeral_partner : ∀ p ∈ sessions, ArePartners s p → ¬ rec.isEphemeralRevealed p.handle

/-- Extended Canetti–Krawczyk (eCK) freshness of session `s`: `s` has finished, neither `s` nor
any matching partner had its session key revealed, the adversary has not revealed *both* the
owner's long-term key and `s`'s ephemeral state, for every matching partner `p` the adversary has
not revealed *both* the peer's long-term key and `p`'s ephemeral state, and if `s` has no matching
partner in `sessions` then the peer's long-term key has not been corrupted. -/
structure ECKFresh {Party Msg Key : Type}
    (rec : CompromiseRecord Party) (sessions : List (SessionState Party Msg Key))
    (s : SessionState Party Msg Key) : Prop where
  /-- The session has finished. -/
  finished : s.phase = .finished
  /-- The session's own key has not been revealed. -/
  not_revealed_self : ¬ rec.isRevealed s.handle
  /-- No matching partner's session key has been revealed. -/
  not_revealed_partner : ∀ p ∈ sessions, ArePartners s p → ¬ rec.isRevealed p.handle
  /-- Owner long-term secret and session ephemeral state are not both compromised. -/
  not_both_owner : ¬ (rec.isCorrupted s.handle.owner ∧ rec.isEphemeralRevealed s.handle)
  /-- For every matching partner, peer long-term secret and partner ephemeral state are not both
  compromised. -/
  not_both_partner : ∀ p ∈ sessions, ArePartners s p →
    ¬ (rec.isCorrupted s.peer ∧ rec.isEphemeralRevealed p.handle)
  /-- If no matching partner exists, the intended peer's long-term secret is not corrupted. -/
  not_corrupted_peer_if_unpartnered : ¬ HasPartner sessions s → ¬ rec.isCorrupted s.peer

/-- Every CK-fresh session is BR93-fresh. -/
theorem CKFresh.br93Fresh {Party Msg Key : Type}
    {rec : CompromiseRecord Party} {sessions : List (SessionState Party Msg Key)}
    {s : SessionState Party Msg Key} (h : CKFresh rec sessions s) :
    BR93Fresh rec sessions s where
  finished := h.finished
  not_revealed_self := h.not_revealed_self
  not_revealed_partner := h.not_revealed_partner
  not_corrupted_owner := h.not_corrupted_owner
  not_corrupted_peer := h.not_corrupted_peer

/-- Every BR93-fresh session is eCK-fresh (neither long-term key is corrupted, regardless of
ephemeral reveals). -/
theorem BR93Fresh.eckFresh {Party Msg Key : Type}
    {rec : CompromiseRecord Party} {sessions : List (SessionState Party Msg Key)}
    {s : SessionState Party Msg Key} (h : BR93Fresh rec sessions s) :
    ECKFresh rec sessions s where
  finished := h.finished
  not_revealed_self := h.not_revealed_self
  not_revealed_partner := h.not_revealed_partner
  not_both_owner := fun ⟨hc, _⟩ => h.not_corrupted_owner hc
  not_both_partner := fun _ _ _ ⟨hc, _⟩ => h.not_corrupted_peer hc
  not_corrupted_peer_if_unpartnered := fun _ => h.not_corrupted_peer

/-- Every CK-fresh session is eCK-fresh. -/
theorem CKFresh.eckFresh {Party Msg Key : Type}
    {rec : CompromiseRecord Party} {sessions : List (SessionState Party Msg Key)}
    {s : SessionState Party Msg Key} (h : CKFresh rec sessions s) :
    ECKFresh rec sessions s :=
  h.br93Fresh.eckFresh

/-- Every finished session is `CKFresh` under the empty compromise record. -/
theorem CKFresh.of_empty {Party Msg Key : Type}
    {sessions : List (SessionState Party Msg Key)} {s : SessionState Party Msg Key}
    (hfin : s.phase = .finished) :
    CKFresh CompromiseRecord.empty sessions s where
  finished := hfin
  not_revealed_self := by simp
  not_revealed_partner := fun _ _ _ => by simp
  not_corrupted_owner := by simp
  not_corrupted_peer := by simp
  not_ephemeral_self := by simp
  not_ephemeral_partner := fun _ _ _ => by simp

/-- Every finished session is `ECKFresh` under the empty compromise record. -/
theorem ECKFresh.of_empty {Party Msg Key : Type}
    {sessions : List (SessionState Party Msg Key)} {s : SessionState Party Msg Key}
    (hfin : s.phase = .finished) :
    ECKFresh CompromiseRecord.empty sessions s :=
  (BR93Fresh.of_empty hfin).eckFresh

/-- **Key-compromise impersonation (KCI) preservation**: corrupting the owning party (distinct from
`s.peer`) preserves `ECKFresh` whenever `s`'s own ephemeral state was not revealed, while
violating `BR93Fresh` (and hence `CKFresh`). -/
theorem ECKFresh.kci_preserved {Party Msg Key : Type}
    {rec : CompromiseRecord Party} {sessions : List (SessionState Party Msg Key)}
    {s : SessionState Party Msg Key} (h : ECKFresh rec sessions s)
    (hne : s.handle.owner ≠ s.peer) (hneph : ¬ rec.isEphemeralRevealed s.handle) (step : ℕ) :
    ECKFresh (rec.recordCorrupt s.handle.owner step) sessions s ∧
      ¬ BR93Fresh (rec.recordCorrupt s.handle.owner step) sessions s := by
  refine ⟨?_, fun hbr => hbr.not_corrupted_owner (by simp)⟩
  exact
    { finished := h.finished
      not_revealed_self := by simpa using h.not_revealed_self
      not_revealed_partner := fun p hp hpart => by simpa using h.not_revealed_partner p hp hpart
      not_both_owner := fun ⟨_, he⟩ => hneph (by simpa using he)
      not_both_partner := fun p hp hpart ⟨hc, he⟩ => by
        simp only [CompromiseRecord.isCorrupted_recordCorrupt, hne, false_or,
          CompromiseRecord.isEphemeralRevealed_recordCorrupt] at hc he
        exact h.not_both_partner p hp hpart ⟨hc, he⟩
      not_corrupted_peer_if_unpartnered := fun hnp hc => by
        simp only [CompromiseRecord.isCorrupted_recordCorrupt, hne, false_or] at hc
        exact h.not_corrupted_peer_if_unpartnered hnp hc }

/-- **Ephemeral-key leakage preservation**: revealing `s`'s ephemeral state preserves `ECKFresh`
whenever the owner is not corrupted and no matching partner shares `s.handle`, while violating
`CKFresh`. -/
theorem ECKFresh.ephemeral_reveal_preserved {Party Msg Key : Type}
    {rec : CompromiseRecord Party} {sessions : List (SessionState Party Msg Key)}
    {s : SessionState Party Msg Key} (h : ECKFresh rec sessions s)
    (hnc : ¬ rec.isCorrupted s.handle.owner)
    (hdisj : ∀ p ∈ sessions, ArePartners s p → p.handle ≠ s.handle) (step : ℕ) :
    ECKFresh (rec.recordEphemeralReveal s.handle step) sessions s ∧
      ¬ CKFresh (rec.recordEphemeralReveal s.handle step) sessions s := by
  refine ⟨?_, fun hck => hck.not_ephemeral_self (by simp)⟩
  exact
    { finished := h.finished
      not_revealed_self := by simpa using h.not_revealed_self
      not_revealed_partner := fun p hp hpart => by simpa using h.not_revealed_partner p hp hpart
      not_both_owner := fun ⟨hc, _⟩ => hnc (by simpa using hc)
      not_both_partner := fun p hp hpart ⟨hc, he⟩ => by
        simp only [CompromiseRecord.isCorrupted_recordEphemeralReveal,
          CompromiseRecord.isEphemeralRevealed_recordEphemeralReveal] at hc he
        rcases he with heq | he
        · exact hdisj p hp hpart heq.symm
        · exact h.not_both_partner p hp hpart ⟨hc, he⟩
      not_corrupted_peer_if_unpartnered := fun hnp hc =>
        h.not_corrupted_peer_if_unpartnered hnp (by simpa using hc) }

/-- **Dual static compromise (weak PFS) preservation**: when `s` has a matching partner in
`sessions` and neither `s` nor any matching partner had its ephemeral state revealed, corrupting
both `s.handle.owner` and `s.peer` preserves `ECKFresh` while violating `BR93Fresh`. -/
theorem ECKFresh.dual_static_preserved {Party Msg Key : Type}
    {rec : CompromiseRecord Party} {sessions : List (SessionState Party Msg Key)}
    {s : SessionState Party Msg Key} (h : ECKFresh rec sessions s)
    (hpart : HasPartner sessions s)
    (hnephSelf : ¬ rec.isEphemeralRevealed s.handle)
    (hnephPart : ∀ p ∈ sessions, ArePartners s p → ¬ rec.isEphemeralRevealed p.handle)
    (step₁ step₂ : ℕ) :
    let rec' := (rec.recordCorrupt s.handle.owner step₁).recordCorrupt s.peer step₂
    ECKFresh rec' sessions s ∧ ¬ BR93Fresh rec' sessions s := by
  refine ⟨?_, fun hbr => hbr.not_corrupted_peer (by simp)⟩
  exact
    { finished := h.finished
      not_revealed_self := by simpa using h.not_revealed_self
      not_revealed_partner := fun p hp hpt => by simpa using h.not_revealed_partner p hp hpt
      not_both_owner := fun ⟨_, he⟩ => hnephSelf (by simpa using he)
      not_both_partner := fun p hp hpt ⟨_, he⟩ => hnephPart p hp hpt (by simpa using he)
      not_corrupted_peer_if_unpartnered := fun hnp => (hnp hpart).elim }

/-- Corrupting the intended peer of an unpartnered session breaks `ECKFresh`. -/
theorem ECKFresh.not_of_unpartnered_peer_corrupt {Party Msg Key : Type}
    {rec : CompromiseRecord Party} {sessions : List (SessionState Party Msg Key)}
    {s : SessionState Party Msg Key} (hnp : ¬ HasPartner sessions s) (step : ℕ) :
    ¬ ECKFresh (rec.recordCorrupt s.peer step) sessions s :=
  fun h => h.not_corrupted_peer_if_unpartnered hnp (by simp)

/-! ### Active single-session-pair eCK security game -/

/-- Two-message static+ephemeral AKE protocol parameterized by public parameters `Desc`. -/
structure ECKProtocol (Desc : Type) where
  /-- Generate a party's long-term static key pair `(pk, sk)`. -/
  staticKeyGen : ℕ → Desc → ProbComp (List Bool × List Bool)
  /-- Initiator flow 1: given `(n, d, pkA, pkB)`, output `(ephA, shareA)`. -/
  init : ℕ → Desc → List Bool → List Bool → ProbComp (List Bool × List Bool)
  /-- Responder flow 2: given `(n, d, pkA, pkB, skB, inShareA)`, output
  `(ephB, shareB, keyB, accepted)`. -/
  respond : ℕ → Desc → List Bool → List Bool → List Bool → List Bool →
    ProbComp (List Bool × List Bool × List Bool × Bool)
  /-- Initiator completion: given `(n, d, pkA, pkB, skA, ephA, inShareB)`, output
  `(keyA, accepted)`. -/
  finish : ℕ → Desc → List Bool → List Bool → List Bool → List Bool → List Bool →
    ProbComp (List Bool × Bool)
  /-- Ideal uniform session-key distribution for parameters `d`. -/
  idealKey : Desc → PMF (List Bool)

/-- Public parameters `(d, pkA, pkB)` returned by `ECKOp.getParams`. -/
structure ECKPublic (F : PrimeOrderGroupFamily) where
  /-- Group parameters `d`. -/
  groupParameters : F.Desc
  /-- Alice's static public key. -/
  pkAlice : List Bool
  /-- Bob's static public key. -/
  pkBob : List Bool

/-- Framing encoding of `ECKPublic F`. -/
enc_structure encECKPublic (F : PrimeOrderGroupFamily) : ECKPublic F where
  groupParameters : F.encDesc, pkAlice : encBits, pkBob : encBits

/-- Responder reply `(shareB, accepted)` returned by `ECKOp.sendRespond`. -/
@[ext]
structure ECKRespondReply where
  /-- Outgoing responder share word (`[]` on rejection). -/
  share : List Bool
  /-- Whether Bob accepted and derived a session key. -/
  accepted : Bool
  deriving DecidableEq, Repr

/-- Framing encoding and total decoder for `ECKRespondReply`. -/
dec_structure encECKRespondReply decECKRespondReply : ECKRespondReply where
  share : Decoder.bits, accepted : Decoder.bool

/-- Oracle operations exposed in the active single-session-pair eCK experiment. -/
inductive ECKOp where
  /-- Retrieve the encoded public parameters `(d, pkA, pkB)`. -/
  | getParams
  /-- Activate Alice's initiator session (at most once) and obtain `shareA`. -/
  | sendInit
  /-- Deliver an arbitrary `inShareA` to Bob's responder session (at most once) and obtain
  `(shareB, accepted)`. -/
  | sendRespond
  /-- Deliver an arbitrary `inShareB` to Alice's initiator session (once initialized, at most
  once) and obtain `accepted`. -/
  | sendFinish
  /-- Corrupt Alice (`.left`) or Bob (`.right`) and obtain their long-term static secret key. -/
  | corrupt
  /-- Reveal the ephemeral secret state of Alice (`.left`) or Bob (`.right`) once activated. -/
  | ephemeralReveal
  /-- Issue the single challenge `Test` query against Alice (`.left`) or Bob (`.right`). -/
  | test
  deriving DecidableEq, Repr

instance : FinEnum ECKOp :=
  FinEnum.ofList [.getParams, .sendInit, .sendRespond, .sendFinish, .corrupt, .ephemeralReveal,
    .test] (by rintro (_ | _ | _ | _ | _ | _ | _) <;> decide)

/-- Active eCK adversary taking unary security parameter `n` and empty auxiliary input `[]`. -/
abbrev ECKAdversary : Type := ℕ → List Bool → FunctionOracleComp ECKOp Bool

/-- Challenger state for the active single-session-pair eCK experiment. -/
@[ext]
structure ECKState where
  /-- Whether Alice's session has been initialized (`sendInit`). -/
  aliceInit : Bool := false
  /-- Whether Alice's session has accepted (`sendFinish`). -/
  aliceFinished : Bool := false
  /-- Alice's ephemeral secret state word. -/
  aliceEph : List Bool := []
  /-- Alice's outgoing public share word. -/
  aliceShare : List Bool := []
  /-- Incoming peer share delivered to Alice in `sendFinish`. -/
  alicePeerShare : List Bool := []
  /-- Alice's derived session key word. -/
  aliceKey : List Bool := []
  /-- Whether Bob's session has accepted (`sendRespond`). -/
  bobResponded : Bool := false
  /-- Bob's ephemeral secret state word. -/
  bobEph : List Bool := []
  /-- Incoming peer share delivered to Bob in `sendRespond`. -/
  bobPeerShare : List Bool := []
  /-- Bob's outgoing public share word. -/
  bobShare : List Bool := []
  /-- Bob's derived session key word. -/
  bobKey : List Bool := []
  /-- Whether Alice's static secret key has been corrupted. -/
  corruptA : Bool := false
  /-- Whether Bob's static secret key has been corrupted. -/
  corruptB : Bool := false
  /-- Whether Alice's ephemeral secret state has been revealed. -/
  ephRevealA : Bool := false
  /-- Whether Bob's ephemeral secret state has been revealed. -/
  ephRevealB : Bool := false
  /-- Whether a `Test` challenge has succeeded. -/
  tested : Bool := false
  /-- Role of the challenged session. -/
  testRole : Role := .left
  deriving DecidableEq, Repr

/-- Framing encoding of `ECKState`. -/
enc_structure encECKState : ECKState where
  aliceInit : encBool, aliceFinished : encBool, aliceEph : encBits, aliceShare : encBits,
  alicePeerShare : encBits, aliceKey : encBits, bobResponded : encBool, bobEph : encBits,
  bobPeerShare : encBits, bobShare : encBits, bobKey : encBits, corruptA : encBool,
  corruptB : encBool, ephRevealA : encBool, ephRevealB : encBool, tested : encBool,
  testRole : encRole

/-- Exact eCK freshness predicate on `ECKState`: checks that the tested session finished, its
owner did not suffer both static and ephemeral compromise, and its peer either matches the honest
peer's outgoing share without suffering both static and ephemeral compromise, or else was not
statically corrupted. -/
@[expose] def eckFreshBool (s : ECKState) : Bool :=
  if s.testRole == .left then
    let peerMatched := s.bobResponded && s.alicePeerShare == s.bobShare
    s.aliceFinished && !(s.corruptA && s.ephRevealA) &&
      if peerMatched then !(s.corruptB && s.ephRevealB) else !s.corruptB
  else
    let peerMatched := s.aliceInit && s.bobPeerShare == s.aliceShare
    s.bobResponded && !(s.corruptB && s.ephRevealB) &&
      if peerMatched then !(s.corruptA && s.ephRevealA) else !s.corruptA

/-- Disjoint 4-slot partition of static-corruption outcomes `(corruptA, corruptB)`. -/
@[expose] def eckSlot (s : ECKState) : Fin 4 :=
  if !s.corruptA && !s.corruptB then 0
  else if s.corruptA && !s.corruptB then 1
  else if !s.corruptA && s.corruptB then 2
  else 3

/-- Stateful challenger for the active single-session-pair eCK experiment (`ideal = false` returns
the real derived key on `test`; `ideal = true` returns an independent sample from `P.idealKey d`).
-/
@[expose] noncomputable def eckChallenger (F : PrimeOrderGroupFamily) (P : ECKProtocol F.Desc)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (ideal : Bool) :
    ECKOp × List Bool → StateT ECKState PMF (List Bool) :=
  fun (op, req) s =>
    match op with
    | .getParams => PMF.pure (encECKPublic F ⟨d, pkA, pkB⟩, s)
    | .sendInit =>
      if s.aliceInit then PMF.pure ([], s)
      else
        (ProbComp.eval (P.init n d pkA pkB)).map fun (ephA, shareA) =>
          (shareA, { s with aliceInit := true, aliceEph := ephA, aliceShare := shareA })
    | .sendRespond =>
      if s.bobResponded then PMF.pure (encECKRespondReply ⟨[], false⟩, s)
      else
        (ProbComp.eval (P.respond n d pkA pkB skB req)).map fun (ephB, shareB, keyB, ok) =>
          if ok then
            (encECKRespondReply ⟨shareB, true⟩,
              { s with
                bobResponded := true
                bobEph := ephB
                bobPeerShare := req
                bobShare := shareB
                bobKey := keyB })
          else (encECKRespondReply ⟨[], false⟩, s)
    | .sendFinish =>
      if !s.aliceInit || s.aliceFinished then PMF.pure (encBool false, s)
      else
        (ProbComp.eval (P.finish n d pkA pkB skA s.aliceEph req)).map fun (keyA, ok) =>
          if ok then
            (encBool true,
              { s with aliceFinished := true, alicePeerShare := req, aliceKey := keyA })
          else (encBool false, s)
    | .corrupt =>
      match decRole.decode req with
      | .left => PMF.pure (skA, { s with corruptA := true })
      | .right => PMF.pure (skB, { s with corruptB := true })
    | .ephemeralReveal =>
      match decRole.decode req with
      | .left =>
        if s.aliceInit then PMF.pure (s.aliceEph, { s with ephRevealA := true })
        else PMF.pure ([], s)
      | .right =>
        if s.bobResponded then PMF.pure (s.bobEph, { s with ephRevealB := true })
        else PMF.pure ([], s)
    | .test =>
      if s.tested then PMF.pure ([], s)
      else
        match decRole.decode req with
        | .left =>
          if s.aliceFinished then
            let s' := { s with tested := true, testRole := .left }
            if ideal then (P.idealKey d).map fun k => (encSilentOption encBits (some k), s')
            else PMF.pure (encSilentOption encBits (some s.aliceKey), s')
          else PMF.pure ([], s)
        | .right =>
          if s.bobResponded then
            let s' := { s with tested := true, testRole := .right }
            if ideal then (P.idealKey d).map fun k => (encSilentOption encBits (some k), s')
            else PMF.pure (encSilentOption encBits (some s.bobKey), s')
          else PMF.pure ([], s)

/-- Shared real/ideal eCK experiment outputting `b && s.tested && eckFreshBool s`. -/
@[expose] noncomputable def eckGame (F : PrimeOrderGroupFamily) (P : ECKProtocol F.Desc)
    (setup : ℕ → PMF F.Desc) (ideal : Bool) (adversary : ECKAdversary) (n : ℕ) : Game :=
  (setup n).bind fun d =>
    (ProbComp.eval (P.staticKeyGen n d)).bind fun (pkA, skA) =>
      (ProbComp.eval (P.staticKeyGen n d)).bind fun (pkB, skB) =>
        (ProbOracleComp.runWith (eckChallenger F P n d pkA skA pkB skB ideal)
          (adversary n []) {}).map fun out => out.1 && out.2.tested && eckFreshBool out.2

/-- Real eCK game (`ideal = false`). -/
@[expose] noncomputable def eckRealGame (F : PrimeOrderGroupFamily) (P : ECKProtocol F.Desc)
    (setup : ℕ → PMF F.Desc) (adversary : ECKAdversary) (n : ℕ) : Game :=
  eckGame F P setup false adversary n

/-- Ideal eCK game (`ideal = true`). -/
@[expose] noncomputable def eckIdealGame (F : PrimeOrderGroupFamily) (P : ECKProtocol F.Desc)
    (setup : ℕ → PMF F.Desc) (adversary : ECKAdversary) (n : ℕ) : Game :=
  eckGame F P setup true adversary n

/-- Concrete eCK distinguishing advantage in `ℝ≥0`. -/
@[expose] noncomputable def eckAdvantage (F : PrimeOrderGroupFamily) (P : ECKProtocol F.Desc)
    (setup : ℕ → PMF F.Desc) (adversary : ECKAdversary) (n : ℕ) : ℝ≥0 :=
  Game.advantage (eckRealGame F P setup adversary n) (eckIdealGame F P setup adversary n)

/-- Asymptotic active eCK security: every oracle-PPT adversary has negligible distinguishing
advantage between `eckRealGame` and `eckIdealGame`. -/
@[expose] def ECKSecure (F : PrimeOrderGroupFamily) (P : ECKProtocol F.Desc)
    (setup : ℕ → PMF F.Desc) : Prop :=
  Game.Indistinguishable (eckRealGame F P setup) (eckIdealGame F P setup)
    (IsOraclePPT encBool)

/-! ### Split static+ephemeral Diffie–Hellman protocol (`splitDH`) -/

/-- Pair of encoded group elements used for static public keys and ephemeral public shares in
`splitDH`. -/
@[ext]
structure ECKSharePair where
  /-- First group element encoding. -/
  fst : List Bool
  /-- Second group element encoding. -/
  snd : List Bool
  deriving DecidableEq, Repr

/-- Framing encoding and total decoder for `ECKSharePair`. -/
dec_structure encECKSharePair decECKSharePair : ECKSharePair where
  fst : Decoder.bits, snd : Decoder.bits

/-- Pair of binary exponents used for static secret keys and ephemeral secret states in
`splitDH`. -/
@[ext]
structure ECKExpPair where
  /-- First secret exponent. -/
  exp1 : ℕ
  /-- Second secret exponent. -/
  exp2 : ℕ
  deriving DecidableEq, Repr

/-- Framing encoding and total decoder for `ECKExpPair`. -/
dec_structure encECKExpPair decECKExpPair : ECKExpPair where
  exp1 : Decoder.nat, exp2 : Decoder.nat

/-- Combine four group-element words `(t₁ + t₂) + (t₃ + t₄)` using `F.add`. -/
@[expose] def combineFour (F : PrimeOrderGroupFamily) (d : F.Desc)
    (t₁ t₂ t₃ t₄ : List Bool) : List Bool :=
  F.add (d, F.add (d, t₁, t₂), F.add (d, t₃, t₄))

/-- **Split static+ephemeral Diffie–Hellman (`splitDH`)**: each party holds two static exponents
`(a₁, a₂)` / `(b₁, b₂)` and two ephemeral exponents `(x₁, x₂)` / `(y₁, y₂)`, validates incoming
peer shares with `F.isElem`, and derives the 4-term shared group element
`a₁•B₁ + x₁•B₂ + a₂•Y₁ + x₂•Y₂ = b₁•A₁ + b₂•X₁ + y₁•A₂ + y₂•X₂`. -/
@[expose] noncomputable def splitDH (F : DecodablePrimeOrderGroupFamily) : ECKProtocol F.Desc where
  staticKeyGen n d := do
    let e1 ← F.toPrimeOrderGroupFamily.sampleExp n d
    let e2 ← F.toPrimeOrderGroupFamily.sampleExp n d
    let g := F.encode d (F.generator d)
    pure (encECKSharePair ⟨F.smul (d, e1, g), F.smul (d, e2, g)⟩, encECKExpPair ⟨e1, e2⟩)
  init n d _ _ := do
    let e1 ← F.toPrimeOrderGroupFamily.sampleExp n d
    let e2 ← F.toPrimeOrderGroupFamily.sampleExp n d
    let g := F.encode d (F.generator d)
    pure (encECKExpPair ⟨e1, e2⟩, encECKSharePair ⟨F.smul (d, e1, g), F.smul (d, e2, g)⟩)
  respond n d pkA _ skB inShareA := do
    let shA := decECKSharePair.decode inShareA
    if encECKSharePair shA == inShareA && F.isElem (d, shA.fst) && F.isElem (d, shA.snd) then
      let pkAp := decECKSharePair.decode pkA
      let skBp := decECKExpPair.decode skB
      let y1 ← F.toPrimeOrderGroupFamily.sampleExp n d
      let y2 ← F.toPrimeOrderGroupFamily.sampleExp n d
      let g := F.encode d (F.generator d)
      let shareB := encECKSharePair ⟨F.smul (d, y1, g), F.smul (d, y2, g)⟩
      let keyB := combineFour F.toPrimeOrderGroupFamily d
        (F.smul (d, skBp.exp1, pkAp.fst)) (F.smul (d, skBp.exp2, shA.fst))
        (F.smul (d, y1, pkAp.snd)) (F.smul (d, y2, shA.snd))
      pure (encECKExpPair ⟨y1, y2⟩, shareB, keyB, true)
    else
      pure ([], [], [], false)
  finish _ d _ pkB skA ephA inShareB := do
    let shB := decECKSharePair.decode inShareB
    if encECKSharePair shB == inShareB && F.isElem (d, shB.fst) && F.isElem (d, shB.snd) then
      let pkBp := decECKSharePair.decode pkB
      let skAp := decECKExpPair.decode skA
      let ephAp := decECKExpPair.decode ephA
      let keyA := combineFour F.toPrimeOrderGroupFamily d
        (F.smul (d, skAp.exp1, pkBp.fst)) (F.smul (d, ephAp.exp1, pkBp.snd))
        (F.smul (d, skAp.exp2, shB.fst)) (F.smul (d, ephAp.exp2, shB.snd))
      pure (keyA, true)
    else
      pure ([], false)
  idealKey d :=
    (PMF.uniformOfFintype (ZMod (F.order d))).map fun γ => F.encode d (γ • F.generator d)

/-- **Correctness of `splitDH`**: on any honest execution with static key pairs `(pkA, skA)`,
`(pkB, skB)` and honestly exchanged shares, both parties accept and derive the identical group
element key. -/
theorem splitDH_correct (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {pkA skA pkB skB ephA shareA ephB shareB keyB keyA : List Bool} {okB okA : Bool}
    (hKA : (pkA, skA) ∈ (ProbComp.eval ((splitDH F).staticKeyGen n d)).support)
    (hKB : (pkB, skB) ∈ (ProbComp.eval ((splitDH F).staticKeyGen n d)).support)
    (hI : (ephA, shareA) ∈ (ProbComp.eval ((splitDH F).init n d pkA pkB)).support)
    (hR : (ephB, shareB, keyB, okB) ∈
      (ProbComp.eval ((splitDH F).respond n d pkA pkB skB shareA)).support)
    (hF : (keyA, okA) ∈
      (ProbComp.eval ((splitDH F).finish n d pkA pkB skA ephA shareB)).support) :
    okB = true ∧ okA = true ∧ keyA = keyB := by
  simp only [splitDH, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff, Prod.mk.injEq] at hKA hKB hI
  rcases hKA with ⟨a1, _, a2, _, rfl, rfl⟩
  rcases hKB with ⟨b1, _, b2, _, rfl, rfl⟩
  rcases hI with ⟨x1, _, x2, _, rfl, rfl⟩
  simp only [splitDH, decECKSharePair.decode_enc, decECKExpPair.decode_enc,
    F.smul_encode, F.isElem_encode, beq_self_eq_true, Bool.true_and, ↓reduceIte,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff, Prod.mk.injEq] at hR
  rcases hR with ⟨y1, _, y2, _, rfl, rfl, rfl, rfl⟩
  simp only [splitDH, decECKSharePair.decode_enc, decECKExpPair.decode_enc,
    F.smul_encode, F.isElem_encode, beq_self_eq_true, Bool.true_and, ↓reduceIte,
    ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hF
  rcases hF with ⟨rfl, rfl⟩
  refine ⟨rfl, rfl, ?_⟩
  simp only [combineFour, F.add_encode, smul_smul, mul_comm]

/-! ### Deterministic 4-slot DDH reduction (`splitDHToDDH`) -/

/-- Pre-sampled context for the 4-slot DDH reduction against `splitDH F`: holds the DDH challenge
words `(uWord, vWord, wWord)`, the 6 honestly sampled non-embedded exponents, and the derived
public keys and shares. -/
structure ECKSimCtx (F : PrimeOrderGroupFamily) where
  /-- Unary security parameter `n`. -/
  n : ℕ
  /-- Public group parameters `d`. -/
  d : F.Desc
  /-- Which static-corruption slot `0..3` is embedded. -/
  slot : Fin 4
  /-- Encoded DDH challenge element `u`. -/
  uWord : List Bool
  /-- Encoded DDH challenge element `v`. -/
  vWord : List Bool
  /-- Encoded DDH challenge element `w`. -/
  wWord : List Bool
  /-- First honest exponent parameter (role depends on `slot`). -/
  e0 : ℕ
  /-- Second honest exponent parameter. -/
  e1 : ℕ
  /-- Third honest exponent parameter. -/
  e2 : ℕ
  /-- Fourth honest exponent parameter. -/
  e3 : ℕ
  /-- Fifth honest exponent parameter. -/
  e4 : ℕ
  /-- Sixth honest exponent parameter. -/
  e5 : ℕ

private enc_structure encECKSimCtx (F : PrimeOrderGroupFamily) : ECKSimCtx F where
  n : encUnary, d : F.encDesc, slot : (encFinEnum (Fin 4)), uWord : encBits, vWord : encBits,
  wWord : encBits, e0 : encNat, e1 : encNat, e2 : encNat, e3 : encNat, e4 : encNat, e5 : encNat

/-- State carried by `eckSimHandler`: base `ECKState` plus an `aborted` flag. -/
@[ext]
structure ECKSimState where
  /-- Underlying eCK challenger state. -/
  st : ECKState := {}
  /-- Whether the simulator encountered an off-slot compromise or non-matching challenge. -/
  aborted : Bool := false
  deriving DecidableEq, Repr

private enc_structure encECKSimState : ECKSimState where
  st : encECKState, aborted : encBool

/-- Derived static/ephemeral public words for a given `ECKSimCtx F` (assigning the 6 honest
exponents `(e0..e5)` to the 6 non-embedded positions of `(a₁, a₂, b₁, b₂, x₁, x₂, y₁, y₂)`). -/
@[expose] def eckCtxPkA (F : PrimeOrderGroupFamily) (c : ECKSimCtx F) : List Bool :=
  let g := F.encode c.d (F.generator c.d)
  if c.slot == 0 then encECKSharePair ⟨c.uWord, F.smul (c.d, c.e0, g)⟩
  else if c.slot == 1 then encECKSharePair ⟨F.smul (c.d, c.e0, g), F.smul (c.d, c.e1, g)⟩
  else if c.slot == 2 then encECKSharePair ⟨F.smul (c.d, c.e0, g), c.uWord⟩
  else encECKSharePair ⟨F.smul (c.d, c.e0, g), F.smul (c.d, c.e1, g)⟩

/-- Derived Bob static public key word for `ECKSimCtx F`. -/
@[expose] def eckCtxPkB (F : PrimeOrderGroupFamily) (c : ECKSimCtx F) : List Bool :=
  let g := F.encode c.d (F.generator c.d)
  if c.slot == 0 then encECKSharePair ⟨c.vWord, F.smul (c.d, c.e1, g)⟩
  else if c.slot == 1 then encECKSharePair ⟨F.smul (c.d, c.e2, g), c.vWord⟩
  else if c.slot == 2 then encECKSharePair ⟨F.smul (c.d, c.e1, g), F.smul (c.d, c.e2, g)⟩
  else encECKSharePair ⟨F.smul (c.d, c.e2, g), F.smul (c.d, c.e3, g)⟩

/-- Derived Alice ephemeral share word for `ECKSimCtx F`. -/
@[expose] def eckCtxShareA (F : PrimeOrderGroupFamily) (c : ECKSimCtx F) : List Bool :=
  let g := F.encode c.d (F.generator c.d)
  if c.slot == 0 then encECKSharePair ⟨F.smul (c.d, c.e2, g), F.smul (c.d, c.e3, g)⟩
  else if c.slot == 1 then encECKSharePair ⟨c.uWord, F.smul (c.d, c.e3, g)⟩
  else if c.slot == 2 then encECKSharePair ⟨F.smul (c.d, c.e3, g), F.smul (c.d, c.e4, g)⟩
  else encECKSharePair ⟨F.smul (c.d, c.e4, g), c.uWord⟩

/-- Derived Bob ephemeral share word for `ECKSimCtx F`. -/
@[expose] def eckCtxShareB (F : PrimeOrderGroupFamily) (c : ECKSimCtx F) : List Bool :=
  let g := F.encode c.d (F.generator c.d)
  if c.slot == 0 then encECKSharePair ⟨F.smul (c.d, c.e4, g), F.smul (c.d, c.e5, g)⟩
  else if c.slot == 1 then encECKSharePair ⟨F.smul (c.d, c.e4, g), F.smul (c.d, c.e5, g)⟩
  else if c.slot == 2 then encECKSharePair ⟨c.vWord, F.smul (c.d, c.e5, g)⟩
  else encECKSharePair ⟨F.smul (c.d, c.e5, g), c.vWord⟩

/-- Alice's simulated session key on valid incoming `shB` for `ECKSimCtx F`. -/
@[expose] def eckCtxAliceKey (F : PrimeOrderGroupFamily) (c : ECKSimCtx F)
    (shB : ECKSharePair) : List Bool :=
  let g := F.encode c.d (F.generator c.d)
  if c.slot == 0 then
    combineFour F c.d c.wWord (F.smul (c.d, c.e2, F.smul (c.d, c.e1, g)))
      (F.smul (c.d, c.e0, shB.fst)) (F.smul (c.d, c.e3, shB.snd))
  else if c.slot == 1 then
    combineFour F c.d (F.smul (c.d, c.e0, F.smul (c.d, c.e2, g))) c.wWord
      (F.smul (c.d, c.e1, shB.fst)) (F.smul (c.d, c.e3, shB.snd))
  else if c.slot == 2 then
    combineFour F c.d (F.smul (c.d, c.e0, F.smul (c.d, c.e1, g)))
      (F.smul (c.d, c.e3, F.smul (c.d, c.e2, g))) c.wWord (F.smul (c.d, c.e4, shB.snd))
  else
    combineFour F c.d (F.smul (c.d, c.e0, F.smul (c.d, c.e2, g)))
      (F.smul (c.d, c.e4, F.smul (c.d, c.e3, g))) (F.smul (c.d, c.e1, shB.fst)) c.wWord

/-- Bob's simulated session key on valid incoming `shA` for `ECKSimCtx F`. -/
@[expose] def eckCtxBobKey (F : PrimeOrderGroupFamily) (c : ECKSimCtx F)
    (shA : ECKSharePair) : List Bool :=
  let g := F.encode c.d (F.generator c.d)
  if c.slot == 0 then
    combineFour F c.d c.wWord (F.smul (c.d, c.e1, shA.fst))
      (F.smul (c.d, c.e4, F.smul (c.d, c.e0, g))) (F.smul (c.d, c.e5, shA.snd))
  else if c.slot == 1 then
    combineFour F c.d (F.smul (c.d, c.e2, F.smul (c.d, c.e0, g))) c.wWord
      (F.smul (c.d, c.e4, F.smul (c.d, c.e1, g))) (F.smul (c.d, c.e5, shA.snd))
  else if c.slot == 2 then
    combineFour F c.d (F.smul (c.d, c.e1, F.smul (c.d, c.e0, g)))
      (F.smul (c.d, c.e2, shA.fst)) c.wWord (F.smul (c.d, c.e5, shA.snd))
  else
    combineFour F c.d (F.smul (c.d, c.e2, F.smul (c.d, c.e0, g)))
      (F.smul (c.d, c.e3, shA.fst)) (F.smul (c.d, c.e5, F.smul (c.d, c.e1, g))) c.wWord

/-- Deterministic polynomial-time oracle step for the 4-slot DDH distinguisher `splitDHToDDH`. -/
@[expose] def eckSimStep (F : DecodablePrimeOrderGroupFamily)
    (c : ECKSimCtx F.toPrimeOrderGroupFamily)
    (q : ECKOp × List Bool) (ds : ECKSimState) : List Bool × ECKSimState :=
  if ds.aborted then ([], ds)
  else
    let op := q.1
    let req := q.2
    let Fp := F.toPrimeOrderGroupFamily
    if op == .getParams then (encECKPublic Fp ⟨c.d, eckCtxPkA Fp c, eckCtxPkB Fp c⟩, ds)
    else if op == .sendInit then
      if ds.st.aliceInit then ([], ds)
      else
        let shA := eckCtxShareA Fp c
        let ephA :=
          if c.slot == 0 then encECKExpPair ⟨c.e2, c.e3⟩
          else if c.slot == 2 then encECKExpPair ⟨c.e3, c.e4⟩
          else []
        (shA,
          { ds with st := { ds.st with aliceInit := true, aliceEph := ephA, aliceShare := shA } })
    else if op == .sendRespond then
      if ds.st.bobResponded then (encECKRespondReply ⟨[], false⟩, ds)
      else
        let shA := decECKSharePair.decode req
        if encECKSharePair shA == req && F.isElem (c.d, shA.fst) && F.isElem (c.d, shA.snd) then
          let shB := eckCtxShareB Fp c
          let ephB :=
            if c.slot == 0 || c.slot == 1 then encECKExpPair ⟨c.e4, c.e5⟩ else []
          let keyB := eckCtxBobKey Fp c shA
          (encECKRespondReply ⟨shB, true⟩,
            { ds with
              st :=
                { ds.st with
                  bobResponded := true
                  bobEph := ephB
                  bobPeerShare := req
                  bobShare := shB
                  bobKey := keyB } })
        else (encECKRespondReply ⟨[], false⟩, ds)
    else if op == .sendFinish then
      if !ds.st.aliceInit || ds.st.aliceFinished then (encBool false, ds)
      else
        let shB := decECKSharePair.decode req
        if encECKSharePair shB == req && F.isElem (c.d, shB.fst) && F.isElem (c.d, shB.snd) then
          let keyA := eckCtxAliceKey Fp c shB
          (encBool true,
            { ds with
              st :=
                { ds.st with
                  aliceFinished := true
                  alicePeerShare := req
                  aliceKey := keyA } })
        else (encBool false, ds)
    else if op == .corrupt then
      if decRole.decode req == .left then
        if c.slot == 1 || c.slot == 3 then
          (encECKExpPair ⟨c.e0, c.e1⟩, { ds with st := { ds.st with corruptA := true } })
        else ([], { ds with aborted := true })
      else
        if c.slot == 2 then
          (encECKExpPair ⟨c.e1, c.e2⟩, { ds with st := { ds.st with corruptB := true } })
        else if c.slot == 3 then
          (encECKExpPair ⟨c.e2, c.e3⟩, { ds with st := { ds.st with corruptB := true } })
        else ([], { ds with aborted := true })
    else if op == .ephemeralReveal then
      if decRole.decode req == .left then
        if ds.st.aliceInit then
          if c.slot == 0 || c.slot == 2 then
            (ds.st.aliceEph, { ds with st := { ds.st with ephRevealA := true } })
          else ([], { ds with aborted := true })
        else ([], ds)
      else
        if ds.st.bobResponded then
          if c.slot == 0 || c.slot == 1 then
            (ds.st.bobEph, { ds with st := { ds.st with ephRevealB := true } })
          else ([], { ds with aborted := true })
        else ([], ds)
    else
      if ds.st.tested then ([], ds)
      else if decRole.decode req == .left then
        if ds.st.aliceFinished then
          let needMatch := c.slot == 2 || c.slot == 3
          if needMatch && ds.st.alicePeerShare != eckCtxShareB Fp c then
            ([], { ds with aborted := true })
          else
            (encSilentOption encBits (some ds.st.aliceKey),
              { ds with st := { ds.st with tested := true, testRole := .left } })
        else ([], ds)
      else
        if ds.st.bobResponded then
          let needMatch := c.slot == 1 || c.slot == 3
          if needMatch && ds.st.bobPeerShare != eckCtxShareA Fp c then
            ([], { ds with aborted := true })
          else
            (encSilentOption encBits (some ds.st.bobKey),
              { ds with st := { ds.st with tested := true, testRole := .right } })
        else ([], ds)

/-- **4-slot DDH distinguisher for `splitDH`**: samples the 6 non-embedded exponents via
`F.sampleExp`, runs `adversary` against `eckSimStep`, and accepts when the adversary outputs `true`
on a non-aborted, tested, `eckFreshBool` execution landing in `slot`. -/
@[expose] noncomputable def splitDHToDDH (F : DecodablePrimeOrderGroupFamily) (slot : Fin 4)
    (adversary : ECKAdversary) : F.toPrimeOrderGroupFamily.DDHDistinguisher :=
  fun n d u v w => do
    let Fp := F.toPrimeOrderGroupFamily
    let e0 ← Fp.sampleExp n d
    let e1 ← Fp.sampleExp n d
    let e2 ← Fp.sampleExp n d
    let e3 ← Fp.sampleExp n d
    let e4 ← Fp.sampleExp n d
    let e5 ← Fp.sampleExp n d
    let ctx : ECKSimCtx Fp := ⟨n, d, slot, F.encode d u, F.encode d v, F.encode d w,
      e0, e1, e2, e3, e4, e5⟩
    let out ← (OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (fun q s => pure (eckSimStep F ctx q s)))
      (adversary n [])).run {}
    pure (out.1 && !out.2.aborted && out.2.st.tested && eckFreshBool out.2.st &&
      (eckSlot out.2.st == slot))

/-! ### PPT efficiency certificate for `splitDHToDDH` -/

private theorem computableInPolyTime_fin4_beq (k : Fin 4) :
    ComputableInPolyTime (fun s : Fin 4 => s == k) (encFinEnum (Fin 4)) encBool :=
  ComputableInPolyTime.beq (encA := encFinEnum (Fin 4)) ComputableInPolyTime.id'
    (ComputableInPolyTime.const k)

private theorem computableInPolyTime_eckCtx (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime (eckCtxPkA F) (encECKSimCtx F) encBits ∧
    ComputableInPolyTime (eckCtxPkB F) (encECKSimCtx F) encBits ∧
    ComputableInPolyTime (eckCtxShareA F) (encECKSimCtx F) encBits ∧
    ComputableInPolyTime (eckCtxShareB F) (encECKSimCtx F) encBits := by
  have _ := computableInPolyTime_fin4_beq 0
  have _ := computableInPolyTime_fin4_beq 1
  have _ := computableInPolyTime_fin4_beq 2
  have _ : ComputableInPolyTime (fun r : ECKSharePair => encECKSharePair r)
      encECKSharePair encBits :=
    ComputableInPolyTime.encoding_comp ComputableInPolyTime.id'
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold eckCtxPkA; realize_ppt
  · unfold eckCtxPkB; realize_ppt
  · unfold eckCtxShareA; realize_ppt
  · unfold eckCtxShareB; realize_ppt

private theorem computableInPolyTime_eckCtxAliceKey (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime (fun p : ECKSimCtx F × ECKSharePair => eckCtxAliceKey F p.1 p.2)
      (encProd (encECKSimCtx F) encECKSharePair) encBits := by
  have _ := computableInPolyTime_fin4_beq 0
  have _ := computableInPolyTime_fin4_beq 1
  have _ := computableInPolyTime_fin4_beq 2
  unfold eckCtxAliceKey combineFour
  realize_ppt

private theorem computableInPolyTime_eckCtxBobKey (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime (fun p : ECKSimCtx F × ECKSharePair => eckCtxBobKey F p.1 p.2)
      (encProd (encECKSimCtx F) encECKSharePair) encBits := by
  have _ := computableInPolyTime_fin4_beq 0
  have _ := computableInPolyTime_fin4_beq 1
  have _ := computableInPolyTime_fin4_beq 2
  unfold eckCtxBobKey combineFour
  realize_ppt

private theorem computableInPolyTime_eckOp_beq (o : ECKOp) :
    ComputableInPolyTime (fun b : ECKOp => b == o) (encFinEnum ECKOp) encBool :=
  ComputableInPolyTime.beq (encA := encFinEnum ECKOp) ComputableInPolyTime.id'
    (ComputableInPolyTime.const o)

private theorem computableInPolyTime_eckSimStep (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun p : ECKSimCtx F.toPrimeOrderGroupFamily × (ECKOp × List Bool) × ECKSimState =>
        eckSimStep F p.1 p.2.1 p.2.2)
      (encHandlerCall (encECKSimCtx F.toPrimeOrderGroupFamily) (encFinEnum ECKOp) encECKSimState)
      (encProd encBits encECKSimState) := by
  have ⟨hPkA, hPkB, hShA, hShB⟩ := computableInPolyTime_eckCtx F.toPrimeOrderGroupFamily
  have hKeyA := computableInPolyTime_eckCtxAliceKey F.toPrimeOrderGroupFamily
  have hKeyB := computableInPolyTime_eckCtxBobKey F.toPrimeOrderGroupFamily
  have _ := computableInPolyTime_fin4_beq 0
  have _ := computableInPolyTime_fin4_beq 1
  have _ := computableInPolyTime_fin4_beq 2
  have _ := computableInPolyTime_fin4_beq 3
  have _ := computableInPolyTime_eckOp_beq .getParams
  have _ := computableInPolyTime_eckOp_beq .sendInit
  have _ := computableInPolyTime_eckOp_beq .sendRespond
  have _ := computableInPolyTime_eckOp_beq .sendFinish
  have _ := computableInPolyTime_eckOp_beq .corrupt
  have _ := computableInPolyTime_eckOp_beq .ephemeralReveal
  have _ : ComputableInPolyTime (fun r : Role => r == .left) encRole encBool :=
    ComputableInPolyTime.beq (encA := encRole) ComputableInPolyTime.id'
      (ComputableInPolyTime.const _)
  have _ : ComputableInPolyTime (fun p : List Bool × List Bool => p.1 != p.2)
      (encProd encBits encBits) encBool := by
    have hEq : (fun p : List Bool × List Bool => p.1 != p.2) =
        fun p => !(p.1 == p.2) := by
      funext p; simp [bne]
    rw [hEq]
    exact (ComputableInPolyTime.of_finite Bool.not).comp
      (ComputableInPolyTime.beq (encA := encProd encBits encBits)
        (ComputableInPolyTime.fst encBits encBits) (ComputableInPolyTime.snd encBits encBits))
  have _ : ComputableInPolyTime (fun o : Option (List Bool) => encSilentOption encBits o)
      (encSilentOption encBits) encBits :=
    ComputableInPolyTime.encoding_comp ComputableInPolyTime.id'
  have _ : ComputableInPolyTime (fun b : Bool => encBool b) encBool encBits :=
    ComputableInPolyTime.encoding_comp ComputableInPolyTime.id'
  have _ : ComputableInPolyTime (fun r : ECKRespondReply => encECKRespondReply r)
      encECKRespondReply encBits :=
    ComputableInPolyTime.encoding_comp ComputableInPolyTime.id'
  have _ : ComputableInPolyTime (fun r : ECKExpPair => encECKExpPair r)
      encECKExpPair encBits :=
    ComputableInPolyTime.encoding_comp ComputableInPolyTime.id'
  have _ : ComputableInPolyTime (fun r : ECKSharePair => encECKSharePair r)
      encECKSharePair encBits :=
    ComputableInPolyTime.encoding_comp ComputableInPolyTime.id'
  have _ : ComputableInPolyTime (fun p : F.Desc × List Bool × List Bool =>
      encECKPublic F.toPrimeOrderGroupFamily ⟨p.1, p.2.1, p.2.2⟩)
      (encProd F.encDesc (encProd encBits encBits)) encBits :=
    ComputableInPolyTime.encoding_comp (output := encECKPublic F.toPrimeOrderGroupFamily)
      (by realize_ppt)
  unfold eckSimStep
  realize_ppt

private theorem length_encECKSimState_eq (ds : ECKSimState) :
    (encECKSimState ds).length =
      4 * (ds.st.aliceEph.length + ds.st.aliceShare.length + ds.st.alicePeerShare.length +
        ds.st.aliceKey.length + ds.st.bobEph.length + ds.st.bobPeerShare.length +
        ds.st.bobShare.length + ds.st.bobKey.length) + 68 := by
  have hb : ∀ b : Bool, (encBool b).length = 1 := fun b => by cases b <;> rfl
  have hr : ∀ r : Role, (encRole r).length = 1 := fun r => by cases r <;> rfl
  simp only [encECKSimState_apply, encECKState_apply, length_encProd, encBits_apply, hb, hr]
  omega

/-- `splitDHToDDH` is uniform strict PPT whenever `adversary` is oracle-PPT. -/
theorem isPPT_splitDHToDDH (F : DecodablePrimeOrderGroupFamily) (slot : Fin 4)
    (adversary : ECKAdversary) (hadv : IsOraclePPT encBool adversary) :
    (splitDHToDDH F slot adversary).IsPPT := by
  let Fp := F.toPrimeOrderGroupFamily
  have hSampleExp : IsPPTOn (encProd encUnary Fp.encDesc) encNat fun p => Fp.sampleExp p.1 p.2 :=
    Fp.isPPTOn_sampleExp (ComputableInPolyTime.fst encUnary Fp.encDesc)
      (ComputableInPolyTime.snd encUnary Fp.encDesc)
  have ⟨_, _, hShA, hShB⟩ := computableInPolyTime_eckCtx Fp
  have hKeyA := computableInPolyTime_eckCtxAliceKey Fp
  have hKeyB := computableInPolyTime_eckCtxBobKey Fp
  have hhandler : IsPPTOn
      (encHandlerCall (encECKSimCtx Fp) (encFinEnum ECKOp) encECKSimState)
      (encProd encBits encECKSimState)
      (fun p => pure (eckSimStep F p.1 p.2.1 p.2.2)) :=
    (computableInPolyTime_eckSimStep F).isPPTOn
  obtain ⟨cA, dA, hShALen⟩ := hShA.isPPTOn.length_le
  obtain ⟨cB, dB, hShBLen⟩ := hShB.isPPTOn.length_le
  obtain ⟨cKA, dKA, hKeyALen⟩ := hKeyA.isPPTOn.length_le
  obtain ⟨cKB, dKB, hKeyBLen⟩ := hKeyB.isPPTOn.length_le
  obtain ⟨cP, dP, hPairLen⟩ := decECKSharePair.computableInPolyTime.isPPTOn.length_le
  let shACap (ctx : ECKSimCtx Fp) : ℕ := cA * ((encECKSimCtx Fp ctx).length + 1) ^ dA
  let shBCap (ctx : ECKSimCtx Fp) : ℕ := cB * ((encECKSimCtx Fp ctx).length + 1) ^ dB
  let pairCap (wLen : ℕ) : ℕ := cP * (wLen + 1) ^ dP
  let keyACap (ctx : ECKSimCtx Fp) (wLen : ℕ) : ℕ :=
    cKA * (2 * (encECKSimCtx Fp ctx).length + pairCap wLen + 4) ^ dKA
  let keyBCap (ctx : ECKSimCtx Fp) (wLen : ℕ) : ℕ :=
    cKB * (2 * (encECKSimCtx Fp ctx).length + pairCap wLen + 4) ^ dKB
  let expCap (ctx : ECKSimCtx Fp) : ℕ :=
    2 * ((encNat ctx.e2).length + (encNat ctx.e3).length +
      (encNat ctx.e4).length + (encNat ctx.e5).length) + 8
  let growth (ctx : ECKSimCtx Fp) (req : List Bool) : ℕ :=
    4 * (shACap ctx + shBCap ctx + keyACap ctx req.length + keyBCap ctx req.length +
      expCap ctx + req.length) + 80
  have hShAL (ctx : ECKSimCtx Fp) : (eckCtxShareA Fp ctx).length ≤ shACap ctx := by
    simpa only [encBits_apply] using hShALen ctx (eckCtxShareA Fp ctx) (by simp)
  have hShBL (ctx : ECKSimCtx Fp) : (eckCtxShareB Fp ctx).length ≤ shBCap ctx := by
    simpa only [encBits_apply] using hShBLen ctx (eckCtxShareB Fp ctx) (by simp)
  have hKeyAL (ctx : ECKSimCtx Fp) (req : List Bool) :
      (eckCtxAliceKey Fp ctx (decECKSharePair.decode req)).length ≤ keyACap ctx req.length := by
    have hp := hPairLen req (decECKSharePair.decode req) (by simp)
    simp only [encBits_apply] at hp
    have hk := hKeyALen (ctx, decECKSharePair.decode req)
      (eckCtxAliceKey Fp ctx (decECKSharePair.decode req)) (by simp)
    simp only [length_encProd, encBits_apply] at hk
    dsimp only [keyACap, pairCap]
    exact hk.trans (Nat.mul_le_mul_left cKA (Nat.pow_le_pow_left (by omega) dKA))
  have hKeyBL (ctx : ECKSimCtx Fp) (req : List Bool) :
      (eckCtxBobKey Fp ctx (decECKSharePair.decode req)).length ≤ keyBCap ctx req.length := by
    have hp := hPairLen req (decECKSharePair.decode req) (by simp)
    simp only [encBits_apply] at hp
    have hk := hKeyBLen (ctx, decECKSharePair.decode req)
      (eckCtxBobKey Fp ctx (decECKSharePair.decode req)) (by simp)
    simp only [length_encProd, encBits_apply] at hk
    dsimp only [keyBCap, pairCap]
    exact hk.trans (Nat.mul_le_mul_left cKB (Nat.pow_le_pow_left (by omega) dKB))
  have hgrowth_poly : PolyBounded
      (fun pair : ECKSimCtx Fp × List Bool => (encProd (encECKSimCtx Fp) encBits pair).length)
      fun ⟨ctx, w⟩ => growth ctx w := by
    let pC := fun p : ECKSimCtx Fp × List Bool => (encProd (encECKSimCtx Fp) encBits p).length
    have hle {f : ECKSimCtx Fp × List Bool → ℕ} (h : ∀ p, f p ≤ pC p) : PolyBounded pC f :=
      ⟨id, ⟨1, Filter.Eventually.of_forall fun _ => by simp⟩, h⟩
    have hctx : PolyBounded pC (fun p => (encECKSimCtx Fp p.1).length) :=
      hle fun p => by enc_len [pC]
    have he2 : PolyBounded pC (fun p => (encNat p.1.e2).length) :=
      hle fun p => by enc_len [pC, encECKSimCtx_apply]
    have he3 : PolyBounded pC (fun p => (encNat p.1.e3).length) :=
      hle fun p => by enc_len [pC, encECKSimCtx_apply]
    have he4 : PolyBounded pC (fun p => (encNat p.1.e4).length) :=
      hle fun p => by enc_len [pC, encECKSimCtx_apply]
    have he5 : PolyBounded pC (fun p => (encNat p.1.e5).length) :=
      hle fun p => by enc_len [pC, encECKSimCtx_apply]
    dsimp only [growth, shACap, shBCap, keyACap, keyBCap, pairCap, expCap]
    growth_poly [hctx, he2, he3, he4, he5]
  have hpreserve : ∀ ctx req ds, True →
      ∀ result ∈ (ProbComp.eval (pure (eckSimStep F ctx req ds))).support,
        True ∧
          (encECKSimState result.2).length ≤ (encECKSimState ds).length + growth ctx req.2 := by
    intro ctx ⟨op, req⟩ ds _ res hres
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
    subst hres
    refine ⟨trivial, ?_⟩
    dsimp only [eckSimStep]
    by_cases hab : ds.aborted = true
    · simp only [hab, ↓reduceIte]; exact Nat.le_add_right _ _
    · simp only [hab, Bool.false_eq_true, ↓reduceIte]
      cases op with
      | getParams =>
        simp only [beq_self_eq_true, ↓reduceIte]
        exact Nat.le_add_right _ _
      | sendInit =>
        simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte]
        by_cases hi : ds.st.aliceInit = true
        · simp only [hi, ↓reduceIte]; exact Nat.le_add_right _ _
        · simp only [ite_eq_right hi]
          have hsh : (eckCtxShareA F.toPrimeOrderGroupFamily ctx).length ≤ shACap ctx := hShAL ctx
          have heph : (if ctx.slot = 0 then encECKExpPair ⟨ctx.e2, ctx.e3⟩
              else if ctx.slot = 2 then encECKExpPair ⟨ctx.e3, ctx.e4⟩
              else []).length ≤ expCap ctx := by
            split_ifs <;> enc_len [expCap, encECKExpPair_apply]
          simp only [length_encECKSimState_eq]; dsimp only [growth]; omega
      | sendRespond =>
        simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte]
        by_cases hb : ds.st.bobResponded = true
        · simp only [hb, ↓reduceIte]; exact Nat.le_add_right _ _
        · simp only [ite_eq_right hb]
          by_cases hv : (encECKSharePair (decECKSharePair.decode req) == req &&
              F.isElem (ctx.d, (decECKSharePair.decode req).fst) &&
              F.isElem (ctx.d, (decECKSharePair.decode req).snd)) = true
          · simp only [hv, ↓reduceIte]
            have hsh : (eckCtxShareB F.toPrimeOrderGroupFamily ctx).length ≤ shBCap ctx := hShBL ctx
            have hk : (eckCtxBobKey F.toPrimeOrderGroupFamily ctx
                (decECKSharePair.decode req)).length ≤ keyBCap ctx req.length := hKeyBL ctx req
            have heph : (if ctx.slot = 0 ∨ ctx.slot = 1 then encECKExpPair ⟨ctx.e4, ctx.e5⟩
                else []).length ≤ expCap ctx := by
              split_ifs <;> enc_len [expCap, encECKExpPair_apply]
            simp only [Bool.or_eq_true, beq_iff_eq]
            simp only [length_encECKSimState_eq]; dsimp only [growth]; omega
          · simp only [ite_eq_right hv]; exact Nat.le_add_right _ _
      | sendFinish =>
        simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte]
        by_cases hg : (!ds.st.aliceInit || ds.st.aliceFinished) = true
        · simp only [hg, ↓reduceIte]; exact Nat.le_add_right _ _
        · simp only [ite_eq_right hg]
          by_cases hv : (encECKSharePair (decECKSharePair.decode req) == req &&
              F.isElem (ctx.d, (decECKSharePair.decode req).fst) &&
              F.isElem (ctx.d, (decECKSharePair.decode req).snd)) = true
          · simp only [hv, ↓reduceIte]
            have hk : (eckCtxAliceKey F.toPrimeOrderGroupFamily ctx
                (decECKSharePair.decode req)).length ≤ keyACap ctx req.length := hKeyAL ctx req
            simp only [length_encECKSimState_eq]; dsimp only [growth]; omega
          · simp only [ite_eq_right hv]; exact Nat.le_add_right _ _
      | corrupt =>
        simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte]
        split_ifs <;> (simp only [length_encECKSimState_eq]; omega)
      | ephemeralReveal =>
        simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte]
        split_ifs <;> (simp only [length_encECKSimState_eq]; omega)
      | test =>
        simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte]
        split_ifs <;> (simp only [length_encECKSimState_eq]; omega)
  have hrun : IsPPTOn (encECKSimCtx Fp) (encProd encBool encECKSimState)
      (fun ctx => (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (fun q s => pure (eckSimStep F ctx q s)))
        (adversary ctx.n [])).run {}) :=
    IsOraclePPT.run_interpret_preprocess_of_bounded_growth hadv
      (prepare := fun ctx => (ctx.n, [])) (by realize_ppt) hhandler
      (initial := fun _ => {}) (by realize_ppt) (fun _ _ => True)
      (fun _ => trivial) hgrowth_poly hpreserve
  have hprep : ComputableInPolyTime
      (fun x : Fp.DDHInput =>
        (x.secParam, x.groupParameters, Fp.encode _ x.leftPublic,
          Fp.encode _ x.rightPublic, Fp.encode _ x.candidateShared))
      Fp.encDDHInput
      (encProd encUnary (encProd Fp.encDesc (encProd encBits (encProd encBits encBits)))) :=
    (ComputableInPolyTime.id' (encIn := Fp.encDDHInput)).of_enc_eq fun x =>
      (Fp.encDDHInput_apply x).symm
  have hFresh : ComputableInPolyTime eckFreshBool encECKState encBool := by
    have _ : ComputableInPolyTime (fun r : Role => r == .left) encRole encBool :=
      ComputableInPolyTime.beq (encA := encRole) ComputableInPolyTime.id'
        (ComputableInPolyTime.const _)
    realize_ppt [eckFreshBool]
  have hSlot : ComputableInPolyTime (fun s : ECKState => eckSlot s == slot)
      encECKState encBool :=
    (computableInPolyTime_fin4_beq slot).comp (by realize_ppt [eckSlot])
  have hSec : ComputableInPolyTime (fun x : Fp.DDHInput => x.secParam) Fp.encDDHInput encUnary :=
    hprep.fst'
  have hDesc : ComputableInPolyTime (fun x : Fp.DDHInput => x.groupParameters)
      Fp.encDDHInput Fp.encDesc := hprep.snd'.fst'
  have hU : ComputableInPolyTime (fun x : Fp.DDHInput => Fp.encode _ x.leftPublic)
      Fp.encDDHInput encBits := hprep.snd'.snd'.fst'
  have hV : ComputableInPolyTime (fun x : Fp.DDHInput => Fp.encode _ x.rightPublic)
      Fp.encDDHInput encBits := hprep.snd'.snd'.snd'.fst'
  have hW : ComputableInPolyTime (fun x : Fp.DDHInput => Fp.encode _ x.candidateShared)
      Fp.encDDHInput encBits := hprep.snd'.snd'.snd'.snd'
  have _ := hSampleExp
  have _ := hrun
  have _ := hFresh
  have _ := hSlot
  unfold PrimeOrderGroupFamily.DDHDistinguisher.IsPPT splitDHToDDH
  realize_ppt


end Cslib.Crypto.Protocols.AKE
