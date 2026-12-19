/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.AKE.Session
public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.WordSignature
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Support

/-!
# Multi-stage key exchange (MSKE) definitions and protocol

Formalizes the Fischlin–Günther multi-stage key exchange (`MSKE`) specification layer on top of
`CslibFrontier.Crypto.Protocols.AKE.Session`: stage-indexed session state (`StageSessionState`),
stage-level session identifiers (`StageSessionId`) and partnering (`StagePartners`), stage-level
compromise records (`StageCompromiseRecord`), stage freshness (`MSKEFresh`) with forward secrecy
across stages and cross-stage key independence, an active 2-stage MSKE security game
(`mskeRealGame`, `mskeIdealGame`, `mskeAdvantage`, `MSKESecure`), and a concrete 2-stage signed
ephemeral Diffie–Hellman protocol (`twoStageSignedDH`) with honest 2-stage correctness
(`twoStageSignedDH_correct`).

Mathematical background context: M. Fischlin and F. Günther, *Multi-Stage Key Exchange and the Case
of Google's QUIC Protocol*, ACM CCS 2014; compare [BonehShoup2023], §21.9, pp. 885–888.

## Model scope

* **Multi-stage freshness layer (`StageSessionState`, `StagePartners`, `MSKEFresh`)**: general
  multi-session, `numStages`-stage predicates over arbitrary `Party`, `Msg`, and `Key`, capturing
  post-acceptance forward secrecy (`MSKEFresh.forwardSecret_post_accept`) and stage-key
  independence (`MSKEFresh.stage_key_independence`).
* **Active 2-stage security game (`mskeRealGame`, `mskeIdealGame`, `MSKESecure`)**: single-session-
  pair active experiment with two honest identities (Alice `.left`, Bob `.right`) and two sequential
  stages (`stage : Fin 2`, where stage `1` binds the stage-`0` shares). The adversary may actively
  inject messages in both stages, reveal stage keys (`revealStage`), corrupt either or both parties'
  long-term signing keys at any time (`corrupt`, returning the real signing keys), and issue a
  single `testStage` query on either party and either stage. Stage `i` remains fresh when neither
  party was corrupted before completing stage `i` and neither party's stage-`i` key was revealed;
  post-acceptance corruption of both parties and reveals of stage `1 - i` are both permitted.
* **Concrete instantiation (`twoStageSignedDH`)**: two sequential signed ephemeral DH stages over
  `F : PrimeOrderGroupFamily` and `S : WordSignatureScheme`, where Alice's stage-`1` signature binds
  her stage-`0` share `X₀` and Bob's stage-`1` signature binds his stage-`0` share `Y₀`, with raw
  group-element stage keys (without a key-derivation function or random oracle).

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 10.5 (Attack Game 10.6, Definition 10.8, pp. 410–411),
  Section 13.1 (Attack Game 13.1, Definition 13.2, pp. 529–530), and Section 21.9 (pp. 885–888).
-/

public section

namespace Cslib.Crypto.Protocols.AKE

open Cslib Cslib.Crypto Cslib.Crypto.AKE Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Multi-stage session state, stage partnering, and `MSKEFresh` -/

/-- Stage-tagged session identifier pairing a `SessionId` with a stage index `Fin numStages`. -/
@[ext]
structure StageSessionId (Party Msg : Type) (numStages : ℕ) where
  /-- Underlying per-stage conversation/session identifier. -/
  sessionId : SessionId Party Msg
  /-- Stage index. -/
  stage : Fin numStages
  deriving DecidableEq, Repr

/-- Multi-stage session state tracking per-stage phase, messages, derived stage keys, and
acceptance timestamps for a single session instance. -/
structure StageSessionState (Party Msg Key : Type) (numStages : ℕ) where
  /-- Unique local session handle `(owner, localId)`. -/
  handle : SessionHandle Party
  /-- Intended peer identity. -/
  peer : Party
  /-- Session role (initiator `.left` or responder `.right`). -/
  role : Role
  /-- Per-stage lifecycle phase. -/
  stagePhase : Fin numStages → Phase
  /-- Per-stage outgoing message list. -/
  stageSent : Fin numStages → List Msg
  /-- Per-stage incoming message list. -/
  stageReceived : Fin numStages → List Msg
  /-- Per-stage derived key (once accepted). -/
  stageKey : Fin numStages → Option Key
  /-- Per-stage acceptance step timestamp (once accepted). -/
  acceptedAt : Fin numStages → Option ℕ

namespace StageSessionState

variable {Party Msg Key : Type} {numStages : ℕ}

/-- Project a multi-stage session to its single-stage `SessionState` view at stage `i`. -/
@[expose] def atStage (s : StageSessionState Party Msg Key numStages) (i : Fin numStages) :
    SessionState Party Msg Key where
  handle := s.handle
  peer := s.peer
  role := s.role
  phase := s.stagePhase i
  sent := s.stageSent i
  received := s.stageReceived i
  sessionKey := s.stageKey i

/-- Stage-tagged session identifier of `s` at stage `i`. -/
@[expose] def stageSessionId (s : StageSessionState Party Msg Key numStages) (i : Fin numStages) :
    StageSessionId Party Msg numStages :=
  ⟨(s.atStage i).sessionId, i⟩

/-- Handle projection of `atStage`. -/
@[simp, scoped grind =]
theorem atStage_handle (s : StageSessionState Party Msg Key numStages) (i : Fin numStages) :
    (s.atStage i).handle = s.handle := rfl

/-- Peer projection of `atStage`. -/
@[simp, scoped grind =]
theorem atStage_peer (s : StageSessionState Party Msg Key numStages) (i : Fin numStages) :
    (s.atStage i).peer = s.peer := rfl

/-- Role projection of `atStage`. -/
@[simp, scoped grind =]
theorem atStage_role (s : StageSessionState Party Msg Key numStages) (i : Fin numStages) :
    (s.atStage i).role = s.role := rfl

/-- Phase projection of `atStage`. -/
@[simp, scoped grind =]
theorem atStage_phase (s : StageSessionState Party Msg Key numStages) (i : Fin numStages) :
    (s.atStage i).phase = s.stagePhase i := rfl

/-- Sent-messages projection of `atStage`. -/
@[simp, scoped grind =]
theorem atStage_sent (s : StageSessionState Party Msg Key numStages) (i : Fin numStages) :
    (s.atStage i).sent = s.stageSent i := rfl

/-- Received-messages projection of `atStage`. -/
@[simp, scoped grind =]
theorem atStage_received (s : StageSessionState Party Msg Key numStages) (i : Fin numStages) :
    (s.atStage i).received = s.stageReceived i := rfl

/-- Session-key projection of `atStage`. -/
@[simp, scoped grind =]
theorem atStage_sessionKey (s : StageSessionState Party Msg Key numStages) (i : Fin numStages) :
    (s.atStage i).sessionKey = s.stageKey i := rfl

end StageSessionState

/-- Two multi-stage sessions are partners at stage `i` iff their `atStage i` projections satisfy
`ArePartners`. -/
@[expose] def StagePartners {Party Msg Key : Type} {numStages : ℕ}
    (s₁ s₂ : StageSessionState Party Msg Key numStages) (i : Fin numStages) : Prop :=
  ArePartners (s₁.atStage i) (s₂.atStage i)

/-- `StagePartners` is symmetric. -/
theorem StagePartners.symm {Party Msg Key : Type} {numStages : ℕ}
    {s₁ s₂ : StageSessionState Party Msg Key numStages} {i : Fin numStages}
    (h : StagePartners s₁ s₂ i) : StagePartners s₂ s₁ i :=
  ArePartners.symm h

/-- Stage partners hold opposite roles. -/
theorem StagePartners.role_ne {Party Msg Key : Type} {numStages : ℕ}
    {s₁ s₂ : StageSessionState Party Msg Key numStages} {i : Fin numStages}
    (h : StagePartners s₁ s₂ i) : s₁.role ≠ s₂.role :=
  ArePartners.role_ne h

/-- Stage partners agree on their stage-tagged session identifier. -/
theorem StagePartners.stageSessionId_eq {Party Msg Key : Type} {numStages : ℕ}
    {s₁ s₂ : StageSessionState Party Msg Key numStages} {i : Fin numStages}
    (h : StagePartners s₁ s₂ i) : s₁.stageSessionId i = s₂.stageSessionId i :=
  StageSessionId.ext (ArePartners.sessionId_eq h) rfl

/-- Uniqueness of a stage-`i` partner when stage-`i` session IDs are unique per role. -/
theorem StagePartners.unique {Party Msg Key : Type} {numStages : ℕ}
    {sessions : List (StageSessionState Party Msg Key numStages)} {i : Fin numStages}
    (huniq : UniqueSessionIds (sessions.map fun s => s.atStage i))
    {s p₁ p₂ : StageSessionState Party Msg Key numStages}
    (hp₁ : p₁ ∈ sessions) (hp₂ : p₂ ∈ sessions)
    (h₁ : StagePartners s p₁ i) (h₂ : StagePartners s p₂ i) :
    p₁.handle = p₂.handle :=
  congrArg SessionState.handle
    (ArePartners.unique huniq (List.mem_map_of_mem hp₁) (List.mem_map_of_mem hp₂) h₁ h₂)

/-- Record of a per-stage session-key reveal query targeting `(target, stage)`. -/
@[ext]
structure StageReveal (Party : Type) (numStages : ℕ) where
  /-- Handle of the revealed session. -/
  target : SessionHandle Party
  /-- Stage whose key was revealed. -/
  stage : Fin numStages
  /-- Logical step timestamp of the reveal. -/
  step : ℕ := 0
  deriving DecidableEq, Repr

/-- Compromise log for multi-stage key exchange: timestamped long-term corruptions and per-stage
session-key reveals. -/
@[ext]
structure StageCompromiseRecord (Party : Type) (numStages : ℕ) where
  /-- Long-term key corruption events. -/
  corrupts : List (Corrupt Party) := []
  /-- Per-stage session-key reveal events. -/
  stageReveals : List (StageReveal Party numStages) := []
  deriving DecidableEq, Repr

namespace StageCompromiseRecord

variable {Party : Type} {numStages : ℕ}

/-- Empty multi-stage compromise record. -/
@[expose] def empty : StageCompromiseRecord Party numStages := ⟨[], []⟩

/-- Append a long-term corruption event at `step`. -/
@[expose] def recordCorrupt (rec : StageCompromiseRecord Party numStages) (party : Party)
    (step : ℕ := 0) : StageCompromiseRecord Party numStages :=
  { rec with corrupts := ⟨party, step⟩ :: rec.corrupts }

/-- Append a stage-key reveal event for `(target, stage)` at `step`. -/
@[expose] def recordStageReveal (rec : StageCompromiseRecord Party numStages)
    (target : SessionHandle Party) (stage : Fin numStages) (step : ℕ := 0) :
    StageCompromiseRecord Party numStages :=
  { rec with stageReveals := ⟨target, stage, step⟩ :: rec.stageReveals }

/-- Whether `party` was corrupted at any step. -/
@[expose] def isCorrupted (rec : StageCompromiseRecord Party numStages) (party : Party) : Prop :=
  ∃ c ∈ rec.corrupts, c.party = party

/-- Whether `party` was corrupted at or before step `t`. -/
@[expose] def isCorruptedBefore (rec : StageCompromiseRecord Party numStages) (party : Party)
    (t : ℕ) : Prop :=
  ∃ c ∈ rec.corrupts, c.party = party ∧ c.step ≤ t

/-- Whether `(target, stage)` had its stage key revealed. -/
@[expose] def isStageRevealed (rec : StageCompromiseRecord Party numStages)
    (target : SessionHandle Party) (stage : Fin numStages) : Prop :=
  ∃ r ∈ rec.stageReveals, r.target = target ∧ r.stage = stage

/-- Project a multi-stage compromise record to a single-stage `CompromiseRecord` at stage `i`. -/
@[expose] def toCompromiseAtStage (rec : StageCompromiseRecord Party numStages)
    (i : Fin numStages) : CompromiseRecord Party where
  corrupted := rec.corrupts
  revealed :=
    (rec.stageReveals.filter fun r => decide (r.stage = i)).map fun r => ⟨r.target, r.step⟩
  ephemeralRevealed := []

/-- No party is corrupted in `empty`. -/
@[simp]
theorem isCorrupted_empty (party : Party) :
    ¬ (empty : StageCompromiseRecord Party numStages).isCorrupted party := by
  simp [empty, isCorrupted]

/-- No party is corrupted before `t` in `empty`. -/
@[simp]
theorem isCorruptedBefore_empty (party : Party) (t : ℕ) :
    ¬ (empty : StageCompromiseRecord Party numStages).isCorruptedBefore party t := by
  simp [empty, isCorruptedBefore]

/-- No stage key is revealed in `empty`. -/
@[simp]
theorem isStageRevealed_empty (target : SessionHandle Party) (i : Fin numStages) :
    ¬ (empty : StageCompromiseRecord Party numStages).isStageRevealed target i := by
  simp [empty, isStageRevealed]

/-- Characterization of `isCorrupted` after `recordCorrupt`. -/
@[simp, scoped grind =]
theorem isCorrupted_recordCorrupt (rec : StageCompromiseRecord Party numStages)
    (p q : Party) (step : ℕ) :
    (rec.recordCorrupt p step).isCorrupted q ↔ p = q ∨ rec.isCorrupted q := by
  simp [recordCorrupt, isCorrupted]

/-- Characterization of `isCorruptedBefore` after `recordCorrupt`. -/
@[simp, scoped grind =]
theorem isCorruptedBefore_recordCorrupt (rec : StageCompromiseRecord Party numStages)
    (p q : Party) (step t : ℕ) :
    (rec.recordCorrupt p step).isCorruptedBefore q t ↔
      (p = q ∧ step ≤ t) ∨ rec.isCorruptedBefore q t := by
  simp [recordCorrupt, isCorruptedBefore]

/-- `recordCorrupt` does not change `isStageRevealed`. -/
@[simp, scoped grind =]
theorem isStageRevealed_recordCorrupt (rec : StageCompromiseRecord Party numStages)
    (p : Party) (step : ℕ) (h : SessionHandle Party) (i : Fin numStages) :
    (rec.recordCorrupt p step).isStageRevealed h i ↔ rec.isStageRevealed h i := by
  simp [recordCorrupt, isStageRevealed]

/-- `recordStageReveal` does not change `isCorrupted`. -/
@[simp, scoped grind =]
theorem isCorrupted_recordStageReveal (rec : StageCompromiseRecord Party numStages)
    (h : SessionHandle Party) (j : Fin numStages) (step : ℕ) (q : Party) :
    (rec.recordStageReveal h j step).isCorrupted q ↔ rec.isCorrupted q := by
  simp [recordStageReveal, isCorrupted]

/-- `recordStageReveal` does not change `isCorruptedBefore`. -/
@[simp, scoped grind =]
theorem isCorruptedBefore_recordStageReveal (rec : StageCompromiseRecord Party numStages)
    (h : SessionHandle Party) (j : Fin numStages) (step : ℕ) (q : Party) (t : ℕ) :
    (rec.recordStageReveal h j step).isCorruptedBefore q t ↔ rec.isCorruptedBefore q t := by
  simp [recordStageReveal, isCorruptedBefore]

/-- Characterization of `isStageRevealed` after `recordStageReveal`. -/
@[simp, scoped grind =]
theorem isStageRevealed_recordStageReveal (rec : StageCompromiseRecord Party numStages)
    (h₁ h₂ : SessionHandle Party) (i₁ i₂ : Fin numStages) (step : ℕ) :
    (rec.recordStageReveal h₁ i₁ step).isStageRevealed h₂ i₂ ↔
      (h₁ = h₂ ∧ i₁ = i₂) ∨ rec.isStageRevealed h₂ i₂ := by
  simp [recordStageReveal, isStageRevealed]

/-- `toCompromiseAtStage i` agrees with `isCorrupted`. -/
@[simp, scoped grind =]
theorem isCorrupted_toCompromiseAtStage (rec : StageCompromiseRecord Party numStages)
    (i : Fin numStages) (p : Party) :
    (rec.toCompromiseAtStage i).isCorrupted p ↔ rec.isCorrupted p := by
  simp [toCompromiseAtStage, CompromiseRecord.isCorrupted, isCorrupted]

/-- `toCompromiseAtStage i` agrees with `isCorruptedBefore`. -/
@[simp, scoped grind =]
theorem isCorruptedBefore_toCompromiseAtStage (rec : StageCompromiseRecord Party numStages)
    (i : Fin numStages) (p : Party) (t : ℕ) :
    (rec.toCompromiseAtStage i).isCorruptedBefore p t ↔ rec.isCorruptedBefore p t := by
  simp [toCompromiseAtStage, CompromiseRecord.isCorruptedBefore, isCorruptedBefore]

/-- `toCompromiseAtStage i` agrees with `isStageRevealed _ i`. -/
@[simp, scoped grind =]
theorem isRevealed_toCompromiseAtStage (rec : StageCompromiseRecord Party numStages)
    (i : Fin numStages) (h : SessionHandle Party) :
    (rec.toCompromiseAtStage i).isRevealed h ↔ rec.isStageRevealed h i := by
  simp only [toCompromiseAtStage, CompromiseRecord.isRevealed, isStageRevealed, List.mem_map,
    List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨r, ⟨hr, hi⟩, rfl⟩, ht⟩; exact ⟨r, hr, ht, hi⟩
  · rintro ⟨r, hr, ht, hi⟩; exact ⟨⟨r.target, r.step⟩, ⟨r, ⟨hr, hi⟩, rfl⟩, ht⟩

/-- `isCorruptedBefore` implies `isCorrupted`. -/
theorem isCorrupted_of_isCorruptedBefore {rec : StageCompromiseRecord Party numStages}
    {p : Party} {t : ℕ} (h : rec.isCorruptedBefore p t) : rec.isCorrupted p := by
  rcases h with ⟨c, hc, hp, _⟩
  exact ⟨c, hc, hp⟩

/-- `isCorruptedBefore` is monotone in the timestamp bound. -/
theorem isCorruptedBefore_mono {rec : StageCompromiseRecord Party numStages}
    {p : Party} {t₁ t₂ : ℕ} (h : rec.isCorruptedBefore p t₁) (hle : t₁ ≤ t₂) :
    rec.isCorruptedBefore p t₂ := by
  rcases h with ⟨c, hc, hp, hstep⟩
  exact ⟨c, hc, hp, hstep.trans hle⟩

end StageCompromiseRecord

/-- **Fischlin–Günther MSKE stage freshness** (weak forward secrecy across stages): stage `stage`
of `target` accepted at step `tAccept`, neither `target` nor any stage-`stage` partner had stage
`stage` revealed, `target`'s owner was uncorrupted through `tAccept`, and either `target` has an
accepted stage-`stage` partner with both parties uncorrupted through `max tAccept tPeer` (allowing
arbitrary post-acceptance corruption strictly after `max tAccept tPeer`) or both parties remained
uncorrupted throughout. -/
structure MSKEFresh {Party Msg Key : Type} {numStages : ℕ}
    (rec : StageCompromiseRecord Party numStages)
    (allSessions : List (StageSessionState Party Msg Key numStages))
    (target : StageSessionState Party Msg Key numStages)
    (stage : Fin numStages) (tAccept : ℕ) : Prop where
  /-- Target session completed stage `stage`. -/
  accepted : target.stagePhase stage = .finished
  /-- Target session accepted stage `stage` at step `tAccept`. -/
  acceptedAt_eq : target.acceptedAt stage = some tAccept
  /-- Target session's stage-`stage` key was not revealed. -/
  not_self_revealed : ¬ rec.isStageRevealed target.handle stage
  /-- No stage-`stage` partner's stage-`stage` key was revealed. -/
  not_partner_revealed :
    ∀ p ∈ allSessions, StagePartners target p stage → ¬ rec.isStageRevealed p.handle stage
  /-- Target's owner was not corrupted at or before `tAccept`. -/
  owner_uncorrupted_before : ¬ rec.isCorruptedBefore target.handle.owner tAccept
  /-- Forward-secrecy condition: either an accepted stage-`stage` partner exists and neither party
  was corrupted through `max tAccept tPeer`, or neither party was corrupted at all. -/
  peer_forward_secret :
    (∃ p ∈ allSessions, StagePartners target p stage ∧
      ∃ tPeer, p.acceptedAt stage = some tPeer ∧
        ¬ rec.isCorruptedBefore target.handle.owner (max tAccept tPeer) ∧
        ¬ rec.isCorruptedBefore target.peer (max tAccept tPeer)) ∨
    (¬ rec.isCorrupted target.handle.owner ∧ ¬ rec.isCorrupted target.peer)

/-- Any accepted stage is `MSKEFresh` under an empty compromise record. -/
theorem MSKEFresh.of_empty {Party Msg Key : Type} {numStages : ℕ}
    (allSessions : List (StageSessionState Party Msg Key numStages))
    (target : StageSessionState Party Msg Key numStages) (stage : Fin numStages) (tAccept : ℕ)
    (hacc : target.stagePhase stage = .finished)
    (ht : target.acceptedAt stage = some tAccept) :
    MSKEFresh StageCompromiseRecord.empty allSessions target stage tAccept where
  accepted := hacc
  acceptedAt_eq := ht
  not_self_revealed := by simp
  not_partner_revealed := fun _ _ _ => by simp
  owner_uncorrupted_before := by simp
  peer_forward_secret := Or.inr ⟨by simp, by simp⟩

/-- **Cross-stage forward secrecy**: if `target` and `partner ∈ allSessions` are stage-`stage`
partners accepting at `tAccept` and `tPeer`, corrupting both `target.handle.owner` and
`target.peer` strictly after `max tAccept tPeer` preserves `MSKEFresh` for stage `stage`. -/
theorem MSKEFresh.forwardSecret_post_accept {Party Msg Key : Type} {numStages : ℕ}
    {rec : StageCompromiseRecord Party numStages}
    {allSessions : List (StageSessionState Party Msg Key numStages)}
    {target partner : StageSessionState Party Msg Key numStages}
    {stage : Fin numStages} {tAccept tPeer tCorrupt : ℕ}
    (hfresh : MSKEFresh rec allSessions target stage tAccept)
    (hmem : partner ∈ allSessions) (hpart : StagePartners target partner stage)
    (hpeerAcc : partner.acceptedAt stage = some tPeer)
    (hnoOwner : ¬ rec.isCorruptedBefore target.handle.owner (max tAccept tPeer))
    (hnoPeer : ¬ rec.isCorruptedBefore target.peer (max tAccept tPeer))
    (hlt : max tAccept tPeer < tCorrupt) :
    MSKEFresh ((rec.recordCorrupt target.handle.owner tCorrupt).recordCorrupt target.peer tCorrupt)
      allSessions target stage tAccept where
  accepted := hfresh.accepted
  acceptedAt_eq := hfresh.acceptedAt_eq
  not_self_revealed := by simpa using hfresh.not_self_revealed
  not_partner_revealed := fun p hp hpr => by simpa using hfresh.not_partner_revealed p hp hpr
  owner_uncorrupted_before := by
    simp only [StageCompromiseRecord.isCorruptedBefore_recordCorrupt, not_or, not_and]
    refine ⟨fun _ hle => by omega, fun _ hle => by omega, hfresh.owner_uncorrupted_before⟩
  peer_forward_secret := by
    left
    refine ⟨partner, hmem, hpart, tPeer, hpeerAcc, ?_, ?_⟩
    · simp only [StageCompromiseRecord.isCorruptedBefore_recordCorrupt, not_or, not_and]
      exact ⟨fun _ hle => by omega, fun _ hle => by omega, hnoOwner⟩
    · simp only [StageCompromiseRecord.isCorruptedBefore_recordCorrupt, not_or, not_and]
      exact ⟨fun _ hle => by omega, fun _ hle => by omega, hnoPeer⟩

/-- **Stage-key independence**: revealing any stage `otherStage ≠ stage` on any session handle
preserves `MSKEFresh` for stage `stage`. -/
theorem MSKEFresh.stage_key_independence {Party Msg Key : Type} {numStages : ℕ}
    {rec : StageCompromiseRecord Party numStages}
    {allSessions : List (StageSessionState Party Msg Key numStages)}
    {target : StageSessionState Party Msg Key numStages}
    {stage otherStage : Fin numStages} {tAccept step : ℕ}
    (hfresh : MSKEFresh rec allSessions target stage tAccept)
    (h : SessionHandle Party) (hne : otherStage ≠ stage) :
    MSKEFresh (rec.recordStageReveal h otherStage step) allSessions target stage tAccept where
  accepted := hfresh.accepted
  acceptedAt_eq := hfresh.acceptedAt_eq
  not_self_revealed := by simp [hne, hfresh.not_self_revealed]
  not_partner_revealed := fun p hp hpr => by simp [hne, hfresh.not_partner_revealed p hp hpr]
  owner_uncorrupted_before := by simpa using hfresh.owner_uncorrupted_before
  peer_forward_secret := by simpa using hfresh.peer_forward_secret

/-- `MSKEFresh` at stage `stage` implies `ForwardSecretFresh` on the single-stage view
`target.atStage stage` at step `tAccept`. -/
theorem MSKEFresh.forwardSecretFresh_atStage {Party Msg Key : Type} {numStages : ℕ}
    {rec : StageCompromiseRecord Party numStages}
    {allSessions : List (StageSessionState Party Msg Key numStages)}
    {target : StageSessionState Party Msg Key numStages}
    {stage : Fin numStages} {tAccept : ℕ}
    (hfresh : MSKEFresh rec allSessions target stage tAccept) :
    ForwardSecretFresh (rec.toCompromiseAtStage stage)
      (allSessions.map fun s => s.atStage stage) tAccept (target.atStage stage) where
  finished := hfresh.accepted
  not_revealed_self := by simpa using hfresh.not_self_revealed
  not_revealed_partner := by
    intro p hp hpart
    rw [List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩
    simpa using hfresh.not_partner_revealed q hq hpart
  not_corrupted_owner_before := by simpa using hfresh.owner_uncorrupted_before
  not_corrupted_peer_before := by
    simp only [StageSessionState.atStage_peer,
      StageCompromiseRecord.isCorruptedBefore_toCompromiseAtStage]
    rcases hfresh.peer_forward_secret with ⟨_, _, _, tPeer, _, _, hpeer⟩ | ⟨_, hpeer⟩
    · exact fun hc => hpeer (StageCompromiseRecord.isCorruptedBefore_mono hc (le_max_left _ _))
    · exact fun hc => hpeer (StageCompromiseRecord.isCorrupted_of_isCorruptedBefore hc)

/-- Post-acceptance corruption separates `MSKEFresh` from timeless `BR93Fresh`: once a party is
corrupted after acceptance, `BR93Fresh` fails on the single-stage view while `MSKEFresh` holds. -/
theorem not_br93Fresh_of_post_accept_corrupt {Party Msg Key : Type} {numStages : ℕ}
    (rec : StageCompromiseRecord Party numStages)
    (allSessions : List (StageSessionState Party Msg Key numStages))
    (target : StageSessionState Party Msg Key numStages)
    (stage : Fin numStages) (tCorrupt : ℕ) :
    ¬ BR93Fresh ((rec.recordCorrupt target.peer tCorrupt).toCompromiseAtStage stage)
        (allSessions.map fun s => s.atStage stage) (target.atStage stage) := by
  intro hbr
  exact hbr.not_corrupted_peer (by simp)

/-! ### Active 2-stage MSKE security game -/

/-- Two-stage authenticated key exchange protocol over a prime-order group family `F`: Stage 0 runs
an initial 2-message handshake, and Stage 1 runs a key-update 2-message handshake bound to the
Stage 0 transcript. -/
structure MSKEProtocol (F : PrimeOrderGroupFamily) where
  /-- Long-term key generator `(pk, sk)` at security parameter `n`. -/
  longTermKeyGen : ℕ → ProbComp (List Bool × List Bool)
  /-- Stage 0 initiator: `(n, d, pkA, pkB, skA) ↦ (ephA0, msg1_0)`. -/
  stage0Init : ℕ → F.Desc → List Bool → List Bool → List Bool → ProbComp (List Bool × List Bool)
  /-- Stage 0 responder: `(n, d, pkA, pkB, skB, msg1_0) ↦ (msg2_0, keyB0, ok)`. -/
  stage0Respond :
    ℕ → F.Desc → List Bool → List Bool → List Bool → List Bool →
      ProbComp (List Bool × List Bool × Bool)
  /-- Stage 0 initiator finish: `(n, d, pkA, pkB, skA, ephA0, msg1_0, msg2_0) ↦ (keyA0, ok)`. -/
  stage0Finish :
    ℕ → F.Desc → List Bool → List Bool → List Bool → List Bool → List Bool → List Bool →
      ProbComp (List Bool × Bool)
  /-- Stage 1 initiator: `(n, d, pkA, pkB, skA, a0Sent, a0Recv) ↦ (ephA1, msg1_1)`. -/
  stage1Init :
    ℕ → F.Desc → List Bool → List Bool → List Bool → List Bool → List Bool →
      ProbComp (List Bool × List Bool)
  /-- Stage 1 responder: `(n, d, pkA, pkB, skB, b0Recv, b0Sent, msg1_1) ↦ (msg2_1, keyB1, ok)`. -/
  stage1Respond :
    ℕ → F.Desc → List Bool → List Bool → List Bool → List Bool → List Bool → List Bool →
      ProbComp (List Bool × List Bool × Bool)
  /-- Stage 1 initiator finish:
  `(n, d, pkA, pkB, skA, a0Sent, a0Recv, ephA1, msg1_1, msg2_1) ↦ (keyA1, ok)`. -/
  stage1Finish :
    ℕ → F.Desc → List Bool → List Bool → List Bool → List Bool → List Bool → List Bool →
      List Bool → List Bool → ProbComp (List Bool × Bool)
  /-- Ideal per-stage key distribution given public group parameters `d`. -/
  idealKey : F.Desc → PMF (List Bool)

/-- Oracle operations in the active 2-stage MSKE experiment. -/
inductive MSKEOp where
  /-- Fetch public parameters `(d, pkA, pkB)`. -/
  | getParams
  /-- Run Alice's Stage 0 initiation. -/
  | sendStage0Init
  /-- Deliver a Stage 0 message to Bob. -/
  | sendStage0Respond
  /-- Deliver a Stage 0 response to Alice. -/
  | sendStage0Finish
  /-- Run Alice's Stage 1 initiation (requires Alice finished Stage 0). -/
  | sendStage1Init
  /-- Deliver a Stage 1 message to Bob (requires Bob finished Stage 0). -/
  | sendStage1Respond
  /-- Deliver a Stage 1 response to Alice (requires Alice initiated Stage 1). -/
  | sendStage1Finish
  /-- Reveal a party's derived key for a stage (`MSKEStageQuery`). -/
  | revealStage
  /-- Corrupt Alice (`.left`) or Bob (`.right`), returning the real long-term secret key. -/
  | corrupt
  /-- Challenge a party's stage key (`MSKEStageQuery`), at most once. -/
  | testStage
  deriving DecidableEq, Repr

instance : FinEnum MSKEOp :=
  FinEnum.ofList [.getParams, .sendStage0Init, .sendStage0Respond, .sendStage0Finish,
    .sendStage1Init, .sendStage1Respond, .sendStage1Finish, .revealStage, .corrupt, .testStage]
    (by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> decide)

/-- Active 2-stage MSKE adversary type. -/
abbrev MSKEAdversary := ℕ → List Bool → FunctionOracleComp MSKEOp Bool

/-- Equivalence between `Fin 2` and `Bool` (`0 ↦ false`, `1 ↦ true`). -/
@[expose] def fin2EquivBool : Fin 2 ≃ Bool where
  toFun k := k == 1
  invFun b := if b then 1 else 0
  left_inv k := by fin_cases k <;> rfl
  right_inv b := by cases b <;> rfl

/-- Single-bit encoding of `Fin 2`. -/
@[expose] def encFin2 : Fin 2 ↪ List Bool :=
  fin2EquivBool.toEmbedding.trans encBool

/-- Total polynomial-time decoder for `encFin2`. -/
@[expose] def decFin2 : Decoder encFin2 :=
  Decoder.bool.mapEquiv fin2EquivBool

/-- Public parameters returned by `MSKEOp.getParams`. -/
@[ext]
structure MSKEPublic (F : PrimeOrderGroupFamily) where
  /-- Public group description. -/
  groupParameters : F.Desc
  /-- Alice's long-term public key. -/
  pkAlice : List Bool
  /-- Bob's long-term public key. -/
  pkBob : List Bool

/-- Framing encoding of `MSKEPublic F`. -/
enc_structure encMSKEPublic (F : PrimeOrderGroupFamily) : MSKEPublic F where
  groupParameters : F.encDesc, pkAlice : encBits, pkBob : encBits

/-- Query payload selecting `(role, stage)` for `revealStage` and `testStage`. -/
@[ext]
structure MSKEStageQuery where
  /-- Target party role. -/
  role : Role
  /-- Target stage (`0` or `1`). -/
  stage : Fin 2
  deriving DecidableEq, Repr

/-- Framing encoding and total decoder for `MSKEStageQuery`. -/
dec_structure encMSKEStageQuery decMSKEStageQuery : MSKEStageQuery where
  role : decRole, stage : decFin2

/-- Reply payload for `sendStage0Respond` and `sendStage1Respond`. -/
@[ext]
structure MSKERespondReply where
  /-- Outgoing responder wire message (empty on rejection). -/
  msg : List Bool
  /-- Whether the responder accepted. -/
  accepted : Bool
  deriving DecidableEq, Repr

/-- Framing encoding and total decoder for `MSKERespondReply`. -/
dec_structure encMSKERespondReply decMSKERespondReply : MSKERespondReply where
  msg : Decoder.bits, accepted : Decoder.bool

/-- Fixed-size challenger state for the active single-session-pair 2-stage MSKE experiment. -/
@[ext]
structure MSKEState where
  /-- Whether Alice initiated Stage 0. -/
  a0Init : Bool := false
  /-- Whether Alice finished Stage 0. -/
  a0Fin : Bool := false
  /-- Alice's Stage 0 ephemeral secret state. -/
  a0Eph : List Bool := []
  /-- Alice's Stage 0 outgoing wire message. -/
  a0Sent : List Bool := []
  /-- Alice's Stage 0 accepted incoming wire message. -/
  a0Recv : List Bool := []
  /-- Alice's Stage 0 derived key. -/
  a0Key : List Bool := []
  /-- Whether either party was corrupted at or before Alice finished Stage 0. -/
  a0CorruptAtAccept : Bool := false
  /-- Whether Bob finished Stage 0. -/
  b0Fin : Bool := false
  /-- Bob's Stage 0 accepted incoming wire message. -/
  b0Recv : List Bool := []
  /-- Bob's Stage 0 outgoing wire message. -/
  b0Sent : List Bool := []
  /-- Bob's Stage 0 derived key. -/
  b0Key : List Bool := []
  /-- Whether either party was corrupted at or before Bob finished Stage 0. -/
  b0CorruptAtAccept : Bool := false
  /-- Whether Alice initiated Stage 1. -/
  a1Init : Bool := false
  /-- Whether Alice finished Stage 1. -/
  a1Fin : Bool := false
  /-- Alice's Stage 1 ephemeral secret state. -/
  a1Eph : List Bool := []
  /-- Alice's Stage 1 outgoing wire message. -/
  a1Sent : List Bool := []
  /-- Alice's Stage 1 accepted incoming wire message. -/
  a1Recv : List Bool := []
  /-- Alice's Stage 1 derived key. -/
  a1Key : List Bool := []
  /-- Whether either party was corrupted at or before Alice finished Stage 1. -/
  a1CorruptAtAccept : Bool := false
  /-- Whether Bob finished Stage 1. -/
  b1Fin : Bool := false
  /-- Bob's Stage 1 accepted incoming wire message. -/
  b1Recv : List Bool := []
  /-- Bob's Stage 1 outgoing wire message. -/
  b1Sent : List Bool := []
  /-- Bob's Stage 1 derived key. -/
  b1Key : List Bool := []
  /-- Whether either party was corrupted at or before Bob finished Stage 1. -/
  b1CorruptAtAccept : Bool := false
  /-- Whether Alice's Stage 0 key was revealed. -/
  revA0 : Bool := false
  /-- Whether Bob's Stage 0 key was revealed. -/
  revB0 : Bool := false
  /-- Whether Alice's Stage 1 key was revealed. -/
  revA1 : Bool := false
  /-- Whether Bob's Stage 1 key was revealed. -/
  revB1 : Bool := false
  /-- Whether Alice's long-term key was corrupted. -/
  corruptA : Bool := false
  /-- Whether Bob's long-term key was corrupted. -/
  corruptB : Bool := false
  /-- Whether a `testStage` challenge succeeded. -/
  tested : Bool := false
  /-- Tested party role. -/
  testRole : Role := .left
  /-- Tested stage (`0` or `1`). -/
  testStage : Fin 2 := 0
  deriving DecidableEq, Repr

/-- Framing encoding of `MSKEState`. -/
enc_structure encMSKEState : MSKEState where
  a0Init : encBool, a0Fin : encBool, a0Eph : encBits, a0Sent : encBits, a0Recv : encBits,
  a0Key : encBits, a0CorruptAtAccept : encBool, b0Fin : encBool, b0Recv : encBits,
  b0Sent : encBits, b0Key : encBits, b0CorruptAtAccept : encBool, a1Init : encBool,
  a1Fin : encBool, a1Eph : encBits, a1Sent : encBits, a1Recv : encBits, a1Key : encBits,
  a1CorruptAtAccept : encBool, b1Fin : encBool, b1Recv : encBits, b1Sent : encBits,
  b1Key : encBits, b1CorruptAtAccept : encBool, revA0 : encBool, revB0 : encBool,
  revA1 : encBool, revB1 : encBool, corruptA : encBool, corruptB : encBool, tested : encBool,
  testRole : encRole, testStage : encFin2

/-- Forward-secret, stage-independent freshness predicate on `MSKEState`: checks that the tested
stage finished, neither party was corrupted before finishing that stage (post-acceptance corruption
is allowed), and neither party had that stage's key revealed (revealing the other stage is allowed).
-/
@[expose] def mskeFreshBool (s : MSKEState) : Bool :=
  if s.testStage == 0 then
    let roleOk := if s.testRole == .left then s.a0Fin else s.b0Fin
    let noEarlyCorrupt := (!s.a0Fin || !s.a0CorruptAtAccept) && (!s.b0Fin || !s.b0CorruptAtAccept)
    roleOk && noEarlyCorrupt && !s.revA0 && !s.revB0
  else
    let roleOk := if s.testRole == .left then s.a1Fin else s.b1Fin
    let noEarlyCorrupt := (!s.a1Fin || !s.a1CorruptAtAccept) && (!s.b1Fin || !s.b1CorruptAtAccept)
    roleOk && noEarlyCorrupt && !s.revA1 && !s.revB1

/-- Stateful challenger for the active 2-stage MSKE experiment (`ideal = false` returns the real
stage key on `testStage`; `ideal = true` returns an independent sample from `P.idealKey d`). -/
@[expose] noncomputable def mskeChallenger {F : PrimeOrderGroupFamily} (P : MSKEProtocol F)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (ideal : Bool) :
    MSKEOp × List Bool → StateT MSKEState PMF (List Bool) :=
  fun (op, req) s =>
    match op with
    | .getParams => PMF.pure (encMSKEPublic F ⟨d, pkA, pkB⟩, s)
    | .sendStage0Init =>
      if s.a0Init then PMF.pure ([], s)
      else
        (ProbComp.eval (P.stage0Init n d pkA pkB skA)).map fun (eph, msg) =>
          (msg, { s with a0Init := true, a0Eph := eph, a0Sent := msg })
    | .sendStage0Respond =>
      if s.b0Fin then PMF.pure (encMSKERespondReply ⟨[], false⟩, s)
      else
        (ProbComp.eval (P.stage0Respond n d pkA pkB skB req)).map fun (msg, key, ok) =>
          if ok then
            (encMSKERespondReply ⟨msg, true⟩,
              { s with
                b0Fin := true, b0Recv := req, b0Sent := msg, b0Key := key,
                b0CorruptAtAccept := s.corruptA || s.corruptB })
          else (encMSKERespondReply ⟨[], false⟩, s)
    | .sendStage0Finish =>
      if !s.a0Init || s.a0Fin then PMF.pure (encBool false, s)
      else
        (ProbComp.eval (P.stage0Finish n d pkA pkB skA s.a0Eph s.a0Sent req)).map fun (key, ok) =>
          if ok then
            (encBool true,
              { s with
                a0Fin := true, a0Recv := req, a0Key := key,
                a0CorruptAtAccept := s.corruptA || s.corruptB })
          else (encBool false, s)
    | .sendStage1Init =>
      if !s.a0Fin || s.a1Init then PMF.pure ([], s)
      else
        (ProbComp.eval (P.stage1Init n d pkA pkB skA s.a0Sent s.a0Recv)).map fun (eph, msg) =>
          (msg, { s with a1Init := true, a1Eph := eph, a1Sent := msg })
    | .sendStage1Respond =>
      if !s.b0Fin || s.b1Fin then PMF.pure (encMSKERespondReply ⟨[], false⟩, s)
      else
        (ProbComp.eval (P.stage1Respond n d pkA pkB skB s.b0Recv s.b0Sent req)).map
          fun (msg, key, ok) =>
            if ok then
              (encMSKERespondReply ⟨msg, true⟩,
                { s with
                  b1Fin := true, b1Recv := req, b1Sent := msg, b1Key := key,
                  b1CorruptAtAccept := s.corruptA || s.corruptB })
            else (encMSKERespondReply ⟨[], false⟩, s)
    | .sendStage1Finish =>
      if !s.a1Init || s.a1Fin then PMF.pure (encBool false, s)
      else
        (ProbComp.eval (P.stage1Finish n d pkA pkB skA s.a0Sent s.a0Recv s.a1Eph s.a1Sent req)).map
          fun (key, ok) =>
            if ok then
              (encBool true,
                { s with
                  a1Fin := true, a1Recv := req, a1Key := key,
                  a1CorruptAtAccept := s.corruptA || s.corruptB })
            else (encBool false, s)
    | .revealStage =>
      let q := decMSKEStageQuery.decode req
      if q.stage == 0 then
        if q.role == .left then
          if s.a0Fin then PMF.pure (s.a0Key, { s with revA0 := true }) else PMF.pure ([], s)
        else
          if s.b0Fin then PMF.pure (s.b0Key, { s with revB0 := true }) else PMF.pure ([], s)
      else
        if q.role == .left then
          if s.a1Fin then PMF.pure (s.a1Key, { s with revA1 := true }) else PMF.pure ([], s)
        else
          if s.b1Fin then PMF.pure (s.b1Key, { s with revB1 := true }) else PMF.pure ([], s)
    | .corrupt =>
      if decRole.decode req == .left then PMF.pure (skA, { s with corruptA := true })
      else PMF.pure (skB, { s with corruptB := true })
    | .testStage =>
      if s.tested then PMF.pure ([], s)
      else
        let q := decMSKEStageQuery.decode req
        let ready :=
          if q.stage == 0 then (if q.role == .left then s.a0Fin else s.b0Fin)
          else (if q.role == .left then s.a1Fin else s.b1Fin)
        let realKey :=
          if q.stage == 0 then (if q.role == .left then s.a0Key else s.b0Key)
          else (if q.role == .left then s.a1Key else s.b1Key)
        if ready then
          let s' := { s with tested := true, testRole := q.role, testStage := q.stage }
          if ideal then (P.idealKey d).map fun k => (encSilentOption encBits (some k), s')
          else PMF.pure (encSilentOption encBits (some realKey), s')
        else PMF.pure ([], s)

/-- Shared real/ideal 2-stage MSKE experiment outputting `b && s.tested && mskeFreshBool s`. -/
@[expose] noncomputable def mskeGame {F : PrimeOrderGroupFamily} (P : MSKEProtocol F)
    (setup : ℕ → PMF F.Desc) (ideal : Bool) (adversary : MSKEAdversary) (n : ℕ) : Game :=
  (setup n).bind fun d =>
    (ProbComp.eval (P.longTermKeyGen n)).bind fun (pkA, skA) =>
      (ProbComp.eval (P.longTermKeyGen n)).bind fun (pkB, skB) =>
        (ProbOracleComp.runWith (mskeChallenger P n d pkA skA pkB skB ideal)
          (adversary n []) {}).map fun out => out.1 && out.2.tested && mskeFreshBool out.2

/-- Real 2-stage MSKE game (`ideal = false`). -/
@[expose] noncomputable def mskeRealGame {F : PrimeOrderGroupFamily} (P : MSKEProtocol F)
    (setup : ℕ → PMF F.Desc) (adversary : MSKEAdversary) (n : ℕ) : Game :=
  mskeGame P setup false adversary n

/-- Ideal 2-stage MSKE game (`ideal = true`). -/
@[expose] noncomputable def mskeIdealGame {F : PrimeOrderGroupFamily} (P : MSKEProtocol F)
    (setup : ℕ → PMF F.Desc) (adversary : MSKEAdversary) (n : ℕ) : Game :=
  mskeGame P setup true adversary n

/-- Distinguishing advantage of `adversary` in the active 2-stage MSKE game, in `ℝ≥0`. -/
@[expose] noncomputable def mskeAdvantage {F : PrimeOrderGroupFamily} (P : MSKEProtocol F)
    (setup : ℕ → PMF F.Desc) (adversary : MSKEAdversary) (n : ℕ) : ℝ≥0 :=
  Game.advantage (mskeRealGame P setup adversary n) (mskeIdealGame P setup adversary n)

/-- Asymptotic 2-stage MSKE security: `mskeRealGame` and `mskeIdealGame` are indistinguishable for
every uniform oracle-PPT adversary. -/
@[expose] def MSKESecure {F : PrimeOrderGroupFamily} (P : MSKEProtocol F)
    (setup : ℕ → PMF F.Desc) : Prop :=
  Game.Indistinguishable (mskeRealGame P setup) (mskeIdealGame P setup)
    (IsOraclePPT encBool)

/-! ### Concrete 2-stage signed ephemeral Diffie–Hellman (`twoStageSignedDH`) -/

/-- Domain separation tags for the 4 signed messages of `twoStageSignedDH`. -/
inductive MSKEAuthTag where
  /-- Stage 0 initiator message tag. -/
  | stage0Init
  /-- Stage 0 responder message tag. -/
  | stage0Respond
  /-- Stage 1 initiator message tag (bound to Alice's Stage 0 share). -/
  | stage1Init
  /-- Stage 1 responder message tag (bound to Bob's Stage 0 share). -/
  | stage1Respond
  deriving DecidableEq, Repr

instance : FinEnum MSKEAuthTag :=
  FinEnum.ofList [.stage0Init, .stage0Respond, .stage1Init, .stage1Respond]
    (by rintro (_ | _ | _ | _) <;> decide)

/-- Signed payload for `twoStageSignedDH`: `bindShare` carries Alice's Stage 0 share `X₀` in
`stage1Init` and Bob's Stage 0 share `Y₀` in `stage1Respond` (empty in Stage 0). -/
@[ext]
structure MSKEAuthPayload where
  /-- Domain separation tag. -/
  tag : MSKEAuthTag
  /-- Alice's long-term public key. -/
  pkA : List Bool
  /-- Bob's long-term public key. -/
  pkB : List Bool
  /-- Stage-0 binding share (`X₀` for `stage1Init`, `Y₀` for `stage1Respond`, `[]` for Stage 0). -/
  bindShare : List Bool
  /-- Initiator DH share for the current stage. -/
  shareA : List Bool
  /-- Responder DH share for the current stage (`[]` in init flows). -/
  shareB : List Bool
  deriving DecidableEq, Repr

/-- Framing encoding of `MSKEAuthPayload`. -/
enc_structure encMSKEAuthPayload : MSKEAuthPayload where
  tag : (encFinEnum MSKEAuthTag), pkA : encBits, pkB : encBits, bindShare : encBits,
  shareA : encBits, shareB : encBits

/-- Wire message `(share, sig)` exchanged in both stages of `twoStageSignedDH`. -/
@[ext]
structure MSKEWireMsg where
  /-- Encoded Diffie–Hellman public share. -/
  share : List Bool
  /-- Long-term signature over the corresponding `MSKEAuthPayload`. -/
  sig : List Bool
  deriving DecidableEq, Repr

/-- Framing encoding and total decoder for `MSKEWireMsg`. -/
dec_structure encMSKEWireMsg decMSKEWireMsg : MSKEWireMsg where
  share : Decoder.bits, sig : Decoder.bits

/-- **Two-stage signed ephemeral Diffie–Hellman (`twoStageSignedDH`)**: Stage 0 establishes an
authenticated forward-secret key `k₀ = (x₀ * y₀) • g`; Stage 1 binds Alice's Stage 0 share `X₀`
into `stage1Init` and Bob's Stage 0 share `Y₀` into `stage1Respond` to establish an independent
forward-secret key `k₁ = (x₁ * y₁) • g`. -/
@[expose] noncomputable def twoStageSignedDH (F : PrimeOrderGroupFamily)
    (S : WordSignatureScheme) : MSKEProtocol F where
  longTermKeyGen n := S.keyGen n
  stage0Init n d pkA pkB skA := do
    let x ← F.sampleExp n d
    let shX := F.smul (d, x, F.encode d (F.generator d))
    let payload := encMSKEAuthPayload ⟨.stage0Init, pkA, pkB, [], shX, []⟩
    let sig ← S.sign skA payload
    pure (encNat x, encMSKEWireMsg ⟨shX, sig⟩)
  stage0Respond n d pkA pkB skB msg1 := do
    let w := decMSKEWireMsg.decode msg1
    let payloadA := encMSKEAuthPayload ⟨.stage0Init, pkA, pkB, [], w.share, []⟩
    if encMSKEWireMsg w == msg1 && S.verify pkA payloadA w.sig then
      let y ← F.sampleExp n d
      let shY := F.smul (d, y, F.encode d (F.generator d))
      let payloadB := encMSKEAuthPayload ⟨.stage0Respond, pkA, pkB, [], w.share, shY⟩
      let sig ← S.sign skB payloadB
      pure (encMSKEWireMsg ⟨shY, sig⟩, F.smul (d, y, w.share), true)
    else pure ([], [], false)
  stage0Finish _ d pkA pkB _ ephA0 msg1 msg2 := do
    let w1 := decMSKEWireMsg.decode msg1
    let w2 := decMSKEWireMsg.decode msg2
    let payloadB := encMSKEAuthPayload ⟨.stage0Respond, pkA, pkB, [], w1.share, w2.share⟩
    if encMSKEWireMsg w2 == msg2 && S.verify pkB payloadB w2.sig then
      pure (F.smul (d, ofBits ephA0, w2.share), true)
    else pure ([], false)
  stage1Init n d pkA pkB skA a0Sent _ := do
    let w0A := decMSKEWireMsg.decode a0Sent
    let x ← F.sampleExp n d
    let shX := F.smul (d, x, F.encode d (F.generator d))
    let payload := encMSKEAuthPayload ⟨.stage1Init, pkA, pkB, w0A.share, shX, []⟩
    let sig ← S.sign skA payload
    pure (encNat x, encMSKEWireMsg ⟨shX, sig⟩)
  stage1Respond n d pkA pkB skB b0Recv b0Sent msg1 := do
    let w0A := decMSKEWireMsg.decode b0Recv
    let w0B := decMSKEWireMsg.decode b0Sent
    let w1 := decMSKEWireMsg.decode msg1
    let payloadA := encMSKEAuthPayload ⟨.stage1Init, pkA, pkB, w0A.share, w1.share, []⟩
    if encMSKEWireMsg w1 == msg1 && S.verify pkA payloadA w1.sig then
      let y ← F.sampleExp n d
      let shY := F.smul (d, y, F.encode d (F.generator d))
      let payloadB := encMSKEAuthPayload ⟨.stage1Respond, pkA, pkB, w0B.share, w1.share, shY⟩
      let sig ← S.sign skB payloadB
      pure (encMSKEWireMsg ⟨shY, sig⟩, F.smul (d, y, w1.share), true)
    else pure ([], [], false)
  stage1Finish _ d pkA pkB _ _ a0Recv ephA1 msg1 msg2 := do
    let w0B := decMSKEWireMsg.decode a0Recv
    let w1 := decMSKEWireMsg.decode msg1
    let w2 := decMSKEWireMsg.decode msg2
    let payloadB := encMSKEAuthPayload ⟨.stage1Respond, pkA, pkB, w0B.share, w1.share, w2.share⟩
    if encMSKEWireMsg w2 == msg2 && S.verify pkB payloadB w2.sig then
      pure (F.smul (d, ofBits ephA1, w2.share), true)
    else pure ([], false)
  idealKey d := (PMF.uniformOfFintype (ZMod (F.order d))).map fun γ =>
    F.encode d (γ • F.generator d)

/-- **Two-stage correctness of `twoStageSignedDH`**: an honest 2-stage run accepts in both stages
and produces matching stage-0 and stage-1 keys `keyA0 = keyB0` and `keyA1 = keyB1`. -/
theorem twoStageSignedDH_correct (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) {pkA skA pkB skB ephA0 msgA0 msgB0 keyB0 keyA0 ephA1 msgA1 msgB1 keyB1
      keyA1 : List Bool} {okB0 okA0 okB1 okA1 : Bool}
    (hKA : (pkA, skA) ∈ (ProbComp.eval ((twoStageSignedDH F S).longTermKeyGen n)).support)
    (hKB : (pkB, skB) ∈ (ProbComp.eval ((twoStageSignedDH F S).longTermKeyGen n)).support)
    (hI0 : (ephA0, msgA0) ∈
      (ProbComp.eval ((twoStageSignedDH F S).stage0Init n d pkA pkB skA)).support)
    (hR0 : (msgB0, keyB0, okB0) ∈
      (ProbComp.eval ((twoStageSignedDH F S).stage0Respond n d pkA pkB skB msgA0)).support)
    (hF0 : (keyA0, okA0) ∈
      (ProbComp.eval
        ((twoStageSignedDH F S).stage0Finish n d pkA pkB skA ephA0 msgA0 msgB0)).support)
    (hI1 : (ephA1, msgA1) ∈
      (ProbComp.eval ((twoStageSignedDH F S).stage1Init n d pkA pkB skA msgA0 msgB0)).support)
    (hR1 : (msgB1, keyB1, okB1) ∈
      (ProbComp.eval
        ((twoStageSignedDH F S).stage1Respond n d pkA pkB skB msgA0 msgB0 msgA1)).support)
    (hF1 : (keyA1, okA1) ∈
      (ProbComp.eval
        ((twoStageSignedDH F S).stage1Finish n d pkA pkB skA msgA0 msgB0
          ephA1 msgA1 msgB1)).support) :
    okB0 = true ∧ okA0 = true ∧ keyA0 = keyB0 ∧ okB1 = true ∧ okA1 = true ∧ keyA1 = keyB1 := by
  simp only [twoStageSignedDH, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff, Prod.mk.injEq] at hI0
  rcases hI0 with ⟨x0, _, sigA0, hsigA0, rfl, rfl⟩
  have hVerA0 : S.verify pkA
      (encMSKEAuthPayload ⟨.stage0Init, pkA, pkB, [], F.smul (d, x0, F.encode d (F.generator d)),
        []⟩) sigA0 = true :=
    S.verify_sign n pkA skA hKA _ sigA0 hsigA0
  simp only [twoStageSignedDH, decMSKEWireMsg.decode_enc, beq_self_eq_true, Bool.true_and, hVerA0,
    ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff, Prod.mk.injEq] at hR0
  rcases hR0 with ⟨y0, _, sigB0, hsigB0, rfl, rfl, rfl⟩
  have hVerB0 : S.verify pkB
      (encMSKEAuthPayload ⟨.stage0Respond, pkA, pkB, [], F.smul (d, x0, F.encode d (F.generator d)),
        F.smul (d, y0, F.encode d (F.generator d))⟩) sigB0 = true :=
    S.verify_sign n pkB skB hKB _ sigB0 hsigB0
  simp only [twoStageSignedDH, decMSKEWireMsg.decode_enc, beq_self_eq_true, Bool.true_and, hVerB0,
    ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hF0
  rcases hF0 with ⟨rfl, rfl⟩
  simp only [twoStageSignedDH, decMSKEWireMsg.decode_enc, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hI1
  rcases hI1 with ⟨x1, _, sigA1, hsigA1, rfl, rfl⟩
  have hVerA1 : S.verify pkA
      (encMSKEAuthPayload ⟨.stage1Init, pkA, pkB, F.smul (d, x0, F.encode d (F.generator d)),
        F.smul (d, x1, F.encode d (F.generator d)), []⟩) sigA1 = true :=
    S.verify_sign n pkA skA hKA _ sigA1 hsigA1
  simp only [twoStageSignedDH, decMSKEWireMsg.decode_enc, beq_self_eq_true, Bool.true_and, hVerA1,
    ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff, Prod.mk.injEq] at hR1
  rcases hR1 with ⟨y1, _, sigB1, hsigB1, rfl, rfl, rfl⟩
  have hVerB1 : S.verify pkB
      (encMSKEAuthPayload ⟨.stage1Respond, pkA, pkB, F.smul (d, y0, F.encode d (F.generator d)),
        F.smul (d, x1, F.encode d (F.generator d)),
        F.smul (d, y1, F.encode d (F.generator d))⟩) sigB1 = true :=
    S.verify_sign n pkB skB hKB _ sigB1 hsigB1
  simp only [twoStageSignedDH, decMSKEWireMsg.decode_enc, beq_self_eq_true, Bool.true_and, hVerB1,
    ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hF1
  rcases hF1 with ⟨rfl, rfl⟩
  have hx0 : ofBits (encNat x0) = x0 := Decoder.nat.decode_enc x0
  have hx1 : ofBits (encNat x1) = x1 := Decoder.nat.decode_enc x1
  rw [hx0, hx1]
  refine ⟨rfl, rfl, ?_, rfl, rfl, ?_⟩ <;>
    simp only [F.smul_encode, smul_smul, mul_comm]

end Cslib.Crypto.Protocols.AKE
