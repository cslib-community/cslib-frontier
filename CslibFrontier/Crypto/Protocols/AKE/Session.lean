/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.AuthenticatedKeyExchange.Protocol
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure

/-!
# Authenticated key exchange: sessions, partnering, compromises, and freshness

Shared session-layer abstractions for authenticated key exchange (AKE) security models
(Bellare–Rogaway BR93, Canetti–Krawczyk / extended-CK eCK, and Fischlin–Günther multi-stage key
exchange MSKE; mathematical background context: M. Bellare and P. Rogaway, *Entity Authentication
and Key Distribution*, CRYPTO 1993; R. Canetti and H. Krawczyk, *Analysis of Key-Exchange
Protocols and Their Use for Building Secure Channels*, EUROCRYPT 2001; B. LaMacchia, K. Lauter,
and A. Mityagin, *Stronger Security of Authenticated Key Exchange*, ProvSec 2007; M. Fischlin and
F. Günther, *Multi-Stage Key Exchange and the Case of Google's QUIC Protocol*, CCS 2014; and
[BonehShoup2023], §21.9, pp. 885–888).

Reuses `Cslib.Crypto.AKE.Role` (initiator `.left` / responder `.right`) and `Cslib.Crypto.AKE.Phase`
(`.running`, `.aborted`, `.finished`) from
`CslibFrontier.Crypto.Computational.AuthenticatedKeyExchange.Protocol`. All domain records are
documented `structure`s with explicit framing encodings via `enc_structure` and a 4-tier
`simp` / `scoped grind` automation API.

## Main definitions

* `Cslib.Crypto.Protocols.AKE.flipRole`: role involution swapping `.left` and `.right`.
* `Cslib.Crypto.Protocols.AKE.SessionHandle`, `Cslib.Crypto.Protocols.AKE.encSessionHandle`:
  party-indexed local session identifier `(owner, index)`.
* `Cslib.Crypto.Protocols.AKE.Transcript`, `Cslib.Crypto.Protocols.AKE.encTranscript`:
  role-normalized ordered message flows `(initiatorMsgs, responderMsgs)`.
* `Cslib.Crypto.Protocols.AKE.SessionId`, `Cslib.Crypto.Protocols.AKE.encSessionId`:
  canonical role-normalized session identifier binding initiator, responder, and transcript.
* `Cslib.Crypto.Protocols.AKE.SessionState`: execution state of one AKE session instance.
* `Cslib.Crypto.Protocols.AKE.MatchingConversations`, `Cslib.Crypto.Protocols.AKE.ArePartners`,
  `Cslib.Crypto.Protocols.AKE.SameSessionId`, `Cslib.Crypto.Protocols.AKE.UniqueSessionIds`,
  `Cslib.Crypto.Protocols.AKE.HasPartner`: matching conversations, symmetric partnering, and
  session-ID equivalence.
* `Cslib.Crypto.Protocols.AKE.Corrupt`, `Cslib.Crypto.Protocols.AKE.Reveal`,
  `Cslib.Crypto.Protocols.AKE.EphemeralReveal`, `Cslib.Crypto.Protocols.AKE.Send`,
  `Cslib.Crypto.Protocols.AKE.Test`, `Cslib.Crypto.Protocols.AKE.CompromiseRecord`:
  structured adversary query and compromise records with step timestamps.
* `Cslib.Crypto.Protocols.AKE.BR93Fresh`, `Cslib.Crypto.Protocols.AKE.ForwardSecretFresh`:
  generic timeless and forward-secret session freshness predicates.
* `Cslib.Crypto.Protocols.AKE.KeyConfirmed`: explicit key confirmation between partnered sessions.

## Main results

* `Cslib.Crypto.Protocols.AKE.MatchingConversations.symm`,
  `Cslib.Crypto.Protocols.AKE.MatchingConversations.irrefl`: symmetry and irreflexivity of
  matching conversations.
* `Cslib.Crypto.Protocols.AKE.ArePartners.symm`,
  `Cslib.Crypto.Protocols.AKE.ArePartners.irrefl`,
  `Cslib.Crypto.Protocols.AKE.arePartners_iff_sessionId_eq`,
  `Cslib.Crypto.Protocols.AKE.ArePartners.unique`: symmetry, irreflexivity, canonical `SessionId`
  characterization, and partner uniqueness under `UniqueSessionIds`.
* `Cslib.Crypto.Protocols.AKE.SameSessionId.refl`, `.symm`, `.trans`: equivalence relation on
  sessions sharing a canonical `SessionId`.
* `Cslib.Crypto.Protocols.AKE.BR93Fresh.forwardSecretFresh`,
  `Cslib.Crypto.Protocols.AKE.ForwardSecretFresh.post_accept_corrupt`: freshness implication and
  post-acceptance corruption preservation.
* `Cslib.Crypto.Protocols.AKE.KeyConfirmed.symm`,
  `Cslib.Crypto.Protocols.AKE.KeyConfirmed.exists_key`,
  `Cslib.Crypto.Protocols.AKE.KeyConfirmed.of_sessionId_key`: key-confirmation symmetry and
  matching-session correctness when derived keys depend only on `SessionId`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Section 21.9, pp. 885–888.
-/

public section

namespace Cslib.Crypto.Protocols.AKE

open Cslib.Crypto.AKE Turing.MultiTapeTM

/-! ### Role involution -/

/-- Swap an AKE session role between initiator (`.left`) and responder (`.right`). -/
@[expose] def flipRole : Role → Role
  | .left => .right
  | .right => .left

/-- Flipping `.left` yields `.right`. -/
@[simp, scoped grind =] theorem flipRole_left : flipRole .left = .right := rfl

/-- Flipping `.right` yields `.left`. -/
@[simp, scoped grind =] theorem flipRole_right : flipRole .right = .left := rfl

/-- `flipRole` is an involution. -/
@[simp, scoped grind =] theorem flipRole_flipRole (r : Role) : flipRole (flipRole r) = r := by
  cases r <;> rfl

/-- No role equals its own flip. -/
@[simp] theorem flipRole_ne_self (r : Role) : flipRole r ≠ r := by
  cases r <;> decide

/-- No role equals its own flip (symmetric orientation). -/
@[simp] theorem self_ne_flipRole (r : Role) : r ≠ flipRole r := by
  cases r <;> decide

scoped grind_pattern flipRole_ne_self => flipRole r

/-- Two roles are distinct if and only if one is the flip of the other. -/
theorem role_ne_iff_eq_flipRole {r₁ r₂ : Role} : r₁ ≠ r₂ ↔ r₁ = flipRole r₂ := by
  cases r₁ <;> cases r₂ <;> decide

/-- `flipRole` is injective. -/
theorem flipRole_injective : Function.Injective flipRole := by
  intro r₁ r₂ h
  cases r₁ <;> cases r₂ <;> simp_all

/-- Equivalence between `Role` and `Bool` mapping `.left` to `false` and `.right` to `true`. -/
@[expose] def roleEquivBool : Role ≃ Bool where
  toFun
    | .left => false
    | .right => true
  invFun
    | false => .left
    | true => .right
  left_inv r := by cases r <;> rfl
  right_inv b := by cases b <;> rfl

/-- Single-bit encoding of `Role` (`.left ↦ [false]`, `.right ↦ [true]`). -/
@[expose] def encRole : Role ↪ List Bool :=
  roleEquivBool.toEmbedding.trans encBool

/-- Total polynomial-time decoder for `encRole`. -/
@[expose] def decRole : Decoder encRole :=
  Decoder.bool.mapEquiv roleEquivBool

/-- `encRole .left` is `[false]`. -/
@[simp, scoped grind =] theorem encRole_left : encRole .left = [false] := rfl

/-- `encRole .right` is `[true]`. -/
@[simp, scoped grind =] theorem encRole_right : encRole .right = [true] := rfl

/-- `decRole` inverts `encRole`. -/
@[simp, scoped grind =] theorem decRole_encRole (r : Role) : decRole.decode (encRole r) = r :=
  decRole.decode_enc r

/-! ### Session handles, transcripts, session IDs, and session states -/

/-- Unique local handle identifying a session owned by `owner` at local counter `index`. -/
@[ext]
structure SessionHandle (Party : Type) where
  /-- Identity of the party owning this session. -/
  owner : Party
  /-- Local session index at `owner`. -/
  index : ℕ
  deriving DecidableEq, Repr

/-- Framing encoding of `SessionHandle` as `(owner, index)` with unary `index`. -/
enc_structure encSessionHandle (Party : Type) (eParty : Party ↪ List Bool) :
    SessionHandle Party where
  owner : eParty, index : encUnary

/-- Role-normalized ordered protocol transcript separating initiator and responder flows. -/
@[ext]
structure Transcript (Msg : Type) where
  /-- Ordered messages sent by the initiator (`.left`). -/
  initiatorMsgs : List Msg
  /-- Ordered messages sent by the responder (`.right`). -/
  responderMsgs : List Msg
  deriving DecidableEq, Repr

/-- Framing encoding of `Transcript` as `(initiatorMsgs, responderMsgs)`. -/
enc_structure encTranscript (Msg : Type) (eMsg : Msg ↪ List Bool) : Transcript Msg where
  initiatorMsgs : (encList eMsg), responderMsgs : (encList eMsg)

/-- Canonical role-normalized session identifier binding initiator identity, responder identity,
and ordered protocol transcript. -/
@[ext]
structure SessionId (Party Msg : Type) where
  /-- Identity of the initiating (`.left`) party. -/
  initiator : Party
  /-- Identity of the responding (`.right`) party. -/
  responder : Party
  /-- Ordered initiator and responder message flows. -/
  transcript : Transcript Msg
  deriving DecidableEq, Repr

/-- Framing encoding of `SessionId` as `(initiator, responder, transcript)`. -/
enc_structure encSessionId (Party : Type) (eParty : Party ↪ List Bool)
    (Msg : Type) (eMsg : Msg ↪ List Bool) : SessionId Party Msg where
  initiator : eParty, responder : eParty, transcript : (encTranscript Msg eMsg)

/-- Execution state of a single authenticated key exchange session instance. -/
@[ext]
structure SessionState (Party Msg Key : Type) where
  /-- Unique local handle `(owner, index)` of this session. -/
  handle : SessionHandle Party
  /-- Intended communication partner identity. -/
  peer : Party
  /-- Role played by this session (`.left` initiator or `.right` responder). -/
  role : Role
  /-- Current execution status (`.running`, `.aborted`, or `.finished`). -/
  phase : Phase
  /-- Ordered list of outgoing protocol messages sent by this session. -/
  sent : List Msg
  /-- Ordered list of incoming protocol messages received by this session. -/
  received : List Msg
  /-- Derived session key once the session finishes (`none` while running or aborted). -/
  sessionKey : Option Key
  /-- Whether explicit key confirmation succeeded for this session. -/
  confirmed : Bool := false
  deriving DecidableEq, Repr

namespace SessionState

variable {Party Msg Key : Type}

/-- Owning party identity of a session (`s.handle.owner`). -/
@[expose] def owner (s : SessionState Party Msg Key) : Party :=
  s.handle.owner

/-- `SessionState.owner` unfolds to `s.handle.owner`. -/
@[simp, scoped grind =] theorem owner_eq (s : SessionState Party Msg Key) :
    s.owner = s.handle.owner := rfl

/-- Role-normalized transcript of `s`: initiator's `sent`/`received` map directly, while
responder's `received`/`sent` swap to match the initiator's ordering. -/
@[expose] def transcript (s : SessionState Party Msg Key) : Transcript Msg :=
  match s.role with
  | .left => ⟨s.sent, s.received⟩
  | .right => ⟨s.received, s.sent⟩

/-- Canonical `SessionId` of `s`, ordering `(initiator, responder)` by role. -/
@[expose] def sessionId (s : SessionState Party Msg Key) : SessionId Party Msg :=
  match s.role with
  | .left => ⟨s.handle.owner, s.peer, s.transcript⟩
  | .right => ⟨s.peer, s.handle.owner, s.transcript⟩

/-- Role-normalized transcript of an initiator (`.left`) session. -/
@[simp, scoped grind =] theorem transcript_of_left {s : SessionState Party Msg Key}
    (h : s.role = .left) : s.transcript = ⟨s.sent, s.received⟩ := by
  simp [transcript, h]

/-- Role-normalized transcript of a responder (`.right`) session. -/
@[simp, scoped grind =] theorem transcript_of_right {s : SessionState Party Msg Key}
    (h : s.role = .right) : s.transcript = ⟨s.received, s.sent⟩ := by
  simp [transcript, h]

/-- Canonical `SessionId` of an initiator (`.left`) session. -/
@[simp, scoped grind =] theorem sessionId_of_left {s : SessionState Party Msg Key}
    (h : s.role = .left) :
    s.sessionId = ⟨s.handle.owner, s.peer, ⟨s.sent, s.received⟩⟩ := by
  simp [sessionId, transcript, h]

/-- Canonical `SessionId` of a responder (`.right`) session. -/
@[simp, scoped grind =] theorem sessionId_of_right {s : SessionState Party Msg Key}
    (h : s.role = .right) :
    s.sessionId = ⟨s.peer, s.handle.owner, ⟨s.received, s.sent⟩⟩ := by
  simp [sessionId, transcript, h]

end SessionState

/-! ### Matching conversations, symmetric partnering, and session-ID equivalence -/

/-- Two sessions have matching conversations when they hold opposite roles and every message sent
by one equals the corresponding message received by the other. -/
structure MatchingConversations {Party Msg Key : Type}
    (s₁ s₂ : SessionState Party Msg Key) : Prop where
  /-- The two sessions play opposite roles. -/
  role_eq : s₁.role = flipRole s₂.role
  /-- Messages sent by `s₁` match messages received by `s₂`. -/
  sent_eq_received : s₁.sent = s₂.received
  /-- Messages received by `s₁` match messages sent by `s₂`. -/
  received_eq_sent : s₁.received = s₂.sent

/-- Unfold `MatchingConversations` into its three conjuncts. -/
theorem matchingConversations_iff {Party Msg Key : Type}
    (s₁ s₂ : SessionState Party Msg Key) :
    MatchingConversations s₁ s₂ ↔
      s₁.role = flipRole s₂.role ∧ s₁.sent = s₂.received ∧ s₁.received = s₂.sent :=
  ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩

instance {Party Msg Key : Type} [DecidableEq Msg] (s₁ s₂ : SessionState Party Msg Key) :
    Decidable (MatchingConversations s₁ s₂) :=
  decidable_of_iff _ (matchingConversations_iff s₁ s₂).symm

/-- `MatchingConversations` is symmetric. -/
theorem MatchingConversations.symm {Party Msg Key : Type}
    {s₁ s₂ : SessionState Party Msg Key} (h : MatchingConversations s₁ s₂) :
    MatchingConversations s₂ s₁ where
  role_eq := by rw [h.role_eq, flipRole_flipRole]
  sent_eq_received := h.received_eq_sent.symm
  received_eq_sent := h.sent_eq_received.symm

/-- No session has a matching conversation with itself (roles must be opposite). -/
@[simp] theorem MatchingConversations.irrefl {Party Msg Key : Type}
    (s : SessionState Party Msg Key) : ¬ MatchingConversations s s :=
  fun h => self_ne_flipRole s.role h.role_eq

/-- Sessions with matching conversations produce identical role-normalized transcripts. -/
theorem MatchingConversations.transcript_eq {Party Msg Key : Type}
    {s₁ s₂ : SessionState Party Msg Key} (h : MatchingConversations s₁ s₂) :
    s₁.transcript = s₂.transcript := by
  cases hr : s₂.role <;> simp [h.role_eq, hr, h.sent_eq_received, h.received_eq_sent]

/-- Two sessions are partners when both have finished, each names the other's owning party as its
intended peer, and their conversations match. -/
structure ArePartners {Party Msg Key : Type}
    (s₁ s₂ : SessionState Party Msg Key) : Prop where
  /-- The first session has finished. -/
  left_finished : s₁.phase = .finished
  /-- The second session has finished. -/
  right_finished : s₂.phase = .finished
  /-- The first session's owner is the second session's intended peer. -/
  owner_left_eq_peer_right : s₁.handle.owner = s₂.peer
  /-- The second session's owner is the first session's intended peer. -/
  owner_right_eq_peer_left : s₂.handle.owner = s₁.peer
  /-- The two sessions have matching conversations. -/
  matching : MatchingConversations s₁ s₂

/-- Unfold `ArePartners` into its field equalities. -/
theorem arePartners_iff {Party Msg Key : Type} (s₁ s₂ : SessionState Party Msg Key) :
    ArePartners s₁ s₂ ↔
      s₁.phase = .finished ∧ s₂.phase = .finished ∧
        s₁.handle.owner = s₂.peer ∧ s₂.handle.owner = s₁.peer ∧
        MatchingConversations s₁ s₂ :=
  ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩⟩

instance {Party Msg Key : Type} [DecidableEq Party] [DecidableEq Msg]
    (s₁ s₂ : SessionState Party Msg Key) : Decidable (ArePartners s₁ s₂) :=
  decidable_of_iff _ (arePartners_iff s₁ s₂).symm

/-- `ArePartners` is symmetric. -/
theorem ArePartners.symm {Party Msg Key : Type}
    {s₁ s₂ : SessionState Party Msg Key} (h : ArePartners s₁ s₂) :
    ArePartners s₂ s₁ where
  left_finished := h.right_finished
  right_finished := h.left_finished
  owner_left_eq_peer_right := h.owner_right_eq_peer_left
  owner_right_eq_peer_left := h.owner_left_eq_peer_right
  matching := h.matching.symm

/-- Symmetry of `ArePartners` as an equivalence. -/
theorem arePartners_comm {Party Msg Key : Type} (s₁ s₂ : SessionState Party Msg Key) :
    ArePartners s₁ s₂ ↔ ArePartners s₂ s₁ :=
  ⟨ArePartners.symm, ArePartners.symm⟩

/-- No session is its own partner. -/
@[simp] theorem ArePartners.irrefl {Party Msg Key : Type}
    (s : SessionState Party Msg Key) : ¬ ArePartners s s :=
  fun h => h.matching.irrefl

/-- Partnered sessions have opposite roles. -/
theorem ArePartners.role_ne {Party Msg Key : Type}
    {s₁ s₂ : SessionState Party Msg Key} (h : ArePartners s₁ s₂) :
    s₁.role ≠ s₂.role :=
  role_ne_iff_eq_flipRole.mpr h.matching.role_eq

/-- Partnered sessions have identical canonical `SessionId`s. -/
theorem ArePartners.sessionId_eq {Party Msg Key : Type}
    {s₁ s₂ : SessionState Party Msg Key} (h : ArePartners s₁ s₂) :
    s₁.sessionId = s₂.sessionId := by
  cases hr : s₂.role <;>
    simp [h.matching.role_eq, hr, h.owner_left_eq_peer_right, h.owner_right_eq_peer_left,
      h.matching.sent_eq_received, h.matching.received_eq_sent]

scoped grind_pattern ArePartners.sessionId_eq => ArePartners s₁ s₂

/-- Partnering is equivalent to both sessions being finished, having opposite roles, and sharing
the same canonical `SessionId`. -/
theorem arePartners_iff_sessionId_eq {Party Msg Key : Type}
    (s₁ s₂ : SessionState Party Msg Key) :
    ArePartners s₁ s₂ ↔
      s₁.phase = .finished ∧ s₂.phase = .finished ∧
        s₁.role = flipRole s₂.role ∧ s₁.sessionId = s₂.sessionId := by
  constructor
  · intro h
    exact ⟨h.left_finished, h.right_finished, h.matching.role_eq, h.sessionId_eq⟩
  · rintro ⟨hf₁, hf₂, hr, hsid⟩
    cases hr₂ : s₂.role with
    | left =>
      rw [hr₂, flipRole_left] at hr
      rw [SessionState.sessionId_of_right hr, SessionState.sessionId_of_left hr₂] at hsid
      simp only [SessionId.mk.injEq, Transcript.mk.injEq] at hsid
      obtain ⟨hp1, hp2, hm1, hm2⟩ := hsid
      exact ⟨hf₁, hf₂, hp2, hp1.symm, ⟨by rw [hr, hr₂, flipRole_left], hm2, hm1⟩⟩
    | right =>
      rw [hr₂, flipRole_right] at hr
      rw [SessionState.sessionId_of_left hr, SessionState.sessionId_of_right hr₂] at hsid
      simp only [SessionId.mk.injEq, Transcript.mk.injEq] at hsid
      obtain ⟨hp1, hp2, hm1, hm2⟩ := hsid
      exact ⟨hf₁, hf₂, hp1, hp2.symm, ⟨by rw [hr, hr₂, flipRole_right], hm1, hm2⟩⟩

/-- Reflexive, symmetric, and transitive relation of sharing the same canonical `SessionId`. -/
@[expose] def SameSessionId {Party Msg Key : Type}
    (s₁ s₂ : SessionState Party Msg Key) : Prop :=
  s₁.sessionId = s₂.sessionId

/-- Unfold `SameSessionId` into equality of canonical session identifiers. -/
@[simp, scoped grind =] theorem sameSessionId_iff {Party Msg Key : Type}
    (s₁ s₂ : SessionState Party Msg Key) :
    SameSessionId s₁ s₂ ↔ s₁.sessionId = s₂.sessionId := Iff.rfl

/-- Every session shares its own canonical `SessionId` (reflexivity). -/
theorem SameSessionId.refl {Party Msg Key : Type}
    (s : SessionState Party Msg Key) : SameSessionId s s := rfl

/-- `SameSessionId` is symmetric. -/
theorem SameSessionId.symm {Party Msg Key : Type}
    {s₁ s₂ : SessionState Party Msg Key} (h : SameSessionId s₁ s₂) :
    SameSessionId s₂ s₁ := Eq.symm h

/-- `SameSessionId` is transitive. -/
theorem SameSessionId.trans {Party Msg Key : Type}
    {s₁ s₂ s₃ : SessionState Party Msg Key}
    (h₁ : SameSessionId s₁ s₂) (h₂ : SameSessionId s₂ s₃) :
    SameSessionId s₁ s₃ := Eq.trans h₁ h₂

/-- A session table has unique same-role session IDs when no two distinct finished sessions of the
same role share a canonical `SessionId`. -/
@[expose] def UniqueSessionIds {Party Msg Key : Type}
    (sessions : List (SessionState Party Msg Key)) : Prop :=
  ∀ s₁ ∈ sessions, ∀ s₂ ∈ sessions,
    s₁.phase = .finished → s₂.phase = .finished →
      s₁.role = s₂.role → s₁.sessionId = s₂.sessionId → s₁ = s₂

/-- **Partner uniqueness**: under `UniqueSessionIds`, a session has at most one partner in
`sessions`. -/
theorem ArePartners.unique {Party Msg Key : Type}
    {sessions : List (SessionState Party Msg Key)} (huniq : UniqueSessionIds sessions)
    {s p₁ p₂ : SessionState Party Msg Key}
    (hp₁ : p₁ ∈ sessions) (hp₂ : p₂ ∈ sessions)
    (h₁ : ArePartners s p₁) (h₂ : ArePartners s p₂) : p₁ = p₂ :=
  huniq p₁ hp₁ p₂ hp₂ h₁.right_finished h₂.right_finished
    (flipRole_injective (h₁.matching.role_eq.symm.trans h₂.matching.role_eq))
    (h₁.sessionId_eq.symm.trans h₂.sessionId_eq)

/-- Whether session `s` has at least one matching partner in `sessions`. -/
@[expose] def HasPartner {Party Msg Key : Type}
    (sessions : List (SessionState Party Msg Key)) (s : SessionState Party Msg Key) : Prop :=
  ∃ p ∈ sessions, ArePartners s p

instance {Party Msg Key : Type} [DecidableEq Party] [DecidableEq Msg]
    (sessions : List (SessionState Party Msg Key)) (s : SessionState Party Msg Key) :
    Decidable (HasPartner sessions s) :=
  inferInstanceAs (Decidable (∃ p ∈ sessions, ArePartners s p))

/-- No session has a partner in the empty session table. -/
@[simp] theorem not_hasPartner_nil {Party Msg Key : Type}
    (s : SessionState Party Msg Key) : ¬ HasPartner ([] : List (SessionState Party Msg Key)) s := by
  simp [HasPartner]

/-- Characterization of `HasPartner` on the empty session table for `grind`. -/
@[scoped grind =] theorem hasPartner_nil_iff {Party Msg Key : Type}
    (s : SessionState Party Msg Key) :
    HasPartner ([] : List (SessionState Party Msg Key)) s ↔ False := by
  simp [HasPartner]

/-! ### Compromise and oracle query records -/

/-- Record of a long-term key corruption query against `party` at query step `step`. -/
@[ext]
structure Corrupt (Party : Type) where
  /-- Party whose long-term secret key was corrupted. -/
  party : Party
  /-- Monotone query step index at which the corruption occurred. -/
  step : ℕ := 0
  deriving DecidableEq, Repr

/-- Record of a session-key reveal query against session `target` at query step `step`. -/
@[ext]
structure Reveal (Party : Type) where
  /-- Handle of the session whose session key was revealed. -/
  target : SessionHandle Party
  /-- Monotone query step index at which the reveal occurred. -/
  step : ℕ := 0
  deriving DecidableEq, Repr

/-- Record of an ephemeral-key / session-state reveal query against `target` at step `step`. -/
@[ext]
structure EphemeralReveal (Party : Type) where
  /-- Handle of the session whose ephemeral secret state was revealed. -/
  target : SessionHandle Party
  /-- Monotone query step index at which the ephemeral reveal occurred. -/
  step : ℕ := 0
  deriving DecidableEq, Repr

/-- Record of an active network `Send` query delivering `message` to `target` at step `step`. -/
@[ext]
structure Send (Party Msg : Type) where
  /-- Handle of the session receiving the message. -/
  target : SessionHandle Party
  /-- Delivered protocol message payload. -/
  message : Msg
  /-- Monotone query step index at which the delivery occurred. -/
  step : ℕ := 0
  deriving DecidableEq, Repr

/-- Record of a `Test` challenge query issued against session `target` at step `step`. -/
@[ext]
structure Test (Party : Type) where
  /-- Handle of the challenged session. -/
  target : SessionHandle Party
  /-- Monotone query step index at which the challenge occurred. -/
  step : ℕ := 0
  deriving DecidableEq, Repr

/-- Aggregate compromise log tracking long-term corruptions, session-key reveals, and ephemeral
state reveals across an AKE execution. -/
@[ext]
structure CompromiseRecord (Party : Type) where
  /-- Long-term corruption queries performed so far. -/
  corrupted : List (Corrupt Party) := []
  /-- Session-key reveal queries performed so far. -/
  revealed : List (Reveal Party) := []
  /-- Ephemeral-key reveal queries performed so far. -/
  ephemeralRevealed : List (EphemeralReveal Party) := []
  deriving DecidableEq, Repr

namespace CompromiseRecord

variable {Party : Type}

/-- Empty compromise record with no corruptions or reveals. -/
@[expose] def empty : CompromiseRecord Party := ⟨[], [], []⟩

/-- Record a long-term corruption of `party` at `step`. -/
@[expose] def recordCorrupt (rec : CompromiseRecord Party) (party : Party) (step : ℕ := 0) :
    CompromiseRecord Party :=
  { rec with corrupted := ⟨party, step⟩ :: rec.corrupted }

/-- Record a session-key reveal of `target` at `step`. -/
@[expose] def recordReveal (rec : CompromiseRecord Party) (target : SessionHandle Party)
    (step : ℕ := 0) : CompromiseRecord Party :=
  { rec with revealed := ⟨target, step⟩ :: rec.revealed }

/-- Record an ephemeral-key reveal of `target` at `step`. -/
@[expose] def recordEphemeralReveal (rec : CompromiseRecord Party) (target : SessionHandle Party)
    (step : ℕ := 0) : CompromiseRecord Party :=
  { rec with ephemeralRevealed := ⟨target, step⟩ :: rec.ephemeralRevealed }

/-- Whether `party` was corrupted at any step. -/
@[expose] def isCorrupted (rec : CompromiseRecord Party) (party : Party) : Prop :=
  ∃ c ∈ rec.corrupted, c.party = party

/-- Whether `party` was corrupted at or before query step `t`. -/
@[expose] def isCorruptedBefore (rec : CompromiseRecord Party) (party : Party) (t : ℕ) : Prop :=
  ∃ c ∈ rec.corrupted, c.party = party ∧ c.step ≤ t

/-- Whether session `target` had its session key revealed. -/
@[expose] def isRevealed (rec : CompromiseRecord Party) (target : SessionHandle Party) : Prop :=
  ∃ r ∈ rec.revealed, r.target = target

/-- Whether session `target` had its ephemeral secret state revealed. -/
@[expose] def isEphemeralRevealed (rec : CompromiseRecord Party)
    (target : SessionHandle Party) : Prop :=
  ∃ e ∈ rec.ephemeralRevealed, e.target = target

instance [DecidableEq Party] (rec : CompromiseRecord Party) (party : Party) :
    Decidable (rec.isCorrupted party) :=
  inferInstanceAs (Decidable (∃ c ∈ rec.corrupted, c.party = party))

instance [DecidableEq Party] (rec : CompromiseRecord Party) (party : Party) (t : ℕ) :
    Decidable (rec.isCorruptedBefore party t) :=
  inferInstanceAs (Decidable (∃ c ∈ rec.corrupted, c.party = party ∧ c.step ≤ t))

instance [DecidableEq Party] (rec : CompromiseRecord Party) (target : SessionHandle Party) :
    Decidable (rec.isRevealed target) :=
  inferInstanceAs (Decidable (∃ r ∈ rec.revealed, r.target = target))

instance [DecidableEq Party] (rec : CompromiseRecord Party) (target : SessionHandle Party) :
    Decidable (rec.isEphemeralRevealed target) :=
  inferInstanceAs (Decidable (∃ e ∈ rec.ephemeralRevealed, e.target = target))

/-- No party is corrupted in `empty`. -/
@[simp] theorem not_isCorrupted_empty (party : Party) :
    ¬ (empty : CompromiseRecord Party).isCorrupted party := by
  simp [empty, isCorrupted]

/-- No party is corrupted before `t` in `empty`. -/
@[simp] theorem not_isCorruptedBefore_empty (party : Party) (t : ℕ) :
    ¬ (empty : CompromiseRecord Party).isCorruptedBefore party t := by
  simp [empty, isCorruptedBefore]

/-- No session is revealed in `empty`. -/
@[simp] theorem not_isRevealed_empty (target : SessionHandle Party) :
    ¬ (empty : CompromiseRecord Party).isRevealed target := by
  simp [empty, isRevealed]

/-- No session is ephemeral-revealed in `empty`. -/
@[simp] theorem not_isEphemeralRevealed_empty (target : SessionHandle Party) :
    ¬ (empty : CompromiseRecord Party).isEphemeralRevealed target := by
  simp [empty, isEphemeralRevealed]

/-- `empty` corruption normal form for `grind`. -/
@[scoped grind =] theorem isCorrupted_empty_iff (party : Party) :
    (empty : CompromiseRecord Party).isCorrupted party ↔ False := by
  simp

/-- `empty` time-bounded corruption normal form for `grind`. -/
@[scoped grind =] theorem isCorruptedBefore_empty_iff (party : Party) (t : ℕ) :
    (empty : CompromiseRecord Party).isCorruptedBefore party t ↔ False := by
  simp

/-- `empty` session-key reveal normal form for `grind`. -/
@[scoped grind =] theorem isRevealed_empty_iff (target : SessionHandle Party) :
    (empty : CompromiseRecord Party).isRevealed target ↔ False := by
  simp

/-- `empty` ephemeral reveal normal form for `grind`. -/
@[scoped grind =] theorem isEphemeralRevealed_empty_iff (target : SessionHandle Party) :
    (empty : CompromiseRecord Party).isEphemeralRevealed target ↔ False := by
  simp

/-- Corruption predicate after `recordCorrupt`. -/
@[simp, scoped grind =] theorem isCorrupted_recordCorrupt (rec : CompromiseRecord Party)
    (p q : Party) (step : ℕ) :
    (rec.recordCorrupt p step).isCorrupted q ↔ p = q ∨ rec.isCorrupted q := by
  simp [recordCorrupt, isCorrupted]

/-- Time-bounded corruption predicate after `recordCorrupt`. -/
@[simp, scoped grind =] theorem isCorruptedBefore_recordCorrupt (rec : CompromiseRecord Party)
    (p q : Party) (step t : ℕ) :
    (rec.recordCorrupt p step).isCorruptedBefore q t ↔
      (p = q ∧ step ≤ t) ∨ rec.isCorruptedBefore q t := by
  simp [recordCorrupt, isCorruptedBefore]

/-- `recordCorrupt` does not affect session-key reveals. -/
@[simp, scoped grind =] theorem isRevealed_recordCorrupt (rec : CompromiseRecord Party)
    (p : Party) (step : ℕ) (h : SessionHandle Party) :
    (rec.recordCorrupt p step).isRevealed h ↔ rec.isRevealed h := by
  simp [recordCorrupt, isRevealed]

/-- `recordCorrupt` does not affect ephemeral-key reveals. -/
@[simp, scoped grind =] theorem isEphemeralRevealed_recordCorrupt (rec : CompromiseRecord Party)
    (p : Party) (step : ℕ) (h : SessionHandle Party) :
    (rec.recordCorrupt p step).isEphemeralRevealed h ↔ rec.isEphemeralRevealed h := by
  simp [recordCorrupt, isEphemeralRevealed]

/-- Session-key reveal predicate after `recordReveal`. -/
@[simp, scoped grind =] theorem isRevealed_recordReveal (rec : CompromiseRecord Party)
    (h₁ h₂ : SessionHandle Party) (step : ℕ) :
    (rec.recordReveal h₁ step).isRevealed h₂ ↔ h₁ = h₂ ∨ rec.isRevealed h₂ := by
  simp [recordReveal, isRevealed]

/-- `recordReveal` does not affect long-term corruptions. -/
@[simp, scoped grind =] theorem isCorrupted_recordReveal (rec : CompromiseRecord Party)
    (h : SessionHandle Party) (step : ℕ) (p : Party) :
    (rec.recordReveal h step).isCorrupted p ↔ rec.isCorrupted p := by
  simp [recordReveal, isCorrupted]

/-- `recordReveal` does not affect time-bounded long-term corruptions. -/
@[simp, scoped grind =] theorem isCorruptedBefore_recordReveal (rec : CompromiseRecord Party)
    (h : SessionHandle Party) (step : ℕ) (p : Party) (t : ℕ) :
    (rec.recordReveal h step).isCorruptedBefore p t ↔ rec.isCorruptedBefore p t := by
  simp [recordReveal, isCorruptedBefore]

/-- `recordReveal` does not affect ephemeral-key reveals. -/
@[simp, scoped grind =] theorem isEphemeralRevealed_recordReveal (rec : CompromiseRecord Party)
    (h₁ h₂ : SessionHandle Party) (step : ℕ) :
    (rec.recordReveal h₁ step).isEphemeralRevealed h₂ ↔ rec.isEphemeralRevealed h₂ := by
  simp [recordReveal, isEphemeralRevealed]

/-- Ephemeral-key reveal predicate after `recordEphemeralReveal`. -/
@[simp, scoped grind =] theorem isEphemeralRevealed_recordEphemeralReveal
    (rec : CompromiseRecord Party) (h₁ h₂ : SessionHandle Party) (step : ℕ) :
    (rec.recordEphemeralReveal h₁ step).isEphemeralRevealed h₂ ↔
      h₁ = h₂ ∨ rec.isEphemeralRevealed h₂ := by
  simp [recordEphemeralReveal, isEphemeralRevealed]

/-- `recordEphemeralReveal` does not affect long-term corruptions. -/
@[simp, scoped grind =] theorem isCorrupted_recordEphemeralReveal (rec : CompromiseRecord Party)
    (h : SessionHandle Party) (step : ℕ) (p : Party) :
    (rec.recordEphemeralReveal h step).isCorrupted p ↔ rec.isCorrupted p := by
  simp [recordEphemeralReveal, isCorrupted]

/-- `recordEphemeralReveal` does not affect time-bounded long-term corruptions. -/
@[simp, scoped grind =] theorem isCorruptedBefore_recordEphemeralReveal
    (rec : CompromiseRecord Party) (h : SessionHandle Party) (step : ℕ) (p : Party) (t : ℕ) :
    (rec.recordEphemeralReveal h step).isCorruptedBefore p t ↔ rec.isCorruptedBefore p t := by
  simp [recordEphemeralReveal, isCorruptedBefore]

/-- `recordEphemeralReveal` does not affect session-key reveals. -/
@[simp, scoped grind =] theorem isRevealed_recordEphemeralReveal (rec : CompromiseRecord Party)
    (h₁ h₂ : SessionHandle Party) (step : ℕ) :
    (rec.recordEphemeralReveal h₁ step).isRevealed h₂ ↔ rec.isRevealed h₂ := by
  simp [recordEphemeralReveal, isRevealed]

/-- Any time-bounded corruption implies timeless corruption. -/
theorem isCorrupted_of_isCorruptedBefore {rec : CompromiseRecord Party} {party : Party} {t : ℕ}
    (h : rec.isCorruptedBefore party t) : rec.isCorrupted party :=
  let ⟨c, hc, hp, _⟩ := h
  ⟨c, hc, hp⟩

/-- Time-bounded corruption is monotone in the cutoff step `t`. -/
theorem isCorruptedBefore_mono {rec : CompromiseRecord Party} {party : Party} {t₁ t₂ : ℕ}
    (h : rec.isCorruptedBefore party t₁) (hle : t₁ ≤ t₂) :
    rec.isCorruptedBefore party t₂ :=
  let ⟨c, hc, hp, hs⟩ := h
  ⟨c, hc, hp, hs.trans hle⟩

scoped grind_pattern isCorrupted_of_isCorruptedBefore => rec.isCorruptedBefore party t
scoped grind_pattern isCorruptedBefore_mono => rec.isCorruptedBefore party t₁, t₁ ≤ t₂

end CompromiseRecord

/-! ### Generic freshness predicates -/

/-- Timeless BR93 freshness of session `s` with respect to compromise log `rec` and session table
`sessions`: `s` has finished, neither `s` nor any matching partner had its session key revealed,
and neither the owner nor the intended peer was corrupted. -/
structure BR93Fresh {Party Msg Key : Type}
    (rec : CompromiseRecord Party) (sessions : List (SessionState Party Msg Key))
    (s : SessionState Party Msg Key) : Prop where
  /-- The session has finished. -/
  finished : s.phase = .finished
  /-- The session's own key has not been revealed. -/
  not_revealed_self : ¬ rec.isRevealed s.handle
  /-- No matching partner's session key has been revealed. -/
  not_revealed_partner : ∀ p ∈ sessions, ArePartners s p → ¬ rec.isRevealed p.handle
  /-- The owning party has not been corrupted. -/
  not_corrupted_owner : ¬ rec.isCorrupted s.handle.owner
  /-- The intended peer has not been corrupted. -/
  not_corrupted_peer : ¬ rec.isCorrupted s.peer

/-- Forward-secret freshness of session `s` that accepted at query step `acceptStep`: identical to
`BR93Fresh` except long-term corruptions strictly after `acceptStep` are permitted. -/
structure ForwardSecretFresh {Party Msg Key : Type}
    (rec : CompromiseRecord Party) (sessions : List (SessionState Party Msg Key))
    (acceptStep : ℕ) (s : SessionState Party Msg Key) : Prop where
  /-- The session has finished. -/
  finished : s.phase = .finished
  /-- The session's own key has not been revealed. -/
  not_revealed_self : ¬ rec.isRevealed s.handle
  /-- No matching partner's session key has been revealed. -/
  not_revealed_partner : ∀ p ∈ sessions, ArePartners s p → ¬ rec.isRevealed p.handle
  /-- The owning party was not corrupted at or before `acceptStep`. -/
  not_corrupted_owner_before : ¬ rec.isCorruptedBefore s.handle.owner acceptStep
  /-- The intended peer was not corrupted at or before `acceptStep`. -/
  not_corrupted_peer_before : ¬ rec.isCorruptedBefore s.peer acceptStep

/-- Every timelessly BR93-fresh session is forward-secret fresh at any acceptance step. -/
theorem BR93Fresh.forwardSecretFresh {Party Msg Key : Type}
    {rec : CompromiseRecord Party} {sessions : List (SessionState Party Msg Key)}
    {s : SessionState Party Msg Key} (h : BR93Fresh rec sessions s) (acceptStep : ℕ) :
    ForwardSecretFresh rec sessions acceptStep s where
  finished := h.finished
  not_revealed_self := h.not_revealed_self
  not_revealed_partner := h.not_revealed_partner
  not_corrupted_owner_before := fun hc =>
    h.not_corrupted_owner (CompromiseRecord.isCorrupted_of_isCorruptedBefore hc)
  not_corrupted_peer_before := fun hc =>
    h.not_corrupted_peer (CompromiseRecord.isCorrupted_of_isCorruptedBefore hc)

/-- Every finished session is `BR93Fresh` under the empty compromise record. -/
theorem BR93Fresh.of_empty {Party Msg Key : Type}
    {sessions : List (SessionState Party Msg Key)} {s : SessionState Party Msg Key}
    (hfin : s.phase = .finished) :
    BR93Fresh CompromiseRecord.empty sessions s where
  finished := hfin
  not_revealed_self := by simp
  not_revealed_partner := fun _ _ _ => by simp
  not_corrupted_owner := by simp
  not_corrupted_peer := by simp

/-- Corrupting any party strictly after `acceptStep` preserves `ForwardSecretFresh`. -/
theorem ForwardSecretFresh.post_accept_corrupt {Party Msg Key : Type}
    {rec : CompromiseRecord Party} {sessions : List (SessionState Party Msg Key)}
    {acceptStep step : ℕ} {s : SessionState Party Msg Key}
    (h : ForwardSecretFresh rec sessions acceptStep s) (party : Party) (hgt : acceptStep < step) :
    ForwardSecretFresh (rec.recordCorrupt party step) sessions acceptStep s where
  finished := h.finished
  not_revealed_self := by simpa using h.not_revealed_self
  not_revealed_partner := fun p hp hpart => by simpa using h.not_revealed_partner p hp hpart
  not_corrupted_owner_before := by
    simp only [CompromiseRecord.isCorruptedBefore_recordCorrupt, not_or, not_and, not_le]
    exact ⟨fun _ => hgt, h.not_corrupted_owner_before⟩
  not_corrupted_peer_before := by
    simp only [CompromiseRecord.isCorruptedBefore_recordCorrupt, not_or, not_and, not_le]
    exact ⟨fun _ => hgt, h.not_corrupted_peer_before⟩

/-- `ForwardSecretFresh` is antitone in the acceptance step `acceptStep`. -/
theorem ForwardSecretFresh.antitone_step {Party Msg Key : Type}
    {rec : CompromiseRecord Party} {sessions : List (SessionState Party Msg Key)}
    {t₁ t₂ : ℕ} {s : SessionState Party Msg Key}
    (h : ForwardSecretFresh rec sessions t₂ s) (hle : t₁ ≤ t₂) :
    ForwardSecretFresh rec sessions t₁ s where
  finished := h.finished
  not_revealed_self := h.not_revealed_self
  not_revealed_partner := h.not_revealed_partner
  not_corrupted_owner_before := fun hc =>
    h.not_corrupted_owner_before (CompromiseRecord.isCorruptedBefore_mono hc hle)
  not_corrupted_peer_before := fun hc =>
    h.not_corrupted_peer_before (CompromiseRecord.isCorruptedBefore_mono hc hle)

/-! ### Key confirmation and matching-session correctness -/

/-- Explicit key confirmation between two partnered sessions: both sessions have matching
conversations, set `confirmed = true`, and output the same non-empty session key. -/
structure KeyConfirmed {Party Msg Key : Type}
    (s₁ s₂ : SessionState Party Msg Key) : Prop where
  /-- The two sessions are matching partners. -/
  partners : ArePartners s₁ s₂
  /-- The first session confirmed the key. -/
  left_confirmed : s₁.confirmed = true
  /-- The second session confirmed the key. -/
  right_confirmed : s₂.confirmed = true
  /-- Both sessions output the exact same session key. -/
  key_eq : s₁.sessionKey = s₂.sessionKey
  /-- The agreed session key is present (`some k`). -/
  key_isSome : s₁.sessionKey.isSome = true

/-- `KeyConfirmed` is symmetric. -/
theorem KeyConfirmed.symm {Party Msg Key : Type}
    {s₁ s₂ : SessionState Party Msg Key} (h : KeyConfirmed s₁ s₂) :
    KeyConfirmed s₂ s₁ where
  partners := h.partners.symm
  left_confirmed := h.right_confirmed
  right_confirmed := h.left_confirmed
  key_eq := h.key_eq.symm
  key_isSome := h.key_eq ▸ h.key_isSome

/-- Key confirmation guarantees a concrete shared key `k` output by both sessions. -/
theorem KeyConfirmed.exists_key {Party Msg Key : Type}
    {s₁ s₂ : SessionState Party Msg Key} (h : KeyConfirmed s₁ s₂) :
    ∃ k : Key, s₁.sessionKey = some k ∧ s₂.sessionKey = some k := by
  cases hk : s₁.sessionKey with
  | none =>
    have hs := h.key_isSome
    simp [hk] at hs
  | some k => exact ⟨k, rfl, h.key_eq.symm.trans hk⟩

/-- **Matching-session correctness**: if two confirmed partnered sessions derive their keys as
`some (derive s.sessionId)` for a common session-ID-dependent derivation function `derive`, then
they satisfy `KeyConfirmed`. -/
theorem KeyConfirmed.of_sessionId_key {Party Msg Key : Type}
    {s₁ s₂ : SessionState Party Msg Key} (hpart : ArePartners s₁ s₂)
    (hc₁ : s₁.confirmed = true) (hc₂ : s₂.confirmed = true)
    (derive : SessionId Party Msg → Key)
    (hk₁ : s₁.sessionKey = some (derive s₁.sessionId))
    (hk₂ : s₂.sessionKey = some (derive s₂.sessionId)) :
    KeyConfirmed s₁ s₂ where
  partners := hpart
  left_confirmed := hc₁
  right_confirmed := hc₂
  key_eq := by rw [hk₁, hk₂, hpart.sessionId_eq]
  key_isSome := by simp [hk₁]

end Cslib.Crypto.Protocols.AKE
