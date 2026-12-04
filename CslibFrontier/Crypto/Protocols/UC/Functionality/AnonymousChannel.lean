/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Execution
public import CslibFrontier.Crypto.Protocols.UC.PPT
public import CslibFrontier.Crypto.Protocols.UC.PortCodec
public import CslibFrontier.Crypto.Protocols.UC.WordInterface
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Ideal UC Anonymous Request-Reply Channel Functionality (`fanon`)

This module defines an `(n + 1)`-party ideal anonymous request-reply channel functionality `fanon`
for the pull-based, static-corruption UC execution model of
`CslibFrontier/Crypto/Protocols/UC/Execution.lean`, together with client-identity-independence
(unlinkability) theorems, total binary `WordPort` codecs, and a uniform strict-PPT certificate
(`fanon_isPPT`).

Party `0 : Fin (n + 1)` is the distinguished server/issuer, and parties `i ≠ 0` are clients. In
`RoutedNetQ`, the corrupted-party command alternative `.inl (i, x)` carries the party index
`i : Fin (n + 1)` (while `.inr q` forwards protocol network queries `NetQ`), and standard
sender-tagged network channels expose `i` to the recipient and adversary, which would break client
unlinkability on anonymous credit spends. `fanon` assigns each valid client request a sequential
anonymous handle `h : ℕ` (its index in `AnonState.entries`) and strips the client index `i` from
both issuer `0`'s view and the backdoor view while routing issuer `0`'s reply back to the
originating client once released by the adversary.

`fanon_polyBounded` certifies zero outgoing oracle calls per activation. `fanon_isPPT` certifies
fixed-party-count, per-activation strict-PPT word execution and additive canonical-state growth
(`4 * req.length + 4 * n + 20`), not a state-independent `Machine.IsReplyBounded` or unrestricted
ideal-side `ReplyCap`: `AnonBackQ.poll` returns the full pending-request and pending-reply lists,
whose lengths grow with the number of admitted requests, so a consuming construction must
separately prove an execution-level `ReplyCap` from its activation-count and payload-length bounds.

## Functionality box (textbook style)

```text
+--------------------------------------------------------------------------------+
| Ideal Functionality fanon (n : N) (reqDom repDom : N -> List Bool -> Bool)     |
| Parties: 0 (server/issuer), i != 0 : Fin (n + 1) (clients). Static C routed    |
|          externally via corruptRouter C (fanon ignores C at init).             |
| State:   secParam := kappa, entries : List (AnonEntry n) := []  (h = index).   |
+--------------------------------------------------------------------------------+
| Client i != 0 -- AnonInput.sendReq payload / pollReply h:                      |
|   sendReq payload: if reqDom kappa payload = true, append                      |
|     { client := i, req := payload } at h = entries.length and return           |
|     some (.handle h) synchronously; else no-op returning none.                 |
|   pollReply h:     if entries[h]? = some e with e.client == i and              |
|     e.replyDelivered = true, return e.reply.map .reply; else none.             |
|     (Non-consuming poll.  Other inputs at client i are no-ops.)                |
| Issuer 0 -- AnonInput.pollReq / sendReply h rep:                               |
|   pollReq:         return first (h, e.req) in entries with                     |
|     e.reqDelivered && e.reply.isNone as some (.req h e.req); else none.        |
|     (Non-consuming until answered.  Client index i is stripped.)               |
|   sendReply h rep: if repDom kappa rep = true and entries[h]? = some e         |
|     with e.reqDelivered && e.reply.isNone, set e.reply := some rep;            |
|     else no-op.  Return none.  (Other inputs at 0 are no-ops.)                 |
| Backdoor -- AnonBackQ.poll / deliverReq h / deliverReply h:                    |
|   poll:            return .snapshot pendingReqs pendingReplies (client         |
|     indices stripped; pendingReqs: !reqDelivered; pendingReplies:              |
|     reply.isSome && !replyDelivered).                                          |
|   deliverReq h:    if entries[h]? = some e and !e.reqDelivered,                |
|     set e.reqDelivered := true; return .ack.                                   |
|   deliverReply h:  if entries[h]? = some e and e.reply.isSome &&               |
|     !e.replyDelivered, set e.replyDelivered := true; return .ack.              |
+--------------------------------------------------------------------------------+
```

*The Lean definitions below are authoritative; the box above is a reading aid.*

## Model-specific mechanics (pull vs. textbook push)

* *Pull interface and synchronous handle assignment.* Clients receive `some (.handle h)`
  immediately on valid `AnonInput.sendReq payload`, then poll non-consumingly for their reply via
  `AnonInput.pollReply h` (owner-gated by `e.client == i && e.replyDelivered`). Issuer `0` pulls
  delivered, unanswered requests in handle order via `AnonInput.pollReq` and posts a reply once per
  handle via `AnonInput.sendReply h rep`.
* *Client unlinkability & static corruption.* Neither `AnonState.nextDeliveredReq`,
  `AnonState.pendingReqs`, nor `AnonState.pendingReplies` exposes `e.client` (though sequential
  handle `h` and entry order remain visible). `fanon` ignores `C` at `init`; corrupted parties'
  inputs arrive via `corruptRouter C`.
* *Domain predicates & additive PPT state growth.* `reqDom` and `repDom` gate admission at `sendReq`
  and `sendReply`. `fanon_polyBounded` proves zero oracle calls, and `fanon_isPPT` proves strict-PPT
  execution and additive state growth (`4 * req.length + 4 * n + 20`) given polynomial-time
  `reqDom` and `repDom`, though not a state-independent `Machine.IsReplyBounded` (since
  `AnonBackQ.poll` returns full pending lists); a consumer must prove an execution-level `ReplyCap`
  separately.
* *No built-in liveness.* Both directions (`deliverReq h` and `deliverReply h`) are scheduled by
  the adversary; look for a separate honest-completeness theorem in realizing constructions.

## How to audit this file

See `manual/workflows/uc-tcb-audit.md` for the full UC TCB checklist. The security meaning of any
theorem mentioning `fanon` depends on `AnonInput`, `AnonOutput`, `AnonBackQ`, `AnonBackR`,
`AnonEntry`, `AnonState`, `fanonOnInput`, `fanonOnBackdoor`, and `fanon` below (and `anonInputPort`,
`anonPartyPort`, `anonBackPort`, `fanon_isPPT` for word-level PPT theorems), together with any
realizing theorem's `Profile` and companion completeness guarantee.

## Encoding layout

* `anonInputPort`: right-nested sum `List Bool ⊕ ℕ ⊕ Unit ⊕ (ℕ × List Bool)` for `AnonInput` and
  `ℕ ⊕ (ℕ × List Bool) ⊕ List Bool` for `AnonOutput`, using binary `encNat` for handles `h`.
* `anonBackPort`: right-nested sum `Unit ⊕ ℕ ⊕ ℕ` for `AnonBackQ` and
  `(List (ℕ × List Bool) × List (ℕ × List Bool)) ⊕ Unit` for `AnonBackR`, with binary `encNat`
  handles.
* Private state codec: `AnonEntry n` is encoded via `private enc_structure` as
  `(client : encFinEnum, req : encBits, reqDelivered : encBool, replyDelivered : encBool,
  reply : encSilentOption encBits)` (with `reply` unframed in last position), and `AnonState n` as
  `(secParam : encUnary, entries : encList (encAnonEntry n))`. Handles equal list indices, so no
  counter is duplicated into entries and additive state growth depends solely on `req.length`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AnonInput`, `Cslib.Crypto.Protocols.UC.AnonOutput`,
  `Cslib.Crypto.Protocols.UC.AnonBackQ`, `Cslib.Crypto.Protocols.UC.AnonBackR`: typed ports.
* `Cslib.Crypto.Protocols.UC.AnonEntry`, `Cslib.Crypto.Protocols.UC.AnonState`: state records,
  client-relabeling map `AnonState.mapClients`, and observable views `AnonState.nextDeliveredReq`,
  `AnonState.pendingReqs`, `AnonState.pendingReplies`.
* `Cslib.Crypto.Protocols.UC.fanonOnInput`, `Cslib.Crypto.Protocols.UC.fanonOnBackdoor`,
  `Cslib.Crypto.Protocols.UC.fanon`: deterministic transitions and ideal functionality.
* `Cslib.Crypto.Protocols.UC.anonInputPort`, `Cslib.Crypto.Protocols.UC.anonPartyPort`,
  `Cslib.Crypto.Protocols.UC.anonBackPort`: total binary word ports.

## Main results

* `Cslib.Crypto.Protocols.UC.fanon_polyBounded`: zero oracle call budget per activation.
* `Cslib.Crypto.Protocols.UC.fanonOnBackdoor_mapClients`,
  `Cslib.Crypto.Protocols.UC.fanonOnInput_zero_mapClients`,
  `Cslib.Crypto.Protocols.UC.fanonOnInput_client_mapClients`: exact client-identity independence
  (issuer `0` and backdoor outputs are invariant under arbitrary client relabelings, and all ports
  are equivariant under permutations fixing `0`).
* `Cslib.Crypto.Protocols.UC.fanon_isPPT`: uniform strict-PPT certificate for `fanon`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework and delayed
  output conventions. The pull-port anonymous channel here is a library construction.
* [*VOLE-ACT*][VOLEACT2026]: anonymous credit token spending over an anonymous channel.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

/-! ### Interface and state types -/

/-- Party inputs to `fanon`: clients (`i ≠ 0`) submit `sendReq payload` and poll `pollReply h`;
issuer `0` polls `pollReq` and answers `sendReply h reply`. -/
inductive AnonInput : Type
  | sendReq (payload : List Bool)
  | pollReply (h : ℕ)
  | pollReq
  | sendReply (h : ℕ) (reply : List Bool)
  deriving DecidableEq, Repr

/-- Party outputs of `fanon`: freshly assigned handle (`handle h`), delivered anonymous request for
issuer `0` (`req h payload`, without client index), or released reply for the originating client
(`reply payload`). -/
inductive AnonOutput : Type
  | handle (h : ℕ)
  | req (h : ℕ) (payload : List Bool)
  | reply (payload : List Bool)
  deriving DecidableEq, Repr

/-- Backdoor queries to `fanon`: inspect pending anonymous handles and payloads (`poll`), release
request `h` to issuer `0` (`deliverReq h`), or release issuer `0`'s reply on handle `h` back to
its originating client (`deliverReply h`). -/
inductive AnonBackQ : Type
  | poll
  | deliverReq (h : ℕ)
  | deliverReply (h : ℕ)
  deriving DecidableEq, Repr

/-- Backdoor replies of `fanon`: undelivered anonymous requests and undelivered replies (both
strictly stripping client indices), or an acknowledgement. -/
inductive AnonBackR : Type
  | snapshot (pendingReqs : List (ℕ × List Bool)) (pendingReplies : List (ℕ × List Bool))
  | ack
  deriving DecidableEq, Repr

/-- One anonymous request-reply session record stored at index `h` of `AnonState.entries`. -/
structure AnonEntry (n : ℕ) : Type where
  /-- Originating client index (hidden from issuer `0` and the backdoor). -/
  client : Fin (n + 1)
  /-- Client's request payload. -/
  req : List Bool
  /-- Whether the adversary has delivered the request to issuer `0`. -/
  reqDelivered : Bool := false
  /-- Whether the adversary has released issuer `0`'s reply to the originating client. -/
  replyDelivered : Bool := false
  /-- Issuer `0`'s reply payload, once submitted. Placed last so setting `reply` leaves earlier
  field framing unchanged. -/
  reply : Option (List Bool) := none
  deriving DecidableEq, Repr

/-- Private state of `fanon`. Entries are stored oldest-first so handle `h` is index `h`. -/
structure AnonState (n : ℕ) : Type where
  /-- Security parameter captured at initialization. -/
  secParam : ℕ
  /-- Session records indexed by anonymous handle `h : ℕ`. -/
  entries : List (AnonEntry n) := []
  deriving DecidableEq, Repr

/-! ### Views and transitions -/

/-- Relabel client indices across all entries of an `AnonState`. -/
@[expose] def AnonState.mapClients {n : ℕ} (f : Fin (n + 1) → Fin (n + 1)) (s : AnonState n) :
    AnonState n :=
  { s with entries := s.entries.map fun e => { e with client := f e.client } }

/-- Next delivered, unanswered anonymous request `(h, payload)` visible to issuer `0`. -/
@[expose] def AnonState.nextDeliveredReq {n : ℕ} (s : AnonState n) : Option (ℕ × List Bool) :=
  (s.entries.zipIdx.find? fun p => p.1.reqDelivered && !p.1.reply.isSome).map fun p =>
    (p.2, p.1.req)

/-- Undelivered anonymous requests `(h, payload)` visible on the backdoor (no client IDs). -/
@[expose] def AnonState.pendingReqs {n : ℕ} (s : AnonState n) : List (ℕ × List Bool) :=
  (s.entries.zipIdx.filter fun p => !p.1.reqDelivered).map fun p => (p.2, p.1.req)

/-- Undelivered anonymous replies `(h, reply)` visible on the backdoor (no client IDs). -/
@[expose] def AnonState.pendingReplies {n : ℕ} (s : AnonState n) : List (ℕ × List Bool) :=
  (s.entries.zipIdx.filter fun p => p.1.reply.isSome && !p.1.replyDelivered).map fun p =>
    (p.2, p.1.reply.getD [])

/-- Deterministic party-port step of `fanon`. Issuer `0` reads delivered requests via `pollReq` and
records replies via `sendReply`; clients `i ≠ 0` open anonymous handles via `sendReq` and read
released replies via `pollReply`. -/
@[expose] def fanonOnInput {n : ℕ} (reqDom repDom : ℕ → List Bool → Bool) (i : Fin (n + 1))
    (x : AnonInput) (s : AnonState n) : Option AnonOutput × AnonState n :=
  if i = 0 then
    match x with
    | .pollReq => (s.nextDeliveredReq.map fun p => .req p.1 p.2, s)
    | .sendReply h rep =>
      if repDom s.secParam rep then
        match s.entries[h]? with
        | some e =>
          if e.reqDelivered && !e.reply.isSome then
            (none, { s with entries := s.entries.set h { e with reply := some rep } })
          else (none, s)
        | none => (none, s)
      else (none, s)
    | _ => (none, s)
  else
    match x with
    | .sendReq payload =>
      if reqDom s.secParam payload then
        (some (.handle s.entries.length),
          { s with entries := s.entries ++ [{ client := i, req := payload }] })
      else (none, s)
    | .pollReply h =>
      match s.entries[h]? with
      | some e =>
        if e.client == i && e.replyDelivered then (e.reply.map .reply, s) else (none, s)
      | none => (none, s)
    | _ => (none, s)

/-- Deterministic backdoor step of `fanon`. The adversary observes only anonymous handles and
payloads (`poll`), and may delay, reorder, or drop requests (`deliverReq`) and replies
(`deliverReply`). -/
@[expose] def fanonOnBackdoor {n : ℕ} (q : AnonBackQ) (s : AnonState n) :
    AnonBackR × AnonState n :=
  match q with
  | .poll => (.snapshot s.pendingReqs s.pendingReplies, s)
  | .deliverReq h =>
    match s.entries[h]? with
    | some e =>
      if !e.reqDelivered then
        (.ack, { s with entries := s.entries.set h { e with reqDelivered := true } })
      else (.ack, s)
    | none => (.ack, s)
  | .deliverReply h =>
    match s.entries[h]? with
    | some e =>
      if e.reply.isSome && !e.replyDelivered then
        (.ack, { s with entries := s.entries.set h { e with replyDelivered := true } })
      else (.ack, s)
    | none => (.ack, s)

/-- Ideal `(n + 1)`-party anonymous request-reply channel functionality `fanon`, parameterized by
request and reply domain predicates `reqDom` and `repDom`. Party `0` is the issuer/server and
parties `1..n` are clients. -/
@[expose] def fanon (n : ℕ) (reqDom repDom : ℕ → List Bool → Bool) :
    IdealFunctionality (n + 1) AnonInput AnonOutput AnonBackQ AnonBackR where
  State := AnonState n
  init κ _ := pure { secParam := κ }
  onInput i x s := pure (fanonOnInput reqDom repDom i x s)
  onBackdoor q s := pure (fanonOnBackdoor q s)

/-- `fanon` is deterministic and has polynomial oracle call budget `0`. -/
theorem fanon_polyBounded (n : ℕ) (reqDom repDom : ℕ → List Bool → Bool) :
    (fanon n reqDom repDom).toProtocol.PolyBounded 0 := fun _ _ => by
  rw [Polynomial.eval_zero]
  refine ⟨OracleComp.IsCostBounded.pure _ 0, fun q _ => ?_⟩
  rcases q with ⟨_, _⟩ | _ <;> exact OracleComp.IsCostBounded.pure _ 0

/-! ### Client-identity independence (unlinkability) -/

private theorem nextDeliveredReq_mapClients {n : ℕ} (f : Fin (n + 1) → Fin (n + 1))
    (s : AnonState n) : (s.mapClients f).nextDeliveredReq = s.nextDeliveredReq := by
  simp only [AnonState.nextDeliveredReq, AnonState.mapClients, List.zipIdx_map,
    List.find?_map, Option.map_map]
  rfl

private theorem pendingReqs_mapClients {n : ℕ} (f : Fin (n + 1) → Fin (n + 1))
    (s : AnonState n) : (s.mapClients f).pendingReqs = s.pendingReqs := by
  simp only [AnonState.pendingReqs, AnonState.mapClients, List.zipIdx_map,
    List.filter_map, List.map_map]
  rfl

private theorem pendingReplies_mapClients {n : ℕ} (f : Fin (n + 1) → Fin (n + 1))
    (s : AnonState n) : (s.mapClients f).pendingReplies = s.pendingReplies := by
  simp only [AnonState.pendingReplies, AnonState.mapClients, List.zipIdx_map,
    List.filter_map, List.map_map]
  rfl

/-- Backdoor observations and transitions of `fanon` are completely independent of client indices:
relabeling all client indices by any `f` yields the exact same backdoor reply and commutes with
the state update. -/
theorem fanonOnBackdoor_mapClients {n : ℕ} (f : Fin (n + 1) → Fin (n + 1)) (q : AnonBackQ)
    (s : AnonState n) :
    fanonOnBackdoor q (s.mapClients f) =
      ((fanonOnBackdoor q s).1, (fanonOnBackdoor q s).2.mapClients f) := by
  cases q with
  | poll =>
    simp only [fanonOnBackdoor, pendingReqs_mapClients, pendingReplies_mapClients]
  | deliverReq h =>
    simp only [fanonOnBackdoor, AnonState.mapClients, List.getElem?_map]
    cases s.entries[h]? with
    | none => rfl
    | some e =>
      simp only [Option.map_some]
      by_cases hd : e.reqDelivered <;> simp [hd, List.map_set]
  | deliverReply h =>
    simp only [fanonOnBackdoor, AnonState.mapClients, List.getElem?_map]
    cases s.entries[h]? with
    | none => rfl
    | some e =>
      simp only [Option.map_some]
      by_cases hr : e.reply.isSome = true ∧ e.replyDelivered = false <;>
        simp [hr, List.map_set]

/-- Issuer `0`'s view and transition are completely independent of client indices under any
relabeling `f`. -/
theorem fanonOnInput_zero_mapClients {n : ℕ} (reqDom repDom : ℕ → List Bool → Bool)
    (f : Fin (n + 1) → Fin (n + 1)) (x : AnonInput) (s : AnonState n) :
    fanonOnInput reqDom repDom 0 x (s.mapClients f) =
      ((fanonOnInput reqDom repDom 0 x s).1,
        (fanonOnInput reqDom repDom 0 x s).2.mapClients f) := by
  cases x with
  | pollReq =>
    simp only [fanonOnInput, ↓reduceIte, nextDeliveredReq_mapClients]
  | sendReply h rep =>
    simp only [fanonOnInput, ↓reduceIte, AnonState.mapClients, List.getElem?_map]
    by_cases hdom : repDom s.secParam rep = true
    · simp only [hdom, ↓reduceIte]
      cases s.entries[h]? with
      | none => rfl
      | some e =>
        simp only [Option.map_some]
        by_cases hc : e.reqDelivered = true ∧ e.reply = none
        · rcases hc with ⟨hrd, hrn⟩
          simp [hrd, hrn, List.map_set]
        · cases hrd : e.reqDelivered <;> cases hrp : e.reply <;> simp_all
    · simp [hdom]
  | sendReq _ | pollReply _ => rfl

/-- Any permutation `σ` of parties fixing issuer `0` is an exact equivariance of `fanonOnInput`:
every party receives the identical output and the next state is relabeled by `σ`. -/
theorem fanonOnInput_client_mapClients {n : ℕ} (reqDom repDom : ℕ → List Bool → Bool)
    (σ : Equiv.Perm (Fin (n + 1))) (h0 : σ 0 = 0) (i : Fin (n + 1)) (x : AnonInput)
    (s : AnonState n) :
    fanonOnInput reqDom repDom (σ i) x (s.mapClients σ) =
      ((fanonOnInput reqDom repDom i x s).1,
        (fanonOnInput reqDom repDom i x s).2.mapClients σ) := by
  by_cases hi : i = 0
  · subst hi
    rw [h0]
    exact fanonOnInput_zero_mapClients reqDom repDom σ x s
  · have hsi : σ i ≠ 0 := fun h => hi (σ.injective (h.trans h0.symm))
    cases x with
    | sendReq payload =>
      simp only [fanonOnInput, hi, hsi, ↓reduceIte, AnonState.mapClients, List.length_map]
      by_cases hdom : reqDom s.secParam payload = true <;> simp [hdom]
    | pollReply h =>
      simp only [fanonOnInput, hi, hsi, ↓reduceIte, AnonState.mapClients, List.getElem?_map]
      cases s.entries[h]? with
      | none => rfl
      | some e =>
        simp only [Option.map_some]
        by_cases hci : e.client = i <;> cases hrd : e.replyDelivered <;>
          simp [hci]
    | pollReq | sendReply _ _ =>
      simp only [fanonOnInput, hi, hsi, ↓reduceIte]

/-! ### Total `WordPort` codecs -/

private port_equiv anonInputEquiv :
    AnonInput ≃ List Bool ⊕ ℕ ⊕ Unit ⊕ (ℕ × List Bool) where
  | .sendReq p <=> .inl p
  | .pollReply h <=> .inr (.inl h)
  | .pollReq <=> .inr (.inr (.inl ()))
  | .sendReply h r <=> .inr (.inr (.inr (h, r)))

private port_equiv anonOutputEquiv : AnonOutput ≃ ℕ ⊕ (ℕ × List Bool) ⊕ List Bool where
  | .handle h <=> .inl h
  | .req h p <=> .inr (.inl (h, p))
  | .reply p <=> .inr (.inr p)

private port_equiv anonBackQEquiv : AnonBackQ ≃ Unit ⊕ ℕ ⊕ ℕ where
  | .poll <=> .inl ()
  | .deliverReq h <=> .inr (.inl h)
  | .deliverReply h <=> .inr (.inr h)

private port_equiv anonBackREquiv :
    AnonBackR ≃ (List (ℕ × List Bool) × List (ℕ × List Bool)) ⊕ Unit where
  | .snapshot reqs reps <=> .inl (reqs, reps)
  | .ack <=> .inr ()

/-- Total binary word port for `AnonInput` / `AnonOutput`, using binary `encNat` for handles. -/
def anonInputPort : WordPort AnonInput AnonOutput :=
  WordPort.ofEquiv anonInputEquiv
    (Decoder.sum Decoder.bits
      (Decoder.sum Decoder.nat (Decoder.sum Decoder.unit (Decoder.pair Decoder.nat Decoder.bits))))
    anonOutputEquiv
    (Decoder.sum Decoder.nat (Decoder.sum (Decoder.pair Decoder.nat Decoder.bits) Decoder.bits))

/-- Total binary party word port for `(n + 1)`-party `fanon`. -/
abbrev anonPartyPort (n : ℕ) : WordPort (Fin (n + 1) × AnonInput) (Option AnonOutput) :=
  WordPort.party anonInputPort

/-- Total binary backdoor word port for `fanon`, using binary `encNat` for handles. -/
def anonBackPort : WordPort AnonBackQ AnonBackR :=
  let decPairList := Decoder.list (Decoder.pair Decoder.nat Decoder.bits)
  WordPort.ofEquiv anonBackQEquiv
    (Decoder.sum Decoder.unit (Decoder.sum Decoder.nat Decoder.nat))
    anonBackREquiv
    (Decoder.sum (Decoder.pair decPairList decPairList) Decoder.unit)

/-! ### Private state encoding and strict-PPT certificate -/

private enc_structure encAnonEntry (n : ℕ) : AnonEntry n where
  client : (encFinEnum (Fin (n + 1))),
  req : encBits,
  reqDelivered : encBool,
  replyDelivered : encBool,
  reply : (encSilentOption encBits)

private enc_structure encAnonState (n : ℕ) : AnonState n where
  secParam : encUnary,
  entries : (encList (encAnonEntry n))

private def anonEntryDecoder (n : ℕ) : Decoder (encAnonEntry n) :=
  (Decoder.pair (WordPort.finDecoder (n + 1))
    (Decoder.pair Decoder.bits
      (Decoder.pair Decoder.bool (Decoder.pair Decoder.bool (Decoder.option Decoder.bits))))).map
    (fun t => ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩)
    (fun e => (e.client, e.req, e.reqDelivered, e.replyDelivered, e.reply))
    (fun _ => rfl)
    (fun _ => rfl)

private def anonStateDecoder (n : ℕ) : Decoder (encAnonState n) :=
  (Decoder.pair Decoder.unary (Decoder.list (anonEntryDecoder n))).map
    (fun t => ⟨t.1, t.2⟩)
    (fun s => (s.secParam, s.entries))
    (fun _ => rfl)
    (fun _ => rfl)

private def anonStateCodec (n : ℕ) : WordCodec (AnonState n) :=
  WordCodec.ofDecoder (anonStateDecoder n)

private theorem length_encAnonEntry {n : ℕ} (e : AnonEntry n) :
    (encAnonEntry n e).length =
      2 * (encFinEnum (Fin (n + 1)) e.client).length + 2 * e.req.length +
        (encSilentOption encBits e.reply).length + 8 := by
  enc_len [encAnonEntry_apply]

private theorem length_encAnonState {n : ℕ} (s : AnonState n) :
    (encAnonState n s).length =
      2 * s.secParam + 1 + (encList (encAnonEntry n) s.entries).length := by
  enc_len [encAnonState_apply]

private theorem length_encAnonState_set_le {n : ℕ} (s : AnonState n) (h : ℕ)
    (e e' : AnonEntry n) (he : s.entries[h]? = some e) (δ : ℕ)
    (hδ : (encAnonEntry n e').length ≤ (encAnonEntry n e).length + δ) :
    (encAnonState n { s with entries := s.entries.set h e' }).length ≤
      (encAnonState n s).length + 2 * δ := by
  rw [length_encAnonState, length_encAnonState]
  have hset := length_encList_set_eq (encAnonEntry n) s.entries h e e' he
  dsimp only
  omega

private theorem anonInput_decode_payload_le (w : List Bool) :
    (match anonInputPort.queryDecoder.decode w with
      | .sendReq p => p.length
      | .sendReply _ r => r.length
      | _ => 0) ≤ w.length := by
  change (match anonInputEquiv.symm _ with
    | .sendReq p => p.length | .sendReply _ r => r.length | _ => 0) ≤ w.length
  cases hw : w.headD false
  · simp only [Decoder.sum, hw, Bool.false_eq_true, ↓reduceIte, anonInputEquiv, Decoder.bits,
      Equiv.coe_fn_symm_mk, id_eq, List.length_tail]
    exact Nat.sub_le w.length 1
  · cases hw1 : w.tail.headD false
    · simp only [Decoder.sum, hw, hw1, Bool.false_eq_true, ↓reduceIte, anonInputEquiv,
        Equiv.coe_fn_symm_mk]
      exact Nat.zero_le _
    · cases hw2 : w.tail.tail.headD false
      · simp only [Decoder.sum, hw, hw1, hw2, Bool.false_eq_true, ↓reduceIte, anonInputEquiv,
          Equiv.coe_fn_symm_mk]
        exact Nat.zero_le _
      · simp only [Decoder.sum, hw, hw1, hw2, ↓reduceIte, anonInputEquiv, Decoder.pair,
          Decoder.bits, Equiv.coe_fn_symm_mk, id_eq]
        have hd := length_dropDelimited_le w.tail.tail.tail
        simp only [List.length_tail] at hd
        omega

private theorem fanon_preserve_onInput (n : ℕ) (reqDom repDom : ℕ → List Bool → Bool)
    (req : List Bool) (s : AnonState n)
    (result : Option AnonOutput × AnonState n)
    (hr : result ∈ (ProbComp.eval
      (((fanon n reqDom repDom).onInput
        ((anonPartyPort n).queryDecoder.decode req).1
        ((anonPartyPort n).queryDecoder.decode req).2).run s)).support) :
    (encAnonState n result.2).length ≤ (encAnonState n s).length + (4 * req.length + 4 * n + 20) :=
  by
  obtain rfl : result = fanonOnInput reqDom repDom ((anonPartyPort n).queryDecoder.decode req).1
      ((anonPartyPort n).queryDecoder.decode req).2 s := (PMF.mem_support_pure_iff _ _).1 hr
  have hxlen : (match ((anonPartyPort n).queryDecoder.decode req).2 with
      | .sendReq p => p.length | .sendReply _ r => r.length | _ => 0) ≤ req.length :=
    (anonInput_decode_payload_le (dropDelimited req)).trans (length_dropDelimited_le req)
  cases hdec : (anonPartyPort n).queryDecoder.decode req with
  | mk i x =>
    rw [hdec] at hxlen
    by_cases hi : i = 0 <;> cases x <;> dsimp only at hxlen <;> dsimp only [fanonOnInput] <;>
      simp only [hi, ↓reduceIte]
    · exact Nat.le_add_right _ _
    · exact Nat.le_add_right _ _
    · exact Nat.le_add_right _ _
    · rename_i h rep
      split_ifs
      · cases he : s.entries[h]? with
        | none => exact Nat.le_add_right _ _
        | some e =>
          dsimp only
          split_ifs
          · have hset := length_encAnonState_set_le s h e { e with reply := some rep } he
              (rep.length + 1) (by enc_len [length_encAnonEntry])
            dsimp only at hset ⊢; omega
          · exact Nat.le_add_right _ _
      · exact Nat.le_add_right _ _
    · rename_i p
      split_ifs
      · dsimp only
        rw [length_encAnonState, length_encAnonState, length_encList, length_encList,
          List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
          length_encAnonEntry]
        have hfin : (encFinEnum (Fin (n + 1)) i).length < n + 1 := by
          simpa [Nat.card_eq_fintype_card] using length_encFinEnum_lt i
        enc_len
      · exact Nat.le_add_right _ _
    · rename_i h
      cases s.entries[h]? <;> dsimp only <;> (try split_ifs) <;> exact Nat.le_add_right _ _
    · exact Nat.le_add_right _ _
    · exact Nat.le_add_right _ _

private theorem fanon_preserve_deliver_flag {n : ℕ} (s : AnonState n) (h : ℕ)
    (cond : AnonEntry n → Bool) (upd : AnonEntry n → AnonEntry n)
    (hlen : ∀ e, (encAnonEntry n (upd e)).length ≤ (encAnonEntry n e).length) (k : ℕ) :
    (encAnonState n
      (match s.entries[h]? with
        | some e => if cond e then (AnonBackR.ack, { s with entries := s.entries.set h (upd e) })
          else (AnonBackR.ack, s)
        | none => (AnonBackR.ack, s)).2).length ≤ (encAnonState n s).length + k := by
  cases he : s.entries[h]? with
  | none => exact Nat.le_add_right _ _
  | some e =>
    dsimp only
    split_ifs
    · exact (length_encAnonState_set_le s h e (upd e) he 0 (by simpa using hlen e)).trans
        (by omega)
    · exact Nat.le_add_right _ _

private theorem fanon_preserve_onBackdoor (n : ℕ) (reqDom repDom : ℕ → List Bool → Bool)
    (req : List Bool) (s : AnonState n) (result : AnonBackR × AnonState n)
    (hr : result ∈ (ProbComp.eval
      (((fanon n reqDom repDom).onBackdoor
        (anonBackPort.queryDecoder.decode req)).run s)).support) :
    (encAnonState n result.2).length ≤ (encAnonState n s).length + (4 * req.length + 4 * n + 20) :=
  by
  obtain rfl : result = fanonOnBackdoor (anonBackPort.queryDecoder.decode req) s :=
    (PMF.mem_support_pure_iff _ _).1 hr
  cases anonBackPort.queryDecoder.decode req with
  | poll => exact Nat.le_add_right _ _
  | deliverReq h =>
    exact fanon_preserve_deliver_flag s h (fun e => !e.reqDelivered)
      (fun e => { e with reqDelivered := true }) (fun e => by enc_len [length_encAnonEntry]) _
  | deliverReply h =>
    exact fanon_preserve_deliver_flag s h (fun e => e.reply.isSome && !e.replyDelivered)
      (fun e => { e with replyDelivered := true }) (fun e => by enc_len [length_encAnonEntry]) _

attribute [local fun_prop] encAnonEntry_mk_polyTime encAnonState_mk_polyTime

@[local fun_prop]
private theorem computable_anonHandle :
    ComputableInPolyTime AnonOutput.handle encNat anonInputPort.reply :=
  (ComputableInPolyTime.sumInl encNat (encSum (encProd encNat encBits) encBits)).of_enc_eq
    fun _ => rfl

@[local fun_prop]
private theorem computable_anonReqOut :
    ComputableInPolyTime (fun p : ℕ × List Bool => AnonOutput.req p.1 p.2)
      (encProd encNat encBits) anonInputPort.reply :=
  (by polytime : ComputableInPolyTime (fun p : ℕ × List Bool =>
    (Sum.inr (Sum.inl p) : ℕ ⊕ (ℕ × List Bool) ⊕ List Bool))
    (encProd encNat encBits) (encSum encNat (encSum (encProd encNat encBits) encBits))).of_enc_eq
    fun _ => rfl

@[local fun_prop]
private theorem computable_anonReplyOut :
    ComputableInPolyTime AnonOutput.reply encBits anonInputPort.reply :=
  (by polytime : ComputableInPolyTime (fun r : List Bool =>
    (Sum.inr (Sum.inr r) : ℕ ⊕ (ℕ × List Bool) ⊕ List Bool)) encBits
    (encSum encNat (encSum (encProd encNat encBits) encBits))).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_anonSnapshot :
    ComputableInPolyTime (fun p : List (ℕ × List Bool) × List (ℕ × List Bool) =>
      AnonBackR.snapshot p.1 p.2)
      (encProd (encList (encProd encNat encBits)) (encList (encProd encNat encBits)))
      anonBackPort.reply :=
  (ComputableInPolyTime.sumInl _ encUnit).of_enc_eq fun _ => rfl

private theorem computable_entryIdxReq (n : ℕ) :
    ComputableInPolyTime (fun p : AnonEntry n × ℕ => (p.2, p.1.req))
      (encProd (encAnonEntry n) encUnary) (encProd encNat encBits) := by
  polytime

@[local fun_prop]
private theorem computable_nextDeliveredReq (n : ℕ) :
    ComputableInPolyTime (AnonState.nextDeliveredReq (n := n))
      (encAnonState n) (encSilentOption (encProd encNat encBits)) := by
  have hfind := ComputableInPolyTime.findWithInput
    (test := fun (_ : AnonState n) (p : AnonEntry n × ℕ) => p.1.reqDelivered && !p.1.reply.isSome)
    (by polytime : ComputableInPolyTime (fun s : AnonState n => s.entries.zipIdx)
      (encAnonState n) (encList (encProd (encAnonEntry n) encUnary))) (by polytime)
  exact ComputableInPolyTime.optionMapWithInput hfind
    ((computable_entryIdxReq n).comp (ComputableInPolyTime.snd _ _))

@[local fun_prop]
private theorem computable_pendingReqs (n : ℕ) :
    ComputableInPolyTime (AnonState.pendingReqs (n := n))
      (encAnonState n) (encList (encProd encNat encBits)) := by
  have hfilt := ComputableInPolyTime.filterWithInput
    (test := fun (_ : AnonState n) (p : AnonEntry n × ℕ) => !p.1.reqDelivered)
    (by polytime : ComputableInPolyTime (fun s : AnonState n => s.entries.zipIdx)
      (encAnonState n) (encList (encProd (encAnonEntry n) encUnary))) (by polytime)
  exact (ComputableInPolyTime.map (computable_entryIdxReq n)).comp hfilt

@[local fun_prop]
private theorem computable_pendingReplies (n : ℕ) :
    ComputableInPolyTime (AnonState.pendingReplies (n := n))
      (encAnonState n) (encList (encProd encNat encBits)) := by
  have hfilt := ComputableInPolyTime.filterWithInput
    (test := fun (_ : AnonState n) (p : AnonEntry n × ℕ) =>
      p.1.reply.isSome && !p.1.replyDelivered)
    (by polytime : ComputableInPolyTime (fun s : AnonState n => s.entries.zipIdx)
      (encAnonState n) (encList (encProd (encAnonEntry n) encUnary))) (by polytime)
  exact (ComputableInPolyTime.map (by polytime : ComputableInPolyTime
    (fun p : AnonEntry n × ℕ => (p.2, p.1.reply.getD []))
    (encProd (encAnonEntry n) encUnary) (encProd encNat encBits))).comp hfilt

private theorem computable_fanon_sendReply (n : ℕ) {repDom : ℕ → List Bool → Bool}
    (hrep : ComputableInPolyTime (fun p : ℕ × List Bool => repDom p.1 p.2)
      (encProd encUnary encBits) encBool) :
    ComputableInPolyTime
      (fun p : (Fin (n + 1) × AnonState n) × (ℕ × List Bool) =>
        fanonOnInput (fun _ _ => false) repDom 0 (.sendReply p.2.1 p.2.2) p.1.2)
      (encProd (encProd (encFinEnum (Fin (n + 1))) (encAnonState n)) (encProd encNat encBits))
      (encProd (anonPartyPort n).reply (encAnonState n)) := by
  let encP := encProd (encProd (encFinEnum (Fin (n + 1))) (encAnonState n)) (encProd encNat encBits)
  have hs : ComputableInPolyTime (fun p : (Fin (n + 1) × AnonState n) × (ℕ × List Bool) => p.1.2)
      encP (encAnonState n) := by polytime
  have hupd : ComputableInPolyTime
      (fun p : (Fin (n + 1) × AnonState n) × (ℕ × List Bool) =>
        p.1.2.entries[p.2.1]?.elim p.1.2 fun e =>
          if e.reqDelivered && !e.reply.isSome then
            { p.1.2 with entries := p.1.2.entries.set p.2.1 { e with reply := some p.2.2 } }
          else p.1.2) encP (encAnonState n) :=
    ComputableInPolyTime.optionElimWithInput (by polytime) hs (by polytime)
  have hdom := hrep.comp (by polytime : ComputableInPolyTime
    (fun p : (Fin (n + 1) × AnonState n) × (ℕ × List Bool) => (p.1.2.secParam, p.2.2))
    encP (encProd encUnary encBits))
  refine ((ComputableInPolyTime.const (encOut := (anonPartyPort n).reply)
    (none : Option AnonOutput)).prod
    (ComputableInPolyTime.ite' hdom hupd hs)).of_enc_eq fun p => ?_
  simp only [fanonOnInput, ↓reduceIte]
  by_cases hd : repDom p.1.2.secParam p.2.2 = true
  · cases p.1.2.entries[p.2.1]? with
    | none => simp [hd]
    | some e => by_cases hc : e.reqDelivered = true ∧ e.reply = none <;> simp [hd, hc]
  · simp [hd]

private theorem computable_fanon_inputUnpack (n : ℕ) :
    ComputableInPolyTime
      (fun p : (Fin (n + 1) × AnonInput) × AnonState n =>
        ((p.1.1, p.2), anonInputEquiv p.1.2))
      (encProd (anonPartyPort n).query (encAnonState n))
      (encProd (encProd (encFinEnum (Fin (n + 1))) (encAnonState n))
        (encSum encBits (encSum encNat (encSum encUnit (encProd encNat encBits))))) :=
  (((ComputableInPolyTime.fst (encFinEnum (Fin (n + 1))) anonInputPort.query).comp
    (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)).prod
    (((ComputableInPolyTime.snd (encFinEnum (Fin (n + 1))) anonInputPort.query).comp
      (ComputableInPolyTime.fst _ _)).of_enc_eq fun _ => rfl)

private theorem computable_fanon_issuer (n : ℕ) {reqDom repDom : ℕ → List Bool → Bool}
    (hrep : ComputableInPolyTime (fun p : ℕ × List Bool => repDom p.1 p.2)
      (encProd encUnary encBits) encBool) :
    ComputableInPolyTime
      (fun p : (Fin (n + 1) × AnonInput) × AnonState n =>
        fanonOnInput reqDom repDom 0 p.1.2 p.2)
      (encProd (anonPartyPort n).query (encAnonState n))
      (encProd (anonPartyPort n).reply (encAnonState n)) := by
  let bNoop : ∀ {α : Type}, (Fin (n + 1) × AnonState n) → α → Option AnonOutput × AnonState n :=
    fun b _ => (none, b.2)
  let bPoll : (Fin (n + 1) × AnonState n) → Unit → Option AnonOutput × AnonState n :=
    fun b _ => (b.2.nextDeliveredReq.map fun p => AnonOutput.req p.1 p.2, b.2)
  let bSend : (Fin (n + 1) × AnonState n) → (ℕ × List Bool) → Option AnonOutput × AnonState n :=
    fun b hr => fanonOnInput (fun _ _ => false) repDom 0 (.sendReply hr.1 hr.2) b.2
  have htail2 := ComputableInPolyTime.sumElimSnd (left := bPoll) (right := bSend)
    (by polytime : ComputableInPolyTime
      (fun q : (Fin (n + 1) × AnonState n) × Unit => bPoll q.1 q.2)
      (encProd (encProd (encFinEnum (Fin (n + 1))) (encAnonState n)) encUnit)
      (encProd (anonPartyPort n).reply (encAnonState n))) (computable_fanon_sendReply n hrep)
  have htail1 := ComputableInPolyTime.sumElimSnd (left := bNoop (α := ℕ))
    (right := fun b s => Sum.elim (bPoll b) (bSend b) s)
    (by polytime : ComputableInPolyTime (fun q : (Fin (n + 1) × AnonState n) × ℕ => bNoop q.1 q.2)
      (encProd (encProd (encFinEnum (Fin (n + 1))) (encAnonState n)) encNat)
      (encProd (anonPartyPort n).reply (encAnonState n))) htail2
  have hsum := (ComputableInPolyTime.sumElimSnd (left := bNoop (α := List Bool))
    (right := fun b s => Sum.elim (bNoop b) (fun s' => Sum.elim (bPoll b) (bSend b) s') s)
    (by polytime : ComputableInPolyTime
      (fun q : (Fin (n + 1) × AnonState n) × List Bool => bNoop q.1 q.2)
      (encProd (encProd (encFinEnum (Fin (n + 1))) (encAnonState n)) encBits)
      (encProd (anonPartyPort n).reply (encAnonState n))) htail1).comp
    (computable_fanon_inputUnpack n)
  exact hsum.of_enc_eq fun ⟨⟨_, x⟩, _⟩ => by cases x <;> rfl

private theorem computable_fanon_client (n : ℕ) {reqDom : ℕ → List Bool → Bool}
    (hreq : ComputableInPolyTime (fun p : ℕ × List Bool => reqDom p.1 p.2)
      (encProd encUnary encBits) encBool) :
    ComputableInPolyTime
      (fun p : (Fin (n + 1) × AnonInput) × AnonState n =>
        match p.1.2 with
        | .sendReq payload =>
          if reqDom p.2.secParam payload then
            (some (.handle p.2.entries.length),
              { p.2 with entries := p.2.entries ++ [{ client := p.1.1, req := payload }] })
          else (none, p.2)
        | .pollReply h =>
          match p.2.entries[h]? with
          | some e =>
            if e.client == p.1.1 && e.replyDelivered then (e.reply.map .reply, p.2) else (none, p.2)
          | none => (none, p.2)
        | _ => (none, p.2))
      (encProd (anonPartyPort n).query (encAnonState n))
      (encProd (anonPartyPort n).reply (encAnonState n)) := by
  let bNoop : ∀ {α : Type}, (Fin (n + 1) × AnonState n) → α → Option AnonOutput × AnonState n :=
    fun b _ => (none, b.2)
  let bSend : (Fin (n + 1) × AnonState n) → List Bool → Option AnonOutput × AnonState n :=
    fun b p => if reqDom b.2.secParam p then
      (some (.handle b.2.entries.length),
        { b.2 with entries := b.2.entries ++ [{ client := b.1, req := p }] })
      else (none, b.2)
  let bPoll : (Fin (n + 1) × AnonState n) → ℕ → Option AnonOutput × AnonState n :=
    fun b h => match b.2.entries[h]? with
      | some e => if e.client == b.1 && e.replyDelivered then (e.reply.map .reply, b.2)
        else (none, b.2)
      | none => (none, b.2)
  have hSend : ComputableInPolyTime
      (fun q : (Fin (n + 1) × AnonState n) × List Bool => bSend q.1 q.2)
      (encProd (encProd (encFinEnum (Fin (n + 1))) (encAnonState n)) encBits)
      (encProd (anonPartyPort n).reply (encAnonState n)) := by
    let encQ := encProd (encProd (encFinEnum (Fin (n + 1))) (encAnonState n)) encBits
    exact ComputableInPolyTime.ite'
      (hreq.comp (by polytime : ComputableInPolyTime
        (fun q : (Fin (n + 1) × AnonState n) × List Bool => (q.1.2.secParam, q.2))
        encQ (encProd encUnary encBits))) (by polytime) (by polytime)
  have hPoll : ComputableInPolyTime
      (fun q : (Fin (n + 1) × AnonState n) × ℕ => bPoll q.1 q.2)
      (encProd (encProd (encFinEnum (Fin (n + 1))) (encAnonState n)) encNat)
      (encProd (anonPartyPort n).reply (encAnonState n)) := by
    let encQ := encProd (encProd (encFinEnum (Fin (n + 1))) (encAnonState n)) encNat
    have hfeq : ComputableInPolyTime (fun p : Fin (n + 1) × Fin (n + 1) => p.1 == p.2)
        (encProd (encFinEnum (Fin (n + 1))) (encFinEnum (Fin (n + 1)))) encBool :=
      ComputableInPolyTime.of_finite _
    have helim : ComputableInPolyTime
        (fun q : (Fin (n + 1) × AnonState n) × ℕ =>
          q.1.2.entries[q.2]?.elim (none, q.1.2) fun e =>
            if e.client == q.1.1 && e.replyDelivered then
              (e.reply.map AnonOutput.reply, q.1.2)
            else (none, q.1.2))
        encQ (encProd (anonPartyPort n).reply (encAnonState n)) :=
      ComputableInPolyTime.optionElimWithInput (by polytime) (by polytime) (by polytime)
    exact helim.of_enc_eq fun q => by dsimp only [bPoll]; cases q.1.2.entries[q.2]? <;> rfl
  have htail2 := ComputableInPolyTime.sumElimSnd (left := bNoop (α := Unit))
    (right := bNoop (α := ℕ × List Bool))
    (by polytime : ComputableInPolyTime
      (fun q : (Fin (n + 1) × AnonState n) × Unit => bNoop q.1 q.2)
      (encProd (encProd (encFinEnum (Fin (n + 1))) (encAnonState n)) encUnit)
      (encProd (anonPartyPort n).reply (encAnonState n)))
    (by polytime : ComputableInPolyTime
      (fun q : (Fin (n + 1) × AnonState n) × (ℕ × List Bool) => bNoop q.1 q.2)
      (encProd (encProd (encFinEnum (Fin (n + 1))) (encAnonState n)) (encProd encNat encBits))
      (encProd (anonPartyPort n).reply (encAnonState n)))
  have htail1 := ComputableInPolyTime.sumElimSnd (left := bPoll)
    (right := fun b s => Sum.elim (bNoop b) (bNoop b) s) hPoll htail2
  have hsum := (ComputableInPolyTime.sumElimSnd (left := bSend)
    (right := fun b s => Sum.elim (bPoll b) (fun s' => Sum.elim (bNoop b) (bNoop b) s') s)
    hSend htail1).comp (computable_fanon_inputUnpack n)
  exact hsum.of_enc_eq fun ⟨⟨_, x⟩, _⟩ => by cases x <;> rfl

private theorem computable_fanon_deliver (n : ℕ) (cond : AnonEntry n → Bool)
    (upd : AnonEntry n → AnonEntry n)
    (hcond : ComputableInPolyTime cond (encAnonEntry n) encBool)
    (hupd : ComputableInPolyTime upd (encAnonEntry n) (encAnonEntry n)) :
    ComputableInPolyTime
      (fun p : AnonState n × ℕ =>
        match p.1.entries[p.2]? with
        | some e =>
          if cond e then (AnonBackR.ack, { p.1 with entries := p.1.entries.set p.2 (upd e) })
          else (AnonBackR.ack, p.1)
        | none => (AnonBackR.ack, p.1))
      (encProd (encAnonState n) encNat)
      (encProd anonBackPort.reply (encAnonState n)) := by
  have hst : ComputableInPolyTime
      (fun p : AnonState n × ℕ =>
        p.1.entries[p.2]?.elim p.1 fun e =>
          if cond e then { p.1 with entries := p.1.entries.set p.2 (upd e) } else p.1)
      (encProd (encAnonState n) encNat) (encAnonState n) :=
    ComputableInPolyTime.optionElimWithInput (by polytime) (by polytime) (by polytime)
  refine ((ComputableInPolyTime.const (encOut := anonBackPort.reply) AnonBackR.ack).prod
    hst).of_enc_eq fun p => ?_
  cases p.1.entries[p.2]? with
  | none => rfl
  | some e => by_cases hc : cond e <;> simp [hc]

private theorem computable_fanonOnBackdoor (n : ℕ) :
    ComputableInPolyTime
      (fun p : AnonBackQ × AnonState n => fanonOnBackdoor p.1 p.2)
      (encProd anonBackPort.query (encAnonState n))
      (encProd anonBackPort.reply (encAnonState n)) := by
  let bPoll : AnonState n → Unit → AnonBackR × AnonState n :=
    fun s _ => (AnonBackR.snapshot s.pendingReqs s.pendingReplies, s)
  let bReq : AnonState n → ℕ → AnonBackR × AnonState n :=
    fun s h => fanonOnBackdoor (.deliverReq h) s
  let bRep : AnonState n → ℕ → AnonBackR × AnonState n :=
    fun s h => fanonOnBackdoor (.deliverReply h) s
  have hdelReq := computable_fanon_deliver n (fun e => !e.reqDelivered)
    (fun e => { e with reqDelivered := true }) (by polytime) (by polytime)
  have hdelRep := computable_fanon_deliver n (fun e => e.reply.isSome && !e.replyDelivered)
    (fun e => { e with replyDelivered := true }) (by polytime) (by polytime)
  have hswap : ComputableInPolyTime
      (fun p : AnonBackQ × AnonState n => (p.2, anonBackQEquiv p.1))
      (encProd anonBackPort.query (encAnonState n))
      (encProd (encAnonState n) (encSum encUnit (encSum encNat encNat))) :=
    (ComputableInPolyTime.snd _ _).prod
      ((ComputableInPolyTime.fst anonBackPort.query (encAnonState n)).of_enc_eq fun _ => rfl)
  have htail := ComputableInPolyTime.sumElimSnd (left := bReq) (right := bRep) hdelReq hdelRep
  have hsum := (ComputableInPolyTime.sumElimSnd (left := bPoll)
    (right := fun s u => Sum.elim (bReq s) (bRep s) u) (by polytime) htail).comp hswap
  exact hsum.of_enc_eq fun ⟨q, _⟩ => by cases q <;> rfl

/-- Uniform strict-PPT certificate for `fanon` whenever `reqDom` and `repDom` are polynomial-time
decidable in `(κ, w)`. -/
theorem fanon_isPPT (n : ℕ) {reqDom repDom : ℕ → List Bool → Bool}
    (hreq : ComputableInPolyTime (fun p : ℕ × List Bool => reqDom p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hrep : ComputableInPolyTime (fun p : ℕ × List Bool => repDom p.1 p.2)
      (encProd encUnary encBits) encBool) :
    (fanon n reqDom repDom).IsPPT (anonPartyPort n) anonBackPort := by
  have hstepIn : ComputableInPolyTime
      (fun p : (Fin (n + 1) × AnonInput) × AnonState n =>
        fanonOnInput reqDom repDom p.1.1 p.1.2 p.2)
      (encProd (anonPartyPort n).query (encAnonState n))
      (encProd (anonPartyPort n).reply (encAnonState n)) :=
    (ComputableInPolyTime.ite_decide
      ((ComputableInPolyTime.of_finite (fun i : Fin (n + 1) => decide (i = 0))
        (encIn := encFinEnum (Fin (n + 1))) (encOut := encBool)).comp
        ((ComputableInPolyTime.fst (encFinEnum (Fin (n + 1))) anonInputPort.query).comp
          (ComputableInPolyTime.fst (anonPartyPort n).query (encAnonState n))))
      (computable_fanon_issuer n (reqDom := reqDom) hrep)
      (computable_fanon_client n hreq)).of_enc_eq fun ⟨⟨i, x⟩, _⟩ => by
        by_cases hi : i = 0
        · simp only [hi, ↓reduceIte, fanonOnInput, Function.comp_apply]
        · simp only [hi, ↓reduceIte, fanonOnInput, Function.comp_apply]; rfl
  have hwordIn : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        let q := (anonPartyPort n).queryDecoder.decode p.1
        let r := fanonOnInput reqDom repDom q.1 q.2 ((anonStateDecoder n).decode p.2)
        ((anonPartyPort n).reply r.1, encAnonState n r.2))
      (encProd encBits encBits) (encProd encBits encBits) :=
    (hstepIn.comp (((anonPartyPort n).queryDecoder.computableInPolyTime.comp
      (ComputableInPolyTime.fst _ _)).prod ((anonStateDecoder n).computableInPolyTime.comp
        (ComputableInPolyTime.snd _ _)))).of_enc_eq fun _ => rfl
  have hwordBack : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        let r := fanonOnBackdoor (anonBackPort.queryDecoder.decode p.1)
          ((anonStateDecoder n).decode p.2)
        (anonBackPort.reply r.1, encAnonState n r.2))
      (encProd encBits encBits) (encProd encBits encBits) :=
    ((computable_fanonOnBackdoor n).comp ((anonBackPort.queryDecoder.computableInPolyTime.comp
      (ComputableInPolyTime.fst _ _)).prod ((anonStateDecoder n).computableInPolyTime.comp
        (ComputableInPolyTime.snd _ _)))).of_enc_eq fun _ => rfl
  refine ⟨{
    stateCodec := anonStateCodec n
    init := (by polytime : ComputableInPolyTime
      (fun p : ℕ × Finset (Fin (n + 1)) => ({ secParam := p.1 } : AnonState n))
      (encProd encUnary (encFinite (Finset (Fin (n + 1))))) (encAnonState n)).encoding_comp.isPPTOn
      |>.congr fun _ => by
        simp only [fanon, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]; rfl
    onInput := hwordIn.isPPTOn.congr fun _ => by
      simp only [IdealFunctionality.wordStep, fanon, StateT.run, ProbComp.eval_map,
        ProbComp.eval_pure, PMF.pure_map]; rfl
    onBackdoor := hwordBack.isPPTOn.congr fun _ => by
      simp only [IdealFunctionality.wordStep, fanon, StateT.run, ProbComp.eval_map,
        ProbComp.eval_pure, PMF.pure_map]; rfl
    normalize := (anonStateDecoder n).computableInPolyTime.encoding_comp
    growth := fun req => 4 * req.length + 4 * n + 20
    growth_poly := PolyBounded.of_forall_le (4 * n + 24) 1 fun w => by
      simp only [pow_one, Nat.mul_add, Nat.add_mul, Nat.mul_one]; omega
    preserve_onInput := fanon_preserve_onInput n reqDom repDom
    preserve_onBackdoor := fanon_preserve_onBackdoor n reqDom repDom }⟩

end Cslib.Crypto.Protocols.UC
