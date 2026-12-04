/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Composition
public import CslibFrontier.Crypto.Protocols.UC.Constructions.AnonymousCreditToken.Relation
public import CslibFrontier.Crypto.Protocols.UC.Functionality.AnonymousChannel
public import CslibFrontier.Crypto.Protocols.UC.Functionality.AnonymousCreditToken.Core
public import CslibFrontier.Crypto.Protocols.UC.Functionality.NIZK
import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Probability.PMF.Bind

/-!
# VOLE-ACT Protocol Machine Over Embedded `fanon` and Composed `fnizk`

This module defines the `(n + 1)`-party VOLE-ACT protocol machine `voleACTHybrid` and its
`fnizk`-composed UC protocol `voleACTProtocol := compose voleACTHybrid (fnizk ...).toProtocol` in
the call-bounded static-corruption pull-based UC model
(`CslibFrontier/Crypto/Protocols/UC/Execution.lean`,
`CslibFrontier/Crypto/Protocols/UC/Composition.lean`; `#6043`, `#8377`).

Party `0 : Fin (n + 1)` is the **Issuer** and parties `1..n` (`i ≠ 0`) are **Clients**. The
protocol uses `CslibFrontier/Crypto/Protocols/UC/Functionality/NIZK.lean` (`fnizk`) as its
replaceable `HybridProtocol` subroutine (via `UC.compose`), embeds
`CslibFrontier/Crypto/Protocols/UC/Functionality/AnonymousChannel.lean` (`fanon`) in the protocol
state behind `routedPure` for client-anonymous spend transport, and routes named issuance over an
authenticated channel. Because `fanon` is embedded rather than composed, only `fnizk` is directly
replaceable via `UC.compose`.

The issuance and spend arithmetic (`(V1)`–`(V4)` and `Conservation.wordTag`) follow `[VOLEACT2026]`
(`#issuance`, `#spending`), while the UC state machine below — including the named authenticated
issuance leg, explicit `ACTNetQ` sub-step scheduling, `fnizk`/`fanon` integration, even/odd handle
numbering, and the idempotent `SpentRecord` replay cache — is a construction of this library.

## Scope and deviations from `fact`

**No UC realization or security theorem against `fact` is proved in this module or elsewhere in the
library** (realization, terminal owner-recovery guarantees, and strict-PPT certificates are tracked
in
[#8377](https://github.com/cslib-community/cslib-frontier/issues/8377#issuecomment-7379845332)
and `#5293`). In particular, the protocol machine defined here differs structurally from the merged
ideal functionality `fact`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/AnonymousCreditToken/Core.lean`) in five explicit
ways that must be reconciled (by adversary-scheduled request release in `fact` or an explicit
environment restriction) before any UC emulation claim can hold:

1. **Adversary-delivered vs. immediate issuer visibility:** in `fact`, `issueReq` and `spendReq`
   appear immediately in `pollPendingIssue` / `pollPendingSpend`, whereas here they reach
   `issuerIssues` / `issuerSpends` only after `fnizk` proving, transport, and `fnizk` verification
   are scheduled via `ACTNetQ`.
2. **Handle indexing:** `fact` indexes pending issuer requests by client handle (`reqId` / `sid`),
   whereas here `issuerIssues` / `issuerSpends` are indexed in adversary delivery order (and
   `issuerIssues` also counts `corruptIssueReq` entries).
3. **Nullifier burn time vs. reply delivery:** `fact` consumes a note on `deliverSpend`, whereas
   here the honest issuer records `(ctx, nf)` in `spentLedger` at `spendRefund` (only when `fanon`
   accepts the signed reply). If the adversary withholds the reply, replaying the exact same
   `(ctx, nf, debit, changeCom)` returns the cached signed reply, whereas retrying with different
   `(debit, changeCom)` is rejected.
4. **Concurrent or already-spent nullifiers:** `voleACTProtocol` keeps at most one `.pending`
   spend per `(ctx, nf)` (holding verified concurrent spends for `(ctx, nf)` in `.queued`),
   resolves all open entries for `(ctx, nf)` in the same activation when `spendRefund` writes a
   `SpentRecord`, and resolves any already-recorded `.pending` spend from `spentLedger` at
   decision time (replaying cached replies or rejecting conflicts), whereas `fact` records the
   decision and rejects when the result is delivered.
5. **Word-length admission bounds:** `voleACTProtocol` requires statements, witnesses, proofs, and
   `fanon` payloads to satisfy `VOLEACTConfig`'s length bounds, which `fact` does not impose.

## Protocol box (`voleACTHybrid cfg n`)

```text
+------------------------------------------------------------------------------+
| Protocol VOLE-ACT(n, cfg)  [Party 0 = Issuer, Parties 1..n = Clients]        |
+------------------------------------------------------------------------------+
| Setup (init κ C):                                                            |
|   ck ← cfg.com.keyGen κ;  if 0 ∉ C then (pk, sk) ← cfg.sig.keyGen κ          |
|   else pk set later by corrupt issuer via ACTNetQ.setCorruptPK pk.           |
|                                                                              |
| 1. Named Issuance (Client i ≠ 0 <-> Issuer 0 over named wire + F_NIZK):      |
|   * Honest client i on .issueReq ctx amt (|ctx| ≤ ctxBound, 1 ≤ amt < B):    |
|       nf ← nullifierSample κ; r ← com.openSample κ; c := actCom(...)         |
|       h ← F_NIZK.prove( (ck, .issue ⟨ctx,c,amt⟩), .issue ⟨nf,r⟩ )            |
|   * .clientSendIssue reqId -> poll F_NIZK -> .sentWire, emit IssueReqWire    |
|   * .deliverIssueReq reqId -> (once: .sentWire -> .deliveredWire) F_NIZK.ver |
|   * .corruptIssueReq client ctx amt com π -> corrupt client injects request  |
|   * .issuerFinishVerifyIssue idx -> poll F_NIZK -> .pending or .decided none |
|   * Issuer 0 on .issueDecide idx accept -> if accept, σ ← sig.sign Tag(c,0)  |
|   * .readIssueReply idx -> returns decided sig? (corrupt & network reply leg)|
|   * .deliverIssueReply reqId idx corruptSig? -> Client i verifies σ, mints   |
|       note {id:=2*reqId, credit:=amt, refund:=0} -> .pollIssue reqId         |
|                                                                              |
| 2. Anonymous Spend (Client i ≠ 0 <-> Issuer 0 over embedded F_anon + F_NIZK):|
|   * Honest client i on .spendReq noteId ctx debit (live V4 note, pk set):    |
|       nf' ← nullifierSample κ; r' ← com.openSample κ; t' := t + x - debit;   |
|       h ← F_NIZK.prove( (ck, .spend ⟨pk,ctx,nf,debit,c'⟩), .spend ⟨...⟩ )    |
|   * .clientSendSpend sid -> poll F_NIZK -> F_anon.sendReq(SpendReqWire)      |
|   * .anon q -> routedPure s.corrupt (fanonOnInput ...) fanonOnBackdoor       |
|   * .issuerPollSpend -> F_anon.pollReq (skip if hAnon ∈ seenAnonHandles):    |
|       - malformed -> F_anon.sendReply none, mark hAnon seen                  |
|       - (ctx,nf) in spentLedger: matching (debit,c') replays cached (r,σ');  |
|         conflicting (debit,c') replies none; mark hAnon seen                 |
|       - fresh -> F_NIZK.verify (on refusal: reply none to avoid HOL block),  |
|         mark hAnon seen, append .verifying                                   |
|   * .issuerFinishVerifySpend sid -> F_NIZK.pollVerify -> .pending (or        |
|       .queued if (ctx,nf) already has a .pending entry), cached replay, or   |
|       reply none                                                             |
|   * Issuer 0 on .spendRefund sid refund?:                                    |
|       - already in spentLedger: reply cached (r,σ') or none, mark .decided   |
|       - none: reply none on F_anon, mark .decided none, promote next .queued |
|       - some r: if r < B, sign σ', check fanonCanSendReply; if admitted:     |
|         reply (r,σ'), record SpentRecord, mark .decided (some r), and        |
|         immediately resolve every other open entry for (ctx,nf)              |
|   * .clientFinishSpend sid -> F_anon.pollReply -> verify σ', replace note    |
+------------------------------------------------------------------------------+
```

## Model-specific mechanics (pull vs. push)

1. **Adversary-driven sub-step scheduling (`ACTNetQ`):** asynchronous steps waiting on `fnizk` or
   `fanon` are triggered by explicit network queries in `ACTNetQ n`. Because `fanon.pollReq`
   returns the lowest-index delivered unanswered handle (`AnonState.nextDeliveredReq`), the honest
   issuer records every polled handle in `seenAnonHandles` (preventing duplicate ingestion) and
   immediately answers malformed, conflicting, or `fnizk`-refused requests with `none` (the empty
   word `[]`, which satisfies every reply-length bound) so those refusal branches do not leave
   their handles unanswered at the head of `fanon`. While a delivered handle `h` remains
   unanswered, no higher-index handle `h' > h` is polled until `h` is answered (when verification
   fails or the issuer decides), whereas a lower-index handle `h' < h` delivered afterwards is
   polled concurrently. This provides local service for eligible handles, not scheduler fairness
   or eventual reply delivery.
2. **Corrupted clients:** a corrupted client `i ∈ s.corrupt` (`i ≠ 0`) injects issuance requests
   via `corruptIssueReq`, reads the honest issuer's decision and signature via `readIssueReply`,
   and submits/reads anonymous spends directly through `ACTNetQ.anon` and `fnizk`.
3. **Replay-safe cached `SpentRecord` and single-pending concurrency control:** at most one
   verified spend per `(ctx, nf)` enters `.pending` at a time; concurrent verified entries for the
   same `(ctx, nf)` wait in `.queued` so the issuer sees at most one `pendingSpend` per `(ctx, nf)`.
   When `spendRefund` accepts `(ctx, nf)` and records `(ctx, nf) ↦ (debit, changeCom, refund, sig)`,
   `resolveSpentEntries` resolves every other still-open (`.verifying`, `.queued`, or `.pending`)
   entry for `(ctx, nf)` in the same activation — replying with `(refund, sig)` on matching
   `(debit, changeCom)` and `none` on conflicts — and exact post-decision retries of
   `(ctx, nf, debit, changeCom)` receive the cached certified reply while conflicting double-spends
   reusing `(ctx, nf)` are rejected. Rejecting an active `.pending` entry marks it `.decided none`
   without writing to `spentLedger` and promotes the next `.queued` entry via
   `promoteQueuedNullifier`; a client finalizing a rejection retains its old note in its wallet
   (note retention, not a general terminal-rejection owner-recovery theorem, since a fresh
   `spendReq` samples new change randomness). Full owner-recovery and UC realization against `fact`
   are tracked in
   [#8377](https://github.com/cslib-community/cslib-frontier/issues/8377#issuecomment-7379845332).

## Main definitions

* `Cslib.Crypto.Protocols.UC.VOLEACT.VOLEACTConfig`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.VOLEACTConfig.toRelConfig`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.actAnonReqDom`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.actAnonRepDom`: protocol instantiation bundle (extending
  `VOLEACTRelConfig` with nullifier sampling and length bounds) and `fanon` domains.
* `Cslib.Crypto.Protocols.UC.VOLEACT.IssueReqWire`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.SpendReqWire`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.encSpendReqWire`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.spendReqWireDecoder`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.encSpendRepWire`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.spendRepWireDecoder`: canonical issuance and anonymous spend
  wire records and codecs.
* `Cslib.Crypto.Protocols.UC.VOLEACT.VOLEACTNote`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.SpentRecord`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.findVOLEACTNoteIdx`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.spentReplyFor`: client wallet notes and issuer ledger.
* `Cslib.Crypto.Protocols.UC.VOLEACT.ClientIssuePhase`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.ClientIssueEntry`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.IssuerIssuePhase`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.IssuerIssueEntry`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.ClientSpendPhase`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.ClientSpendEntry`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.IssuerSpendPhase`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.IssuerSpendPhase.openData?`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.VOLEACTState`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.VOLEACTState.hasPendingNullifier`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.resolveSpentEntries`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.promoteQueuedNullifier`: protocol state records, concurrency
  helpers, and views.
* `Cslib.Crypto.Protocols.UC.VOLEACT.ACTNetQ`, `Cslib.Crypto.Protocols.UC.VOLEACT.ACTNetR`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.ACTFullNetQ`, `Cslib.Crypto.Protocols.UC.VOLEACT.ACTFullNetR`:
  outer and composed network ports.
* `Cslib.Crypto.Protocols.UC.VOLEACT.voleACTInit`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.voleACTOnInput`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.voleACTOnNet`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.voleACTHybrid`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.voleACTProtocol`: hybrid and `fnizk`-composed protocols.
* `Cslib.Crypto.Protocols.UC.VOLEACT.VOLEACTState.Inv`: wallet `(V4)`/opening/signature soundness,
  pending-entry validity, empty-wallet-before-PK, and `spentNullifiers.Nodup` invariant.
* `Cslib.Crypto.Protocols.UC.VOLEACT.VOLEACTConfig.AdmitsHonestRun`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.honestIssuePhase`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.honestSpendPhase`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.honestIssueSpendEnv`: honest-word length admissibility and
  22-step end-to-end honest issue-then-spend UC environment.

## Main results

* `Cslib.Crypto.Protocols.UC.VOLEACT.voleACTHybrid_polyBounded`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.voleACTProtocol_polyBounded`: polynomial call budgets
  `pCom + pSig + 1` and `pCom + pSig + 2` (at most `1` `fnizk` call per activation).
* `Cslib.Crypto.Protocols.UC.VOLEACT.VOLEACTState.Inv.init`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.voleACTOnInput_preserves_inv`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.voleACTOnNet_preserves_inv`: `VOLEACTState.Inv` holds at
  initialization and is preserved across every party and network activation (for all `fnizk`
  replies and private coin outcomes).
* `Cslib.Crypto.Protocols.UC.VOLEACT.VOLEACTState.Inv.spend_witness_valid`: every admissible live
  wallet note produces an `actNIZKRel`-valid spend witness.
* `Cslib.Crypto.Protocols.UC.VOLEACT.resolveSpentEntries_no_open_nullifier`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.voleACTOnInput_spendRefund_resolves_spent`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.voleACTOnInput_spendRefund_reject_promotes_queued`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.voleACTOnNet_issuerFinishVerifySpend_queues_concurrent`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.voleACTOnNet_issuerPollSpend_replays_cached`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.voleACTOnNet_issuerPollSpend_rejects_conflict`: phase-closure
  lemma for `resolveSpentEntries` and handler specifications for concurrent nullifier queuing,
  rejection promotion, already-spent resolution, idempotent cached-reply replay on identical
  `(ctx, nf, debit, changeCom)`, and immediate rejection of conflicting double-spend attempts.
* `Cslib.Crypto.Protocols.UC.VOLEACT.eval_exec_voleACT_honestIssueSpend`: end-to-end 22-step
  honest issue-then-spend completeness on `exec (voleACTProtocol cfg n)` (`PMF.pure true`).

## References

* [*VOLE-ACT*][VOLEACT2026], Protocol Specification (`#issuance`, `#spending`).
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC hybrid protocols and composition.
-/

public section

namespace Cslib.Crypto.Protocols.UC.VOLEACT

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open Cslib.Crypto.AnonymousToken Cslib.Crypto.AnonymousToken.Unlinkability
open Turing.MultiTapeTM

/-! ### Protocol configuration and canonical wire codecs -/

/-- Configuration bundle for the VOLE-ACT protocol machine over embedded `fanon` and composed
`fnizk`. -/
structure VOLEACTConfig : Type where
  /-- Deterministic-evaluation word opening commitment (`Com(nf, ctx, t, r)`). -/
  com : WordOpeningCommitment
  /-- Issuer certification signature scheme (`S.keyGen`, `S.sign`, `S.verify`). -/
  sig : WordSignatureScheme
  /-- Client fresh nullifier sampler at security parameter `κ`. -/
  nullifierSample : ℕ → ProbComp (List Bool)
  /-- Strict `(V4)` credit, debit, and refund upper bound `< maxCredit κ`. -/
  maxCredit : ℕ → ℕ
  /-- Maximum application context length `≤ ctxBound κ`. -/
  ctxBound : ℕ → ℕ
  /-- Maximum `fnizk` statement word length. -/
  stmtBound : ℕ → ℕ
  /-- Maximum `fnizk` witness word length. -/
  witBound : ℕ → ℕ
  /-- Maximum `fnizk` proof word length. -/
  proofBound : ℕ → ℕ
  /-- Maximum `fanon` anonymous spend request payload length. -/
  anonReqBound : ℕ → ℕ
  /-- Maximum `fanon` anonymous spend reply payload length. -/
  anonRepBound : ℕ → ℕ

/-- Project `VOLEACTConfig` to the underlying `VOLEACTRelConfig` used by `actCom` and
`actNIZKRel`. -/
@[expose] def VOLEACTConfig.toRelConfig (cfg : VOLEACTConfig) : VOLEACTRelConfig :=
  { com := cfg.com, sig := cfg.sig, maxCredit := cfg.maxCredit }

/-- Request domain predicate for `fanon`: payload bit-length at most `cfg.anonReqBound κ`. -/
@[expose] def actAnonReqDom (cfg : VOLEACTConfig) (κ : ℕ) (w : List Bool) : Bool :=
  decide (w.length ≤ cfg.anonReqBound κ)

/-- Reply domain predicate for `fanon`: payload bit-length at most `cfg.anonRepBound κ`. -/
@[expose] def actAnonRepDom (cfg : VOLEACTConfig) (κ : ℕ) (w : List Bool) : Bool :=
  decide (w.length ≤ cfg.anonRepBound κ)

/-- Named issuance request wire payload transmitted from client `i ≠ 0` to issuer `0`. -/
structure IssueReqWire (n : ℕ) : Type where
  /-- Requesting client index (`client ≠ 0`). -/
  client : Fin (n + 1)
  /-- Application context `ctx`. -/
  ctx : List Bool
  /-- Positive credit amount `amt`. -/
  amt : ℕ
  /-- Client commitment `com`. -/
  com : List Bool
  /-- `fnizk` issuance proof `π`. -/
  proof : List Bool
  deriving DecidableEq, Repr

/-- Client-identity-free anonymous spend request payload transmitted over `fanon`. -/
structure SpendReqWire : Type where
  /-- Application context `ctx`. -/
  ctx : List Bool
  /-- Revealed nullifier `nf` of the spent token. -/
  nf : List Bool
  /-- Public debit amount `d`. -/
  debit : ℕ
  /-- Commitment `c'` to the fresh change token. -/
  changeCom : List Bool
  /-- `fnizk` spend proof `π`. -/
  proof : List Bool
  deriving DecidableEq, Repr

/-- Binary wire encoding of `SpendReqWire`. -/
enc_structure encSpendReqWire : SpendReqWire where
  ctx : encBits, nf : encBits, debit : encNat, changeCom : encBits, proof : encBits

/-- Total decoder for `encSpendReqWire`. -/
@[expose] def spendReqWireDecoder : Decoder encSpendReqWire :=
  (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits (Decoder.pair Decoder.nat
      (Decoder.pair Decoder.bits Decoder.bits)))).map
    (fun (ctx, nf, debit, changeCom, proof) => ⟨ctx, nf, debit, changeCom, proof⟩)
    (fun w => (w.ctx, w.nf, w.debit, w.changeCom, w.proof))
    (fun _ => rfl)
    (fun (ctx, nf, debit, changeCom, proof) =>
      (encSpendReqWire_apply ⟨ctx, nf, debit, changeCom, proof⟩).symm)

/-- Binary wire encoding of an anonymous spend reply (`none` = rejected, `some (refund, sig)` =
accepted with issuer refund and certification signature). -/
abbrev encSpendRepWire : Option (ℕ × List Bool) ↪ List Bool :=
  encSilentOption (encProd encNat encBits)

/-- Total decoder for `encSpendRepWire`. -/
@[expose] def spendRepWireDecoder : Decoder encSpendRepWire :=
  Decoder.option (Decoder.pair Decoder.nat Decoder.bits)

/-! ### Client wallet notes, issuer replay-safe ledger, and phase records -/

/-- A live VOLE-ACT credential held in a client's local wallet, carrying `(id, nf, ctx, credit,
refund)`, commitment opening `opening`, commitment `com`, and issuer signature `sig` on
`Conservation.wordTag com refund`. -/
structure VOLEACTNote : Type where
  /-- Handle (`2 * reqId` on issuance, `2 * sid + 1` on spend). -/
  id : ℕ
  /-- Secret note nullifier `nf`. -/
  nf : List Bool
  /-- Application context `ctx`. -/
  ctx : List Bool
  /-- Committed credit `t`. -/
  credit : ℕ
  /-- Separately granted issuer refund `x`. -/
  refund : ℕ
  /-- Commitment opening randomness `r`. -/
  opening : List Bool
  /-- Commitment `c = actCom cfg.toRelConfig κ ck nf ctx credit opening`. -/
  com : List Bool
  /-- Issuer signature `σ` certifying `Conservation.wordTag com refund`. -/
  sig : List Bool
  deriving DecidableEq, Repr

/-- Effective balance authorized by a wallet note (`credit + refund`). -/
@[expose] def VOLEACTNote.balance (note : VOLEACTNote) : ℕ :=
  note.credit + note.refund

/-- Separate `(V4)` spend admissibility check on a wallet note, matching `ACTNote.canSpend`. -/
@[expose] def VOLEACTNote.canSpend (bound debit : ℕ) (note : VOLEACTNote) : Bool :=
  decide (debit < bound ∧ note.credit < bound ∧ note.refund < bound ∧
    debit ≤ note.balance ∧ note.balance - debit < bound)

/-- Look up a live wallet note matching `(noteId, ctx)` together with its index. -/
@[expose] def findVOLEACTNoteIdx (notes : List VOLEACTNote) (noteId : ℕ) (ctx : List Bool) :
    Option (VOLEACTNote × ℕ) :=
  notes.zipIdx.find? fun ⟨note, _⟩ => note.id == noteId && note.ctx == ctx

/-- Issuer's certified spend ledger entry for `(ctx, nf)`: caches the accepted `(debit, changeCom)`
and signed reply `(refund, sig)` so exact replays receive the cached reply while conflicting
double-spends reusing `(ctx, nf)` are rejected. -/
structure SpentRecord : Type where
  /-- Application context `ctx`. -/
  ctx : List Bool
  /-- Consumed nullifier `nf`. -/
  nf : List Bool
  /-- Accepted public debit `debit`. -/
  debit : ℕ
  /-- Accepted change commitment `changeCom`. -/
  changeCom : List Bool
  /-- Issuer-chosen refund `refund`. -/
  refund : ℕ
  /-- Issuer signature on `Conservation.wordTag changeCom refund`. -/
  sig : List Bool
  deriving DecidableEq, Repr

/-- Client-side lifecycle of an issuance request. -/
inductive ClientIssuePhase : Type
  | awaitProof (hProve : ℕ) (ctx : List Bool) (amt : ℕ) (nf opening com : List Bool)
  | sentWire (ctx : List Bool) (amt : ℕ) (nf opening com proof : List Bool)
  | deliveredWire (ctx : List Bool) (amt : ℕ) (nf opening com : List Bool)
  | finalized (noteId? : Option ℕ)
  deriving DecidableEq, Repr

/-- Client-side issuance entry indexed by `reqId`. -/
structure ClientIssueEntry (n : ℕ) : Type where
  /-- Requesting client (`i ≠ 0`). -/
  client : Fin (n + 1)
  /-- Current issuance phase. -/
  phase : ClientIssuePhase
  deriving DecidableEq, Repr

/-- Issuer-side lifecycle of a named issuance request. -/
inductive IssuerIssuePhase : Type
  | verifying (hVer : ℕ)
  | pending
  | decided (sig? : Option (List Bool))
  deriving DecidableEq, Repr

/-- Issuer-side issuance entry indexed by `issuerIdx`. -/
structure IssuerIssueEntry (n : ℕ) : Type where
  /-- Corresponding client `reqId` for honest-client wire deliveries (`none` for corrupt
  injections). -/
  clientReqId : Option ℕ
  /-- Requesting client index. -/
  client : Fin (n + 1)
  /-- Application context `ctx`. -/
  ctx : List Bool
  /-- Positive credit amount `amt`. -/
  amt : ℕ
  /-- Client commitment `com`. -/
  com : List Bool
  /-- Current verification/decision phase. -/
  phase : IssuerIssuePhase
  deriving DecidableEq, Repr

/-- Client-side lifecycle of an anonymous spend request. -/
inductive ClientSpendPhase : Type
  | awaitProof (hProve noteId : ℕ) (ctx : List Bool) (debit : ℕ) (oldNf newNf : List Bool)
      (newCredit : ℕ) (newOpening newCom : List Bool)
  | awaitReply (hAnon noteId : ℕ) (ctx : List Bool) (debit : ℕ) (newNf : List Bool)
      (newCredit : ℕ) (newOpening newCom : List Bool)
  | finalized (result? : Option ACTSpendResult)
  deriving DecidableEq, Repr

/-- Client-side spend entry indexed by `sid`. -/
structure ClientSpendEntry (n : ℕ) : Type where
  /-- Spending client (`i ≠ 0`). -/
  client : Fin (n + 1)
  /-- Current spend phase. -/
  phase : ClientSpendPhase
  deriving DecidableEq, Repr

/-- Issuer-side lifecycle of an anonymous spend received over `fanon`. At most one entry per
`(ctx, nf)` is `.pending` at a time; verified concurrent entries for the same `(ctx, nf)` wait
in `.queued` until the active `.pending` entry is accepted (resolving all open entries for
`(ctx, nf)` in the same activation) or rejected (promoting the next `.queued` entry). -/
inductive IssuerSpendPhase : Type
  | verifying (hVer hAnon : ℕ) (ctx nf : List Bool) (debit : ℕ) (changeCom : List Bool)
  | queued (hAnon : ℕ) (ctx nf : List Bool) (debit : ℕ) (changeCom : List Bool)
  | pending (hAnon : ℕ) (ctx nf : List Bool) (debit : ℕ) (changeCom : List Bool)
  | decided (refund? : Option ℕ)
  deriving DecidableEq, Repr

/-- Extract `(hAnon, ctx, nf, debit, changeCom)` from an undecided `IssuerSpendPhase` entry
(`.verifying`, `.queued`, or `.pending`), returning `none` on `.decided`. -/
@[expose] def IssuerSpendPhase.openData? :
    IssuerSpendPhase → Option (ℕ × List Bool × List Bool × ℕ × List Bool)
  | .verifying _ hAnon ctx nf debit changeCom => some (hAnon, ctx, nf, debit, changeCom)
  | .queued hAnon ctx nf debit changeCom => some (hAnon, ctx, nf, debit, changeCom)
  | .pending hAnon ctx nf debit changeCom => some (hAnon, ctx, nf, debit, changeCom)
  | .decided _ => none

/-- Combined protocol state of `voleACTHybrid cfg n`. -/
structure VOLEACTState (n : ℕ) : Type where
  /-- Security parameter captured at initialization. -/
  secParam : ℕ
  /-- Static corruption set `C ⊆ Fin (n + 1)`. -/
  corrupt : Finset (Fin (n + 1))
  /-- Public commitment key sampled at initialization. -/
  ck : List Bool
  /-- Issuer verification key (`some pk` at `init` when `0 ∉ C`; set via `setCorruptPK` when
  `0 ∈ C`). -/
  issuerPK : Option (List Bool)
  /-- Issuer secret signing key (`some sk` iff `0 ∉ C`). -/
  issuerSK : Option (List Bool)
  /-- Embedded `fanon` anonymous request-reply channel state. -/
  anon : AnonState n
  /-- Client issuance entries indexed by `reqId`. -/
  clientIssues : List (ClientIssueEntry n) := []
  /-- Issuer issuance entries indexed by `issuerIdx`. -/
  issuerIssues : List (IssuerIssueEntry n) := []
  /-- Client spend entries indexed by `sid`. -/
  clientSpends : List (ClientSpendEntry n) := []
  /-- Issuer anonymous spend entries indexed by `issuerSid`. -/
  issuerSpends : List IssuerSpendPhase := []
  /-- `fanon` handles already polled by the honest issuer (ensures at-most-once ingestion). -/
  seenAnonHandles : List ℕ := []
  /-- Per-party local credential wallets. -/
  wallets : Fin (n + 1) → List VOLEACTNote := fun _ => []
  /-- Issuer certified spend ledger preventing double-spends and enabling idempotent replay. -/
  spentLedger : List SpentRecord := []

/-- Look up an already-certified `SpentRecord` for `(ctx, nf)`. -/
@[expose] def VOLEACTState.findSpentRecord {n : ℕ} (ctx nf : List Bool) (s : VOLEACTState n) :
    Option SpentRecord :=
  s.spentLedger.find? fun r => r.ctx == ctx && r.nf == nf

/-- List of `(ctx, nf)` nullifier pairs recorded in `s.spentLedger`. -/
@[expose] def VOLEACTState.spentNullifiers {n : ℕ} (s : VOLEACTState n) :
    List (List Bool × List Bool) :=
  s.spentLedger.map fun r => (r.ctx, r.nf)

/-- Reply selected from a recorded `SpentRecord`: the cached certified reply
`some (record.refund, record.sig)` when `(debit, changeCom)` match, and `none` otherwise. -/
@[expose] def spentReplyFor (record : SpentRecord) (debit : ℕ) (changeCom : List Bool) :
    Option (ℕ × List Bool) :=
  if record.debit == debit && record.changeCom == changeCom then
    some (record.refund, record.sig)
  else none

/-- Whether `s.issuerSpends` already holds a `.pending` spend entry for `(ctx, nf)`. -/
@[expose] def VOLEACTState.hasPendingNullifier {n : ℕ} (ctx nf : List Bool)
    (s : VOLEACTState n) : Bool :=
  s.issuerSpends.any fun
    | .pending _ ctx' nf' _ _ => ctx' == ctx && nf' == nf
    | _ => false

/-- Resolve every open (`.verifying`, `.queued`, or `.pending`) spend entry carrying
`(record.ctx, record.nf)`: answer each handle on `fanon` with `spentReplyFor record debit
changeCom` and mark the entry `.decided`. -/
@[expose] def resolveSpentEntries (cfg : VOLEACTConfig) {n : ℕ} (record : SpentRecord) :
    AnonState n → List IssuerSpendPhase → AnonState n × List IssuerSpendPhase
  | anon, [] => (anon, [])
  | anon, ph :: rest =>
    let step : AnonState n × IssuerSpendPhase :=
      match ph.openData? with
      | some (hAnon, ctx, nf, debit, changeCom) =>
        if ctx == record.ctx && nf == record.nf then
          let rep? := spentReplyFor record debit changeCom
          let anon' := (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) 0
            (.sendReply hAnon (encSpendRepWire rep?)) anon).2
          (anon', .decided (rep?.map Prod.fst))
        else (anon, ph)
      | none => (anon, ph)
    let tail := resolveSpentEntries cfg record step.1 rest
    (tail.1, step.2 :: tail.2)

/-- Promote the first `.queued` spend entry carrying `(ctx, nf)` to `.pending`, leaving all other
entries unchanged. -/
@[expose] def promoteQueuedNullifier (ctx nf : List Bool) :
    List IssuerSpendPhase → List IssuerSpendPhase
  | [] => []
  | ph :: rest =>
    match ph with
    | .queued hAnon ctx' nf' debit changeCom =>
      if ctx' == ctx && nf' == nf then
        .pending hAnon ctx' nf' debit changeCom :: rest
      else ph :: promoteQueuedNullifier ctx nf rest
    | _ => ph :: promoteQueuedNullifier ctx nf rest

/-- Check whether `fanonOnInput ... 0 (.sendReply hAnon repWord) a` will accept `repWord` on handle
`hAnon` (reply fits in `actAnonRepDom`, handle exists, request is delivered, and unanswered). -/
@[expose] def fanonCanSendReply (cfg : VOLEACTConfig) {n : ℕ} (hAnon : ℕ) (repWord : List Bool)
    (a : AnonState n) : Bool :=
  actAnonRepDom cfg a.secParam repWord &&
    match a.entries[hAnon]? with
    | some e => e.reqDelivered && !e.reply.isSome
    | none => false

/-! ### Network ports and views -/

/-- Outer network queries of `voleACTHybrid`: public parameter access, named issuance transport
(including `readIssueReply` for corrupted-client and network observation of issuer decisions),
embedded `fanon` routing (`anon`), and asynchronous `fnizk`/`fanon` step scheduling. -/
inductive ACTNetQ (n : ℕ) : Type
  | getParams
  | setCorruptPK (pk : List Bool)
  | clientSendIssue (reqId : ℕ)
  | deliverIssueReq (reqId : ℕ)
  | corruptIssueReq (client : Fin (n + 1)) (ctx : List Bool) (amt : ℕ) (com proof : List Bool)
  | issuerFinishVerifyIssue (issuerIdx : ℕ)
  | readIssueReply (issuerIdx : ℕ)
  | deliverIssueReply (reqId issuerIdx : ℕ) (corruptSig? : Option (List Bool))
  | clientSendSpend (sid : ℕ)
  | anon (q : RoutedNetQ (n + 1) AnonInput AnonBackQ)
  | issuerPollSpend
  | issuerFinishVerifySpend (issuerSid : ℕ)
  | clientFinishSpend (sid : ℕ)
  deriving DecidableEq, Repr

/-- Outer network replies of `voleACTHybrid`. -/
inductive ACTNetR (n : ℕ) : Type
  | params (ck : List Bool) (pk? : Option (List Bool))
  | issueWire (msg? : Option (IssueReqWire n))
  | issueReply (sig? : Option (Option (List Bool)))
  | anonReply (r : RoutedNetR AnonOutput AnonBackR)
  | ack
  deriving DecidableEq, Repr

/-- Full composed network query type of `voleACTProtocol` (outer `ACTNetQ` plus routed `fnizk`). -/
abbrev ACTFullNetQ (n : ℕ) : Type :=
  ACTNetQ n ⊕ RoutedNetQ (n + 1) NIZKInput NIZKBackQ

/-- Full composed network reply type of `voleACTProtocol`. -/
abbrev ACTFullNetR (n : ℕ) : Type :=
  ACTNetR n ⊕ RoutedNetR NIZKOutput NIZKBackR

/-- Next undecided named issuance request visible to issuer `0`. -/
@[expose] def VOLEACTState.nextPendingIssue {n : ℕ} (s : VOLEACTState n) : Option (ACTOutput n) :=
  s.issuerIssues.zipIdx.findSome? fun ⟨e, idx⟩ =>
    match e.phase with
    | .pending => some (.pendingIssue idx e.client e.ctx e.amt)
    | _ => none

/-- Next undecided anonymous spend request visible to issuer `0` (client-ID-free). -/
@[expose] def VOLEACTState.nextPendingSpend {n : ℕ} (s : VOLEACTState n) : Option (ACTOutput n) :=
  s.issuerSpends.zipIdx.findSome? fun ⟨ph, sid⟩ =>
    match ph with
    | .pending _ ctx _ debit _ => some (.pendingSpend sid ctx debit)
    | _ => none

/-! ### Protocol initialization and handlers -/

/-- Initialization of `voleACTHybrid cfg n` at `(κ, C)`: samples `ck ← cfg.com.keyGen κ`, and when
issuer `0 ∉ C` samples `(pk, sk) ← cfg.sig.keyGen κ`. -/
@[expose] def voleACTInit (cfg : VOLEACTConfig) (n κ : ℕ) (C : Finset (Fin (n + 1))) :
    ProbComp (VOLEACTState n) := do
  let ck ← cfg.com.keyGen κ
  if (0 : Fin (n + 1)) ∈ C then
    return
      { secParam := κ, corrupt := C, ck, issuerPK := none, issuerSK := none,
        anon := { secParam := κ } }
  else
    let keys ← cfg.sig.keyGen κ
    return
      { secParam := κ, corrupt := C, ck, issuerPK := some keys.1, issuerSK := some keys.2,
        anon := { secParam := κ } }

/-- Party-port activation of `voleACTHybrid cfg n` on `(i, x)`. -/
@[expose] def voleACTOnInput (cfg : VOLEACTConfig) {n : ℕ} (i : Fin (n + 1)) (x : ACTInput) :
    StateT (VOLEACTState n) (ProbOracleComp (partySpec (n + 1) NIZKInput NIZKOutput))
      (Option (ACTOutput n)) := fun s =>
  if i = 0 then
    match x with
    | .pollPendingIssue => pure (s.nextPendingIssue, s)
    | .issueDecide idx accept =>
      match s.issuerIssues[idx]? with
      | some e =>
        match e.phase with
        | .pending =>
          if accept then
            match s.issuerSK with
            | some sk => do
              let σ ← ProbOracleComp.sample (cfg.sig.sign sk (Conservation.wordTag e.com 0))
              let e' := { e with phase := .decided (some σ) }
              return (none, { s with issuerIssues := s.issuerIssues.set idx e' })
            | none => pure (none, s)
          else
            let e' := { e with phase := .decided none }
            pure (none, { s with issuerIssues := s.issuerIssues.set idx e' })
        | _ => pure (none, s)
      | none => pure (none, s)
    | .pollPendingSpend => pure (s.nextPendingSpend, s)
    | .spendRefund sid refund? =>
      match s.issuerSpends[sid]? with
      | some (.pending hAnon ctx nf debit changeCom) =>
        match s.findSpentRecord ctx nf with
        | some record =>
          let rep? := spentReplyFor record debit changeCom
          let anon' := (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) 0
            (.sendReply hAnon (encSpendRepWire rep?)) s.anon).2
          pure (none, { s with
            anon := anon'
            issuerSpends := s.issuerSpends.set sid (.decided (rep?.map Prod.fst)) })
        | none =>
          match refund? with
          | none =>
            let anon' := (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) 0
              (.sendReply hAnon (encSpendRepWire none)) s.anon).2
            let spends' := promoteQueuedNullifier ctx nf
              (s.issuerSpends.set sid (.decided none))
            pure (none, { s with anon := anon', issuerSpends := spends' })
          | some r =>
            if decide (r < cfg.maxCredit s.secParam) then
              match s.issuerSK with
              | some sk => do
                let σ' ← ProbOracleComp.sample
                  (cfg.sig.sign sk (Conservation.wordTag changeCom r))
                let repWord := encSpendRepWire (some (r, σ'))
                return if fanonCanSendReply cfg hAnon repWord s.anon then
                  let anon₁ := (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) 0
                    (.sendReply hAnon repWord) s.anon).2
                  let record : SpentRecord :=
                    { ctx, nf, debit, changeCom, refund := r, sig := σ' }
                  let spends₁ := s.issuerSpends.set sid (.decided (some r))
                  let res := resolveSpentEntries cfg record anon₁ spends₁
                  (none, { s with
                    anon := res.1
                    issuerSpends := res.2
                    spentLedger := record :: s.spentLedger })
                else (none, s)
              | none => pure (none, s)
            else pure (none, s)
      | _ => pure (none, s)
    | _ => pure (none, s)
  else
    match x with
    | .issueReq ctx amt =>
      if decide (ctx.length ≤ cfg.ctxBound s.secParam) &&
          decide (1 ≤ amt ∧ amt < cfg.maxCredit s.secParam) then do
        let nf ← ProbOracleComp.sample (cfg.nullifierSample s.secParam)
        let r ← ProbOracleComp.sample (cfg.com.openSample s.secParam)
        let c := actCom cfg.toRelConfig s.secParam s.ck nf ctx amt r
        let stmtW := encActNIZKStmt (s.ck, .issue ⟨ctx, c, amt⟩)
        let witW := encProofWitness (.issue ⟨nf, r⟩)
        let out ← ProbOracleComp.query (spec := partySpec (n + 1) NIZKInput NIZKOutput)
          (i, .prove stmtW witW)
        return match out with
          | some (.proveHandle hProve) =>
            let reqId := s.clientIssues.length
            let entry : ClientIssueEntry n :=
              { client := i, phase := .awaitProof hProve ctx amt nf r c }
            (some (.issueId reqId), { s with clientIssues := s.clientIssues ++ [entry] })
          | _ => (none, s)
      else pure (none, s)
    | .pollIssue reqId =>
      pure (match s.clientIssues[reqId]? with
        | some { client, phase := .finalized nid? } =>
          if client == i then some (.issueResult nid?) else none
        | _ => none, s)
    | .spendReq noteId ctx debit =>
      if decide (ctx.length ≤ cfg.ctxBound s.secParam) then
        match s.issuerPK, findVOLEACTNoteIdx (s.wallets i) noteId ctx with
        | some pk, some (old, _) =>
          if old.canSpend (cfg.maxCredit s.secParam) debit then do
            let nf' ← ProbOracleComp.sample (cfg.nullifierSample s.secParam)
            let r' ← ProbOracleComp.sample (cfg.com.openSample s.secParam)
            let t' := old.balance - debit
            let c' := actCom cfg.toRelConfig s.secParam s.ck nf' ctx t' r'
            let stmtW := encActNIZKStmt (s.ck, .spend ⟨pk, ctx, old.nf, debit, c'⟩)
            let witW := encProofWitness
              (.spend ⟨old.credit, old.opening, old.refund, old.sig, nf', t', r'⟩)
            let out ← ProbOracleComp.query (spec := partySpec (n + 1) NIZKInput NIZKOutput)
              (i, .prove stmtW witW)
            return match out with
              | some (.proveHandle hProve) =>
                let sid := s.clientSpends.length
                let entry : ClientSpendEntry n :=
                  { client := i,
                    phase := .awaitProof hProve noteId ctx debit old.nf nf' t' r' c' }
                (some (.spendId sid), { s with clientSpends := s.clientSpends ++ [entry] })
              | _ => (none, s)
          else pure (none, s)
        | _, _ => pure (none, s)
      else pure (none, s)
    | .pollSpend sid =>
      pure (match s.clientSpends[sid]? with
        | some { client, phase := .finalized res? } =>
          if client == i then some (.spendResult res?) else none
        | _ => none, s)
    | _ => pure (none, s)

/-- Helper finalizing a client issuance entry `reqId` upon receiving reply `sig?`. -/
@[expose] def settleClientIssue (cfg : VOLEACTConfig) {n : ℕ} (s : VOLEACTState n) (reqId : ℕ)
    (client : Fin (n + 1)) (ctx : List Bool) (amt : ℕ) (nf opening com : List Bool)
    (sig? : Option (List Bool)) : VOLEACTState n :=
  match s.issuerPK, sig? with
  | some pk, some σ =>
    if cfg.sig.verify pk (Conservation.wordTag com 0) σ then
      let nid := 2 * reqId
      let note : VOLEACTNote :=
        { id := nid, nf, ctx, credit := amt, refund := 0, opening, com, sig := σ }
      { s with
        clientIssues := s.clientIssues.set reqId { client, phase := .finalized (some nid) }
        wallets := Function.update s.wallets client (note :: s.wallets client) }
    else
      { s with clientIssues := s.clientIssues.set reqId { client, phase := .finalized none } }
  | _, _ =>
    { s with clientIssues := s.clientIssues.set reqId { client, phase := .finalized none } }

/-- Helper finalizing a client spend entry `sid` upon receiving anonymous reply `rep?`. -/
@[expose] def settleClientSpend (cfg : VOLEACTConfig) {n : ℕ} (s : VOLEACTState n) (sid : ℕ)
    (client : Fin (n + 1)) (noteId : ℕ) (ctx : List Bool) (newNf : List Bool)
    (newCredit : ℕ) (newOpening newCom : List Bool) (rep? : Option (ℕ × List Bool)) :
    VOLEACTState n :=
  match s.issuerPK, rep?, findVOLEACTNoteIdx (s.wallets client) noteId ctx with
  | some pk, some (r, σ'), some (_, idx) =>
    if decide (r < cfg.maxCredit s.secParam) &&
        cfg.sig.verify pk (Conservation.wordTag newCom r) σ' then
      let nid := 2 * sid + 1
      let newNote : VOLEACTNote :=
        { id := nid, nf := newNf, ctx, credit := newCredit, refund := r,
          opening := newOpening, com := newCom, sig := σ' }
      { s with
        clientSpends := s.clientSpends.set sid { client, phase := .finalized (some ⟨nid, r⟩) }
        wallets := Function.update s.wallets client ((s.wallets client).set idx newNote) }
    else
      { s with clientSpends := s.clientSpends.set sid { client, phase := .finalized none } }
  | _, _, _ =>
    { s with clientSpends := s.clientSpends.set sid { client, phase := .finalized none } }

/-- Network-port activation of `voleACTHybrid cfg n`. Uses `s.corrupt` as the single corruption
set, ingests each issuance `reqId` and each `fanon` handle `hAnon` at most once, replays cached
`SpentRecord` replies for exact replays while rejecting conflicting nullifier reuses, and exposes
issuer issuance decisions through `readIssueReply`. Every branch makes at most one `fnizk`
subroutine call and zero private coin draws. -/
@[expose] def voleACTOnNet (cfg : VOLEACTConfig) {n : ℕ} (q : ACTNetQ n) :
    StateT (VOLEACTState n) (ProbOracleComp (partySpec (n + 1) NIZKInput NIZKOutput))
      (ACTNetR n) := fun s =>
  match q with
  | .getParams => pure (.params s.ck s.issuerPK, s)
  | .setCorruptPK pk =>
    pure (.ack,
      if (0 : Fin (n + 1)) ∈ s.corrupt ∧ s.issuerPK.isNone then
        { s with issuerPK := some pk }
      else s)
  | .clientSendIssue reqId =>
    match s.clientIssues[reqId]? with
    | some { client, phase := .awaitProof hProve ctx amt nf opening com } => do
      let out ← ProbOracleComp.query (spec := partySpec (n + 1) NIZKInput NIZKOutput)
        (client, .pollProof hProve)
      return match out with
        | some (.proof π) =>
          let e' : ClientIssueEntry n :=
            { client, phase := .sentWire ctx amt nf opening com π }
          (.issueWire (some ⟨client, ctx, amt, com, π⟩),
            { s with clientIssues := s.clientIssues.set reqId e' })
        | _ => (.issueWire none, s)
    | _ => pure (.issueWire none, s)
  | .deliverIssueReq reqId =>
    if (0 : Fin (n + 1)) ∉ s.corrupt then
      match s.clientIssues[reqId]? with
      | some { client, phase := .sentWire ctx amt nf opening com π } => do
        let stmtW := encActNIZKStmt (s.ck, .issue ⟨ctx, com, amt⟩)
        let out ← ProbOracleComp.query (spec := partySpec (n + 1) NIZKInput NIZKOutput)
          (0, .verify stmtW π)
        return match out with
          | some (.verifyHandle hVer) =>
            let ce' : ClientIssueEntry n :=
              { client, phase := .deliveredWire ctx amt nf opening com }
            let ie : IssuerIssueEntry n :=
              { clientReqId := some reqId, client, ctx, amt, com, phase := .verifying hVer }
            (.ack, { s with
              clientIssues := s.clientIssues.set reqId ce'
              issuerIssues := s.issuerIssues ++ [ie] })
          | _ => (.ack, s)
      | _ => pure (.ack, s)
    else pure (.ack, s)
  | .corruptIssueReq client ctx amt com π =>
    if (0 : Fin (n + 1)) ∉ s.corrupt ∧ client ∈ s.corrupt ∧ client ≠ 0 ∧
        ctx.length ≤ cfg.ctxBound s.secParam ∧ 1 ≤ amt ∧ amt < cfg.maxCredit s.secParam then do
      let stmtW := encActNIZKStmt (s.ck, .issue ⟨ctx, com, amt⟩)
      let out ← ProbOracleComp.query (spec := partySpec (n + 1) NIZKInput NIZKOutput)
        (0, .verify stmtW π)
      return match out with
        | some (.verifyHandle hVer) =>
          let ie : IssuerIssueEntry n :=
            { clientReqId := none, client, ctx, amt, com, phase := .verifying hVer }
          (.ack, { s with issuerIssues := s.issuerIssues ++ [ie] })
        | _ => (.ack, s)
    else pure (.ack, s)
  | .issuerFinishVerifyIssue idx =>
    match s.issuerIssues[idx]? with
    | some e =>
      match e.phase with
      | .verifying hVer => do
        let out ← ProbOracleComp.query (spec := partySpec (n + 1) NIZKInput NIZKOutput)
          (0, .pollVerify hVer)
        return match out with
          | some (.verified true) =>
            (.ack, { s with issuerIssues := s.issuerIssues.set idx { e with phase := .pending } })
          | some (.verified false) =>
            (.ack,
              { s with issuerIssues := s.issuerIssues.set idx { e with phase := .decided none } })
          | _ => (.ack, s)
      | _ => pure (.ack, s)
    | none => pure (.ack, s)
  | .readIssueReply issuerIdx =>
    pure (match s.issuerIssues[issuerIdx]? with
      | some { phase := .decided sig?, .. } => .issueReply (some sig?)
      | _ => .issueReply none, s)
  | .deliverIssueReply reqId issuerIdx corruptSig? =>
    pure (.ack, match s.clientIssues[reqId]? with
      | some { client, phase := .sentWire ctx amt nf opening com _ } =>
        if (0 : Fin (n + 1)) ∈ s.corrupt then
          settleClientIssue cfg s reqId client ctx amt nf opening com corruptSig?
        else s
      | some { client, phase := .deliveredWire ctx amt nf opening com } =>
        if (0 : Fin (n + 1)) ∈ s.corrupt then
          settleClientIssue cfg s reqId client ctx amt nf opening com corruptSig?
        else
          match s.issuerIssues[issuerIdx]? with
          | some { clientReqId := some rid, phase := .decided sig?, .. } =>
            if rid = reqId then
              settleClientIssue cfg s reqId client ctx amt nf opening com sig?
            else s
          | _ => s
      | _ => s)
  | .clientSendSpend sid =>
    match s.clientSpends[sid]? with
    | some { client, phase := .awaitProof hProve noteId ctx debit oldNf newNf newC newO newCom } =>
      do
        let out ← ProbOracleComp.query (spec := partySpec (n + 1) NIZKInput NIZKOutput)
          (client, .pollProof hProve)
        return match out with
          | some (.proof π) =>
            let payload := encSpendReqWire ⟨ctx, oldNf, debit, newCom, π⟩
            let res := fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) client
              (.sendReq payload) s.anon
            match res.1 with
            | some (.handle hAnon) =>
              let e' : ClientSpendEntry n :=
                { client, phase := .awaitReply hAnon noteId ctx debit newNf newC newO newCom }
              (.ack, { s with anon := res.2, clientSpends := s.clientSpends.set sid e' })
            | _ => (.ack, { s with anon := res.2 })
          | _ => (.ack, s)
    | _ => pure (.ack, s)
  | .anon qAnon =>
    let res := routedPure s.corrupt (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg))
      fanonOnBackdoor qAnon s.anon
    pure (.anonReply res.1, { s with anon := res.2 })
  | .issuerPollSpend =>
    if (0 : Fin (n + 1)) ∉ s.corrupt then
      match s.issuerPK with
      | some pk =>
        let res := fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) 0 .pollReq s.anon
        match res.1 with
        | some (.req hAnon payload) =>
          if s.seenAnonHandles.contains hAnon then
            pure (.ack, { s with anon := res.2 })
          else
            let w := spendReqWireDecoder.decode payload
            if decide (encSpendReqWire w = payload ∧ w.ctx.length ≤ cfg.ctxBound s.secParam ∧
                w.debit < cfg.maxCredit s.secParam) then
              match s.findSpentRecord w.ctx w.nf with
              | some record =>
                let repWord := encSpendRepWire (spentReplyFor record w.debit w.changeCom)
                let anon' := (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) 0
                  (.sendReply hAnon repWord) res.2).2
                pure (.ack, { s with anon := anon', seenAnonHandles := hAnon :: s.seenAnonHandles })
              | none => do
                let stmtW := encActNIZKStmt (s.ck, .spend ⟨pk, w.ctx, w.nf, w.debit, w.changeCom⟩)
                let out ← ProbOracleComp.query (spec := partySpec (n + 1) NIZKInput NIZKOutput)
                  (0, .verify stmtW w.proof)
                return match out with
                  | some (.verifyHandle hVer) =>
                    let sp := IssuerSpendPhase.verifying hVer hAnon w.ctx w.nf w.debit w.changeCom
                    (.ack, { s with
                      anon := res.2
                      seenAnonHandles := hAnon :: s.seenAnonHandles
                      issuerSpends := s.issuerSpends ++ [sp] })
                  | _ =>
                    let anon' := (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) 0
                      (.sendReply hAnon (encSpendRepWire none)) res.2).2
                    (.ack, { s with anon := anon', seenAnonHandles := hAnon :: s.seenAnonHandles })
            else
              let anon' := (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) 0
                (.sendReply hAnon (encSpendRepWire none)) res.2).2
              pure (.ack, { s with anon := anon', seenAnonHandles := hAnon :: s.seenAnonHandles })
        | _ => pure (.ack, { s with anon := res.2 })
      | none => pure (.ack, s)
    else pure (.ack, s)
  | .issuerFinishVerifySpend sid =>
    match s.issuerSpends[sid]? with
    | some (.verifying hVer hAnon ctx nf debit changeCom) => do
      let out ← ProbOracleComp.query (spec := partySpec (n + 1) NIZKInput NIZKOutput)
        (0, .pollVerify hVer)
      return match out with
        | some (.verified true) =>
          match s.findSpentRecord ctx nf with
          | none =>
            let nextPh :=
              if s.hasPendingNullifier ctx nf then
                IssuerSpendPhase.queued hAnon ctx nf debit changeCom
              else
                IssuerSpendPhase.pending hAnon ctx nf debit changeCom
            (.ack, { s with issuerSpends := s.issuerSpends.set sid nextPh })
          | some record =>
            let rep? := spentReplyFor record debit changeCom
            let anon' := (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) 0
              (.sendReply hAnon (encSpendRepWire rep?)) s.anon).2
            (.ack, { s with
              anon := anon'
              issuerSpends := s.issuerSpends.set sid (.decided (rep?.map Prod.fst)) })
        | some (.verified false) =>
          let anon' := (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) 0
            (.sendReply hAnon (encSpendRepWire none)) s.anon).2
          (.ack, { s with
            anon := anon', issuerSpends := s.issuerSpends.set sid (.decided none) })
        | _ => (.ack, s)
    | _ => pure (.ack, s)
  | .clientFinishSpend sid =>
    pure (.ack, match s.clientSpends[sid]? with
      | some { client, phase := .awaitReply hAnon noteId ctx _ newNf newC newO newCom } =>
        let res := fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) client
          (.pollReply hAnon) s.anon
        match res.1 with
        | some (.reply repWord) =>
          let rep? := spendRepWireDecoder.decode repWord
          let repValid? := if encSpendRepWire rep? = repWord then rep? else none
          settleClientSpend cfg { s with anon := res.2 } sid client noteId ctx newNf newC
            newO newCom repValid?
        | _ => { s with anon := res.2 }
      | _ => s)

/-- The VOLE-ACT hybrid protocol over embedded `fanon` and replaceable `fnizk`. -/
@[expose] def voleACTHybrid (cfg : VOLEACTConfig) (n : ℕ) :
    HybridProtocol (n + 1) ACTInput (ACTOutput n) (ACTNetQ n) (ACTNetR n) NIZKInput NIZKOutput :=
  fun κ C => {
    State := VOLEACTState n
    init := voleACTInit cfg n κ C
    handle
      | .inl (i, x) => fun s =>
        if s.secParam = κ then (voleACTOnInput cfg i x).run s else pure (none, s)
      | .inr q => fun s =>
        if s.secParam = κ then (voleACTOnNet cfg q).run s else pure (.ack, s) }

/-- Composed `(n + 1)`-party VOLE-ACT protocol wired to `fnizk` via `UC.compose`. -/
@[expose] def voleACTProtocol (cfg : VOLEACTConfig) (n : ℕ) :
    Protocol (n + 1) ACTInput (ACTOutput n) (ACTFullNetQ n) (ACTFullNetR n) :=
  compose (voleACTHybrid cfg n)
    (fnizk n (actNIZKRel cfg.toRelConfig) cfg.stmtBound cfg.witBound cfg.proofBound).toProtocol

/-! ### Polynomial call budgets -/

private theorem isQB_sample_bind {Query α β : Type} {spec : Query → Type} {m k : ℕ}
    {p : ProbComp α} (hp : p.IsQueryBounded m) {f : α → ProbOracleComp spec β}
    (hf : ∀ a, OracleComp.IsQueryBounded (f a) k) :
    OracleComp.IsQueryBounded (ProbOracleComp.sample (spec := spec) p >>= f) (m + k) :=
  (Machine.isQueryBounded_sample hp).bind hf

private theorem isQB_query_pure {Query β : Type} {spec : Query → Type}
    (q : Query) (f : spec q → β) :
    OracleComp.IsQueryBounded
      (ProbOracleComp.query (spec := spec) q >>= fun a => pure (f a)) 1 := by
  have hq : OracleComp.IsQueryBounded (ProbOracleComp.query (spec := spec) q) 1 :=
    OracleComp.IsCostBounded.query (Sum.inr q)
  exact (hq.bind fun a => OracleComp.IsCostBounded.pure (f a) 0).mono (by omega)

private theorem voleACTOnInput_isQB (cfg : VOLEACTConfig) {n κ tOpen tSign tNf : ℕ}
    (hopen : (cfg.com.openSample κ).IsQueryBounded tOpen)
    (hsign : ∀ sk msg, (cfg.sig.sign sk msg).IsQueryBounded tSign)
    (hnull : (cfg.nullifierSample κ).IsQueryBounded tNf)
    (i : Fin (n + 1)) (x : ACTInput) (s : VOLEACTState n) (hsec : s.secParam = κ) :
    OracleComp.IsQueryBounded ((voleACTOnInput cfg i x).run s) (tNf + tOpen + tSign + 1) := by
  have hsign1 : ∀ sk msg (g : List Bool → Option (ACTOutput n) × VOLEACTState n),
      OracleComp.IsQueryBounded
        ((ProbOracleComp.sample (cfg.sig.sign sk msg) >>= fun σ => pure (g σ)) :
          ProbOracleComp (partySpec (n + 1) NIZKInput NIZKOutput)
            (Option (ACTOutput n) × VOLEACTState n))
        (tNf + tOpen + tSign + 1) :=
    fun sk msg g =>
      (isQB_sample_bind (hsign sk msg) fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)
  have hclient : ∀ (f : List Bool → List Bool → ProbOracleComp
      (partySpec (n + 1) NIZKInput NIZKOutput) (Option (ACTOutput n) × VOLEACTState n)),
      (∀ nf r, OracleComp.IsQueryBounded (f nf r) 1) →
      OracleComp.IsQueryBounded
        (ProbOracleComp.sample (cfg.nullifierSample s.secParam) >>= fun nf =>
          ProbOracleComp.sample (cfg.com.openSample s.secParam) >>= f nf)
        (tNf + tOpen + tSign + 1) := by
    intro f hf; rw [hsec]
    exact (isQB_sample_bind hnull fun nf =>
      isQB_sample_bind hopen fun r => hf nf r).mono (by omega)
  dsimp only [voleACTOnInput, StateT.run]
  split_ifs
  · cases x with
    | issueDecide idx accept =>
      dsimp only
      cases s.issuerIssues[idx]? with
      | none => exact .pure _ _
      | some e =>
        rcases e with ⟨_, _, _, _, _, iph⟩; cases iph <;> dsimp only <;>
          [exact .pure _ _; skip; exact .pure _ _]
        split_ifs <;> [cases s.issuerSK <;> dsimp only <;> [exact .pure _ _; exact hsign1 _ _ _];
          exact .pure _ _]
    | spendRefund sid refund? =>
      dsimp only
      cases s.issuerSpends[sid]? with
      | none => exact .pure _ _
      | some ph =>
        cases ph with
        | pending _ ctx nf _ changeCom =>
          dsimp only
          cases s.findSpentRecord ctx nf <;> [skip; exact .pure _ _]
          cases refund? <;> dsimp only <;> [exact .pure _ _; skip]
          split_ifs <;> [cases s.issuerSK <;> dsimp only <;> [exact .pure _ _; exact hsign1 _ _ _];
            exact .pure _ _]
        | _ => exact .pure _ _
    | _ => exact .pure _ _
  · cases x with
    | issueReq ctx amt =>
      dsimp only
      split_ifs <;> [exact hclient _ fun _ _ => isQB_query_pure _ _; exact .pure _ _]
    | spendReq noteId ctx debit =>
      dsimp only
      split_ifs <;> [skip; exact .pure _ _]
      cases s.issuerPK <;> [exact .pure _ _; skip]
      cases findVOLEACTNoteIdx (s.wallets i) noteId ctx <;> [exact .pure _ _; skip]
      dsimp only; split_ifs <;> [exact hclient _ fun _ _ => isQB_query_pure _ _; exact .pure _ _]
    | _ => exact .pure _ _

private theorem voleACTOnNet_isQB (cfg : VOLEACTConfig) {n : ℕ} (q : ACTNetQ n)
    (s : VOLEACTState n) : OracleComp.IsQueryBounded ((voleACTOnNet cfg q).run s) 1 := by
  cases q with
  | clientSendIssue reqId =>
    dsimp only [voleACTOnNet, StateT.run]
    cases s.clientIssues[reqId]? with
    | none => exact .pure _ 1
    | some e => rcases e with ⟨_, ph⟩; cases ph <;> dsimp only <;>
        first | exact isQB_query_pure _ _ | exact .pure _ 1
  | deliverIssueReq reqId =>
    dsimp only [voleACTOnNet, StateT.run]
    by_cases h0 : (0 : Fin (n + 1)) ∉ s.corrupt <;> simp only [h0, ↓reduceIte] <;>
      [skip; exact .pure _ 1]
    cases s.clientIssues[reqId]? with
    | none => exact .pure _ 1
    | some e => rcases e with ⟨_, ph⟩; cases ph <;> dsimp only <;>
        first | exact isQB_query_pure _ _ | exact .pure _ 1
  | corruptIssueReq _ _ _ _ _ =>
    dsimp only [voleACTOnNet, StateT.run]
    split_ifs <;> first | exact isQB_query_pure _ _ | exact .pure _ 1
  | issuerFinishVerifyIssue idx =>
    dsimp only [voleACTOnNet, StateT.run]
    cases s.issuerIssues[idx]? with
    | none => exact .pure _ 1
    | some e => rcases e with ⟨_, _, _, _, _, iph⟩; cases iph <;> dsimp only <;>
        first | exact isQB_query_pure _ _ | exact .pure _ 1
  | clientSendSpend sid =>
    dsimp only [voleACTOnNet, StateT.run]
    cases s.clientSpends[sid]? with
    | none => exact .pure _ 1
    | some e => rcases e with ⟨_, ph⟩; cases ph <;> dsimp only <;>
        first | exact isQB_query_pure _ _ | exact .pure _ 1
  | issuerPollSpend =>
    dsimp only [voleACTOnNet, StateT.run]
    by_cases h0 : (0 : Fin (n + 1)) ∉ s.corrupt <;> simp only [h0, ↓reduceIte] <;>
      [skip; exact .pure _ 1]
    cases s.issuerPK <;> [exact .pure _ 1; skip]
    cases (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) 0 .pollReq s.anon).1 with
    | none => exact .pure _ 1
    | some r =>
      cases r with
      | req hAnon payload =>
        dsimp only
        by_cases hseen : s.seenAnonHandles.contains hAnon = true <;>
          simp only [hseen, ↓reduceIte] <;> [exact .pure _ 1; skip]
        by_cases hdom : decide (encSpendReqWire (spendReqWireDecoder.decode payload) = payload ∧
            (spendReqWireDecoder.decode payload).ctx.length ≤ cfg.ctxBound s.secParam ∧
            (spendReqWireDecoder.decode payload).debit < cfg.maxCredit s.secParam) = true <;>
          simp only [hdom, ↓reduceIte]
        · cases VOLEACTState.findSpentRecord (spendReqWireDecoder.decode payload).ctx
              (spendReqWireDecoder.decode payload).nf s <;>
            dsimp only <;> first | exact isQB_query_pure _ _ | exact .pure _ 1
        · exact .pure _ 1
      | _ => exact .pure _ 1
  | issuerFinishVerifySpend sid =>
    dsimp only [voleACTOnNet, StateT.run]
    cases s.issuerSpends[sid]? <;> [exact .pure _ 1; skip]
    rename_i ph; cases ph <;> dsimp only <;> first | exact isQB_query_pure _ _ | exact .pure _ 1
  | getParams | setCorruptPK _ | readIssueReply _ | deliverIssueReply _ _ _ | anon _
      | clientFinishSpend _ =>
    dsimp only [voleACTOnNet, StateT.run]
    exact .pure _ 1

/-- `voleACTHybrid cfg n` has polynomial total call budget
`pCom + pOpen + pSigKey + pSign + pNf + 1` whenever the commitment and signature key generators,
commitment opening sampler, signature signer, and nullifier sampler have polynomial sample budgets
`pCom`, `pOpen`, `pSigKey`, `pSign`, and `pNf` (private coin draws and `fnizk` calls both count;
every party and network activation makes at most `1` call to `fnizk`). -/
theorem voleACTHybrid_polyBounded (cfg : VOLEACTConfig) (n : ℕ)
    {pCom pOpen pSigKey pSign pNf : Polynomial ℕ}
    (hcomKey : ∀ κ, (cfg.com.keyGen κ).IsQueryBounded (pCom.eval κ))
    (hopen : ∀ κ, (cfg.com.openSample κ).IsQueryBounded (pOpen.eval κ))
    (hsigKey : ∀ κ, (cfg.sig.keyGen κ).IsQueryBounded (pSigKey.eval κ))
    (hsign : ∀ κ sk msg, (cfg.sig.sign sk msg).IsQueryBounded (pSign.eval κ))
    (hnull : ∀ κ, (cfg.nullifierSample κ).IsQueryBounded (pNf.eval κ)) :
    (voleACTHybrid cfg n).PolyBounded (pCom + pOpen + pSigKey + pSign + pNf + 1) := fun κ C => by
  refine ⟨?_, fun q s => ?_⟩
  · have hinit : (voleACTInit cfg n κ C).IsQueryBounded (pCom.eval κ + pSigKey.eval κ) := by
      dsimp only [voleACTInit]
      refine (hcomKey κ).bind fun _ => ?_
      split_ifs
      · exact OracleComp.IsCostBounded.pure _ (pSigKey.eval κ)
      · simpa only [Nat.add_zero] using
          (hsigKey κ).bind fun _ => OracleComp.IsCostBounded.pure _ 0
    exact hinit.mono (by simp only [Polynomial.eval_add, Polynomial.eval_one]; omega)
  · rcases q with ⟨i, x⟩ | qNet
    · dsimp only [voleACTHybrid, StateT.run]
      split_ifs with hsec
      · exact (voleACTOnInput_isQB cfg (hopen κ) (hsign κ) (hnull κ) i x s hsec).mono
          (by simp only [Polynomial.eval_add, Polynomial.eval_one]; omega)
      · exact OracleComp.IsCostBounded.pure _ _
    · dsimp only [voleACTHybrid, StateT.run]
      split_ifs
      · exact (voleACTOnNet_isQB cfg qNet s).mono
          (by simp only [Polynomial.eval_add, Polynomial.eval_one]; omega)
      · exact OracleComp.IsCostBounded.pure _ _

/-- `voleACTProtocol cfg n` has polynomial total call budget
`pCom + pOpen + pSigKey + pSign + pNf + 2`. -/
theorem voleACTProtocol_polyBounded (cfg : VOLEACTConfig) (n : ℕ)
    {pCom pOpen pSigKey pSign pNf : Polynomial ℕ}
    (hcomKey : ∀ κ, (cfg.com.keyGen κ).IsQueryBounded (pCom.eval κ))
    (hopen : ∀ κ, (cfg.com.openSample κ).IsQueryBounded (pOpen.eval κ))
    (hsigKey : ∀ κ, (cfg.sig.keyGen κ).IsQueryBounded (pSigKey.eval κ))
    (hsign : ∀ κ sk msg, (cfg.sig.sign sk msg).IsQueryBounded (pSign.eval κ))
    (hnull : ∀ κ, (cfg.nullifierSample κ).IsQueryBounded (pNf.eval κ)) :
    (voleACTProtocol cfg n).PolyBounded (pCom + pOpen + pSigKey + pSign + pNf + 2) := by
  have h := compose_polyBounded
    (voleACTHybrid_polyBounded cfg n hcomKey hopen hsigKey hsign hnull)
    (fnizk_polyBounded n (actNIZKRel cfg.toRelConfig) cfg.stmtBound cfg.witBound cfg.proofBound)
  have hpoly : ((pCom + pOpen + pSigKey + pSign + pNf + 1) + 1) * ((0 : Polynomial ℕ) + 1) + 0 =
      pCom + pOpen + pSigKey + pSign + pNf + 2 := by
    ring
  rwa [hpoly] at h

/-! ### Wallet soundness, `(V4)` range, nullifier uniqueness, and handler preservation -/

/-- Structural soundness invariant on `VOLEACTState`: every live wallet note satisfies `(V4)` range
bounds, has a valid `actCom` opening, and carries a verified signature under `issuerPK`; every
pending client issuance/spend carries a valid commitment opening and `< maxCredit` credit; wallets
are empty while `issuerPK = none`; and `s.spentNullifiers` has no duplicates. -/
structure VOLEACTState.Inv (cfg : VOLEACTConfig) {n : ℕ} (s : VOLEACTState n) : Prop where
  /-- Every live wallet note satisfies `(V4)` bounds, valid commitment, and valid signature. -/
  wallet_ok : ∀ i, ∀ note ∈ s.wallets i,
    note.credit < cfg.maxCredit s.secParam ∧ note.refund < cfg.maxCredit s.secParam ∧
      actCom cfg.toRelConfig s.secParam s.ck note.nf note.ctx note.credit note.opening = note.com ∧
      ∀ pk, s.issuerPK = some pk →
        cfg.sig.verify pk (Conservation.wordTag note.com note.refund) note.sig = true
  /-- Pending client issuance entries hold positive `< maxCredit` amounts and valid openings. -/
  clientIssues_ok : ∀ e ∈ s.clientIssues,
    match e.phase with
    | .awaitProof _ ctx amt nf opening com =>
      1 ≤ amt ∧ amt < cfg.maxCredit s.secParam ∧
        actCom cfg.toRelConfig s.secParam s.ck nf ctx amt opening = com
    | .sentWire ctx amt nf opening com _ =>
      1 ≤ amt ∧ amt < cfg.maxCredit s.secParam ∧
        actCom cfg.toRelConfig s.secParam s.ck nf ctx amt opening = com
    | .deliveredWire ctx amt nf opening com =>
      1 ≤ amt ∧ amt < cfg.maxCredit s.secParam ∧
        actCom cfg.toRelConfig s.secParam s.ck nf ctx amt opening = com
    | .finalized _ => True
  /-- Pending client spend entries hold `< maxCredit` change credit and valid change openings. -/
  clientSpends_ok : ∀ e ∈ s.clientSpends,
    match e.phase with
    | .awaitProof _ _ ctx _ _ newNf newC newO newCom =>
      newC < cfg.maxCredit s.secParam ∧
        actCom cfg.toRelConfig s.secParam s.ck newNf ctx newC newO = newCom
    | .awaitReply _ _ ctx _ newNf newC newO newCom =>
      newC < cfg.maxCredit s.secParam ∧
        actCom cfg.toRelConfig s.secParam s.ck newNf ctx newC newO = newCom
    | .finalized _ => True
  /-- Wallets remain empty while no issuer public key is installed. -/
  pk_none_empty : s.issuerPK = none → ∀ i, s.wallets i = []
  /-- The issuer's recorded `(ctx, nf)` nullifier list has no duplicates. -/
  spent_nodup : s.spentNullifiers.Nodup

private theorem not_mem_spentNullifiers_of_findSpentRecord_eq_none {n : ℕ}
    {s : VOLEACTState n} {ctx nf : List Bool} (h : s.findSpentRecord ctx nf = none) :
    (ctx, nf) ∉ s.spentNullifiers := by
  intro hmem
  rw [VOLEACTState.spentNullifiers, List.mem_map] at hmem
  obtain ⟨r, hr, heq⟩ := hmem
  rw [Prod.mk.injEq] at heq
  have hpred : (r.ctx == ctx && r.nf == nf) = true := by
    simp only [heq.1, heq.2, beq_self_eq_true, Bool.and_self]
  have hne := List.find?_eq_none.mp h r hr
  rw [hpred] at hne
  exact hne rfl

/-- Every supported initial state of `voleACTInit` satisfies `VOLEACTState.Inv`. -/
theorem VOLEACTState.Inv.init (cfg : VOLEACTConfig) (n κ : ℕ) (C : Finset (Fin (n + 1)))
    {s : VOLEACTState n} (hs : s ∈ (ProbComp.eval (voleACTInit cfg n κ C)).support) :
    s.Inv cfg := by
  dsimp only [voleACTInit] at hs
  rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hs
  obtain ⟨ck, _, hs⟩ := hs
  split_ifs at hs
  · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hs; subst hs
    exact ⟨fun _ _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim,
      fun _ h => (List.not_mem_nil h).elim, fun _ _ => rfl, List.nodup_nil⟩
  · rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hs
    obtain ⟨keys, _, hs⟩ := hs
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hs; subst hs
    exact ⟨fun _ _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim,
      fun _ h => (List.not_mem_nil h).elim, fun h => (by cases h), List.nodup_nil⟩

private theorem inv_settleClientIssue {cfg : VOLEACTConfig} {n : ℕ}
    {s : VOLEACTState n} (hinv : s.Inv cfg) (reqId : ℕ) (client : Fin (n + 1))
    (ctx : List Bool) (amt : ℕ) (nf opening com : List Bool) (sig? : Option (List Bool))
    (hamt : amt < cfg.maxCredit s.secParam)
    (hcom : actCom cfg.toRelConfig s.secParam s.ck nf ctx amt opening = com) :
    (settleClientIssue cfg s reqId client ctx amt nf opening com sig?).Inv cfg := by
  dsimp only [VOLEACT.settleClientIssue]
  have hfin : ({ s with
      clientIssues := s.clientIssues.set reqId { client, phase := .finalized none } }).Inv cfg :=
    ⟨hinv.wallet_ok, fun e he => by
      rcases (List.mem_or_eq_of_mem_set he).symm with rfl | hmem
      · trivial
      · exact hinv.clientIssues_ok e hmem,
      hinv.clientSpends_ok, hinv.pk_none_empty, hinv.spent_nodup⟩
  cases hpk : s.issuerPK
  · dsimp only; rw [← hpk]; exact hfin
  · cases sig?
    · dsimp only; rw [← hpk]; exact hfin
    · dsimp only
      split_ifs with hv
      · rename_i pk σ
        refine ⟨fun j note hnote => ?_, fun e he => ?_, hinv.clientSpends_ok,
          fun h => (by cases h), hinv.spent_nodup⟩
        · dsimp only at hnote ⊢
          rcases eq_or_ne j client with rfl | hne
          · rw [Function.update_self, List.mem_cons] at hnote
            rcases hnote with rfl | hmem
            · exact ⟨hamt, by dsimp only; omega, hcom, fun pk' hpk' => by cases hpk'; exact hv⟩
            · have hw := hinv.wallet_ok j note hmem
              exact ⟨hw.1, hw.2.1, hw.2.2.1, fun pk' hpk' => hw.2.2.2 pk' (hpk.trans hpk')⟩
          · rw [Function.update_of_ne hne] at hnote
            have hw := hinv.wallet_ok j note hnote
            exact ⟨hw.1, hw.2.1, hw.2.2.1, fun pk' hpk' => hw.2.2.2 pk' (hpk.trans hpk')⟩
        · rcases (List.mem_or_eq_of_mem_set he).symm with rfl | hmem
          · trivial
          · exact hinv.clientIssues_ok e hmem
      · rw [← hpk]; exact hfin

private theorem inv_settleClientSpend {cfg : VOLEACTConfig} {n : ℕ}
    {s : VOLEACTState n} (hinv : s.Inv cfg) (sid : ℕ) (client : Fin (n + 1)) (noteId : ℕ)
    (ctx newNf : List Bool) (newC : ℕ) (newO newCom : List Bool) (rep? : Option (ℕ × List Bool))
    (hc : newC < cfg.maxCredit s.secParam)
    (hcom : actCom cfg.toRelConfig s.secParam s.ck newNf ctx newC newO = newCom) :
    (settleClientSpend cfg s sid client noteId ctx newNf newC newO newCom rep?).Inv cfg := by
  dsimp only [VOLEACT.settleClientSpend]
  have hfin : ({ s with
      clientSpends := s.clientSpends.set sid { client, phase := .finalized none } }).Inv cfg :=
    ⟨hinv.wallet_ok, hinv.clientIssues_ok, fun e he => by
      rcases (List.mem_or_eq_of_mem_set he).symm with rfl | hmem
      · trivial
      · exact hinv.clientSpends_ok e hmem,
      hinv.pk_none_empty, hinv.spent_nodup⟩
  cases hpk : s.issuerPK
  · dsimp only; rw [← hpk]; exact hfin
  · cases rep?
    · dsimp only; rw [← hpk]; exact hfin
    · cases findVOLEACTNoteIdx (s.wallets client) noteId ctx
      · dsimp only; rw [← hpk]; exact hfin
      · dsimp only
        split_ifs with hv
        · rename_i pk p q
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
          refine ⟨fun j note hnote => ?_, hinv.clientIssues_ok, fun e he => ?_,
            fun h => (by cases h), hinv.spent_nodup⟩
          · dsimp only at hnote ⊢
            rcases eq_or_ne j client with rfl | hne
            · rw [Function.update_self] at hnote
              rcases (List.mem_or_eq_of_mem_set hnote).symm with rfl | hmem
              · exact ⟨hc, hv.1, hcom, fun pk' hpk' => by cases hpk'; exact hv.2⟩
              · have hw := hinv.wallet_ok j note hmem
                exact ⟨hw.1, hw.2.1, hw.2.2.1, fun pk' hpk' => hw.2.2.2 pk' (hpk.trans hpk')⟩
            · rw [Function.update_of_ne hne] at hnote
              have hw := hinv.wallet_ok j note hnote
              exact ⟨hw.1, hw.2.1, hw.2.2.1, fun pk' hpk' => hw.2.2.2 pk' (hpk.trans hpk')⟩
          · rcases (List.mem_or_eq_of_mem_set he).symm with rfl | hmem
            · trivial
            · exact hinv.clientSpends_ok e hmem
        · rw [← hpk]; exact hfin

private theorem inv_of_pure_support {cfg : VOLEACTConfig} {n : ℕ} {α : Type}
    {spec : (Fin (n + 1) × NIZKInput) → Type} {a : α} {s' : VOLEACTState n}
    (hinv : s'.Inv cfg) {y : α × VOLEACTState n}
    (hy : y ∈ OracleComp.support (pure (a, s') : ProbOracleComp spec (α × VOLEACTState n))) :
    y.2.Inv cfg := by
  rw [OracleComp.eq_of_mem_supportWith_pure hy]; exact hinv

private theorem inv_of_bind_support {cfg : VOLEACTConfig} {n : ℕ} {α β : Type}
    {spec : (Fin (n + 1) × NIZKInput) → Type}
    {p : ProbOracleComp spec α} {k : α → ProbOracleComp spec (β × VOLEACTState n)}
    (hk : ∀ a y, y ∈ OracleComp.support (k a) → y.2.Inv cfg)
    {y : β × VOLEACTState n} (hy : y ∈ OracleComp.support (p >>= k)) :
    y.2.Inv cfg := by
  obtain ⟨a, _, ha⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
  exact hk a y ha

private theorem inv_onInput_issuer (cfg : VOLEACTConfig) {n : ℕ} (x : ACTInput)
    {s : VOLEACTState n} (hinv : s.Inv cfg) {y : Option (ACTOutput n) × VOLEACTState n}
    (hy : y ∈ OracleComp.support ((voleACTOnInput cfg 0 x).run s)) :
    y.2.Inv cfg := by
  have hkeep : ∀ {an iss sp},
      ({ s with anon := an, issuerIssues := iss, issuerSpends := sp }).Inv cfg :=
    ⟨hinv.wallet_ok, hinv.clientIssues_ok, hinv.clientSpends_ok, hinv.pk_none_empty,
      hinv.spent_nodup⟩
  dsimp only [voleACTOnInput, StateT.run] at hy
  simp only [↓reduceIte] at hy
  cases x with
  | issueDecide idx accept =>
    cases hget : s.issuerIssues[idx]? with
    | none => simp only [hget] at hy; exact inv_of_pure_support hinv hy
    | some e =>
      cases hph : e.phase with
      | pending =>
        simp only [hget, hph] at hy
        split_ifs at hy
        · cases hsk : s.issuerSK with
          | none => simp only [hsk] at hy; exact inv_of_pure_support hinv hy
          | some _ =>
            simp only [hsk] at hy
            refine inv_of_bind_support (fun _ _ hy' => inv_of_pure_support ?_ hy') hy
            exact ⟨hinv.wallet_ok, hinv.clientIssues_ok, hinv.clientSpends_ok,
              hinv.pk_none_empty, hinv.spent_nodup⟩
        · exact inv_of_pure_support hkeep hy
      | _ => simp only [hget, hph] at hy; exact inv_of_pure_support hinv hy
  | spendRefund sid refund? =>
    cases hget : s.issuerSpends[sid]? with
    | none => simp only [hget] at hy; exact inv_of_pure_support hinv hy
    | some ph =>
      cases ph with
      | pending _ ctx nf _ _ =>
        simp only [hget] at hy
        cases hfound : s.findSpentRecord ctx nf with
        | some _ => simp only [hfound] at hy; exact inv_of_pure_support hkeep hy
        | none =>
          simp only [hfound] at hy
          cases refund? with
          | none => exact inv_of_pure_support hkeep hy
          | some _ =>
            dsimp only at hy
            split_ifs at hy
            · have hfresh := not_mem_spentNullifiers_of_findSpentRecord_eq_none hfound
              cases hsk : s.issuerSK with
              | none => simp only [hsk] at hy; exact inv_of_pure_support hinv hy
              | some _ =>
                simp only [hsk] at hy
                refine inv_of_bind_support (fun _ _ hy' => ?_) hy
                split_ifs at hy'
                · refine inv_of_pure_support ?_ hy'
                  exact ⟨hinv.wallet_ok, hinv.clientIssues_ok, hinv.clientSpends_ok,
                    hinv.pk_none_empty, List.nodup_cons.mpr ⟨hfresh, hinv.spent_nodup⟩⟩
                · exact inv_of_pure_support hinv hy'
            · exact inv_of_pure_support hinv hy
      | _ => simp only [hget] at hy; exact inv_of_pure_support hinv hy
  | _ => dsimp only at hy; exact inv_of_pure_support hinv hy

private theorem inv_onInput_client (cfg : VOLEACTConfig) {n : ℕ} {i : Fin (n + 1)}
    (hi : i ≠ 0) (x : ACTInput) {s : VOLEACTState n} (hinv : s.Inv cfg)
    {y : Option (ACTOutput n) × VOLEACTState n}
    (hy : y ∈ OracleComp.support ((voleACTOnInput cfg i x).run s)) :
    y.2.Inv cfg := by
  dsimp only [voleACTOnInput, StateT.run] at hy
  simp only [hi, ↓reduceIte] at hy
  cases x with
  | issueReq ctx amt =>
    by_cases hg : (decide (ctx.length ≤ cfg.ctxBound s.secParam) &&
        decide (1 ≤ amt ∧ amt < cfg.maxCredit s.secParam)) = true
    · simp only [hg, ↓reduceIte] at hy
      obtain ⟨_, hpos, hamt⟩ := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hg; exact hg
      refine inv_of_bind_support (fun _ _ hy1 => inv_of_bind_support (fun _ _ hy2 =>
        inv_of_bind_support (fun out _ hy3 => ?_) hy2) hy1) hy
      cases hout : out with
      | some o =>
        cases o with
        | proveHandle _ =>
          simp only [hout] at hy3
          refine inv_of_pure_support ?_ hy3
          refine ⟨hinv.wallet_ok, fun e he => (List.mem_append.mp he).elim
            (hinv.clientIssues_ok e) (fun heq => by
              rw [List.mem_singleton] at heq; subst heq; exact ⟨hpos, hamt, rfl⟩),
            hinv.clientSpends_ok, hinv.pk_none_empty, hinv.spent_nodup⟩
        | _ => simp only [hout] at hy3; exact inv_of_pure_support hinv hy3
      | none => simp only [hout] at hy3; exact inv_of_pure_support hinv hy3
    · simp only [hg] at hy; exact inv_of_pure_support hinv hy
  | spendReq noteId ctx debit =>
    dsimp only at hy
    split_ifs at hy
    · cases hpk : s.issuerPK with
      | none => simp only [hpk] at hy; exact inv_of_pure_support hinv hy
      | some pk =>
        cases hfind : findVOLEACTNoteIdx (s.wallets i) noteId ctx with
        | none => simp only [hpk, hfind] at hy; exact inv_of_pure_support hinv hy
        | some p =>
          simp only [hpk, hfind] at hy
          by_cases hcan : p.1.canSpend (cfg.maxCredit s.secParam) debit = true
          · simp only [hcan, ↓reduceIte] at hy
            have hlt : p.1.balance - debit < cfg.maxCredit s.secParam := by
              rw [VOLEACTNote.canSpend, decide_eq_true_eq] at hcan; exact hcan.2.2.2.2
            refine inv_of_bind_support (fun _ _ hy1 => inv_of_bind_support (fun _ _ hy2 =>
              inv_of_bind_support (fun out _ hy3 => ?_) hy2) hy1) hy
            cases hout : out with
            | some o =>
              cases o with
              | proveHandle _ =>
                simp only [hout] at hy3
                refine inv_of_pure_support ?_ hy3
                refine ⟨fun j note hnote => ?_, hinv.clientIssues_ok,
                  fun e he => (List.mem_append.mp he).elim (hinv.clientSpends_ok e)
                    (fun heq => by rw [List.mem_singleton] at heq; subst heq; exact ⟨hlt, rfl⟩),
                  fun h => (by cases h), hinv.spent_nodup⟩
                have hw := hinv.wallet_ok j note hnote
                exact ⟨hw.1, hw.2.1, hw.2.2.1, fun pk' hpk' => hw.2.2.2 pk' (hpk.trans hpk')⟩
              | _ => simp only [hout] at hy3; exact inv_of_pure_support hinv hy3
            | none => simp only [hout] at hy3; exact inv_of_pure_support hinv hy3
          · simp only [hcan] at hy; exact inv_of_pure_support hinv hy
    · exact inv_of_pure_support hinv hy
  | _ => dsimp only at hy; exact inv_of_pure_support hinv hy

/-- Handler-level invariant preservation for `voleACTOnInput`: every state in the support of any
party-port activation (across all `fnizk` replies and private coins) preserves `VOLEACTState.Inv`.
-/
theorem voleACTOnInput_preserves_inv (cfg : VOLEACTConfig) {n : ℕ} (i : Fin (n + 1))
    (x : ACTInput) {s : VOLEACTState n} (hinv : s.Inv cfg)
    {y : Option (ACTOutput n) × VOLEACTState n}
    (hy : y ∈ OracleComp.support ((voleACTOnInput cfg i x).run s)) :
    y.2.Inv cfg := by
  by_cases hi : i = 0
  · subst hi; exact inv_onInput_issuer cfg x hinv hy
  · exact inv_onInput_client cfg hi x hinv hy

private theorem inv_update_clientIssues_at {cfg : VOLEACTConfig} {n : ℕ} {s : VOLEACTState n}
    (hinv : s.Inv cfg) {reqId : ℕ} {eNew : ClientIssueEntry n}
    (heNew : match eNew.phase with
      | .awaitProof _ ctx amt nf opening com =>
        1 ≤ amt ∧ amt < cfg.maxCredit s.secParam ∧
          actCom cfg.toRelConfig s.secParam s.ck nf ctx amt opening = com
      | .sentWire ctx amt nf opening com _ =>
        1 ≤ amt ∧ amt < cfg.maxCredit s.secParam ∧
          actCom cfg.toRelConfig s.secParam s.ck nf ctx amt opening = com
      | .deliveredWire ctx amt nf opening com =>
        1 ≤ amt ∧ amt < cfg.maxCredit s.secParam ∧
          actCom cfg.toRelConfig s.secParam s.ck nf ctx amt opening = com
      | .finalized _ => True)
    (iss' : List (IssuerIssueEntry n)) :
    ({ s with clientIssues := s.clientIssues.set reqId eNew, issuerIssues := iss' }).Inv cfg :=
  ⟨hinv.wallet_ok, fun e he => by
    rcases (List.mem_or_eq_of_mem_set he).symm with rfl | hm
    · exact heNew
    · exact hinv.clientIssues_ok e hm,
    hinv.clientSpends_ok, hinv.pk_none_empty, hinv.spent_nodup⟩

private theorem inv_onNet_setup_send {cfg : VOLEACTConfig} {n : ℕ} {q : ACTNetQ n}
    {s : VOLEACTState n} (hinv : s.Inv cfg)
    (hq : q = .getParams ∨ (∃ pk, q = .setCorruptPK pk) ∨ (∃ r, q = .clientSendIssue r) ∨
      (∃ r, q = .deliverIssueReq r))
    {y : ACTNetR n × VOLEACTState n}
    (hy : y ∈ OracleComp.support ((voleACTOnNet cfg q).run s)) :
    y.2.Inv cfg := by
  rcases hq with rfl | ⟨pk, rfl⟩ | ⟨reqId, rfl⟩ | ⟨reqId, rfl⟩
  · exact inv_of_pure_support hinv hy
  · dsimp only [voleACTOnNet, StateT.run] at hy
    rw [OracleComp.eq_of_mem_supportWith_pure hy]; dsimp only
    split_ifs with hg
    · have hnone := Option.isNone_iff_eq_none.mp hg.2
      exact ⟨fun j note hm => (by rw [hinv.pk_none_empty hnone j] at hm; cases hm),
        hinv.clientIssues_ok, hinv.clientSpends_ok, fun h => (by cases h), hinv.spent_nodup⟩
    · exact hinv
  · dsimp only [voleACTOnNet, StateT.run] at hy
    cases hget : s.clientIssues[reqId]? with
    | none => simp only [hget] at hy; exact inv_of_pure_support hinv hy
    | some e =>
      have hok := hinv.clientIssues_ok e (List.mem_of_getElem? hget)
      rcases e with ⟨_, ph⟩
      cases ph with
      | awaitProof hP ctx amt nf op com =>
        simp only [hget] at hy
        dsimp only at hok
        refine inv_of_bind_support (fun out _ hy' => ?_) hy
        cases hout : out with
        | some o =>
          cases o with
          | proof π =>
            simp only [hout] at hy'
            exact inv_of_pure_support (inv_update_clientIssues_at hinv hok _) hy'
          | _ => simp only [hout] at hy'; exact inv_of_pure_support hinv hy'
        | none => simp only [hout] at hy'; exact inv_of_pure_support hinv hy'
      | _ => simp only [hget] at hy; exact inv_of_pure_support hinv hy
  · dsimp only [voleACTOnNet, StateT.run] at hy
    by_cases h0 : (0 : Fin (n + 1)) ∉ s.corrupt <;> simp only [h0, ↓reduceIte] at hy
    · cases hget : s.clientIssues[reqId]? with
      | none => simp only [hget] at hy; exact inv_of_pure_support hinv hy
      | some e =>
        have hok := hinv.clientIssues_ok e (List.mem_of_getElem? hget)
        rcases e with ⟨_, ph⟩
        cases ph with
        | sentWire ctx amt nf op com π =>
          simp only [hget] at hy
          dsimp only at hok
          refine inv_of_bind_support (fun out _ hy' => ?_) hy
          cases hout : out with
          | some o =>
            cases o with
            | verifyHandle hV =>
              simp only [hout] at hy'
              exact inv_of_pure_support (inv_update_clientIssues_at hinv hok _) hy'
            | _ => simp only [hout] at hy'; exact inv_of_pure_support hinv hy'
          | none => simp only [hout] at hy'; exact inv_of_pure_support hinv hy'
        | _ => simp only [hget] at hy; exact inv_of_pure_support hinv hy
    · exact inv_of_pure_support hinv hy

private theorem inv_onNet_issue_reply {cfg : VOLEACTConfig} {n : ℕ} {q : ACTNetQ n}
    {s : VOLEACTState n} (hinv : s.Inv cfg)
    (hq : (∃ c ctx a cm pf, q = .corruptIssueReq c ctx a cm pf) ∨
      (∃ idx, q = .issuerFinishVerifyIssue idx) ∨ (∃ idx, q = .readIssueReply idx) ∨
      (∃ r idx cs, q = .deliverIssueReply r idx cs))
    {y : ACTNetR n × VOLEACTState n}
    (hy : y ∈ OracleComp.support ((voleACTOnNet cfg q).run s)) :
    y.2.Inv cfg := by
  have hnoop : ∀ {iss : List (IssuerIssueEntry n)}, ({ s with issuerIssues := iss }).Inv cfg :=
    ⟨hinv.wallet_ok, hinv.clientIssues_ok, hinv.clientSpends_ok, hinv.pk_none_empty,
      hinv.spent_nodup⟩
  rcases hq with ⟨c, ctx, a, cm, pf, rfl⟩ | ⟨idx, rfl⟩ | ⟨idx, rfl⟩ | ⟨reqId, idx, cs, rfl⟩
  · dsimp only [voleACTOnNet, StateT.run] at hy
    split_ifs at hy
    · refine inv_of_bind_support (fun out _ hy' => ?_) hy
      cases hout : out with
      | some o =>
        cases o with
        | verifyHandle _ => simp only [hout] at hy'; exact inv_of_pure_support hnoop hy'
        | _ => simp only [hout] at hy'; exact inv_of_pure_support hinv hy'
      | none => simp only [hout] at hy'; exact inv_of_pure_support hinv hy'
    · exact inv_of_pure_support hinv hy
  · dsimp only [voleACTOnNet, StateT.run] at hy
    cases hget : s.issuerIssues[idx]? with
    | none => simp only [hget] at hy; exact inv_of_pure_support hinv hy
    | some e =>
      cases hph : e.phase with
      | verifying _ =>
        simp only [hget, hph] at hy
        refine inv_of_bind_support (fun out _ hy' => ?_) hy
        cases hout : out with
        | some o =>
          cases o with
          | verified b =>
            cases b <;> simp only [hout] at hy' <;> exact inv_of_pure_support hnoop hy'
          | _ => simp only [hout] at hy'; exact inv_of_pure_support hinv hy'
        | none => simp only [hout] at hy'; exact inv_of_pure_support hinv hy'
      | _ => simp only [hget, hph] at hy; exact inv_of_pure_support hinv hy
  · exact inv_of_pure_support hinv hy
  · dsimp only [voleACTOnNet, StateT.run] at hy
    rw [OracleComp.eq_of_mem_supportWith_pure hy]; dsimp only
    cases hget : s.clientIssues[reqId]?
    · exact hinv
    · rename_i e
      have hok := hinv.clientIssues_ok e (List.mem_of_getElem? hget)
      rcases e with ⟨_, ph⟩
      cases ph <;> dsimp only
      · exact hinv
      · split_ifs
        · exact inv_settleClientIssue hinv _ _ _ _ _ _ _ _ hok.2.1 hok.2.2
        · exact hinv
      · split_ifs
        · exact inv_settleClientIssue hinv _ _ _ _ _ _ _ _ hok.2.1 hok.2.2
        · cases s.issuerIssues[idx]?
          · exact hinv
          · rename_i ie
            rcases ie with ⟨rid?, _, _, _, _, iph⟩
            cases rid? <;> cases iph <;> dsimp only <;>
              first | (split_ifs
                       · exact inv_settleClientIssue hinv _ _ _ _ _ _ _ _ hok.2.1 hok.2.2
                       · exact hinv)
                    | exact hinv
      · exact hinv

private theorem inv_onNet_spend_client {cfg : VOLEACTConfig} {n : ℕ} {q : ACTNetQ n}
    {s : VOLEACTState n} (hinv : s.Inv cfg)
    (hq : (∃ sid, q = .clientSendSpend sid) ∨ (∃ sid, q = .clientFinishSpend sid))
    {y : ACTNetR n × VOLEACTState n}
    (hy : y ∈ OracleComp.support ((voleACTOnNet cfg q).run s)) :
    y.2.Inv cfg := by
  have hnoop : ∀ {an : AnonState n}, ({ s with anon := an }).Inv cfg :=
    ⟨hinv.wallet_ok, hinv.clientIssues_ok, hinv.clientSpends_ok, hinv.pk_none_empty,
      hinv.spent_nodup⟩
  rcases hq with ⟨sid, rfl⟩ | ⟨sid, rfl⟩
  · dsimp only [voleACTOnNet, StateT.run] at hy
    cases hget : s.clientSpends[sid]? with
    | none => simp only [hget] at hy; exact inv_of_pure_support hinv hy
    | some e =>
      have hok := hinv.clientSpends_ok e (List.mem_of_getElem? hget)
      rcases e with ⟨client, ph⟩
      cases ph with
      | awaitProof hP nId ctx d oldNf newNf newC newO newCom =>
        simp only [hget] at hy
        dsimp only at hok
        refine inv_of_bind_support (fun out _ hy' => ?_) hy
        cases hout : out with
        | some o =>
          cases o with
          | proof π =>
            cases han : (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) client
                (.sendReq (encSpendReqWire ⟨ctx, oldNf, d, newCom, π⟩)) s.anon).1
            · simp only [hout, han] at hy'; exact inv_of_pure_support hnoop hy'
            · rename_i ao
              cases ao with
              | handle hA =>
                simp only [hout, han] at hy'
                refine inv_of_pure_support ?_ hy'
                refine ⟨hinv.wallet_ok, hinv.clientIssues_ok, fun e' he' => ?_,
                  hinv.pk_none_empty, hinv.spent_nodup⟩
                rcases (List.mem_or_eq_of_mem_set he').symm with rfl | hm
                · exact hok
                · exact hinv.clientSpends_ok e' hm
              | _ => simp only [hout, han] at hy'; exact inv_of_pure_support hnoop hy'
          | _ => simp only [hout] at hy'; exact inv_of_pure_support hinv hy'
        | none => simp only [hout] at hy'; exact inv_of_pure_support hinv hy'
      | _ => simp only [hget] at hy; exact inv_of_pure_support hinv hy
  · dsimp only [voleACTOnNet, StateT.run] at hy
    rw [OracleComp.eq_of_mem_supportWith_pure hy]; dsimp only
    cases hget : s.clientSpends[sid]?
    · exact hinv
    · rename_i e
      have hok := hinv.clientSpends_ok e (List.mem_of_getElem? hget)
      rcases e with ⟨client, ph⟩
      cases ph <;> dsimp only
      · exact hinv
      · cases (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) client
            (.pollReply _) s.anon).1
        · exact hnoop
        · rename_i r
          cases r
          · exact hnoop
          · exact hnoop
          · dsimp only
            exact inv_settleClientSpend (s := { s with anon := _ })
              hnoop _ _ _ _ _ _ _ _ _ hok.1 hok.2
      · exact hinv

private theorem inv_onNet_issuerPollSpend {cfg : VOLEACTConfig} {n : ℕ} {s : VOLEACTState n}
    (hinv : s.Inv cfg) {y : ACTNetR n × VOLEACTState n}
    (hy : y ∈ OracleComp.support ((voleACTOnNet cfg .issuerPollSpend).run s)) :
    y.2.Inv cfg := by
  have hnoop : ∀ {an : AnonState n} {seen : List ℕ} {isp : List IssuerSpendPhase},
      ({ s with anon := an, seenAnonHandles := seen, issuerSpends := isp }).Inv cfg :=
    ⟨hinv.wallet_ok, hinv.clientIssues_ok, hinv.clientSpends_ok, hinv.pk_none_empty,
      hinv.spent_nodup⟩
  dsimp only [voleACTOnNet, StateT.run] at hy
  by_cases h0 : (0 : Fin (n + 1)) ∉ s.corrupt <;>
    simp only [h0, not_false_eq_true, ↓reduceIte] at hy
  · cases hpk : s.issuerPK
    · simp only [hpk] at hy; exact inv_of_pure_support hinv hy
    · rw [hpk] at hnoop
      cases han : (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) 0 .pollReq s.anon).1
      · simp only [hpk, han] at hy; exact inv_of_pure_support hnoop hy
      · rename_i r
        cases r with
        | req hA payload =>
          simp only [hpk, han] at hy
          by_cases hseen : s.seenAnonHandles.contains hA = true <;>
            simp only [hseen, ↓reduceIte] at hy
          · exact inv_of_pure_support hnoop hy
          · by_cases hdom : decide (encSpendReqWire (spendReqWireDecoder.decode payload) =
                payload ∧ (spendReqWireDecoder.decode payload).ctx.length ≤
                  cfg.ctxBound s.secParam ∧
                (spendReqWireDecoder.decode payload).debit < cfg.maxCredit s.secParam) = true <;>
              simp only [hdom, Bool.false_eq_true, ↓reduceIte] at hy
            · cases hrec : VOLEACTState.findSpentRecord (spendReqWireDecoder.decode payload).ctx
                  (spendReqWireDecoder.decode payload).nf s with
              | none =>
                simp only [hrec] at hy
                refine inv_of_bind_support (fun out _ hy' => ?_) hy
                cases hout : out with
                | some o =>
                  cases o with
                  | verifyHandle _ =>
                    simp only [hout] at hy'
                    refine inv_of_pure_support ?_ hy'
                    refine ⟨fun j note hnote => ?_, hinv.clientIssues_ok,
                      hinv.clientSpends_ok, fun h => (by cases h), hinv.spent_nodup⟩
                    have hw := hinv.wallet_ok j note hnote
                    exact ⟨hw.1, hw.2.1, hw.2.2.1, fun pk' hpk' => hw.2.2.2 pk' (hpk.trans hpk')⟩
                  | _ => simp only [hout] at hy'; exact inv_of_pure_support hnoop hy'
                | none => simp only [hout] at hy'; exact inv_of_pure_support hnoop hy'
              | some _ => simp only [hrec] at hy; exact inv_of_pure_support hnoop hy
            · exact inv_of_pure_support hnoop hy
        | _ => simp only [hpk, han] at hy; exact inv_of_pure_support hnoop hy
  · exact inv_of_pure_support hinv hy

private theorem inv_onNet_spend_issuer {cfg : VOLEACTConfig} {n : ℕ} {q : ACTNetQ n}
    {s : VOLEACTState n} (hinv : s.Inv cfg)
    (hq : (∃ qa, q = .anon qa) ∨ q = .issuerPollSpend ∨ (∃ sid, q = .issuerFinishVerifySpend sid))
    {y : ACTNetR n × VOLEACTState n}
    (hy : y ∈ OracleComp.support ((voleACTOnNet cfg q).run s)) :
    y.2.Inv cfg := by
  have hnoop : ∀ {an : AnonState n} {seen : List ℕ} {isp : List IssuerSpendPhase},
      ({ s with anon := an, seenAnonHandles := seen, issuerSpends := isp }).Inv cfg :=
    ⟨hinv.wallet_ok, hinv.clientIssues_ok, hinv.clientSpends_ok, hinv.pk_none_empty,
      hinv.spent_nodup⟩
  rcases hq with ⟨qa, rfl⟩ | rfl | ⟨sid, rfl⟩
  · exact inv_of_pure_support hnoop hy
  · exact inv_onNet_issuerPollSpend hinv hy
  · dsimp only [voleACTOnNet, StateT.run] at hy
    cases hget : s.issuerSpends[sid]? with
    | none => simp only [hget] at hy; exact inv_of_pure_support hinv hy
    | some ph =>
      cases ph with
      | verifying _ _ ctx nf _ _ =>
        simp only [hget] at hy
        refine inv_of_bind_support (fun out _ hy' => ?_) hy
        cases hout : out with
        | some o =>
          cases o with
          | verified b =>
            cases b
            · simp only [hout] at hy'; exact inv_of_pure_support hnoop hy'
            · simp only [hout] at hy'
              cases hrec : s.findSpentRecord ctx nf
              · simp only [hrec] at hy'; exact inv_of_pure_support hnoop hy'
              · simp only [hrec] at hy'; exact inv_of_pure_support hnoop hy'
          | _ => simp only [hout] at hy'; exact inv_of_pure_support hnoop hy'
        | none => simp only [hout] at hy'; exact inv_of_pure_support hnoop hy'
      | _ => simp only [hget] at hy; exact inv_of_pure_support hinv hy

/-- Handler-level invariant preservation for `voleACTOnNet`: every state in the support of any
network activation preserves `VOLEACTState.Inv`. -/
theorem voleACTOnNet_preserves_inv (cfg : VOLEACTConfig) {n : ℕ} (q : ACTNetQ n)
    {s : VOLEACTState n} (hinv : s.Inv cfg)
    {y : ACTNetR n × VOLEACTState n}
    (hy : y ∈ OracleComp.support ((voleACTOnNet cfg q).run s)) :
    y.2.Inv cfg := by
  cases q with
  | getParams => exact inv_onNet_setup_send hinv (Or.inl rfl) hy
  | setCorruptPK pk => exact inv_onNet_setup_send hinv (Or.inr (Or.inl ⟨pk, rfl⟩)) hy
  | clientSendIssue r => exact inv_onNet_setup_send hinv (Or.inr (Or.inr (Or.inl ⟨r, rfl⟩))) hy
  | deliverIssueReq r => exact inv_onNet_setup_send hinv (Or.inr (Or.inr (Or.inr ⟨r, rfl⟩))) hy
  | corruptIssueReq c ctx a cm pf =>
    exact inv_onNet_issue_reply hinv (Or.inl ⟨c, ctx, a, cm, pf, rfl⟩) hy
  | issuerFinishVerifyIssue idx =>
    exact inv_onNet_issue_reply hinv (Or.inr (Or.inl ⟨idx, rfl⟩)) hy
  | readIssueReply idx =>
    exact inv_onNet_issue_reply hinv (Or.inr (Or.inr (Or.inl ⟨idx, rfl⟩))) hy
  | deliverIssueReply r idx cs =>
    exact inv_onNet_issue_reply hinv (Or.inr (Or.inr (Or.inr ⟨r, idx, cs, rfl⟩))) hy
  | clientSendSpend sid => exact inv_onNet_spend_client hinv (Or.inl ⟨sid, rfl⟩) hy
  | clientFinishSpend sid => exact inv_onNet_spend_client hinv (Or.inr ⟨sid, rfl⟩) hy
  | anon qa => exact inv_onNet_spend_issuer hinv (Or.inl ⟨qa, rfl⟩) hy
  | issuerPollSpend => exact inv_onNet_spend_issuer hinv (Or.inr (Or.inl rfl)) hy
  | issuerFinishVerifySpend sid =>
    exact inv_onNet_spend_issuer hinv (Or.inr (Or.inr ⟨sid, rfl⟩)) hy

/-- Every live wallet note in a `VOLEACTState.Inv` state that passes `VOLEACTNote.canSpend` yields
a valid `actNIZKRel` spend statement and witness for any fresh change nullifier and opening. -/
theorem VOLEACTState.Inv.spend_witness_valid {cfg : VOLEACTConfig} {n : ℕ} {s : VOLEACTState n}
    (hinv : s.Inv cfg) {i : Fin (n + 1)} {old : VOLEACTNote} (hold : old ∈ s.wallets i)
    {pk : List Bool} (hpk : s.issuerPK = some pk) {debit : ℕ}
    (hcan : old.canSpend (cfg.maxCredit s.secParam) debit = true)
    (nf' r' : List Bool) :
    let t' := old.balance - debit
    let c' := actCom cfg.toRelConfig s.secParam s.ck nf' old.ctx t' r'
    actNIZKRel cfg.toRelConfig s.secParam
      (encActNIZKStmt (s.ck, .spend ⟨pk, old.ctx, old.nf, debit, c'⟩))
      (encProofWitness (.spend ⟨old.credit, old.opening, old.refund, old.sig, nf', t', r'⟩)) =
        true := by
  obtain ⟨hcred, href, hcom, hsig⟩ := hinv.wallet_ok i old hold
  rw [VOLEACTNote.canSpend, decide_eq_true_eq, VOLEACTNote.balance] at hcan
  rw [actNIZKRel_spend_iff]
  exact ⟨by rw [hcom]; exact hsig pk hpk, rfl, hcan.2.2.2.1, rfl, hcred, href, hcan.2.2.2.2, hcan.1⟩

/-! ### Concurrent nullifier queuing, same-activation resolution, and cached spend replay -/

/-- After `resolveSpentEntries cfg record anon l`, no entry in the resulting spend list remains
open (`.verifying`, `.queued`, or `.pending`) for `(record.ctx, record.nf)`. -/
theorem resolveSpentEntries_no_open_nullifier (cfg : VOLEACTConfig) {n : ℕ}
    (record : SpentRecord) (anon : AnonState n) (l : List IssuerSpendPhase) :
    ∀ ph ∈ (resolveSpentEntries cfg record anon l).2,
      ∀ hAnon debit changeCom,
        ph.openData? ≠ some (hAnon, record.ctx, record.nf, debit, changeCom) := by
  induction l generalizing anon with
  | nil => intro _ hm; exact (List.not_mem_nil hm).elim
  | cons hd tl ih =>
    intro ph hm hAnon debit changeCom
    simp only [resolveSpentEntries, List.mem_cons] at hm
    rcases hm with rfl | htl
    · cases hhd : hd.openData? with
      | none =>
        simp only [hhd]
        intro h; cases h
      | some d =>
        rcases d with ⟨hA, ctx, nf, deb, cCom⟩
        by_cases hmatch : (ctx == record.ctx && nf == record.nf) = true
        · simp only [hmatch, ↓reduceIte, IssuerSpendPhase.openData?]
          intro h; cases h
        · intro heq
          simp only [hmatch, Bool.false_eq_true, ↓reduceIte] at heq
          simp only [hhd, Option.some.injEq, Prod.mk.injEq] at heq
          rcases heq with ⟨_, hctx, hnf, _, _⟩
          exact hmatch (by simp only [hctx, hnf, beq_self_eq_true, Bool.and_self])
    · exact ih _ ph htl hAnon debit changeCom

/-- When `spendRefund sid refund?` runs on a `.pending` spend whose `(ctx, nf)` already has a
recorded `SpentRecord`, it answers `hAnon` on `fanon` with `spentReplyFor record debit changeCom`
(replaying `(record.refund, record.sig)` on a match or `none` on a conflict) and marks `sid`
`.decided`. -/
theorem voleACTOnInput_spendRefund_resolves_spent (cfg : VOLEACTConfig) {n : ℕ}
    (s : VOLEACTState n) (sid hAnon debit : ℕ) (ctx nf changeCom : List Bool)
    (refund? : Option ℕ)
    (hpend : s.issuerSpends[sid]? = some (.pending hAnon ctx nf debit changeCom))
    {record : SpentRecord} (hfound : s.findSpentRecord ctx nf = some record) :
    let rep? := spentReplyFor record debit changeCom
    (voleACTOnInput cfg 0 (.spendRefund sid refund?)).run s =
      pure (none, { s with
        anon := (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) 0
          (.sendReply hAnon (encSpendRepWire rep?)) s.anon).2
        issuerSpends := s.issuerSpends.set sid (.decided (rep?.map Prod.fst)) }) := by
  simp only [voleACTOnInput, StateT.run, ↓reduceIte, hpend, hfound]

/-- When `spendRefund sid none` rejects a `.pending` spend for a fresh `(ctx, nf)`, it answers
`hAnon` on `fanon` with `encSpendRepWire none`, marks `sid` `.decided none`, and promotes the first
`.queued` spend for `(ctx, nf)` via `promoteQueuedNullifier`. -/
theorem voleACTOnInput_spendRefund_reject_promotes_queued (cfg : VOLEACTConfig) {n : ℕ}
    (s : VOLEACTState n) (sid hAnon debit : ℕ) (ctx nf changeCom : List Bool)
    (hpend : s.issuerSpends[sid]? = some (.pending hAnon ctx nf debit changeCom))
    (hfresh : s.findSpentRecord ctx nf = none) :
    (voleACTOnInput cfg 0 (.spendRefund sid none)).run s =
      pure (none, { s with
        anon := (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) 0
          (.sendReply hAnon (encSpendRepWire none)) s.anon).2
        issuerSpends := promoteQueuedNullifier ctx nf
          (s.issuerSpends.set sid (.decided none)) }) := by
  simp only [voleACTOnInput, StateT.run, ↓reduceIte, hpend, hfresh]

/-- When `issuerFinishVerifySpend sid` receives a `true` verification verdict for a fresh
`(ctx, nf)` that already has a `.pending` entry (`s.hasPendingNullifier ctx nf = true`), it holds
`sid` in `.queued` so the issuer sees at most one `pendingSpend` per `(ctx, nf)`. -/
theorem voleACTOnNet_issuerFinishVerifySpend_queues_concurrent (cfg : VOLEACTConfig) {n : ℕ}
    (s : VOLEACTState n) (sid hVer hAnon debit : ℕ) (ctx nf changeCom : List Bool)
    (hver : s.issuerSpends[sid]? = some (.verifying hVer hAnon ctx nf debit changeCom))
    (hfresh : s.findSpentRecord ctx nf = none)
    (hhas : s.hasPendingNullifier ctx nf = true) :
    (voleACTOnNet cfg (.issuerFinishVerifySpend sid)).run s =
      (ProbOracleComp.query (spec := partySpec (n + 1) NIZKInput NIZKOutput)
        (0, .pollVerify hVer) >>= fun out =>
        pure (match out with
          | some (.verified true) =>
            (.ack, { s with
              issuerSpends := s.issuerSpends.set sid
                (.queued hAnon ctx nf debit changeCom) })
          | some (.verified false) =>
            let anon' := (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) 0
              (.sendReply hAnon (encSpendRepWire none)) s.anon).2
            (.ack, { s with
              anon := anon', issuerSpends := s.issuerSpends.set sid (.decided none) })
          | _ => (.ack, s))) := by
  simp only [voleACTOnNet, StateT.run, hver, hfresh, hhas, ↓reduceIte]

/-- Idempotent cached-reply replay: when `issuerPollSpend` reads an unseen `fanon` handle carrying
a valid `SpendReqWire` whose `(ctx, nf, debit, changeCom)` matches a recorded `SpentRecord`, it
replies directly with the cached certified reply `some (record.refund, record.sig)` without
modifying `issuerSpends` or `spentLedger`. -/
theorem voleACTOnNet_issuerPollSpend_replays_cached (cfg : VOLEACTConfig) {n : ℕ}
    (s : VOLEACTState n) (h0 : (0 : Fin (n + 1)) ∉ s.corrupt) {pk : List Bool}
    (hpk : s.issuerPK = some pk) {hAnon : ℕ} {w : SpendReqWire}
    (hpoll : s.anon.nextDeliveredReq = some (hAnon, encSpendReqWire w))
    (hunseen : hAnon ∉ s.seenAnonHandles)
    (hctx : w.ctx.length ≤ cfg.ctxBound s.secParam)
    (hdeb : w.debit < cfg.maxCredit s.secParam)
    {record : SpentRecord} (hfound : s.findSpentRecord w.ctx w.nf = some record)
    (hmatch : record.debit = w.debit ∧ record.changeCom = w.changeCom) :
    (voleACTOnNet cfg .issuerPollSpend).run s =
      pure (.ack, { s with
        anon := (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) 0
          (.sendReply hAnon (encSpendRepWire (some (record.refund, record.sig)))) s.anon).2
        seenAnonHandles := hAnon :: s.seenAnonHandles }) := by
  have hnotc : s.seenAnonHandles.contains hAnon = false :=
    Bool.eq_false_iff.mpr fun hc => hunseen (List.contains_iff_mem.mp hc)
  have hdec : spendReqWireDecoder.decode (encSpendReqWire w) = w :=
    spendReqWireDecoder.decode_enc w
  simp only [voleACTOnNet, StateT.run, h0, hpk, fanonOnInput, hpoll, Option.map_some, hnotc,
    Bool.false_eq_true, hdec, hctx, hdeb, and_self, decide_true, hfound, spentReplyFor, hmatch.1,
    hmatch.2, beq_self_eq_true, Bool.and_self, not_false_eq_true, ↓reduceIte]

/-- Conflicting double-spend rejection at poll time: when `issuerPollSpend` reads an unseen `fanon`
handle reusing `(ctx, nf)` with a different `(debit, changeCom)`, it immediately replies
`encSpendRepWire none` on `fanon` without adding any entry to `issuerSpends` or `spentLedger`. -/
theorem voleACTOnNet_issuerPollSpend_rejects_conflict (cfg : VOLEACTConfig) {n : ℕ}
    (s : VOLEACTState n) (h0 : (0 : Fin (n + 1)) ∉ s.corrupt) {pk : List Bool}
    (hpk : s.issuerPK = some pk) {hAnon : ℕ} {w : SpendReqWire}
    (hpoll : s.anon.nextDeliveredReq = some (hAnon, encSpendReqWire w))
    (hunseen : hAnon ∉ s.seenAnonHandles)
    (hctx : w.ctx.length ≤ cfg.ctxBound s.secParam)
    (hdeb : w.debit < cfg.maxCredit s.secParam)
    {record : SpentRecord} (hfound : s.findSpentRecord w.ctx w.nf = some record)
    (hne : record.debit ≠ w.debit ∨ record.changeCom ≠ w.changeCom) :
    (voleACTOnNet cfg .issuerPollSpend).run s =
      pure (.ack, { s with
        anon := (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) 0
          (.sendReply hAnon (encSpendRepWire none)) s.anon).2
        seenAnonHandles := hAnon :: s.seenAnonHandles }) := by
  have hnotc : s.seenAnonHandles.contains hAnon = false :=
    Bool.eq_false_iff.mpr fun hc => hunseen (List.contains_iff_mem.mp hc)
  have hdec : spendReqWireDecoder.decode (encSpendReqWire w) = w :=
    spendReqWireDecoder.decode_enc w
  have hcond : (record.debit == w.debit && record.changeCom == w.changeCom) = false := by
    rcases hne with hne | hne
    · simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_and]
    · simp only [beq_eq_false_iff_ne.mpr hne, Bool.and_false]
  simp only [voleACTOnNet, StateT.run, h0, hpk, fanonOnInput, hpoll, Option.map_some, hnotc,
    Bool.false_eq_true, hdec, hctx, hdeb, and_self, decide_true, hfound, spentReplyFor, hcond,
    not_false_eq_true, ↓reduceIte]

/-! ### End-to-end 22-step honest issue-then-spend completeness on `voleACTProtocol` -/

/-- Length admissibility of `VOLEACTConfig` for an honest issue-then-spend run at security
parameter `κ` with context `ctx`, issuance `amt`, spend `debit`, and refund `ref`: every honestly
generated statement, witness, anonymous spend payload (with the empty proof `[]` delivered by
`honestIssueSpendEnv`), and certified spend reply fits within the configured `fnizk` and `fanon`
length bounds. -/
structure VOLEACTConfig.AdmitsHonestRun (cfg : VOLEACTConfig) (κ : ℕ) (ctx : List Bool)
    (amt debit ref : ℕ) : Prop where
  ctx_le : ctx.length ≤ cfg.ctxBound κ
  amt_pos : 1 ≤ amt
  amt_lt : amt < cfg.maxCredit κ
  debit_le : debit ≤ amt
  ref_lt : ref < cfg.maxCredit κ
  issue_bounds : ∀ ck ∈ (ProbComp.eval (cfg.com.keyGen κ)).support,
    ∀ nf ∈ (ProbComp.eval (cfg.nullifierSample κ)).support,
    ∀ r ∈ (ProbComp.eval (cfg.com.openSample κ)).support,
      let c := actCom cfg.toRelConfig κ ck nf ctx amt r
      (encActNIZKStmt (ck, .issue ⟨ctx, c, amt⟩)).length ≤ cfg.stmtBound κ ∧
        (encProofWitness (.issue ⟨nf, r⟩)).length ≤ cfg.witBound κ
  spend_bounds : ∀ ck ∈ (ProbComp.eval (cfg.com.keyGen κ)).support,
    ∀ pk sk, (pk, sk) ∈ (ProbComp.eval (cfg.sig.keyGen κ)).support →
    ∀ nf ∈ (ProbComp.eval (cfg.nullifierSample κ)).support,
    ∀ r ∈ (ProbComp.eval (cfg.com.openSample κ)).support,
    ∀ σ ∈ (ProbComp.eval (cfg.sig.sign sk (Conservation.wordTag
        (actCom cfg.toRelConfig κ ck nf ctx amt r) 0))).support,
    ∀ nf' ∈ (ProbComp.eval (cfg.nullifierSample κ)).support,
    ∀ r' ∈ (ProbComp.eval (cfg.com.openSample κ)).support,
      let c' := actCom cfg.toRelConfig κ ck nf' ctx (amt - debit) r'
      (encActNIZKStmt (ck, .spend ⟨pk, ctx, nf, debit, c'⟩)).length ≤ cfg.stmtBound κ ∧
        (encProofWitness (.spend ⟨amt, r, 0, σ, nf', amt - debit, r'⟩)).length ≤ cfg.witBound κ ∧
        (encSpendReqWire ⟨ctx, nf, debit, c', []⟩).length ≤ cfg.anonReqBound κ ∧
        ∀ σ' ∈ (ProbComp.eval (cfg.sig.sign sk (Conservation.wordTag c' ref))).support,
          (encSpendRepWire (some (ref, σ'))).length ≤ cfg.anonRepBound κ

/-- Execution oracle specification for `voleACTProtocol cfg n` with the dummy adversary. -/
private abbrev VOLEACTExecSpec (n : ℕ) :=
  execSpec (n + 1) ACTInput (ACTOutput n)
    (RoutedNetQ (n + 1) ACTInput (ACTFullNetQ n))
    (RoutedNetR (ACTOutput n) (ACTFullNetR n))

/-- Phase 1 (steps 1–10) of `honestIssueSpendEnv`: honest client `client` submits `.issueReq`,
the adversary schedules `fnizk` proving/delivery/verification, issuer `0` polls and accepts, and
`client` polls `.issueResult (some 0)`. -/
@[expose] def honestIssuePhase (n : ℕ) (client : Fin (n + 1)) (ctx : List Bool) (amt : ℕ) :
    ProbOracleComp (execSpec (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput (ACTFullNetQ n))
      (RoutedNetR (ACTOutput n) (ACTFullNetR n))) Bool := do
  let rId ← queryParty client (.issueReq ctx amt)
  let _ ← queryAdv (.inr (.inr (.inr (.deliverProof 0 []))))
  let _ ← queryAdv (.inr (.inl (.clientSendIssue 0)))
  let _ ← queryAdv (.inr (.inl (.deliverIssueReq 0)))
  let _ ← queryAdv (.inr (.inr (.inr (.deliverVerify 0 none))))
  let _ ← queryAdv (.inr (.inl (.issuerFinishVerifyIssue 0)))
  let pIss ← queryParty (0 : Fin (n + 1)) .pollPendingIssue
  let _ ← queryParty (0 : Fin (n + 1)) (.issueDecide 0 true)
  let _ ← queryAdv (.inr (.inl (.deliverIssueReply 0 0 none)))
  let outIss ← queryParty client (.pollIssue 0)
  return decide (rId = some (.issueId 0) ∧
    pIss = some (.pendingIssue 0 client ctx amt) ∧
    outIss = some (.issueResult (some 0)))

/-- Phase 2 (steps 11–22) of `honestIssueSpendEnv`: honest client `client` spends note `0`,
the adversary schedules `fnizk` + `fanon`, issuer `0` polls and grants refund `ref`, and `client`
polls `.spendResult (some ⟨1, ref⟩)`. -/
@[expose] def honestSpendPhase (n : ℕ) (client : Fin (n + 1)) (ctx : List Bool)
    (debit ref : ℕ) :
    ProbOracleComp (execSpec (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput (ACTFullNetQ n))
      (RoutedNetR (ACTOutput n) (ACTFullNetR n))) Bool := do
  let sId ← queryParty client (.spendReq 0 ctx debit)
  let _ ← queryAdv (.inr (.inr (.inr (.deliverProof 1 []))))
  let _ ← queryAdv (.inr (.inl (.clientSendSpend 0)))
  let _ ← queryAdv (.inr (.inl (.anon (.inr (.deliverReq 0)))))
  let _ ← queryAdv (.inr (.inl .issuerPollSpend))
  let _ ← queryAdv (.inr (.inr (.inr (.deliverVerify 1 none))))
  let _ ← queryAdv (.inr (.inl (.issuerFinishVerifySpend 0)))
  let pSp ← queryParty (0 : Fin (n + 1)) .pollPendingSpend
  let _ ← queryParty (0 : Fin (n + 1)) (.spendRefund 0 (some ref))
  let _ ← queryAdv (.inr (.inl (.anon (.inr (.deliverReply 0)))))
  let _ ← queryAdv (.inr (.inl (.clientFinishSpend 0)))
  let outSp ← queryParty client (.pollSpend 0)
  return decide (sId = some (.spendId 0) ∧
    pSp = some (.pendingSpend 0 ctx debit) ∧
    outSp = some (.spendResult (some ⟨1, ref⟩)))

/-- Canonical 22-step honest issue-then-spend UC environment driving every party, network, `fanon`,
and `fnizk` step of `voleACTProtocol cfg n` with `C = ∅`. -/
@[expose] def honestIssueSpendEnv (n : ℕ) (client : Fin (n + 1)) (ctx : List Bool)
    (amt debit ref : ℕ) :
    Environment (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput (ACTFullNetQ n))
      (RoutedNetR (ACTOutput n) (ACTFullNetR n)) := fun _ _ => do
  let okIss ← honestIssuePhase n client ctx amt
  let okSp ← honestSpendPhase n client ctx debit ref
  return okIss && okSp

private noncomputable def evalFnizkProg {α : Type} (cfg : VOLEACTConfig) (n κ : ℕ)
    (p : ProbOracleComp (partySpec (n + 1) NIZKInput NIZKOutput) α) (stN : NIZKState n) :
    PMF (α × NIZKState n) :=
  Machine.closeEval
    ((corruptRouter ∅ ((fnizk n (actNIZKRel cfg.toRelConfig) cfg.stmtBound cfg.witBound
      cfg.proofBound).toProtocol κ ∅)).runFrom (liftParty p) stN)

private theorem evalFnizkProg_pure {α : Type} (cfg : VOLEACTConfig) (n κ : ℕ) (a : α)
    (stN : NIZKState n) :
    evalFnizkProg cfg n κ (pure a) stN = PMF.pure (a, stN) := by
  unfold evalFnizkProg
  rw [liftParty_pure]
  erw [Machine.runFrom_pure, Machine.closeEval_pure]
  rfl

private theorem evalFnizkProg_bind {α β : Type} (cfg : VOLEACTConfig) (n κ : ℕ)
    (p : ProbOracleComp (partySpec (n + 1) NIZKInput NIZKOutput) α)
    (k : α → ProbOracleComp (partySpec (n + 1) NIZKInput NIZKOutput) β) (stN : NIZKState n) :
    evalFnizkProg cfg n κ (p >>= k) stN =
      (evalFnizkProg cfg n κ p stN).bind fun x => evalFnizkProg cfg n κ (k x.1) x.2 := by
  unfold evalFnizkProg
  rw [liftParty_bind]
  erw [Machine.runFrom_bind, Machine.closeEval_bind]
  rfl

private theorem evalFnizkProg_sample {α : Type} (cfg : VOLEACTConfig) (n κ : ℕ)
    (sp : ProbComp α) (stN : NIZKState n) :
    evalFnizkProg cfg n κ (ProbOracleComp.sample sp) stN = sp.eval.map (·, stN) := by
  unfold evalFnizkProg
  rw [liftParty_sample]
  erw [Machine.runFrom_sample, Machine.closeEval_map, Machine.closeEval_sample]
  rfl

private theorem evalFnizkProg_query (cfg : VOLEACTConfig) (n κ : ℕ) (i : Fin (n + 1))
    (x : NIZKInput) (stN : NIZKState n) :
    evalFnizkProg cfg n κ
      (ProbOracleComp.query (spec := partySpec (n + 1) NIZKInput NIZKOutput) (i, x)) stN =
      PMF.pure (fnizkOnInput (actNIZKRel cfg.toRelConfig) cfg.stmtBound cfg.witBound
        cfg.proofBound i x stN) := by
  unfold evalFnizkProg
  rw [liftParty_query, queryParty]
  erw [Machine.runFrom_query, corruptRouter_handle_inl_of_notMem _ _ (Finset.notMem_empty i)]
  exact (Machine.closeEval_sample (pure _)).trans (ProbComp.eval_pure _)

private theorem acceptsProof_nil_of_verifyTable_nil {n : ℕ} (proofBound : ℕ → ℕ)
    (s : NIZKState n) (htbl : s.verifyTable = []) (stmt : List Bool) :
    s.acceptsProof proofBound stmt [] = true := by
  simp only [NIZKState.acceptsProof, htbl, NIZKState.lookupVerify, List.length_nil, Nat.zero_le,
    decide_true]
  rfl

private noncomputable def voleACTExecOracle (cfg : VOLEACTConfig) (n κ : ℕ)
    (q : (Fin (n + 1) × ACTInput) ⊕ RoutedNetQ (n + 1) ACTInput (ACTFullNetQ n))
    (st : VOLEACTState n × NIZKState n) :
    PMF (VOLEACTExecSpec n q × (VOLEACTState n × NIZKState n)) :=
  Machine.closeEval (((corruptRouter ∅ (voleACTProtocol cfg n κ ∅)).handle q).run st)

private theorem voleACTExecOracle_party (cfg : VOLEACTConfig) (n κ : ℕ) (i : Fin (n + 1))
    (x : ACTInput) (stP : VOLEACTState n) (stN : NIZKState n) (hsec : stP.secParam = κ) :
    voleACTExecOracle cfg n κ (.inl (i, x)) (stP, stN) =
      (evalFnizkProg cfg n κ ((voleACTOnInput cfg i x).run stP) stN).map
        fun ((reply, stP'), stN') => (reply, (stP', stN')) := by
  dsimp only [voleACTExecOracle]
  rw [corruptRouter_handle_inl_of_notMem _ _ (Finset.notMem_empty i)]
  have hhandle : ((voleACTHybrid cfg n κ ∅).handle (.inl (i, x))).run stP =
      (voleACTOnInput cfg i x).run stP := by
    dsimp only [voleACTHybrid, StateT.run]; simp only [hsec, ↓reduceIte]
  refine (Machine.closeEval_comp_handle (hybridWrap (voleACTHybrid cfg n κ ∅))
    (corruptRouter ∅ ((fnizk n (actNIZKRel cfg.toRelConfig) cfg.stmtBound cfg.witBound
      cfg.proofBound).toProtocol κ ∅)) (.inl (i, x)) stP stN).trans ?_
  change PMF.map _ (Machine.closeEval ((corruptRouter ∅ ((fnizk n (actNIZKRel cfg.toRelConfig)
    cfg.stmtBound cfg.witBound cfg.proofBound).toProtocol κ ∅)).runFrom
    (liftParty (((voleACTHybrid cfg n κ ∅).handle (.inl (i, x))).run stP)) stN)) = _
  rw [hhandle]
  rfl

private theorem voleACTExecOracle_net (cfg : VOLEACTConfig) (n κ : ℕ) (q : ACTNetQ n)
    (stP : VOLEACTState n) (stN : NIZKState n) (hsec : stP.secParam = κ) :
    voleACTExecOracle cfg n κ (.inr (.inr (.inl q))) (stP, stN) =
      (evalFnizkProg cfg n κ ((voleACTOnNet cfg q).run stP) stN).map
        fun ((reply, stP'), stN') => (.inr (.inl reply), (stP', stN')) := by
  dsimp only [voleACTExecOracle]
  rw [corruptRouter_handle_inr_inr]
  have hhandle : ((voleACTHybrid cfg n κ ∅).handle (.inr q)).run stP =
      (voleACTOnNet cfg q).run stP := by
    dsimp only [voleACTHybrid, StateT.run]; simp only [hsec, ↓reduceIte]
  erw [StateT.run_map, Machine.closeEval_map]
  change PMF.map (fun p => (Sum.inr p.1, p.2)) (Machine.closeEval (Equiv.prodAssoc _ _ _ <$>
    (corruptRouter ∅ ((fnizk n (actNIZKRel cfg.toRelConfig) cfg.stmtBound cfg.witBound
      cfg.proofBound).toProtocol κ ∅)).runFrom
      (liftParty ((Sum.inl <$> (voleACTHybrid cfg n κ ∅).handle (.inr q)).run stP)) stN)) = _
  erw [StateT.run_map, hhandle, liftParty_map, Machine.runFrom_map,
    Machine.closeEval_map, Machine.closeEval_map, PMF.map_comp, PMF.map_comp]
  rfl

private theorem voleACTExecOracle_fnizk (cfg : VOLEACTConfig) (n κ : ℕ) (bq : NIZKBackQ)
    (stP : VOLEACTState n) (stN : NIZKState n) :
    voleACTExecOracle cfg n κ (.inr (.inr (.inr (.inr bq)))) (stP, stN) =
      let res := fnizkOnBackdoor (actNIZKRel cfg.toRelConfig) cfg.witBound cfg.proofBound bq stN
      PMF.pure (.inr (.inr (.inr res.1)), (stP, res.2)) := by
  dsimp only [voleACTExecOracle]
  rw [corruptRouter_handle_inr_inr]
  erw [StateT.run_map, Machine.closeEval_map]
  change PMF.map (fun p => (Sum.inr p.1, p.2)) (Machine.closeEval (Equiv.prodAssoc _ _ _ <$>
    (corruptRouter ∅ ((fnizk n (actNIZKRel cfg.toRelConfig) cfg.stmtBound cfg.witBound
      cfg.proofBound).toProtocol κ ∅)).runFrom
      ((fun r => (Sum.inr r, stP)) <$>
        Machine.liftRightProgram (partySpec (n + 1) NIZKInput NIZKOutput)
          (queryNet (.inr bq))) stN)) = _
  erw [Machine.closeEval_map, Machine.runFrom_map, Machine.closeEval_map]
  have h := closeEval_ideal_queryNet_inr
    (fnizk n (actNIZKRel cfg.toRelConfig) cfg.stmtBound cfg.witBound cfg.proofBound) κ ∅ bq stN
  simp only [fnizk, StateT.run, ProbComp.eval_pure, PMF.pure_map] at h ⊢
  rw [h]
  simp only [PMF.pure_map]
  rfl

private theorem runWith_bind_queryParty {α : Type} {cfg : VOLEACTConfig} {n κ : ℕ}
    {i : Fin (n + 1)} {x : ACTInput}
    {k : Option (ACTOutput n) → ProbOracleComp (VOLEACTExecSpec n) α}
    {stP : VOLEACTState n} {stN : NIZKState n} (hsec : stP.secParam = κ) :
    ProbOracleComp.runWith (voleACTExecOracle cfg n κ) (queryParty i x >>= k) (stP, stN) =
      (evalFnizkProg cfg n κ ((voleACTOnInput cfg i x).run stP) stN).bind
        fun ((r, stP'), stN') =>
          ProbOracleComp.runWith (voleACTExecOracle cfg n κ) (k r) (stP', stN') := by
  rw [ProbOracleComp.runWith_bind, queryParty, ProbOracleComp.runWith_query,
    voleACTExecOracle_party cfg n κ i x stP stN hsec, PMF.bind_map]
  rfl

private theorem runWith_bind_net {α : Type} {cfg : VOLEACTConfig} {n κ : ℕ} {q : ACTNetQ n}
    {k : RoutedNetR (ACTOutput n) (ACTFullNetR n) → ProbOracleComp (VOLEACTExecSpec n) α}
    {stP : VOLEACTState n} {stN : NIZKState n} (hsec : stP.secParam = κ) :
    ProbOracleComp.runWith (voleACTExecOracle cfg n κ) (queryAdv (.inr (.inl q)) >>= k)
        (stP, stN) =
      (evalFnizkProg cfg n κ ((voleACTOnNet cfg q).run stP) stN).bind
        fun ((r, stP'), stN') =>
          ProbOracleComp.runWith (voleACTExecOracle cfg n κ) (k (.inr (.inl r))) (stP', stN') := by
  rw [ProbOracleComp.runWith_bind, queryAdv, ProbOracleComp.runWith_query,
    voleACTExecOracle_net cfg n κ q stP stN hsec, PMF.bind_map]
  rfl

private theorem runWith_bind_fnizk {α : Type} (cfg : VOLEACTConfig) (n κ : ℕ) (bq : NIZKBackQ)
    (k : RoutedNetR (ACTOutput n) (ACTFullNetR n) → ProbOracleComp (VOLEACTExecSpec n) α)
    (stP : VOLEACTState n) (stN : NIZKState n) :
    ProbOracleComp.runWith (voleACTExecOracle cfg n κ) (queryAdv (.inr (.inr (.inr bq))) >>= k)
        (stP, stN) =
      let res := fnizkOnBackdoor (actNIZKRel cfg.toRelConfig) cfg.witBound cfg.proofBound bq stN
      ProbOracleComp.runWith (voleACTExecOracle cfg n κ) (k (.inr (.inr (.inr res.1))))
        (stP, res.2) := by
  rw [ProbOracleComp.runWith_bind, queryAdv, ProbOracleComp.runWith_query,
    voleACTExecOracle_fnizk, PMF.pure_bind]

private theorem routedPure_inr {n : ℕ} {In Out BackQ BackR S : Type} (C : Finset (Fin n))
    (onIn : Fin n → In → S → Option Out × S) (onBack : BackQ → S → BackR × S)
    (q : BackQ) (s : S) :
    routedPure C onIn onBack (.inr q) s = (.inr (onBack q s).1, (onBack q s).2) := rfl

private theorem runWith_honestIssue_mid {α : Type} (cfg : VOLEACTConfig) (n κ : ℕ)
    (client : Fin (n + 1)) (ctx : List Bool) (amt : ℕ) (ck pk sk nf r : List Bool)
    (hstmt : (encActNIZKStmt (ck,
      .issue ⟨ctx, actCom cfg.toRelConfig κ ck nf ctx amt r, amt⟩)).length ≤ cfg.stmtBound κ)
    (k : Option (ACTOutput n) → ProbOracleComp (VOLEACTExecSpec n) α) :
    let c := actCom cfg.toRelConfig κ ck nf ctx amt r
    let stmtW := encActNIZKStmt (ck, .issue ⟨ctx, c, amt⟩)
    let st₀ : VOLEACTState n :=
      { secParam := κ, corrupt := ∅, ck, issuerPK := some pk, issuerSK := some sk,
        anon := { secParam := κ } }
    let stP₁ : VOLEACTState n :=
      { st₀ with clientIssues := [{ client, phase := .awaitProof 0 ctx amt nf r c }] }
    let stN₁ : NIZKState n :=
      { secParam := κ, proveEntries := [{ owner := client, phase := .pending stmtW }] }
    let stN₄ : NIZKState n :=
      { secParam := κ, proveEntries := [{ owner := client, phase := .delivered [] }],
        verifyEntries := [{ owner := 0, phase := .settled true }], accepted := [([], stmtW)] }
    ProbOracleComp.runWith (voleACTExecOracle cfg n κ) (do
        let _ ← queryAdv (.inr (.inr (.inr (.deliverProof 0 []))))
        let _ ← queryAdv (.inr (.inl (.clientSendIssue 0)))
        let _ ← queryAdv (.inr (.inl (.deliverIssueReq 0)))
        let _ ← queryAdv (.inr (.inr (.inr (.deliverVerify 0 none))))
        let _ ← queryAdv (.inr (.inl (.issuerFinishVerifyIssue 0)))
        let pIss ← queryParty (0 : Fin (n + 1)) .pollPendingIssue
        let _ ← queryParty (0 : Fin (n + 1)) (.issueDecide 0 true)
        k pIss) (stP₁, stN₁) =
      (cfg.sig.sign sk (Conservation.wordTag c 0)).eval.bind fun σ =>
        ProbOracleComp.runWith (voleACTExecOracle cfg n κ)
          (k (some (.pendingIssue 0 client ctx amt)))
          ({ st₀ with
            clientIssues := [{ client, phase := .deliveredWire ctx amt nf r c }]
            issuerIssues :=
              [{ clientReqId := some 0, client, ctx, amt, com := c,
                 phase := .decided (some σ) }] }, stN₄) := by
  intro c stmtW st₀ stP₁ stN₁ stN₄
  have hacc : stN₁.acceptsProof cfg.proofBound stmtW [] = true :=
    acceptsProof_nil_of_verifyTable_nil cfg.proofBound stN₁ rfl stmtW
  rw [runWith_bind_fnizk]
  simp only [fnizkOnBackdoor, hacc, ↓reduceIte, stN₁, List.getElem?_cons_zero, List.set_cons_zero]
  (rw [runWith_bind_net]; on_goal 2 => rfl)
  simp only [voleACTOnNet, StateT.run, stP₁, List.getElem?_cons_zero, evalFnizkProg_bind,
    evalFnizkProg_query, fnizkOnInput, beq_self_eq_true, ↓reduceIte, evalFnizkProg_pure,
    PMF.pure_bind, List.set_cons_zero]
  (rw [runWith_bind_net]; on_goal 2 => rfl)
  change (encActNIZKStmt (ck, .issue ⟨ctx, c, amt⟩)).length ≤ cfg.stmtBound κ at hstmt
  simp only [voleACTOnNet, StateT.run, st₀, Finset.notMem_empty, not_false_eq_true, ↓reduceIte,
    List.getElem?_cons_zero, evalFnizkProg_bind, evalFnizkProg_query, fnizkOnInput, hstmt,
    List.length_nil, Nat.zero_le, decide_true, Bool.and_self, List.nil_append,
    evalFnizkProg_pure, PMF.pure_bind]
  rw [runWith_bind_fnizk]
  simp only [fnizkOnBackdoor, List.getElem?_cons_zero, NIZKState.verdict, List.any_cons,
    stmtW, beq_self_eq_true, Bool.and_self, Bool.true_or, ↓reduceIte, List.set_cons_zero]
  (rw [runWith_bind_net]; on_goal 2 => rfl)
  simp only [voleACTOnNet, StateT.run, List.getElem?_cons_zero, evalFnizkProg_bind,
    evalFnizkProg_query, fnizkOnInput, beq_self_eq_true, ↓reduceIte, evalFnizkProg_pure,
    PMF.pure_bind, List.set_cons_zero]
  (rw [runWith_bind_queryParty]; on_goal 2 => rfl)
  simp only [voleACTOnInput, StateT.run, ↓reduceIte, VOLEACTState.nextPendingIssue,
    List.zipIdx_cons, List.zipIdx_nil, List.findSome?_cons, evalFnizkProg_pure, PMF.pure_bind]
  (rw [runWith_bind_queryParty]; on_goal 2 => rfl)
  simp only [voleACTOnInput, StateT.run, ↓reduceIte, List.getElem?_cons_zero, evalFnizkProg_bind,
    evalFnizkProg_sample, evalFnizkProg_pure, PMF.bind_map, Function.comp_apply, PMF.bind_bind,
    PMF.pure_bind, List.set_cons_zero, stN₄, stmtW]

private theorem runWith_honestIssuePhase_postDecide (cfg : VOLEACTConfig) (n κ : ℕ)
    (client : Fin (n + 1)) (hclient : client ≠ 0) (ctx : List Bool) (amt : ℕ)
    (ck pk sk nf r σ : List Bool)
    (hver : cfg.sig.verify pk
      (Conservation.wordTag (actCom cfg.toRelConfig κ ck nf ctx amt r) 0) σ = true)
    (stN₁ : NIZKState n) :
    let c := actCom cfg.toRelConfig κ ck nf ctx amt r
    let stDec : VOLEACTState n :=
      { secParam := κ, corrupt := ∅, ck, issuerPK := some pk, issuerSK := some sk,
        anon := { secParam := κ }
        clientIssues := [{ client, phase := .deliveredWire ctx amt nf r c }]
        issuerIssues :=
          [{ clientReqId := some 0, client, ctx, amt, com := c,
             phase := .decided (some σ) }] }
    let note₀ : VOLEACTNote :=
      { id := 0, nf, ctx, credit := amt, refund := 0, opening := r, com := c, sig := σ }
    ProbOracleComp.runWith (voleACTExecOracle cfg n κ) (do
        let _ ← queryAdv (.inr (.inl (.deliverIssueReply 0 0 none)))
        let outIss ← queryParty client (.pollIssue 0)
        return decide (True ∧
          (some (.pendingIssue 0 client ctx amt) : Option (ACTOutput n)) =
            some (.pendingIssue 0 client ctx amt) ∧
          outIss = some (.issueResult (some 0)))) (stDec, stN₁) =
      PMF.pure (true, ({ stDec with
        clientIssues := [{ client, phase := .finalized (some 0) }]
        wallets := Function.update (fun _ => []) client [note₀] }, stN₁)) := by
  intro c stDec note₀
  (rw [runWith_bind_net]; on_goal 2 => rfl)
  simp only [voleACTOnNet, StateT.run, stDec, List.getElem?_cons_zero, Finset.notMem_empty,
    ↓reduceIte, settleClientIssue, c, hver, List.set_cons_zero, evalFnizkProg_pure, PMF.pure_bind]
  (rw [runWith_bind_queryParty]; on_goal 2 => rfl)
  simp only [voleACTOnInput, StateT.run, hclient, ↓reduceIte, List.getElem?_cons_zero,
    beq_self_eq_true, evalFnizkProg_pure, PMF.pure_bind]
  simp only [ProbOracleComp.runWith_pure, and_self, decide_true]
  rfl

private theorem runWith_honestIssuePhase (cfg : VOLEACTConfig) (n κ : ℕ) (client : Fin (n + 1))
    (hclient : client ≠ 0) (ctx : List Bool) (amt debit ref : ℕ)
    (hadm : cfg.AdmitsHonestRun κ ctx amt debit ref)
    {ck pk sk : List Bool} (hck : ck ∈ (ProbComp.eval (cfg.com.keyGen κ)).support)
    (hkeys : (pk, sk) ∈ (ProbComp.eval (cfg.sig.keyGen κ)).support) :
    let st₀ : VOLEACTState n :=
      { secParam := κ, corrupt := ∅, ck, issuerPK := some pk, issuerSK := some sk,
        anon := { secParam := κ } }
    ∀ ok st', (ok, st') ∈ (ProbOracleComp.runWith (voleACTExecOracle cfg n κ)
        (honestIssuePhase n client ctx amt) (st₀, { secParam := κ })).support →
      ok = true ∧ ∃ nf ∈ (ProbComp.eval (cfg.nullifierSample κ)).support,
        ∃ r ∈ (ProbComp.eval (cfg.com.openSample κ)).support,
        ∃ σ ∈ (ProbComp.eval (cfg.sig.sign sk (Conservation.wordTag
          (actCom cfg.toRelConfig κ ck nf ctx amt r) 0))).support,
          let c := actCom cfg.toRelConfig κ ck nf ctx amt r
          let note₀ : VOLEACTNote :=
            { id := 0, nf, ctx, credit := amt, refund := 0, opening := r, com := c, sig := σ }
          st'.1 = { st₀ with
            clientIssues := [{ client, phase := .finalized (some 0) }]
            issuerIssues :=
              [{ clientReqId := some 0, client, ctx, amt, com := c,
                 phase := .decided (some σ) }]
            wallets := Function.update (fun _ => []) client [note₀] } ∧
          st'.2.secParam = κ ∧ st'.2.proveEntries.length = 1 ∧
          st'.2.verifyEntries.length = 1 ∧ st'.2.verifyTable = [] := by
  intro st₀ ok st' hp
  dsimp only [honestIssuePhase] at hp
  rw [runWith_bind_queryParty] at hp
  swap; · rfl
  simp only [voleACTOnInput, StateT.run, st₀, hclient, hadm.ctx_le, hadm.amt_pos, hadm.amt_lt,
    and_self, decide_true, Bool.and_self, ↓reduceIte, evalFnizkProg_bind, evalFnizkProg_sample,
    evalFnizkProg_pure, PMF.bind_map, Function.comp_apply, PMF.bind_bind] at hp
  rw [PMF.mem_support_bind_iff] at hp; obtain ⟨nf, hnf, hp⟩ := hp
  rw [PMF.mem_support_bind_iff] at hp; obtain ⟨r, hr, hp⟩ := hp
  have hbd := hadm.issue_bounds ck hck nf hnf r hr
  have hrel : actNIZKRel cfg.toRelConfig κ
      (encActNIZKStmt (ck, .issue ⟨ctx, actCom cfg.toRelConfig κ ck nf ctx amt r, amt⟩))
      (encProofWitness (.issue ⟨nf, r⟩)) = true :=
    (actNIZKRel_issue_iff cfg.toRelConfig κ ck ctx _ nf r amt).mpr ⟨hadm.amt_pos, hadm.amt_lt, rfl⟩
  simp only [evalFnizkProg_query, fnizkOnInput, hbd.1, hbd.2, hrel, decide_true, Bool.and_self,
    ↓reduceIte, PMF.pure_bind, List.length_nil, List.nil_append] at hp
  rw [runWith_honestIssue_mid cfg n κ client ctx amt ck pk sk nf r hbd.1] at hp
  rw [PMF.mem_support_bind_iff] at hp; obtain ⟨σ, hσ, hp⟩ := hp
  have hver := cfg.sig.verify_sign κ pk sk hkeys _ σ hσ
  dsimp only [st₀] at hp
  rw [runWith_honestIssuePhase_postDecide cfg n κ client hclient ctx amt ck pk sk nf r σ hver,
    PMF.mem_support_pure_iff, Prod.mk.injEq] at hp
  rcases hp with ⟨rfl, rfl⟩
  exact ⟨rfl, nf, hnf, r, hr, σ, hσ, rfl, rfl, rfl, rfl, rfl⟩

private theorem runWith_honestSpend_mid {α : Type} (cfg : VOLEACTConfig) (n κ : ℕ)
    (client : Fin (n + 1)) (hclient : client ≠ 0) (ctx : List Bool) (amt debit : ℕ)
    (ck pk sk nf nf' r' : List Bool)
    (hctx : ctx.length ≤ cfg.ctxBound κ) (hdeb : debit < cfg.maxCredit κ)
    (hstmt : (encActNIZKStmt (ck, .spend ⟨pk, ctx, nf, debit,
      actCom cfg.toRelConfig κ ck nf' ctx (amt - debit) r'⟩)).length ≤ cfg.stmtBound κ)
    (hreq : (encSpendReqWire ⟨ctx, nf, debit,
      actCom cfg.toRelConfig κ ck nf' ctx (amt - debit) r', []⟩).length ≤ cfg.anonReqBound κ)
    (cIss : List (ClientIssueEntry n)) (iIss : List (IssuerIssueEntry n))
    (wal : Fin (n + 1) → List VOLEACTNote)
    (stN₁ : NIZKState n) (hNsec : stN₁.secParam = κ) (hNp : stN₁.proveEntries.length = 1)
    (hNv : stN₁.verifyEntries.length = 1) (hNtbl : stN₁.verifyTable = [])
    (k : Option (ACTOutput n) → ProbOracleComp (VOLEACTExecSpec n) α) :
    let c' := actCom cfg.toRelConfig κ ck nf' ctx (amt - debit) r'
    let stmtW := encActNIZKStmt (ck, .spend ⟨pk, ctx, nf, debit, c'⟩)
    let reqW := encSpendReqWire ⟨ctx, nf, debit, c', []⟩
    let stBase : VOLEACTState n :=
      { secParam := κ, corrupt := ∅, ck, issuerPK := some pk, issuerSK := some sk,
        anon := { secParam := κ }, clientIssues := cIss, issuerIssues := iIss, wallets := wal }
    let stP₂ : VOLEACTState n :=
      { stBase with clientSpends :=
          [{ client, phase := .awaitProof 1 0 ctx debit nf nf' (amt - debit) r' c' }] }
    let stN₂ : NIZKState n :=
      { stN₁ with
        proveEntries := stN₁.proveEntries ++ [{ owner := client, phase := .pending stmtW }] }
    let stP₈ : VOLEACTState n :=
      { stBase with
        anon := { secParam := κ, entries := [{ client, req := reqW, reqDelivered := true }] }
        clientSpends := [{ client, phase := .awaitReply 0 0 ctx debit nf' (amt - debit) r' c' }]
        issuerSpends := [.pending 0 ctx nf debit c']
        seenAnonHandles := [0] }
    let stN₅ : NIZKState n :=
      { stN₁ with
        proveEntries :=
          (stN₁.proveEntries ++
            [({ owner := client, phase := .pending stmtW } : NIZKProveEntry n)]).set 1
            ({ owner := client, phase := .delivered [] } : NIZKProveEntry n)
        verifyEntries :=
          (stN₁.verifyEntries ++
            [({ owner := 0, phase := .pending stmtW [] } : NIZKVerifyEntry n)]).set 1
            ({ owner := 0, phase := .settled true } : NIZKVerifyEntry n)
        accepted := ([], stmtW) :: stN₁.accepted }
    ProbOracleComp.runWith (voleACTExecOracle cfg n κ) (do
        let _ ← queryAdv (.inr (.inr (.inr (.deliverProof 1 []))))
        let _ ← queryAdv (.inr (.inl (.clientSendSpend 0)))
        let _ ← queryAdv (.inr (.inl (.anon (.inr (.deliverReq 0)))))
        let _ ← queryAdv (.inr (.inl .issuerPollSpend))
        let _ ← queryAdv (.inr (.inr (.inr (.deliverVerify 1 none))))
        let _ ← queryAdv (.inr (.inl (.issuerFinishVerifySpend 0)))
        let pSp ← queryParty (0 : Fin (n + 1)) .pollPendingSpend
        k pSp) (stP₂, stN₂) =
      ProbOracleComp.runWith (voleACTExecOracle cfg n κ) (k (some (.pendingSpend 0 ctx debit)))
        (stP₈, stN₅) := by
  intro c' stmtW reqW stBase stP₂ stN₂ stP₈ stN₅
  have hLtP : 1 < (stN₁.proveEntries ++
      [({ owner := client, phase := .pending stmtW } : NIZKProveEntry n)]).length := by
    simp only [List.length_append, List.length_singleton, hNp]; decide
  have hLtV : 1 < (stN₁.verifyEntries ++
      [({ owner := 0, phase := .pending stmtW [] } : NIZKVerifyEntry n)]).length := by
    simp only [List.length_append, List.length_singleton, hNv]; decide
  have hgetP : (stN₁.proveEntries ++
      [({ owner := client, phase := .pending stmtW } : NIZKProveEntry n)])[1]? =
      some { owner := client, phase := .pending stmtW } := by
    conv_lhs => rw [← hNp]
    rw [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero]
  have hgetV : (stN₁.verifyEntries ++
      [({ owner := 0, phase := .pending stmtW [] } : NIZKVerifyEntry n)])[1]? =
      some { owner := 0, phase := .pending stmtW [] } := by
    have hgetV' : (stN₁.verifyEntries ++
        [({ owner := 0, phase := .pending stmtW [] } :
          NIZKVerifyEntry n)])[stN₁.verifyEntries.length]? =
        some { owner := 0, phase := .pending stmtW [] } := by
      rw [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero]
    simpa only [hNv] using hgetV'
  change (encActNIZKStmt (ck, .spend ⟨pk, ctx, nf, debit, c'⟩)).length ≤ cfg.stmtBound κ at hstmt
  change (encSpendReqWire ⟨ctx, nf, debit, c', []⟩).length ≤ cfg.anonReqBound κ at hreq
  have hacc : stN₂.acceptsProof cfg.proofBound stmtW [] = true :=
    acceptsProof_nil_of_verifyTable_nil cfg.proofBound stN₂ hNtbl stmtW
  rw [runWith_bind_fnizk]
  simp only [fnizkOnBackdoor, hacc, ↓reduceIte, stN₂, hgetP]
  (rw [runWith_bind_net]; on_goal 2 => rfl)
  simp only [voleACTOnNet, StateT.run, stP₂, stBase, List.getElem?_cons_zero, evalFnizkProg_bind,
    evalFnizkProg_query, fnizkOnInput, List.getElem?_set_self hLtP, beq_self_eq_true, ↓reduceIte,
    fanonOnInput, hclient, actAnonReqDom, hreq, decide_true, List.length_nil, List.nil_append,
    evalFnizkProg_pure, PMF.pure_bind, List.set_cons_zero]
  (rw [runWith_bind_net]; on_goal 2 => rfl)
  simp only [voleACTOnNet, StateT.run, routedPure_inr,
    fanonOnBackdoor, List.getElem?_cons_zero, Bool.not_false, ↓reduceIte, List.set_cons_zero,
    evalFnizkProg_pure, PMF.pure_bind]
  (rw [runWith_bind_net]; on_goal 2 => rfl)
  simp only [voleACTOnNet, StateT.run, Finset.notMem_empty, not_false_eq_true, ↓reduceIte,
    fanonOnInput, AnonState.nextDeliveredReq, List.zipIdx_cons, List.zipIdx_nil, List.find?_cons,
    Option.isSome_none, Bool.not_false, Bool.and_self, Option.map_some, List.contains_nil,
    Bool.false_eq_true, spendReqWireDecoder.decode_enc, hctx, hdeb, and_self, decide_true,
    VOLEACTState.findSpentRecord, List.find?_nil, evalFnizkProg_bind, evalFnizkProg_query,
    fnizkOnInput, hNsec, hstmt, List.length_nil, Nat.zero_le, hNv, List.nil_append,
    evalFnizkProg_pure, PMF.pure_bind]
  dsimp only [stmtW] at hgetV hLtV
  rw [runWith_bind_fnizk]
  simp only [fnizkOnBackdoor, hgetV, NIZKState.verdict, List.any_cons, stmtW, beq_self_eq_true,
    Bool.and_self, Bool.true_or, ↓reduceIte]
  (rw [runWith_bind_net]; on_goal 2 => rfl)
  simp only [voleACTOnNet, StateT.run, List.getElem?_cons_zero, evalFnizkProg_bind,
    evalFnizkProg_query, fnizkOnInput, List.getElem?_set_self hLtV, beq_self_eq_true,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte,
    VOLEACTState.findSpentRecord, List.find?_nil, VOLEACTState.hasPendingNullifier, List.any_cons,
    List.any_nil, List.set_cons_zero, evalFnizkProg_pure, PMF.pure_bind]
  (rw [runWith_bind_queryParty]; on_goal 2 => rfl)
  simp only [voleACTOnInput, StateT.run, ↓reduceIte, VOLEACTState.nextPendingSpend,
    List.zipIdx_cons, List.zipIdx_nil, List.findSome?_cons, evalFnizkProg_pure, PMF.pure_bind]
  dsimp only [stP₈, stN₅, stBase]
  rw [hNsec]

private theorem runWith_honestSpendPhase_postRefund (cfg : VOLEACTConfig) (n κ : ℕ)
    (client : Fin (n + 1)) (hclient : client ≠ 0) (ctx : List Bool) (amt debit ref : ℕ)
    (href : ref < cfg.maxCredit κ) (stBase : VOLEACTState n) (hsec : stBase.secParam = κ)
    {pk : List Bool} (hpk : stBase.issuerPK = some pk) (note₀ : VOLEACTNote)
    (hwal : stBase.wallets client = [note₀]) (hid : note₀.id = 0) (hctx : note₀.ctx = ctx)
    (reqW nf' r' c' σ' : List Bool)
    (hver' : cfg.sig.verify pk (Conservation.wordTag c' ref) σ' = true)
    (stN₂ : NIZKState n) :
    let stRef : VOLEACTState n :=
      { stBase with
        anon :=
          { secParam := κ
            entries :=
              [{ client, req := reqW, reqDelivered := true,
                 reply := some (encSpendRepWire (some (ref, σ'))) }] }
        clientSpends := [{ client, phase := .awaitReply 0 0 ctx debit nf' (amt - debit) r' c' }] }
    (ProbOracleComp.runWith (voleACTExecOracle cfg n κ) (do
        let _ ← queryAdv (.inr (.inl (.anon (.inr (.deliverReply 0)))))
        let _ ← queryAdv (.inr (.inl (.clientFinishSpend 0)))
        let outSp ← queryParty client (.pollSpend 0)
        return decide (True ∧ True ∧ outSp = some (.spendResult (some ⟨1, ref⟩))))
        (stRef, stN₂)).map Prod.fst =
      PMF.pure true := by
  intro stRef
  have hfind : findVOLEACTNoteIdx (stBase.wallets client) 0 ctx = some (note₀, 0) := by
    simp only [findVOLEACTNoteIdx, hwal, List.zipIdx_cons, List.zipIdx_nil, List.find?_cons,
      hid, hctx, beq_self_eq_true, Bool.and_self]
  (rw [runWith_bind_net]; on_goal 2 => exact hsec)
  simp only [voleACTOnNet, StateT.run, stRef, routedPure_inr,
    fanonOnBackdoor, List.getElem?_cons_zero, Option.isSome_some, Bool.not_false,
    Bool.and_self, ↓reduceIte, List.set_cons_zero, evalFnizkProg_pure, PMF.pure_bind]
  (rw [runWith_bind_net]; on_goal 2 => exact hsec)
  simp only [voleACTOnNet, StateT.run, List.getElem?_cons_zero, fanonOnInput, hclient, ↓reduceIte,
    beq_self_eq_true, Bool.and_self, Option.map_some, spendRepWireDecoder.decode_enc,
    settleClientSpend, hpk, hfind, hsec, href, decide_true, hver', List.set_cons_zero,
    evalFnizkProg_pure, PMF.pure_bind]
  (rw [runWith_bind_queryParty]; on_goal 2 => rfl)
  simp only [voleACTOnInput, StateT.run, hclient, ↓reduceIte, List.getElem?_cons_zero,
    beq_self_eq_true, evalFnizkProg_pure, PMF.pure_bind]
  simp only [ProbOracleComp.runWith_pure, PMF.pure_map, and_self, decide_true]

private theorem runWith_honestSpendPhase_postMid (cfg : VOLEACTConfig) (n κ : ℕ)
    (client : Fin (n + 1)) (hclient : client ≠ 0) (ctx : List Bool) (amt debit ref : ℕ)
    (hadm : cfg.AdmitsHonestRun κ ctx amt debit ref)
    {ck pk sk nf r σ nf' r' : List Bool}
    (hkeys : (pk, sk) ∈ (ProbComp.eval (cfg.sig.keyGen κ)).support)
    (hrepBd : ∀ σ' ∈ (ProbComp.eval (cfg.sig.sign sk (Conservation.wordTag
      (actCom cfg.toRelConfig κ ck nf' ctx (amt - debit) r') ref))).support,
      (encSpendRepWire (some (ref, σ'))).length ≤ cfg.anonRepBound κ)
    (stN₁ : NIZKState n) :
    let c := actCom cfg.toRelConfig κ ck nf ctx amt r
    let c' := actCom cfg.toRelConfig κ ck nf' ctx (amt - debit) r'
    let stmtW := encActNIZKStmt (ck, .spend ⟨pk, ctx, nf, debit, c'⟩)
    (ProbOracleComp.runWith (voleACTExecOracle cfg n κ) (do
        let _ ← queryParty (0 : Fin (n + 1)) (.spendRefund 0 (some ref))
        let _ ← queryAdv (.inr (.inl (.anon (.inr (.deliverReply 0)))))
        let _ ← queryAdv (.inr (.inl (.clientFinishSpend 0)))
        let outSp ← queryParty client (.pollSpend 0)
        return decide (True ∧
          (some (.pendingSpend 0 ctx debit) : Option (ACTOutput n)) =
            some (.pendingSpend 0 ctx debit) ∧
          outSp = some (.spendResult (some ⟨1, ref⟩))))
      ({ secParam := κ, corrupt := ∅, ck, issuerPK := some pk, issuerSK := some sk,
         anon :=
           { secParam := κ
             entries :=
               [{ client, req := encSpendReqWire ⟨ctx, nf, debit, c', []⟩,
                  reqDelivered := true }] },
         clientIssues := [{ client, phase := .finalized (some 0) }],
         issuerIssues :=
           [{ clientReqId := some 0, client, ctx, amt, com := c, phase := .decided (some σ) }],
         clientSpends :=
           [{ client, phase := .awaitReply 0 0 ctx debit nf' (amt - debit) r' c' }],
         issuerSpends := [.pending 0 ctx nf debit c'],
         seenAnonHandles := [0],
         wallets := Function.update (fun _ => []) client
           [{ id := 0, nf, ctx, credit := amt, refund := 0, opening := r,
              com := c, sig := σ }] },
       { stN₁ with
         proveEntries :=
           (stN₁.proveEntries ++
             [({ owner := client, phase := .pending stmtW } : NIZKProveEntry n)]).set 1
             ({ owner := client, phase := .delivered [] } : NIZKProveEntry n)
         verifyEntries :=
           (stN₁.verifyEntries ++
             [({ owner := 0, phase := .pending stmtW [] } : NIZKVerifyEntry n)]).set 1
             ({ owner := 0, phase := .settled true } : NIZKVerifyEntry n)
         accepted := ([], stmtW) :: stN₁.accepted })).map Prod.fst = PMF.pure true := by
  intro c c' stmtW
  (rw [runWith_bind_queryParty]; on_goal 2 => rfl)
  simp only [voleACTOnInput, StateT.run, ↓reduceIte, List.getElem?_cons_zero,
    VOLEACTState.findSpentRecord, List.find?_nil, hadm.ref_lt, decide_true,
    evalFnizkProg_bind, evalFnizkProg_sample, evalFnizkProg_pure, PMF.map_bind, PMF.bind_map,
    Function.comp_apply, PMF.bind_bind]
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun σ' hσ' => ?_).trans
    (PMF.bind_const _ _)
  have hrepDom := hrepBd σ' hσ'
  have hver' := cfg.sig.verify_sign κ pk sk hkeys _ σ' hσ'
  simp only [fanonCanSendReply, actAnonRepDom, hrepDom, decide_true, List.getElem?_cons_zero,
    Option.isSome_none, Bool.not_false, Bool.and_self, ↓reduceIte, fanonOnInput,
    List.set_cons_zero, resolveSpentEntries, IssuerSpendPhase.openData?, PMF.pure_bind]
  let reqW := encSpendReqWire ⟨ctx, nf, debit, c', []⟩
  let note₀ : VOLEACTNote :=
    { id := 0, nf, ctx, credit := amt, refund := 0, opening := r, com := c, sig := σ }
  let stPost : VOLEACTState n :=
    { secParam := κ, corrupt := ∅, ck, issuerPK := some pk, issuerSK := some sk,
      anon := { secParam := κ, entries := [{ client, req := reqW, reqDelivered := true }] },
      clientIssues := [{ client, phase := .finalized (some 0) }],
      issuerIssues :=
        [{ clientReqId := some 0, client, ctx, amt, com := c, phase := .decided (some σ) }],
      clientSpends := [{ client, phase := .awaitReply 0 0 ctx debit nf' (amt - debit) r' c' }],
      issuerSpends := [.decided (some ref)], seenAnonHandles := [0],
      wallets := Function.update (fun _ => []) client [note₀],
      spentLedger := [{ ctx, nf, debit, changeCom := c', refund := ref, sig := σ' }] }
  let stNPost : NIZKState n :=
    { stN₁ with
      proveEntries :=
        (stN₁.proveEntries ++
          [({ owner := client, phase := .pending stmtW } : NIZKProveEntry n)]).set 1
          ({ owner := client, phase := .delivered [] } : NIZKProveEntry n)
      verifyEntries :=
        (stN₁.verifyEntries ++
          [({ owner := 0, phase := .pending stmtW [] } : NIZKVerifyEntry n)]).set 1
          ({ owner := 0, phase := .settled true } : NIZKVerifyEntry n)
      accepted := ([], stmtW) :: stN₁.accepted }
  exact runWith_honestSpendPhase_postRefund cfg n κ client hclient ctx amt debit ref hadm.ref_lt
    stPost rfl rfl note₀ (Function.update_self client [note₀] (fun _ => [])) rfl rfl reqW
    nf' r' c' σ' hver' stNPost

private theorem runWith_honestSpendPhase_afterSample (cfg : VOLEACTConfig) (n κ : ℕ)
    (client : Fin (n + 1)) (hclient : client ≠ 0) (ctx : List Bool) (amt debit ref : ℕ)
    (hadm : cfg.AdmitsHonestRun κ ctx amt debit ref)
    {ck pk sk nf r σ nf' r' : List Bool}
    (hck : ck ∈ (ProbComp.eval (cfg.com.keyGen κ)).support)
    (hkeys : (pk, sk) ∈ (ProbComp.eval (cfg.sig.keyGen κ)).support)
    (hnf : nf ∈ (ProbComp.eval (cfg.nullifierSample κ)).support)
    (hr : r ∈ (ProbComp.eval (cfg.com.openSample κ)).support)
    (hσ : σ ∈ (ProbComp.eval (cfg.sig.sign sk (Conservation.wordTag
      (actCom cfg.toRelConfig κ ck nf ctx amt r) 0))).support)
    (hnf' : nf' ∈ (ProbComp.eval (cfg.nullifierSample κ)).support)
    (hr' : r' ∈ (ProbComp.eval (cfg.com.openSample κ)).support)
    (stN₁ : NIZKState n)
    (hNsec : stN₁.secParam = κ) (hNp : stN₁.proveEntries.length = 1)
    (hNv : stN₁.verifyEntries.length = 1) (hNtbl : stN₁.verifyTable = []) :
    let c := actCom cfg.toRelConfig κ ck nf ctx amt r
    let c' := actCom cfg.toRelConfig κ ck nf' ctx (amt - debit) r'
    let stmtW := encActNIZKStmt (ck, .spend ⟨pk, ctx, nf, debit, c'⟩)
    let stP₀ : VOLEACTState n :=
      { secParam := κ, corrupt := ∅, ck, issuerPK := some pk, issuerSK := some sk,
        anon := { secParam := κ }
        clientIssues := [{ client, phase := .finalized (some 0) }]
        issuerIssues :=
          [{ clientReqId := some 0, client, ctx, amt, com := c, phase := .decided (some σ) }]
        clientSpends :=
          [{ client, phase := .awaitProof 1 0 ctx debit nf nf' (amt - debit) r' c' }]
        wallets := Function.update (fun _ => []) client
          [{ id := 0, nf, ctx, credit := amt, refund := 0, opening := r, com := c, sig := σ }] }
    let stN₀ : NIZKState n :=
      { stN₁ with
        proveEntries := stN₁.proveEntries ++ [{ owner := client, phase := .pending stmtW }] }
    (ProbOracleComp.runWith (voleACTExecOracle cfg n κ) (do
        let _ ← queryAdv (.inr (.inr (.inr (.deliverProof 1 []))))
        let _ ← queryAdv (.inr (.inl (.clientSendSpend 0)))
        let _ ← queryAdv (.inr (.inl (.anon (.inr (.deliverReq 0)))))
        let _ ← queryAdv (.inr (.inl .issuerPollSpend))
        let _ ← queryAdv (.inr (.inr (.inr (.deliverVerify 1 none))))
        let _ ← queryAdv (.inr (.inl (.issuerFinishVerifySpend 0)))
        let pSp ← queryParty (0 : Fin (n + 1)) .pollPendingSpend
        let _ ← queryParty (0 : Fin (n + 1)) (.spendRefund 0 (some ref))
        let _ ← queryAdv (.inr (.inl (.anon (.inr (.deliverReply 0)))))
        let _ ← queryAdv (.inr (.inl (.clientFinishSpend 0)))
        let outSp ← queryParty client (.pollSpend 0)
        return decide (True ∧ pSp = some (.pendingSpend 0 ctx debit) ∧
          outSp = some (.spendResult (some ⟨1, ref⟩)))) (stP₀, stN₀)).map Prod.fst =
      PMF.pure true := by
  intro c c' stmtW stP₀ stN₀
  have hdeb : debit < cfg.maxCredit κ := by
    have := hadm.amt_lt; have := hadm.debit_le; omega
  have hbd := hadm.spend_bounds ck hck pk sk hkeys nf hnf r hr σ hσ nf' hnf' r' hr'
  have hmid := runWith_honestSpend_mid cfg n κ client hclient ctx amt debit ck pk sk nf nf' r'
    hadm.ctx_le hdeb hbd.1 hbd.2.2.1
    [{ client, phase := .finalized (some 0) }]
    [{ clientReqId := some 0, client, ctx, amt, com := c, phase := .decided (some σ) }]
    (Function.update (fun _ => []) client
      [{ id := 0, nf, ctx, credit := amt, refund := 0, opening := r, com := c, sig := σ }])
    stN₁ hNsec hNp hNv hNtbl
    (fun pSp => do
      let _ ← queryParty (0 : Fin (n + 1)) (.spendRefund 0 (some ref))
      let _ ← queryAdv (.inr (.inl (.anon (.inr (.deliverReply 0)))))
      let _ ← queryAdv (.inr (.inl (.clientFinishSpend 0)))
      let outSp ← queryParty client (.pollSpend 0)
      return decide (True ∧ pSp = some (.pendingSpend 0 ctx debit) ∧
        outSp = some (.spendResult (some ⟨1, ref⟩))))
  dsimp only at hmid
  dsimp only [c, c', stmtW, stP₀, stN₀]
  rw [hmid]
  dsimp only [c, c', stmtW]
  have hpm := runWith_honestSpendPhase_postMid cfg n κ client hclient ctx amt debit ref hadm
    (nf := nf) (r := r) (σ := σ) hkeys hbd.2.2.2 stN₁
  dsimp only at hpm
  exact hpm

private theorem runWith_honestSpendPhase (cfg : VOLEACTConfig) (n κ : ℕ) (client : Fin (n + 1))
    (hclient : client ≠ 0) (ctx : List Bool) (amt debit ref : ℕ)
    (hadm : cfg.AdmitsHonestRun κ ctx amt debit ref)
    {ck pk sk nf r σ : List Bool}
    (hck : ck ∈ (ProbComp.eval (cfg.com.keyGen κ)).support)
    (hkeys : (pk, sk) ∈ (ProbComp.eval (cfg.sig.keyGen κ)).support)
    (hnf : nf ∈ (ProbComp.eval (cfg.nullifierSample κ)).support)
    (hr : r ∈ (ProbComp.eval (cfg.com.openSample κ)).support)
    (hσ : σ ∈ (ProbComp.eval (cfg.sig.sign sk (Conservation.wordTag
      (actCom cfg.toRelConfig κ ck nf ctx amt r) 0))).support)
    (stP₁ : VOLEACTState n) (stN₁ : NIZKState n)
    (hstP : stP₁ =
      { secParam := κ, corrupt := ∅, ck, issuerPK := some pk, issuerSK := some sk,
        anon := { secParam := κ }
        clientIssues := [{ client, phase := .finalized (some 0) }]
        issuerIssues :=
          [{ clientReqId := some 0, client, ctx, amt,
             com := actCom cfg.toRelConfig κ ck nf ctx amt r, phase := .decided (some σ) }]
        wallets := Function.update (fun _ => []) client
          [{ id := 0, nf, ctx, credit := amt, refund := 0, opening := r,
             com := actCom cfg.toRelConfig κ ck nf ctx amt r, sig := σ }] })
    (hNsec : stN₁.secParam = κ) (hNp : stN₁.proveEntries.length = 1)
    (hNv : stN₁.verifyEntries.length = 1) (hNtbl : stN₁.verifyTable = []) :
    (ProbOracleComp.runWith (voleACTExecOracle cfg n κ)
        (honestSpendPhase n client ctx debit ref) (stP₁, stN₁)).map Prod.fst =
      PMF.pure true := by
  subst hstP
  have hcan :
      ({ id := 0, nf, ctx, credit := amt, refund := 0, opening := r,
         com := actCom cfg.toRelConfig κ ck nf ctx amt r, sig := σ } : VOLEACTNote).canSpend
        (cfg.maxCredit κ) debit = true := by
    rw [VOLEACTNote.canSpend, decide_eq_true_eq, VOLEACTNote.balance]
    dsimp only
    have := hadm.amt_pos; have := hadm.amt_lt; have := hadm.debit_le; omega
  have hdeb : debit < cfg.maxCredit κ := by
    have := hadm.amt_lt; have := hadm.debit_le; omega
  have hver0 := cfg.sig.verify_sign κ pk sk hkeys _ σ hσ
  dsimp only [honestSpendPhase]
  (rw [runWith_bind_queryParty]; on_goal 2 => rfl)
  simp only [voleACTOnInput, StateT.run, hclient, hadm.ctx_le, decide_true, ↓reduceIte,
    Function.update_self, findVOLEACTNoteIdx, List.zipIdx_cons, List.zipIdx_nil,
    List.find?_cons, beq_self_eq_true, Bool.and_self, hcan, VOLEACTNote.balance,
    Nat.add_zero, evalFnizkProg_bind, evalFnizkProg_sample, evalFnizkProg_pure, PMF.map_bind,
    PMF.bind_map, Function.comp_apply, PMF.bind_bind]
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun nf' hnf' =>
    (Probability.PMF.bind_congr_on_support _ _ _ fun r' hr' => ?_).trans
      (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
  have hbd := hadm.spend_bounds ck hck pk sk hkeys nf hnf r hr σ hσ nf' hnf' r' hr'
  have hrel : actNIZKRel cfg.toRelConfig κ
      (encActNIZKStmt (ck,
        .spend ⟨pk, ctx, nf, debit, actCom cfg.toRelConfig κ ck nf' ctx (amt - debit) r'⟩))
      (encProofWitness (.spend ⟨amt, r, 0, σ, nf', amt - debit, r'⟩)) = true := by
    rw [actNIZKRel_spend_iff]
    dsimp only [VOLEACTConfig.toRelConfig]
    have := hadm.amt_pos; have := hadm.amt_lt; have := hadm.debit_le
    exact ⟨hver0, rfl, by omega, by omega, hadm.amt_lt, by omega, by omega, hdeb⟩
  simp only [evalFnizkProg_query, fnizkOnInput, hNsec, hbd.1, hbd.2.1, hrel, decide_true,
    Bool.and_self, ↓reduceIte, hNp, List.length_nil, List.nil_append, PMF.pure_bind]
  exact runWith_honestSpendPhase_afterSample cfg n κ client hclient ctx amt debit ref hadm hck
    hkeys hnf hr hσ hnf' hr' { stN₁ with secParam := κ } rfl hNp hNv hNtbl

/-- End-to-end 22-step honest issue-then-spend completeness on `exec (voleACTProtocol cfg n)`:
for any length-admissible `VOLEACTConfig` (`cfg.AdmitsHonestRun κ ctx amt debit ref`) and honest
client `client ≠ 0`, running `honestIssueSpendEnv` against `voleACTProtocol cfg n` with `C = ∅`
and the dummy adversary outputs `true` with probability `1`. -/
theorem eval_exec_voleACT_honestIssueSpend (cfg : VOLEACTConfig) (n κ : ℕ)
    (client : Fin (n + 1)) (hclient : client ≠ 0) (ctx : List Bool) (amt debit ref : ℕ)
    (hadm : cfg.AdmitsHonestRun κ ctx amt debit ref) (z : List Bool) :
    (exec (voleACTProtocol cfg n) (dummyAdversary (n + 1) _ _) ∅
      (honestIssueSpendEnv n client ctx amt debit ref) κ z).eval = PMF.pure true := by
  rw [exec_dummyAdversary, SSP.eval_run_eq_runWith]
  let mkSt (ck : List Bool) (keys : List Bool × List Bool) :
      (corruptRouter ∅ (voleACTProtocol cfg n κ ∅)).State :=
    ({ secParam := κ, corrupt := ∅, ck, issuerPK := some keys.1, issuerSK := some keys.2,
       anon := { secParam := κ } }, { secParam := κ })
  have hinit : (corruptRouter ∅ (voleACTProtocol cfg n κ ∅)).init.eval =
      (cfg.com.keyGen κ).eval.bind fun ck => (cfg.sig.keyGen κ).eval.map (mkSt ck) := by
    simp only [corruptRouter, voleACTProtocol, compose, Machine.comp, hybridWrap, voleACTHybrid,
      voleACTInit, fnizk, IdealFunctionality.toProtocol, Finset.notMem_empty, ↓reduceIte,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind, PMF.map,
      Function.comp_def, mkSt]
  rw [hinit, PMF.bind_bind]
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun ck hck => ?_).trans (PMF.bind_const _ _)
  rw [PMF.bind_map]
  simp only [mkSt]
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_).trans
    (PMF.bind_const _ _)
  change (ProbOracleComp.runWith (voleACTExecOracle cfg n κ)
    (honestIssueSpendEnv n client ctx amt debit ref κ z)
    ({ secParam := κ, corrupt := ∅, ck, issuerPK := some pk, issuerSK := some sk,
       anon := { secParam := κ } }, { secParam := κ })).map Prod.fst = PMF.pure true
  dsimp only [honestIssueSpendEnv]
  rw [ProbOracleComp.runWith_bind, PMF.map_bind]
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun ⟨okI, stP₁, stN₁⟩ hp => ?_).trans
    (PMF.bind_const _ _)
  obtain ⟨rfl, nf, hnf, r, hr, σ, hσ, hstP, hsec, hNp, hNv, hNtbl⟩ :=
    runWith_honestIssuePhase cfg n κ client hclient ctx amt debit ref hadm hck hkeys okI
      (stP₁, stN₁) hp
  rw [ProbOracleComp.runWith_bind, PMF.map_bind]
  have hsp := runWith_honestSpendPhase cfg n κ client hclient ctx amt debit ref hadm hck hkeys
    hnf hr hσ stP₁ stN₁ hstP hsec hNp hNv hNtbl
  have hmap : ((ProbOracleComp.runWith (voleACTExecOracle cfg n κ)
        (honestSpendPhase n client ctx debit ref) (stP₁, stN₁)).bind
      fun p => (ProbOracleComp.runWith (voleACTExecOracle cfg n κ)
        (pure (true && p.1)) p.2).map Prod.fst) =
      (ProbOracleComp.runWith (voleACTExecOracle cfg n κ)
        (honestSpendPhase n client ctx debit ref) (stP₁, stN₁)).map Prod.fst := by
    simp only [ProbOracleComp.runWith_pure, PMF.pure_map, Bool.true_and]
    exact PMF.bind_pure_comp Prod.fst _
  exact hmap.trans hsp

end Cslib.Crypto.Protocols.UC.VOLEACT
