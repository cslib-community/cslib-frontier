/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Execution

/-!
# Core Ideal UC Anonymous Credit Token Functionality (`fact`)

This module defines the typed interface, note-faithful `(V4)` state machine, conservation
invariants, and immediate spend-view invariance theorems for an `(n + 1)`-party ideal anonymous
credit token functionality `fact` in the pull-based, static-corruption UC execution model of
`CslibFrontier/Crypto/Protocols/UC/Execution.lean`. Binary `WordPort` presentations and the
uniform strict-PPT certificate live in
`CslibFrontier/Crypto/Protocols/UC/Functionality/AnonymousCreditToken/PPT.lean`.

Party `0 : Fin (n + 1)` is the **Issuer** and parties `1..n` (`i ≠ 0`) are **Clients**. The
functionality is parameterized by a strict credit range bound `maxCredit : ℕ → ℕ` (modeling the
`(V4)` bound `< maxCredit κ` of [VOLEACT2026], formalized in `ACTMQ.NoteInRange` /
`ACTMQ.requestInRange` in `CslibFrontier/Crypto/Protocols/AnonymousToken/ACTMQ.lean`) and a
context-length bound `ctxBound : ℕ → ℕ`.

On accepted operations with fresh note identifiers, the ideal functionality models the reference's
positive issuance, separate credit/refund bounds, and conservation arithmetic
(`CslibFrontier/Crypto/Protocols/AnonymousToken/Credit.lean`,
`CslibFrontier/Crypto/Protocols/AnonymousToken/ACTMQ.lean`, and
`CslibFrontier/Crypto/Protocols/AnonymousToken/IssuerBridge.lean`). It abstracts away public
nullifiers, change commitments, and the issuer policy's internal state, and splits decision from
delivery:

* **Per-credential live notes & pooled corrupt ownership:** `ACTState.notes` stores live (unspent)
  `ACTNote n` records `(id, owner, credit, refund, ctx)` with effective balance `credit + refund`
  (cf. `Credit.Note` in `CslibFrontier/Crypto/Protocols/AnonymousToken/Credit.lean`). `actOwnerOf`
  maps honest client `i ∉ C` to `some i` and pools all corrupted clients (`i ∈ C`) under `none`, so
  out-of-band credential sharing among corrupt clients is modeled directly while `ACTState.noteOf`
  distinguishes absence of a credential (`none`) from a live note with zero balance.
  `ACTState.balanceOf` computes the pooled effective-balance summary across live notes without
  collapsing possession.
* **Named positive `Issue`:** client `i ≠ 0` submits `issueReq ctx amt` with
  `ctx.length ≤ ctxBound κ` and strictly positive grant `1 ≤ amt ∧ amt < maxCredit κ` (cf.
  `IssuerBridge.acceptDraftIssue` in
  `CslibFrontier/Crypto/Protocols/AnonymousToken/IssuerBridge.lean`). Issuer `0` observes
  `(reqId, i, ctx, amt)` and responds with `issueDecide reqId accept`; the adversary finalizes via
  `deliverIssue reqId`, minting a fresh note `{ id := 2 * reqId, owner, credit := amt, refund := 0,
  ctx }` and returning `some (2 * reqId)` to the requesting client on `pollIssue`.
* **Anonymous single-use `Spend` with separate `(V4)` bounds:** client `i ≠ 0` submits
  `spendReq noteId ctx debit` referencing a live note owned in `ctx`. Admissibility checks
  `ACTNote.canSpend` (`debit < maxCredit κ`, `old.credit < maxCredit κ`,
  `old.refund < maxCredit κ`, `debit ≤ old.balance`, and `old.balance - debit < maxCredit κ`),
  enforcing `(V4)` on `newCredit` and `refund` **separately** (so at `maxCredit κ = 16`,
  `newCredit = 15` and `refund = 1` both fit even though `newCredit + refund = 16`). Admissible
  requests open an anonymous handle `sid` revealing only `(sid, ctx, debit)` — never `i`, `noteId`,
  or underlying `(credit, refund)`. Issuer `0` answers `spendRefund sid refund?` (`some r` with
  `r < maxCredit κ`, or `none` to reject); an out-of-range refund leaves the request pending. On
  `deliverSpend sid`, `ACTState.settleSpend` atomically verifies the note is still live, checks
  `canSpend` and `r < maxCredit κ`, replaces the old note in place with
  `{ id := 2 * sid + 1, owner, credit := old.balance - debit, refund := r, ctx }`, and records
  `some ⟨2 * sid + 1, r⟩` for client-only `pollSpend`. Because `old.id` is removed from
  `ACTState.notes`, any concurrent spend targeting the same `noteId` is rejected.

## Main definitions

* `Cslib.Crypto.Protocols.UC.ACTSpendResult`, `Cslib.Crypto.Protocols.UC.ACTInput`,
  `Cslib.Crypto.Protocols.UC.ACTOutput`, `Cslib.Crypto.Protocols.UC.ACTIssueView`,
  `Cslib.Crypto.Protocols.UC.ACTSpendView`, `Cslib.Crypto.Protocols.UC.ACTBackQ`,
  `Cslib.Crypto.Protocols.UC.ACTBackR`: typed party and backdoor ports.
* `Cslib.Crypto.Protocols.UC.ACTIssuePhase`, `Cslib.Crypto.Protocols.UC.ACTIssueEntry`,
  `Cslib.Crypto.Protocols.UC.ACTSpendPhase`, `Cslib.Crypto.Protocols.UC.ACTSpendEntry`,
  `Cslib.Crypto.Protocols.UC.ACTNote`, `Cslib.Crypto.Protocols.UC.ACTState`: state types,
  per-credential note helpers (`actOwnerOf`, `ACTNote.balance`, `ACTNote.InRange`,
  `ACTNote.canSpend`, `findACTNoteIdx`, `ACTState.noteOf`, `ACTState.balanceOf`,
  `ACTState.totalOutstanding`), and `ACTState.Inv`.
* `Cslib.Crypto.Protocols.UC.ACTState.settleSpendOnNote`,
  `Cslib.Crypto.Protocols.UC.ACTState.settleSpend`,
  `Cslib.Crypto.Protocols.UC.factOnInput`, `Cslib.Crypto.Protocols.UC.factOnBackdoor`,
  `Cslib.Crypto.Protocols.UC.fact`: deterministic transitions and ideal functionality.

## Main results

* `Cslib.Crypto.Protocols.UC.fact_polyBounded`: zero oracle call budget per activation (counting
  oracle calls only, not local runtime; see `PPT.lean` for strict-PPT certificates).
* `Cslib.Crypto.Protocols.UC.ACTState.inv_init`,
  `Cslib.Crypto.Protocols.UC.ACTState.Inv.onInput`,
  `Cslib.Crypto.Protocols.UC.ACTState.Inv.onBackdoor`,
  `Cslib.Crypto.Protocols.UC.ACTState.Inv.spent_le_granted`,
  `Cslib.Crypto.Protocols.UC.ACTState.Inv.deliverSpend_consumes_note`: exact credit conservation
  (`totalSpent + totalOutstanding = totalGranted`), separate `(V4)` range preservation on every
  live note, unique live note handles, and single-use consumption across all transitions and static
  corruption sets `C`.
* `Cslib.Crypto.Protocols.UC.factOnBackdoor_poll_mapSpendPrivate`,
  `Cslib.Crypto.Protocols.UC.factOnInput_zero_pollPendingSpend_mapSpendPrivate`,
  `Cslib.Crypto.Protocols.UC.factOnInput_zero_spendRefund_mapSpendPrivate`,
  `Cslib.Crypto.Protocols.UC.factOnInput_spendReq_swap_views`: equality of the immediate backdoor
  and issuer spend views under private client/note relabelings (which relabel spend entries only,
  not the ledger) and matched admissible spend submissions; handle ordering, counts, request IDs,
  `ctx`, `debit`, decisions, and named issuances in backdoor snapshots remain fixed or visible.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework and delayed
  output conventions.
* [*VOLE-ACT*][VOLEACT2026]: anonymous credit token issuance (`T_init ≥ 1`), single-use spending,
  separate `(V4)` credit/refund range bounds, and credit conservation.
-/

public section

namespace Cslib.Crypto.Protocols.UC

/-! ### Interface and state types -/

/-- Receipt returned to the spending client when a spend settles: the freshly minted change note
handle `noteId` and the issuer-granted `refund`. -/
structure ACTSpendResult : Type where
  /-- Unique handle of the replacement change note created by this spend. -/
  noteId : ℕ
  /-- Refund granted by issuer `0` and bound into the replacement note. -/
  refund : ℕ
  deriving DecidableEq, Repr

/-- Party inputs to `fact`. Clients (`i ≠ 0`) submit `issueReq`, `pollIssue`, `spendReq`, and
`pollSpend`; issuer `0` submits `pollPendingIssue`, `issueDecide`, `pollPendingSpend`, and
`spendRefund`. -/
inductive ACTInput : Type
  | issueReq (ctx : List Bool) (amt : ℕ)
  | pollIssue (reqId : ℕ)
  | spendReq (noteId : ℕ) (ctx : List Bool) (debit : ℕ)
  | pollSpend (sid : ℕ)
  | pollPendingIssue
  | issueDecide (reqId : ℕ) (accept : Bool)
  | pollPendingSpend
  | spendRefund (sid : ℕ) (refund? : Option ℕ)
  deriving DecidableEq, Repr

/-- Party outputs of `fact`. `pendingSpend` reveals only `(sid, ctx, debit)` — never client
identity `i`, note handle `noteId`, or note credit/refund fields. -/
inductive ACTOutput (n : ℕ) : Type
  | issueId (reqId : ℕ)
  | issueResult (noteId? : Option ℕ)
  | spendId (sid : ℕ)
  | spendResult (result? : Option ACTSpendResult)
  | pendingIssue (reqId : ℕ) (client : Fin (n + 1)) (ctx : List Bool) (amt : ℕ)
  | pendingSpend (sid : ℕ) (ctx : List Bool) (debit : ℕ)
  deriving DecidableEq, Repr

/-- Backdoor view of an unfinalized named issuance request. -/
structure ACTIssueView (n : ℕ) : Type where
  /-- Sequential request handle. -/
  reqId : ℕ
  /-- Requesting client index (issuance is non-anonymous). -/
  client : Fin (n + 1)
  /-- Application context bits. -/
  ctx : List Bool
  /-- Requested positive credit amount. -/
  amt : ℕ
  /-- Issuer `0`'s decision (`none` if still pending). -/
  decision : Option Bool
  deriving DecidableEq, Repr

/-- Backdoor view of an unfinalized anonymous spend request (strips client index, note handle, and
underlying note credit/refund amounts). -/
structure ACTSpendView : Type where
  /-- Sequential anonymous spend handle. -/
  sid : ℕ
  /-- Application context bits. -/
  ctx : List Bool
  /-- Requested debit amount. -/
  debit : ℕ
  /-- Issuer `0`'s refund decision (`none` if pending, `some refund?` once decided). -/
  decision : Option (Option ℕ)
  deriving DecidableEq, Repr

/-- Backdoor queries to `fact`. -/
inductive ACTBackQ : Type
  | poll
  | deliverIssue (reqId : ℕ)
  | deliverSpend (sid : ℕ)
  deriving DecidableEq, Repr

/-- Backdoor replies of `fact`. -/
inductive ACTBackR (n : ℕ) : Type
  | snapshot (issues : List (ACTIssueView n)) (spends : List ACTSpendView)
  | ack
  deriving DecidableEq, Repr

/-- Lifecycle phase of an issuance request. Dropping `ctx` and `amt` upon finalization releases
their encoded bits inside `ACTState.issueReqs`. -/
inductive ACTIssuePhase : Type
  | pending (ctx : List Bool) (amt : ℕ)
  | decided (accept : Bool) (ctx : List Bool) (amt : ℕ)
  | finalized (noteId? : Option ℕ)
  deriving DecidableEq, Repr

/-- Issuance entry stored at index `reqId` of `ACTState.issueReqs`. `phase` comes first so it is
framed inside `ACTIssueEntry`. -/
structure ACTIssueEntry (n : ℕ) : Type where
  /-- Current phase of the issuance request. -/
  phase : ACTIssuePhase
  /-- Originating client index. -/
  client : Fin (n + 1)
  deriving DecidableEq, Repr

/-- Lifecycle phase of an anonymous spend request. Dropping `noteId`, `ctx`, and `debit` upon
finalization releases their encoded bits inside `ACTState.spendReqs`. -/
inductive ACTSpendPhase : Type
  | pending (noteId : ℕ) (ctx : List Bool) (debit : ℕ)
  | decided (refund? : Option ℕ) (noteId : ℕ) (ctx : List Bool) (debit : ℕ)
  | finalized (result? : Option ACTSpendResult)
  deriving DecidableEq, Repr

/-- Spend entry stored at index `sid` of `ACTState.spendReqs`. `phase` comes first so it is framed
inside `ACTSpendEntry`. -/
structure ACTSpendEntry (n : ℕ) : Type where
  /-- Current phase of the spend request. -/
  phase : ACTSpendPhase
  /-- Originating client index (never leaked on `pollPendingSpend` or backdoor `poll`). -/
  client : Fin (n + 1)
  deriving DecidableEq, Repr

/-- Live (unspent) per-credential note matching `Credit.Note` in
`CslibFrontier/Crypto/Protocols/AnonymousToken/Credit.lean`. `owner = some i` identifies honest
client `i ∉ C`; `owner = none` is the shared corrupt-client pool (`i ∈ C`). Its effective balance
is `credit + refund`, while `(V4)` bounds `credit` and `refund` separately. `ctx` is placed last
(unframed) and `credit`/`refund` carry equal framing weight. -/
structure ACTNote (n : ℕ) : Type where
  /-- Unique opaque credential handle (`2 * reqId` for issued notes, `2 * sid + 1` for
  spend-replacement notes). -/
  id : ℕ
  /-- Credential owner (`some i` for honest client `i`, `none` for pooled corrupt clients). -/
  owner : Option (Fin (n + 1))
  /-- Committed credit `t` carried by the note. -/
  credit : ℕ
  /-- Separately granted issuer refund `x` certified with the note. -/
  refund : ℕ
  /-- Application context bound into the note. -/
  ctx : List Bool
  deriving DecidableEq, Repr

/-- Private state of `fact`. `notes` is placed last so its framing weight is strictly smaller than
`phase` inside `issueReqs` and `spendReqs`. -/
structure ACTState (n : ℕ) : Type where
  /-- Security parameter captured at initialization. -/
  secParam : ℕ
  /-- Static corruption set `C ⊆ Fin (n + 1)`. -/
  corrupt : Finset (Fin (n + 1))
  /-- Cumulative granted credit (accepted issuances plus accepted spend refunds). -/
  totalGranted : ℕ := 0
  /-- Cumulative debited credit across accepted spends. -/
  totalSpent : ℕ := 0
  /-- Issuance entries indexed by `reqId : ℕ`. -/
  issueReqs : List (ACTIssueEntry n) := []
  /-- Spend entries indexed by `sid : ℕ`. -/
  spendReqs : List (ACTSpendEntry n) := []
  /-- Live (unspent) credentials per honest client (`some i`) and pooled corrupt bucket
  (`none`). -/
  notes : List (ACTNote n) := []
  deriving DecidableEq

/-! ### Note ledger and view helpers -/

/-- Map party `i` to its credential-ownership bucket: `none` for corrupted clients (pooled so
corrupt clients can share credentials out of band), and `some i` for honest clients. -/
@[expose] def actOwnerOf {n : ℕ} (corrupt : Finset (Fin (n + 1))) (i : Fin (n + 1)) :
    Option (Fin (n + 1)) :=
  if i ∈ corrupt then none else some i

/-- Effective credit authorized by a note: `credit + refund`, matching `Credit.Note.balance`. -/
@[expose] def ACTNote.balance {n : ℕ} (note : ACTNote n) : ℕ :=
  note.credit + note.refund

/-- Separate `(V4)` credit and refund range predicate on a live note (`credit < bound` and
`refund < bound`), matching `ACTMQ.NoteInRange`. -/
@[expose] def ACTNote.InRange {n : ℕ} (bound : ℕ) (note : ACTNote n) : Prop :=
  note.credit < bound ∧ note.refund < bound

/-- `(V4)` pre-refund spend admissibility check on a live note: `debit < bound`, `credit < bound`,
`refund < bound`, `debit ≤ credit + refund`, and `credit + refund - debit < bound`, matching
`ACTMQ.requestInRange` and `IssuerBridge.DraftSpendRequest.withinRange`. -/
@[expose] def ACTNote.canSpend {n : ℕ} (bound debit : ℕ) (note : ACTNote n) : Bool :=
  decide (debit < bound ∧ note.credit < bound ∧ note.refund < bound ∧
    debit ≤ note.balance ∧ note.balance - debit < bound)

/-- Look up a live note matching `(noteId, owner, ctx)` together with its index in `notes`. -/
@[expose] def findACTNoteIdx {n : ℕ} (notes : List (ACTNote n)) (noteId : ℕ)
    (owner : Option (Fin (n + 1))) (ctx : List Bool) : Option (ACTNote n × ℕ) :=
  notes.zipIdx.find? fun ⟨note, _⟩ =>
    note.id == noteId && note.owner == owner && note.ctx == ctx

/-- A successful `findACTNoteIdx` lookup points to a matching live note at index `idx` of
`notes`. -/
theorem findACTNoteIdx_eq_some_spec {n : ℕ} {notes : List (ACTNote n)} {noteId : ℕ}
    {owner : Option (Fin (n + 1))} {ctx : List Bool} {old : ACTNote n} {idx : ℕ}
    (h : findACTNoteIdx notes noteId owner ctx = some (old, idx)) :
    notes[idx]? = some old ∧ old.id = noteId ∧ old.owner = owner ∧ old.ctx = ctx := by
  unfold findACTNoteIdx at h
  have hmem := List.mem_of_find?_eq_some h
  have hpred := List.find?_some h
  obtain ⟨_, hlt, hget⟩ := List.mem_zipIdx hmem
  simp only [Nat.zero_add, Nat.sub_zero, Bool.and_eq_true, beq_iff_eq] at hlt hget hpred
  exact ⟨by rw [List.getElem?_eq_getElem hlt, ← hget], hpred.1.1, hpred.1.2, hpred.2⟩

/-- Look up the live note with handle `noteId` owned by client `i` in context `ctx`. Returns `none`
when no matching live credential exists, distinguishing absence from a zero-balance note. -/
@[expose] def ACTState.noteOf {n : ℕ} (s : ACTState n) (i : Fin (n + 1)) (noteId : ℕ)
    (ctx : List Bool) : Option (ACTNote n) :=
  (findACTNoteIdx s.notes noteId (actOwnerOf s.corrupt i) ctx).map Prod.fst

/-- Summary sum of effective balances (`credit + refund`) over all live notes owned by client `i`
in context `ctx`. Possession and single-use spending remain per-note via `noteOf`. -/
@[expose] def ACTState.balanceOf {n : ℕ} (s : ACTState n) (i : Fin (n + 1)) (ctx : List Bool) :
    ℕ :=
  let own := actOwnerOf s.corrupt i
  ((s.notes.filter fun e => e.owner == own && e.ctx == ctx).map ACTNote.balance).sum

/-- Total outstanding credit (`credit + refund`) across all live notes, matching
`Credit.Ledger.outstanding`. -/
@[expose] def ACTState.totalOutstanding {n : ℕ} (s : ACTState n) : ℕ :=
  (s.notes.map ACTNote.balance).sum

/-- Relabel the private note handle stored in an open spend phase. -/
@[expose] def ACTSpendPhase.mapNoteId (fNote : ℕ → ℕ) : ACTSpendPhase → ACTSpendPhase
  | .pending nid ctx debit => .pending (fNote nid) ctx debit
  | .decided r? nid ctx debit => .decided r? (fNote nid) ctx debit
  | .finalized res? => .finalized res?

/-- Relabel private client indices and note handles on `spendReqs` only (neither field is exposed
by backdoor `poll` or issuer `pollPendingSpend`). -/
@[expose] def ACTState.mapSpendPrivate {n : ℕ} (fClient : Fin (n + 1) → Fin (n + 1))
    (fNote : ℕ → ℕ) (s : ACTState n) : ACTState n :=
  { s with spendReqs := s.spendReqs.map fun e =>
      { phase := e.phase.mapNoteId fNote, client := fClient e.client } }

/-- Unfinalized issuance views visible on the backdoor. -/
@[expose] def ACTState.openIssueViews {n : ℕ} (s : ACTState n) : List (ACTIssueView n) :=
  s.issueReqs.zipIdx.filterMap fun ⟨e, reqId⟩ =>
    match e.phase with
    | .pending ctx amt => some { reqId, client := e.client, ctx, amt, decision := none }
    | .decided acc ctx amt => some { reqId, client := e.client, ctx, amt, decision := some acc }
    | .finalized _ => none

/-- Unfinalized anonymous spend views visible on the backdoor (no client IDs, note IDs, or note
credit/refund fields). -/
@[expose] def ACTState.openSpendViews {n : ℕ} (s : ACTState n) : List ACTSpendView :=
  s.spendReqs.zipIdx.filterMap fun ⟨e, sid⟩ =>
    match e.phase with
    | .pending _ ctx debit => some { sid, ctx, debit, decision := none }
    | .decided r? _ ctx debit => some { sid, ctx, debit, decision := some r? }
    | .finalized _ => none

/-- Next undecided issuance request visible to issuer `0`. -/
@[expose] def ACTState.nextPendingIssue {n : ℕ} (s : ACTState n) : Option (ACTOutput n) :=
  s.issueReqs.zipIdx.findSome? fun ⟨e, reqId⟩ =>
    match e.phase with
    | .pending ctx amt => some (.pendingIssue reqId e.client ctx amt)
    | _ => none

/-- Next undecided anonymous spend request visible to issuer `0` (no client ID, note ID, or note
credit/refund fields). -/
@[expose] def ACTState.nextPendingSpend {n : ℕ} (s : ACTState n) : Option (ACTOutput n) :=
  s.spendReqs.zipIdx.findSome? fun ⟨e, sid⟩ =>
    match e.phase with
    | .pending _ ctx debit => some (.pendingSpend sid ctx debit)
    | _ => none

/-! ### Transitions and ideal functionality -/

/-- Deterministic party-port step of `fact`. Issuance requires positive grants
`1 ≤ amt ∧ amt < maxCredit κ`, and spending requires a live note matching `(noteId, owner, ctx)`
satisfying `ACTNote.canSpend`. -/
@[expose] def factOnInput {n : ℕ} (maxCredit ctxBound : ℕ → ℕ) (i : Fin (n + 1)) (x : ACTInput)
    (s : ACTState n) : Option (ACTOutput n) × ACTState n :=
  if i = 0 then
    match x with
    | .pollPendingIssue => (s.nextPendingIssue, s)
    | .issueDecide reqId accept =>
      match s.issueReqs[reqId]? with
      | some { phase := .pending ctx amt, client } =>
        let e' : ACTIssueEntry n := { phase := .decided accept ctx amt, client }
        (none, { s with issueReqs := s.issueReqs.set reqId e' })
      | _ => (none, s)
    | .pollPendingSpend => (s.nextPendingSpend, s)
    | .spendRefund sid refund? =>
      let ok := match refund? with
        | none => true
        | some r => decide (r < maxCredit s.secParam)
      if ok then
        match s.spendReqs[sid]? with
        | some { phase := .pending noteId ctx debit, client } =>
          let e' : ACTSpendEntry n := { phase := .decided refund? noteId ctx debit, client }
          (none, { s with spendReqs := s.spendReqs.set sid e' })
        | _ => (none, s)
      else (none, s)
    | _ => (none, s)
  else
    match x with
    | .issueReq ctx amt =>
      if decide (ctx.length ≤ ctxBound s.secParam) &&
          decide (1 ≤ amt ∧ amt < maxCredit s.secParam) then
        (some (.issueId s.issueReqs.length),
          { s with issueReqs := s.issueReqs ++ [{ phase := .pending ctx amt, client := i }] })
      else (none, s)
    | .pollIssue reqId =>
      match s.issueReqs[reqId]? with
      | some { phase := .finalized nid?, client } =>
        if client == i then (some (.issueResult nid?), s) else (none, s)
      | _ => (none, s)
    | .spendReq noteId ctx debit =>
      if decide (ctx.length ≤ ctxBound s.secParam) then
        match s.noteOf i noteId ctx with
        | some note =>
          if note.canSpend (maxCredit s.secParam) debit then
            (some (.spendId s.spendReqs.length),
              { s with spendReqs := s.spendReqs ++
                [{ phase := .pending noteId ctx debit, client := i }] })
          else (none, s)
        | none => (none, s)
      else (none, s)
    | .pollSpend sid =>
      match s.spendReqs[sid]? with
      | some { phase := .finalized res?, client } =>
        if client == i then (some (.spendResult res?), s) else (none, s)
      | _ => (none, s)
    | _ => (none, s)

/-- Attempt to settle spend `sid` of `client` with refund `r` against live note `old` at index
`idx`: if `ACTNote.canSpend` and `r < maxCredit s.secParam` hold, replace `old` in place with
`{ id := 2 * sid + 1, owner, credit := old.balance - debit, refund := r, ctx }`, update
`totalGranted`/`totalSpent`, and finalize `sid` to `some ⟨2 * sid + 1, r⟩`; otherwise finalize
`sid` to `none`. -/
@[expose] def ACTState.settleSpendOnNote {n : ℕ} (maxCredit : ℕ → ℕ) (s : ACTState n) (sid : ℕ)
    (client : Fin (n + 1)) (ctx : List Bool) (debit r : ℕ) (old : ACTNote n) (idx : ℕ) :
    ACTState n :=
  if old.canSpend (maxCredit s.secParam) debit && decide (r < maxCredit s.secParam) then
    let nid := 2 * sid + 1
    let newNote : ACTNote n :=
      { id := nid, owner := actOwnerOf s.corrupt client,
        credit := old.balance - debit, refund := r, ctx }
    { s with
      totalGranted := s.totalGranted + r
      totalSpent := s.totalSpent + debit
      spendReqs := s.spendReqs.set sid ⟨.finalized (some ⟨nid, r⟩), client⟩
      notes := s.notes.set idx newNote }
  else { s with spendReqs := s.spendReqs.set sid ⟨.finalized none, client⟩ }

/-- Settle a decided spend entry `sid` of `client` for `(refund?, noteId, ctx, debit)`: finalize
to `none` when `refund? = none` or the referenced live note is absent for `(owner, ctx)`, and
otherwise delegate to `ACTState.settleSpendOnNote`. Shared directly by `factOnBackdoor` and its
strict-PPT certification in `PPT.lean`. -/
@[expose] def ACTState.settleSpend {n : ℕ} (maxCredit : ℕ → ℕ) (s : ACTState n) (sid : ℕ)
    (client : Fin (n + 1)) (refund? : Option ℕ) (noteId : ℕ) (ctx : List Bool) (debit : ℕ) :
    ACTState n :=
  match refund? with
  | none => { s with spendReqs := s.spendReqs.set sid ⟨.finalized none, client⟩ }
  | some r =>
    match findACTNoteIdx s.notes noteId (actOwnerOf s.corrupt client) ctx with
    | some (old, idx) => s.settleSpendOnNote maxCredit sid client ctx debit r old idx
    | none => { s with spendReqs := s.spendReqs.set sid ⟨.finalized none, client⟩ }

/-- Deterministic backdoor step of `fact`. `deliverIssue` mints a fresh live note with
`1 ≤ amt ∧ amt < maxCredit κ` and `refund = 0`. `deliverSpend` delegates decided entries to
`ACTState.settleSpend`. -/
@[expose] def factOnBackdoor {n : ℕ} (maxCredit : ℕ → ℕ) (q : ACTBackQ) (s : ACTState n) :
    ACTBackR n × ACTState n :=
  match q with
  | .poll => (.snapshot s.openIssueViews s.openSpendViews, s)
  | .deliverIssue reqId =>
    match s.issueReqs[reqId]? with
    | some { phase := .decided accept ctx amt, client } =>
      if accept && decide (1 ≤ amt ∧ amt < maxCredit s.secParam) then
        let nid := 2 * reqId
        let note : ACTNote n :=
          { id := nid, owner := actOwnerOf s.corrupt client, credit := amt, refund := 0, ctx }
        (.ack, { s with
          totalGranted := s.totalGranted + amt
          issueReqs := s.issueReqs.set reqId { phase := .finalized (some nid), client }
          notes := note :: s.notes })
      else
        (.ack, { s with
          issueReqs := s.issueReqs.set reqId { phase := .finalized none, client } })
    | _ => (.ack, s)
  | .deliverSpend sid =>
    match s.spendReqs[sid]? with
    | some { phase := .decided refund? noteId ctx debit, client } =>
      (.ack, s.settleSpend maxCredit sid client refund? noteId ctx debit)
    | _ => (.ack, s)

/-- Ideal `(n + 1)`-party Anonymous Credit Token functionality `fact`. Party `0` is the Issuer and
parties `1..n` are Clients. -/
@[expose] def fact (n : ℕ) (maxCredit ctxBound : ℕ → ℕ) :
    IdealFunctionality (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) where
  State := ACTState n
  init κ C := pure { secParam := κ, corrupt := C }
  onInput i x s := pure (factOnInput maxCredit ctxBound i x s)
  onBackdoor q s := pure (factOnBackdoor maxCredit q s)

/-- `fact` is deterministic and makes `0` imported oracle calls per activation. -/
theorem fact_polyBounded (n : ℕ) (maxCredit ctxBound : ℕ → ℕ) :
    (fact n maxCredit ctxBound).toProtocol.PolyBounded 0 := fun _ _ => by
  rw [Polynomial.eval_zero]
  refine ⟨OracleComp.IsCostBounded.pure _ 0, fun q _ => ?_⟩
  rcases q with ⟨_, _⟩ | _ <;> exact OracleComp.IsCostBounded.pure _ 0

/-! ### Credit conservation, `(V4)` range, and single-use consumption invariant -/

private theorem sum_map_set {α : Type} (f : α → ℕ) (l : List α) {idx : ℕ} {old new : α}
    (h : l[idx]? = some old) :
    ((l.set idx new).map f).sum + f old = (l.map f).sum + f new := by
  induction l generalizing idx with
  | nil => simp at h
  | cons a rest ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.set_cons_zero, List.map_cons, List.sum_cons]
      omega
    | succ idx =>
      have hrec := ih h
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons] at hrec ⊢
      omega

private theorem mem_of_mem_set {α : Type} {l : List α} {idx : ℕ} {new x : α}
    (h : x ∈ l.set idx new) : x ∈ l ∨ x = new := by
  induction l generalizing idx with
  | nil => simp at h
  | cons a rest ih =>
    cases idx with
    | zero =>
      rcases List.mem_cons.1 h with rfl | hrest
      · exact Or.inr rfl
      · exact Or.inl (List.mem_cons_of_mem a hrest)
    | succ idx =>
      rcases List.mem_cons.1 h with rfl | hrest
      · exact Or.inl (List.mem_cons_self ..)
      · rcases ih hrest with hl | rfl
        · exact Or.inl (List.mem_cons_of_mem a hl)
        · exact Or.inr rfl

private theorem nodup_set_of_not_mem {α : Type} {l : List α} {idx : ℕ} {x : α}
    (hnd : l.Nodup) (hx : x ∉ l) : (l.set idx x).Nodup := by
  induction l generalizing idx with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    rw [List.mem_cons, not_or] at hx
    cases idx with
    | zero => exact List.nodup_cons.2 ⟨hx.2, hnd.2⟩
    | succ idx =>
      refine List.nodup_cons.2 ⟨fun hmem => ?_, ih hnd.2 hx.2⟩
      rcases mem_of_mem_set hmem with hrest | rfl
      · exact hnd.1 hrest
      · exact hx.1 rfl

private theorem not_mem_set_of_nodup {α : Type} {l : List α} {idx : ℕ} {old new : α}
    (hnd : l.Nodup) (hget : l[idx]? = some old) (hne : new ≠ old) :
    old ∉ l.set idx new := by
  induction l generalizing idx with
  | nil => simp at hget
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simp only [List.set_cons_zero, List.mem_cons, not_or]
      exact ⟨hne.symm, hnd.1⟩
    | succ idx =>
      simp only [List.getElem?_cons_succ] at hget
      simp only [List.set_cons_succ, List.mem_cons, not_or]
      refine ⟨?_, ih hnd.2 hget⟩
      rintro rfl
      exact hnd.1 (List.mem_of_getElem? hget)

private theorem getElem?_append_of_eq_some {α : Type} {l xs : List α} {idx : ℕ} {e : α}
    (h : l[idx]? = some e) : (l ++ xs)[idx]? = some e := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
  exact h

/-- Conservation, separate `(V4)` credit/refund range, and note-handle uniqueness invariant of
`ACTState`, matching `Credit.Ledger.Conserves` and `ACTMQ.NoteInRange`. -/
structure ACTState.Inv {n : ℕ} (maxCredit : ℕ → ℕ) (s : ACTState n) : Prop where
  /-- All granted credit is either spent or still held in live notes. -/
  conserves : s.totalSpent + s.totalOutstanding = s.totalGranted
  /-- Every live note satisfies `(V4)` separately: `credit < maxCredit κ ∧ refund < maxCredit κ`. -/
  bounded : ∀ note ∈ s.notes, note.InRange (maxCredit s.secParam)
  /-- Live note handles are pairwise distinct. -/
  nodupIds : (s.notes.map ACTNote.id).Nodup
  /-- Every live issued note `2 * r` corresponds to a finalized issuance entry `r`. -/
  issuedFinalized : ∀ r, 2 * r ∈ s.notes.map ACTNote.id →
    ∃ e nid?, s.issueReqs[r]? = some e ∧ e.phase = .finalized nid?
  /-- Every live spend-change note `2 * sid + 1` corresponds to a finalized spend entry `sid`. -/
  changeFinalized : ∀ sid, 2 * sid + 1 ∈ s.notes.map ACTNote.id →
    ∃ e res?, s.spendReqs[sid]? = some e ∧ e.phase = .finalized res?

/-- Ideal credit conservation: cumulative debits never exceed cumulative grants (issuances plus
refunds), for any static corruption set `C`. -/
theorem ACTState.Inv.spent_le_granted {n : ℕ} {maxCredit : ℕ → ℕ} {s : ACTState n}
    (h : s.Inv maxCredit) : s.totalSpent ≤ s.totalGranted := by
  have hc := h.conserves
  omega

/-- The initial state of `fact` satisfies `ACTState.Inv` for every `(κ, C)`. -/
theorem ACTState.inv_init {n : ℕ} (maxCredit : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin (n + 1))) :
    ({ secParam := κ, corrupt := C } : ACTState n).Inv maxCredit :=
  ⟨rfl, (fun _ h => nomatch h), List.nodup_nil,
    (fun _ h => nomatch h), (fun _ h => nomatch h)⟩

private theorem inv_issueDecide {n : ℕ} {maxCredit : ℕ → ℕ} {s : ACTState n}
    (h : s.Inv maxCredit) {rid : ℕ} {ctx : List Bool} {amt : ℕ} {accept : Bool}
    {cl : Fin (n + 1)}
    (hreq : s.issueReqs[rid]? = some { phase := .pending ctx amt, client := cl }) :
    ({ s with issueReqs := s.issueReqs.set rid ⟨.decided accept ctx amt, cl⟩ } :
      ACTState n).Inv maxCredit := by
  refine ⟨h.conserves, h.bounded, h.nodupIds, fun r hr => ?_, h.changeFinalized⟩
  obtain ⟨e, nid?, he, hph⟩ := h.issuedFinalized r hr
  have hne : r ≠ rid := by
    rintro rfl
    rw [hreq] at he
    cases he
    cases hph
  exact ⟨e, nid?, by rw [List.getElem?_set_ne (Ne.symm hne)]; exact he, hph⟩

private theorem inv_spendRefund {n : ℕ} {maxCredit : ℕ → ℕ} {s : ACTState n}
    (h : s.Inv maxCredit) {sid noteId debit : ℕ} {ctx : List Bool} {r? : Option ℕ}
    {cl : Fin (n + 1)}
    (hreq : s.spendReqs[sid]? = some { phase := .pending noteId ctx debit, client := cl }) :
    ({ s with spendReqs := s.spendReqs.set sid ⟨.decided r? noteId ctx debit, cl⟩ } :
      ACTState n).Inv maxCredit := by
  refine ⟨h.conserves, h.bounded, h.nodupIds, h.issuedFinalized, fun sid' hsid' => ?_⟩
  obtain ⟨e, res?, he, hph⟩ := h.changeFinalized sid' hsid'
  have hne : sid' ≠ sid := by
    rintro rfl
    rw [hreq] at he
    cases he
    cases hph
  exact ⟨e, res?, by rw [List.getElem?_set_ne (Ne.symm hne)]; exact he, hph⟩

private theorem inv_onInput_issuer {n : ℕ} {maxCredit ctxBound : ℕ → ℕ} {s : ACTState n}
    (h : s.Inv maxCredit) (x : ACTInput) :
    (factOnInput maxCredit ctxBound 0 x s).2.Inv maxCredit := by
  cases x with
  | issueDecide rid acc =>
    dsimp only [factOnInput]; simp only [↓reduceIte]
    cases he : s.issueReqs[rid]? with
    | none => exact h
    | some e =>
      rcases e with ⟨ph, cl⟩
      cases ph with
      | pending ctx amt => exact inv_issueDecide h he
      | decided _ _ _ | finalized _ => exact h
  | spendRefund sid r? =>
    dsimp only [factOnInput]; simp only [↓reduceIte]
    split_ifs
    · cases he : s.spendReqs[sid]? with
      | none => exact h
      | some e =>
        rcases e with ⟨ph, cl⟩
        cases ph with
        | pending nid ctx d => exact inv_spendRefund h he
        | decided _ _ _ _ | finalized _ => exact h
    · exact h
  | _ => dsimp only [factOnInput]; simp only [↓reduceIte]; exact h

private theorem inv_onInput_client {n : ℕ} {maxCredit ctxBound : ℕ → ℕ} {s : ACTState n}
    (h : s.Inv maxCredit) {i : Fin (n + 1)} (hi : i ≠ 0) (x : ACTInput) :
    (factOnInput maxCredit ctxBound i x s).2.Inv maxCredit := by
  cases x with
  | issueReq ctx amt =>
    dsimp only [factOnInput]; simp only [hi, ↓reduceIte]
    split_ifs
    · exact ⟨h.conserves, h.bounded, h.nodupIds,
        fun r hr => let ⟨e, nid?, he, hph⟩ := h.issuedFinalized r hr
          ⟨e, nid?, getElem?_append_of_eq_some he, hph⟩,
        h.changeFinalized⟩
    · exact h
  | pollIssue rid =>
    dsimp only [factOnInput]; simp only [hi, ↓reduceIte]
    cases s.issueReqs[rid]? with
    | none => exact h
    | some e =>
      rcases e with ⟨ph, cl⟩
      cases ph with
      | pending _ _ | decided _ _ _ => exact h
      | finalized _ => dsimp only; split_ifs <;> exact h
  | spendReq nid ctx d =>
    dsimp only [factOnInput]; simp only [hi, ↓reduceIte]
    split_ifs
    · cases s.noteOf i nid ctx with
      | none => exact h
      | some note =>
        dsimp only
        split_ifs
        · exact ⟨h.conserves, h.bounded, h.nodupIds, h.issuedFinalized,
            fun sid hsid => let ⟨e, res?, he, hph⟩ := h.changeFinalized sid hsid
              ⟨e, res?, getElem?_append_of_eq_some he, hph⟩⟩
        · exact h
    · exact h
  | pollSpend sid =>
    dsimp only [factOnInput]; simp only [hi, ↓reduceIte]
    cases s.spendReqs[sid]? with
    | none => exact h
    | some e =>
      rcases e with ⟨ph, cl⟩
      cases ph with
      | pending _ _ _ | decided _ _ _ _ => exact h
      | finalized _ => dsimp only; split_ifs <;> exact h
  | _ => dsimp only [factOnInput]; simp only [hi, ↓reduceIte]; exact h

/-- Every party-port activation preserves `ACTState.Inv` (party inputs never mutate `notes`,
`totalGranted`, or `totalSpent`, and never reopen a finalized request entry). -/
theorem ACTState.Inv.onInput {n : ℕ} {maxCredit ctxBound : ℕ → ℕ} {s : ACTState n}
    (h : s.Inv maxCredit) (i : Fin (n + 1)) (x : ACTInput) :
    (factOnInput maxCredit ctxBound i x s).2.Inv maxCredit := by
  by_cases hi : i = 0
  · subst hi; exact inv_onInput_issuer h x
  · exact inv_onInput_client h hi x

private theorem inv_deliverIssue {n : ℕ} {maxCredit : ℕ → ℕ} {s : ACTState n}
    (h : s.Inv maxCredit) (reqId : ℕ) :
    (factOnBackdoor maxCredit (.deliverIssue reqId) s).2.Inv maxCredit := by
  dsimp only [factOnBackdoor]
  cases he : s.issueReqs[reqId]? with
  | none => exact h
  | some e =>
    have hlt : reqId < s.issueReqs.length := (List.getElem?_eq_some_iff.mp he).1
    rcases e with ⟨ph, cl⟩
    cases ph with
    | pending _ _ | finalized _ => exact h
    | decided accept ctx amt =>
      have hnotMem : 2 * reqId ∉ s.notes.map ACTNote.id := fun hm => by
        obtain ⟨e', nid?, he', hph'⟩ := h.issuedFinalized reqId hm
        rw [he] at he'; cases he'; cases hph'
      dsimp only
      split_ifs with hc
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · have hcon := h.conserves
          simp only [ACTState.totalOutstanding, List.map_cons, List.sum_cons,
            ACTNote.balance] at hcon ⊢
          omega
        · intro note hmem
          rcases List.mem_cons.1 hmem with rfl | hold
          · have hpos := hc.2.1
            have hlt' := hc.2.2
            exact ⟨hlt', by dsimp only; omega⟩
          · exact h.bounded note hold
        · exact List.nodup_cons.2 ⟨hnotMem, h.nodupIds⟩
        · intro r hr
          simp only [List.map_cons, List.mem_cons] at hr
          rcases hr with heq | hold
          · have hrEq : r = reqId := by omega
            subst hrEq
            exact ⟨_, some (2 * r), by rw [List.getElem?_set_self hlt], rfl⟩
          · obtain ⟨e', nid?, he', hph'⟩ := h.issuedFinalized r hold
            have hne : r ≠ reqId := by rintro rfl; rw [he] at he'; cases he'; cases hph'
            exact ⟨e', nid?, by rw [List.getElem?_set_ne (Ne.symm hne)]; exact he', hph'⟩
        · intro sid hsid
          simp only [List.map_cons, List.mem_cons] at hsid
          rcases hsid with heq | hold
          · omega
          · exact h.changeFinalized sid hold
      · refine ⟨h.conserves, h.bounded, h.nodupIds, fun r hr => ?_, h.changeFinalized⟩
        obtain ⟨e', nid?, he', hph'⟩ := h.issuedFinalized r hr
        have hne : r ≠ reqId := by rintro rfl; rw [he] at he'; cases he'; cases hph'
        exact ⟨e', nid?, by rw [List.getElem?_set_ne (Ne.symm hne)]; exact he', hph'⟩

private theorem inv_deliverSpend_reject {n : ℕ} {maxCredit : ℕ → ℕ} {s : ACTState n}
    (h : s.Inv maxCredit) {sid noteId debit : ℕ} {ctx : List Bool} {r? : Option ℕ}
    {cl : Fin (n + 1)}
    (he : s.spendReqs[sid]? = some { phase := .decided r? noteId ctx debit, client := cl }) :
    ({ s with spendReqs := s.spendReqs.set sid { phase := .finalized none, client := cl } } :
      ACTState n).Inv maxCredit := by
  refine ⟨h.conserves, h.bounded, h.nodupIds, h.issuedFinalized, fun sid' hsid' => ?_⟩
  obtain ⟨e', res?, he', hph'⟩ := h.changeFinalized sid' hsid'
  have hne : sid' ≠ sid := by rintro rfl; rw [he] at he'; cases he'; cases hph'
  exact ⟨e', res?, by rw [List.getElem?_set_ne (Ne.symm hne)]; exact he', hph'⟩

private theorem inv_deliverSpend {n : ℕ} {maxCredit : ℕ → ℕ} {s : ACTState n}
    (h : s.Inv maxCredit) (sid : ℕ) :
    (factOnBackdoor maxCredit (.deliverSpend sid) s).2.Inv maxCredit := by
  dsimp only [factOnBackdoor]
  cases he : s.spendReqs[sid]? with
  | none => exact h
  | some e =>
    have hlt : sid < s.spendReqs.length := (List.getElem?_eq_some_iff.mp he).1
    rcases e with ⟨ph, cl⟩
    cases ph with
    | pending _ _ _ | finalized _ => exact h
    | decided r? noteId ctx debit =>
      dsimp only [ACTState.settleSpend]
      cases r? with
      | none => exact inv_deliverSpend_reject h he
      | some r =>
        cases hf : findACTNoteIdx s.notes noteId (actOwnerOf s.corrupt cl) ctx with
        | none => exact inv_deliverSpend_reject h he
        | some p =>
          rcases p with ⟨old, idx⟩
          dsimp only [ACTState.settleSpendOnNote]
          split_ifs with hc
          · simp only [Bool.and_eq_true, ACTNote.canSpend, decide_eq_true_eq] at hc
            have hget := (findACTNoteIdx_eq_some_spec hf).1
            have hnotMem : 2 * sid + 1 ∉ s.notes.map ACTNote.id := fun hm => by
              obtain ⟨e', res?, he', hph'⟩ := h.changeFinalized sid hm
              rw [he] at he'; cases he'; cases hph'
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · have hsum := sum_map_set ACTNote.balance s.notes (new :=
                { id := 2 * sid + 1, owner := actOwnerOf s.corrupt cl,
                  credit := old.balance - debit, refund := r, ctx }) hget
              have hcon := h.conserves
              have hdeb := hc.1.2.2.2.1
              dsimp only [ACTState.totalOutstanding, ACTNote.balance] at hcon hsum hdeb ⊢
              omega
            · intro note hmem
              rcases mem_of_mem_set hmem with hold | rfl
              · exact h.bounded note hold
              · exact ⟨hc.1.2.2.2.2, hc.2⟩
            · rw [List.map_set]
              exact nodup_set_of_not_mem h.nodupIds hnotMem
            · intro r' hr'
              rw [List.map_set] at hr'
              rcases mem_of_mem_set hr' with hold | heq
              · exact h.issuedFinalized r' hold
              · dsimp only at heq; omega
            · intro sid' hsid'
              rw [List.map_set] at hsid'
              rcases mem_of_mem_set hsid' with hold | heq
              · obtain ⟨e', res?, he', hph'⟩ := h.changeFinalized sid' hold
                have hne : sid' ≠ sid := by rintro rfl; rw [he] at he'; cases he'; cases hph'
                exact ⟨e', res?, by rw [List.getElem?_set_ne (Ne.symm hne)]; exact he', hph'⟩
              · dsimp only at heq
                have hEq : sid' = sid := by omega
                subst hEq
                exact ⟨_, some ⟨2 * sid' + 1, r⟩, by rw [List.getElem?_set_self hlt], rfl⟩
          · exact inv_deliverSpend_reject h he

/-- Every backdoor activation preserves `ACTState.Inv` (exact conservation, separate `(V4)` note
range bounds, handle uniqueness, and finalized-source tracking). -/
theorem ACTState.Inv.onBackdoor {n : ℕ} {maxCredit : ℕ → ℕ} {s : ACTState n}
    (h : s.Inv maxCredit) (q : ACTBackQ) :
    (factOnBackdoor maxCredit q s).2.Inv maxCredit := by
  cases q with
  | poll => exact h
  | deliverIssue reqId => exact inv_deliverIssue h reqId
  | deliverSpend sid => exact inv_deliverSpend h sid

/-- An accepted `deliverSpend` atomically consumes the referenced live note: its handle no longer
appears in `notes` and no client (honest or corrupt) can look up `noteId` again. -/
theorem ACTState.Inv.deliverSpend_consumes_note {n : ℕ} {maxCredit : ℕ → ℕ} {s : ACTState n}
    (h : s.Inv maxCredit) {sid noteId debit r idx : ℕ} {ctx : List Bool}
    {client : Fin (n + 1)} {old : ACTNote n}
    (hreq : s.spendReqs[sid]? = some { phase := .decided (some r) noteId ctx debit, client })
    (hfind : findACTNoteIdx s.notes noteId (actOwnerOf s.corrupt client) ctx = some (old, idx))
    (hcan : old.canSpend (maxCredit s.secParam) debit = true)
    (hr : r < maxCredit s.secParam) :
    let s' := (factOnBackdoor maxCredit (.deliverSpend sid) s).2
    noteId ∉ s'.notes.map ACTNote.id ∧ ∀ i c, s'.noteOf i noteId c = none := by
  obtain ⟨hget, hid, -, -⟩ := findACTNoteIdx_eq_some_spec hfind
  have hfresh : 2 * sid + 1 ∉ s.notes.map ACTNote.id := fun hm => by
    obtain ⟨e', res?, he', hph'⟩ := h.changeFinalized sid hm
    rw [hreq] at he'; cases he'; cases hph'
  have hgetMap : (s.notes.map ACTNote.id)[idx]? = some noteId := by
    rw [List.getElem?_map, hget, Option.map_some, hid]
  have hne : 2 * sid + 1 ≠ noteId := by
    intro heq
    apply hfresh
    rw [heq]
    exact List.mem_of_getElem? hgetMap
  have hnotMem :
      noteId ∉ (factOnBackdoor maxCredit (.deliverSpend sid) s).2.notes.map ACTNote.id := by
    simp only [factOnBackdoor, ACTState.settleSpend, ACTState.settleSpendOnNote, hreq, hfind, hcan,
      hr, decide_true, Bool.and_self, ↓reduceIte, List.map_set]
    exact not_mem_set_of_nodup h.nodupIds hgetMap hne
  refine ⟨hnotMem, fun i c => ?_⟩
  cases hf : findACTNoteIdx (factOnBackdoor maxCredit (.deliverSpend sid) s).2.notes noteId
      (actOwnerOf s.corrupt i) c with
  | none =>
    dsimp only [ACTState.noteOf]
    have hcor : (factOnBackdoor maxCredit (.deliverSpend sid) s).2.corrupt = s.corrupt := by
      simp only [factOnBackdoor, ACTState.settleSpend, ACTState.settleSpendOnNote, hreq, hfind,
        hcan, hr, decide_true, Bool.and_self, ↓reduceIte]
    rw [hcor, hf]
    rfl
  | some p =>
    exfalso
    obtain ⟨hget', hid', -, -⟩ := findACTNoteIdx_eq_some_spec hf
    exact hnotMem (hid' ▸ List.mem_map_of_mem (List.mem_of_getElem? hget'))

/-! ### Immediate spend-view invariance under matched admissible submissions -/

/-- Backdoor `poll` snapshots are invariant under arbitrary relabelings of private client indices
and note handles on `spendReqs`. -/
theorem factOnBackdoor_poll_mapSpendPrivate {n : ℕ} (maxCredit : ℕ → ℕ)
    (fClient : Fin (n + 1) → Fin (n + 1)) (fNote : ℕ → ℕ) (s : ACTState n) :
    (factOnBackdoor maxCredit .poll (s.mapSpendPrivate fClient fNote)).1 =
      (factOnBackdoor maxCredit .poll s).1 := by
  simp only [factOnBackdoor, ACTState.openSpendViews, ACTState.openIssueViews,
    ACTState.mapSpendPrivate, List.zipIdx_map, List.filterMap_map]
  congr 1
  refine List.filterMap_congr rfl fun p _ => ?_
  rcases p with ⟨⟨ph, cl⟩, sid⟩
  cases ph <;> rfl

/-- Issuer `0`'s `pollPendingSpend` output is invariant under arbitrary relabelings of private
client indices and note handles on `spendReqs`. -/
theorem factOnInput_zero_pollPendingSpend_mapSpendPrivate {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    (fClient : Fin (n + 1) → Fin (n + 1)) (fNote : ℕ → ℕ) (s : ACTState n) :
    (factOnInput maxCredit ctxBound 0 .pollPendingSpend (s.mapSpendPrivate fClient fNote)).1 =
      (factOnInput maxCredit ctxBound 0 .pollPendingSpend s).1 := by
  simp only [factOnInput, ↓reduceIte, ACTState.nextPendingSpend, ACTState.mapSpendPrivate,
    List.zipIdx_map, List.findSome?_map]
  have hfn : (fun p : ACTSpendEntry n × ℕ =>
      match p.1.phase.mapNoteId fNote with
      | .pending _ ctx debit => some (ACTOutput.pendingSpend (n := n) p.2 ctx debit)
      | _ => none) =
      (fun p : ACTSpendEntry n × ℕ =>
      match p.1.phase with
      | .pending _ ctx debit => some (ACTOutput.pendingSpend (n := n) p.2 ctx debit)
      | _ => none) := by
    funext p
    cases p.1.phase <;> rfl
  exact congrArg (List.findSome? · s.spendReqs.zipIdx) hfn

/-- Issuer `0`'s `spendRefund` decision commutes with arbitrary relabelings of private client
indices and note handles on `spendReqs`, relating both the output and the relabeled successor
state. -/
theorem factOnInput_zero_spendRefund_mapSpendPrivate {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    (fClient : Fin (n + 1) → Fin (n + 1)) (fNote : ℕ → ℕ) (sid : ℕ) (refund? : Option ℕ)
    (s : ACTState n) :
    factOnInput maxCredit ctxBound 0 (.spendRefund sid refund?) (s.mapSpendPrivate fClient fNote) =
      ((factOnInput maxCredit ctxBound 0 (.spendRefund sid refund?) s).1,
        (factOnInput maxCredit ctxBound 0 (.spendRefund sid refund?) s).2.mapSpendPrivate
          fClient fNote) := by
  dsimp only [factOnInput]
  simp only [↓reduceIte, ACTState.mapSpendPrivate, List.getElem?_map]
  cases refund? with
  | none =>
    simp only [↓reduceIte]
    cases s.spendReqs[sid]? with
    | none => rfl
    | some e => rcases e with ⟨ph, cl⟩; cases ph <;> simp [ACTSpendPhase.mapNoteId, List.map_set]
  | some r =>
    by_cases hok : r < maxCredit s.secParam
    · simp only [hok, decide_true, ↓reduceIte]
      cases s.spendReqs[sid]? with
      | none => rfl
      | some e => rcases e with ⟨ph, cl⟩; cases ph <;> simp [ACTSpendPhase.mapNoteId, List.map_set]
    · simp only [hok, decide_false, Bool.false_eq_true, ↓reduceIte]

/-- Equality of immediate spend views under matched admissible submissions: two clients `i ≠ 0`
and `j ≠ 0` holding admissible live notes `(nid₁, note₁)` and `(nid₂, note₂)` for the same
`(ctx, debit)` who submit `spendReq` in order `(i, j)` versus `(j, i)` yield identical immediate
backdoor `poll` snapshots and identical immediate issuer `0` `pollPendingSpend` outputs.
Spend-handle ordering, open-request counts, request IDs, `ctx`, `debit`, decisions, named
issuances in the backdoor snapshot, and subsequent note-consumption effects remain fixed or still
visible rather than hidden by this immediate-view equality. -/
theorem factOnInput_spendReq_swap_views {n : ℕ} (maxCredit ctxBound : ℕ → ℕ) (s : ACTState n)
    {i j : Fin (n + 1)} (hi : i ≠ 0) (hj : j ≠ 0) {nid₁ nid₂ : ℕ} {ctx : List Bool} {debit : ℕ}
    {note₁ note₂ : ACTNote n}
    (hctx : ctx.length ≤ ctxBound s.secParam)
    (hn₁ : s.noteOf i nid₁ ctx = some note₁)
    (hn₂ : s.noteOf j nid₂ ctx = some note₂)
    (hc₁ : note₁.canSpend (maxCredit s.secParam) debit = true)
    (hc₂ : note₂.canSpend (maxCredit s.secParam) debit = true) :
    let s₁ := (factOnInput maxCredit ctxBound j (.spendReq nid₂ ctx debit)
      (factOnInput maxCredit ctxBound i (.spendReq nid₁ ctx debit) s).2).2
    let s₂ := (factOnInput maxCredit ctxBound i (.spendReq nid₁ ctx debit)
      (factOnInput maxCredit ctxBound j (.spendReq nid₂ ctx debit) s).2).2
    (factOnBackdoor maxCredit .poll s₁).1 = (factOnBackdoor maxCredit .poll s₂).1 ∧
    (factOnInput maxCredit ctxBound 0 .pollPendingSpend s₁).1 =
      (factOnInput maxCredit ctxBound 0 .pollPendingSpend s₂).1 := by
  have hstep : ∀ (sp : List (ACTSpendEntry n)) {k : Fin (n + 1)} {nid : ℕ} {note : ACTNote n},
      k ≠ 0 → s.noteOf k nid ctx = some note →
      note.canSpend (maxCredit s.secParam) debit = true →
      (factOnInput maxCredit ctxBound k (.spendReq nid ctx debit)
        { s with spendReqs := sp }).2 =
        { s with spendReqs := sp ++ [⟨.pending nid ctx debit, k⟩] } :=
    fun sp {k nid note} hk htn htc' => by
      dsimp only [factOnInput]
      have hn' : ({ s with spendReqs := sp } : ACTState n).noteOf k nid ctx = some note := htn
      simp only [hk, hctx, decide_true, ↓reduceIte, hn', htc']
  have h1 : (factOnInput maxCredit ctxBound j (.spendReq nid₂ ctx debit)
      (factOnInput maxCredit ctxBound i (.spendReq nid₁ ctx debit) s).2).2 =
      { s with spendReqs := s.spendReqs ++
        [{ phase := .pending nid₁ ctx debit, client := i },
         { phase := .pending nid₂ ctx debit, client := j }] } := by
    rw [hstep s.spendReqs hi hn₁ hc₁, hstep _ hj hn₂ hc₂]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have h2 : (factOnInput maxCredit ctxBound i (.spendReq nid₁ ctx debit)
      (factOnInput maxCredit ctxBound j (.spendReq nid₂ ctx debit) s).2).2 =
      { s with spendReqs := s.spendReqs ++
        [{ phase := .pending nid₂ ctx debit, client := j },
         { phase := .pending nid₁ ctx debit, client := i }] } := by
    rw [hstep s.spendReqs hj hn₂ hc₂, hstep _ hi hn₁ hc₁]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hconst : ∀ (a b : Fin (n + 1)) (u v : ℕ),
      ({ s with spendReqs := s.spendReqs ++
        [{ phase := .pending u ctx debit, client := a },
         { phase := .pending v ctx debit, client := b }] } : ACTState n).mapSpendPrivate
        (fun _ => 0) (fun _ => 0) =
      ({ s with spendReqs := s.spendReqs.map (fun e =>
          { phase := e.phase.mapNoteId (fun _ => 0), client := 0 }) ++
        [{ phase := .pending 0 ctx debit, client := 0 },
         { phase := .pending 0 ctx debit, client := 0 }] } : ACTState n) := by
    intro a b u v
    simp [ACTState.mapSpendPrivate, ACTSpendPhase.mapNoteId]
  dsimp only
  rw [h1, h2]
  constructor
  · rw [← factOnBackdoor_poll_mapSpendPrivate maxCredit (fun _ => 0) (fun _ => 0),
      hconst i j nid₁ nid₂, ← hconst j i nid₂ nid₁, factOnBackdoor_poll_mapSpendPrivate]
  · rw [← factOnInput_zero_pollPendingSpend_mapSpendPrivate maxCredit ctxBound
        (fun _ => 0) (fun _ => 0),
      hconst i j nid₁ nid₂, ← hconst j i nid₂ nid₁,
      factOnInput_zero_pollPendingSpend_mapSpendPrivate]

end Cslib.Crypto.Protocols.UC
