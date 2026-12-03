/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.Core
public import CslibFrontier.Crypto.Protocols.UC.JointState

/-!
# Joint-State UC Multi-Session Dual-Mode DDH Commitment Definitions

This module defines the `m`-session joint-state UC bit-commitment protocol `jucCRSProtocol F d m`
in the single-CRS hybrid model (`compose (jucCRSHybrid F d m) (fcrs 2 (crsSample F d)).toProtocol`),
multiplexing `m` sessions of the Dual-Mode DDH commitment
(`CslibFrontier/Crypto/Protocols/UC/Constructions/CRSCommitment/Core.lean`) over **one** shared
copy of the ideal CRS functionality `fcrs 2 (crsSample F d)` (adapted from [CanettiRabin2003],
[CanettiFischlin2001], [Canetti2020]).

This module defines the construction and fixes its scope (party `0` as committer, party `1` as
receiver, and one static corruption set `C` shared across all `m` sessions); together with
`eval_exec_jucCRS_honestEnv` in
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCJointStateCRS/Protocol.lean` (certain acceptance
for the specific honest environment `honestJucCRSEnv`, `dummyAdversary`, and `C = ∅`), neither
gives a shared-CRS security or UC realization theorem. Hiding, computational binding as a
probability bound, and `Computational.EmulatesOn` realization of `fcom.multiSession (Fin m)` remain
open under #8377 and #5293.

## Protocol overview

```text
Shared setup (one single F_crs instance across all m sessions j ∈ Fin m):
  F_crs samples x, s, t ← F.sampleExp κ (d κ) once at init, and publishes
    crs = (h, u, v) = (x • g, s • g, t • g)  to all parties and the backdoor.

Session j ∈ Fin m  (committer P_0, receiver P_1; independent local slot (stC_j, stR_j)):

  Commit(j, b):
    P_0 ──query (0, ())──► F_crs ──► crs = (h, u, v)
    P_0 samples r_j ← F.sampleExp κ (d κ), sets r'_j := r_j % q,
        computes c_j := (r'_j • g + b • u, r'_j • h + b • v),
        records stC_j := committed c_j (b, r'_j)
    P_0 ──(j, c_j) [auth]──► P_1
    P_1 records stR_j := committed c_j   (polls return some .receipt)

  Open(j):
    P_0 records stC_j := opened c_j (b, r'_j)
    P_0 ──(j, (b, r'_j)) [auth]──► P_1
    P_1 ──query (1, ())──► F_crs ──► crs = (h, u, v)
    P_1 verifies r'_j < q ∧ c_j = dualModeCommit F desc crs b r'_j;
        if valid, records stR_j := opened b   (polls return some (.opened b))
```

### Model-specific mechanics (pull vs. textbook push)

* **Pull-based party ports and adversary-scheduled channel delivery:** In the UC port model of
  `CslibFrontier/Crypto/Protocols/UC/Execution.lean`, `fcrs` initializes eagerly in a single
  implicit session with a pullable backdoor
  (`CslibFrontier/Crypto/Protocols/UC/Functionality/CRS.lean`), honest receiver `1` outputs only
  when polled with `(1, ⟨j, .query⟩)`, and network traffic is adversary-driven via session-tagged
  queries `JucCRSNetQ m` (`⟨j, .readCommit⟩`, `⟨j, .readOpen⟩`, `⟨j, .deliverCommit c⟩`,
  `⟨j, .deliverOpen o⟩`) rather than push notifications.
* **Selected-slot `0 → 1` channel guards (`(F_crs, F_auth)`-hybrid model):** When committer `0` is
  honest (`0 ∉ C`), `deliverCommit` on a waiting slot in session `j` accepts `c` only when `c`
  matches honest committer `0`'s recorded commitment in that selected slot `j` (`c = c'`), and
  `deliverOpen` accepts `o` only when `o` matches honest committer `0`'s recorded opening in that
  selected slot `j` (`o = o'`, matching the honest commitment recorded for slot `j`). This states
  the exact equality checks performed at the selected-slot guards (implemented locally without
  modifying `corruptRouter`), rather than proving a general anti-forgery or cross-session
  anti-replay security theorem.
* **Fixed arity `m`, single committer, uniform static corruption set, and malleability:**
  Following `fcom.multiSession (Fin m)` in `CslibFrontier/Crypto/Protocols/UC/JointState.lean`, the
  session count `m : ℕ` is fixed in advance, party `0` is the committer and party `1` is the
  receiver in every session, and one static corruption set `C : Finset (Fin 2)` governs all `m`
  sessions. This fixes the committer and corruption set across sessions, establishing the scope
  of the construction rather than a shared-CRS security result (which remains open under #8377 and
  #5293). The commitment itself is **malleable**: from `c = (c₁, c₂)` for `b` with randomness `r`,
  the pair `(u - c₁, v - c₂)` is a commitment to `!b` with randomness `-r`, and an opening of `c`
  yields an opening of it. Nothing in this development excludes malleability or establishes that
  CRS reuse is safe under uniform corruption; bidirectional or multi-committer sessions are outside
  `fcom.multiSession (Fin m)` and require non-malleable commitments or independent reference
  strings (cf. [CanettiFischlin2001], [CanettiRabin2003]).
* **Relationship to single-session `CRSCommitment`:** `JucCRSSlot` factors one session's committer
  and receiver state as a named structure (leaving `CRSCommitment`'s pair-typed state and word
  codecs untouched); `jucCRSHybridAt_handle_inl_eq_crsCommitHybridAt` and
  `jucCRSHybridAt_handle_inr_eq_crsCommitHybridAt` prove that each session `j : Fin m` of
  `jucCRSHybridAt` executes the exact single-session transition of `crsCommitHybridAt`.
* **Approximate exponent sampling, receipt irreversibility, and clamping:** Exponents are drawn via
  `PrimeOrderGroupFamily.sampleExp`; `CRSReceiverState` preserves `.committed c` on invalid
  openings so `some .receipt` is never retracted; and `jucFixedCRSMachineWith` clamps CRS and
  commitment/opening replies to `elemLenBound F desc` and `F.order desc` (#8377, #5293).

## Main definitions

* `Cslib.Crypto.Protocols.UC.JointStateCRS.JucCRSSlot`,
  `Cslib.Crypto.Protocols.UC.JointStateCRS.JucCRSState`,
  `Cslib.Crypto.Protocols.UC.JointStateCRS.JucCRSState.empty`: per-session and `m`-session
  protocol states.
* `Cslib.Crypto.Protocols.UC.JointStateCRS.JucCRSNetQ`,
  `Cslib.Crypto.Protocols.UC.JointStateCRS.JucCRSFullNetQ`,
  `Cslib.Crypto.Protocols.UC.JointStateCRS.JucCRSRoutedQ`,
  `Cslib.Crypto.Protocols.UC.JointStateCRS.JucCRSRoutedR`,
  `Cslib.Crypto.Protocols.UC.JointStateCRS.JucCRSExecSpec`: session-tagged channel and execution
  port types (reusing `CRSCommitFullNetR`).
* `Cslib.Crypto.Protocols.UC.JointStateCRS.jucCRSHybridAt`,
  `Cslib.Crypto.Protocols.UC.JointStateCRS.jucCRSHybrid`,
  `Cslib.Crypto.Protocols.UC.JointStateCRS.jucCRSProtocol`: the `m`-session single-committer
  joint-state commitment protocol over one shared `fcrs`.
* `Cslib.Crypto.Protocols.UC.JointStateCRS.jucFixedCRSMachineWith`,
  `Cslib.Crypto.Protocols.UC.JointStateCRS.jucFixedCRSMachine`: fixed-CRS execution machines
  sharing one `CRSTriple` across all `m` sessions.

## Main results

* `Cslib.Crypto.Protocols.UC.JointStateCRS.jucCRSHybridAt_handle_inl_eq_crsCommitHybridAt`,
  `Cslib.Crypto.Protocols.UC.JointStateCRS.jucCRSHybridAt_handle_inr_eq_crsCommitHybridAt`: exact
  per-session bridge showing that each session `j : Fin m` of `jucCRSHybridAt` executes the exact
  single-session transition of `crsCommitHybridAt`.

## References

* [R. Canetti, T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003], CRYPTO 2003,
  LNCS 2729: multi-session extensions and universal composition with joint state.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]: CRS model
  ($\mathcal{F}_{\mathrm{crs}}$) and Section 2.2, Figure 2 ($\mathcal{F}_{\mathrm{com}}$, p. 10 in
  Cryptology ePrint Archive, Report 2001/055).
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and hybrid models.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023]:
  Section 10.5 (Attack Game 10.6, DDH context for the dual-mode commitment).
-/

public section

namespace Cslib.Crypto.Protocols.UC.JointStateCRS

open Cslib.Crypto Cslib.Crypto.Protocols.UC

/-! ### Multi-session state and session-tagged port types -/

/-- Per-session local state of `jucCRSHybridAt`: committer `0`'s phase and receiver `1`'s phase in
one commitment session. -/
structure JucCRSSlot : Type where
  /-- Committer `0`'s local commitment phase in this session. -/
  committer : CommitterState CRSCommitMsg CRSOpenMsg := .idle
  /-- Receiver `1`'s local phase in this session (preserves `.committed c` on invalid opens). -/
  receiver : CRSReceiverState := .waiting
  deriving DecidableEq, Repr

/-- Convert a `JucCRSSlot` to the pair state used by single-session `crsCommitHybridAt`. -/
@[expose] def JucCRSSlot.toPair (slot : JucCRSSlot) :
    CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState :=
  (slot.committer, slot.receiver)

/-- Build a `JucCRSSlot` from the pair state used by single-session `crsCommitHybridAt`. -/
@[expose] def JucCRSSlot.ofPair (p : CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState) :
    JucCRSSlot :=
  ⟨p.1, p.2⟩

/-- Multi-session local state across `m` commitment sessions `j : Fin m` sharing one `fcrs`. -/
abbrev JucCRSState (m : ℕ) : Type := Fin m → JucCRSSlot

/-- Initial multi-session state with every session `j : Fin m` in `(.idle, .waiting)`. -/
@[expose] def JucCRSState.empty (m : ℕ) : JucCRSState m := fun _ => {}

/-- Session-tagged authenticated `0 → 1` commitment-channel query for `m` sessions sharing one
`fcrs`. -/
structure JucCRSNetQ (m : ℕ) : Type where
  /-- Target commitment session `ssid : Fin m`. -/
  ssid : Fin m
  /-- Per-session channel action (`readCommit`, `readOpen`, `deliverCommit c`, `deliverOpen o`). -/
  query : CRSCommitNetQ
  deriving DecidableEq, Repr

/-- Full network queries of `jucCRSProtocol F d m`: session-tagged commitment channel plus the
single shared routed `fcrs` port. -/
abbrev JucCRSFullNetQ (m : ℕ) : Type := JucCRSNetQ m ⊕ RoutedNetQ 2 Unit Unit

/-- Routed network queries of `jucCRSProtocol F d m` behind static-corruption routing. -/
abbrev JucCRSRoutedQ (m : ℕ) : Type :=
  RoutedNetQ 2 (SubSessionInput (Fin m) CommitmentInput) (JucCRSFullNetQ m)

/-- Routed network replies of `jucCRSProtocol F d m` behind static-corruption routing (reusing
`CRSCommitFullNetR`). -/
abbrev JucCRSRoutedR : Type := RoutedNetR CommitmentOutput CRSCommitFullNetR

/-- Environment oracle specification for `jucCRSProtocol F d m` with the dummy adversary. -/
abbrev JucCRSExecSpec (m : ℕ) :=
  execSpec 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
    (JucCRSRoutedQ m) JucCRSRoutedR

/-! ### Pure per-session slot transitions -/

/-- Receiver `1`'s party-port reply on input `inp` in a single session slot. -/
@[expose] def JucCRSSlot.receiverReply (inp : CommitmentInput) (slot : JucCRSSlot) :
    Option CommitmentOutput :=
  match inp, slot.receiver with
  | .query, .committed _ => some .receipt
  | .query, .opened b => some (.opened b)
  | _, _ => none

/-- Unclamped `readCommit` reply for one session slot (used by `jucCRSHybridAt`). -/
@[expose] def JucCRSSlot.readCommitMsg (slot : JucCRSSlot) : CRSCommitNetR :=
  match slot.committer with
  | .idle => .commitMsg none
  | .committed c _ | .opened c _ => .commitMsg (some c)

/-- Clamped `readCommit` reply for one session slot (used by `jucFixedCRSMachineWith`). -/
@[expose] def JucCRSSlot.readCommitMsgClamped (B : ℕ) (slot : JucCRSSlot) : CRSCommitNetR :=
  match slot.committer with
  | .idle => .commitMsg none
  | .committed c _ | .opened c _ =>
    .commitMsg (some { c₁ := clampWord B c.c₁, c₂ := clampWord B c.c₂ })

/-- Unclamped `readOpen` reply for one session slot (used by `jucCRSHybridAt`). -/
@[expose] def JucCRSSlot.readOpenMsg (slot : JucCRSSlot) : CRSCommitNetR :=
  match slot.committer with
  | .opened _ o => .openMsg (some o)
  | _ => .openMsg none

/-- Modulo-reduced `readOpen` reply for one session slot (used by `jucFixedCRSMachineWith`). -/
@[expose] def JucCRSSlot.readOpenMsgClamped (q : ℕ) (slot : JucCRSSlot) : CRSCommitNetR :=
  match slot.committer with
  | .opened _ o => .openMsg (some { bit := o.bit, rand := o.rand % q })
  | _ => .openMsg none

/-- Pure per-session `deliverCommit c` transition. When `0 ∉ C`, requires `c` to match honest
committer `0`'s recorded commitment in this selected session slot. -/
@[expose] def JucCRSSlot.deliverCommitStep (C : Finset (Fin 2)) (c : CRSCommitMsg)
    (slot : JucCRSSlot) : JucCRSSlot :=
  if (1 : Fin 2) ∈ C then slot
  else match slot.receiver with
  | .waiting =>
    if (0 : Fin 2) ∈ C then { slot with receiver := .committed c }
    else match slot.committer with
    | .committed c' _ | .opened c' _ =>
      if c = c' then { slot with receiver := .committed c } else slot
    | .idle => slot
  | _ => slot

/-- Whether `deliverOpen o` is permitted by the `0 → 1` channel guard in this slot: always
permitted when `0 ∈ C`, and permitted when `0 ∉ C` iff `o` matches honest committer `0`'s
recorded opening in this selected session slot. -/
@[expose] def JucCRSSlot.allowDeliverOpen (C : Finset (Fin 2)) (o : CRSOpenMsg)
    (slot : JucCRSSlot) : Bool :=
  decide ((0 : Fin 2) ∈ C) ||
    match slot.committer with
    | .opened _ o' => decide (o = o')
    | _ => false

/-- Pure per-session opening verification under a fetched CRS triple `crs`. Invalid openings keep
`.committed c` unchanged (receipt irreversibility). -/
@[expose] def JucCRSSlot.verifyOpenStep (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (crs : CRSTriple) (o : CRSOpenMsg) (slot : JucCRSSlot) : JucCRSSlot :=
  match slot.receiver with
  | .committed c =>
    if dualModeVerify F desc crs c o then { slot with receiver := .opened o.bit } else slot
  | _ => slot

/-- Delivering a commitment to receiver `1` never alters committer `0`'s phase in that slot. -/
theorem JucCRSSlot.deliverCommitStep_committer (C : Finset (Fin 2)) (c : CRSCommitMsg)
    (slot : JucCRSSlot) :
    (slot.deliverCommitStep C c).committer = slot.committer := by
  rcases slot with ⟨sc, sr⟩
  dsimp only [JucCRSSlot.deliverCommitStep]
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp only [h1, ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    cases sr with
    | committed _ | opened _ => rfl
    | waiting =>
      dsimp only
      by_cases h0 : (0 : Fin 2) ∈ C
      · simp only [h0, ↓reduceIte]
      · simp only [h0, ↓reduceIte]
        cases sc with
        | idle => rfl
        | committed c' _ | opened c' _ => dsimp only; split_ifs <;> rfl

/-- Verifying a delivered opening never alters committer `0`'s phase in that slot. -/
theorem JucCRSSlot.verifyOpenStep_committer (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (crs : CRSTriple) (o : CRSOpenMsg) (slot : JucCRSSlot) :
    (slot.verifyOpenStep F desc crs o).committer = slot.committer := by
  rcases slot with ⟨sc, sr⟩
  dsimp only [JucCRSSlot.verifyOpenStep]
  cases sr with
  | waiting | opened _ => rfl
  | committed c => dsimp only; split_ifs <;> rfl

/-! ### Joint-state hybrid protocol `jucCRSHybrid` and composed protocol `jucCRSProtocol` -/

/-- `m`-session joint-state Dual-Mode DDH commitment hybrid protocol at fixed group description
`desc`, sharing a single `fcrs` subroutine across all `m` sessions `j : Fin m` (single committer
`0`, single receiver `1`, single static corruption set `C`). -/
@[expose] noncomputable def jucCRSHybridAt (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (m κ : ℕ) (C : Finset (Fin 2)) :
    Machine (partySpec 2 Unit CRSTriple)
      (protocolSpec 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
        (JucCRSNetQ m) CRSCommitNetR) where
  State := JucCRSState m
  init := pure (JucCRSState.empty m)
  handle
    | .inl (i, req) => fun st =>
      if i ∈ C then pure (none, st)
      else if i = 0 then
        let slot := st req.ssid
        match req.input, slot.committer with
        | .commit b, .idle => do
          let crs? ← ProbOracleComp.query (spec := partySpec 2 Unit CRSTriple) (0, ())
          match crs? with
          | some crs =>
            let r ← ProbOracleComp.sample (F.sampleExp κ desc)
            let r' := r % F.order desc
            let c := dualModeCommit F desc (clampCRS (elemLenBound F desc) crs) b r'
            return (none, Function.update st req.ssid
              { slot with committer := .committed c { bit := b, rand := r' } })
          | none => return (none, st)
        | .openCom, .committed c o =>
          pure (none, Function.update st req.ssid { slot with committer := .opened c o })
        | _, _ => pure (none, st)
      else
        pure ((st req.ssid).receiverReply req.input, st)
    | .inr ⟨j, .readCommit⟩ => fun st => pure ((st j).readCommitMsg, st)
    | .inr ⟨j, .readOpen⟩ => fun st => pure ((st j).readOpenMsg, st)
    | .inr ⟨j, .deliverCommit c⟩ => fun st =>
      pure (.ack, Function.update st j ((st j).deliverCommitStep C c))
    | .inr ⟨j, .deliverOpen o⟩ => fun st =>
      let slot := st j
      if (1 : Fin 2) ∈ C then pure (.ack, st)
      else match slot.receiver with
      | .committed _ =>
        if slot.allowDeliverOpen C o then do
          let crs? ← ProbOracleComp.query (spec := partySpec 2 Unit CRSTriple) (1, ())
          match crs? with
          | some crs =>
            let crs' := clampCRS (elemLenBound F desc) crs
            pure (.ack, Function.update st j (slot.verifyOpenStep F desc crs' o))
          | none => pure (.ack, st)
        else pure (.ack, st)
      | _ => pure (.ack, st)

/-- The `m`-session joint-state Dual-Mode DDH commitment hybrid protocol over parameter family
`d : ℕ → F.Desc`, calling one shared `fcrs` subroutine across all `m` sessions. -/
@[expose] noncomputable def jucCRSHybrid (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (m : ℕ) :
    HybridProtocol 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
      (JucCRSNetQ m) CRSCommitNetR Unit CRSTriple :=
  fun κ C => jucCRSHybridAt F (d κ) m κ C

/-- The full single-`fcrs`-hybrid joint-state multi-session commitment protocol:
`compose (jucCRSHybrid F d m) (fcrs 2 (crsSample F d)).toProtocol`. All `m` commitment sessions
share one CRS triple sampled once by `fcrs`, with one committer `0`, one receiver `1`, and one
static corruption set `C` across all sessions (establishing scope only; no shared-CRS security or
UC emulation statement is proved here, tracked in #8377 and #5293). -/
@[expose] noncomputable def jucCRSProtocol (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (m : ℕ) :
    Protocol 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
      (JucCRSFullNetQ m) CRSCommitFullNetR :=
  compose (jucCRSHybrid F d m) (fcrs 2 (crsSample F d)).toProtocol

/-! ### Fixed-CRS multi-session execution machine -/

/-- Parameterized fixed-CRS multi-session execution machine holding one shared word triple
`crs : CRSTriple` across all `m` sessions and arbitrary per-commitment exponent sampler `sampleR`.

Every activation clamps `crs` with `clampCRS (elemLenBound F desc)` and clamps commitment/opening
replies via `readCommitMsgClamped` / `readOpenMsgClamped`, mirroring `fixedCRSMachineWith` in
`CslibFrontier/Crypto/Protocols/UC/Constructions/CRSCommitment/Core.lean` (#8377). Averaged over
`crs ← crsSample F d κ` with `sampleR := F.sampleExp κ (d κ)`, its run distribution matches
`corruptRouter C (jucCRSProtocol F d m κ C)` (`eval_exec_jucCRSProtocol_eq_fixedCRS`). -/
@[expose] noncomputable def jucFixedCRSMachineWith (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (m : ℕ) (crs : CRSTriple) (C : Finset (Fin 2)) (sampleR : ProbComp ℕ) :
    Machine OracleSpec.empty (JucCRSExecSpec m) where
  State := JucCRSState m
  init := pure (JucCRSState.empty m)
  handle q st :=
    let B := elemLenBound F desc
    let qOrd := F.order desc
    let crs' := clampCRS B crs
    match q with
    | .inl (i, req) =>
      if i ∈ C then pure (none, st)
      else if i = 0 then
        let slot := st req.ssid
        match req.input, slot.committer with
        | .commit b, .idle => do
          let r ← ProbOracleComp.sample sampleR
          let r' := r % qOrd
          let c := dualModeCommit F desc crs' b r'
          return (none, Function.update st req.ssid
            { slot with committer := .committed c { bit := b, rand := r' } })
        | .openCom, .committed c o =>
          pure (none, Function.update st req.ssid { slot with committer := .opened c o })
        | _, _ => pure (none, st)
      else
        pure ((st req.ssid).receiverReply req.input, st)
    | .inr (.inl _) => pure (.inl none, st)
    | .inr (.inr (.inl ⟨j, .readCommit⟩)) =>
      pure (.inr (.inl ((st j).readCommitMsgClamped B)), st)
    | .inr (.inr (.inl ⟨j, .readOpen⟩)) =>
      pure (.inr (.inl ((st j).readOpenMsgClamped qOrd)), st)
    | .inr (.inr (.inl ⟨j, .deliverCommit c⟩)) =>
      pure (.inr (.inl .ack), Function.update st j ((st j).deliverCommitStep C c))
    | .inr (.inr (.inl ⟨j, .deliverOpen o⟩)) =>
      let slot := st j
      if (1 : Fin 2) ∈ C then pure (.inr (.inl .ack), st)
      else match slot.receiver with
      | .committed _ =>
        if slot.allowDeliverOpen C o then
          pure (.inr (.inl .ack), Function.update st j (slot.verifyOpenStep F desc crs' o))
        else pure (.inr (.inl .ack), st)
      | _ => pure (.inr (.inl .ack), st)
    | .inr (.inr (.inr (.inl (i, ())))) =>
      if i ∈ C then pure (.inr (.inr (.inl (some crs'))), st)
      else pure (.inr (.inr (.inl none)), st)
    | .inr (.inr (.inr (.inr ()))) => pure (.inr (.inr (.inr crs')), st)

/-- Fixed-CRS multi-session execution machine at security parameter `κ` with exponent sampler
`F.sampleExp κ desc`. -/
@[expose] noncomputable def jucFixedCRSMachine (F : PrimeOrderGroupFamily) (desc : F.Desc) (m : ℕ)
    (crs : CRSTriple) (κ : ℕ) (C : Finset (Fin 2)) :
    Machine OracleSpec.empty (JucCRSExecSpec m) :=
  jucFixedCRSMachineWith F desc m crs C (F.sampleExp κ desc)

/-! ### Per-session bridge to single-session `crsCommitHybridAt` -/

private theorem update_slot_of_eq {m : ℕ} (st : JucCRSState m) (j : Fin m)
    {sc : CommitterState CRSCommitMsg CRSOpenMsg} {sr : CRSReceiverState}
    (hc : (st j).committer = sc) (hr : (st j).receiver = sr) :
    Function.update st j ⟨sc, sr⟩ = st := by
  rw [← hc, ← hr]
  exact Function.update_eq_self j st

/-- Exact per-session party-input bridge: on `.inl (i, ⟨j, inp⟩)`, `jucCRSHybridAt` executes the
exact single-session transition of `crsCommitHybridAt` on slot `st j` and updates only slot `j`. -/
theorem jucCRSHybridAt_handle_inl_eq_crsCommitHybridAt (F : PrimeOrderGroupFamily) (desc : F.Desc)
    {m : ℕ} (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (j : Fin m) (inp : CommitmentInput)
    (st : JucCRSState m) :
    ((jucCRSHybridAt F desc m κ C).handle (.inl (i, ⟨j, inp⟩))).run st =
      (fun p => (p.1, Function.update st j (JucCRSSlot.ofPair p.2))) <$>
        ((crsCommitHybridAt F desc κ C).handle (.inl (i, inp))).run (st j).toPair := by
  dsimp only [jucCRSHybridAt, crsCommitHybridAt, JucCRSSlot.toPair, StateT.run]
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte, map_pure, JucCRSSlot.ofPair, Function.update_eq_self]
  · simp only [hi, ↓reduceIte]
    by_cases hi0 : i = 0
    · simp only [hi0, ↓reduceIte]
      cases inp with
      | commit b =>
        cases hcomm : (st j).committer with
        | idle =>
          dsimp only
          rw [map_eq_pure_bind, bind_assoc]
          refine congrArg _ (funext fun crs? => ?_)
          cases crs? with
          | none =>
            simp only [pure_bind, JucCRSSlot.ofPair, update_slot_of_eq st j hcomm rfl]
          | some crs =>
            dsimp only
            rw [bind_assoc]
            refine congrArg _ (funext fun r => ?_)
            simp only [pure_bind, JucCRSSlot.ofPair]
        | committed _ _ | opened _ _ =>
          simp only [map_pure, JucCRSSlot.ofPair, update_slot_of_eq st j hcomm rfl]
      | openCom =>
        cases hcomm : (st j).committer with
        | idle | opened _ _ =>
          simp only [map_pure, JucCRSSlot.ofPair, update_slot_of_eq st j hcomm rfl]
        | committed c o => simp only [map_pure, JucCRSSlot.ofPair]
      | query =>
        simp only [map_pure, JucCRSSlot.ofPair, Function.update_eq_self]
    · simp only [hi0, ↓reduceIte]
      cases inp with
      | commit _ | openCom =>
        simp only [JucCRSSlot.receiverReply, map_pure, JucCRSSlot.ofPair, Function.update_eq_self]
      | query =>
        dsimp only [JucCRSSlot.receiverReply]
        cases hrec : (st j).receiver <;>
          simp only [map_pure, JucCRSSlot.ofPair, update_slot_of_eq st j rfl hrec]

private theorem jucCRSHybridAt_deliverOpen_query_eq (F : PrimeOrderGroupFamily) (desc : F.Desc)
    {m : ℕ} (j : Fin m) (o : CRSOpenMsg) (st : JucCRSState m) (c : CRSCommitMsg)
    (hrec : (st j).receiver = CRSReceiverState.committed c) :
    (do
      let crs? ← ProbOracleComp.query (spec := partySpec 2 Unit CRSTriple) (1, ())
      match crs? with
      | some crs =>
        pure ((PlainNetR.ack : CRSCommitNetR), Function.update st j
          ((st j).verifyOpenStep F desc (clampCRS (elemLenBound F desc) crs) o))
      | none => pure ((PlainNetR.ack : CRSCommitNetR), st)) =
    (fun p => (p.1, Function.update st j (JucCRSSlot.ofPair p.2))) <$>
      (do
        let crs? ← ProbOracleComp.query (spec := partySpec 2 Unit CRSTriple) (1, ())
        match crs? with
        | some crs =>
          if dualModeVerify F desc (clampCRS (elemLenBound F desc) crs) c o then
            pure ((PlainNetR.ack : CRSCommitNetR),
              ((st j).committer, CRSReceiverState.opened o.bit))
          else
            pure ((PlainNetR.ack : CRSCommitNetR),
              ((st j).committer, CRSReceiverState.committed c))
        | none =>
          pure ((PlainNetR.ack : CRSCommitNetR),
            ((st j).committer, CRSReceiverState.committed c))) := by
  rw [map_eq_pure_bind, bind_assoc]
  refine congrArg _ (funext fun crs? => ?_)
  cases crs? with
  | none => simp only [pure_bind, JucCRSSlot.ofPair, update_slot_of_eq st j rfl hrec]
  | some crs =>
    dsimp only [JucCRSSlot.verifyOpenStep]
    rw [hrec]
    dsimp only
    by_cases hv : dualModeVerify F desc (clampCRS (elemLenBound F desc) crs) c o = true
    · simp only [hv, ↓reduceIte, pure_bind, JucCRSSlot.ofPair]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte, pure_bind, JucCRSSlot.ofPair,
        update_slot_of_eq st j rfl hrec, Function.update_eq_self]

private theorem jucCRSHybridAt_handle_deliverOpen_eq (F : PrimeOrderGroupFamily) (desc : F.Desc)
    {m : ℕ} (κ : ℕ) (C : Finset (Fin 2)) (j : Fin m) (o : CRSOpenMsg) (st : JucCRSState m) :
    ((jucCRSHybridAt F desc m κ C).handle (.inr ⟨j, .deliverOpen o⟩)).run st =
      (fun p => (p.1, Function.update st j (JucCRSSlot.ofPair p.2))) <$>
        ((crsCommitHybridAt F desc κ C).handle (.inr (.deliverOpen o))).run (st j).toPair := by
  dsimp only [jucCRSHybridAt, crsCommitHybridAt, JucCRSSlot.toPair, StateT.run]
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp only [h1, ↓reduceIte, map_pure, JucCRSSlot.ofPair, Function.update_eq_self]
  · simp only [h1, ↓reduceIte]
    cases hrec : (st j).receiver with
    | waiting | opened _ =>
      simp only [map_pure, JucCRSSlot.ofPair, update_slot_of_eq st j rfl hrec]
    | committed c =>
      have hstep := jucCRSHybridAt_deliverOpen_query_eq F desc j o st c hrec
      by_cases h0 : (0 : Fin 2) ∈ C
      · have hL : (st j).allowDeliverOpen C o = true := by
          simp only [JucCRSSlot.allowDeliverOpen, h0, decide_true, Bool.true_or]
        simp only [hL, h0, decide_true, Bool.true_or, ↓reduceIte]
        exact hstep
      · obtain ⟨sc, hcomm⟩ : ∃ sc, (st j).committer = sc := ⟨_, rfl⟩
        cases sc with
        | idle | committed _ _ =>
          have hL : (st j).allowDeliverOpen C o = false := by
            simp only [JucCRSSlot.allowDeliverOpen, h0, decide_false, hcomm, Bool.or_self]
          simp only [hL, h0, decide_false, hcomm, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
            map_pure, JucCRSSlot.ofPair, update_slot_of_eq st j hcomm hrec]
        | opened c0 o0 =>
          by_cases hoo : o = o0
          · subst hoo
            have hL : (st j).allowDeliverOpen C o = true := by
              simp only [JucCRSSlot.allowDeliverOpen, hcomm, decide_true, Bool.or_true]
            simp only [hL, hcomm, decide_true, Bool.or_true, ↓reduceIte]
            rw [← hcomm]
            exact hstep
          · have hL : (st j).allowDeliverOpen C o = false := by
              simp only [JucCRSSlot.allowDeliverOpen, h0, decide_false, hcomm, hoo, Bool.or_self]
            simp only [hL, h0, decide_false, hcomm, hoo, Bool.false_or, Bool.false_eq_true,
              ↓reduceIte, map_pure, JucCRSSlot.ofPair, update_slot_of_eq st j hcomm hrec]

/-- Exact per-session channel-query bridge: on `.inr ⟨j, cq⟩`, `jucCRSHybridAt` executes the exact
single-session transition of `crsCommitHybridAt` on slot `st j` and updates only slot `j`. -/
theorem jucCRSHybridAt_handle_inr_eq_crsCommitHybridAt (F : PrimeOrderGroupFamily) (desc : F.Desc)
    {m : ℕ} (κ : ℕ) (C : Finset (Fin 2)) (j : Fin m) (cq : CRSCommitNetQ) (st : JucCRSState m) :
    ((jucCRSHybridAt F desc m κ C).handle (.inr ⟨j, cq⟩)).run st =
      (fun p => (p.1, Function.update st j (JucCRSSlot.ofPair p.2))) <$>
        ((crsCommitHybridAt F desc κ C).handle (.inr cq)).run (st j).toPair := by
  cases cq with
  | readCommit =>
    dsimp only [jucCRSHybridAt, crsCommitHybridAt, JucCRSSlot.toPair, JucCRSSlot.readCommitMsg,
      StateT.run]
    cases hcomm : (st j).committer <;>
      simp only [map_pure, JucCRSSlot.ofPair, update_slot_of_eq st j hcomm rfl]
  | readOpen =>
    dsimp only [jucCRSHybridAt, crsCommitHybridAt, JucCRSSlot.toPair, JucCRSSlot.readOpenMsg,
      StateT.run]
    cases hcomm : (st j).committer <;>
      simp only [map_pure, JucCRSSlot.ofPair, update_slot_of_eq st j hcomm rfl]
  | deliverCommit c =>
    dsimp only [jucCRSHybridAt, crsCommitHybridAt, JucCRSSlot.toPair, JucCRSSlot.deliverCommitStep,
      StateT.run]
    by_cases h1 : (1 : Fin 2) ∈ C
    · simp only [h1, ↓reduceIte, map_pure, JucCRSSlot.ofPair]
    · simp only [h1, ↓reduceIte]
      cases hrec : (st j).receiver with
      | committed _ | opened _ =>
        simp only [map_pure, JucCRSSlot.ofPair, update_slot_of_eq st j rfl hrec]
        rw [Function.update_eq_self]
      | waiting =>
        by_cases h0 : (0 : Fin 2) ∈ C
        · simp only [h0, ↓reduceIte, map_pure, JucCRSSlot.ofPair]
        · simp only [h0, ↓reduceIte]
          cases hcomm : (st j).committer with
          | idle =>
            simp only [map_pure, JucCRSSlot.ofPair, update_slot_of_eq st j hcomm hrec]
            rw [Function.update_eq_self]
          | committed c' _ | opened c' _ =>
            by_cases hcc : c = c'
            · simp only [hcc, ↓reduceIte, map_pure, JucCRSSlot.ofPair, ← hcomm]
            · simp only [hcc, ↓reduceIte, map_pure, JucCRSSlot.ofPair,
                update_slot_of_eq st j hcomm hrec, Function.update_eq_self]
  | deliverOpen o => exact jucCRSHybridAt_handle_deliverOpen_eq F desc κ C j o st

end Cslib.Crypto.Protocols.UC.JointStateCRS
