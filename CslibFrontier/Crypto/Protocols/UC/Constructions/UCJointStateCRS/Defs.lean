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
  CRS reuse is safe under uniform corruption, and bidirectional or multi-committer session
  configurations are outside this development and outside `fcom.multiSession (Fin m)`.
* **Relationship to single-session `CRSCommitment`:** `JucCRSSlot` factors one session's committer
  and receiver state as a named structure (leaving `CRSCommitment`'s pair-typed state and word
  codecs untouched); each per-session arm of `jucCRSHybridAt` and `jucFixedCRSMachineWith`
  delegates directly via `JucCRSSlot.toPair` and `JucCRSSlot.ofPair` to single-session
  `crsCommitHybridAt` and `fixedCRSMachineWith`, updating only the target slot `j : Fin m`.
* **Approximate exponent sampling, receipt irreversibility, and clamping:** Exponents are drawn via
  `PrimeOrderGroupFamily.sampleExp`; `CRSReceiverState` preserves `.committed c` on invalid
  openings so `some .receipt` is never retracted; and `jucFixedCRSMachineWith` delegates clamping
  of CRS and commitment/opening replies to `fixedCRSMachineWith` (#8377, #5293).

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

/-- `JucCRSSlot.ofPair` is a left inverse to `JucCRSSlot.toPair`. -/
@[simp] theorem JucCRSSlot.ofPair_toPair (sl : JucCRSSlot) : JucCRSSlot.ofPair sl.toPair = sl := by
  cases sl; rfl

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

/-- Query type of `(fcom.multiSession (Fin m)).toProtocol` behind static-corruption routing. -/
abbrev JucIdealNetQ (m : ℕ) : Type :=
  RoutedNetQ 2 (SubSessionInput (Fin m) CommitmentInput)
    (SubSessionBackdoor (Fin m) CommitmentBackdoor)

/-- Reply type of `(fcom.multiSession (Fin m)).toProtocol` behind static-corruption routing. -/
abbrev JucIdealNetR : Type := RoutedNetR CommitmentOutput (Option CommitmentOutput)

/-- Environment oracle specification for `jucCRSProtocol F d m` with the dummy adversary. -/
abbrev JucCRSExecSpec (m : ℕ) :=
  execSpec 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
    (JucCRSRoutedQ m) JucCRSRoutedR

/-! ### Joint-state hybrid protocol `jucCRSHybrid` and composed protocol `jucCRSProtocol` -/

/-- `m`-session joint-state Dual-Mode DDH commitment hybrid protocol at fixed group description
`desc`, sharing a single `fcrs` subroutine across all `m` sessions `j : Fin m` (single committer
`0`, single receiver `1`, single static corruption set `C`). Each session arm delegates directly to
`crsCommitHybridAt` on `(st j).toPair` and updates only slot `j`. -/
@[expose] noncomputable def jucCRSHybridAt (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (m κ : ℕ) (C : Finset (Fin 2)) :
    Machine (partySpec 2 Unit CRSTriple)
      (protocolSpec 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
        (JucCRSNetQ m) CRSCommitNetR) where
  State := JucCRSState m
  init := pure (JucCRSState.empty m)
  handle
    | .inl (i, req) => fun st =>
      (fun p => (p.1, Function.update st req.ssid (JucCRSSlot.ofPair p.2))) <$>
        ((crsCommitHybridAt F desc κ C).handle (.inl (i, req.input))).run (st req.ssid).toPair
    | .inr ⟨j, cq⟩ => fun st =>
      (fun p => (p.1, Function.update st j (JucCRSSlot.ofPair p.2))) <$>
        ((crsCommitHybridAt F desc κ C).handle (.inr cq)).run (st j).toPair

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
`crs : CRSTriple` across all `m` sessions and an arbitrary per-commitment exponent sampler
`sampleR`.

Every per-session party or commitment-channel arm delegates directly to `fixedCRSMachineWith`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/CRSCommitment/Core.lean`) on `(st j).toPair`
and updates only slot `j`, while shared-CRS queries are answered directly with
`clampCRS (F.elemLenBound desc) crs`. The `sampleR` parameter generality is retained for the
hiding hybrid in #8377 (where `sampleR` is replaced by an ideal/uniform exponent sampler);
averaged over `crs ← crsSample F d κ` with `sampleR := F.sampleExp κ (d κ)`, its run
distribution matches `corruptRouter C (jucCRSProtocol F d m κ C)`
(`eval_exec_jucCRSProtocol_eq_fixedCRS`). -/
@[expose] noncomputable def jucFixedCRSMachineWith (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (m : ℕ) (crs : CRSTriple) (C : Finset (Fin 2)) (sampleR : ProbComp ℕ) :
    Machine OracleSpec.empty (JucCRSExecSpec m) where
  State := JucCRSState m
  init := pure (JucCRSState.empty m)
  handle
    | .inl (i, req) => fun st =>
      (fun p => (p.1, Function.update st req.ssid (JucCRSSlot.ofPair p.2))) <$>
        ((fixedCRSMachineWith F desc crs C sampleR).handle (.inl (i, req.input))).run
          (st req.ssid).toPair
    | .inr (.inl _) => fun st => pure (.inl none, st)
    | .inr (.inr (.inl ⟨j, cq⟩)) => fun st =>
      (fun p => (p.1, Function.update st j (JucCRSSlot.ofPair p.2))) <$>
        ((fixedCRSMachineWith F desc crs C sampleR).handle (.inr (.inr (.inl cq)))).run
          (st j).toPair
    | .inr (.inr (.inr (.inl (i, ())))) => fun st =>
      let crs' := clampCRS (F.elemLenBound desc) crs
      if i ∈ C then pure (.inr (.inr (.inl (some crs'))), st)
      else pure (.inr (.inr (.inl none)), st)
    | .inr (.inr (.inr (.inr ()))) => fun st =>
      pure (.inr (.inr (.inr (clampCRS (F.elemLenBound desc) crs))), st)

/-- Fixed-CRS multi-session execution machine at security parameter `κ` with exponent sampler
`F.sampleExp κ desc`. -/
@[expose] noncomputable def jucFixedCRSMachine (F : PrimeOrderGroupFamily) (desc : F.Desc) (m : ℕ)
    (crs : CRSTriple) (κ : ℕ) (C : Finset (Fin 2)) :
    Machine OracleSpec.empty (JucCRSExecSpec m) :=
  jucFixedCRSMachineWith F desc m crs C (F.sampleExp κ desc)

end Cslib.Crypto.Protocols.UC.JointStateCRS
