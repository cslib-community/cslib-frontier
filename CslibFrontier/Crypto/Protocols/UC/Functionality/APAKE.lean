/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.PAKE
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Tactic.SuppCases

/-!
# Ideal UC Augmented Password-Authenticated Key Exchange Functionality

This module defines the two-party ideal augmented (asymmetric) password-authenticated key exchange
(aPAKE) functionality `fapake` with explicit key-confirmation / abort semantics in
`cslib-frontier`'s call-bounded, pull-based, static-corruption UC port model
(`CslibFrontier/Crypto/Protocols/UC/Execution.lean`). Party `0 : Fin 2` is the server (holding
per-user password files via `storePwdFile`) and party `1 : Fin 2` is the client (holding the raw
password on `clientSession`).

This is an original library construction adapting the UC aPAKE idealizations of Gentry, MacKenzie,
and Ramzan (EUROCRYPT 2006, locator not verified), Jarecki, Krawczyk, and Xu (EUROCRYPT 2018,
locator not verified), and Liu, Luo, and Hesse (2024, locator not verified), together with the
explicit key-confirmation / abort semantics of `OQUAKE+` and `CPaceOQUAKE+` (`#18075`), to this
library's pull-based port model; it is not a literal transcription of a published box. Key
departures from textbook push-based UC boxes:

* *Pull-based polling (`poll`, `readFile`, `readSession`).* Parties submit inputs synchronously and
  poll `poll sid` for `APAKEOutput.key k` or `APAKEOutput.abort`; the adversary queries
  `readFile uid` and `readSession sid p` without learning passwords or keys.
* *Per-user compromise (`stealPwdFile`, `offlineTestPwd`, `impersonate`).* Each `uid` has a
  write-once file starting `compromised := false`. Until `stealPwdFile uid`, `offlineTestPwd uid`
  and `impersonate _ uid` fail, and stealing `uid₁` never affects `uid₂ ≠ uid₁`. Once compromised,
  `offlineTestPwd` tests guesses against `uid`'s file and `impersonate sid uid` models
  server-to-client impersonation against a `fresh` client session `(1, sid)` for `uid`.
* *Explicit key confirmation / abort & static corruption.* `newKey` outputs `APAKEOutput.abort` on
  `interrupted` or unmatched/mismatched `fresh` sessions. Static corruption is latched at `init`;
  call budgets count oracle/coin calls only, not local Turing-machine runtime.

## Functionality box (textbook style)

```text
+---------------------------------------------------------------------------------------------+
| fapake (sampleKey : N -> ProbComp Key)  [Server 0, Client 1 : Fin 2]                        |
| Init(kappa, C): latch C; files := []; sessions := [].                                       |
| Server 0: storePwdFile uid pw (write-once, uncompromised); serverSession sid uid; poll sid. |
| Client 1: clientSession sid uid pw (write-once); poll sid.                                  |
| Backdoor: readFile / readSession (metadata); stealPwdFile uid (marks uid only);             |
|   offlineTestPwd uid pwG (iff uid compromised); testPwd sid p pwG (<=1 online guess/fresh); |
|   impersonate sid uid (iff uid compromised & client (1,sid) fresh for uid);                 |
|   newKey sid p chosen? (write-once; compromised->chosen/abort; interrupted->abort;          |
|     fresh+honest matching fresh partner->reuse or sample; fresh else->abort).               |
+---------------------------------------------------------------------------------------------+
```
*The Lean definitions below are authoritative; the box above is a reading aid.*

## Scope

Provides `fapake`, call budgets, pre-compromise rejection, single-online-guess conservation, honest
registered key agreement, mismatch abort, and cross-user compromise isolation. **UC realization of
`fapake` by `OQUAKE+` and `CPaceOQUAKE+` is not proved here** (`#18075`).

## Main definitions

`APAKEUserId`, `APAKEFileRecord`, `APAKEOutput`, `APAKESessionRecord`, `APAKESessionView`,
`APAKEInput`, `APAKEBackQ`, `APAKEBackR`, `APAKEState`, `APAKEProg`, `fapakeOnInput`,
`fapakeOnBackdoor`, `fapake`, `APAKEState.IsUncompromised`, `APAKEBackQ.isStealFor`, `noStealQuery`
(all in `Cslib.Crypto.Protocols.UC.APAKE`).

## Main results

* `fapake_isBounded`, `fapake_polyBounded`: constant-polynomial call budgets.
* `fapake_offlineTestPwd_requires_compromise`, `fapake_compromise_isolation`: pre-compromise
  rejection and per-user isolation of `offlineTestPwd` and `impersonate`.
* `fapake_single_online_testPwd_per_session`: single online `testPwd` attempt per `(p, sid)`.
* `fapake_honest_registered_key_agreement`, `fapake_honest_mismatch_aborts`: honest registered key
  agreement and wrong-password explicit abort.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC ideal functionalities.
* Background context (locator not verified): C. Gentry, P. MacKenzie, and Z. Ramzan
  (EUROCRYPT 2006); S. Jarecki, H. Krawczyk, and J. Xu (`OPAQUE`, EUROCRYPT 2018);
  J. Liu, C. Luo, and J. Hesse (2024).
-/

public section

namespace Cslib.Crypto.Protocols.UC.APAKE

open Polynomial Probability
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.PAKE

/-- Client user / account identifier in `fapake`. -/
structure APAKEUserId : Type where
  /-- Raw user identifier bitstring. -/
  raw : List Bool
  deriving DecidableEq, Repr

/-- Server-side registered password file for `uid` in `fapake` (`compromised` starts `false`). -/
structure APAKEFileRecord : Type where
  /-- Registered password associated with the account. -/
  password : List Bool
  /-- Whether `stealPwdFile uid` has compromised this file. -/
  compromised : Bool := false
  deriving DecidableEq, Repr

/-- Party outputs of `fapake`, capturing explicit key-confirmation / abort semantics. -/
inductive APAKEOutput (Key : Type) : Type
  /-- Confirmed session key output. -/
  | key (k : Key)
  /-- Explicit authentication failure / key-confirmation abort. -/
  | abort
  deriving DecidableEq, Repr

/-- Per-`(party, sid)` record (`password := none` on server `0`, `some pw` on client `1`). -/
structure APAKESessionRecord (Key : Type) : Type where
  /-- Target user identifier for the session. -/
  uid : APAKEUserId
  /-- Client's session password (`some pw` on client `1`, `none` on server `0`). -/
  password : Option (List Bool)
  /-- Current online interference status (`fresh`, `compromised`, or `interrupted`). -/
  status : PAKEStatus := .fresh
  /-- Final delivered outcome once `newKey` completes (`none` while pending). -/
  outcome : Option (APAKEOutput Key) := none
  deriving DecidableEq, Repr

/-- Backdoor-visible summary of a session record (exposes `uid`, `status`, and completion only). -/
structure APAKESessionView : Type where
  /-- Target user identifier for the session. -/
  uid : APAKEUserId
  /-- Current interference status of the session. -/
  status : PAKEStatus
  /-- Whether `newKey` has already delivered an outcome for this party. -/
  completed : Bool
  deriving DecidableEq, Repr

/-- Project a session record onto its backdoor-visible view, erasing `password` and `outcome`. -/
@[expose] def APAKESessionRecord.toView {Key : Type} (r : APAKESessionRecord Key) :
    APAKESessionView :=
  { uid := r.uid, status := r.status, completed := r.outcome.isSome }

/-- Party inputs to `fapake` (server `0` vs. client `1`). -/
inductive APAKEInput : Type
  /-- Server `0` registers a write-once password file for `uid`, initially uncompromised. -/
  | storePwdFile (uid : APAKEUserId) (pw : List Bool)
  /-- Server `0` starts session `sid` for registered user `uid` using the stored password file. -/
  | serverSession (sid : PAKESessionId) (uid : APAKEUserId)
  /-- Client `1` starts session `sid` for user `uid` with password `pw`. -/
  | clientSession (sid : PAKESessionId) (uid : APAKEUserId) (pw : List Bool)
  /-- Party polls for its confirmed outcome (`key` or `abort`) on session `sid`. -/
  | poll (sid : PAKESessionId)
  deriving DecidableEq, Repr

/-- Backdoor queries of `fapake`. -/
inductive APAKEBackQ (Key : Type) : Type
  /-- Inspect whether `uid` has a registered file and whether it is compromised (never password). -/
  | readFile (uid : APAKEUserId)
  /-- Inspect `(uid, status, completed)` for `(p, sid)` without revealing password or key. -/
  | readSession (sid : PAKESessionId) (p : Fin 2)
  /-- Compromise `uid`'s password file, unlocking `offlineTestPwd` and `impersonate` for `uid`. -/
  | stealPwdFile (uid : APAKEUserId)
  /-- Offline dictionary test against `uid`'s password file (succeeds only if compromised). -/
  | offlineTestPwd (uid : APAKEUserId) (pwGuess : List Bool)
  /-- Single online password guess against a `fresh`, uncompleted session `(p, sid)`. -/
  | testPwd (sid : PAKESessionId) (p : Fin 2) (pwGuess : List Bool)
  /-- Server-to-client impersonation against a `fresh` client session `(1, sid)` for `uid`. -/
  | impersonate (sid : PAKESessionId) (uid : APAKEUserId)
  /-- Complete `(p, sid)` with explicit key-confirmation / abort semantics (write-once). -/
  | newKey (sid : PAKESessionId) (p : Fin 2) (chosenKey : Option Key)
  deriving DecidableEq, Repr

/-- Predicate identifying a `stealPwdFile` query targeting `uid`. -/
@[expose] def APAKEBackQ.isStealFor {Key : Type} (uid : APAKEUserId) : APAKEBackQ Key → Bool
  | .stealPwdFile u => u == uid
  | _ => false

/-- `stealPwdFile u` targets `uid` iff `u = uid`. -/
@[simp, scoped grind =] theorem APAKEBackQ.isStealFor_stealPwdFile {Key : Type}
    (uid u : APAKEUserId) :
    (APAKEBackQ.stealPwdFile (Key := Key) u).isStealFor uid = (u == uid) := rfl

/-- Backdoor replies of `fapake`. -/
inductive APAKEBackR : Type
  /-- Compromise status of a user's password file (`none` if unregistered). -/
  | fileStatus (compromised : Option Bool)
  /-- Session metadata returned by `readSession` (`none` if absent). -/
  | sessionView (view : Option APAKESessionView)
  /-- Outcome of `offlineTestPwd`, `testPwd`, or `impersonate`. -/
  | testResult (matched : Bool)
  /-- Post-step session view returned by `newKey` (never reveals the key). -/
  | keyDelivered (view : Option APAKESessionView)
  deriving DecidableEq, Repr

/-- Private state of `fapake`. Updates prepend to `files` and `sessions` so `List.lookup` always
returns the latest entry. -/
structure APAKEState (Key : Type) : Type where
  /-- Security parameter captured at initialization. -/
  secParam : ℕ
  /-- Whether server `0` is statically corrupted (`0 ∈ C`). -/
  serverCorrupt : Bool
  /-- Whether client `1` is statically corrupted (`1 ∈ C`). -/
  clientCorrupt : Bool
  /-- Registered per-user password files (newest head wins on `lookup`). -/
  files : List (APAKEUserId × APAKEFileRecord) := []
  /-- Association log of per-`(party, sid)` session records (newest head wins on `lookup`). -/
  sessions : List (PAKESessionKey × APAKESessionRecord Key) := []
  deriving DecidableEq, Repr

/-- Whether party `p` is statically corrupted in `s` (`0` = server, `1` = client). -/
@[expose] def APAKEState.isCorrupt {Key : Type} (s : APAKEState Key) (p : Fin 2) : Bool :=
  if p = 0 then s.serverCorrupt else s.clientCorrupt

/-- Look up the current password file for `uid` in `s`. -/
@[expose] def APAKEState.getFile {Key : Type} (s : APAKEState Key) (uid : APAKEUserId) :
    Option APAKEFileRecord :=
  s.files.lookup uid

/-- Update the password file for `uid` in `s` by prepending to `files`. -/
@[expose] def APAKEState.setFile {Key : Type} (s : APAKEState Key) (uid : APAKEUserId)
    (file : APAKEFileRecord) : APAKEState Key :=
  { s with files := (uid, file) :: s.files }

/-- Look up the current session record of `(p, sid)` in `s`. -/
@[expose] def APAKEState.getRecord {Key : Type} (s : APAKEState Key) (p : Fin 2)
    (sid : PAKESessionId) : Option (APAKESessionRecord Key) :=
  s.sessions.lookup { party := p, sid := sid }

/-- Update `(p, sid)` in `s` to `r` by prepending to `sessions`. -/
@[expose] def APAKEState.setRecord {Key : Type} (s : APAKEState Key) (p : Fin 2)
    (sid : PAKESessionId) (r : APAKESessionRecord Key) : APAKEState Key :=
  { s with sessions := ({ party := p, sid := sid }, r) :: s.sessions }

/-- Backdoor-visible view of `(p, sid)` in `s`. -/
@[expose] def APAKEState.getView {Key : Type} (s : APAKEState Key) (p : Fin 2)
    (sid : PAKESessionId) : Option APAKESessionView :=
  (s.getRecord p sid).map APAKESessionRecord.toView

/-- `setRecord` preserves `isCorrupt`. -/
@[simp, scoped grind =] theorem APAKEState.isCorrupt_setRecord {Key : Type} (s : APAKEState Key)
    (p q : Fin 2) (sid : PAKESessionId) (r : APAKESessionRecord Key) :
    (s.setRecord p sid r).isCorrupt q = s.isCorrupt q := rfl

/-- `setRecord` preserves file lookups. -/
@[simp, scoped grind =] theorem APAKEState.getFile_setRecord {Key : Type} (s : APAKEState Key)
    (p : Fin 2) (sid : PAKESessionId) (r : APAKESessionRecord Key) (uid : APAKEUserId) :
    (s.setRecord p sid r).getFile uid = s.getFile uid := rfl

/-- Lookup law for `getFile` after `setFile`. -/
@[simp, scoped grind =] theorem APAKEState.getFile_setFile {Key : Type} (s : APAKEState Key)
    (uid uid' : APAKEUserId) (file : APAKEFileRecord) :
    (s.setFile uid file).getFile uid' =
      if uid' = uid then some file else s.getFile uid' := by
  simp only [APAKEState.getFile, APAKEState.setFile, List.lookup_cons]
  by_cases h : uid' = uid
  · subst h
    simp only [beq_self_eq_true, ↓reduceIte]
  · simp only [beq_false_of_ne h, h, ↓reduceIte]

/-- Lookup law for `getRecord` after `setRecord`. -/
@[simp, scoped grind =] theorem APAKEState.getRecord_setRecord {Key : Type} (s : APAKEState Key)
    (p p' : Fin 2) (sid sid' : PAKESessionId) (r : APAKESessionRecord Key) :
    (s.setRecord p sid r).getRecord p' sid' =
      if p' = p ∧ sid' = sid then some r else s.getRecord p' sid' := by
  simp only [APAKEState.getRecord, APAKEState.setRecord, List.lookup_cons]
  by_cases h : p' = p ∧ sid' = sid
  · rcases h with ⟨rfl, rfl⟩
    simp only [beq_self_eq_true, and_self, ↓reduceIte]
  · have hne : ({ party := p', sid := sid' } : PAKESessionKey) ≠ { party := p, sid := sid } := by
      intro heq
      exact h ⟨congrArg PAKESessionKey.party heq, congrArg PAKESessionKey.sid heq⟩
    simp only [beq_false_of_ne hne, h, ↓reduceIte]

/-- Effective password of party `p`'s session record `rec`: server `0` authenticates against the
registered file for `rec.uid`; client `1` uses its session input `rec.password`. -/
@[expose] def APAKEState.sessionPassword {Key : Type} (s : APAKEState Key) (p : Fin 2)
    (rec : APAKESessionRecord Key) : Option (List Bool) :=
  if p = 0 then (s.getFile rec.uid).map APAKEFileRecord.password else rec.password

/-- `setRecord` preserves `sessionPassword`. -/
@[simp, scoped grind =] theorem APAKEState.sessionPassword_setRecord {Key : Type}
    (s : APAKEState Key) (p q : Fin 2) (sid : PAKESessionId) (r rec : APAKESessionRecord Key) :
    (s.setRecord p sid r).sessionPassword q rec = s.sessionPassword q rec := by
  simp only [APAKEState.sessionPassword, APAKEState.getFile_setRecord]

/-- Pre-compromise predicate: `uid`'s password file is either unregistered or uncompromised. -/
@[expose] def APAKEState.IsUncompromised {Key : Type} (s : APAKEState Key) (uid : APAKEUserId) :
    Prop :=
  ∀ file, s.getFile uid = some file → file.compromised = false

/-- Outcome plan for completing a `fresh` session `(p, sid)`:
- `none` means an honest, `fresh`, uncompleted matching-`(uid, password)` partner exists and
  `newKey` should sample a fresh key from `sampleKey`;
- `some out` means either reusing a completed partner's `out` or aborting on mismatch / absence. -/
@[expose] def APAKEState.freshPartnerOutcome {Key : Type} (s : APAKEState Key) (p : Fin 2)
    (sid : PAKESessionId) (rec : APAKESessionRecord Key) : Option (APAKEOutput Key) :=
  if s.isCorrupt (partner p) then some .abort
  else
    match s.getRecord (partner p) sid, s.sessionPassword p rec with
    | some prec, some pw =>
      if prec.uid == rec.uid && prec.status == .fresh &&
          s.sessionPassword (partner p) prec == some pw then
        prec.outcome
      else some .abort
    | _, _ => some .abort

/-- Deterministic party-port transition of `fapake` (party `0` = server, party `1` = client). -/
@[expose] def fapakeOnInput {Key : Type} (i : Fin 2) (x : APAKEInput) (s : APAKEState Key) :
    Option (APAKEOutput Key) × APAKEState Key :=
  if s.isCorrupt i then (none, s)
  else match x with
    | .storePwdFile uid pw =>
      if i = 0 then
        match s.getFile uid with
        | none => (none, s.setFile uid { password := pw, compromised := false })
        | some _ => (none, s)
      else (none, s)
    | .serverSession sid uid =>
      if i = 0 then
        match s.getFile uid, s.getRecord 0 sid with
        | some _, none => (none, s.setRecord 0 sid { uid := uid, password := none })
        | _, _ => (none, s)
      else (none, s)
    | .clientSession sid uid pw =>
      if i = 1 then
        match s.getRecord 1 sid with
        | none => (none, s.setRecord 1 sid { uid := uid, password := some pw })
        | some _ => (none, s)
      else (none, s)
    | .poll sid => ((s.getRecord i sid).bind APAKESessionRecord.outcome, s)

/-- Probabilistic backdoor transition of `fapake`. -/
@[expose] def fapakeOnBackdoor {Key : Type} (sampleKey : ℕ → ProbComp Key)
    (q : APAKEBackQ Key) (s : APAKEState Key) : ProbComp (APAKEBackR × APAKEState Key) :=
  match q with
  | .readFile uid => pure (.fileStatus ((s.getFile uid).map APAKEFileRecord.compromised), s)
  | .readSession sid p => pure (.sessionView (s.getView p sid), s)
  | .stealPwdFile uid =>
    pure <| match s.getFile uid with
      | some file => (.fileStatus (some true), s.setFile uid { file with compromised := true })
      | none => (.fileStatus none, s)
  | .offlineTestPwd uid pwGuess =>
    pure (.testResult <| match s.getFile uid with
      | some file => file.compromised && (pwGuess == file.password)
      | none => false, s)
  | .testPwd sid p pwGuess =>
    pure <| match s.getRecord p sid with
      | some rec =>
        if rec.status == .fresh && rec.outcome.isNone then
          match s.sessionPassword p rec with
          | some pw =>
            let ok := pwGuess == pw
            let st : PAKEStatus := if ok then .compromised else .interrupted
            (.testResult ok, s.setRecord p sid { rec with status := st })
          | none => (.testResult false, s)
        else (.testResult false, s)
      | none => (.testResult false, s)
  | .impersonate sid uid =>
    pure <| match s.getFile uid, s.getRecord 1 sid with
      | some file, some rec =>
        if file.compromised && rec.uid == uid && rec.status == .fresh && rec.outcome.isNone then
          let ok := rec.password == some file.password
          let st : PAKEStatus := if ok then .compromised else .interrupted
          (.testResult ok, s.setRecord 1 sid { rec with status := st })
        else (.testResult false, s)
      | _, _ => (.testResult false, s)
  | .newKey sid p chosenKey? =>
    match s.getRecord p sid with
    | none => pure (.keyDelivered none, s)
    | some rec =>
      if rec.outcome.isSome then pure (.keyDelivered (some rec.toView), s)
      else
        let fixedOut : Option (APAKEOutput Key) :=
          match rec.status with
          | .compromised => some (chosenKey?.elim .abort .key)
          | .interrupted => some .abort
          | .fresh => s.freshPartnerOutcome p sid rec
        match fixedOut with
        | some out =>
          let rec' := { rec with outcome := some out }
          pure (.keyDelivered (some rec'.toView), s.setRecord p sid rec')
        | none => do
          let k ← sampleKey s.secParam
          let rec' := { rec with outcome := some (.key k) }
          return (.keyDelivered (some rec'.toView), s.setRecord p sid rec')

/-- Ideal two-party augmented PAKE functionality `fapake` parameterized by `sampleKey`. -/
@[expose] def fapake {Key : Type} (sampleKey : ℕ → ProbComp Key) :
    IdealFunctionality 2 APAKEInput (APAKEOutput Key) (APAKEBackQ Key) APAKEBackR where
  State := APAKEState Key
  init κ C := pure {
    secParam := κ
    serverCorrupt := decide ((0 : Fin 2) ∈ C)
    clientCorrupt := decide ((1 : Fin 2) ∈ C)
  }
  onInput i x s := pure (fapakeOnInput i x s)
  onBackdoor q s := fapakeOnBackdoor sampleKey q s

/-- Program calling the routed party and network interface of `fapake`. -/
abbrev APAKEProg (Key α : Type) : Type :=
  ProbOracleComp
    (protocolSpec 2 APAKEInput (APAKEOutput Key)
      (RoutedNetQ 2 APAKEInput (APAKEBackQ Key))
      (RoutedNetR (APAKEOutput Key) APAKEBackR)) α

/-- Query predicate excluding `stealPwdFile uid` on the backdoor while admitting all party queries
and all other backdoor queries. -/
@[expose] def noStealQuery {Key : Type} (uid : APAKEUserId) :
    (Fin 2 × APAKEInput) ⊕ RoutedNetQ 2 APAKEInput (APAKEBackQ Key) → Prop
  | .inr (.inr bq) => bq.isStealFor uid = false
  | _ => True

/-! ### Call budgets -/

private theorem fapakeOnBackdoor_isQueryBounded {Key : Type} {sampleKey : ℕ → ProbComp Key}
    {B : ℕ} (q : APAKEBackQ Key) (s : APAKEState Key)
    (hB : (sampleKey s.secParam).IsQueryBounded B) :
    (fapakeOnBackdoor sampleKey q s).IsQueryBounded B := by
  cases q with
  | readFile _ | readSession _ _ | stealPwdFile _ | offlineTestPwd _ _ | testPwd _ _ _
  | impersonate _ _ => exact .pure _ B
  | newKey sid p chosenKey? =>
    dsimp only [fapakeOnBackdoor]
    cases s.getRecord p sid with
    | none => exact .pure _ B
    | some rec =>
      dsimp only
      split_ifs
      · exact .pure _ B
      · match h :
            (match rec.status with
              | .compromised => some (chosenKey?.elim APAKEOutput.abort APAKEOutput.key)
              | .interrupted => some APAKEOutput.abort
              | .fresh => s.freshPartnerOutcome p sid rec) with
        | some _ => exact .pure _ B
        | none => exact hB.bind_pure

/-- `fapake sampleKey` has per-activation call bound `B` whenever `sampleKey κ'` uses `≤ B` calls
for every `κ'`. -/
theorem fapake_isBounded {Key : Type} {sampleKey : ℕ → ProbComp Key} {B : ℕ}
    (hB : ∀ κ', (sampleKey κ').IsQueryBounded B) (κ : ℕ) (C : Finset (Fin 2)) :
    ((fapake sampleKey).toProtocol κ C).IsBounded B := by
  refine ⟨OracleComp.IsCostBounded.pure _ B, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | bq
  · exact Machine.isQueryBounded_sample (OracleComp.IsCostBounded.pure _ B)
  · exact Machine.isQueryBounded_sample (fapakeOnBackdoor_isQueryBounded bq s (hB s.secParam))

/-- `fapake sampleKey` has constant polynomial call budget `Polynomial.C B` whenever `sampleKey κ'`
uses `≤ B` calls for every `κ'`. -/
theorem fapake_polyBounded {Key : Type} {sampleKey : ℕ → ProbComp Key} {B : ℕ}
    (hB : ∀ κ', (sampleKey κ').IsQueryBounded B) :
    (fapake sampleKey).toProtocol.PolyBounded (Polynomial.C B) := fun κ C => by
  rw [Polynomial.eval_C]
  exact fapake_isBounded hB κ C

/-! ### Step invariants, pre-compromise protection, and compromise isolation -/

private def APAKESessionRecord.testClosed {Key : Type} (r : APAKESessionRecord Key) : Prop :=
  r.status ≠ .fresh ∨ r.outcome.isSome = true

private structure APAKEInvClosure {Key : Type} (allowSteal : APAKEUserId → Prop)
    (P : APAKEState Key → Prop) : Prop where
  storeFile : ∀ (s : APAKEState Key) (u : APAKEUserId) (pw : List Bool), P s →
    P (s.setFile u { password := pw, compromised := false })
  stealFile : ∀ (s : APAKEState Key) (u : APAKEUserId) (file : APAKEFileRecord), allowSteal u →
    P s → P (s.setFile u { file with compromised := true })
  openSession : ∀ (s : APAKEState Key) (p : Fin 2) (sid : PAKESessionId)
    (r : APAKESessionRecord Key), s.getRecord p sid = none → P s → P (s.setRecord p sid r)
  closeSession : ∀ (s : APAKEState Key) (p : Fin 2) (sid : PAKESessionId)
    (r : APAKESessionRecord Key), r.testClosed → P s → P (s.setRecord p sid r)

private theorem fapakeOnInput_inv {Key : Type} {allowSteal : APAKEUserId → Prop}
    {P : APAKEState Key → Prop} (hP : APAKEInvClosure allowSteal P)
    (i : Fin 2) (x : APAKEInput) (s : APAKEState Key) (hs : P s) :
    P (fapakeOnInput i x s).2 := by
  dsimp only [fapakeOnInput]
  cases s.isCorrupt i with
  | true =>
    simp only [↓reduceIte]
    exact hs
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases x with
    | poll _ => exact hs
    | storePwdFile uid pw =>
      dsimp only
      split_ifs
      · cases s.getFile uid
        · exact hP.storeFile s uid pw hs
        · exact hs
      · exact hs
    | serverSession sid uid =>
      dsimp only
      split_ifs
      · cases s.getFile uid with
        | none => exact hs
        | some _ =>
          cases hrec : s.getRecord 0 sid with
          | none => exact hP.openSession s 0 sid _ hrec hs
          | some _ => exact hs
      · exact hs
    | clientSession sid uid pw =>
      dsimp only
      split_ifs
      · cases hrec : s.getRecord 1 sid with
        | none => exact hP.openSession s 1 sid _ hrec hs
        | some _ => exact hs
      · exact hs

private theorem fapakeOnBackdoor_newKey_inv {Key : Type} (sampleKey : ℕ → ProbComp Key)
    {allowSteal : APAKEUserId → Prop} {P : APAKEState Key → Prop}
    (hP : APAKEInvClosure allowSteal P) (sid : PAKESessionId) (p : Fin 2)
    (chosenKey? : Option Key) (s : APAKEState Key) (hs : P s) {r : APAKEBackR × APAKEState Key}
    (hr : r ∈ (fapakeOnBackdoor sampleKey (.newKey sid p chosenKey?) s).eval.support) :
    P r.2 := by
  dsimp only [fapakeOnBackdoor] at hr
  cases hrec : s.getRecord p sid with
  | none =>
    supp_cases hr [hrec]
    exact hs
  | some rec =>
    simp only [hrec] at hr
    split_ifs at hr
    · supp_cases hr
      exact hs
    · generalize (match rec.status with
          | .compromised => some (chosenKey?.elim APAKEOutput.abort APAKEOutput.key)
          | .interrupted => some APAKEOutput.abort
          | .fresh => s.freshPartnerOutcome p sid rec) = fo at hr
      cases fo with
      | some _ =>
        supp_cases hr
        exact hP.closeSession s p sid _ (Or.inr rfl) hs
      | none =>
        supp_cases hr with ⟨_, _, rfl⟩
        exact hP.closeSession s p sid _ (Or.inr rfl) hs

private theorem fapakeOnBackdoor_inv {Key : Type} (sampleKey : ℕ → ProbComp Key)
    {allowSteal : APAKEUserId → Prop} {P : APAKEState Key → Prop}
    (hP : APAKEInvClosure allowSteal P) (q : APAKEBackQ Key)
    (hq : ∀ u, q = .stealPwdFile u → allowSteal u)
    (s : APAKEState Key) (hs : P s) {r : APAKEBackR × APAKEState Key}
    (hr : r ∈ (fapakeOnBackdoor sampleKey q s).eval.support) :
    P r.2 := by
  cases q with
  | readFile _ | readSession _ _ | offlineTestPwd _ _ =>
    supp_cases hr [fapakeOnBackdoor]
    exact hs
  | stealPwdFile uid =>
    supp_cases hr [fapakeOnBackdoor]
    cases hf : s.getFile uid with
    | none => exact hs
    | some file => exact hP.stealFile s uid file (hq uid rfl) hs
  | testPwd sid p _ =>
    supp_cases hr [fapakeOnBackdoor]
    cases hrec : s.getRecord p sid with
    | none => exact hs
    | some rec =>
      dsimp only
      split_ifs
      · cases hpw : s.sessionPassword p rec with
        | none => exact hs
        | some _ =>
          dsimp only
          split_ifs <;> exact hP.closeSession s p sid _ (Or.inl PAKEStatus.noConfusion) hs
      · exact hs
  | impersonate sid uid =>
    supp_cases hr [fapakeOnBackdoor]
    cases s.getFile uid with
    | none => exact hs
    | some _ =>
      cases s.getRecord 1 sid with
      | none => exact hs
      | some _ =>
        dsimp only
        split_ifs
        · exact hP.closeSession s 1 sid _ (Or.inl PAKEStatus.noConfusion) hs
        · exact hP.closeSession s 1 sid _ (Or.inl PAKEStatus.noConfusion) hs
        · exact hs
  | newKey sid p chosenKey? =>
    exact fapakeOnBackdoor_newKey_inv sampleKey hP sid p chosenKey? s hs hr

private theorem fapake_runFrom_inv {Key α : Type} (sampleKey : ℕ → ProbComp Key) (κ : ℕ)
    (C : Finset (Fin 2)) (allowSteal : APAKEUserId → Prop)
    (Q : (Fin 2 × APAKEInput) ⊕ RoutedNetQ 2 APAKEInput (APAKEBackQ Key) → Prop)
    (hQ : ∀ bq u, Q (.inr (.inr bq)) → bq = .stealPwdFile u → allowSteal u)
    {P : APAKEState Key → Prop} (hP : APAKEInvClosure allowSteal P)
    (prog : APAKEProg Key α)
    (hprog : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) Q) prog)
    {s₀ : APAKEState Key} (hs₀ : P s₀) {a : α} {s' : APAKEState Key}
    (hx : (a, s') ∈ (Machine.closeEval
      ((corruptRouter C ((fapake sampleKey).toProtocol κ C)).runFrom prog s₀)).support) :
    P s' := by
  refine Machine.mem_support_closeEval_runFrom_invariant
    (corruptRouter C ((fapake sampleKey).toProtocol κ C)) Q
    (fun s₁ s₂ => P s₁ → P s₂) (fun _ h => h) (fun h12 h23 h1 => h23 (h12 h1))
    prog hprog s₀ hx ?_ hs₀
  intro q s₁ y hq hy hs₁
  rcases q with ⟨i, inp⟩ | ⟨⟨i, inp⟩ | bq⟩
  · by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inl_of_mem C _ hi, StateT.run_pure,
        Machine.mem_support_closeEval_pure] at hy
      exact hy ▸ hs₁
    · rw [corruptRouter_handle_inl_of_notMem C _ hi] at hy
      exact Machine.mem_support_closeEval_pure.mp hy ▸ fapakeOnInput_inv hP i inp s₁ hs₁
  · by_cases hi : i ∈ C
    · erw [closeEval_corruptRouter_inr_inl_mem C _ hi, PMF.mem_support_map_iff] at hy
      rcases hy with ⟨r, hr, rfl⟩
      exact Machine.mem_support_closeEval_pure.mp hr ▸ fapakeOnInput_inv hP i inp s₁ hs₁
    · erw [closeEval_corruptRouter_inr_inl_notMem C _ hi, PMF.mem_support_pure_iff] at hy
      exact hy ▸ hs₁
  · erw [closeEval_corruptRouter_inr_inr, PMF.mem_support_map_iff] at hy
    rcases hy with ⟨r, hr, rfl⟩
    change r ∈ (Machine.closeEval
      (ProbOracleComp.sample (fapakeOnBackdoor sampleKey bq s₁))).support at hr
    rw [Machine.closeEval_sample] at hr
    exact fapakeOnBackdoor_inv sampleKey hP bq (fun u hu => hQ bq u hq hu) s₁ hs₁ hr

private theorem isUncompromised_closure {Key : Type} (uid : APAKEUserId) :
    APAKEInvClosure (fun u => u ≠ uid) (fun s : APAKEState Key => s.IsUncompromised uid) where
  storeFile s u pw hu file hfile := by
    rw [APAKEState.getFile_setFile] at hfile
    split_ifs at hfile
    · exact Option.some.inj hfile ▸ rfl
    · exact hu file hfile
  stealFile s u file hne hu f hf := by
    simp only [APAKEState.getFile_setFile, hne.symm, ↓reduceIte] at hf
    exact hu f hf
  openSession _ _ _ _ _ hu := hu
  closeSession _ _ _ _ _ hu := hu

private theorem testClosed_closure {Key : Type} (p : Fin 2) (sid : PAKESessionId) :
    APAKEInvClosure (fun _ => True)
      (fun s : APAKEState Key => ∃ rec, s.getRecord p sid = some rec ∧ rec.testClosed) where
  storeFile _ _ _ h := h
  stealFile _ _ _ _ h := h
  openSession s p' sid' r hnone := fun ⟨rec, hrec, hcl⟩ => by
    by_cases h : p = p' ∧ sid = sid'
    · rcases h with ⟨rfl, rfl⟩
      exact absurd (hnone.symm.trans hrec) (by simp)
    · exact ⟨rec, by simp only [APAKEState.getRecord_setRecord, h, ↓reduceIte, hrec], hcl⟩
  closeSession s p' sid' r hcl' := fun ⟨rec, hrec, hcl⟩ => by
    by_cases h : p = p' ∧ sid = sid'
    · rcases h with ⟨rfl, rfl⟩
      exact ⟨r, by simp, hcl'⟩
    · exact ⟨rec, by simp only [APAKEState.getRecord_setRecord, h, ↓reduceIte, hrec], hcl⟩

private theorem reject_of_isUncompromised {Key : Type} (sampleKey : ℕ → ProbComp Key)
    {s : APAKEState Key} {uid : APAKEUserId} (hu : s.IsUncompromised uid)
    (pwGuess : List Bool) (sid : PAKESessionId) :
    fapakeOnBackdoor sampleKey (.offlineTestPwd uid pwGuess) s = pure (.testResult false, s) ∧
    fapakeOnBackdoor sampleKey (.impersonate sid uid) s = pure (.testResult false, s) := by
  cases hf : s.getFile uid with
  | none => simp only [fapakeOnBackdoor, hf, and_self]
  | some file =>
    have hc : file.compromised = false := hu file hf
    constructor
    · simp only [fapakeOnBackdoor, hf, hc, Bool.false_and]
    · cases hrec : s.getRecord 1 sid with
      | none => simp only [fapakeOnBackdoor, hf, hrec]
      | some rec =>
        simp only [fapakeOnBackdoor, hf, hrec, hc, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- **Pre-compromise offline testing and impersonation rejection:** starting from any state where
`uid`'s password file is uncompromised, across every routed execution `prog` that never issues
`stealPwdFile uid`, `uid` remains uncompromised and both `offlineTestPwd uid pwGuess` and
`impersonate sid uid` unconditionally return `pure (.testResult false, s')`. -/
theorem fapake_offlineTestPwd_requires_compromise {Key α : Type}
    (sampleKey : ℕ → ProbComp Key) (κ : ℕ) (C : Finset (Fin 2)) (uid : APAKEUserId)
    (prog : APAKEProg Key α)
    (hprog : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) (noStealQuery uid)) prog)
    {s₀ : APAKEState Key} (hu₀ : s₀.IsUncompromised uid) {a : α} {s' : APAKEState Key}
    (hx : (a, s') ∈ (Machine.closeEval
      ((corruptRouter C ((fapake sampleKey).toProtocol κ C)).runFrom prog s₀)).support)
    (pwGuess : List Bool) (sid : PAKESessionId) :
    s'.IsUncompromised uid ∧
    fapakeOnBackdoor sampleKey (.offlineTestPwd uid pwGuess) s' = pure (.testResult false, s') ∧
    fapakeOnBackdoor sampleKey (.impersonate sid uid) s' = pure (.testResult false, s') := by
  have hQ : ∀ (bq : APAKEBackQ Key) u, noStealQuery uid (.inr (.inr bq)) →
      bq = .stealPwdFile u → u ≠ uid := by
    rintro _ u hq rfl
    simpa only [noStealQuery, APAKEBackQ.isStealFor_stealPwdFile, beq_eq_false_iff_ne] using hq
  have hu' := fapake_runFrom_inv sampleKey κ C (fun u => u ≠ uid) (noStealQuery uid) hQ
    (isUncompromised_closure uid) prog hprog hu₀ hx
  exact ⟨hu', reject_of_isUncompromised sampleKey hu' pwGuess sid⟩

/-- **Cross-user compromise isolation:** stealing `uid₁`'s password file for `uid₁ ≠ uid₂` leaves
`uid₂` uncompromised; across any subsequent routed execution `prog` that never calls
`stealPwdFile uid₂`, both `offlineTestPwd uid₂ pwGuess` and `impersonate sid uid₂` remain
unconditionally rejected (`pure (.testResult false, s₂)`). -/
theorem fapake_compromise_isolation {Key α : Type} (sampleKey : ℕ → ProbComp Key)
    (κ : ℕ) (C : Finset (Fin 2)) {uid₁ uid₂ : APAKEUserId} (hne : uid₁ ≠ uid₂)
    (prog : APAKEProg Key α)
    (hprog : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) (noStealQuery uid₂)) prog)
    {s₀ : APAKEState Key} (hu₀ : s₀.IsUncompromised uid₂)
    {r₁ : APAKEBackR} {s₁ : APAKEState Key}
    (hsteal : (r₁, s₁) ∈ (fapakeOnBackdoor sampleKey (.stealPwdFile uid₁) s₀).eval.support)
    {a : α} {s₂ : APAKEState Key}
    (hx : (a, s₂) ∈ (Machine.closeEval
      ((corruptRouter C ((fapake sampleKey).toProtocol κ C)).runFrom prog s₁)).support)
    (pwGuess : List Bool) (sid : PAKESessionId) :
    s₂.IsUncompromised uid₂ ∧
    fapakeOnBackdoor sampleKey (.offlineTestPwd uid₂ pwGuess) s₂ = pure (.testResult false, s₂) ∧
    fapakeOnBackdoor sampleKey (.impersonate sid uid₂) s₂ = pure (.testResult false, s₂) := by
  have hu₁ : s₁.IsUncompromised uid₂ :=
    fapakeOnBackdoor_inv sampleKey (isUncompromised_closure uid₂) (.stealPwdFile uid₁)
      (fun _ hu => APAKEBackQ.stealPwdFile.inj hu ▸ hne) s₀ hu₀ hsteal
  exact fapake_offlineTestPwd_requires_compromise sampleKey κ C uid₂ prog hprog hu₁ hx pwGuess sid

/-! ### Single-online-guess `testPwd` conservation -/

private theorem apake_testClosed_after_testPwd {Key : Type} (sampleKey : ℕ → ProbComp Key)
    (s₀ : APAKEState Key) (sid : PAKESessionId) (p : Fin 2) (rec : APAKESessionRecord Key)
    (hrec : s₀.getRecord p sid = some rec) {pw : List Bool}
    (hpw : s₀.sessionPassword p rec = some pw) (pwGuess : List Bool)
    {r₁ : APAKEBackR} {s₁ : APAKEState Key}
    (h₁ : (r₁, s₁) ∈ (fapakeOnBackdoor sampleKey (.testPwd sid p pwGuess) s₀).eval.support) :
    ∃ rec₁, s₁.getRecord p sid = some rec₁ ∧ rec₁.testClosed := by
  supp_cases h₁ [fapakeOnBackdoor, hrec]
  split_ifs at h₁ with hguard
  · simp only [hpw, Prod.mk.injEq] at h₁
    rcases h₁ with ⟨_, rfl⟩
    refine ⟨{ rec with status := if pwGuess == pw then .compromised else .interrupted },
      by simp, Or.inl ?_⟩
    dsimp only
    split_ifs <;> exact PAKEStatus.noConfusion
  · simp only [Prod.mk.injEq] at h₁
    rcases h₁ with ⟨_, rfl⟩
    refine ⟨rec, hrec, ?_⟩
    by_cases hst : rec.status = .fresh
    · right
      cases ho : rec.outcome with
      | none => simp [hst, ho] at hguard
      | some _ => rfl
    · exact Or.inl hst

/-- **Single online `testPwd` conservation:** once `testPwd` is invoked against a session `(p, sid)`
with a defined effective password in `s₀`, `(p, sid)` can never be `fresh` and uncompleted again
across any subsequent routed execution `prog`; every later `testPwd sid p pwGuess₂` returns
`pure (.testResult false, s₂)`. -/
theorem fapake_single_online_testPwd_per_session {Key α : Type} (sampleKey : ℕ → ProbComp Key)
    (κ : ℕ) (C : Finset (Fin 2)) (prog : APAKEProg Key α) (s₀ : APAKEState Key)
    (sid : PAKESessionId) (p : Fin 2) (rec : APAKESessionRecord Key)
    (hrec : s₀.getRecord p sid = some rec) {pw : List Bool}
    (hpw : s₀.sessionPassword p rec = some pw) (pwGuess₁ : List Bool)
    {r₁ : APAKEBackR} {s₁ : APAKEState Key}
    (h₁ : (r₁, s₁) ∈ (fapakeOnBackdoor sampleKey (.testPwd sid p pwGuess₁) s₀).eval.support)
    {a : α} {s₂ : APAKEState Key}
    (h₂ : (a, s₂) ∈ (Machine.closeEval
      ((corruptRouter C ((fapake sampleKey).toProtocol κ C)).runFrom prog s₁)).support)
    (pwGuess₂ : List Bool) :
    fapakeOnBackdoor sampleKey (.testPwd sid p pwGuess₂) s₂ = pure (.testResult false, s₂) := by
  have hcl₁ := apake_testClosed_after_testPwd sampleKey s₀ sid p rec hrec hpw pwGuess₁ h₁
  have hprogAll : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) (fun _ => True)) prog :=
    OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _
  obtain ⟨rec₂, hrec₂, hcl₂⟩ :=
    fapake_runFrom_inv sampleKey κ C (fun _ => True) (fun _ => True) (fun _ _ _ _ => trivial)
      (testClosed_closure p sid) prog hprogAll hcl₁ h₂
  have hcond := testGuard_eq_false_of_closed hcl₂
  simp only [fapakeOnBackdoor, hrec₂, hcond, Bool.false_eq_true, ↓reduceIte]

/-! ### Honest registered key agreement and mismatch abort -/

private def honestRec {Key : Type} (uid : APAKEUserId) (pwClient : List Bool) (q : Fin 2) :
    APAKESessionRecord Key :=
  { uid := uid, password := if q = 0 then none else some pwClient }

private theorem honestRec_status {Key : Type} (uid : APAKEUserId) (pwClient : List Bool)
    (q : Fin 2) : (honestRec (Key := Key) uid pwClient q).status = .fresh := rfl

private theorem honestRec_outcome {Key : Type} (uid : APAKEUserId) (pwClient : List Bool)
    (q : Fin 2) : (honestRec (Key := Key) uid pwClient q).outcome = none := rfl

private theorem honestRec_props {Key : Type} {s : APAKEState Key} {sid : PAKESessionId}
    {uid : APAKEUserId} {pw pwClient : List Bool}
    (hs : s.serverCorrupt = false) (hc : s.clientCorrupt = false)
    (hfile : s.getFile uid = some { password := pw, compromised := false })
    (hrec0 : s.getRecord 0 sid = some { uid := uid, password := none })
    (hrec1 : s.getRecord 1 sid = some { uid := uid, password := some pwClient }) :
    (∀ q, s.isCorrupt q = false) ∧
    (∀ q, s.getRecord q sid = some (honestRec uid pwClient q)) ∧
    (∀ q, s.sessionPassword q (honestRec uid pwClient q) =
      some (if q = 0 then pw else pwClient)) := by
  refine ⟨fun q => ?_, fun q => ?_, fun q => ?_⟩
  · obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
    exacts [hs, hc]
  · obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
    exacts [hrec0, hrec1]
  · obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
    · simp only [honestRec, APAKEState.sessionPassword, hfile, Option.map_some, ↓reduceIte]
    · simp only [honestRec, APAKEState.sessionPassword, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]

private theorem fapake_freshOutcome_match {Key : Type} {s : APAKEState Key} {sid : PAKESessionId}
    {p : Fin 2} {recP recQ : APAKESessionRecord Key} {pw : List Bool}
    (hq : s.isCorrupt (partner p) = false) (hrecQ : s.getRecord (partner p) sid = some recQ)
    (huid : recQ.uid = recP.uid) (hfr : recQ.status = .fresh)
    (hpwP : s.sessionPassword p recP = some pw)
    (hpwQ : s.sessionPassword (partner p) recQ = some pw) :
    s.freshPartnerOutcome p sid recP = recQ.outcome := by
  simp only [APAKEState.freshPartnerOutcome, hq, hrecQ, hpwP, hpwQ, huid, hfr,
    beq_self_eq_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte]

private theorem fapake_freshOutcome_mismatch {Key : Type} {s : APAKEState Key}
    {sid : PAKESessionId} {p : Fin 2} {recP recQ : APAKESessionRecord Key} {pwP pwQ : List Bool}
    (hne : pwQ ≠ pwP) (hq : s.isCorrupt (partner p) = false)
    (hrecQ : s.getRecord (partner p) sid = some recQ)
    (hpwP : s.sessionPassword p recP = some pwP)
    (hpwQ : s.sessionPassword (partner p) recQ = some pwQ) :
    s.freshPartnerOutcome p sid recP = some .abort := by
  have hopt : (some pwQ == some pwP) = false := beq_false_of_ne (fun h => hne (Option.some.inj h))
  simp only [APAKEState.freshPartnerOutcome, hq, hrecQ, hpwP, hpwQ, hopt, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte]

private theorem fapake_poll_eq {Key : Type} (s : APAKEState Key) (q : Fin 2) (sid : PAKESessionId)
    (r : APAKESessionRecord Key) (hcor : s.isCorrupt q = false)
    (hgr : s.getRecord q sid = some r) : (fapakeOnInput q (.poll sid) s).1 = r.outcome := by
  simp only [fapakeOnInput, hcor, hgr, Option.bind_some, Bool.false_eq_true, ↓reduceIte]

/-- **Honest registered key agreement:** when server `0` and client `1` are both honest, `uid` has
an uncompromised password file with password `pw`, and both parties hold `fresh`, uncompleted
sessions for `(sid, uid)` with matching password `pw`, completing `newKey` in either order `p` then
`partner p` (with arbitrary `chosen₁, chosen₂`) and polling both parties delivers the exact same
key drawn from `sampleKey s.secParam`. -/
theorem fapake_honest_registered_key_agreement {Key : Type} (sampleKey : ℕ → ProbComp Key)
    (s : APAKEState Key) (sid : PAKESessionId) (uid : APAKEUserId) (pw : List Bool) (p : Fin 2)
    (hs : s.serverCorrupt = false) (hc : s.clientCorrupt = false)
    (hfile : s.getFile uid = some { password := pw, compromised := false })
    (hrec0 : s.getRecord 0 sid = some { uid := uid, password := none })
    (hrec1 : s.getRecord 1 sid = some { uid := uid, password := some pw })
    (chosen₁ chosen₂ : Option Key) :
    (do
      let (_, s₁) ← fapakeOnBackdoor sampleKey (.newKey sid p chosen₁) s
      let (_, s₂) ← fapakeOnBackdoor sampleKey (.newKey sid (partner p) chosen₂) s₁
      return ((fapakeOnInput p (.poll sid) s₂).1,
        (fapakeOnInput (partner p) (.poll sid) s₂).1)).eval =
    (do
      let k ← sampleKey s.secParam
      return (some (APAKEOutput.key k), some (APAKEOutput.key k))).eval := by
  obtain ⟨hcor, hgr, hpw⟩ := honestRec_props hs hc hfile hrec0 hrec1
  have hpwEq : ∀ q, s.sessionPassword q (honestRec uid pw q) = some pw := fun q => by
    simpa only [ite_self] using hpw q
  have hfo1 : s.freshPartnerOutcome p sid (honestRec uid pw p) = none :=
    fapake_freshOutcome_match (hcor (partner p)) (hgr (partner p)) rfl rfl (hpwEq p)
      (hpwEq (partner p))
  simp only [fapakeOnBackdoor, hgr p, honestRec_status, honestRec_outcome, hfo1, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure]
  congr 1
  funext k
  let recP' : APAKESessionRecord Key :=
    { uid := (honestRec (Key := Key) uid pw p).uid
      password := (honestRec (Key := Key) uid pw p).password
      status := .fresh, outcome := some (.key k) }
  let recQ' : APAKESessionRecord Key :=
    { uid := (honestRec (Key := Key) uid pw (partner p)).uid
      password := (honestRec (Key := Key) uid pw (partner p)).password
      status := .fresh, outcome := some (.key k) }
  have hfo2 : (s.setRecord p sid recP').freshPartnerOutcome (partner p) sid
      (honestRec uid pw (partner p)) = some (.key k) :=
    fapake_freshOutcome_match (recQ := recP') (pw := pw) (by simp [hcor])
      (by simp [partner_partner]) rfl rfl (by simp [hpwEq])
      (by simpa [recP', partner_partner, APAKEState.sessionPassword] using hpwEq p)
  simp only [APAKEState.getRecord_setRecord, partner_ne, false_and, ↓reduceIte, hgr (partner p),
    honestRec_status, honestRec_outcome, Option.isSome_none, Bool.false_eq_true]
  rw [hfo2]
  simp only [ProbComp.eval_pure, PMF.pure_bind]
  rw [fapake_poll_eq _ p sid recP' (by simp [hcor])
        (by simp [recP', APAKEState.getRecord_setRecord, ne_partner]),
      fapake_poll_eq _ (partner p) sid recQ' (by simp [hcor]) (by simp [recQ'])]

/-- **Explicit key-confirmation abort on password mismatch:** when server `0` and client `1` are
honest and hold `fresh`, uncompleted sessions for `(sid, uid)` whose client password `pwClient`
differs from the registered password `pw`, both parties deterministically receive
`some APAKEOutput.abort` on `newKey` + `poll`. -/
theorem fapake_honest_mismatch_aborts {Key : Type} (sampleKey : ℕ → ProbComp Key)
    (s : APAKEState Key) (sid : PAKESessionId) (uid : APAKEUserId) {pw pwClient : List Bool}
    (hne : pwClient ≠ pw) (p : Fin 2) (hs : s.serverCorrupt = false) (hc : s.clientCorrupt = false)
    (hfile : s.getFile uid = some { password := pw, compromised := false })
    (hrec0 : s.getRecord 0 sid = some { uid := uid, password := none })
    (hrec1 : s.getRecord 1 sid = some { uid := uid, password := some pwClient })
    (chosen₁ chosen₂ : Option Key) :
    (do
      let (_, s₁) ← fapakeOnBackdoor sampleKey (.newKey sid p chosen₁) s
      let (_, s₂) ← fapakeOnBackdoor sampleKey (.newKey sid (partner p) chosen₂) s₁
      return ((fapakeOnInput p (.poll sid) s₂).1,
        (fapakeOnInput (partner p) (.poll sid) s₂).1)).eval =
    PMF.pure (some (APAKEOutput.abort), some (APAKEOutput.abort)) := by
  obtain ⟨hcor, hgr, hpw⟩ := honestRec_props hs hc hfile hrec0 hrec1
  have hdiff : (if partner p = 0 then pw else pwClient) ≠ (if p = 0 then pw else pwClient) := by
    obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
    · simpa only [partner_zero, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] using hne
    · simpa only [partner_one, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] using hne.symm
  have hfo1 : s.freshPartnerOutcome p sid (honestRec uid pwClient p) = some .abort :=
    fapake_freshOutcome_mismatch hdiff (hcor (partner p)) (hgr (partner p))
      (hpw p) (hpw (partner p))
  let recP' : APAKESessionRecord Key :=
    { uid := (honestRec (Key := Key) uid pwClient p).uid
      password := (honestRec (Key := Key) uid pwClient p).password
      status := .fresh, outcome := some .abort }
  let recQ' : APAKESessionRecord Key :=
    { uid := (honestRec (Key := Key) uid pwClient (partner p)).uid
      password := (honestRec (Key := Key) uid pwClient (partner p)).password
      status := .fresh, outcome := some .abort }
  have hfo2 : (s.setRecord p sid recP').freshPartnerOutcome (partner p) sid
      (honestRec uid pwClient (partner p)) = some .abort :=
    fapake_freshOutcome_mismatch (recQ := recP') (by simpa [partner_partner] using hdiff.symm)
      (by simp [hcor]) (by simp [partner_partner]) (by simp [hpw])
      (by simpa [recP', partner_partner, APAKEState.sessionPassword] using hpw p)
  simp only [fapakeOnBackdoor, hgr p, honestRec_status, honestRec_outcome, hfo1, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, pure_bind, APAKEState.getRecord_setRecord, partner_ne,
    false_and, hgr (partner p)]
  rw [hfo2]
  simp only [pure_bind, ProbComp.eval_pure]
  rw [fapake_poll_eq _ p sid recP' (by simp [hcor])
        (by simp [recP', APAKEState.getRecord_setRecord, ne_partner]),
      fapake_poll_eq _ (partner p) sid recQ' (by simp [hcor]) (by simp [recQ'])]

/-! ### Finite non-vacuity and boundary witnesses -/

private abbrev sampleFin4 : ℕ → ProbComp (Fin 4) := fun _ => ProbComp.unifFin 3

/-- Honest registered key agreement witness on `Fin 4`. -/
private example :
    let uid : APAKEUserId := ⟨[true]⟩
    let sid : PAKESessionId := ⟨[false]⟩
    let pw : List Bool := [true, false]
    let s₀ : APAKEState (Fin 4) := { secParam := 2, serverCorrupt := false, clientCorrupt := false }
    let s := ((s₀.setFile uid { password := pw }).setRecord 0 sid
      { uid := uid, password := none }).setRecord 1 sid { uid := uid, password := some pw }
    (do
      let (_, s₁) ← fapakeOnBackdoor sampleFin4 (.newKey sid 0 none) s
      let (_, s₂) ← fapakeOnBackdoor sampleFin4 (.newKey sid 1 none) s₁
      return ((fapakeOnInput 0 (.poll sid) s₂).1, (fapakeOnInput 1 (.poll sid) s₂).1)).eval =
    (do
      let k ← ProbComp.unifFin 3
      return (some (APAKEOutput.key k), some (APAKEOutput.key k))).eval := by
  intro uid sid pw s₀ s
  exact fapake_honest_registered_key_agreement sampleFin4 s sid uid pw 0
    rfl rfl (by simp [s]) (by simp [s]) (by simp [s]) none none

/-- Mismatched-password explicit abort witness. -/
private example :
    let uid : APAKEUserId := ⟨[true]⟩
    let sid : PAKESessionId := ⟨[false]⟩
    let s₀ : APAKEState (Fin 4) := { secParam := 2, serverCorrupt := false, clientCorrupt := false }
    let s := ((s₀.setFile uid { password := [true] }).setRecord 0 sid
      { uid := uid, password := none }).setRecord 1 sid { uid := uid, password := some [false] }
    (do
      let (_, s₁) ← fapakeOnBackdoor sampleFin4 (.newKey sid 0 none) s
      let (_, s₂) ← fapakeOnBackdoor sampleFin4 (.newKey sid 1 none) s₁
      return ((fapakeOnInput 0 (.poll sid) s₂).1, (fapakeOnInput 1 (.poll sid) s₂).1)).eval =
    PMF.pure (some (APAKEOutput.abort), some (APAKEOutput.abort)) := by
  intro uid sid s₀ s
  exact fapake_honest_mismatch_aborts sampleFin4 s sid uid
    (by decide : ([false] : List Bool) ≠ [true]) 0
    rfl rfl (by simp [s]) (by simp [s]) (by simp [s]) none none

/-- Pre-compromise rejection, post-`stealPwdFile` offline test, and isolation witness. -/
private example :
    let uid₁ : APAKEUserId := ⟨[true]⟩
    let uid₂ : APAKEUserId := ⟨[false]⟩
    let sid : PAKESessionId := ⟨[]⟩
    let s₀ : APAKEState (Fin 4) := { secParam := 2, serverCorrupt := false, clientCorrupt := false }
    let s₂ := (s₀.setFile uid₁ { password := [true] }).setFile uid₂ { password := [false] }
    let s₃ := s₂.setFile uid₁ { password := [true], compromised := true }
    fapakeOnBackdoor sampleFin4 (.offlineTestPwd uid₁ [true]) s₂ = pure (.testResult false, s₂) ∧
    fapakeOnBackdoor sampleFin4 (.offlineTestPwd uid₁ [true]) s₃ = pure (.testResult true, s₃) ∧
    fapakeOnBackdoor sampleFin4 (.offlineTestPwd uid₂ [false]) s₃ = pure (.testResult false, s₃) ∧
    fapakeOnBackdoor sampleFin4 (.impersonate sid uid₂) s₃ = pure (.testResult false, s₃) := by
  intro uid₁ uid₂ sid s₀ s₂ s₃
  have hne : uid₁ ≠ uid₂ := by decide
  have hf₁ : s₂.getFile uid₁ = some { password := [true], compromised := false } := by
    simp [s₂, hne]
  have hsteal : (APAKEBackR.fileStatus (some true), s₃) ∈
      (fapakeOnBackdoor sampleFin4 (.stealPwdFile uid₁) s₂).eval.support := by
    simp only [fapakeOnBackdoor, hf₁, ProbComp.eval_pure, PMF.support_pure]
    rfl
  have hrun : ((), s₃) ∈ (Machine.closeEval
      ((corruptRouter ∅ ((fapake sampleFin4).toProtocol 2 ∅)).runFrom (pure ()) s₃)).support := by
    erw [Machine.runFrom_pure, Machine.closeEval_pure]
    simp only [PMF.support_pure]
    rfl
  have hu₂ : s₂.IsUncompromised uid₂ := by
    intro f hf
    simp only [s₂, APAKEState.getFile_setFile, ↓reduceIte, Option.some.injEq] at hf
    exact hf ▸ rfl
  obtain ⟨_, hoff₂, himp₂⟩ := fapake_compromise_isolation sampleFin4 2 ∅
    hne (pure ()) (OracleComp.QueriesSatisfy.pure ()) hu₂ hsteal hrun [false] sid
  exact ⟨by simp [fapakeOnBackdoor, hf₁], by simp [fapakeOnBackdoor, s₃], hoff₂, himp₂⟩

end Cslib.Crypto.Protocols.UC.APAKE
