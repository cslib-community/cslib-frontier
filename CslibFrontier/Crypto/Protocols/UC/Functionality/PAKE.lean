/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Execution
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# Ideal UC Symmetric Password-Authenticated Key Exchange Functionality

This module defines the two-party ideal symmetric (balanced) password-authenticated key exchange
(PAKE) functionality `fpake` in `cslib-frontier`'s call-bounded, pull-based, static-corruption UC
port model (`CslibFrontier/Crypto/Protocols/UC/Execution.lean`). Parties `0 : Fin 2` and
`1 : Fin 2` participate in multi-session exchanges identified by `PAKESessionId`.

This is an original library construction adapting the UC PAKE idealization of Canetti, Halevi,
Katz, Lindell, and MacKenzie (EUROCRYPT 2005, locator not verified) and Abdalla, Haase, and Hesse
(EUROCRYPT 2021, locator not verified) to this library's pull-based port model; it is not a literal
transcription of a published box. Key departures from textbook push-based UC boxes:

* *Pull-based polling (`poll` and `readSession`).* `Execution.lean` is pull-driven (`onInput`
  returns synchronously without activating the simulator). Parties register their session via
  `newSession sid pw` and read their delivered key via non-consuming `poll sid`; the adversary
  queries session presence and status via `readSession sid p`, which exposes only `PAKEPartyView`
  (`status` and `completed`) and never the password or session key.
* *Static corruption.* Static corruption flags `corrupt0 := (0 ∈ C)` and `corrupt1 := (1 ∈ C)` are
  captured once at `init κ C`. Corrupted party ports are ignored by `fpakeOnInput`, preventing a
  corrupted peer from opening a second honest-partner channel alongside `testPwd`, while the
  adversary interacts with any honest party's session directly via `readSession`, `testPwd`, and
  `newKey`.
* *Polymorphic key distribution (`sampleKey`).* `fpake sampleKey` draws fresh keys from an
  arbitrary sampler `sampleKey : ℕ → ProbComp Key` evaluated at the stored `secParam`. Call
  budgets `fpake_isBounded` and `fpake_polyBounded` count oracle/coin calls only, not local
  Turing-machine runtime.

## Functionality box (textbook style)

```text
+---------------------------------------------------------------------------------------------+
| Ideal Functionality fpake (sampleKey : N -> ProbComp Key)                                   |
| Parties: 0, 1 : Fin 2 (partner p = 1 - p). Static corruption C captured at init kappa C.    |
| Init(kappa, C): secParam := kappa; corrupt0 := (0 in C); corrupt1 := (1 in C); sessions := []|
+---------------------------------------------------------------------------------------------+
| Party p (only when p not in C):                                                             |
|   newSession sid pw: if (p, sid) absent: store { password := pw, status := fresh,           |
|                        key := none } (write-once); return none.                             |
|   poll sid:          if (p, sid) has key = some k: return some (key k); else none.          |
| Backdoor (Adversary / Simulator):                                                           |
|   readSession sid p:         return sessionView (status, completed) (never password/key).   |
|   testPwd sid p pwGuess:     only if (p, sid) is fresh and uncompleted:                     |
|                                if pwGuess = pw: status := compromised; return true          |
|                                else:            status := interrupted; return false         |
|                              otherwise: no-op; return false.                                |
|   newKey sid p chosenKey?:   only if (p, sid) exists and key = none (write-once):           |
|                                compromised + some k -> deliver k                            |
|                                fresh + honest fresh matching-pw partner with key k -> k     |
|                                otherwise -> sample k <- sampleKey secParam; deliver k       |
|                              return keyDelivered (post-step view, never key).               |
+---------------------------------------------------------------------------------------------+
```

*The Lean definitions below are authoritative; the box above is a reading aid.*

## Scope

This module provides the ideal symmetric PAKE functionality `fpake`, its call-budget certificates,
execution-level single-online-guess conservation (`fpake_single_testPwd_per_session`), honest fresh
key agreement (`fpake_honest_fresh_key_agreement`), mismatched-password key independence
(`fpake_honest_mismatch_keys_independent`), and adaptive backdoor password hiding
(`fpake_backdoor_hides_password`). **UC realization of `fpake` by CPace, OQUAKE, and CPaceOQUAKE is
not proved here** and remains tracked in `#18075`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.PAKE.partner`: partner involution on `Fin 2`.
* `Cslib.Crypto.Protocols.UC.PAKE.PAKESessionId`, `Cslib.Crypto.Protocols.UC.PAKE.PAKEStatus`,
  `Cslib.Crypto.Protocols.UC.PAKE.PAKEPartyRecord`, `Cslib.Crypto.Protocols.UC.PAKE.PAKEPartyView`,
  `Cslib.Crypto.Protocols.UC.PAKE.PAKESessionKey`, `Cslib.Crypto.Protocols.UC.PAKE.PAKEState`,
  `Cslib.Crypto.Protocols.UC.PAKE.PAKEInput`, `Cslib.Crypto.Protocols.UC.PAKE.PAKEOutput`,
  `Cslib.Crypto.Protocols.UC.PAKE.PAKEBackQ`, `Cslib.Crypto.Protocols.UC.PAKE.PAKEBackR`.
* `Cslib.Crypto.Protocols.UC.PAKE.fpakeOnInput`, `Cslib.Crypto.Protocols.UC.PAKE.fpakeOnBackdoor`,
  `Cslib.Crypto.Protocols.UC.PAKE.fpake`, `Cslib.Crypto.Protocols.UC.PAKE.PAKEProg`.
* `Cslib.Crypto.Protocols.UC.PAKE.PAKEState.ViewEquiv`: backdoor-indistinguishable state
  equivalence erasing passwords and session keys.

## Main results

* `Cslib.Crypto.Protocols.UC.PAKE.fpake_isBounded`,
  `Cslib.Crypto.Protocols.UC.PAKE.fpake_polyBounded`: constant-polynomial call budgets.
* `Cslib.Crypto.Protocols.UC.PAKE.fpake_single_testPwd_per_session`: each `(p, sid)` admits at
  most one active `testPwd` attempt across any routed execution.
* `Cslib.Crypto.Protocols.UC.PAKE.fpake_honest_fresh_key_agreement`: two honest `fresh` parties
  with matching passwords receive the exact same key drawn from `sampleKey`.
* `Cslib.Crypto.Protocols.UC.PAKE.fpake_honest_mismatch_keys_independent`: two honest `fresh`
  parties with distinct passwords receive independent keys drawn from `sampleKey`.
* `Cslib.Crypto.Protocols.UC.PAKE.fpake_backdoor_hides_password`: any adaptive probabilistic
  backdoor program making no `testPwd` queries has identical output distribution across
  `ViewEquiv` states (independent of passwords).

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC ideal functionalities.
* Mathematical background context (locator not verified): R. Canetti, S. Halevi, J. Katz,
  Y. Lindell, and P. MacKenzie, *Universally Composable Password-Based Key Exchange*
  (EUROCRYPT 2005); M. Abdalla, B. Haase, and J. Hesse, *Security Analysis of CPace*
  (EUROCRYPT 2021).
-/

public section

namespace Cslib.Crypto.Protocols.UC.PAKE

open Polynomial Probability
open Cslib.Crypto.Protocols.UC

/-- Partner of party `p` in a two-party protocol (`0 ↦ 1`, `1 ↦ 0`). -/
@[expose] def partner (p : Fin 2) : Fin 2 := 1 - p

/-- `partner 0 = 1`. -/
@[simp, scoped grind =] theorem partner_zero : partner 0 = 1 := rfl

/-- `partner 1 = 0`. -/
@[simp, scoped grind =] theorem partner_one : partner 1 = 0 := rfl

/-- `partner` is an involution on `Fin 2`. -/
@[simp, scoped grind =] theorem partner_partner (p : Fin 2) : partner (partner p) = p := by
  fin_cases p <;> rfl

/-- A party is never its own partner. -/
@[simp] theorem partner_ne (p : Fin 2) : partner p ≠ p := by
  fin_cases p <;> decide

/-- Symmetric form of `partner_ne`. -/
@[simp] theorem ne_partner (p : Fin 2) : p ≠ partner p :=
  (partner_ne p).symm

/-- Session identifier for a two-party PAKE execution. -/
structure PAKESessionId : Type where
  /-- Raw session identifier bitstring shared by the participating parties. -/
  raw : List Bool
  deriving DecidableEq, Repr

/-- Interference status of a party's PAKE session record:
- `fresh`: untested; allows at most one online `testPwd` and agrees with a matching `fresh` partner;
- `compromised`: an online guess succeeded, letting the adversary supply the session key;
- `interrupted`: an online guess failed, forcing an independent fresh session key (or abort in
  `fapake`). -/
inductive PAKEStatus : Type
  /-- Untested session eligible for matching agreement or a single online `testPwd`. -/
  | fresh
  /-- Session whose password was guessed via `testPwd` (or `impersonate` in `fapake`). -/
  | compromised
  /-- Session disrupted by a wrong online guess. -/
  | interrupted
  deriving DecidableEq, Repr

/-- When a session is no longer `fresh` or has already produced an output, the online `testPwd`
guard `(status == .fresh && out.isNone)` is `false`. -/
theorem testGuard_eq_false_of_closed {α : Type} {status : PAKEStatus} {out : Option α}
    (h : status ≠ .fresh ∨ out.isSome = true) :
    (status == .fresh && out.isNone) = false := by
  rcases h with hne | hsome
  · simp only [beq_false_of_ne hne, Bool.false_and]
  · cases out with
    | none => simp at hsome
    | some _ => simp only [Option.isNone_some, Bool.and_false]

/-- Per-`(party, sid)` session record stored inside `PAKEState`. -/
structure PAKEPartyRecord (Key : Type) : Type where
  /-- Password entered by the party when opening the session. -/
  password : List Bool
  /-- Current adversarial interference status (`fresh`, `compromised`, or `interrupted`). -/
  status : PAKEStatus := .fresh
  /-- Delivered session key once `newKey` completes for this party (`none` while pending). -/
  key : Option Key := none
  deriving DecidableEq, Repr

/-- Backdoor-visible summary of a party's PAKE session record: exposes only `status` and whether
`newKey` has completed (`completed`), never the password or key value. -/
structure PAKEPartyView : Type where
  /-- Current interference status of the session. -/
  status : PAKEStatus
  /-- Whether `newKey` has already delivered a key for this party. -/
  completed : Bool
  deriving DecidableEq, Repr

/-- Project a party record onto its backdoor-visible view, erasing `password` and `key`. -/
@[expose] def PAKEPartyRecord.toView {Key : Type} (r : PAKEPartyRecord Key) : PAKEPartyView :=
  { status := r.status, completed := r.key.isSome }

/-- Unfolding equation for `PAKEPartyRecord.toView`. -/
@[simp, scoped grind =] theorem PAKEPartyRecord.toView_mk {Key : Type}
    (pw : List Bool) (st : PAKEStatus) (k : Option Key) :
    (PAKEPartyRecord.mk pw st k).toView = { status := st, completed := k.isSome } := rfl

/-- Lookup key identifying a party's local instance of a PAKE session. -/
structure PAKESessionKey : Type where
  /-- Participating party index (`0` or `1`). -/
  party : Fin 2
  /-- Session identifier. -/
  sid : PAKESessionId
  deriving DecidableEq, Repr

/-- Party inputs to `fpake`. -/
inductive PAKEInput : Type
  /-- Start symmetric PAKE session `sid` with password `pw` (write-once per `(party, sid)`). -/
  | newSession (sid : PAKESessionId) (pw : List Bool)
  /-- Poll for the delivered session key of `sid`. -/
  | poll (sid : PAKESessionId)
  deriving DecidableEq, Repr

/-- Party outputs of `fpake`. -/
inductive PAKEOutput (Key : Type) : Type
  /-- Delivered session key. -/
  | key (k : Key)
  deriving DecidableEq, Repr

/-- Backdoor queries of `fpake`. -/
inductive PAKEBackQ (Key : Type) : Type
  /-- Inspect `(status, completed)` for `(p, sid)` without revealing the password or key. -/
  | readSession (sid : PAKESessionId) (p : Fin 2)
  /-- Single online password guess against a `fresh`, uncompleted session `(p, sid)`. -/
  | testPwd (sid : PAKESessionId) (p : Fin 2) (pwGuess : List Bool)
  /-- Complete `(p, sid)` and deliver its session key (write-once per `(p, sid)`). -/
  | newKey (sid : PAKESessionId) (p : Fin 2) (chosenKey : Option Key)
  deriving DecidableEq, Repr

/-- Whether a `PAKEBackQ` query is a `testPwd` online guess. -/
@[expose] def PAKEBackQ.isTestPwd {Key : Type} : PAKEBackQ Key → Bool
  | .testPwd _ _ _ => true
  | _ => false

/-- `readSession` is not a `testPwd` query. -/
@[simp, scoped grind =] theorem PAKEBackQ.isTestPwd_readSession {Key : Type}
    (sid : PAKESessionId) (p : Fin 2) :
    (PAKEBackQ.readSession (Key := Key) sid p).isTestPwd = false := rfl

/-- `testPwd` is a `testPwd` query. -/
@[simp, scoped grind =] theorem PAKEBackQ.isTestPwd_testPwd {Key : Type}
    (sid : PAKESessionId) (p : Fin 2) (pw : List Bool) :
    (PAKEBackQ.testPwd (Key := Key) sid p pw).isTestPwd = true := rfl

/-- `newKey` is not a `testPwd` query. -/
@[simp, scoped grind =] theorem PAKEBackQ.isTestPwd_newKey {Key : Type}
    (sid : PAKESessionId) (p : Fin 2) (k? : Option Key) :
    (PAKEBackQ.newKey sid p k?).isTestPwd = false := rfl

/-- Backdoor replies of `fpake`. -/
inductive PAKEBackR : Type
  /-- Session metadata returned by `readSession` (`none` if absent). -/
  | sessionView (view : Option PAKEPartyView)
  /-- Outcome of `testPwd` (`true` iff the session was `fresh`, uncompleted, and matched). -/
  | testResult (matched : Bool)
  /-- Post-step session view returned by `newKey` (never reveals the key). -/
  | keyDelivered (view : Option PAKEPartyView)
  deriving DecidableEq, Repr

/-- Private state of `fpake`. Updates prepend to `sessions` so `List.lookup` always returns the
most recent record for each `(party, sid)`. -/
structure PAKEState (Key : Type) : Type where
  /-- Security parameter captured at initialization. -/
  secParam : ℕ
  /-- Whether party `0` is statically corrupted (`0 ∈ C`). -/
  corrupt0 : Bool
  /-- Whether party `1` is statically corrupted (`1 ∈ C`). -/
  corrupt1 : Bool
  /-- Association log of per-`(party, sid)` session records (newest head wins on `lookup`). -/
  sessions : List (PAKESessionKey × PAKEPartyRecord Key) := []
  deriving DecidableEq, Repr

/-- Whether party `p` is statically corrupted in `s`. -/
@[expose] def PAKEState.isCorrupt {Key : Type} (s : PAKEState Key) (p : Fin 2) : Bool :=
  if p = 0 then s.corrupt0 else s.corrupt1

/-- Look up the current session record of `(p, sid)` in `s`. -/
@[expose] def PAKEState.getRecord {Key : Type} (s : PAKEState Key) (p : Fin 2)
    (sid : PAKESessionId) : Option (PAKEPartyRecord Key) :=
  s.sessions.lookup { party := p, sid := sid }

/-- Update `(p, sid)` in `s` to `r` by prepending to the association log. -/
@[expose] def PAKEState.setRecord {Key : Type} (s : PAKEState Key) (p : Fin 2)
    (sid : PAKESessionId) (r : PAKEPartyRecord Key) : PAKEState Key :=
  { s with sessions := ({ party := p, sid := sid }, r) :: s.sessions }

/-- Backdoor-visible view of `(p, sid)` in `s`. -/
@[expose] def PAKEState.getView {Key : Type} (s : PAKEState Key) (p : Fin 2)
    (sid : PAKESessionId) : Option PAKEPartyView :=
  (s.getRecord p sid).map PAKEPartyRecord.toView

/-- `setRecord` preserves `secParam`. -/
@[simp, scoped grind =] theorem PAKEState.secParam_setRecord {Key : Type} (s : PAKEState Key)
    (p : Fin 2) (sid : PAKESessionId) (r : PAKEPartyRecord Key) :
    (s.setRecord p sid r).secParam = s.secParam := rfl

/-- `setRecord` preserves `isCorrupt`. -/
@[simp, scoped grind =] theorem PAKEState.isCorrupt_setRecord {Key : Type} (s : PAKEState Key)
    (p q : Fin 2) (sid : PAKESessionId) (r : PAKEPartyRecord Key) :
    (s.setRecord p sid r).isCorrupt q = s.isCorrupt q := rfl

/-- Lookup law for `getRecord` after `setRecord`. -/
@[simp, scoped grind =] theorem PAKEState.getRecord_setRecord {Key : Type} (s : PAKEState Key)
    (p p' : Fin 2) (sid sid' : PAKESessionId) (r : PAKEPartyRecord Key) :
    (s.setRecord p sid r).getRecord p' sid' =
      if p' = p ∧ sid' = sid then some r else s.getRecord p' sid' := by
  simp only [PAKEState.getRecord, PAKEState.setRecord, List.lookup_cons]
  by_cases h : p' = p ∧ sid' = sid
  · rcases h with ⟨rfl, rfl⟩
    simp only [beq_self_eq_true, and_self, ↓reduceIte]
  · have hne : ({ party := p', sid := sid' } : PAKESessionKey) ≠ { party := p, sid := sid } := by
      intro heq
      exact h ⟨congrArg PAKESessionKey.party heq, congrArg PAKESessionKey.sid heq⟩
    simp only [beq_false_of_ne hne, h, ↓reduceIte]

/-- Key already delivered to an honest, `fresh` partner of `p` on `sid` with matching password `pw`,
if one exists. -/
@[expose] def PAKEState.freshPartnerKey {Key : Type} (s : PAKEState Key) (p : Fin 2)
    (sid : PAKESessionId) (pw : List Bool) : Option Key :=
  if s.isCorrupt (partner p) then none
  else
    match s.getRecord (partner p) sid with
    | some prec =>
      if prec.status == .fresh && prec.password == pw then prec.key else none
    | none => none

/-- Deterministic party-port transition of `fpake`. Corrupted parties are ignored on the party port
so that adversarial interaction goes exclusively through `testPwd` and `newKey`. -/
@[expose] def fpakeOnInput {Key : Type} (i : Fin 2) (x : PAKEInput) (s : PAKEState Key) :
    Option (PAKEOutput Key) × PAKEState Key :=
  if s.isCorrupt i then (none, s)
  else
    match x with
    | .newSession sid pw =>
      match s.getRecord i sid with
      | none => (none, s.setRecord i sid { password := pw })
      | some _ => (none, s)
    | .poll sid =>
      match s.getRecord i sid with
      | some rec => (rec.key.map .key, s)
      | none => (none, s)

/-- Probabilistic backdoor transition of `fpake`. -/
@[expose] def fpakeOnBackdoor {Key : Type} (sampleKey : ℕ → ProbComp Key)
    (q : PAKEBackQ Key) (s : PAKEState Key) : ProbComp (PAKEBackR × PAKEState Key) :=
  match q with
  | .readSession sid p => pure (.sessionView (s.getView p sid), s)
  | .testPwd sid p pwGuess =>
    match s.getRecord p sid with
    | some rec =>
      if rec.status == .fresh && rec.key.isNone then
        if pwGuess == rec.password then
          pure (.testResult true, s.setRecord p sid { rec with status := .compromised })
        else
          pure (.testResult false, s.setRecord p sid { rec with status := .interrupted })
      else pure (.testResult false, s)
    | none => pure (.testResult false, s)
  | .newKey sid p chosenKey? =>
    match s.getRecord p sid with
    | none => pure (.keyDelivered none, s)
    | some rec =>
      if rec.key.isSome then pure (.keyDelivered (some rec.toView), s)
      else
        let fixedKey : Option Key :=
          match rec.status with
          | .compromised => chosenKey?
          | .interrupted => none
          | .fresh => s.freshPartnerKey p sid rec.password
        match fixedKey with
        | some k =>
          let rec' := { rec with key := some k }
          pure (.keyDelivered (some rec'.toView), s.setRecord p sid rec')
        | none => do
          let k ← sampleKey s.secParam
          let rec' := { rec with key := some k }
          return (.keyDelivered (some rec'.toView), s.setRecord p sid rec')

/-- Ideal two-party symmetric PAKE functionality `fpake` parameterized by `sampleKey`. -/
@[expose] def fpake {Key : Type} (sampleKey : ℕ → ProbComp Key) :
    IdealFunctionality 2 PAKEInput (PAKEOutput Key) (PAKEBackQ Key) PAKEBackR where
  State := PAKEState Key
  init κ C := pure {
    secParam := κ
    corrupt0 := decide ((0 : Fin 2) ∈ C)
    corrupt1 := decide ((1 : Fin 2) ∈ C)
  }
  onInput i x s := pure (fpakeOnInput i x s)
  onBackdoor q s := fpakeOnBackdoor sampleKey q s

/-- Program calling the routed party and network interface of `fpake`. -/
abbrev PAKEProg (Key α : Type) : Type :=
  ProbOracleComp
    (protocolSpec 2 PAKEInput (PAKEOutput Key)
      (RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
      (RoutedNetR (PAKEOutput Key) PAKEBackR)) α

/-! ### Call budgets -/

private theorem fpakeOnBackdoor_isQueryBounded {Key : Type} {sampleKey : ℕ → ProbComp Key}
    {B : ℕ} (q : PAKEBackQ Key) (s : PAKEState Key)
    (hB : (sampleKey s.secParam).IsQueryBounded B) :
    (fpakeOnBackdoor sampleKey q s).IsQueryBounded B := by
  cases q with
  | readSession sid p => exact .pure _ B
  | testPwd sid p pwGuess =>
    dsimp only [fpakeOnBackdoor]
    cases s.getRecord p sid with
    | none => exact .pure _ B
    | some rec =>
      dsimp only
      split_ifs <;> exact .pure _ B
  | newKey sid p chosenKey? =>
    dsimp only [fpakeOnBackdoor]
    cases s.getRecord p sid with
    | none => exact .pure _ B
    | some rec =>
      dsimp only
      split_ifs
      · exact .pure _ B
      · match h :
            (match rec.status with
              | .compromised => chosenKey?
              | .interrupted => none
              | .fresh => s.freshPartnerKey p sid rec.password) with
        | some k => exact .pure _ B
        | none => exact hB.bind_pure

/-- `fpake sampleKey` has per-activation call bound `B` whenever `sampleKey κ'` uses `≤ B` calls
for every `κ'`. -/
theorem fpake_isBounded {Key : Type} {sampleKey : ℕ → ProbComp Key} {B : ℕ}
    (hB : ∀ κ', (sampleKey κ').IsQueryBounded B) (κ : ℕ) (C : Finset (Fin 2)) :
    ((fpake sampleKey).toProtocol κ C).IsBounded B := by
  refine ⟨OracleComp.IsCostBounded.pure _ B, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | bq
  · exact Machine.isQueryBounded_sample (OracleComp.IsCostBounded.pure _ B)
  · exact Machine.isQueryBounded_sample (fpakeOnBackdoor_isQueryBounded bq s (hB s.secParam))

/-- `fpake sampleKey` has constant polynomial call budget `Polynomial.C B` whenever `sampleKey κ'`
uses `≤ B` calls for every `κ'`. -/
theorem fpake_polyBounded {Key : Type} {sampleKey : ℕ → ProbComp Key} {B : ℕ}
    (hB : ∀ κ', (sampleKey κ').IsQueryBounded B) :
    (fpake sampleKey).toProtocol.PolyBounded (Polynomial.C B) := fun κ C => by
  rw [Polynomial.eval_C]
  exact fpake_isBounded hB κ C

/-! ### Monotonicity and single-guess `testPwd` conservation -/

/-- A session record is closed to further `testPwd` attempts when either its status is no longer
`fresh` or it has already received a session key. -/
private def PAKEPartyRecord.testClosed {Key : Type} (r : PAKEPartyRecord Key) : Prop :=
  r.status ≠ .fresh ∨ r.key.isSome = true

private structure PAKEStepRel {Key : Type} (s₁ s₂ : PAKEState Key) : Prop where
  secParam_eq : s₂.secParam = s₁.secParam
  corrupt0_eq : s₂.corrupt0 = s₁.corrupt0
  corrupt1_eq : s₂.corrupt1 = s₁.corrupt1
  closed_mono : ∀ p sid rec₁, s₁.getRecord p sid = some rec₁ → rec₁.testClosed →
    ∃ rec₂, s₂.getRecord p sid = some rec₂ ∧ rec₂.testClosed

private theorem pakeStepRel_refl {Key : Type} (s : PAKEState Key) : PAKEStepRel s s :=
  ⟨rfl, rfl, rfl, fun _ _ rec hrec hcl => ⟨rec, hrec, hcl⟩⟩

private theorem pakeStepRel_trans {Key : Type} {a b c : PAKEState Key}
    (hab : PAKEStepRel a b) (hbc : PAKEStepRel b c) : PAKEStepRel a c :=
  ⟨hbc.secParam_eq.trans hab.secParam_eq, hbc.corrupt0_eq.trans hab.corrupt0_eq,
    hbc.corrupt1_eq.trans hab.corrupt1_eq, fun p sid rec hrec hcl => by
      obtain ⟨rec', hrec', hcl'⟩ := hab.closed_mono p sid rec hrec hcl
      exact hbc.closed_mono p sid rec' hrec' hcl'⟩

private theorem pakeStepRel_setRecord {Key : Type} (s : PAKEState Key) (p : Fin 2)
    (sid : PAKESessionId) (r : PAKEPartyRecord Key)
    (hpres : ∀ rec₁, s.getRecord p sid = some rec₁ → rec₁.testClosed → r.testClosed) :
    PAKEStepRel s (s.setRecord p sid r) :=
  ⟨rfl, rfl, rfl, fun p' sid' rec₁ hrec₁ hcl₁ => by
    rw [PAKEState.getRecord_setRecord]
    by_cases h : p' = p ∧ sid' = sid
    · rcases h with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      exact ⟨r, rfl, hpres rec₁ hrec₁ hcl₁⟩
    · simp only [h, ↓reduceIte]
      exact ⟨rec₁, hrec₁, hcl₁⟩⟩

private theorem pakeStepRel_onInput {Key : Type} (i : Fin 2) (x : PAKEInput) (s : PAKEState Key) :
    PAKEStepRel s (fpakeOnInput i x s).2 := by
  dsimp only [fpakeOnInput]
  split_ifs
  · exact pakeStepRel_refl s
  · cases x with
    | newSession sid pw =>
      dsimp only
      cases hrec : s.getRecord i sid with
      | none =>
        dsimp only
        exact pakeStepRel_setRecord s i sid { password := pw } fun _ h => by
          rw [hrec] at h
          cases h
      | some _ => exact pakeStepRel_refl s
    | poll sid =>
      dsimp only
      cases s.getRecord i sid <;> exact pakeStepRel_refl s

private theorem pakeStepRel_onBackdoor {Key : Type} (sampleKey : ℕ → ProbComp Key)
    (q : PAKEBackQ Key) (s : PAKEState Key) {r : PAKEBackR × PAKEState Key}
    (hr : r ∈ (fpakeOnBackdoor sampleKey q s).eval.support) :
    PAKEStepRel s r.2 := by
  cases q with
  | readSession sid p =>
    supp_cases hr [fpakeOnBackdoor]
    exact pakeStepRel_refl s
  | testPwd sid p pwGuess =>
    dsimp only [fpakeOnBackdoor] at hr
    cases hrec : s.getRecord p sid with
    | none =>
      supp_cases hr [hrec]
      exact pakeStepRel_refl s
    | some rec =>
      simp only [hrec] at hr
      split_ifs at hr
      · supp_cases hr
        exact pakeStepRel_setRecord s p sid _ fun _ _ _ => Or.inl PAKEStatus.noConfusion
      · supp_cases hr
        exact pakeStepRel_setRecord s p sid _ fun _ _ _ => Or.inl PAKEStatus.noConfusion
      · supp_cases hr
        exact pakeStepRel_refl s
  | newKey sid p chosenKey? =>
    dsimp only [fpakeOnBackdoor] at hr
    cases hrec : s.getRecord p sid with
    | none =>
      supp_cases hr [hrec]
      exact pakeStepRel_refl s
    | some rec =>
      simp only [hrec] at hr
      split_ifs at hr
      · supp_cases hr
        exact pakeStepRel_refl s
      · generalize hfix :
            (match rec.status with
              | .compromised => chosenKey?
              | .interrupted => none
              | .fresh => s.freshPartnerKey p sid rec.password) = fk at hr
        cases fk with
        | some k =>
          supp_cases hr
          exact pakeStepRel_setRecord s p sid _ fun _ _ _ => Or.inr rfl
        | none =>
          supp_cases hr with ⟨k, _, rfl⟩
          exact pakeStepRel_setRecord s p sid _ fun _ _ _ => Or.inr rfl

private theorem pakeStepRel_runFrom {Key α : Type} (sampleKey : ℕ → ProbComp Key) (κ : ℕ)
    (C : Finset (Fin 2)) (prog : PAKEProg Key α) (s : PAKEState Key) {x : α × PAKEState Key}
    (hx : x ∈ (Machine.closeEval
      ((corruptRouter C ((fpake sampleKey).toProtocol κ C)).runFrom prog s)).support) :
    PAKEStepRel s x.2 := by
  refine corruptRouter_invariant_of_mem_support_runFrom C ((fpake sampleKey).toProtocol κ C)
    PAKEStepRel pakeStepRel_refl pakeStepRel_trans ?_ prog s hx
  intro q s' r hr
  rcases q with ⟨i, inp⟩ | bq
  · have hr' : r = fpakeOnInput i inp s' := Machine.mem_support_closeEval_pure.mp hr
    rw [hr']
    exact pakeStepRel_onInput i inp s'
  · change r ∈ (Machine.closeEval
      (ProbOracleComp.sample (fpakeOnBackdoor sampleKey bq s'))).support at hr
    rw [Machine.closeEval_sample] at hr
    exact pakeStepRel_onBackdoor sampleKey bq s' hr

private theorem testClosed_after_testPwd {Key : Type} (sampleKey : ℕ → ProbComp Key)
    (s₀ : PAKEState Key) (sid : PAKESessionId) (p : Fin 2) (rec : PAKEPartyRecord Key)
    (hrec : s₀.getRecord p sid = some rec) (pwGuess : List Bool)
    {r₁ : PAKEBackR} {s₁ : PAKEState Key}
    (h₁ : (r₁, s₁) ∈ (fpakeOnBackdoor sampleKey (.testPwd sid p pwGuess) s₀).eval.support) :
    ∃ rec₁, s₁.getRecord p sid = some rec₁ ∧ rec₁.testClosed := by
  simp only [fpakeOnBackdoor, hrec] at h₁
  split_ifs at h₁ with hguard
  · supp_cases h₁
    exact ⟨{ rec with status := .compromised }, by simp, Or.inl PAKEStatus.noConfusion⟩
  · supp_cases h₁
    exact ⟨{ rec with status := .interrupted }, by simp, Or.inl PAKEStatus.noConfusion⟩
  · supp_cases h₁
    refine ⟨rec, hrec, ?_⟩
    by_cases hst : rec.status = .fresh
    · right
      cases hk : rec.key with
      | none => simp [hst, hk] at hguard
      | some _ => rfl
    · exact Or.inl hst

/-- **Single online `testPwd` conservation:** once `testPwd` is invoked against an existing session
record `(p, sid)` in `s₀`, `(p, sid)` can never be `fresh` and uncompleted again across any
subsequent routed execution `prog`; every later `testPwd sid p pwGuess₂` deterministically returns
`(.testResult false, s₂)` without modifying `s₂`, even when `pwGuess₂ = rec.password`. -/
theorem fpake_single_testPwd_per_session {Key α : Type} (sampleKey : ℕ → ProbComp Key)
    (κ : ℕ) (C : Finset (Fin 2)) (prog : PAKEProg Key α) (s₀ : PAKEState Key)
    (sid : PAKESessionId) (p : Fin 2) (rec : PAKEPartyRecord Key)
    (hrec : s₀.getRecord p sid = some rec) (pwGuess₁ : List Bool)
    {r₁ : PAKEBackR} {s₁ : PAKEState Key}
    (h₁ : (r₁, s₁) ∈ (fpakeOnBackdoor sampleKey (.testPwd sid p pwGuess₁) s₀).eval.support)
    {a : α} {s₂ : PAKEState Key}
    (h₂ : (a, s₂) ∈ (Machine.closeEval
      ((corruptRouter C ((fpake sampleKey).toProtocol κ C)).runFrom prog s₁)).support)
    (pwGuess₂ : List Bool) :
    fpakeOnBackdoor sampleKey (.testPwd sid p pwGuess₂) s₂ = pure (.testResult false, s₂) := by
  obtain ⟨rec₁, hrec₁, hcl₁⟩ := testClosed_after_testPwd sampleKey s₀ sid p rec hrec pwGuess₁ h₁
  obtain ⟨rec₂, hrec₂, hcl₂⟩ :=
    (pakeStepRel_runFrom sampleKey κ C prog s₁ h₂).closed_mono p sid rec₁ hrec₁ hcl₁
  have hcond := testGuard_eq_false_of_closed hcl₂
  simp only [fpakeOnBackdoor, hrec₂, hcond, Bool.false_eq_true, ↓reduceIte]

/-! ### Honest key agreement and mismatch key independence -/

/-- **Honest fresh key agreement:** when both parties are honest and hold `fresh`, uncompleted
records for `sid` with the same password `pw`, completing `newKey` in either order (with arbitrary
adversarial `chosen₁, chosen₂`) and polling both parties delivers the exact same key drawn from
`sampleKey s.secParam`. -/
theorem fpake_honest_fresh_key_agreement {Key : Type} (sampleKey : ℕ → ProbComp Key)
    (s : PAKEState Key) (sid : PAKESessionId) (p : Fin 2) (pw : List Bool)
    (hp : s.isCorrupt p = false) (hq : s.isCorrupt (partner p) = false)
    (hrecP : s.getRecord p sid = some { password := pw, status := .fresh, key := none })
    (hrecQ : s.getRecord (partner p) sid = some { password := pw, status := .fresh, key := none })
    (chosen₁ chosen₂ : Option Key) :
    (do
      let (_, s₁) ← fpakeOnBackdoor sampleKey (.newKey sid p chosen₁) s
      let (_, s₂) ← fpakeOnBackdoor sampleKey (.newKey sid (partner p) chosen₂) s₁
      return ((fpakeOnInput p (.poll sid) s₂).1,
        (fpakeOnInput (partner p) (.poll sid) s₂).1)).eval =
    (do
      let k ← sampleKey s.secParam
      return (some (PAKEOutput.key k), some (PAKEOutput.key k))).eval := by
  have hfp1 : s.freshPartnerKey p sid pw = none := by
    simp only [PAKEState.freshPartnerKey, hq, hrecQ, beq_self_eq_true, Bool.and_self,
      Bool.false_eq_true, ↓reduceIte]
  simp only [fpakeOnBackdoor, hrecP, hfp1, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    bind_assoc, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure]
  congr 1
  funext k
  have hfp2 :
      (s.setRecord p sid { password := pw, status := .fresh, key := some k }).freshPartnerKey
        (partner p) sid pw = some k := by
    simp only [PAKEState.freshPartnerKey, PAKEState.isCorrupt_setRecord, partner_partner, hp,
      PAKEState.getRecord_setRecord, and_self, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
      Bool.and_self]
  simp only [PAKEState.getRecord_setRecord, partner_ne, false_and, ↓reduceIte, hrecQ,
    Option.isSome_none, Bool.false_eq_true, hfp2, ProbComp.eval_pure, PMF.pure_bind, fpakeOnInput,
    PAKEState.isCorrupt_setRecord, hp, hq, ne_partner, and_self, Option.map_some]

/-- **Honest mismatch key independence:** when both parties are honest and hold `fresh`,
uncompleted records for `sid` with distinct passwords `pwP ≠ pwQ`, completing `newKey` in either
order (with arbitrary `chosen₁, chosen₂`) and polling both parties delivers two independent keys
drawn from `sampleKey s.secParam`. -/
theorem fpake_honest_mismatch_keys_independent {Key : Type} (sampleKey : ℕ → ProbComp Key)
    (s : PAKEState Key) (sid : PAKESessionId) (p : Fin 2) {pwP pwQ : List Bool}
    (hne : pwP ≠ pwQ) (hp : s.isCorrupt p = false) (hq : s.isCorrupt (partner p) = false)
    (hrecP : s.getRecord p sid = some { password := pwP, status := .fresh, key := none })
    (hrecQ : s.getRecord (partner p) sid = some { password := pwQ, status := .fresh, key := none })
    (chosen₁ chosen₂ : Option Key) :
    (do
      let (_, s₁) ← fpakeOnBackdoor sampleKey (.newKey sid p chosen₁) s
      let (_, s₂) ← fpakeOnBackdoor sampleKey (.newKey sid (partner p) chosen₂) s₁
      return ((fpakeOnInput p (.poll sid) s₂).1,
        (fpakeOnInput (partner p) (.poll sid) s₂).1)).eval =
    (do
      let k₁ ← sampleKey s.secParam
      let k₂ ← sampleKey s.secParam
      return (some (PAKEOutput.key k₁), some (PAKEOutput.key k₂))).eval := by
  have hfp1 : s.freshPartnerKey p sid pwP = none := by
    simp only [PAKEState.freshPartnerKey, hq, hrecQ, beq_false_of_ne hne.symm, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte]
  simp only [fpakeOnBackdoor, hrecP, hfp1, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    bind_assoc, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure]
  congr 1
  funext k₁
  have hfp2 :
      (s.setRecord p sid { password := pwP, status := .fresh, key := some k₁ }).freshPartnerKey
        (partner p) sid pwQ = none := by
    simp only [PAKEState.freshPartnerKey, PAKEState.isCorrupt_setRecord, partner_partner, hp,
      PAKEState.getRecord_setRecord, and_self, Bool.false_eq_true, ↓reduceIte,
      beq_false_of_ne hne, Bool.and_false]
  simp only [PAKEState.getRecord_setRecord, partner_ne, false_and, ↓reduceIte, hrecQ,
    Option.isSome_none, Bool.false_eq_true, hfp2, PAKEState.secParam_setRecord,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  congr 1
  funext k₂
  simp only [fpakeOnInput, PAKEState.isCorrupt_setRecord, hp, hq, Bool.false_eq_true,
    PAKEState.getRecord_setRecord, ne_partner, false_and, and_self, ↓reduceIte, Option.map_some]

/-! ### Backdoor password hiding (without `testPwd`) -/

/-- Equivalence of `PAKEState` up to passwords and session keys: two states agree on `secParam`,
corruption flags, and every `(p, sid)` backdoor view `(status, completed)`. -/
structure PAKEState.ViewEquiv {Key : Type} (s₁ s₂ : PAKEState Key) : Prop where
  /-- Equal security parameter. -/
  secParam_eq : s₁.secParam = s₂.secParam
  /-- Equal party-0 corruption flag. -/
  corrupt0_eq : s₁.corrupt0 = s₂.corrupt0
  /-- Equal party-1 corruption flag. -/
  corrupt1_eq : s₁.corrupt1 = s₂.corrupt1
  /-- Identical backdoor views across all `(p, sid)`. -/
  view_eq : ∀ p sid, s₁.getView p sid = s₂.getView p sid

/-- Opening a session with two different passwords `pw₁` and `pw₂` preserves `ViewEquiv`. -/
theorem PAKEState.ViewEquiv.newSession {Key : Type} {s₁ s₂ : PAKEState Key}
    (heq : s₁.ViewEquiv s₂) (p : Fin 2) (sid : PAKESessionId) (pw₁ pw₂ : List Bool) :
    (fpakeOnInput p (.newSession sid pw₁) s₁).2.ViewEquiv
      (fpakeOnInput p (.newSession sid pw₂) s₂).2 := by
  have hcorr : s₁.isCorrupt p = s₂.isCorrupt p := by
    simp only [PAKEState.isCorrupt, heq.corrupt0_eq, heq.corrupt1_eq]
  dsimp only [fpakeOnInput]
  rw [hcorr]
  split_ifs
  · exact heq
  · have hview := heq.view_eq p sid
    simp only [PAKEState.getView] at hview
    cases h1 : s₁.getRecord p sid <;> cases h2 : s₂.getRecord p sid
    · refine ⟨heq.secParam_eq, heq.corrupt0_eq, heq.corrupt1_eq, fun p' sid' => ?_⟩
      simp only [PAKEState.getView, PAKEState.getRecord_setRecord]
      split_ifs
      · rfl
      · exact heq.view_eq p' sid'
    · simp [h1, h2] at hview
    · simp [h1, h2] at hview
    · exact heq

private theorem newKey_step_reply_and_view {Key : Type} (sampleKey : ℕ → ProbComp Key)
    (sid : PAKESessionId) (p : Fin 2) (chosenKey? : Option Key) (s : PAKEState Key) :
    ∃ r₀ : PAKEBackR,
      (∀ s', (r₀, s') ∈ (fpakeOnBackdoor sampleKey (.newKey sid p chosenKey?) s).eval.support →
        s'.getView p sid = (s.getView p sid).map (fun v => { v with completed := true })) ∧
      (∀ res ∈ (fpakeOnBackdoor sampleKey (.newKey sid p chosenKey?) s).eval.support,
        res.1 = r₀ ∧
        ∀ p' sid', (p' ≠ p ∨ sid' ≠ sid) → res.2.getView p' sid' = s.getView p' sid') ∧
      r₀ = .keyDelivered ((s.getView p sid).map (fun v => { v with completed := true })) := by
  refine ⟨.keyDelivered ((s.getView p sid).map (fun v => { v with completed := true })),
    ?_, ?_, rfl⟩
  · intro s' hs'
    simp only [fpakeOnBackdoor] at hs'
    cases hrec : s.getRecord p sid with
    | none =>
      supp_cases hs' [hrec]
      simp only [PAKEState.getView, hrec, Option.map_none]
    | some rec =>
      simp only [hrec] at hs'
      split_ifs at hs' with hdone
      · supp_cases hs'
        simp only [PAKEState.getView, hrec, Option.map_some, PAKEPartyRecord.toView, hdone]
      · generalize hfix :
            (match rec.status with
              | .compromised => chosenKey?
              | .interrupted => none
              | .fresh => s.freshPartnerKey p sid rec.password) = fk at hs'
        cases fk with
        | some k =>
          supp_cases hs'
          simp only [PAKEState.getView, PAKEState.getRecord_setRecord, and_self, ↓reduceIte,
            hrec, Option.map_some, PAKEPartyRecord.toView, Option.isSome_some]
        | none =>
          supp_cases hs' with ⟨k, _, _, rfl⟩
          simp only [PAKEState.getView, PAKEState.getRecord_setRecord, and_self, ↓reduceIte,
            hrec, Option.map_some, PAKEPartyRecord.toView, Option.isSome_some]
  · intro res hres
    simp only [fpakeOnBackdoor] at hres
    cases hrec : s.getRecord p sid with
    | none =>
      supp_cases hres [hrec]
      exact ⟨by simp [PAKEState.getView, hrec], fun _ _ _ => rfl⟩
    | some rec =>
      simp only [hrec] at hres
      split_ifs at hres with hdone
      · supp_cases hres
        exact ⟨by simp [PAKEState.getView, hrec, PAKEPartyRecord.toView, hdone], fun _ _ _ => rfl⟩
      · generalize hfix :
            (match rec.status with
              | .compromised => chosenKey?
              | .interrupted => none
              | .fresh => s.freshPartnerKey p sid rec.password) = fk at hres
        cases fk with
        | some k =>
          supp_cases hres
          refine ⟨by simp [PAKEState.getView, hrec, PAKEPartyRecord.toView], fun p' sid' hne => ?_⟩
          have hnot : ¬ (p' = p ∧ sid' = sid) := fun ⟨h1, h2⟩ => hne.elim (· h1) (· h2)
          simp only [PAKEState.getView, PAKEState.getRecord_setRecord, hnot, ↓reduceIte]
        | none =>
          supp_cases hres with ⟨k, _, rfl⟩
          refine ⟨by simp [PAKEState.getView, hrec, PAKEPartyRecord.toView], fun p' sid' hne => ?_⟩
          have hnot : ¬ (p' = p ∧ sid' = sid) := fun ⟨h1, h2⟩ => hne.elim (· h1) (· h2)
          simp only [PAKEState.getView, PAKEState.getRecord_setRecord, hnot, ↓reduceIte]

private theorem newKey_step_viewEquiv {Key : Type} (sampleKey : ℕ → ProbComp Key)
    (sid : PAKESessionId) (p : Fin 2) (chosenKey? : Option Key)
    {s₁ s₂ : PAKEState Key} (heq : s₁.ViewEquiv s₂)
    {res₁ res₂ : PAKEBackR × PAKEState Key}
    (h₁ : res₁ ∈ (fpakeOnBackdoor sampleKey (.newKey sid p chosenKey?) s₁).eval.support)
    (h₂ : res₂ ∈ (fpakeOnBackdoor sampleKey (.newKey sid p chosenKey?) s₂).eval.support) :
    res₁.1 = res₂.1 ∧ res₁.2.ViewEquiv res₂.2 := by
  rcases res₁ with ⟨a₁, s₁'⟩
  rcases res₂ with ⟨a₂, s₂'⟩
  obtain ⟨r₁, hv₁, hall₁, hr₁⟩ := newKey_step_reply_and_view sampleKey sid p chosenKey? s₁
  obtain ⟨r₂, hv₂, hall₂, hr₂⟩ := newKey_step_reply_and_view sampleKey sid p chosenKey? s₂
  obtain ⟨heq₁, hother₁⟩ := hall₁ (a₁, s₁') h₁
  obtain ⟨heq₂, hother₂⟩ := hall₂ (a₂, s₂') h₂
  dsimp only at heq₁ heq₂ hother₁ hother₂
  subst heq₁
  subst heq₂
  have hrEq : a₁ = a₂ := by rw [hr₁, hr₂, heq.view_eq p sid]
  have hrel₁ := pakeStepRel_onBackdoor sampleKey (.newKey sid p chosenKey?) s₁ h₁
  have hrel₂ := pakeStepRel_onBackdoor sampleKey (.newKey sid p chosenKey?) s₂ h₂
  refine ⟨hrEq,
    ⟨hrel₁.secParam_eq.trans (heq.secParam_eq.trans hrel₂.secParam_eq.symm),
     hrel₁.corrupt0_eq.trans (heq.corrupt0_eq.trans hrel₂.corrupt0_eq.symm),
     hrel₁.corrupt1_eq.trans (heq.corrupt1_eq.trans hrel₂.corrupt1_eq.symm),
     fun p' sid' => ?_⟩⟩
  by_cases h : p' = p ∧ sid' = sid
  · rcases h with ⟨rfl, rfl⟩
    rw [hv₁ s₁' h₁, hv₂ s₂' h₂, heq.view_eq p' sid']
  · have hne : p' ≠ p ∨ sid' ≠ sid := by
      by_cases hp : p' = p
      · exact Or.inr fun hs => h ⟨hp, hs⟩
      · exact Or.inl hp
    rw [hother₁ p' sid' hne, hother₂ p' sid' hne, heq.view_eq p' sid']

private theorem pmf_bind_eq_of_support_const {α β : Type} (μ₁ μ₂ : PMF α) (f : α → PMF β)
    (h : ∀ x ∈ μ₁.support, ∀ y ∈ μ₂.support, f x = f y) :
    μ₁.bind f = μ₂.bind f := by
  obtain ⟨x₀, hx₀⟩ := μ₁.support_nonempty
  obtain ⟨y₀, hy₀⟩ := μ₂.support_nonempty
  rw [Probability.PMF.bind_congr_on_support μ₁ f (fun _ => f y₀) (fun x hx => h x hx y₀ hy₀),
    PMF.bind_const,
    Probability.PMF.bind_congr_on_support μ₂ f (fun _ => f x₀) (fun y hy => (h x₀ hx₀ y hy).symm),
    PMF.bind_const, h x₀ hx₀ y₀ hy₀]

/-- **Backdoor password hiding:** without `testPwd`, the output distribution of any adaptive
probabilistic backdoor program `prog` interacting with `fpake` is identical across any two
`ViewEquiv` states — completely independent of the parties' passwords. -/
theorem fpake_backdoor_hides_password {Key α : Type} (sampleKey : ℕ → ProbComp Key)
    (prog : ProbOracleComp (netSpec (PAKEBackQ Key) PAKEBackR) α)
    (hno : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) (fun q => !q.isTestPwd)) prog)
    {s₁ s₂ : PAKEState Key} (heq : s₁.ViewEquiv s₂) :
    (ProbOracleComp.runWith (fun q s => (fpakeOnBackdoor sampleKey q s).eval) prog s₁).map
      Prod.fst =
    (ProbOracleComp.runWith (fun q s => (fpakeOnBackdoor sampleKey q s).eval) prog s₂).map
      Prod.fst := by
  induction prog using OracleComp.induction generalizing s₁ s₂ with
  | pure a => simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind] at hno ⊢
    obtain ⟨hq, hcont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hno
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind, PMF.map_bind, PMF.map_bind]
    rcases q with k | bq
    · have hq₁ := OracleComp.runWith_query
        (OracleComp.sumHandler (m := fun α => PAKEState Key → PMF (α × PAKEState Key))
          (fun n state => (ProbComp.unifOracle n).map (·, state))
          (fun q s => (fpakeOnBackdoor sampleKey q s).eval)) (Sum.inl k) s₁
      have hq₂ := OracleComp.runWith_query
        (OracleComp.sumHandler (m := fun α => PAKEState Key → PMF (α × PAKEState Key))
          (fun n state => (ProbComp.unifOracle n).map (·, state))
          (fun q s => (fpakeOnBackdoor sampleKey q s).eval)) (Sum.inl k) s₂
      change ((OracleComp.runWith _ (OracleComp.query (Sum.inl k)) s₁).bind _) =
        ((OracleComp.runWith _ (OracleComp.query (Sum.inl k)) s₂).bind _)
      rw [hq₁, hq₂]
      dsimp only [OracleComp.sumHandler]
      rw [PMF.bind_map, PMF.bind_map]
      congr 1
      funext a
      exact ih a (hcont a) heq
    · erw [ProbOracleComp.runWith_query, ProbOracleComp.runWith_query]
      cases bq with
      | readSession sid p =>
        simp only [fpakeOnBackdoor, ProbComp.eval_pure, PMF.pure_bind, heq.view_eq p sid]
        exact ih _ (hcont _) heq
      | testPwd sid p pw => simp at hq
      | newKey sid p chosenKey? =>
        refine pmf_bind_eq_of_support_const _ _ _ fun res₁ hres₁ res₂ hres₂ => ?_
        obtain ⟨hrEq, hvEq⟩ := newKey_step_viewEquiv sampleKey sid p chosenKey? heq hres₁ hres₂
        rw [hrEq]
        exact ih res₂.1 (hcont res₂.1) hvEq

/-! ### Finite non-vacuity and boundary witnesses -/

/-- Matching-password witness: both honest parties receive identical keys in `Fin 4`. -/
private example :
    let sid : PAKESessionId := ⟨[true, false]⟩
    let pw : List Bool := [true, true]
    let s₀ : PAKEState (Fin 4) := { secParam := 2, corrupt0 := false, corrupt1 := false }
    let s₁ := (fpakeOnInput 0 (.newSession sid pw) s₀).2
    let s₂ := (fpakeOnInput 1 (.newSession sid pw) s₁).2
    (do
      let (_, s₃) ← fpakeOnBackdoor (fun _ => ProbComp.unifFin 3) (.newKey sid 0 none) s₂
      let (_, s₄) ← fpakeOnBackdoor (fun _ => ProbComp.unifFin 3) (.newKey sid 1 none) s₃
      return ((fpakeOnInput 0 (.poll sid) s₄).1, (fpakeOnInput 1 (.poll sid) s₄).1)).eval =
    (do
      let k ← ProbComp.unifFin 3
      return (some (PAKEOutput.key k), some (PAKEOutput.key k))).eval := by
  intro sid pw s₀ s₁ s₂
  exact fpake_honest_fresh_key_agreement (fun _ => ProbComp.unifFin 3) s₂ sid 0 pw
    rfl rfl rfl rfl none none

/-- Mismatched-password witness: honest parties with distinct passwords receive independent keys. -/
private example :
    let sid : PAKESessionId := ⟨[false]⟩
    let s₀ : PAKEState (Fin 4) := { secParam := 2, corrupt0 := false, corrupt1 := false }
    let s₁ := (fpakeOnInput 0 (.newSession sid [true]) s₀).2
    let s₂ := (fpakeOnInput 1 (.newSession sid [false]) s₁).2
    (do
      let (_, s₃) ← fpakeOnBackdoor (fun _ => ProbComp.unifFin 3) (.newKey sid 0 none) s₂
      let (_, s₄) ← fpakeOnBackdoor (fun _ => ProbComp.unifFin 3) (.newKey sid 1 none) s₃
      return ((fpakeOnInput 0 (.poll sid) s₄).1, (fpakeOnInput 1 (.poll sid) s₄).1)).eval =
    (do
      let k₁ ← ProbComp.unifFin 3
      let k₂ ← ProbComp.unifFin 3
      return (some (PAKEOutput.key k₁), some (PAKEOutput.key k₂))).eval := by
  intro sid s₀ s₁ s₂
  exact fpake_honest_mismatch_keys_independent (fun _ => ProbComp.unifFin 3) s₂ sid 0
    (by decide) rfl rfl rfl rfl none none

/-- Single-guess `testPwd` boundary witness: a wrong first guess interrupts `(0, sid)` so a second
guess with the true password `[true]` still returns `false`. -/
private example :
    let sid : PAKESessionId := ⟨[true]⟩
    let s₀ : PAKEState (Fin 4) := { secParam := 2, corrupt0 := false, corrupt1 := false }
    let s₁ := (fpakeOnInput 0 (.newSession sid [true]) s₀).2
    let s₂ := s₁.setRecord 0 sid { password := [true], status := .interrupted, key := none }
    fpakeOnBackdoor (fun _ => ProbComp.unifFin 3) (.testPwd sid 0 [true]) s₂ =
      pure (.testResult false, s₂) := by
  intro sid s₀ s₁ s₂
  have h₁ : (PAKEBackR.testResult false, s₂) ∈
      (fpakeOnBackdoor (fun _ => ProbComp.unifFin 3) (.testPwd sid 0 [false]) s₁).eval.support := by
    simp [s₂, s₁, s₀, sid, fpakeOnBackdoor, fpakeOnInput, PAKEState.isCorrupt,
      PAKEState.getRecord, PAKEState.setRecord]
  have h₂ : ((), s₂) ∈ (Machine.closeEval
      ((corruptRouter ∅ ((fpake (fun _ => ProbComp.unifFin 3)).toProtocol 2 ∅)).runFrom
        (pure ()) s₂)).support := by
    erw [Machine.runFrom_pure, Machine.closeEval_pure]
    simp only [PMF.support_pure]
    rfl
  exact fpake_single_testPwd_per_session (fun _ => ProbComp.unifFin 3) 2 ∅ (pure ()) s₁ sid 0
    { password := [true] } rfl [false] h₁ h₂ [true]

/-- Backdoor password-hiding witness: starting `(0, sid)` with `[true]` vs `[false]` preserves
`ViewEquiv` and gives identical `readSession` output. -/
private example :
    let sid : PAKESessionId := ⟨[]⟩
    let s₀ : PAKEState (Fin 4) := { secParam := 2, corrupt0 := false, corrupt1 := false }
    let s₁ := (fpakeOnInput 0 (.newSession sid [true]) s₀).2
    let s₂ := (fpakeOnInput 0 (.newSession sid [false]) s₀).2
    (ProbOracleComp.runWith (fun q s => (fpakeOnBackdoor (fun _ => ProbComp.unifFin 3) q s).eval)
      (queryNet (.readSession sid 0)) s₁).map Prod.fst =
    (ProbOracleComp.runWith (fun q s => (fpakeOnBackdoor (fun _ => ProbComp.unifFin 3) q s).eval)
      (queryNet (.readSession sid 0)) s₂).map Prod.fst := by
  intro sid s₀ s₁ s₂
  have heq₀ : s₀.ViewEquiv s₀ := ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  exact fpake_backdoor_hides_password (fun _ => ProbComp.unifFin 3)
    (queryNet (.readSession sid 0)) (OracleComp.QueriesSatisfy.query rfl)
    (heq₀.newSession 0 sid [true] [false])

end Cslib.Crypto.Protocols.UC.PAKE
