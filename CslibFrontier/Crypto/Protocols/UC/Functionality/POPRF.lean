/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Execution
public import CslibFrontier.Crypto.Protocols.UC.Functionality.RandomOracle
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# Ideal UC Partially Oblivious Pseudorandom Function Functionality

This module defines the two-party ideal partially oblivious pseudorandom function (POPRF)
functionality `fpoprf` in `cslib-frontier`'s call-bounded, pull-based, static-corruption UC port
model (`CslibFrontier.Crypto.Protocols.UC.Execution`). Party `0 : Fin 2` is the server (key
holder) and party `1 : Fin 2` is the client (private input holder), while both parties share public
metadata `info : List Bool` on every evaluation.

This is an original library construction adapted from the partially oblivious PRF idealization of
Tyagi, Celi, Ristenpart, Sullivan, Tessaro, and Wood (`3HashTDH`, 2022, locator not verified) and
RFC 9497 mode `0x02` (`POPRF`, locator not verified), building on the ticketed UC OPRF framework
of [JareckiKiayiasKrawczykXu2016] (locator not verified) and [JareckiKiayiasKrawczyk2014]
(locator not verified), to this library's pull-based port model; it is not a literal transcription
of a published box. Key departures from textbook push-based ideal functionalities:

* *Two fixed parties, one session, one pending slot.* There are no session identifiers, no party
  identities beyond `0 : Fin 2` and `1 : Fin 2`, and at most one pending honest-client request at
  a time.
* *Static corruption only.* Corruption bits (`0 ∈ C`, `1 ∈ C`) are captured at `init κ C`.
* *Write-once public-key commitment (`committedKey`).* When server `0` is honest (`0 ∉ C`),
  `init κ C` draws `param ← gen κ` and `pk ← pkGen param` and commits `committedKey := some pk`.
  When server `0` is corrupted (`0 ∈ C`), `committedKey` starts as `none` and may be set once via
  backdoor `registerKey pk`; once set, `committedKey` never changes
  (`fpoprf_key_commitment_invariant`).
* *Public metadata `info` vs. private input `x`.* Every evaluation (`allow`, `serverEval`, `eval`,
  `offlineEval`, `offlineEvalForKey`) is parameterized by `info : List Bool`. Backdoor `status`
  returns `POPRFStatus`, which exposes `pendingInfo : Option (List Bool)` — the public `info` of
  any pending honest-client request — and **never** the client's private input `x`.
* *Per-`info` ticket authorization.* Server `0` calls `allow info`, incrementing the per-`info`
  ticket allowance `allowedCount info`. When `0 ∉ C`, each client evaluation for `info` consumes a
  ticket for that same `info`, maintaining `∀ info, usedCount info ≤ allowedCount info`
  (`fpoprf_perInfo_ticket_conservation`).
* *Corrupted-server offline evaluation.* When `0 ∈ C`, `deliver` evaluates the pending honest
  client exclusively under `(some pk, info, x)` for the single committed key
  `committedKey = some pk` (blocking if no key has been registered). `offlineEval info x` queries
  `T(some pk, info, x)` under `committedKey`, while `offlineEvalForKey pk info x` queries
  `T(some pk, info, x)` for an arbitrary key tag `pk` (disabled when `0 ∉ C`, allowing the
  simulator to keep pre-registration random-oracle queries consistent with a later
  `registerKey pk`).
* *Call-budget scope.* `fpoprf_polyBounded` bounds oracle and coin calls in the call-bounded UC
  layer, not Turing-machine runtime.

```text
┌────────────────────────────────────────────────────────────────────────────┐
│  Ideal Functionality F_poprf  (Server P₀, Client P₁; gen, pkGen, outBits) │
├────────────────────────────────────────────────────────────────────────────┤
│  Init(κ, C):   p ← gen κ                                                   │
│                ck ← if 0 ∈ C then none else some (← pkGen p)               │
│                allowedLog := []; usedLog := []; T := ∅                     │
│                                                                            │
│  Server P₀:                                                                │
│    params            ──▶  some (params p)                                  │
│    publicKey         ──▶  ck.map publicKey                                 │
│    allow info        ──▶  allowedLog := info :: allowedLog; returns none   │
│    serverEval info x ──▶  y ← lazy T(none, info, x); some (value y)        │
│                                                                            │
│  Client P₁:                                                                │
│    params               ──▶  some (params p)                               │
│    publicKey            ──▶  ck.map publicKey                              │
│    eval info x (1 ∉ C)  ──▶  if pending = none:                            │
│                                pending := some { info, input := x }        │
│                                ready := none                               │
│    eval info x (1 ∈ C)  ──▶  if 0 ∉ C ∧ usedCount info < allowedCount info:│
│                                usedLog := info :: usedLog                  │
│                                y ← lazy T(none, info, x); some (value y)   │
│    poll                 ──▶  ready.map value                               │
│                                                                            │
│  Backdoor (Adversary / Simulator):                                         │
│    status              ──▶  (param := p, committedKey := ck, allowedLog,   │
│                              pendingInfo := pending.map (·.info))          │
│    registerKey pk      ──▶  if 0 ∈ C ∧ ck = none: ck := some pk            │
│    deliver             ──▶  if pending = some { info, input := x }:        │
│                               if 0 ∈ C:                                    │
│                                 if ck = some pk:                           │
│                                   ready := some T(some pk, info, x)        │
│                               else if usedCount info < allowedCount info:  │
│                                 usedLog := info :: usedLog                 │
│                                 ready := some T(none, info, x)             │
│    offlineEval info x  ──▶  if 0 ∈ C ∧ ck = some pk:                       │
│                               some T(some pk, info, x)  else: none         │
│    offlineEvalForKey pk info x ──▶ if 0 ∈ C: some T(some pk, info, x)      │
│                                    else: none                              │
└────────────────────────────────────────────────────────────────────────────┘
```

## Main definitions

* `Cslib.Crypto.Protocols.UC.POPRF.POPRFInput`, `Cslib.Crypto.Protocols.UC.POPRF.POPRFOutput`,
  `Cslib.Crypto.Protocols.UC.POPRF.POPRFPending`, `Cslib.Crypto.Protocols.UC.POPRF.POPRFTableKey`,
  `Cslib.Crypto.Protocols.UC.POPRF.POPRFStatus`, `Cslib.Crypto.Protocols.UC.POPRF.POPRFBackQ`,
  `Cslib.Crypto.Protocols.UC.POPRF.POPRFBackR`, `Cslib.Crypto.Protocols.UC.POPRF.POPRFState`.
* `Cslib.Crypto.Protocols.UC.POPRF.evalTable`, `Cslib.Crypto.Protocols.UC.POPRF.fpoprfOnInput`,
  `Cslib.Crypto.Protocols.UC.POPRF.fpoprfOnBackdoor`, `Cslib.Crypto.Protocols.UC.POPRF.fpoprf`.
* `Cslib.Crypto.Protocols.UC.POPRF.POPRFState.PerInfoTicketInv`:
  `∀ info, s.usedCount info ≤ s.allowedCount info`.
* `Cslib.Crypto.Protocols.UC.POPRF.POPRFState.HonestTableInv`: when `s.serverCorrupt = false`,
  every entry in `s.table` has `keyTag = none`.

## Main results

* `Cslib.Crypto.Protocols.UC.POPRF.fpoprf_isBounded`,
  `Cslib.Crypto.Protocols.UC.POPRF.fpoprf_polyBounded`: call budgets.
* `Cslib.Crypto.Protocols.UC.POPRF.fpoprf_perInfo_ticket_conservation`: per-`info` ticket
  conservation `∀ info, usedCount info ≤ allowedCount info` across every reachable state.
* `Cslib.Crypto.Protocols.UC.POPRF.fpoprf_honestTable_invariant`: honest-server table-namespace
  isolation across every reachable state.
* `Cslib.Crypto.Protocols.UC.POPRF.fpoprf_key_commitment_invariant`: write-once immutability of
  `committedKey` once set.
* `Cslib.Crypto.Protocols.UC.POPRF.evalTable_info_domain_separation`,
  `Cslib.Crypto.Protocols.UC.POPRF.fpoprf_info_domain_separation`: distinct `info₁ ≠ info₂` index
  independent uniform PRF outputs.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC ideal functionalities.
* [S. Jarecki, A. Kiayias, H. Krawczyk, *Round-Optimal Password-Protected Secret Sharing and
  T-PAKE in the Password-Only Model*][JareckiKiayiasKrawczyk2014] (locator not verified):
  `2HashDH` OPRF background.
* [S. Jarecki, A. Kiayias, H. Krawczyk, J. Xu, *Highly-Efficient and Composable Password-Protected
  Secret Sharing (Or: How to Protect Your Bitcoin Wallet Online)*][JareckiKiayiasKrawczykXu2016]
  (locator not verified): ticketed UC OPRF framework.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 11.6.3 (pp. 454–456): OPRF background.
* Mathematical background context (locator not verified): N. Tyagi, S. Celi, T. Ristenpart,
  N. Sullivan, S. Tessaro, and C. A. Wood, *A Fast and Simple Partially Oblivious PRF, with
  Applications* (EUROCRYPT 2022, `3HashTDH`), and A. Davidson, A. Faz-Hernandez, N. Sullivan,
  and C. A. Wood, *Oblivious Pseudorandom Functions (OPRFs) Using Prime-Order Groups*, RFC 9497
  mode `0x02` (`POPRF`).
-/

public section

namespace Cslib.Crypto.Protocols.UC.POPRF

open Polynomial Probability
open Cslib.Crypto.Protocols.UC

/-- Party inputs to `fpoprf`: server `0` uses `params`/`publicKey`/`serverEval`/`allow`; client `1`
uses `params`/`publicKey`/`eval`/`poll`. -/
inductive POPRFInput : Type
  /-- Read the sampled public parameters. -/
  | params
  /-- Read the server's committed public key, if initialized or registered. -/
  | publicKey
  /-- Server `0` directly evaluates the honest PRF table on `(info, x)`. -/
  | serverEval (info : List Bool) (x : List Bool)
  /-- Server `0` authorizes one oblivious evaluation for public metadata `info`. -/
  | allow (info : List Bool)
  /-- Client `1` submits an oblivious evaluation request for `(info, x)`. -/
  | eval (info : List Bool) (x : List Bool)
  /-- Client `1` polls for the last delivered evaluation output. -/
  | poll
  deriving DecidableEq, Repr

/-- Party outputs of `fpoprf`. -/
inductive POPRFOutput (Param : Type) : Type
  /-- Public parameters sampled at initialization. -/
  | params (p : Param)
  /-- Server's committed public key. -/
  | publicKey (pk : List Bool)
  /-- PRF evaluation output digest. -/
  | value (y : ℕ)
  deriving DecidableEq, Repr

/-- Pending honest-client request stored inside `POPRFState`. -/
structure POPRFPending : Type where
  /-- Public metadata `info` visible to both server and backdoor status. -/
  info : List Bool
  /-- Private client input `x` hidden from the server and backdoor status. -/
  input : List Bool
  deriving DecidableEq, Repr

/-- Lazy random-function table index `(keyTag, info, input)` for `fpoprf`. `keyTag = none`
indexes the honest server's PRF table; `keyTag = some pk` indexes a corrupted-server key
namespace. -/
structure POPRFTableKey : Type where
  /-- `none` for honest server, `some pk` for corrupted-server public key `pk`. -/
  keyTag : Option (List Bool)
  /-- Public metadata `info`. -/
  info : List Bool
  /-- Client/server input `x`. -/
  input : List Bool
  deriving DecidableEq, Repr

/-- Backdoor-visible status of `fpoprf`; `pendingInfo` exposes ONLY the public metadata `info`,
never the client's private input `x`. -/
structure POPRFStatus (Param : Type) : Type where
  /-- Public parameters sampled at initialization. -/
  param : Param
  /-- Committed server public key (`some pk` once initialized or registered). -/
  committedKey : Option (List Bool)
  /-- Multiset log of authorized `info` values (`allowedCount info = allowedLog.count info`). -/
  allowedLog : List (List Bool)
  /-- Public metadata `info` of any pending honest-client request (never leaks private input). -/
  pendingInfo : Option (List Bool)
  deriving DecidableEq, Repr

/-- Per-`info` server ticket allowance extracted from `POPRFStatus`. -/
@[expose] def POPRFStatus.allowedCount {Param : Type} (st : POPRFStatus Param)
    (info : List Bool) : ℕ :=
  st.allowedLog.count info

/-- Backdoor queries of `fpoprf`. -/
inductive POPRFBackQ : Type
  /-- Read `POPRFStatus`. -/
  | status
  /-- Corrupted server (`0 ∈ C`) registers its committed public key once (write-once). -/
  | registerKey (pk : List Bool)
  /-- Deliver a pending honest-client request under the honest table (`0 ∉ C`) or the single
  committed key `committedKey` (`0 ∈ C`). -/
  | deliver
  /-- Corrupted-server offline evaluation of `T(some pk, info, x)` under `committedKey = some pk`
  (always `none` when `0 ∉ C` or before `registerKey`). -/
  | offlineEval (info : List Bool) (x : List Bool)
  /-- Corrupted-server offline evaluation of `T(some pk, info, x)` under an explicit key tag `pk`
  (always `none` when `0 ∉ C`). -/
  | offlineEvalForKey (pk : List Bool) (info : List Bool) (x : List Bool)
  deriving DecidableEq, Repr

/-- Backdoor replies of `fpoprf`. -/
inductive POPRFBackR (Param : Type) : Type
  /-- Current status summary. -/
  | status (st : POPRFStatus Param)
  /-- Result of an `offlineEval` or `offlineEvalForKey` query. -/
  | evalResult (val : Option ℕ)
  deriving DecidableEq, Repr

/-- Private state of `fpoprf`. Entries with `keyTag = none` belong to the honest server's PRF
table; entries with `keyTag = some pk` belong to corrupted-server key namespaces. -/
structure POPRFState (Param : Type) : Type where
  /-- Security parameter captured at initialization. -/
  secParam : ℕ
  /-- Public parameters sampled at initialization. -/
  param : Param
  /-- Whether server `0` is statically corrupted (`0 ∈ C`). -/
  serverCorrupt : Bool
  /-- Whether client `1` is statically corrupted (`1 ∈ C`). -/
  clientCorrupt : Bool
  /-- Server's committed public key (sampled at init if `0 ∉ C`; write-once via `registerKey`
  if `0 ∈ C`). -/
  committedKey : Option (List Bool) := none
  /-- Log of server-authorized metadata strings. -/
  allowedLog : List (List Bool) := []
  /-- Log of honest-server tickets consumed by client evaluations. -/
  usedLog : List (List Bool) := []
  /-- Pending honest-client request awaiting backdoor delivery. -/
  pending : Option POPRFPending := none
  /-- Most recently delivered output ready for `poll`. -/
  ready : Option ℕ := none
  /-- Lazy random-function cache indexed by `(keyTag, info, input)`. -/
  table : List (POPRFTableKey × ℕ) := []
  deriving DecidableEq, Repr

/-- Number of evaluations authorized by server `0` for metadata `info`. -/
@[expose] def POPRFState.allowedCount {Param : Type} (s : POPRFState Param)
    (info : List Bool) : ℕ :=
  s.allowedLog.count info

/-- Number of honest-server tickets consumed for metadata `info`. -/
@[expose] def POPRFState.usedCount {Param : Type} (s : POPRFState Param)
    (info : List Bool) : ℕ :=
  s.usedLog.count info

/-- Backdoor-visible status summary of `POPRFState` (exposes `pendingInfo`, never `input`). -/
@[expose] def POPRFState.toStatus {Param : Type} (s : POPRFState Param) : POPRFStatus Param :=
  { param := s.param
    committedKey := s.committedKey
    allowedLog := s.allowedLog
    pendingInfo := s.pending.map (·.info) }

/-- Per-`info` ticket conservation invariant: `∀ info, s.usedCount info ≤ s.allowedCount info`. -/
@[expose] def POPRFState.PerInfoTicketInv {Param : Type} (s : POPRFState Param) : Prop :=
  ∀ info : List Bool, s.usedCount info ≤ s.allowedCount info

/-- Honest-server table-namespace invariant: when `s.serverCorrupt = false`, every entry in
`s.table` has `keyTag = none`. -/
@[expose] def POPRFState.HonestTableInv {Param : Type} (s : POPRFState Param) : Prop :=
  s.serverCorrupt = false → ∀ k y, (k, y) ∈ s.table → k.keyTag = none

/-- Evaluate the lazy PRF table of `fpoprf` at `key : POPRFTableKey` by delegating to
`evalRandomOracle` with `dyadicSample`. -/
@[expose] def evalTable {Param : Type} (outBits : ℕ → ℕ)
    (key : POPRFTableKey) (s : POPRFState Param) :
    ProbComp (ℕ × POPRFState Param) := do
  let (y, ro') ← (evalRandomOracle (fun κ _ => dyadicSample outBits κ) key).run
    { secParam := s.secParam, cache := s.table }
  return (y, { s with table := ro'.cache })

/-- Party-port transition of `fpoprf`. -/
@[expose] def fpoprfOnInput {Param : Type} (outBits : ℕ → ℕ)
    (i : Fin 2) (x : POPRFInput) (s : POPRFState Param) :
    ProbComp (Option (POPRFOutput Param) × POPRFState Param) :=
  if i = 0 then
    match x with
    | .params => pure (some (.params s.param), s)
    | .publicKey => pure (s.committedKey.map .publicKey, s)
    | .allow info => pure (none, { s with allowedLog := info :: s.allowedLog })
    | .serverEval info inp => do
      let (y, s') ← evalTable outBits { keyTag := none, info := info, input := inp } s
      return (some (.value y), s')
    | .eval _ _ | .poll => pure (none, s)
  else
    match x with
    | .params => pure (some (.params s.param), s)
    | .publicKey => pure (s.committedKey.map .publicKey, s)
    | .eval info inp =>
      if s.clientCorrupt then
        if !s.serverCorrupt ∧ s.usedCount info < s.allowedCount info then do
          let (y, s') ← evalTable outBits { keyTag := none, info := info, input := inp }
            { s with usedLog := info :: s.usedLog }
          return (some (.value y), s')
        else pure (none, s)
      else
        match s.pending with
        | none =>
          pure (none, { s with pending := some { info := info, input := inp }, ready := none })
        | some _ => pure (none, s)
    | .poll => pure (s.ready.map .value, s)
    | .serverEval _ _ | .allow _ => pure (none, s)

/-- Backdoor transition of `fpoprf`. -/
@[expose] def fpoprfOnBackdoor {Param : Type} (outBits : ℕ → ℕ)
    (q : POPRFBackQ) (s : POPRFState Param) :
    ProbComp (POPRFBackR Param × POPRFState Param) :=
  match q with
  | .status => pure (.status s.toStatus, s)
  | .registerKey pk =>
    if s.serverCorrupt && s.committedKey.isNone then
      let s' := { s with committedKey := some pk }
      pure (.status s'.toStatus, s')
    else pure (.status s.toStatus, s)
  | .deliver =>
    match s.pending with
    | none => pure (.status s.toStatus, s)
    | some pend =>
      if s.serverCorrupt then
        match s.committedKey with
        | none => pure (.status s.toStatus, s)
        | some pk => do
          let (y, s') ← evalTable outBits
            { keyTag := some pk, info := pend.info, input := pend.input }
            { s with pending := none }
          let s₂ := { s' with ready := some y }
          return (.status s₂.toStatus, s₂)
      else if s.usedCount pend.info < s.allowedCount pend.info then do
        let (y, s') ← evalTable outBits
          { keyTag := none, info := pend.info, input := pend.input }
          { s with pending := none, usedLog := pend.info :: s.usedLog }
        let s₂ := { s' with ready := some y }
        return (.status s₂.toStatus, s₂)
      else pure (.status s.toStatus, s)
  | .offlineEval info inp =>
    if s.serverCorrupt then
      match s.committedKey with
      | none => pure (.evalResult none, s)
      | some pk => do
        let (y, s') ← evalTable outBits { keyTag := some pk, info := info, input := inp } s
        return (.evalResult (some y), s')
    else pure (.evalResult none, s)
  | .offlineEvalForKey pk info inp =>
    if s.serverCorrupt then do
      let (y, s') ← evalTable outBits { keyTag := some pk, info := info, input := inp } s
      return (.evalResult (some y), s')
    else pure (.evalResult none, s)

/-- Ideal two-party POPRF functionality `fpoprf` with setup sampler `gen`, honest public-key
sampler `pkGen`, and digest bit-length `outBits`. -/
@[expose] def fpoprf {Param : Type} (gen : ℕ → ProbComp Param)
    (pkGen : Param → ProbComp (List Bool)) (outBits : ℕ → ℕ) :
    IdealFunctionality 2 POPRFInput (POPRFOutput Param) POPRFBackQ (POPRFBackR Param) where
  State := POPRFState Param
  init κ C := do
    let p ← gen κ
    let sc := decide ((0 : Fin 2) ∈ C)
    let ck ← if sc then pure none else (do
      let pk ← pkGen p
      return some pk)
    return {
      secParam := κ, param := p, committedKey := ck,
      serverCorrupt := sc, clientCorrupt := decide ((1 : Fin 2) ∈ C)
    }
  onInput i x s := fpoprfOnInput outBits i x s
  onBackdoor q s := fpoprfOnBackdoor outBits q s

/-! ### Call budgets -/

private theorem evalTable_isQueryBounded {Param : Type} (outBits : ℕ → ℕ)
    (key : POPRFTableKey) (s : POPRFState Param) :
    (evalTable outBits key s).IsQueryBounded 1 :=
  (evalRandomOracle_isQueryBounded (fun κ _ => dyadicSample_isQueryBounded outBits κ)
    key { secParam := s.secParam, cache := s.table }).bind_pure

/-- `fpoprf gen pkGen outBits` has per-activation call bound `max (Bgen + Bpk) 1` when `gen κ`
uses `≤ Bgen` calls and `pkGen p` uses `≤ Bpk` calls. -/
theorem fpoprf_isBounded {Param : Type} {gen : ℕ → ProbComp Param}
    {pkGen : Param → ProbComp (List Bool)} {outBits : ℕ → ℕ} {Bgen Bpk : ℕ}
    (κ : ℕ) (C : Finset (Fin 2)) (hgen : (gen κ).IsQueryBounded Bgen)
    (hpk : ∀ p, (pkGen p).IsQueryBounded Bpk) :
    ((fpoprf gen pkGen outBits).toProtocol κ C).IsBounded (max (Bgen + Bpk) 1) := by
  refine ⟨(hgen.bind fun p => ?_).mono (le_max_left (Bgen + Bpk) 1), fun q s => ?_⟩
  · by_cases h0 : (0 : Fin 2) ∈ C
    · simp only [h0, decide_true, ↓reduceIte]
      exact (OracleComp.IsCostBounded.pure _ 0).bind_pure.mono (Nat.zero_le Bpk)
    · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact (hpk p).bind_pure.bind_pure
  · rcases q with ⟨i, x⟩ | q
    · refine (Machine.isQueryBounded_sample (program := fpoprfOnInput outBits i x s) ?_).mono
        (le_max_right (Bgen + Bpk) 1)
      by_cases hi : i = 0 <;> simp only [fpoprfOnInput, hi, ↓reduceIte]
      · cases x
        all_goals
          first | exact (evalTable_isQueryBounded ..).bind_pure | exact .pure _ 1
      · cases x
        all_goals try exact .pure _ 1
        dsimp only; split_ifs
        · exact (evalTable_isQueryBounded ..).bind_pure
        · exact .pure _ 1
        · cases s.pending <;> exact .pure _ 1
    · refine (Machine.isQueryBounded_sample (program := fpoprfOnBackdoor outBits q s) ?_).mono
        (le_max_right (Bgen + Bpk) 1)
      cases q with
      | status => exact .pure _ 1
      | registerKey pk =>
        dsimp only [fpoprfOnBackdoor]; split_ifs <;> exact .pure _ 1
      | deliver =>
        dsimp only [fpoprfOnBackdoor]
        cases s.pending with
        | none => exact .pure _ 1
        | some pend =>
          dsimp only; split_ifs
          · cases s.committedKey with
            | none => exact .pure _ 1
            | some _ => exact (evalTable_isQueryBounded ..).bind_pure
          · exact (evalTable_isQueryBounded ..).bind_pure
          · exact .pure _ 1
      | offlineEval info inp =>
        dsimp only [fpoprfOnBackdoor]; split_ifs
        · cases s.committedKey with
          | none => exact .pure _ 1
          | some _ => exact (evalTable_isQueryBounded ..).bind_pure
        · exact .pure _ 1
      | offlineEvalForKey pk info inp =>
        dsimp only [fpoprfOnBackdoor]; split_ifs
        · exact (evalTable_isQueryBounded ..).bind_pure
        · exact .pure _ 1

/-- `fpoprf gen pkGen outBits` has polynomial call budget `pGen + Polynomial.C (Bpk + 1)` when
`gen` has budget `pGen` and `pkGen` has constant call bound `Bpk`. -/
theorem fpoprf_polyBounded {Param : Type} {gen : ℕ → ProbComp Param}
    {pkGen : Param → ProbComp (List Bool)} {outBits : ℕ → ℕ}
    {pGen : Polynomial ℕ} {Bpk : ℕ}
    (hgen : ∀ κ, (gen κ).IsQueryBounded (pGen.eval κ))
    (hpk : ∀ p, (pkGen p).IsQueryBounded Bpk) :
    (fpoprf gen pkGen outBits).toProtocol.PolyBounded (pGen + Polynomial.C (Bpk + 1)) :=
  fun κ C => by
    rw [Polynomial.eval_add, Polynomial.eval_C]
    exact (fpoprf_isBounded κ C (hgen κ) hpk).mono (by omega)

/-! ### Table consistency, domain separation, and execution invariants -/

/-- Two consecutive evaluations of `evalTable` at the same `key` return identical digests and
sample at most once, derived from `evalRandomOracle_repeat`. -/
theorem evalTable_repeat {Param : Type} (outBits : ℕ → ℕ)
    (key : POPRFTableKey) (s : POPRFState Param) :
    (do let (y₁, s₁) ← evalTable outBits key s; let (y₂, s₂) ← evalTable outBits key s₁
        return ((y₁, y₂), s₂)).eval =
    (do let (y, s₁) ← evalTable outBits key s; return ((y, y), s₁)).eval := by
  let sample : ℕ → POPRFTableKey → ProbComp ℕ := fun κ _ => dyadicSample outBits κ
  let ro₀ : RandomOracleState POPRFTableKey ℕ := { secParam := s.secParam, cache := s.table }
  have hstep :
      (do let (y₁, s₁) ← evalTable outBits key s; let (y₂, s₂) ← evalTable outBits key s₁
          return ((y₁, y₂), s₂)).eval =
      ((do let (y₁, ro₁) ← (evalRandomOracle sample key).run ro₀
           let (y₂, ro₂) ← (evalRandomOracle sample key).run ro₁
           return ((y₁, y₂), ro₂)).eval).map
        fun (p, (ro₂ : RandomOracleState POPRFTableKey ℕ)) =>
          (p, { s with table := ro₂.cache }) := by
    uc_norm [evalTable, sample, ro₀]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨_, ro₁⟩ hmem => ?_
    have hsec := evalRandomOracle_secParam_eq sample key ro₀ hmem
    rcases ro₁ with ⟨sec, cache⟩
    dsimp only at hsec; subst hsec; rfl
  rw [hstep, evalRandomOracle_repeat sample key ro₀]
  uc_norm [evalTable, sample, ro₀]

private theorem evalTable_mem_support_entries {Param : Type} (outBits : ℕ → ℕ)
    (key : POPRFTableKey) (s : POPRFState Param) {y : ℕ} {s' : POPRFState Param}
    (h : (y, s') ∈ (evalTable outBits key s).eval.support) :
    s' = s ∨ s' = { s with table := (key, y) :: s.table } := by
  simp only [evalTable, evalRandomOracle, StateT.run, bind_assoc, pure_bind] at h
  cases hlk : s.table.lookup key with
  | some v =>
    supp_cases h [memoize_of_some _ _ _ _ hlk, pure_bind]
    exact Or.inl rfl
  | none =>
    supp_cases h [memoize_of_none _ _ _ hlk, bind_assoc, pure_bind]
    exact Or.inr rfl

/-- Every outcome in `(evalTable outBits key s).eval.support` changes only `s.table`. -/
theorem evalTable_mem_support {Param : Type} (outBits : ℕ → ℕ)
    (key : POPRFTableKey) (s : POPRFState Param) {y : ℕ} {s' : POPRFState Param}
    (h : (y, s') ∈ (evalTable outBits key s).eval.support) :
    ∃ table', s' = { s with table := table' } :=
  (evalTable_mem_support_entries outBits key s h).elim
    (fun heq => ⟨s.table, heq⟩) (fun heq => ⟨(key, y) :: s.table, heq⟩)

/-- **Table-level `info` domain separation:** when `info₁ ≠ info₂` and `(keyTag, info₂, x₂)` is
not yet cached, evaluating `(keyTag, info₁, x₁)` followed by `(keyTag, info₂, x₂)` yields an
independent fresh `dyadicSample` for the second digest. -/
theorem evalTable_info_domain_separation {Param : Type} (outBits : ℕ → ℕ)
    (keyTag : Option (List Bool)) {info₁ info₂ : List Bool} (hne : info₁ ≠ info₂)
    (x₁ x₂ : List Bool) (s : POPRFState Param)
    (hfresh : s.table.lookup { keyTag := keyTag, info := info₂, input := x₂ } = none) :
    (do
      let (y₁, s₁) ← evalTable outBits { keyTag := keyTag, info := info₁, input := x₁ } s
      let (y₂, _) ← evalTable outBits { keyTag := keyTag, info := info₂, input := x₂ } s₁
      return (y₁, y₂)).eval =
    (do
      let (y₁, _) ← evalTable outBits { keyTag := keyTag, info := info₁, input := x₁ } s
      let y₂ ← dyadicSample outBits s.secParam
      return (y₁, y₂)).eval := by
  let k₁ : POPRFTableKey := { keyTag := keyTag, info := info₁, input := x₁ }
  let k₂ : POPRFTableKey := { keyTag := keyTag, info := info₂, input := x₂ }
  have hk : k₂ ≠ k₁ := fun h => hne (congrArg POPRFTableKey.info h).symm
  have hbeq : (k₂ == k₁) = false := beq_false_of_ne hk
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨y₁, s₁⟩ hmem => ?_
  have hlk : s₁.table.lookup k₂ = none ∧ s₁.secParam = s.secParam := by
    rcases evalTable_mem_support_entries outBits k₁ s hmem with rfl | rfl
    · exact ⟨hfresh, rfl⟩
    · exact ⟨by simp only [List.lookup, hbeq]; exact hfresh, rfl⟩
  dsimp only [k₂] at hlk
  simp only [evalTable, evalRandomOracle, StateT.run, bind_assoc, pure_bind]
  rw [memoize_of_none _ _ _ hlk.1, hlk.2]
  simp only [bind_assoc, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
    PMF.pure_bind]

/-- **Functionality-level `info` domain separation:** evaluating the same input `x` under two
distinct public metadata values `info₁ ≠ info₂` (when neither is cached) returns two independent
uniform `outBits`-bit digests. -/
theorem fpoprf_info_domain_separation {Param : Type} (outBits : ℕ → ℕ)
    {info₁ info₂ : List Bool} (hne : info₁ ≠ info₂) (x : List Bool) (s : POPRFState Param)
    (hfresh₁ : s.table.lookup { keyTag := none, info := info₁, input := x } = none)
    (hfresh₂ : s.table.lookup { keyTag := none, info := info₂, input := x } = none) :
    (do
      let (out₁, s₁) ← fpoprfOnInput outBits 0 (.serverEval info₁ x) s
      let (out₂, _) ← fpoprfOnInput outBits 0 (.serverEval info₂ x) s₁
      return (out₁, out₂)).eval =
    (do
      let y₁ ← dyadicSample outBits s.secParam
      let y₂ ← dyadicSample outBits s.secParam
      return (some (POPRFOutput.value y₁), some (POPRFOutput.value y₂))).eval := by
  let f : ℕ × ℕ → Option (POPRFOutput Param) × Option (POPRFOutput Param) :=
    fun p => (some (.value p.1), some (.value p.2))
  have hsep := evalTable_info_domain_separation outBits none hne x x s hfresh₂
  have hmap := congrArg (PMF.map f) hsep
  have h1 :
      (evalTable outBits { keyTag := none, info := info₁, input := x } s).eval.map Prod.fst =
        (dyadicSample outBits s.secParam).eval := by
    simp only [evalTable, evalRandomOracle, StateT.run, memoize_of_none _ _ _ hfresh₁,
      bind_assoc, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
      PMF.pure_map, PMF.bind_pure]
  simp only [fpoprfOnInput, ↓reduceIte, bind_assoc, pure_bind, ProbComp.eval_bind,
    ProbComp.eval_pure]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, f] at hmap
  rw [hmap]
  change ((evalTable outBits { keyTag := none, info := info₁, input := x } s).eval.bind fun a =>
    (dyadicSample outBits s.secParam).eval.bind fun y₂ =>
      PMF.pure (f (a.1, y₂))) = _
  have hbind :
      ((evalTable outBits { keyTag := none, info := info₁, input := x } s).eval.bind fun a =>
        (dyadicSample outBits s.secParam).eval.bind fun y₂ => PMF.pure (f (a.1, y₂))) =
      (((evalTable outBits { keyTag := none, info := info₁, input := x } s).eval.map Prod.fst).bind
        fun y₁ => (dyadicSample outBits s.secParam).eval.bind fun y₂ => PMF.pure (f (y₁, y₂))) := by
    rw [PMF.bind_map]
    rfl
  rw [hbind, h1]

/-- Any predicate `P` on `POPRFState Param` closed under ticket increments, ticket consumption,
key registration, slot updates, and `evalTable` evaluation is preserved by `fpoprfOnInput`. -/
theorem fpoprfOnInput_inv {Param : Type} (outBits : ℕ → ℕ) (P : POPRFState Param → Prop)
    (hallow : ∀ s info, P s → P { s with allowedLog := info :: s.allowedLog })
    (huse : ∀ s info, P s → s.usedCount info < s.allowedCount info →
      P { s with usedLog := info :: s.usedLog })
    (hslot : ∀ s p r, P s → P { s with pending := p, ready := r })
    (htab : ∀ s key y s', P s → (s.serverCorrupt = false → key.keyTag = none) →
      (y, s') ∈ (evalTable outBits key s).eval.support → P s')
    (i : Fin 2) (x : POPRFInput) (s : POPRFState Param) (hs : P s)
    {out : Option (POPRFOutput Param)} {s' : POPRFState Param}
    (h : (out, s') ∈ (fpoprfOnInput outBits i x s).eval.support) : P s' := by
  by_cases hi : i = 0 <;> simp only [fpoprfOnInput, hi, ↓reduceIte] at h
  · cases x <;>
      · supp_cases h
        first | exact hs | exact hallow s _ hs | exact htab s _ _ _ hs (fun _ => rfl) ‹_›
  · cases x with
    | eval info inp =>
      supp_cases h [apply_ite ProbComp.eval]
        with ⟨-, ⟨⟨-, hlt⟩, ⟨_, _⟩, hmem, -, rfl⟩ | ⟨-, -, rfl⟩⟩ | ⟨-, hp'⟩
      · exact htab _ _ _ _ (huse s info hs hlt) (fun _ => rfl) hmem
      · exact hs
      · cases hp : s.pending <;>
          · supp_cases hp' [hp]
            first | exact hslot s _ none hs | exact hs
    | _ =>
      supp_cases h
      exact hs

/-- Any predicate `P` on `POPRFState Param` closed under key registration, ticket consumption,
slot updates, and `evalTable` evaluation is preserved by `fpoprfOnBackdoor`. -/
theorem fpoprfOnBackdoor_inv {Param : Type} (outBits : ℕ → ℕ) (P : POPRFState Param → Prop)
    (hreg : ∀ s pk, P s → s.serverCorrupt = true → s.committedKey = none →
      P { s with committedKey := some pk })
    (huse : ∀ s info, P s → s.usedCount info < s.allowedCount info →
      P { s with usedLog := info :: s.usedLog })
    (hslot : ∀ s p r, P s → P { s with pending := p, ready := r })
    (htab : ∀ s key y s', P s → (s.serverCorrupt = false → key.keyTag = none) →
      (y, s') ∈ (evalTable outBits key s).eval.support → P s')
    (q : POPRFBackQ) (s : POPRFState Param) (hs : P s)
    {out : POPRFBackR Param} {s' : POPRFState Param}
    (h : (out, s') ∈ (fpoprfOnBackdoor outBits q s).eval.support) : P s' := by
  cases q with
  | status =>
    supp_cases h [fpoprfOnBackdoor]
    exact hs
  | registerKey pk =>
    dsimp only [fpoprfOnBackdoor] at h
    split_ifs at h with hcond
    · supp_cases h
      rw [Bool.and_eq_true, Option.isNone_iff_eq_none] at hcond
      exact hreg s pk hs hcond.1 hcond.2
    · supp_cases h
      exact hs
  | deliver =>
    dsimp only [fpoprfOnBackdoor] at h
    cases hp : s.pending with
    | none =>
      supp_cases h [hp]
      exact hs
    | some pend =>
      simp only [hp] at h
      split_ifs at h with hsc hlt
      · cases hck : s.committedKey with
        | none =>
          supp_cases h [hck]
          exact hs
        | some pk =>
          simp only [hck] at h
          supp_cases h with ⟨⟨y, s₁⟩, hmem, -, rfl⟩
          have hmem' : (y, s₁) ∈ (evalTable outBits
              { keyTag := some pk, info := pend.info, input := pend.input }
              { s with pending := none }).eval.support := by
            simpa only [hck] using hmem
          have hs₁ := htab { s with pending := none }
            { keyTag := some pk, info := pend.info, input := pend.input } y s₁
            (hslot s none s.ready hs) (fun hsf => by simp [hsc] at hsf) hmem'
          exact hslot s₁ s₁.pending (some y) hs₁
      · supp_cases h with ⟨⟨y, s₁⟩, hmem, -, rfl⟩
        have hs₁ := htab { s with pending := none, usedLog := pend.info :: s.usedLog }
          { keyTag := none, info := pend.info, input := pend.input } y s₁
          (hslot { s with usedLog := pend.info :: s.usedLog } none s.ready
            (huse s pend.info hs hlt))
          (fun _ => rfl) hmem
        exact hslot s₁ s₁.pending (some y) hs₁
      · supp_cases h
        exact hs
  | offlineEval info inp =>
    dsimp only [fpoprfOnBackdoor] at h
    split_ifs at h with hsc
    · cases hck : s.committedKey with
      | none =>
        supp_cases h [hck]
        exact hs
      | some pk =>
        simp only [hck] at h
        supp_cases h with ⟨⟨y, s₁⟩, hmem, -, rfl⟩
        exact htab s { keyTag := some pk, info := info, input := inp } y s' hs
          (fun hsf => by simp [hsc] at hsf) hmem
    · supp_cases h
      exact hs
  | offlineEvalForKey pk info inp =>
    dsimp only [fpoprfOnBackdoor] at h
    split_ifs at h with hsc
    · supp_cases h with ⟨⟨y, s₁⟩, hmem, -, rfl⟩
      exact htab s { keyTag := some pk, info := info, input := inp } y s' hs
        (fun hsf => by simp [hsc] at hsf) hmem
    · supp_cases h
      exact hs

private theorem fpoprf_runFrom_inv {Param : Type} (gen : ℕ → ProbComp Param)
    (pkGen : Param → ProbComp (List Bool)) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (P : POPRFState Param → Prop)
    (hallow : ∀ s info, P s → P { s with allowedLog := info :: s.allowedLog })
    (hreg : ∀ s pk, P s → s.serverCorrupt = true → s.committedKey = none →
      P { s with committedKey := some pk })
    (huse : ∀ s info, P s → s.usedCount info < s.allowedCount info →
      P { s with usedLog := info :: s.usedLog })
    (hslot : ∀ s p r, P s → P { s with pending := p, ready := r })
    (htab : ∀ s key y s', P s → (s.serverCorrupt = false → key.keyTag = none) →
      (y, s') ∈ (evalTable outBits key s).eval.support → P s')
    {α : Type}
    (prog : ProbOracleComp
      (execSpec 2 POPRFInput (POPRFOutput Param)
        (RoutedNetQ 2 POPRFInput POPRFBackQ) (RoutedNetR (POPRFOutput Param) (POPRFBackR Param))) α)
    (s₀ : POPRFState Param) (hs₀ : P s₀) (a : α) (s' : POPRFState Param)
    (h : (a, s') ∈
      (Machine.closeEval
        ((corruptRouter C ((fpoprf gen pkGen outBits).toProtocol κ C)).runFrom prog s₀)).support) :
    P s' := by
  have hstep : ∀ q (s₁ : POPRFState Param) (y : _ × POPRFState Param),
      y ∈ (Machine.closeEval
        ((((fpoprf gen pkGen outBits).toProtocol κ C).handle q).run s₁)).support →
      P s₁ → P y.2 := by
    rintro (⟨i, x⟩ | q) s₁ ⟨out, s₂⟩ hy hs₁
    · change (out, s₂) ∈ (Machine.closeEval
        (ProbOracleComp.sample (fpoprfOnInput outBits i x s₁))).support at hy
      rw [Machine.closeEval_sample] at hy
      exact fpoprfOnInput_inv outBits P hallow huse hslot htab i x s₁ hs₁ hy
    · change (out, s₂) ∈ (Machine.closeEval
        (ProbOracleComp.sample (fpoprfOnBackdoor outBits q s₁))).support at hy
      rw [Machine.closeEval_sample] at hy
      exact fpoprfOnBackdoor_inv outBits P hreg huse hslot htab q s₁ hs₁ hy
  exact corruptRouter_invariant_of_mem_support_runFrom C ((fpoprf gen pkGen outBits).toProtocol κ C)
    (fun s₁ s₂ => P s₁ → P s₂)
    (fun _ h => h) (fun h12 h23 h1 => h23 (h12 h1)) hstep prog s₀ h hs₀

/-- **Per-`info` ticket conservation:** `∀ info, usedCount info ≤ allowedCount info` holds across
every reachable state of any execution against `fpoprf`. -/
theorem fpoprf_perInfo_ticket_conservation {Param : Type} (gen : ℕ → ProbComp Param)
    (pkGen : Param → ProbComp (List Bool)) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) {α : Type}
    (prog : ProbOracleComp
      (execSpec 2 POPRFInput (POPRFOutput Param)
        (RoutedNetQ 2 POPRFInput POPRFBackQ) (RoutedNetR (POPRFOutput Param) (POPRFBackR Param))) α)
    (s₀ : POPRFState Param) (hs₀ : s₀.PerInfoTicketInv) (a : α) (s' : POPRFState Param)
    (h : (a, s') ∈
      (Machine.closeEval
        ((corruptRouter C ((fpoprf gen pkGen outBits).toProtocol κ C)).runFrom prog s₀)).support) :
    s'.PerInfoTicketInv :=
  fpoprf_runFrom_inv gen pkGen outBits κ C POPRFState.PerInfoTicketInv
    (fun s info ht info' => by
      have hle := ht info'
      simp only [POPRFState.usedCount, POPRFState.allowedCount, List.count_cons] at hle ⊢
      split_ifs <;> omega)
    (fun _ _ ht _ _ => ht)
    (fun s info ht hlt info' => by
      simp only [POPRFState.usedCount, POPRFState.allowedCount, List.count_cons]
      by_cases heq : info = info'
      · subst heq; simp only [beq_self_eq_true, ↓reduceIte]; exact Nat.succ_le_of_lt hlt
      · have hne : (info == info') = false := beq_false_of_ne heq
        simp only [hne, Bool.false_eq_true, ↓reduceIte]; exact ht info')
    (fun _ _ _ ht => ht)
    (fun _ _ _ _ ht _ hm => by rcases evalTable_mem_support outBits _ _ hm with ⟨_, rfl⟩; exact ht)
    prog s₀ hs₀ a s' h

/-- **Honest-server table-namespace isolation:** execution preserves `serverCorrupt`, and when
`s₀.serverCorrupt = false`, no entry with `keyTag = some _` ever enters `table`. -/
theorem fpoprf_honestTable_invariant {Param : Type} (gen : ℕ → ProbComp Param)
    (pkGen : Param → ProbComp (List Bool)) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) {α : Type}
    (prog : ProbOracleComp
      (execSpec 2 POPRFInput (POPRFOutput Param)
        (RoutedNetQ 2 POPRFInput POPRFBackQ) (RoutedNetR (POPRFOutput Param) (POPRFBackR Param))) α)
    (s₀ : POPRFState Param) (hs₀ : s₀.HonestTableInv) (a : α) (s' : POPRFState Param)
    (h : (a, s') ∈
      (Machine.closeEval
        ((corruptRouter C ((fpoprf gen pkGen outBits).toProtocol κ C)).runFrom prog s₀)).support) :
    s'.serverCorrupt = s₀.serverCorrupt ∧ s'.HonestTableInv :=
  fpoprf_runFrom_inv gen pkGen outBits κ C
    (fun s => s.serverCorrupt = s₀.serverCorrupt ∧ s.HonestTableInv)
    (fun _ _ ⟨he, hh⟩ => ⟨he, hh⟩)
    (fun _ _ ⟨he, hh⟩ _ _ => ⟨he, hh⟩)
    (fun _ _ ⟨he, hh⟩ _ => ⟨he, hh⟩)
    (fun _ _ _ ⟨he, hh⟩ => ⟨he, hh⟩)
    (fun s key y s' ⟨he, hh⟩ hkey hm => by
      rcases evalTable_mem_support_entries outBits key s hm with rfl | rfl
      · exact ⟨he, hh⟩
      · refine ⟨he, ?_⟩
        intro hsf k v heMem
        rcases List.mem_cons.mp heMem with hEq | hmem
        · simp only [Prod.mk.injEq] at hEq
          rcases hEq with ⟨rfl, rfl⟩
          exact hkey hsf
        · exact hh hsf k v hmem)
    prog s₀ ⟨rfl, hs₀⟩ a s' h

/-- **Write-once public-key commitment invariant:** once `committedKey = some pk` is set (either
at `init` for an honest server or via `registerKey pk` for a corrupted server), it remains
`some pk` across every reachable state of any execution against `fpoprf`. -/
theorem fpoprf_key_commitment_invariant {Param : Type} (gen : ℕ → ProbComp Param)
    (pkGen : Param → ProbComp (List Bool)) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) {α : Type}
    (prog : ProbOracleComp
      (execSpec 2 POPRFInput (POPRFOutput Param)
        (RoutedNetQ 2 POPRFInput POPRFBackQ) (RoutedNetR (POPRFOutput Param) (POPRFBackR Param))) α)
    (s₀ : POPRFState Param) {pk : List Bool} (hpk : s₀.committedKey = some pk)
    (a : α) (s' : POPRFState Param)
    (h : (a, s') ∈
      (Machine.closeEval
        ((corruptRouter C ((fpoprf gen pkGen outBits).toProtocol κ C)).runFrom prog s₀)).support) :
    s'.committedKey = some pk :=
  fpoprf_runFrom_inv gen pkGen outBits κ C (fun s => s.committedKey = some pk)
    (fun _ _ hc => hc)
    (fun _ _ hc _ hnone => by rw [hc] at hnone; cases hnone)
    (fun _ _ hc _ => hc)
    (fun _ _ _ hc => hc)
    (fun _ _ _ _ hc _ hm => by rcases evalTable_mem_support outBits _ _ hm with ⟨_, rfl⟩; exact hc)
    prog s₀ hpk a s' h

end Cslib.Crypto.Protocols.UC.POPRF
