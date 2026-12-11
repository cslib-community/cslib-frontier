/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Execution
public import CslibFrontier.Crypto.Protocols.UC.Functionality.FirstWriteTable
public import CslibFrontier.Crypto.Protocols.UC.PortCodec

/-!
# Ideal UC Symmetric Authenticated Encryption Functionality (`fae`)

This module defines `fae`, a `cslib-frontier` single-session, static-corruption, pull-based,
pre-shared-key ideal two-party symmetric authenticated encryption functionality (#8377, #5293),
following the UC delayed-output conventions of [Canetti2020] and the symmetric authenticated
encryption notions of [KatzLindell2020] (§5.2.1, Definition 5.4) and [BonehShoup2023].

Sender `0 : Fin 2` submits `AEInput.send m` (admitted when `validMsg κ m = true` and `pending0` is
empty) and receives `none`; receiver `1 : Fin 2` submits `AEInput.poll` to pop and clear the single
ready slot (`some (.received (some m))`, `some (.received none)`, or `none`).

## Functionality box (textbook style)

```text
+-----------------------------------------------------------------------------------------+
| Ideal Functionality fae (validMsg : N -> List Bool -> Bool)                             |
|   Special case: faeFixedLen enforces m.length == kappa.                                 |
| Parties: 0 (sender), 1 (receiver) (pre-shared symmetric key in the real protocol).      |
| Init:    secParam := kappa, anyCorrupt := C.Nonempty,                                   |
|          pending0 := none, ready1 := none, table := [].                                 |
+-----------------------------------------------------------------------------------------+
| Party 0 (sender) -- AEState.input 0:                                                    |
|   send m: if pending0 = none and validMsg kappa m = true,                               |
|             set pending0 := some m; else no-op.  Return none.                           |
|   poll:   no-op returning none.                                                         |
| Party 1 (receiver) -- AEState.input 1:                                                  |
|   poll:   CONSUMING read of ready1:                                                     |
|             if ready1 = some r, clear ready1 := none and return                         |
|               some (.received (r.resolve table))                                        |
|               (table.lookup c for .tableRef c; m? for .plaintext m?);                   |
|             if ready1 = none, return none.                                              |
|   send _: no-op returning none.                                                         |
+-----------------------------------------------------------------------------------------+
| Backdoor -- AEState.backdoor:                                                           |
|   readPendingSend: return pendingSend (pending0.map fun m =>                            |
|       if anyCorrupt then .plaintext m else .leakage m.length).                          |
|   deliverSend c:   if pending0 = some m, clear pending0; if !anyCorrupt, insert (c, m)  |
|       into table via insertTableIfAbsent (first-write-wins).  Return ack.               |
|   deliverRecv c m?: overwrite ready1 := some (                                          |
|       if anyCorrupt then .plaintext (m?.filter (validMsg kappa))                        |
|       else .tableRef c).  Return ack.  [table lookup deferred until party 1 polls.]     |
+-----------------------------------------------------------------------------------------+
```

*The Lean definitions below are authoritative; the box above is a reading aid.*

## Model-specific mechanics (pull vs. textbook push)

* **Single pending send slot and single overwritable, consuming receive slot (not a queue)**: at
  most one pending send (`pending0`) is held at a time; new sends while `pending0.isSome` or with
  `validMsg κ m = false` are ignored. Likewise `ready1` holds at most one delivered item: a second
  `deliverRecv` overwrites an unpolled slot, and unlike `fauth`/`fsmt`/`fsig`/`fpke`, party `1`'s
  `poll` **consumes and clears** `ready1`.
* **Plaintext domain and length leakage**: `fae validMsg` accepts an arbitrary validity predicate
  `validMsg : ℕ → List Bool → Bool`; if `validMsg` inspects message contents beyond length, even
  equal-length candidates can be distinguished by whether they are admitted. For *admitted*
  messages (and in `faeFixedLen`), `readPendingSend` leaks only `m.length` when `C = ∅`.
  `faeFixedLen` enforces `κ`-bit plaintexts (`m.length == κ`), matching `SymmetricCipher`.
* **Poll-time freshness and lookup under `C = ∅`**: `deliverRecv c _` stores a delayed reference
  `AEReady1.tableRef c` without checking `table` (keeping state growth `O(|c|)` independent of
  `|table|` for `IdealFunctionality.IsPPT`), and **poll** (not delivery) evaluates `table.lookup c`.
  Consequently, under `C = ∅`:
  1. if an initially unknown ciphertext `c` is delivered via `deliverRecv c _` and then registered
     via `deliverSend c` *before* the next `poll`, that `poll` opens `c` to the registered message;
  2. polling an unregistered ciphertext immediately returns `some (.received none)` (an ideal-world
     property; real decryption need not reject every fresh ciphertext perfectly);
  3. repeat `deliverRecv c _` deliveries can replay a registered ciphertext;
  4. `deliverSend c` uses `insertTableIfAbsent` (first-write-wins), so a second registration cannot
     overwrite the first recorded plaintext for `c`.
* **Symmetric corruption threshold (`C.Nonempty`)**: because sender `0` and receiver `1` share a
  symmetric key, any nonempty static corruption set (`{0}`, `{1}`, or `{0, 1}`) sets
  `anyCorrupt := true` at `init κ C`. Then `readPendingSend` reveals the full pending plaintext and
  `deliverRecv c m?` filters `m?` through `validMsg s.secParam`
  (`AEReady1.plaintext (m?.filter (validMsg s.secParam))`), enforcing the `validMsg` plaintext
  invariant under both honest and corrupted executions (closing both `C = {0}` invalid-length
  injection and `C = {1}` unbounded payload echo). Delivery is adversary-scheduled (no built-in
  liveness).

## How to audit this file

See `manual/workflows/uc-tcb-audit.md` for the full UC TCB checklist. Typed statements about `fae`
or `faeFixedLen` (such as state-transition or typed execution lemmas) depend only on
`AEReady1.resolve`, `AEState.input`, `AEState.backdoor`, `fae`, and `insertTableIfAbsent`
(`FirstWriteTable.lean`) below. Functionality-level strict-PPT statements (such as `fae_isPPT`)
additionally depend on `aePartyPort` and `aeBackPort`, while `aeIdealNetPort` enters when the
backdoor is combined with corruption routing (for example in `aeSim_isPPT` and `aeTargetProfile`).
Computational realization theorems in
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCSymmetricAE.lean` additionally depend on
`aeSourceProfile` and `aeTargetProfile`, together with each theorem's hardness premise:
`emulatesOn_aeProtocol` assumes `SymmetricCipher.RealIdealAE`, whereas
`emulatesOn_prfEncryptThenMAC` assumes `PseudorandomFunction` (deriving `RealIdealAE` inside its
proof).

## Main definitions

* `Cslib.Crypto.Protocols.UC.AEInput`, `Cslib.Crypto.Protocols.UC.AEOutput`,
  `Cslib.Crypto.Protocols.UC.AENetQ`, `Cslib.Crypto.Protocols.UC.AENetR`,
  `Cslib.Crypto.Protocols.UC.AEReady1`, `Cslib.Crypto.Protocols.UC.AEBackPending`,
  `Cslib.Crypto.Protocols.UC.AEBackQ`, `Cslib.Crypto.Protocols.UC.AEBackR`,
  `Cslib.Crypto.Protocols.UC.AEState`: party, network, backdoor, and state types.
* `Cslib.Crypto.Protocols.UC.AEReady1.resolve`, `Cslib.Crypto.Protocols.UC.AEState.input`,
  `Cslib.Crypto.Protocols.UC.AEState.backdoor`: typed transitions shared between `fae` and its
  strict-PPT certificate.
* `Cslib.Crypto.Protocols.UC.fae`, `Cslib.Crypto.Protocols.UC.faeFixedLen`: the ideal symmetric
  authenticated encryption functionality and its fixed-length specialization.
* `Cslib.Crypto.Protocols.UC.aeInputPort`, `Cslib.Crypto.Protocols.UC.aePartyPort`,
  `Cslib.Crypto.Protocols.UC.aeNetPort`, `Cslib.Crypto.Protocols.UC.aeRealNetPort`,
  `Cslib.Crypto.Protocols.UC.aeBackPort`, `Cslib.Crypto.Protocols.UC.aeIdealNetPort`: total
  polynomial-time binary word ports.

## Main results

* `Cslib.Crypto.Protocols.UC.fae_isBounded`, `Cslib.Crypto.Protocols.UC.fae_polyBounded`: zero
  oracle call budget for `fae`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC delayed-output conventions.
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020]: §5.2.1,
  Definition 5.4 (authenticated encryption).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023]: authenticated
  encryption security notions.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

/-! ### Interface and state types -/

/-- Party inputs to `fae` and `aeProtocol`: sender `0` submits `send m`; receiver `1` submits
`poll` to pop and clear the single delivered slot. -/
inductive AEInput : Type
  | send (m : List Bool) | poll
  deriving DecidableEq, Repr

/-- Party outputs of `fae` and `aeProtocol`. Under `Option AEOutput`, `none` (`[]`),
`some (.received none)` (`[true]`), and `some (.received (some m))` (`true :: true :: m`) are
pairwise distinct even when `m = []`. -/
inductive AEOutput : Type
  | received (m? : Option (List Bool))
  deriving DecidableEq, Repr

/-- Real-protocol network queries: `deliverSend` encrypts sender `0`'s pending message,
`deliverRecv c` delivers candidate ciphertext `c` to receiver `1`, and `getKey` reveals the shared
key iff `C.Nonempty`. -/
inductive AENetQ : Type
  | deliverSend | deliverRecv (c : List Bool) | getKey
  deriving DecidableEq, Repr

/-- Real-protocol network replies: `some c` on `deliverSend`, `some k` on `getKey` when
`C.Nonempty`, and `none` otherwise. -/
abbrev AENetR : Type := Option (List Bool)

/-- Ready output slot for receiver `1` in `fae`. Storing `tableRef c` when `C = ∅` defers table
lookup to `poll` and keeps `onBackdoor (.deliverRecv c _)` state growth `O(|c|)`. -/
inductive AEReady1 : Type
  | tableRef (c : List Bool) | plaintext (m? : Option (List Bool))
  deriving DecidableEq, Repr

/-- Pending-send notification returned by `fae` on `readPendingSend`: leaks only `m.length` for an
admitted message when `C = ∅`, and full `m` when `C.Nonempty`. -/
inductive AEBackPending : Type
  | leakage (len : ℕ) | plaintext (m : List Bool)
  deriving DecidableEq, Repr

/-- Backdoor queries exposed by `fae` to the ideal simulator. -/
inductive AEBackQ : Type
  | readPendingSend | deliverSend (c : List Bool)
  | deliverRecv (c : List Bool) (m? : Option (List Bool))
  deriving DecidableEq, Repr

/-- Backdoor replies returned by `fae`. -/
inductive AEBackR : Type
  | pendingSend (p : Option AEBackPending) | ack
  deriving DecidableEq, Repr

/-- Private state of `fae`, capturing `secParam` and `anyCorrupt := decide C.Nonempty` at
`init κ C`. -/
structure AEState : Type where
  /-- Security parameter recorded at `init κ C`. -/
  secParam : ℕ
  /-- Whether any party is statically corrupted (`decide C.Nonempty`). -/
  anyCorrupt : Bool
  /-- Sender `0`'s single pending unencrypted message slot, if any. -/
  pending0 : Option (List Bool) := none
  /-- Receiver `1`'s single overwritable ready delivery slot, if any. -/
  ready1 : Option AEReady1 := none
  /-- First-write-wins `(ciphertext, plaintext)` table populated when `C = ∅`. -/
  table : List (List Bool × List Bool) := []
  deriving DecidableEq, Repr

/-! ### Typed transitions and ideal functionality `fae` -/

/-- Resolve receiver `1`'s ready slot against `table` at poll time. -/
def AEReady1.resolve (table : List (List Bool × List Bool)) : AEReady1 → Option (List Bool)
  | .tableRef c => table.lookup c
  | .plaintext m? => m?

/-- Typed party-port transition of `fae validMsg`: sender `0` records a valid message when
`pending0` is empty, and receiver `1` pops and resolves `ready1` on `poll`. -/
def AEState.input (validMsg : ℕ → List Bool → Bool) (i : Fin 2) (x : AEInput) (s : AEState) :
    Option AEOutput × AEState :=
  if i = 0 then
    match x with
    | .send m =>
      if s.pending0.isNone && validMsg s.secParam m then (none, { s with pending0 := some m })
      else (none, s)
    | .poll => (none, s)
  else
    match x with
    | .poll =>
      match s.ready1 with
      | none => (none, s)
      | some r => (some (.received (r.resolve s.table)), { s with ready1 := none })
    | .send _ => (none, s)

/-- Typed backdoor transition of `fae validMsg`. When `s.anyCorrupt = false`, `readPendingSend`
leaks only `m.length`, `deliverSend c` inserts `(c, m)` via `insertTableIfAbsent`, and
`deliverRecv c _` stores `AEReady1.tableRef c` for poll-time lookup. When `s.anyCorrupt = true`,
`readPendingSend` reveals `m` and `deliverRecv c m?` filters `m?` through `validMsg s.secParam`
(`m?.filter (validMsg s.secParam)`), enforcing the `validMsg` plaintext invariant under both honest
and corrupted executions (closing both `C = {0}` invalid-length injection and `C = {1}` unbounded
payload echo). -/
def AEState.backdoor (validMsg : ℕ → List Bool → Bool) (q : AEBackQ) (s : AEState) :
    AEBackR × AEState :=
  match q with
  | .readPendingSend =>
    let p? := s.pending0.map fun m => if s.anyCorrupt then .plaintext m else .leakage m.length
    (.pendingSend p?, s)
  | .deliverSend c =>
    match s.pending0 with
    | none => (.ack, s)
    | some m =>
      let tbl' := if s.anyCorrupt then s.table else insertTableIfAbsent s.table c m
      (.ack, { s with pending0 := none, table := tbl' })
  | .deliverRecv c m? =>
    let r1' :=
      if s.anyCorrupt then AEReady1.plaintext (m?.filter (validMsg s.secParam))
      else AEReady1.tableRef c
    (.ack, { s with ready1 := some r1' })

/-- Scheme-independent, single-session, pull-based, replay-tolerant ideal symmetric authenticated
encryption functionality parameterized by `validMsg : ℕ → List Bool → Bool` (#8377, #5293). -/
def fae (validMsg : ℕ → List Bool → Bool) :
    IdealFunctionality 2 AEInput AEOutput AEBackQ AEBackR where
  State := AEState
  init κ C := pure { secParam := κ, anyCorrupt := decide C.Nonempty }
  onInput i x s := pure (AEState.input validMsg i x s)
  onBackdoor q s := pure (AEState.backdoor validMsg q s)

/-- Fixed `κ`-bit plaintext ideal symmetric AE functionality matching `SymmetricCipher`. Filters
both honest sender submissions and corrupted-mode `deliverRecv` payloads through
`fun κ m => m.length == κ` (`m?.filter (validMsg s.secParam)`), enforcing the `κ`-bit plaintext
invariant under both honest and corrupted executions (closing both `C = {0}` invalid-length
injection and `C = {1}` unbounded payload echo). -/
abbrev faeFixedLen : IdealFunctionality 2 AEInput AEOutput AEBackQ AEBackR :=
  fae (fun κ m => m.length == κ)

/-! ### Call budgets -/

/-- `fae` is purely deterministic and makes zero oracle calls per activation. -/
theorem fae_isBounded (validMsg : ℕ → List Bool → Bool) (κ : ℕ) (C : Finset (Fin 2)) :
    ((fae validMsg).toProtocol κ C).IsBounded 0 :=
  ⟨OracleComp.IsCostBounded.pure _ 0, fun q _ => by
    cases q <;> exact Machine.isQueryBounded_sample (OracleComp.IsCostBounded.pure _ 0)⟩

/-- `fae` has polynomial call budget `0`. -/
theorem fae_polyBounded (validMsg : ℕ → List Bool → Bool) :
    (fae validMsg).toProtocol.PolyBounded 0 := fun κ C => by
  rw [Polynomial.eval_zero]
  exact fae_isBounded validMsg κ C

/-! ### Total `WordPort` codecs -/

/-- Wire encoding of `AEInput` via `encSum encBits encUnit`: tag bit `false` followed by raw bits
`m` for `send m`, and `[true]` for `poll`. -/
dec_inductive encAEInput decAEInput aeInputEquiv : AEInput where
  | send : Decoder.bits
  | poll

/-- Wire encoding of `AEOutput` via `encSilentOption encBits`: `[]` for `received none`, and tag bit
`true` followed by raw bits `m` for `received (some m)`. -/
abbrev encAEOutput : AEOutput ↪ List Bool :=
  ⟨fun | .received m? => encSilentOption encBits m?, fun a b h => by
    cases a; cases b; exact congrArg AEOutput.received ((encSilentOption encBits).injective h)⟩

/-- Wire encoding of `AENetQ` via right-nested `encSum`: `[false]` for `deliverSend`, tag bits
`true :: false` followed by raw bits `c` for `deliverRecv c`, and `[true, true]` for `getKey`. -/
dec_inductive encAENetQ decAENetQ aeNetQEquiv : AENetQ where
  | deliverSend
  | deliverRecv : Decoder.bits
  | getKey

/-- Wire encoding of `AEBackPending` via `encSum encUnary encBits`: tag bit `false` followed by
`len : ℕ` encoded in unary (`encUnary`, i.e., `len` `true` bits) for `leakage len`, and tag bit
`true` followed by raw bits `m` for `plaintext m`. -/
dec_inductive encAEBackPending decAEBackPending aeBackPendingEquiv : AEBackPending where
  | leakage : Decoder.unary
  | plaintext : Decoder.bits

/-- Wire encoding of `AEBackQ` via right-nested `encSum`: `[false]` for `readPendingSend`,
`true :: false :: c` for `deliverSend c`, and `true :: true` followed by
`encProd encBits (encSilentOption encBits) (c, m?)` (framing `c` before unframed `m?`) for
`deliverRecv c m?`. -/
dec_inductive encAEBackQ decAEBackQ aeBackQEquiv : AEBackQ where
  | readPendingSend
  | deliverSend : Decoder.bits
  | deliverRecv : Decoder.bits, (Decoder.option Decoder.bits)

/-- Wire encoding of `AEBackR` via `encSum (encSilentOption encAEBackPending) encUnit`: tag bit
`false` followed by `encSilentOption encAEBackPending p` (`[]` for `none`,
`true :: encAEBackPending x` for `some x`) for `pendingSend p`, and `[true]` for `ack`. -/
dec_inductive encAEBackR decAEBackR aeBackREquiv : AEBackR where
  | pendingSend : (Decoder.option decAEBackPending)
  | ack

/-- Total single-party word port for `AEInput` / `AEOutput`. -/
def aeInputPort : WordPort AEInput AEOutput where
  query := encAEInput
  queryDecoder := decAEInput
  reply := encAEOutput
  replyDecoder := (Decoder.option Decoder.bits).map
    AEOutput.received (fun | .received m? => m?) (fun | .received _ => rfl) (fun _ => rfl)

/-- Total two-party word port for symmetric AE. -/
abbrev aePartyPort : WordPort (Fin 2 × AEInput) (Option AEOutput) := WordPort.party aeInputPort

/-- Total network word port for the real symmetric AE protocol. -/
def aeNetPort : WordPort AENetQ AENetR :=
  .ofDecoder decAENetQ (Decoder.option Decoder.bits)

/-- Routed real-world network word port for symmetric AE. -/
abbrev aeRealNetPort : WordPort (RoutedNetQ 2 AEInput AENetQ) (RoutedNetR AEOutput AENetR) :=
  WordPort.sum aePartyPort aeNetPort

/-- Total backdoor word port for `fae`. -/
def aeBackPort : WordPort AEBackQ AEBackR :=
  .ofDecoder decAEBackQ decAEBackR

/-- Routed ideal-world network word port for `fae`. -/
abbrev aeIdealNetPort : WordPort (RoutedNetQ 2 AEInput AEBackQ) (RoutedNetR AEOutput AEBackR) :=
  WordPort.sum aePartyPort aeBackPort

end Cslib.Crypto.Protocols.UC
