/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.DuplexChannel
public import CslibFrontier.Crypto.Protocols.UC.Impossibility.MultiPartyPlain.Defs

/-!
# Definitions for Plain-Model Unauthenticated Duplex Channel Impossibility

This module specializes the `(In Out : Type)`-polymorphic plain-model `n`-party impossibility
engine (`CslibFrontier/Crypto/Protocols/UC/Impossibility/MultiPartyPlain/Defs.lean`) at `n = 2`
to `fauthDuplex dom` (`In := AuthInput`, `Out := List Bool`), defining `PlainDuplexProtocol`,
`PlainDuplexNetQ`, `DuplexScenario`, `DuplexAdv`, `DuplexEnv`, delivery acceptance predicates
(`hasDeliveredWord`, `hasAnyWord`), and input commitment predicates (`DuplexCommittedTo`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.DuplexChannel.PlainDuplexProtocol`, `PlainDuplexNetQ`,
  `DuplexScenario`: `fauthDuplex`-specialized abbreviations for
  `MultiPartyPlain.PlainNetProtocol 2`, `PlainNetQ 2`, and `PlainNetScenario 2`.
* `Cslib.Crypto.Protocols.UC.DuplexChannel.DuplexAdv`, `DuplexEnv`: adversary and environment
  abbreviations matching `fauthDuplex` and `PlainDuplexNetQ`.
* `Cslib.Crypto.Protocols.UC.DuplexChannel.hasDeliveredWord`, `hasAnyWord`,
  `DuplexCommittedTo`: word-delivery acceptance predicates and sender-slot commitment constraint.
-/

namespace Cslib.Crypto.Protocols.UC.DuplexChannel

open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.MultiPartyPlain

/-- Plain-model two-party protocol over an unauthenticated point-to-point network matching the
`(AuthInput, List Bool)` party-port interface of `fauthDuplex`, with independent per-party
initializers and no shared setup, CRS, PKI, or pre-shared keys. -/
public abbrev PlainDuplexProtocol (S Msg : Type) : Type :=
  PlainNetProtocol 2 AuthInput (List Bool) S Msg

/-- Unauthenticated point-to-point network queries for `PlainDuplexProtocol`. -/
public abbrev PlainDuplexNetQ (Msg : Type) : Type :=
  PlainNetQ 2 Msg

/-- Plain-model `fauthDuplex` execution scenario with arbitrary schedules and final `poll`. -/
public abbrev DuplexScenario : Type :=
  PlainNetScenario 2 AuthInput (List Bool)

/-- Adversary type matching `fauthDuplex` and the unauthenticated network interface. -/
public abbrev DuplexAdv (Msg : Type) :=
  ExecAdversary 2 AuthInput (List Bool) DuplexBackdoor (Option (List Bool))
    (RoutedNetQ 2 AuthInput (PlainDuplexNetQ Msg))
    (RoutedNetR (List Bool) (Option Msg))

/-- Environment type facing a `PlainDuplexProtocol` or `fauthDuplex` through a routed network. -/
public abbrev DuplexEnv (Msg : Type) :=
  Environment 2 AuthInput (List Bool)
    (RoutedNetQ 2 AuthInput (PlainDuplexNetQ Msg))
    (RoutedNetR (List Bool) (Option Msg))

/-- Acceptance predicate checking whether a `recv` output equals `some w`. -/
@[expose] public def hasDeliveredWord (w : List Bool) : Option (List Bool) → Bool
  | some w' => decide (w' = w)
  | none => false

/-- Acceptance predicate checking whether a `recv` output is `some _`. -/
@[expose] public def hasAnyWord : Option (List Bool) → Bool
  | some _ => true
  | none => false

/-- Predicate constraining an `AuthInput` issued by sender `owner` so that it never submits any
word other than `w0`. -/
@[expose] public def DuplexCommittedTo (w₀ : List Bool) : AuthInput → Prop
  | .send v => v = w₀
  | .recv => True

end Cslib.Crypto.Protocols.UC.DuplexChannel
