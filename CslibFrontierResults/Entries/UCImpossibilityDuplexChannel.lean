/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Impossibility.DuplexChannel
import CslibFrontier.Crypto.Protocols.UC.Impossibility.DuplexChannel.TypedPush

/-!
# Collected results: plain-model unauthenticated UC duplex channel MITM impossibility
-/

open Cslib.Crypto.Protocols.UC.DuplexChannel

register_result "uc-impossibility-duplex-channel" where
  title := "Plain-model unauthenticated UC duplex channel MITM impossibility and concrete \
    trade-offs against fauthDuplex, with a UC.TypedPush pull-bridge lift"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    advantage_forgeEnv_eq_acceptProb,
    advantage_mitmEnv_eq_mul,
    not_emulatesDummyWithin_fauthDuplex_forge,
    not_realizesWithin_fauthDuplex_forge,
    not_realizes_fauthDuplex_forge,
    not_emulatesDummyWithin_fauthDuplex_tamper,
    not_realizesWithin_fauthDuplex_tamper,
    not_realizes_fauthDuplex_tamper
  ]
  corollaries := [
    TypedPush.not_plainDuplex_forge_typedPush_indistinguishableWithin_of_lt,
    TypedPush.not_plainDuplex_tamper_typedPush_indistinguishableWithin_of_lt,
    TypedPush.not_plainDuplex_forge_typedPush_negligible,
    TypedPush.not_plainDuplex_tamper_typedPush_negligible
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) proving plain-model \
    unauthenticated two-party MITM impossibility and concrete quantitative trade-offs against \
    fauthDuplex dom (authenticity/integrity in both directions dir : Fin 2; not confidentiality, \
    since DuplexBackdoor.leak i exposes submitted words) via the shared polymorphic plain-model \
    engine (MultiPartyPlain/Defs.lean, Real.lean, Ideal.lean, TypedPush.lean) at n = 2. Covers \
    arbitrary schedules and state types PlainDuplexProtocol S Msg with independent per-party \
    initMap, empty initial network state, unauthenticated step/deliver queries, honest party \
    outputs never overwritten, no local-I/O backdoors, and arbitrary final poll : AuthInput in \
    the library's statistical call-bounded static-corruption UC model (Realizes / RealizesWithin, \
    not strict-PPT computational UC) plus a UC.TypedPush pull-bridge lift via ucTypedPushGame \
    (not native PushComponent participants outside the pull-bridge embedding). Provides two \
    C = empty dummy-adversary attacks: (1) single-session forgery (forgeEnv), where sender != \
    target never sends; and (2) two-session active MITM substitution (mitmEnv), where Session A \
    commits owner at most to w0 and Session B rejects none and some w0 at target (without \
    requiring dom k (w0 k) = true). Ideal executions evaluate unconditionally to PMF.pure false \
    for every unbounded simulator S and ideal fuel schedule fuelI; asymptotic impossibility \
    requires only non-negligible completeness and eventual call/scenario bounds. Includes closed \
    private witnesses for ideal fauthDuplex honesty (dir = 0, 1), deterministic forwarding, \
    fractional 1/2 forwarding, rejecting 0, and a two-phase random-mask handshake."
