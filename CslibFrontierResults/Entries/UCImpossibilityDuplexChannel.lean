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
    eval_exec_honestDuplexEnv,
    eval_exec_real_mitmForgeEnv,
    eval_exec_fauthDuplex_mitmForgeEnv_eq_pure_false,
    deliverProb_le_advantage_mitmForge,
    deliverProb_le_of_indistinguishableWithin_mitmForge,
    eval_exec_real_mitmTamperEnv,
    eval_exec_fauthDuplex_mitmTamperEnv_eq_pure_false,
    deliverProb_le_advantage_mitmTamper,
    deliverProb_le_of_indistinguishableWithin_mitmTamper,
    isQueryBounded_mitmForgeEnv,
    isExtQueryBounded_mitmForgeEnv,
    mitmForgeEnv_polyBounded,
    isQueryBounded_mitmTamperEnv,
    isExtQueryBounded_mitmTamperEnv,
    mitmTamperEnv_polyBounded,
    not_emulatesDummyWithin_fauthDuplex_forge,
    not_realizesWithin_fauthDuplex_forge,
    not_realizes_fauthDuplex_forge,
    not_emulatesDummyWithin_fauthDuplex_tamper,
    not_realizesWithin_fauthDuplex_tamper,
    not_realizes_fauthDuplex_tamper
  ]
  corollaries := [
    TypedPush.ucTypedPushGame_real_mitmForge_eq,
    TypedPush.ucTypedPushGame_fauthDuplex_mitmForge_eq_pure_false,
    TypedPush.deliverProb_le_typedPush_advantage_mitmForge,
    TypedPush.deliverProb_le_of_typedPush_indistinguishableWithin_mitmForge,
    TypedPush.not_typedPush_indistinguishableWithin_fauthDuplex_forge,
    TypedPush.not_typedPush_realizes_fauthDuplex_forge,
    TypedPush.ucTypedPushGame_real_mitmTamper_eq,
    TypedPush.ucTypedPushGame_fauthDuplex_mitmTamper_eq_pure_false,
    TypedPush.deliverProb_le_typedPush_advantage_mitmTamper,
    TypedPush.deliverProb_le_of_typedPush_indistinguishableWithin_mitmTamper,
    TypedPush.not_typedPush_indistinguishableWithin_fauthDuplex_tamper,
    TypedPush.not_typedPush_realizes_fauthDuplex_tamper
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) proving plain-model \
    unauthenticated two-party MITM impossibility and concrete quantitative trade-offs against \
    fauthDuplex (authenticity/integrity in both directions dir : Fin 2; not confidentiality, since \
    DuplexBackdoor.leak i exposes submitted words) in the library's call-bounded statistical \
    static-corruption UC model (Realizes / RealizesWithin, not strict-PPT computational UC), plus \
    a UC.TypedPush pull-bridge lift via ucTypedPushGame (not native PushComponent adversaries or \
    environments outside the pull-bridge embedding). Covers fixed-schedule protocols \
    PlainDuplexProtocol Msg with independent party machines, pending outgoing slots, write-once \
    received output slots (matching non-consuming recv polls), and an adversary-controlled \
    unauthenticated network without CRS, PKI, pre-shared keys, or authenticated channels. Provides \
    two C = empty dummy-adversary attacks: (1) unauthenticated forgery (mitmForgeEnv), where \
    honest sender dir never sends; and (2) active message substitution (mitmTamperEnv), where \
    honest sender dir sends a valid word w0 kappa and the MITM delivers w1 kappa != w0 kappa. \
    Ideal executions evaluate unconditionally to PMF.pure false in both pull and TypedPush (no \
    simulator query bound or ideal-side fuel hypothesis needed). Simulators S kappa C are chosen \
    before the environment as in Realizes."
