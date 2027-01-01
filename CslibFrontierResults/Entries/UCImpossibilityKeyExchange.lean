/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Impossibility.KeyExchange
import CslibFrontier.Crypto.Protocols.UC.Impossibility.KeyExchange.TypedPush

/-!
# Collected results: plain-model unauthenticated UC key exchange MITM impossibility
-/

open Cslib.Crypto.Protocols.UC

register_result "uc-impossibility-key-exchange" where
  title := "Plain-model unauthenticated UC key exchange MITM impossibility and quantitative \
    trade-offs against fke, with a UC.TypedPush pull-bridge lift"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    eval_exec_honestKeyEnv,
    eval_exec_real_mitmImpersonateEnv,
    succProbability_exec_fke_mitmImpersonateEnv_le,
    agreeProb_le_add_advantage_mitmImpersonate,
    agreeProb_le_of_indistinguishableWithin_mitmImpersonate,
    agreeProb_sq_le_coll_add_real_mitmSplitEnv,
    eval_exec_fke_mitmSplitEnv_eq_pure_false,
    agreeProb_sq_le_coll_add_advantage_mitmSplit,
    agreeProb_sq_le_coll_add_of_indistinguishableWithin_mitmSplit,
    isQueryBounded_mitmImpersonateEnv,
    isQueryBounded_mitmSplitEnv,
    isExtQueryBounded_mitmImpersonateEnv,
    isExtQueryBounded_mitmSplitEnv,
    mitmImpersonateEnv_polyBounded,
    mitmSplitEnv_polyBounded,
    not_emulatesDummyWithin_fke,
    not_realizesWithin_fke,
    not_realizes_fke,
    not_emulatesDummyWithin_fke_of_coll,
    not_realizesWithin_fke_of_coll,
    not_realizes_fke_of_coll
  ]
  corollaries := [
    TypedPush.ucTypedPushGame_real_mitmImpersonate_eq,
    TypedPush.ucTypedPushGame_fke_mitmImpersonate_eq,
    TypedPush.ucTypedPushGame_real_mitmSplit_eq,
    TypedPush.ucTypedPushGame_fke_mitmSplit_eq,
    TypedPush.agreeProb_le_add_typedPush_advantage_mitmImpersonate,
    TypedPush.agreeProb_le_of_typedPush_indistinguishableWithin_mitmImpersonate,
    TypedPush.not_typedPush_indistinguishableWithin_fke,
    TypedPush.agreeProb_sq_le_coll_add_typedPush_advantage_mitmSplit,
    TypedPush.agreeProb_sq_le_coll_add_of_typedPush_indistinguishableWithin_mitmSplit,
    TypedPush.not_typedPush_indistinguishableWithin_fke_of_coll
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) proving plain-model \
    unauthenticated two-party key-exchange MITM impossibility and concrete quantitative trade-offs \
    against fke in the library's call-bounded statistical static-corruption UC model \
    (Realizes / RealizesWithin, not strict-PPT computational UC), plus a UC.TypedPush pull-bridge \
    lift via ucTypedPushGame (not native PushComponent adversaries or environments outside the \
    pull-bridge embedding). Covers fixed-schedule protocols PlainKeProtocol Msg with independent \
    party machines, write-once output keys, and an adversary-controlled unauthenticated network \
    without CRS, PKI, pre-shared keys, or authenticated channels (fauth / fauthDuplex). Provides \
    two C = empty dummy-adversary attacks: (1) active impersonation (mitmImpersonateEnv), giving \
    agreeProb <= mu + adv for any keyGen with point masses bounded by mu (refuting constant-key \
    protocols); and (2) two-session disagreement (mitmSplitEnv), giving \
    agreeProb ^ 2 <= agreeCollProb + adv for every keyGen and dom (refuting degenerate keyGen \
    too). Simulators S kappa C are chosen before the environment as in Realizes."
