/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Impossibility.Signature.Protocol
import CslibFrontier.Crypto.Protocols.UC.Impossibility.Signature
import CslibFrontier.Crypto.Protocols.UC.Impossibility.Signature.TypedPush

/-!
# Collected results: plain-model UC impossibility for ideal signatures (`fsig`)
-/

open Cslib.Crypto.Protocols.UC in
register_result "uc-impossibility-signature-protocol" where
  title := "Plain-model signature protocol wrappers, call budgets, and exact honest relaying \
    correctness for fsig"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    PlainSigScheme.toProtocolWith_isBounded,
    PlainSigScheme.toProtocolWith_polyBounded,
    PlainSigScheme.toProtocol_isBounded,
    PlainSigScheme.toProtocol_polyBounded,
    PlainSigScheme.toUnauthProtocol_isBounded,
    PlainSigScheme.toUnauthProtocol_polyBounded,
    isQueryBounded_honestSigEnv,
    eval_exec_honestSigEnv_toProtocolWith,
    eval_exec_honestSigEnv_toProtocol,
    eval_exec_honestSigEnv_toUnauthProtocol
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []; background context: \
    Canetti 2004 ePrint 2003/239 Sections 2.2-2.3, Canetti2020) defining PlainSigScheme, \
    the shared pull-port UC wrappers toProtocol (authenticated own-key delivery) and \
    toUnauthProtocol (unauthenticated network-key delivery mirroring fsig's deliverKeyGen), \
    per-activation and polynomial call budgets, and honest relaying environment honestSigEnv \
    with query budget 10 and exact correctness law."

open Cslib.Crypto.Protocols.UC in
register_result "uc-impossibility-signature" where
  title := "Plain-model UC impossibility and concrete quantitative trade-offs for ideal \
    signatures (fsig) without authenticated channels or PKI"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    isQueryBounded_sigForgeEnv,
    isExtQueryBounded_sigForgeEnv,
    eval_exec_fsig_sigForgeEnv_eq_pure_false,
    succProbability_exec_fsig_sigForgeEnv_eq_zero,
    isQueryBounded_forgePredictEnv,
    isExtQueryBounded_forgePredictEnv,
    eval_exec_real_forgePredictEnv,
    exists_sigPredictor,
    correctProb_le_advantage_add,
    not_emulatesDummyWithin_fsig,
    not_realizesWithin_fsig,
    not_realizes_fsig,
    isQueryBounded_mitmForgeEnv,
    isExtQueryBounded_mitmForgeEnv,
    eval_exec_real_mitmForgeEnv_unauth,
    correctProb_le_advantage_unauth,
    not_emulatesDummyWithin_fsig_unauth,
    not_realizesWithin_fsig_unauth,
    not_realizes_fsig_unauth
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []; background context: \
    Canetti 2004 ePrint 2003/239 Sections 2.2-2.3, Canetti2020) proving concrete quantitative \
    plain-model trade-offs and UC impossibility against fsig at C = empty in the library's \
    static-corruption, call-bounded, statistical UC execution model (Realizes / RealizesWithin, \
    not computational PPT UC). Explicitly notes that computationally, when Z faithfully forwards \
    pk from signer 0's pollKey to verifier 1's verify pk msg sig, an EUF-CMA scheme realizes \
    fsig (Canetti 2004 Section 2.3; formalized computationally in UC/Constructions/UCSignature). \
    Covers two distinct plain-model attack surfaces: (1) unauthenticated key-delivery MITM \
    (toUnauthProtocol, mitmForgeEnv), where a query-bounded environment (budget bKG + bS + 6, \
    external budget 6) substitutes pkA via deliverKeyGen pkA (mirroring fsig's deliverKeyGen), \
    achieving exact advantage scheme.correctProb k (msg k) against 0 in fsig; and (2) statistical \
    call-bounded forgery (toProtocol, forgePredictEnv), where even with own-key delivery a \
    constant-budget (6, zero coin draws) unbounded-local-computation environment achieves forgery \
    probability within arbitrary delta > 0 of scheme.correctProb k (msg k) against 0 in fsig. \
    Simulators S k C are fixed before the environment. Includes closed non-vacuous witnesses \
    constSigScheme (correctProb = 1), halfSigScheme (0 < correctProb = 1/2 < 1), and \
    rejectSigScheme (correctProb = 0, exact baseline tightness)."

open Cslib.Crypto.Protocols.UC.TypedPush in
register_result "uc-impossibility-signature-typedpush" where
  title := "Statically typed pull-bridge (UC.TypedPush) lift and fuel-deficit separation for \
    plain-model UC signature impossibility"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    eval_run_honestSigEnv_typedPush,
    eval_run_mitmForgeEnv_real_typedPush,
    eval_run_forgePredictEnv_real_typedPush,
    eval_run_sigForgeEnv_ideal_typedPush_eq,
    correctProb_le_typedPush_advantage_unauth,
    not_plainSig_unauth_typedPush_indistinguishableWithin_of_lt,
    not_plainSig_typedPush_indistinguishableWithin_of_lt,
    not_plainSig_typedPush_of_fuel_lt
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []; background context: \
    Canetti 2004 ePrint 2003/239, Canetti2020) lifting both plain-model fsig impossibility \
    surfaces into the embedded three-role pull-to-push wrapper ucTypedPushSystem / \
    ucTypedPushGame. Covers sufficient-fuel (ucPullBridgeFuel) run equivalences for honestSigEnv \
    (fuel >= 41), mitmForgeEnv (fuel >= 25), forgePredictEnv (fuel >= 25), and ideal fsig runs \
    (PMF.pure (some false)), concrete ucTypedPushGame trade-off and refutations for both \
    toUnauthProtocol and own-key toProtocol whenever eps k r < correctProb k (msg k), and a \
    scheduler fuel-deficit sharpness separation on repeatPushProbeEnv holding even for \
    rejectSigScheme (correctProb = 0). Applies strictly to embedded pull-model wrappers \
    (ucProtoComp, ucAdvComp, ucEnvComp), not arbitrary native PushComponent or EnvComponent \
    participants or ITM UC (Canetti2020); ucPullBridgeFuel bounds are sufficient rather than \
    per-instance minimal."
