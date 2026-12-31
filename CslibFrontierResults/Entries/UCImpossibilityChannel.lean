/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Impossibility.Channel.Defs
import CslibFrontier.Crypto.Protocols.UC.Impossibility.Channel.Real
import CslibFrontier.Crypto.Protocols.UC.Impossibility.Channel.Ideal
import CslibFrontier.Crypto.Protocols.UC.Impossibility.Channel
import CslibFrontier.Crypto.Protocols.UC.Impossibility.Channel.TypedPush

/-!
# Collected results: plain-model unauthenticated-network UC impossibility for `fauth` and `fsmt`
-/

open Cslib.Crypto.Protocols.UC.ChannelImpossibility in
register_result "uc-impossibility-channel-defs" where
  title := "Plain-model unauthenticated-network channel protocol budgets and MITM environment \
    budgets"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    PlainChannelProtocol.toProtocolOf_isBounded,
    PlainChannelProtocol.toProtocolOf_polyBounded,
    PlainChannelProtocol.toAuthProtocol_isBounded,
    PlainChannelProtocol.toAuthProtocol_polyBounded,
    PlainChannelProtocol.toSmtProtocol_isBounded,
    PlainChannelProtocol.toSmtProtocol_polyBounded,
    PlainChannelProtocol.acceptProb_eq_recvProb,
    acceptProb_add_recvProb_le_one,
    isExtQueryBounded_honestEnv,
    isExtQueryBounded_forgeEnv,
    isExtQueryBounded_mitmSubstEnv,
    isExtQueryBounded_extractSmtEnv,
    isQueryBounded_forgeEnv,
    isQueryBounded_mitmSubstEnv,
    isQueryBounded_extractSmtEnv
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []; background context: \
    Canetti2020) defining the plain-model two-party unauthenticated-network protocol wrappers \
    PlainChannelProtocol.toAuthProtocol and PlainChannelProtocol.toSmtProtocol (independent \
    per-party init0/init1, empty initial network state, no setup, honest party outputs never \
    overwritten) matching fauth and fsmt, together with protocol call budgets, disjoint receiver \
    output bound acceptProb m0 + recvProb m0 m1 <= 1, and external/total call budgets for \
    honestEnv, forgeEnv, mitmSubstEnv, and extractSmtEnv."

open Cslib.Crypto.Protocols.UC.ChannelImpossibility in
register_result "uc-impossibility-channel-real" where
  title := "Exact real-world execution laws for plain-model unauthenticated channel protocols"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    eval_exec_real_honestEnv,
    eval_exec_real_forgeEnv,
    eval_exec_real_mitmSubstEnv,
    succProbability_exec_real_extractSmtEnv
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []; background context: \
    Canetti2020) proving exact C = empty real-world execution distributions against dummyAdversary \
    for honestEnv, forgeEnv, mitmSubstEnv, and extractSmtEnv on PlainChannelProtocol.toProtocolOf \
    and PlainChannelProtocol.toSmtProtocol."

open Cslib.Crypto.Protocols.UC.ChannelImpossibility in
register_result "uc-impossibility-channel-ideal" where
  title := "Exact ideal-world execution laws for fauth and fsmt against unbounded simulators"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    eval_exec_fauth_forgeEnv_eq_pure_false,
    eval_exec_fsmt_forgeEnv_eq_pure_false,
    eval_exec_fauth_mitmSubstEnv_eq_pure_false,
    eval_exec_fsmt_mitmSubstEnv_eq_pure_false,
    eval_exec_fsmt_extractSmtEnv_eq_uniform
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []; background context: \
    Canetti2020) proving exact C = empty ideal-world distributions against every simulator S \
    (even computationally unbounded): PMF.pure false for forgeEnv and distinct-message \
    mitmSubstEnv against fauth and fsmt, and (ProbComp.uniform Bool).eval for extractSmtEnv \
    against fsmt when both messages lie in dom."

open Cslib.Crypto.Protocols.UC.ChannelImpossibility in
register_result "uc-impossibility-channel" where
  title := "Plain-model unauthenticated-network UC impossibility and concrete quantitative MITM \
    trade-offs for fauth and fsmt"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    advantage_forgeEnv_fauth_eq_acceptProb,
    advantage_forgeEnv_fsmt_eq_acceptProb,
    advantage_mitmSubstEnv_fauth_eq_mul,
    advantage_mitmSubstEnv_fsmt_eq_mul,
    coe_advantage_extractSmtEnv_fsmt_eq,
    acceptProb_add_le_of_extractSmtEnv,
    not_emulatesDummyWithin_fauth,
    not_realizesWithin_fauth,
    not_realizes_fauth,
    not_emulatesDummyWithin_fsmt,
    not_realizesWithin_fsmt,
    not_realizes_fsmt,
    not_emulatesDummyWithin_fauth_of_subst,
    not_emulatesDummyWithin_fsmt_of_subst,
    not_emulatesDummyWithin_fsmt_of_extract,
    not_realizes_fsmt_of_extract,
    plainForwardChannelProtocol_acceptProb,
    halfChannelProtocol_acceptProb,
    halfChannelProtocol_recvProb_ne
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []; background context: \
    Canetti2020) proving three C = empty attacks against fauth and fsmt over unauthenticated \
    networks without setup: (1) active sender impersonation (forgeEnv, exact advantage = \
    P.acceptProb, ideal = PMF.pure false for every unbounded S); (2) active two-session MITM \
    message substitution (mitmSubstEnv for m0 != m1, exact advantage = acceptProb m0 * acceptProb \
    m1, ideal = PMF.pure false); and (3) active MITM confidentiality extraction (extractSmtEnv \
    against fsmt for distinct admitted messages, ideal = uniform Bool, exact advantage = \
    |acceptProb m0 - recvProb m1 m0| / 2, trade-off acceptProb m0 + acceptProb m1 <= 1 + 2 * adv). \
    Formalized in the statistical call-bounded UC model (simulators S k C are fixed before Z). \
    Contrasts with the hybrid-model OTP realization in UC/Constructions/OTPSecureChannel. \
    Includes closed non-vacuous witnesses plainForwardChannelProtocol (acceptProb = 1), \
    halfChannelProtocol (0 < acceptProb = 1/2 < 1, exact extractSmtEnv advantage 1/4), a rejecting \
    protocol (acceptProb = 0), and a two-phase random-mask handshake protocol."

open Cslib.Crypto.Protocols.UC.ChannelImpossibility.TypedPush in
register_result "uc-impossibility-channel-typedpush" where
  title := "Statically typed pull-bridge (UC.TypedPush) lift of plain-model UC channel \
    impossibility"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    eval_run_honestEnv_real_typedPush,
    eval_run_forgeEnv_real_typedPush,
    eval_run_extractSmtEnv_fsmt_typedPush_eq,
    not_plainChannel_fauth_typedPush_indistinguishableWithin_of_lt,
    not_plainChannel_fsmt_typedPush_indistinguishableWithin_of_lt,
    not_plainChannel_fauth_subst_typedPush_indistinguishableWithin_of_lt,
    not_plainChannel_fsmt_subst_typedPush_indistinguishableWithin_of_lt,
    not_plainChannel_fsmt_extract_typedPush_indistinguishableWithin_of_lt,
    not_plainChannel_fauth_typedPush_negligible,
    not_plainChannel_fsmt_typedPush_negligible
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []; background context: \
    Canetti2020) lifting the plain-model unauthenticated-network UC impossibility and concrete \
    MITM trade-offs for fauth and fsmt into the embedded three-role pull-to-push wrapper \
    ucTypedPushSystem / ucTypedPushGame. Covers sufficient-fuel (ucPullBridgeFuel) run \
    equivalences for honestEnv, forgeEnv, and ideal fsmt extractSmtEnv (requiring simulator \
    external-query bound tS because run distinguishes timeout none from some false), concrete \
    ucTypedPushGame refutations for impersonation, MITM substitution, and fsmt extraction against \
    arbitrary unbounded simulators S and arbitrary ideal fuel schedules fuelI (using \
    eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false and \
    eval_run_ucTypedPushSystem_some_le), and asymptotic per-(C, Z) impossibilities in \
    ucTypedPushGame. Applies strictly to embedded pull-model wrappers (ucProtoComp, ucAdvComp, \
    ucEnvComp), not arbitrary native PushComponent or EnvComponent participants or ITM UC \
    (Canetti2020); ucPullBridgeFuel bounds are sufficient rather than per-instance minimal."
