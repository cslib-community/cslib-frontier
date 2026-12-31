/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Impossibility.AnonymousChannel.Defs
import CslibFrontier.Crypto.Protocols.UC.Impossibility.AnonymousChannel.Silence
import CslibFrontier.Crypto.Protocols.UC.Impossibility.AnonymousChannel
import CslibFrontier.Crypto.Protocols.UC.Impossibility.AnonymousChannel.TypedPush

/-!
# Collected results: plain-model UC impossibility for `fanon` (pull and typed-push)
-/

open Cslib.Crypto.Protocols.UC in
register_result "uc-impossibility-anonymous-channel-defs" where
  title := "Plain-model sender-tagged anonymous-channel schedules, query budgets, and concrete \
    completeness witness"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    isQueryBounded_senderEmitEnv,
    senderEmitEnv_polyBounded,
    isQueryBounded_permuteEnv,
    directPlainAnonProtocol_deliverProb_eq_one,
    directPlainAnonProtocol_emitProb_eq_one
  ]
  review := .recorded
  scope := "Independent library infrastructure (original := true, sources := []; no external \
    theorem claimed; no computational hardness assumption) defining PlainAnonProtocol over a \
    sender-tagged point-to-point network with independent per-party initialization and empty \
    initial network state, single-active-client multi-round schedules (AnonSchedStep), the \
    (sched.length + 2)-query traffic-analysis environment senderEmitEnv, query-budget \
    preservation under permuteEnv, and the perfectly complete direct forwarding witness \
    directPlainAnonProtocol. Static corruptions, fixed n + 1 parties, single session, pull-port \
    execution; no equivalence with interactive Turing machine UC (Canetti2020) is claimed."

open Cslib.Crypto.Protocols.UC in
register_result "uc-impossibility-anonymous-channel-silence" where
  title := "Information-theoretic no-communication (silence) bound for plain-model anonymous \
    channel protocols"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    deliverProb_le_silent_add_emitProb,
    deliverProb_sum_le_one_add_emitProb,
    deliverProb_add_le_one_add_emitProb
  ]
  review := .recorded
  scope := "Independent library formulation (original := true, sources := []; no external theorem \
    claimed; no computational hardness assumption). For any (n + 1)-party PlainAnonProtocol over \
    a sender-tagged point-to-point network with independent party initialization and empty initial \
    network state, any static corruption set C, any client c != 0, any multi-round schedule sched \
    whose otherInput and deliverOther steps avoid c, and any k pairwise-distinct payloads, \
    sum_j deliverProb P sched C kappa c (m j) <= 1 + sum_j emitProb P sched C kappa c (m j). \
    Static corruptions, fixed n + 1 parties, single session, pull-port execution; no equivalence \
    with interactive Turing machine UC (Canetti2020) is claimed."

open Cslib.Crypto.Protocols.UC in
register_result "uc-impossibility-anonymous-channel-plain-model" where
  title := "Plain-model UC impossibility and quantitative completeness-vs-unlinkability \
    trade-off for the ideal anonymous channel functionality fanon (pull model)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    eval_exec_real_permute_senderEmitEnv_eq_false,
    emitProb_le_advantage_add,
    deliverProb_sum_le_one_add_advantage,
    deliverProb_add_le_one_add_advantage,
    deliverProb_sum_le_of_indistinguishableWithin,
    deliverProb_add_le_of_indistinguishableWithin,
    not_emulatesDummyWithin_fanon,
    not_realizesWithin_fanon,
    not_realizes_fanon,
    not_realizes_fanon_of_complete,
    deliverProb_sum_le_of_concreteWitness,
    not_close_fanon
  ]
  review := .recorded
  scope := "Independent library formulation (original := true, sources := []; no external theorem \
    claimed; no computational hardness assumption). Combines passive sender-linking via \
    permuteEnv (Equiv.swap c1 c2) (exact 0 emission probability in the real world vs exact \
    invariance in fanon) with the silence bound to establish quantitative k-payload and 2-payload \
    completeness-vs-unlinkability trade-offs and concrete/asymptotic UC impossibility under \
    Game.IndistinguishableWithin, UC.EmulatesDummyWithin, UC.RealizesWithin, UC.Realizes, \
    UC.Computational.ConcreteWitness, and UC.Computational.Close. Applies to single-active-client \
    multi-round schedules not activating the swapped peer c2 over a sender-tagged network with \
    independent party initialization; does not apply to protocols requiring mandatory synchronized \
    cover traffic from c2 before delivery (e.g. DC-nets or cover-traffic mixnets) or assuming a \
    trusted anonymous-ingress hybrid. Static corruptions, fixed n + 1 parties, single session, \
    pull-port execution; no equivalence with interactive Turing machine UC (Canetti2020) is \
    claimed."

open Cslib.Crypto.Protocols.UC.TypedPush in
register_result "uc-impossibility-anonymous-channel-typedpush" where
  title := "Push-native (UC.TypedPush) client-permutation invariance of fanon and plain-model \
    impossibility against every native PushComponent simulator"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    eval_run_fanonPushSystem_permuteEnv,
    eval_exec_fanonPushSystem_permuteEnv,
    fanonPushSystem_clientPerm_indistinguishableWithin,
    emitProb_le_typedPush_advantage_add,
    deliverProb_sum_le_one_add_typedPush_advantage,
    deliverProb_add_le_one_add_typedPush_advantage,
    not_plainAnon_fanon_typedPush_indistinguishableWithin_lt,
    not_typedPush_realizes_fanon
  ]
  corollaries := [
    extQueryBounded_senderEmitEnv,
    eval_exec_plainAnonPush_senderEmitEnv,
    eval_exec_plainAnonPush_permute_senderEmitEnv_eq_false
  ]
  review := .recorded
  scope := "Independent library formulation (original := true, sources := []; no external theorem \
    claimed; no computational hardness assumption) lifting the plain-model fanon impossibility \
    into the statically typed three-role push runtime UC.TypedPush. Proves exact 0-error \
    client-permutation invariance of fanonPushSystem via a factor-1 BurstSim coupling against \
    every native PushComponent simulator S at every step budget fuel (with no ucAdvComp wrapper, \
    no query bound on S, and no ideal fuel threshold), real-world push laws for senderEmitEnv \
    at fuelR >= ucPullBridgeFuel (sched.length + 2) 1 and for its c1 <-> c2 swap at every fuelR, \
    the quantitative k-payload trade-off, concrete Game.IndistinguishableWithin refutation, and \
    asymptotic push-native impossibility in the stronger per-(C, Z) negligible error quantifier \
    order. Protocols and fanon are embedded pull components (ucProtoComp) and distinguishing \
    environments are embedded pull environments (ucEnvComp); fixed n + 1 parties, static \
    corruptions, single session, single-active-client schedules without activating c2; no \
    equivalence with interactive Turing machine UC (Canetti2020) is claimed."
