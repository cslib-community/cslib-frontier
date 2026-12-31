/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.DistributedWriteOnce

/-!
# Collected results: per-party write-once distributed adaptive UC in `UC.TypedPush`
-/

open Cslib.Crypto.Protocols.UC.TypedPush

register_result "uc-typedpush-distributed-writeonce-budgets" where
  title := "Pull-to-push bridges, budgets, and write-once monotonicity for distributed protocols"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    eval_run_adaptiveTypedPushSystem_toWriteOnce,
    eval_run_adaptiveTypedPushSystem_compose_toWriteOnce,
    support_runFrom_adaptiveProtoComp_toWriteOnce_mono
  ]
  corollaries := [
    isExtQueryBounded_mapNetRAdversary,
    isExtQueryBounded_adaptiveHybridSim,
    isExtQueryBounded_compAdaptiveHybridSim,
    isQueryBounded_run_adaptiveTypedPushSystem_toWriteOnce,
    isQueryBounded_run_adaptiveTypedPushSystem_compose_toWriteOnce,
    eval_exec_adaptiveTypedPushSystem_toWriteOnce,
    eval_run_adaptiveTypedPushSystem_toWriteOnce_none_eq_zero,
    eval_exec_adaptiveTypedPushSystem_toWriteOnce_project,
    eval_exec_adaptiveTypedPushSystem_toWriteOnce_erasing,
    eval_exec_adaptiveTypedPushSystem_toWriteOnce_erasing_eq,
    eval_exec_adaptiveTypedPushSystem_compose_toWriteOnce,
    eval_run_adaptiveTypedPushSystem_compose_toWriteOnce_none_eq_zero,
    eval_exec_adaptiveTypedPushSystem_compose_toWriteOnce_outer_project,
    eval_exec_adaptiveTypedPushSystem_compose_toWriteOnce_sub_project,
    eval_exec_adaptiveTypedPushSystem_compose_toWriteOnce_joint_project,
    eval_exec_adaptiveTypedPushSystem_compose_toWriteOnce_joint_erasing_eq
  ]
  review := .recorded
  scope := "Library-original infrastructure in this library's fixed-n-party, single-session, \
    snapshot adaptive-corruption, single-token push runtime (not Canetti's ITM UC model). \
    Pull-to-push distribution equality, zero timeout mass, and projection/.erasing equivalences \
    apply strictly to embedded pull-model wrappers in adaptiveTypedPushSystem at sufficient \
    ucPullBridgeFuel, while support_runFrom_adaptiveProtoComp_toWriteOnce_mono holds for arbitrary \
    native PushComponent adversaries and EnvComponent environments wired via execSystem. Counts \
    oracle calls and private draws rather than Word-RAM or Turing-machine time."

register_result "uc-typedpush-distributed-writeonce-composition" where
  title := "Statistical adaptive UC composition for write-once distributed hybrids in TypedPush"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    adaptiveTypedPush_compose_toWriteOnce_advantage_le_of_corruptSync,
    adaptiveTypedPush_compose_toWriteOnce_indistinguishableWithin_of_corruptSync,
    PushEmulatesWithin.compose_toWriteOnceAdaptiveHybrid,
    PushEmulates.compose_toWriteOnceAdaptiveHybrid
  ]
  corollaries := [
    adaptiveTypedPush_compose_toWriteOnce_dummy_indistinguishableWithin_of_corruptSync,
    adaptiveTypedPush_compose_toWriteOnce_indistinguishableWithin,
    PushEmulates.of_distributedWriteOnce,
    PushEmulates.toWriteOnceAdaptive_erasing_iff,
    PushEmulates.compose_toWriteOnceAdaptiveHybrid_trans
  ]
  review := .recorded
  scope := "Library-original independent formulation (not Canetti's ITM UC composition theorem) \
    in the statistical, unbounded-local-computation, fixed-n-party, single-session, snapshot \
    adaptive-corruption, single-token push runtime. Covers both erasing and non-erasing per-party \
    write-once distributed hybrids without ViewStableOnCorrupt on the outer hybrid. The \
    adaptiveTypedPush_* theorems quantify strictly over embedded pull-model wrappers at sufficient \
    ucPullBridgeFuel (with init/step-separated distAbsorbBound under CorruptSync), whereas \
    PushEmulatesWithin.* and PushEmulates.* quantify over arbitrary call-bounded native push \
    adversaries and environments. Single subroutine instance; no dynamic spawning or ITM runtime."

register_result "uc-typedpush-erasing-router-ppt" where
  title := "Closed strict-PPT output law for erasing-router protocols under request-cost bounds"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    isPPT_run_adaptiveRouter_of_erasingRouter_requestCost
  ]
  corollaries := []
  review := .recorded
  scope := "Library-original result in this library's fixed-n-party, single-session, pull-only \
    snapshot adaptive-corruption word-port model. Certifies that UC.adaptiveRouter on any \
    IsErasingRouterPPT protocol (which requires P.memory = .erasing, and does not directly cover \
    P.memory = .nonErasing protocols; non-erasing per-party write-once distributed protocols are \
    handled via toWriteOnce/withRequestCost in PPTLaws.lean and ExecCut.lean) produces a closed \
    IsPPT encBool output distribution against any strict-PPT environment satisfying \
    AdaptiveHasPolyRequestCost. Not Canetti's ITM model."

register_result "uc-typedpush-distributed-writeonce-ppt" where
  title := "Closed strict-PPT output laws for write-once runs in adaptiveTypedPushSystem"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    isPPT_adaptiveTypedPush_toWriteOnce,
    isPPT_adaptiveTypedPush_compose_toWriteOnce,
    isPPT_adaptiveTypedPush_compose_toWriteOnce_sim
  ]
  corollaries := [
    adaptiveHasPolyRequestCost_absorbAdaptiveAdversary,
    adversaryRequestCostBounded_adaptiveHybridSim
  ]
  review := .recorded
  scope := "Library-original output-distribution laws in this library's fixed-n-party, \
    single-session, snapshot adaptive-corruption wrapper-only pull-bridge embedding \
    adaptiveTypedPushSystem (not native push participants and not Canetti's ITM UC model). \
    Certifies IsPPT encBool on the Boolean output distribution of TypedPush.exec for both erasing \
    and non-erasing write-once protocols under AdaptiveHasPolyRequestCost, \
    AdversaryRequestCostBounded, and explicit external-query and ucPullBridgeFuel bounds (with \
    CorruptSync on the simulated run, and no steadiness required on A). Certifies output laws \
    only, not TypedPush scheduler running time."

register_result "uc-typedpush-distributed-writeonce-execcut" where
  title := "Execution-capped composition for write-once hybrids in adaptiveTypedPushSystem"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    adaptiveTypedPush_distWriteOnceComposeDummy_execCut_of_cuts,
    adaptiveTypedPush_distWriteOnceCompose_steady_execCut_of_erasing,
    adaptiveTypedPush_distWriteOnceCompose_steady_execCut_of_requestCost
  ]
  corollaries := [
    adaptiveTypedPush_distWriteOnceComposeDummy_withinAuxLen_execCut_of_cuts,
    adaptiveTypedPush_distWriteOnceCompose_steady_execCut_indistinguishableWithin_of_erasing,
    adaptiveTypedPush_distWriteOnceCompose_steady_execCut_indistinguishableWithin_of_requestCost
  ]
  review := .recorded
  scope := "Library-original independent formulation in the fixed-n-party, single-session, \
    snapshot adaptive-corruption wrapper-only pull-bridge embedding adaptiveTypedPushSystem (not \
    native push participants and not Canetti's ITM UC model). Lifts dummy-adversary execCut and \
    steady-adversary steadyExecCut composition (in both erasing mode and non-erasing mode via \
    withRequestCost, plus WithinAuxLen and IndistinguishableWithin forms) into \
    adaptiveTypedPushSystem with zero timeout mass, separated real/ideal ucPullBridgeFuel bounds, \
    and bundled IsPPT encBool output laws (output laws only, not scheduler running time). Assumes \
    pull-side subroutine cuts with CorruptSync and steady outer adversaries for the general-A \
    theorems."

register_result "uc-typedpush-distributed-writeonce-sharpness" where
  title := "Fuel sharpness for adaptiveHybridSim and CorruptSync necessity in TypedPush"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    eval_run_adaptiveTypedPushSystem_compose_toWriteOnce_corruptProbe_threshold,
    adaptiveTypedPush_compose_toWriteOnce_corruptSync_necessity
  ]
  corollaries := []
  review := .recorded
  scope := "Library-original boundary results in the wrapper-only adaptiveTypedPushSystem \
    pull-bridge embedding for both erasing and non-erasing 1-party write-once composed protocols. \
    Establishes exact fuel thresholds 4 < 5 (real dummy) vs. 6 < 7 (ideal adaptiveHybridSim), \
    timeout-induced Game.advantage = 1 at shared fuels 5 and 6, +1 external-query sharpness \
    (failure of IsExtQueryBounded 1 for adaptiveHybridSim at tD = 1), and exact Game.advantage = 1 \
    breakdown of hybrid-simulator regrouping without CorruptSync at all sufficient fuels \
    (13 <= fuel1, 9 <= fuel2). Timeout separations reflect scheduler step truncation, not protocol \
    attacks."

register_result "uc-typedpush-distributed-writeonce-separations" where
  title := "Erasing vs. non-erasing separation in adaptiveTypedPushSystem (unbounded simulators)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    adaptiveTypedPush_distWriteOnce_erasing_vs_nonErasing_separation
  ]
  corollaries := [
    eval_run_adaptiveTypedPushSystem_sepRealWO_threshold,
    succProbability_exec_adaptiveTypedPushSystem_sepIdealWO_le_half
  ]
  review := .recorded
  scope := "Library-original separation in the wrapper-only adaptiveTypedPushSystem pull-bridge \
    embedding (not native push participants and not Canetti's ITM UC model). In erasing mode, the \
    2-party write-once composed pair has exact 0 advantage across all corruption modes, \
    adversaries, environments, and sufficient fuels. In non-erasing adaptive mode, a 3-query \
    environment has exact real fuel threshold 8 < 9 (accepting with probability 1 for 9 <= fuel1 \
    and timing out for fuel1 <= 8), while every unbounded simulator S at every ideal fuel \
    fuel2 : Nat (with zero query-budget, PPT, or fuel-completion assumptions) accepts with \
    probability at most 1/2, yielding advantage >= 1/2 and refuting WithinAuxLen below 1/2 and \
    Computational.Close."
