/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.TypedPush
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.TypedPush.Budgets

/-!
# Collected results: embedded typed-push (`UC.TypedPush`) lift of word-state committed-AND
-/

open Cslib.Crypto.Protocols.UC.TypedPush in
register_result "uc-typedpush-ot-homomorphic-commitment" where
  title := "Embedded typed-push (UC.TypedPush pull-bridge) lift of static-corruption word-state \
    committed-AND in the fHCom2Word-hybrid model, with honest completion and fuel sharpness"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    comAndWord_typedPush_indistinguishableWithin,
    comAndWord_typedPush_dummy_indistinguishableWithin,
    comAndWord_typedPush_execCut_runtime,
    comAndWord_typedPush_dummy_close,
    comAndWord_typedPush_close,
    comAndWord_typedPush_dummy_execCut,
    comAndWord_typedPush_admissible_execCut,
    comAndWord_typedPush_fHComAnd_execCut,
    isPPT_real_exec_comAndWord_typedPush_of_cost,
    isPPT_ideal_exec_comAndWord_typedPush_of_cost,
    isPPT_ideal_exec_comAndSimWord_typedPush_execCut,
    eval_run_comAndHonestEnv_typedPush,
    comAndWord_typedPush_real_fuel_sharpness,
    comAndWord_typedPush_ideal_fuel_sharpness,
    not_comAndWord_typedPush_indistinguishableWithin_of_fuel_lt
  ]
  review := .recorded
  scope := "Independent library formulation (original := true, sources := []; no external theorem \
    claimed; no computational hardness assumption) lifting the two-party, single-session, \
    static-corruption word-state committed-AND realization comAndWordProtocol cap targeting \
    (fHComAndWord cap).toProtocol (ComAnd.WordRealize, ComAnd.WordExecCut) into the statically \
    typed three-role pull-bridge embedding ucTypedPushSystem. Wrapper-only scope: quantifies \
    strictly over embedded pull-model wrappers (ucProtoComp, ucAdvComp, ucEnvComp), not arbitrary \
    native PushComponent adversaries or EnvComponent environments; no equivalence with interactive \
    Turing machine UC (Canetti2020) is claimed. Inherits the ideal fHCom2Word (extCap cap) hybrid \
    functionality (not bit OT), the authenticated proof-announcement check (authOk) in \
    sendChallenge, and unauthenticated deliverChallenge. Covers: (1) concrete \
    Game.IndistinguishableWithin lifts with error (cap kappa : NNReal) * 2⁻¹ ^ kappa (dropping \
    SteadyAdversaryAdmissible and coin bounds) and the RuntimeBudget-indexed \
    comAndWord_typedPush_execCut_runtime lift (no PolynomiallyBounded cap); (2) asymptotic \
    Computational.Close lifts (comAndWord_typedPush_dummy_close, comAndWord_typedPush_close, \
    requiring only PolynomiallyBounded cap and explicit external-query and ucPullBridgeFuel \
    schedules, dropping ComputableInPolyTime, IsPPT, SteadyAdversaryAdmissible, and WordPort), \
    plus Profile.execCut (comAndWordExecCutTarget and abstract fHComAnd) lifts for dummy and \
    SteadyAdversaryAdmissible adversaries and steadiness-free closed strict-PPT IsPPT encBool \
    output laws (real-only fuel on real runs, no PolynomiallyBounded cap); (3) honest-run \
    completeness on comAndHonestEnv (5 * kappa + 12 queries, real PMF.pure (some true), ideal zero \
    timeout and success probability >= 1 - (cap kappa : NNReal) * 2⁻¹ ^ kappa, reusing \
    ComAnd.Protocol.Completeness.eval_exec_comAndHonestEnv); and (4) exact one-query (bZ = 1) \
    sharpness reusing pushProbeEnv and the repeatPushProbeEnv sharpness helpers across every \
    C : Finset (Fin 2) (real threshold 5, ideal threshold 5 at {0, 1} and 7 otherwise, attaining \
    advantage 1) and single-point (C, kappa, z) under-fueling separation. Per-activation and \
    reachable-run budgets live in uc-typedpush-ot-homomorphic-commitment-budgets."

open Cslib.Crypto.Protocols.UC.TypedPush in
register_result "uc-typedpush-ot-homomorphic-commitment-budgets" where
  title := "Call, external-query, reachable-run, and honest-delivery budgets for the embedded \
    UC.TypedPush lift of static-corruption word-state committed-AND"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    comAndWordProtocol_isBounded,
    comAndSimWord_isBounded,
    comAndSimWord_isExtQueryBounded,
    comAndSimWord_isExtQueryBounded_iff,
    isExtQueryBounded_compSim_comAndSimWord,
    isQueryBounded_run_comAndWord_typedPush,
    isQueryBounded_run_fHComAnd_typedPush,
    eval_run_fHComAndWord_comAndSimWord_typedPush_none_eq_zero,
    eval_run_fHComAndWord_typedPush_none_eq_zero,
    comAndHonestEnv_isQueryBounded
  ]
  review := .recorded
  scope := "Independent library formulation (original := true, sources := []; no external theorem \
    claimed; no computational hardness assumption) providing the budget leaf module \
    ComAnd.TypedPush.Budgets for uc-typedpush-ot-homomorphic-commitment in the two-party, \
    single-session, static-corruption word-state fHCom2Word-hybrid committed-AND model \
    (wrapper-only UC.TypedPush pull-bridge scope; no ITM UC equivalence claimed). Covers: \
    (1) per-activation total-call budgets (3 * kappa + 4 for comAndWordProtocol cap; 1 at \
    C = {0, 1} and max (kappa + 1) 2 otherwise for comAndSimWord cap) and exact \
    corruption-indexed external-query characterization comAndSimWordExtQueries (1 at {0, 1}, 2 \
    otherwise); (2) reachable-run sampling budgets (stated on the ideal side for abstract \
    (fHComAnd cap).toProtocol because fHComAndWord is unexposed outside AndWordState; execution \
    distributions coincide via eval_exec_fHComAndWord_eq) and zero-timeout completion for \
    (fHComAndWord cap).toProtocol; and (3) the query bound (5 * kappa + 12) for comAndHonestEnv \
    (exposed from ComAnd.Protocol.Completeness to reuse eval_exec_comAndHonestEnv directly)."
