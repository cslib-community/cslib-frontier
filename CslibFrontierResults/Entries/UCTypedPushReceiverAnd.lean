/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.ReceiverAnd.TypedPush

/-!
# Collected results: statically typed push-semantics lift of receiver-output AND
-/

register_result "uc-typedpush-receiver-and" where
  title := "Statically typed pull-bridge push-semantics (UC.TypedPush) lift of fixed-party \
    static-corruption receiver-output AND with tight query/fuel budgets and fuel sharpness"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.ReceiverAnd.functionality_isBounded,
    Cslib.Crypto.Protocols.UC.ReceiverAnd.inOT_isBounded,
    Cslib.Crypto.Protocols.UC.ReceiverAnd.compose_inOT_fot_isBounded,
    Cslib.Crypto.Protocols.UC.ReceiverAnd.simulator_isBounded,
    Cslib.Crypto.Protocols.UC.ReceiverAnd.simulator_extQueryBounded,
    Cslib.Crypto.Protocols.UC.ReceiverAnd.not_simulator_extQueryBounded_zero,
    Cslib.Crypto.Protocols.UC.ReceiverAnd.compSim_simulator_isBounded,
    Cslib.Crypto.Protocols.UC.ReceiverAnd.compSim_simulator_extQueryBounded,
    Cslib.Crypto.Protocols.UC.ReceiverAnd.isQueryBounded_run_inOT_fot_dummy_typedPush,
    Cslib.Crypto.Protocols.UC.ReceiverAnd.isQueryBounded_run_functionality_sim_typedPush,
    Cslib.Crypto.Protocols.UC.ReceiverAnd.isQueryBounded_run_inOT_fot_typedPush,
    Cslib.Crypto.Protocols.UC.ReceiverAnd.isQueryBounded_run_functionality_compSim_typedPush,
    Cslib.Crypto.Protocols.UC.ReceiverAnd.eval_run_inOT_fot_dummy_typedPush_none_eq_zero,
    Cslib.Crypto.Protocols.UC.ReceiverAnd.eval_run_functionality_sim_typedPush_none_eq_zero,
    Cslib.Crypto.Protocols.UC.ReceiverAnd.eval_run_inOT_fot_typedPush_none_eq_zero,
    Cslib.Crypto.Protocols.UC.ReceiverAnd.eval_run_functionality_compSim_typedPush_none_eq_zero,
    Cslib.Crypto.Protocols.UC.ReceiverAnd.eval_exec_inOT_fot_dummy_typedPush_eq,
    Cslib.Crypto.Protocols.UC.ReceiverAnd.eval_exec_inOT_fot_compSim_typedPush_eq,
    Cslib.Crypto.Protocols.UC.ReceiverAnd.inOT_fot_dummy_typedPush_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.ReceiverAnd.inOT_fot_compSim_typedPush_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.ReceiverAnd.close_inOT_fot_execCut_dummy_typedPush,
    Cslib.Crypto.Protocols.UC.ReceiverAnd.close_inOT_fot_execCut_typedPush,
    Cslib.Crypto.Protocols.UC.ReceiverAnd.concrete_execCut_inOT_fot_typedPush,
    Cslib.Crypto.Protocols.UC.ReceiverAnd.close_compose_inOT_execCut_dummy_typedPush_of_fot,
    Cslib.Crypto.Protocols.UC.ReceiverAnd.receiverAnd_honest_typedPush_completion,
    Cslib.Crypto.Protocols.UC.ReceiverAnd.receiverAnd_typedPush_fuel_sharpness,
    Cslib.Crypto.Protocols.UC.ReceiverAnd.advantage_noRecvMask_typedPush_eq_one,
    Cslib.Crypto.Protocols.UC.ReceiverAnd.not_inOTNoRecvMask_typedPush_indistinguishableWithin
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) lifting the receiver-output \
    Boolean AND construction (compose inOT (fot Bool).toProtocol realizing \
    functionality.toProtocol via simulator and compSim simulator A) into the statically typed \
    three-role pull-to-push bridge embedding UC.TypedPush.ucTypedPushSystem \
    (TypedPush/PullBridge.lean, PullBridgeConcrete.lean, Concrete.lean). Retains the fixed-party \
    (Fin 2), single-session, static-corruption (C : Finset (Fin 2)), pull-based, \
    zero-hardness-assumption model over local ideal fot Bool (or a substituted strict-PPT bit-OT \
    protocol in close_compose_inOT_execCut_dummy_typedPush_of_fot); applies only to embedded \
    pull-model components (ucEnvComp, ucAdvComp, ucProtoComp), not arbitrary native PushComponent \
    adversaries or EnvComponent environments, and claims no equivalence with Canetti's ITM UC \
    model (Canetti2020) or adaptive corruptions. Covers: (1) tight call and external-query budgets \
    (0 for functionality.toProtocol and compose inOT (fot Bool).toProtocol, 1 for inOT and \
    simulator with sharpness not_simulator_extQueryBounded_zero, and 1:1 preservation of tA for \
    compSim simulator A); (2) reachable-run sampling budgets and zero-timeout completion at \
    ucPullBridgeFuel bZ tA; (3) exact zero-error PMF equality and concrete \
    Game.IndistinguishableWithin bounds (external-query bounds only on test.env and A); \
    (4) Profile.execCut and concrete RuntimeBudget lifts via TypedPush.typedPush_of_close \
    (including dummy-adversary bit-OT composition transfer under explicit external-query bounds \
    on the child simulator); (5) honest-run completion and exact step threshold (10 vs 11) for \
    honestEnv a b at C = empty; (6) exact fuel-timeout sharpness (4 vs 5 at \
    ucPullBridgeFuel 1 1 = 5, advantage 1 at fuel = 4 for every C) on receiverAndProbeEnv; and \
    (7) unmasked-receiver separation (advantage 1 at C = {0}) lifted from MaskConcrete."
