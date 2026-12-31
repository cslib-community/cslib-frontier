/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Impossibility.VOPRF.TypedPush

/-!
# Collected results: plain-model impossibility of UC verifiable OPRF (`fvoprf`)
-/

register_result "uc-impossibility-voprf-potential" where
  title := "Adversary-query counter and table-potential martingale for fvoprf"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.VOPRF.AdvBounded.mono,
    Cslib.Crypto.Protocols.UC.VOPRF.AdvBounded.sample_bind,
    Cslib.Crypto.Protocols.UC.VOPRF.AdvBounded.bind,
    Cslib.Crypto.Protocols.UC.VOPRF.execMachine_fvoprf_true_le_of_matchesTargets
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []; no external theorem claimed) \
    defining the adversary-query counter AdvBounded (with monotonicity and bind closure lemmas) \
    and the ENNReal-internal table-potential martingale upper bound \
    execMachine_fvoprf_true_le_of_matchesTargets against fvoprf gen outBits under static \
    corruption C = {0} and clientCorrupt = false, requiring only an external oracle-query bound \
    (S kappa {0}).IsExtQueryBounded tS (permitting unbounded private randomness and unbounded \
    local computation). Model boundaries: pull-based UC; relies on unprogrammability of fvoprf's \
    T(some pk*, x) table; ITM UC and adaptive corruptions are out of scope."

register_result "uc-impossibility-voprf-model" where
  title := "Plain-model VOPRF protocol class and corrupted-server attack environments"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.VOPRF.PlainVOPRFProtocol.toProtocol_isBounded,
    Cslib.Crypto.Protocols.UC.VOPRF.PlainVOPRFProtocol.toProtocol_polyBounded,
    Cslib.Crypto.Protocols.UC.VOPRF.length_seqInputs,
    Cslib.Crypto.Protocols.UC.VOPRF.nodup_seqInputs,
    Cslib.Crypto.Protocols.UC.VOPRF.sampleTargets_mem_support,
    Cslib.Crypto.Protocols.UC.VOPRF.advBounded_corruptServerEvalLoop,
    Cslib.Crypto.Protocols.UC.VOPRF.corruptServerEnv_extQueryBounded,
    Cslib.Crypto.Protocols.UC.VOPRF.corruptServerEnv_isQueryBounded,
    Cslib.Crypto.Protocols.UC.VOPRF.corruptServerEnvSeq_polyBounded,
    Cslib.Crypto.Protocols.UC.VOPRF.eval_exec_real_corruptServerEnv,
    Cslib.Crypto.Protocols.UC.VOPRF.succProbability_exec_real_corruptServerEnv
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []; no external theorem claimed) \
    defining the plain-model two-party VOPRF protocol class PlainVOPRFProtocol (fixed \
    extraRounds + 1 client-then-server message rounds, client and server stateless across \
    distinct evaluations aside from (param, pk)/sk and ticket counters, faithful honest-server \
    publishPK delivery and network-only corrupted-client interaction, serverDirect evaluation, no \
    ROM/CRS/setup), pointwise and polynomial call-budget bounds on PlainVOPRFProtocol.toProtocol, \
    canonical distinct input sequences seqInputs, the corrupted-server attack environments \
    corruptServerEnv and corruptServerEnvSeq at C = {0} with their adversary-query, \
    external-query, total-query, and polynomial bounds, and exact real-world execution laws \
    against PlainVOPRFProtocol. Model boundaries: static corruption and call-bounded pull-based \
    UC (unbounded local computation); ITM UC and adaptive corruptions are out of scope."

register_result "uc-impossibility-voprf-plain" where
  title := "Plain-model concrete trade-off and impossibility of UC verifiable OPRF (fvoprf)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.VOPRF.succProbability_exec_fvoprf_corruptServerEnv_le,
    Cslib.Crypto.Protocols.UC.VOPRF.multiAcceptProb_le_ideal_add_advantage,
    Cslib.Crypto.Protocols.UC.VOPRF.multiAcceptProb_le_of_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.VOPRF.not_indistinguishableWithin_fvoprf,
    Cslib.Crypto.Protocols.UC.VOPRF.not_emulatesDummyWithin_fvoprf,
    Cslib.Crypto.Protocols.UC.VOPRF.not_realizesWithin_fvoprf,
    Cslib.Crypto.Protocols.UC.VOPRF.not_negligible_advantage_corruptServerEnvSeq_fvoprf,
    Cslib.Crypto.Protocols.UC.VOPRF.not_realizes_fvoprf,
    Cslib.Crypto.Protocols.UC.VOPRF.not_realizes_fvoprf_of_single_input,
    Cslib.Crypto.Protocols.UC.VOPRF.not_realizes_fvoprf_of_perfectlyComplete
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []; no external theorem claimed) \
    proving the ideal-world upper bound against fvoprf gen outBits for external-query-bounded \
    simulators, concrete quantitative trade-offs, and asymptotic impossibilities refuting \
    Game.IndistinguishableWithin, EmulatesDummyWithin, RealizesWithin, external-query negligible \
    advantage on corruptServerEnvSeq, and Realizes against fvoprf gen outBits whenever \
    1 <= outBits kappa eventually (and from a single fixed input when kappa <= outBits kappa \
    eventually). Model boundaries: static corruption C = {0} and call-bounded pull-based UC \
    (unbounded local computation; unbounded private randomness for concrete trade-offs and \
    external-query impossibility); relies on unprogrammability of fvoprf's T(some pk*, x) table \
    rather than ruling out standalone plain-model OPRFs/VOPRFs or adversary-chosen corrupted-key \
    outputs; ITM UC and adaptive corruptions are out of scope."

register_result "uc-impossibility-voprf-typedpush" where
  title := "Statically typed UC.TypedPush lift of plain-model UC verifiable OPRF impossibility"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.TypedPush.isQueryBounded_run_plainVOPRF_corruptServer_typedPush,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_run_plainVOPRF_corruptServer_typedPush_none_eq_zero,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_run_fvoprf_corruptServer_typedPush_none_eq_zero,
    Cslib.Crypto.Protocols.UC.TypedPush.multiAcceptProb_le_ideal_add_typedPush_advantage,
    Cslib.Crypto.Protocols.UC.TypedPush.multiAcceptProb_le_of_typedPush_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.TypedPush.not_typedPush_indistinguishableWithin_fvoprf,
    Cslib.Crypto.Protocols.UC.TypedPush.not_typedPush_realizes_fvoprf,
    Cslib.Crypto.Protocols.UC.TypedPush.plainVOPRF_typedPush_lowFuel_sharpness
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []; no external theorem claimed) \
    lifting plain-model UC impossibility against fvoprf into the statically typed three-role \
    pull-to-push execution model ucTypedPushSystem / ucTypedPushGame with explicit scheduler fuel \
    budget voprfAttackFuel P inputs tA = ucPullBridgeFuel (voprfEnvExtQueries P inputs) tA, \
    reachable-run sampling budgets, zero-timeout completion theorems, concrete and asymptotic \
    impossibility theorems over sufficiently fueled external-query-bounded environments and \
    simulators with per-(C, Z) negligible errors (avoiding fixed-fuel timeout vacuity), and exact \
    4 vs 5 = ucPullBridgeFuel 1 1 real-side fuel sharpness \
    (plainVOPRF_typedPush_lowFuel_sharpness). Model boundaries: embedded pull components only \
    (ucEnvComp, ucAdvComp, ucProtoComp), not arbitrary native push components or ITM UC."
