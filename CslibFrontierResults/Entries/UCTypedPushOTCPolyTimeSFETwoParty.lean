/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.TypedPushPolyTimeSFETwoParty

/-!
# Collected results: embedded `UC.TypedPush` two-party polynomial-time SFE under `syncBarrier`
-/

open Cslib.Crypto.Protocols.UC in
register_result "uc-typedpush-otc-polytime-sfe-twoparty-budgets" where
  title := "Shared per-activation external-query budget and exact scheduler-fuel thresholds for \
    the three two-party malicious GMW circuit-family simulators under synchronous barriers"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    isExtQueryBounded_maliciousGMW2CircuitFamilyDummySimOfHCom2,
    isExtQueryBounded_maliciousGMW2CircuitFamilyDummySimOfHComAnd,
    isExtQueryBounded_maliciousGMW2CircuitFamilyDummySimOfBitOT,
    isExtQueryBounded_maliciousGMW2CircuitFamilyDummySimOfHCom2_iff_of_width_one,
    isExtQueryBounded_maliciousGMW2CircuitFamilyDummySimOfHComAnd_iff_of_width_one,
    isExtQueryBounded_maliciousGMW2CircuitFamilyDummySimOfBitOT_iff_of_width_one,
    advantage_typedPushGame_maliciousGMW2OfHCom2_fsfePolyTime_probe,
    advantage_typedPushGame_maliciousGMW2OfHComAnd_fsfePolyTime_probe,
    advantage_typedPushGame_maliciousGMW2OfBitOT_fsfePolyTime_probe
  ]
  review := .recorded
  scope := "Original library result (original := true, sources := []) supporting #1212 and #5285, \
    with no computational hardness assumptions, for the pull-based two-party, single-session, \
    static-corruption simulators maliciousGMW2CircuitFamilyDummySimOfHCom2, \
    maliciousGMW2CircuitFamilyDummySimOfHComAnd, and maliciousGMW2CircuitFamilyDummySimOfBitOT. \
    Proves the per-activation external-query budget maliciousGMW2SimExtBound Cset (0 when both \
    parties are corrupted, 2 when both are honest, 6 when exactly one is corrupted), uniformly in \
    kappa, the width schedules, and the circuit family, and its exactness over all simulator \
    states for the width-one identity circuit at every kappa (the lower-bound states are explicit \
    and not claimed reachable from init; private coins are not counted; no Machine.IsBounded \
    bound is stated). Also proves, for every F, the exact distinguishing advantage at every pair \
    of fuels of real runs against dummyAdversary and ideal runs against the simulator in \
    ucTypedPushSystem on two probes: bZ queries to the outer Unit channel at every corruption set \
    (real threshold 4 * bZ + 1, ideal threshold 2 * bZ + 1, reusing TypedPush.repeatPushProbeEnv) \
    and one AGMWNetQ.abort query under partial corruption (real threshold 5, ideal threshold 7, \
    reusing TypedPush.pushProbeEnv). The real-side thresholds are instances of the \
    protocol-generic uc-typedpush-pullbridge-fuel-sharpness. All gaps are scheduler timeouts, not \
    protocol attacks."

open Cslib.Crypto.Protocols.UC in
register_result "uc-typedpush-otc-polytime-sfe-twoparty" where
  title := "Synchronous-barrier intermediate step: embedded UC.TypedPush (pull-bridge \
    ucTypedPushSystem) unconditional realization of arbitrary deterministic two-party \
    polynomial-time SFE with abort over local ideal two-directional commitments or committed AND \
    with multiplication OT, and over local ideal bit OT alone"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    exists_ucTypedPush_maliciousGMW2OfHCom2_fsfePolyTime_of_syncBarrier,
    exists_ucTypedPush_maliciousGMW2OfHComAnd_fsfePolyTime_of_syncBarrier,
    exists_ucTypedPush_maliciousGMW2OfBitOT_fsfePolyTime_of_syncBarrier,
    ucTypedPush_maliciousGMW2OfHCom2_fsfePolyTime_execCut_witness_of_syncBarrier,
    ucTypedPush_maliciousGMW2OfHComAnd_fsfePolyTime_execCut_witness_of_syncBarrier,
    ucTypedPush_maliciousGMW2OfBitOT_fsfePolyTime_execCut_witness_of_syncBarrier,
    ucTypedPush_maliciousGMW2OfHCom2_fsfePolyTime_sampled_bound_of_syncBarrier,
    ucTypedPush_maliciousGMW2OfHComAnd_fsfePolyTime_sampled_bound_of_syncBarrier,
    ucTypedPush_maliciousGMW2OfBitOT_fsfePolyTime_sampled_bound_of_syncBarrier,
    isPPT_exec_ucTypedPushSystem_maliciousGMW2OfHCom2_fsfePolyTime_of_cost,
    isPPT_exec_ucTypedPushSystem_maliciousGMW2OfHComAnd_fsfePolyTime_of_cost,
    isPPT_exec_ucTypedPushSystem_maliciousGMW2OfBitOT_fsfePolyTime_of_cost,
    ucTypedPush_maliciousGMW2OfHCom2_fsfePolyTime_concrete_bound_of_syncBarrier,
    ucTypedPush_maliciousGMW2OfHComAnd_fsfePolyTime_concrete_bound_of_syncBarrier,
    ucTypedPush_maliciousGMW2OfBitOT_fsfePolyTime_concrete_bound_of_syncBarrier,
    ucTypedPush_maliciousGMW2OfHCom2_fsfePolyTime_indistinguishableWithin_of_syncBarrier,
    ucTypedPush_maliciousGMW2OfHComAnd_fsfePolyTime_indistinguishableWithin_of_syncBarrier,
    ucTypedPush_maliciousGMW2OfBitOT_fsfePolyTime_indistinguishableWithin_of_syncBarrier,
    eval_run_ucTypedPushSystem_maliciousGMW2OfHComAnd_fsfePolyTime_submit
  ]
  review := .recorded
  scope := "Original intermediate step toward #1212 and #5285 (original := true, sources := []), \
    with no computational hardness assumptions, in this library's statically typed three-role \
    pull-to-push embedding ucTypedPushSystem (not native PushComponent adversaries or \
    EnvComponent environments, not adaptive corruptions, not Computational.Realizes or \
    Computational.BoundedEmulation, not OT completeness, and not Canetti's ITM UC model). For \
    every deterministic polynomial-time F with unary-computable widths, one uniform circuit \
    family gives strict-PPT two-party malicious GMW protocols realizing fsfePolyTime 2 wIn wOut F \
    over (fHCom2Word, fMulOTWord), over (fHComAndWord, fMulOTWord), and over fot Bool in both \
    directions with inline authenticated channels. Two parties, one session, all four static \
    corruption sets, local (non-global) ideal subroutines, inheriting the monolithic synchronous \
    AGMWNetQ.finalizeWire barrier and the Finset.Nonempty-gated AGMWNetQ.abort. Real and ideal \
    fuels are separate: ucPullBridgeFuel bZ tA and \
    ucPullBridgeFuel bZ (tA * maliciousGMW2SimExtBound Cset), with the budget from \
    uc-typedpush-otc-polytime-sfe-twoparty-budgets. Covers: (1) pointwise zero-timeout bounds and \
    Game.IndistinguishableWithin transfers for every circuit family computing F and all possibly \
    unbounded adversaries and environments (call-independent errors over the two commitment \
    hybrids; error indexed by max tA 1 * bZ over fot Bool and call-independent unless \
    Cset = {1}; exact equality over fHComAndWord when both parties share corruption status); (2) \
    sampler-averaged bounds with query and fuel bounds only on the sampler support (uncapped \
    maliciousGMWCircuitFamilyRuntimeTarget over the two commitment hybrids, Profile.execCut over \
    fot Bool); (3) Profile.execCut transfers with simulators fixed before Cset and Z, for \
    SteadyAdversaryAdmissible adversaries (#5293), HasPolyRequestCost environments over all reply \
    sequences, uniform strict-PPT samplers, and pull-model ExecCap; (4) steadiness-free IsPPT \
    encBool real and ideal output laws transferred by equality of output distributions rather \
    than a Turing machine running the push scheduler; and (5) an honest submission run over \
    fHComAndWord at Cset = empty with exact real fuel threshold 9, in which both parties submit \
    inputs and observe that no output is released before delivery is scheduled. Honest \
    completion through wire evaluation, private openings, and output delivery is not proved."
