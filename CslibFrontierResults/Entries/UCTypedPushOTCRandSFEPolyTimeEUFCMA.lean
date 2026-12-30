/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.TypedPushPolyTimeEUFCMA

/-!
# Collected results: `UC.TypedPush` randomized polynomial-time SFE from EUF-CMA signatures
-/

open Cslib.Crypto.Protocols.UC in
register_result "uc-typedpush-otc-randsfe-polytime-eufcma-budgets" where
  title := "Per-activation external-query budgets, subroutine-query collapse, and broadcast \
    overhead for the EUF-CMA randomized SFE simulator"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    isExtQueryBounded_randSFEOfEUFCMA_broadcastSim,
    isExtQueryBounded_randSFEOfEUFCMA_midSim,
    isQueryBounded_randSFESimOfEUFCMA_sub_zero,
    isExtQueryBounded_randSFESimOfEUFCMA
  ]
  review := .recorded
  scope := "Original library result (original := true, sources := []), without assuming \
    WordSignatureScheme.EUFCMA, for the pull-based static-corruption simulator \
    randSFESimOfEUFCMA (all n including 0, all t, arbitrary widths and circuit families), reusing \
    shared helpers from AuthGMWSimWordState.QueryBounds, MaliciousGMW.CircuitFamily.Budgets, and \
    UC.ComposeStepConcrete. Proves \
    the 2-query bound on maliciousGMWCircuitFamilyBroadcastSimOfEUFCMA, zero external queries on \
    every nested Dolev-Strong, commitment, multiplication, or bit-OT subroutine activation \
    (without unfolding multiDSWordSimOfEUFCMA or multiHComSimWord), and per-activation \
    external-query budget randSFESimOfEUFCMAExtBound Cset (0 when Cset = univ, 3 when n = 1 and \
    Cset = empty, 2 when n >= 2 and Cset = empty, and 2 * |Cset| + 4 under partial corruption, \
    independent of S, t, kappa, widths, and the circuit) for randSFESimOfEUFCMA and (when \
    Cset != univ) its intermediate hybridSim. Total sampling-call Machine.IsBounded bounds are \
    omitted because lower subroutine simulators export no public IsBounded lemma. (The \
    honest-branch abort reduction randSFEOfEUFCMA_honest_handle_abort is an interface lemma \
    consumed by TypedPushPolyTimeEUFCMA.)"

open Cslib.Crypto.Protocols.UC in
register_result "uc-typedpush-otc-randsfe-polytime-eufcma" where
  title := "Synchronous-barrier intermediate step: statically typed pull-bridge \
    (ucTypedPushSystem) realization of fixed-party single-session randomized polynomial-time SFE \
    with abort from EUF-CMA signatures and local bit OT"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    ucTypedPush_randSFEOfEUFCMA_concrete_bound_of_syncBarrier,
    ucTypedPush_randSFEOfEUFCMA_indistinguishableWithin_of_syncBarrier,
    ucTypedPush_randSFEOfEUFCMA_hybrid_hop_of_syncBarrier,
    ucTypedPush_randSFEOfEUFCMA_execCut_witness_of_syncBarrier_of_eufCma,
    isPPT_real_exec_ucTypedPushSystem_randSFEOfEUFCMA_of_cost,
    isPPT_ideal_exec_ucTypedPushSystem_randSFEOfEUFCMA_of_cost,
    exists_randSFEOfEUFCMA_ucTypedPush_fsfeRandPolyTime_of_syncBarrier_of_eufCma,
    exists_randSFEOfEUFCMA_ucTypedPush_fsfePolyTime_of_syncBarrier_of_eufCma,
    eval_run_ucTypedPushSystem_randSFEOfEUFCMA_univ_probe_threshold,
    eval_run_ucTypedPushSystem_randSFEOfEUFCMA_abort_threshold
  ]
  review := .recorded
  scope := "Original intermediate step (original := true, sources := []) in this library's \
    statically typed three-role pull-to-push embedding ucTypedPushSystem (not native \
    PushComponent adversaries or EnvComponent environments, not adaptive corruptions, not \
    Computational.Realizes or Computational.BoundedEmulation, not a PKI-free or OT-only protocol, \
    and not Canetti's ITM UC model). Fixed constant party count n >= 1 (for asymptotic/emulation \
    results; pointwise bounds, budgets, and the Cset = univ fuel threshold hold for all n >= 0) \
    and threshold t, single session, static corruption Cset (with Cset.card <= t or Cset = univ \
    for bounds and emulation), two separate local fMultiSyncNet instances (per-session round-0 \
    rogue-key-capable key registration, independent honest key tables, 1-bit payload caps), and \
    local bidirectional fot Bool (no fMultiBCWord, shared broadcast transcript, or \
    fMultiSyncSigWord), retaining monolithic synchronous AuthGMWNetQ.finalizeWire, \
    AuthGMWNetQ.abort, and slot-1 MultiHComNetQ.abort. Only the execution-cut witness and \
    polynomial-time emulation theorems assume WordSignatureScheme.EUFCMA; pointwise two-forger \
    bounds (including the Cset = univ exact-equality conjunct), Game.IndistinguishableWithin, the \
    modular hybrid hop through randSFEProtocolOfBCBitOT, steadiness-free IsPPT encBool output laws \
    (with no F premise on the real law), and both asymmetric initial-state fuel-timeout \
    separations (ideal 2 vs. 3 against real 4 vs. 5 at Cset = univ, and ideal 6 vs. 7 against real \
    5 on .abort for every nonempty proper Cset) hold without S.EUFCMA. Uses \
    randSFESimOfEUFCMAExtBound Cset from uc-typedpush-otc-randsfe-polytime-eufcma-budgets; total \
    sampling-call Machine.IsBounded bounds are omitted. Profile transfers target \
    Computational.Profile.execCut with SteadyAdversaryAdmissible adversaries, HasPolyRequestCost \
    environments over all reply sequences, and uniform strict-PPT samplers, placing adversary \
    external-query budgets strictly inside Computational.Close."
