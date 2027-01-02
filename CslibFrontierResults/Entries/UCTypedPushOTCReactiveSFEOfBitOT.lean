/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.TypedPushOfBitOT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.TypedPushOfBitOT.Budgets

/-!
# Collected results: `UC.TypedPush` multi-round reactive SFE over local ideal bit OT
-/

register_result "uc-typedpush-otc-reactivesfe-of-bitot-budgets" where
  title := "Exact per-activation external-query budgets, subroutine-query collapse, and \
    outer-query reduction for the multi-round reactive SFE simulator over local ideal bit OT"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.isQueryBounded_reactiveSFESimOfBitOT_sub_zero,
    Cslib.Crypto.Protocols.UC.reactiveSFESimOfBitOT_handle_outer,
    Cslib.Crypto.Protocols.UC.isExtQueryBounded_reactiveSFEOfBitOT_midSim_iff,
    Cslib.Crypto.Protocols.UC.exists_reactiveSFESimOfBitOT_finalizeOpen_gt_one,
    Cslib.Crypto.Protocols.UC.exists_reactiveSFESimOfBitOT_sendOpen_gt_two,
    Cslib.Crypto.Protocols.UC.exists_reactiveSFESimOfBitOT_finalizeWire_gt_card,
    Cslib.Crypto.Protocols.UC.isExtQueryBounded_reactiveSFESimOfBitOT_iff
  ]
  review := .recorded
  scope := "Original library result (original := true, sources := []), \
    with zero computational hardness assumptions, for the fixed-party, single-session, \
    static-corruption, pull-based simulator reactiveSFESimOfBitOT (all n including 0, arbitrary \
    ReactiveSFEParams and possibly non-uniform ReactiveSFECircuitFamily; not ITM UC). Proves zero \
    external queries on every nested commitment, multiplication, or bit-OT subroutine activation \
    (without unfolding multiHComSimWord or lower subroutine simulators), exact outer-query \
    forwarding through reactiveSFEOfBitOTOuterQ leaving all three nested subroutine-simulator \
    states unchanged, and exact if-and-only-if per-activation external-query characterizations \
    over all simulator pre-states: reactiveSFESimOfBitOTExtBound R wOut Cset (0 when Cset = univ \
    or (R = 0 and Cset = empty), 1 when R = 0 and Cset is nonempty proper, 2 when R > 0 and \
    Cset = empty for n >= 1, 3 when R > 0, |Cset| = 1, Cset != univ, and wOut > 0, and \
    |Cset| + 1 otherwise) and reactiveSFEOfBitOTMidSimExtBound R Cset (1 when Cset = univ, \
    Cset = empty, or R = 0, and |Cset| + 2 otherwise) for the intermediate hybridSim of \
    authGMWWordSimOfBitOT. Explicit pre-state lower-bound witnesses pinpoint the finalizeOpen, \
    sendOpen, and finalizeWire branches (pre-state reachability from init is not claimed; the \
    abort witness at R = 0 holds from every pre-state). Total sampling-call Machine.IsBounded \
    bounds are omitted because multiHComSimWord is not exposed and exports no public IsBounded or \
    PolyBounded lemma, and multiHComHybridWord, hComMulHybridWord, and comAndHybridWord likewise \
    export no public IsBounded or PolyBounded lemmas."

register_result "uc-typedpush-otc-reactivesfe-of-bitot" where
  title := "Synchronous-barrier intermediate step: statically typed pull-bridge \
    (ucTypedPushSystem) unconditional realization of fixed-party single-session multi-round \
    deterministic reactive SFE with abort over local ideal bit OT, with fuel sharpness and a \
    two-round single-party latch run"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.ucTypedPush_reactiveSFEOfBitOT_dummy_indist_of_syncBarrier,
    Cslib.Crypto.Protocols.UC.ucTypedPush_reactiveSFEOfBitOT_concrete_bound_of_syncBarrier,
    Cslib.Crypto.Protocols.UC.ucTypedPush_reactiveSFEOfBitOT_indistinguishableWithin_of_syncBarrier,
    Cslib.Crypto.Protocols.UC.ucTypedPush_reactiveSFEOfBitOT_indist_of_exact_of_syncBarrier,
    Cslib.Crypto.Protocols.UC.ucTypedPush_reactiveSFEOfBitOT_hybrid_hop_of_syncBarrier,
    Cslib.Crypto.Protocols.UC.ucTypedPush_reactiveSFEOfBitOT_callSource_bound_of_syncBarrier,
    Cslib.Crypto.Protocols.UC.ucTypedPush_reactiveSFEOfBitOT_execCut_dummy_witness_of_syncBarrier,
    Cslib.Crypto.Protocols.UC.ucTypedPush_reactiveSFEOfBitOT_execCut_witness_of_syncBarrier,
    Cslib.Crypto.Protocols.UC.isPPT_real_exec_ucTypedPushSystem_reactiveSFEOfBitOT_of_cost,
    Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_ucTypedPushSystem_reactiveSFEOfBitOT_of_cost,
    Cslib.Crypto.Protocols.UC.exists_ucTypedPush_reactiveSFEOfBitOT_of_syncBarrier,
    Cslib.Crypto.Protocols.UC.reactiveSFEOfBitOT_typedPush_unit_fuel_sharpness,
    Cslib.Crypto.Protocols.UC.reactiveSFEOfBitOT_typedPush_abort_fuel_sharpness,
    Cslib.Crypto.Protocols.UC.not_reactiveSFEOfBitOT_typedPush_indist_of_fuel_lt,
    Cslib.Crypto.Protocols.UC.isQueryBounded_reactiveSFEOfBitOTLatchEnv,
    Cslib.Crypto.Protocols.UC.eval_exec_reactiveSFEOfBitOT_latch,
    Cslib.Crypto.Protocols.UC.eval_run_ucTypedPushSystem_reactiveSFEOfBitOT_latch_threshold
  ]
  review := .recorded
  scope := "Original library result (original := true, \
    sources := []), with zero computational hardness assumptions, in this library's statically \
    typed three-role pull-to-push embedding ucTypedPushSystem (embedded pull-model wrappers \
    ucProtoComp, ucAdvComp, ucEnvComp only; not native PushComponent adversaries or EnvComponent \
    environments, not adaptive corruptions, not Computational.Realizes or \
    Computational.BoundedEmulation, and not Canetti's ITM UC model). Fixed constant party count \
    n, single session, static corruption Cset, deterministic transitions, corruption-gated abort, \
    local (non-global) ideal bit OT fot Bool in nested dynamic-SID sessions in both directions per \
    unordered pair (no OT reversal), inheriting the monolithic synchronous barriers and abort \
    activations, implicit non-equivocating authenticated broadcast via shared transcripts, and \
    inline authenticated point-to-point channels of AuthGMWWordOfBitOT. Uses the exact simulator \
    external-query budgets from uc-typedpush-otc-reactivesfe-of-bitot-budgets with separate real, \
    intermediate, and ideal ucPullBridgeFuel schedules (total sampling-call Machine.IsBounded \
    bounds are omitted). Covers: (1) pointwise zero-timeout, coin-free external-query advantage \
    bound reactiveSFEOfBitOTErr, call-independent authGMWOfBitOTBaseErr for downward-closed Cset \
    (including empty and univ; unlike fullCorruptionSim-wrapped simulators, \
    reactiveSFESimOfBitOT does not switch to local simulation at univ, and ComAnd exports only \
    advantage_comAnd_le), exact equality for n <= 1, direct dummy and general-adversary \
    Game.IndistinguishableWithin transfers, and the three-fuel modular hybrid hop through \
    reactiveSFEProtocol (all n including 0, all Cset including univ, coin-free first-hop call \
    count max (reactiveSFEHybridBudget n cfg C kappa) 1 * (max tA 1 * bZ)); (2) for n >= 1 and \
    unary-computable maxRounds, wState, wIn, and circuit code, call-indexed \
    (reactiveSFEOfBitOTCallSource to uncapped reactiveSFECallTarget, bounds only on sampler \
    support) and Profile.execCut (direct dummy and SteadyAdversaryAdmissible general adversary, \
    HasPolyRequestCost environments, uniform strict-PPT samplers, pull-model ideal ExecCap) \
    transfers, steadiness-free real and ideal IsPPT encBool output \
    laws transferred via isPPT_typedPush_of_eq (not a Turing machine executing the push scheduler \
    directly), and the end-to-end existential lift for every deterministic polynomial-time \
    transition F; (3) exact arbitrary-bZ initial-state fuel-timeout separations on \
    repeatPushProbeEnv (ucPullBridgeFuel bZ 0 ideal vs. ucPullBridgeFuel bZ 1 real on the Unit \
    outer query, and ucPullBridgeFuel bZ 1 ideal on abort for nonempty proper Cset, matching \
    budget 1 at maxRounds = 0; higher 2, 3, and |Cset| + 1 budgets at maxRounds > 0 remain \
    sufficient rather than tight from init on repeatPushProbeEnv; scheduler timeouts only, not \
    protocol attacks) plus ucTypedPushGame fuel-deficit refutation; and (4) a \
    45-query two-round stateful single-party 1-bit latch (n = 1, maxRounds = 2, \
    wState = wIn = wOut = 1, Cset = empty) delivering [false] in round 0 before submitting round \
    1 and delivering [b0] in round 1, with exact real threshold 172 vs. 173 (< 181) and ideal \
    completion from 255 on (< 271); because pairCount 1 = 0, pairwise bit-OT traffic and AND-gate \
    sacrifice are not exercised."
