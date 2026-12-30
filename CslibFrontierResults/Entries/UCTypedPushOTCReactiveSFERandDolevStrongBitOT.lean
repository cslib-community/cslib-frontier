/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.TypedPushRandOfDolevStrongBitOT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.TypedPushRandOfDolevStrongBitOT.Budgets
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.TypedPushRandOfDolevStrongBitOT.Sharpness

/-!
# Collected results: `UC.TypedPush` randomized reactive SFE over Dolev-Strong and bit OT
-/

open Cslib.Crypto.Protocols.UC in
register_result "uc-typedpush-otc-reactivesfe-rand-ds-bitot-budgets" where
  title := "Per-activation external-query budgets and subroutine-query collapse for the \
    randomized reactive SFE simulator over Dolev-Strong and bit OT"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    isExtQueryBounded_reactiveRandOfDolevStrongBitOT_midSim,
    isQueryBounded_reactiveRandSimOfDolevStrongBitOT_sub_zero,
    isExtQueryBounded_reactiveRandSimOfDolevStrongBitOT
  ]
  review := .recorded
  scope := "Original library result (original := true, sources := []), \
    with no computational hardness assumptions and no corruption-threshold premise, for the \
    pull-based static-corruption simulator reactiveRandSimOfDolevStrongBitOT (all n including 0, \
    all t, arbitrary ReactiveSFEParams, wRand, and transition-circuit families). Proves zero \
    external queries on every nested subroutine activation (outer Dolev-Strong slot 0, slot-1 \
    multiHComWordSimOfDolevStrongBitOT including its inner Dolev-Strong slot, and every pairwise \
    hComMulWordSimOfBitOT / fot Bool slot) without unfolding multiDSWordSim, multiHComSimWord, or \
    hComMulWordSimOfBitOT, plus per-activation external-query budget \
    reactiveRandSimOfDolevStrongBitOTExtBound Cset (0 when Cset = univ, 3 when n = 1 and \
    Cset = empty via AuthGMWBCRelay.relay1OpenReady, 2 when n >= 2 and Cset = empty, and \
    max (|Cset| + 1) 3 under partial corruption, independent of t, kappa, cfg, wRand, and C) for \
    reactiveRandSimOfDolevStrongBitOT and (when Cset != univ) its intermediate hybridSim. Total \
    sampling-call Machine.IsBounded bounds are omitted because multiHComSimWord is not exposed and \
    exports no public IsBounded lemma. (Interface reductions \
    reactiveRandOfDolevStrongBitOT_honest_handle_outer, \
    reactiveRandOfDolevStrongBitOT_honest_init_one, and \
    reactiveRandOfDolevStrongBitOT_runFrom_back_empty are consumed by the sibling Sharpness \
    module.)"

open Cslib.Crypto.Protocols.UC in
register_result "uc-typedpush-otc-reactivesfe-rand-ds-bitot-sharpness" where
  title := "Pre-state external-query budget sharpness and initial-state ucTypedPushSystem \
    fuel-timeout separations for randomized reactive SFE over Dolev-Strong and bit OT"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    not_isExtQueryBounded_reactiveRandSimOfDolevStrongBitOT_one_empty,
    not_isExtQueryBounded_reactiveRandSimOfDolevStrongBitOT_empty_one,
    not_isExtQueryBounded_reactiveRandSimOfDolevStrongBitOT_sendOpen,
    not_isExtQueryBounded_reactiveRandSimOfDolevStrongBitOT_finalizeWire,
    not_isExtQueryBounded_reactiveRandSimOfDolevStrongBitOT_pred,
    ucTypedPush_reactiveRandOfDolevStrongBitOT_univ_probe_threshold,
    ucTypedPush_reactiveRandOfDolevStrongBitOT_repeat_real_sharpness,
    ucTypedPush_reactiveRandOfDolevStrongBitOT_repeat_ideal_sharpness,
    ucTypedPush_reactiveRandOfDolevStrongBitOT_one_startOpen_threshold,
    not_ucTypedPush_reactiveRandOfDolevStrongBitOT_indist_of_fuel_lt
  ]
  review := .recorded
  scope := "Original library result (original := true, sources := []), \
    with no computational hardness assumptions and no corruption-threshold premise (fixed n, all \
    t, single session, static corruption, embedded pull-bridge ucTypedPushSystem only). Proves: \
    (1) pre-state sharpness of reactiveRandSimOfDolevStrongBitOTExtBound whenever \
    0 < cfg.maxRounds kappa across all four non-full-corruption regimes, unified in \
    not_isExtQueryBounded_reactiveRandSimOfDolevStrongBitOT_pred (requiring 0 < cfg.wOut kappa \
    only when |Cset| = 1; pre-state reachability from init is not claimed, and at \
    cfg.maxRounds kappa = 0 all wire indices are out of bounds); and (2) sharp initial-state \
    scheduler-timeout separations (not protocol attacks) reusing pushProbeEnv and \
    repeatPushProbeEnv (complementing uc-typedpush-pullbridge-fuel-sharpness): full corruption \
    ideal 2 vs. 3 against real 4 vs. 5 on any query, all-bZ inner-Unit ideal \
    ucPullBridgeFuel bZ 0 vs. real ucPullBridgeFuel bZ 1 for every Cset, all-bZ outer-Unit ideal \
    ucPullBridgeFuel bZ 1 for every Cset != univ, reversed ordering at n = 1, Cset = empty on \
    startOpen 0 0 0 (ideal 6 vs. 7 against real 5 whenever 0 < cfg.maxRounds kappa), and a \
    fuel-deficit refutation of Game.IndistinguishableWithin."

open Cslib.Crypto.Protocols.UC in
register_result "uc-typedpush-otc-reactivesfe-rand-ds-bitot" where
  title := "Synchronous-barrier intermediate step: statically typed pull-bridge \
    (ucTypedPushSystem) broadcast-free randomized multi-round reactive n-party SFE emulation over \
    local fMultiSyncSigWord and bit OT (threshold |Cset| <= t or Cset = univ), with a two-round \
    single-party honest run"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    eval_exec_ucTypedPush_reactiveRandOfDolevStrongBitOT_eq_compose,
    eval_exec_ucTypedPush_reactiveRandOfDolevStrongBitOT_eq_of_univ,
    ucTypedPush_reactiveRandOfDolevStrongBitOT_concrete_of_syncBarrier_of_card_le,
    ucTypedPush_reactiveRandOfDolevStrongBitOT_indist_of_syncBarrier_of_card_le,
    ucTypedPush_reactiveRandOfDolevStrongBitOT_indist_exact_of_syncBarrier_of_card_le,
    ucTypedPush_reactiveRandOfDolevStrongBitOT_hybrid_hop_of_syncBarrier_of_card_le,
    ucTypedPush_reactiveRandOfDolevStrongBitOT_callSource_of_syncBarrier_of_card_le,
    ucTypedPush_reactiveRandOfDolevStrongBitOT_source_of_syncBarrier_of_card_le,
    ucTypedPush_reactiveRandOfDolevStrongBitOT_execCut_dummy_of_syncBarrier_of_card_le,
    ucTypedPush_reactiveRandOfDolevStrongBitOT_execCut_of_syncBarrier_of_card_le,
    isPPT_real_exec_ucTypedPush_reactiveRandOfDolevStrongBitOT_of_cost,
    isPPT_ideal_exec_ucTypedPush_reactiveRandOfDolevStrongBitOT_of_cost,
    isPPT_ideal_exec_ucTypedPush_reactiveRandSimOfDolevStrongBitOT_of_cost,
    exists_ucTypedPush_reactiveRandOfDolevStrongBitOT_of_syncBarrier_of_card_le,
    isQueryBounded_reactiveRandOfDolevStrongBitOTHonestEnv,
    eval_exec_reactiveRandOfDolevStrongBitOT_honest,
    eval_run_ucTypedPush_reactiveRandOfDolevStrongBitOT_honest_threshold
  ]
  review := .recorded
  scope := "Original intermediate step (original := true, \
    sources := []), with no computational hardness assumptions, in the statically typed \
    three-role pull-to-push embedding ucTypedPushSystem (not native PushComponent adversaries or \
    EnvComponent environments, not adaptive corruptions, not Computational.Realizes or \
    Computational.BoundedEmulation, and not Canetti's ITM UC model). Fixed constant n and t, \
    single session, static corruption Cset (closeness requires |Cset| <= t or Cset = univ; \
    t = n - 1 covers all subsets for n >= 1), exact per-round uniform tapes \
    BitString.uniformBits (wRand kappa), and corruption-gated abort. No fMultiBCWord or shared \
    broadcast transcript remains; dual-slot expansion leaves two separate local (non-global, \
    simulator-emulated) DolevStrong.fMultiSyncSigWord instances (t + 1 rounds, 1-bit payload cap) \
    and local bidirectional pairwise fot Bool (no OT reversal), with inline authenticated \
    point-to-point channels and retained monolithic synchronous AuthGMWNetQ.finalizeWire, \
    Finset.Nonempty-gated AuthGMWNetQ.abort, and slot-1 MultiHComNetQ.abort barriers. Uses \
    separate real and ideal fuels ucPullBridgeFuel bZ tA and \
    ucPullBridgeFuel bZ (tA * reactiveRandSimOfDolevStrongBitOTExtBound Cset) from \
    uc-typedpush-otc-reactivesfe-rand-ds-bitot-budgets (total sampling-call Machine.IsBounded \
    bounds are omitted). Covers: (1) dual-slot expansion, hCeval-free full-corruption exactness, \
    pointwise zero-timeout and coin-free external-query advantage bound \
    reactiveRandOfDolevStrongBitOTErr, call-independent authGMWOfBitOTBaseErr for downward-closed \
    Cset, threshold-free pairCount n committed-AND bound at Cset = empty, exact equality for \
    Cset = univ or n <= 1, Game.IndistinguishableWithin transfers, and the modular coin-sharing \
    hybrid hop through reactiveRandProtocol (all n including 0, all t); (2) for n >= 1 and unary \
    maxRounds, wState, wIn, wRand, and uniform circuit code (strict-PPT constants may be \
    exponential in n * (t + 2) via DolevStrong.dsGrowthConst), call-indexed (bounds only on \
    sampler support), uncapped, and Profile.execCut (dummy and general SteadyAdversaryAdmissible, \
    HasPolyRequestCost environments over all reply sequences, uniform strict-PPT samplers, \
    pull-model ExecCap) transfers, steadiness-free and threshold-free IsPPT encBool output laws \
    (real, composed ideal, and direct dummy-simulator ideal, needing hF on the ideal side, \
    transferred by equality of output distributions rather than a Turing machine running the push \
    scheduler), and a single-compilation existential transfer for arbitrary polynomial-time F; \
    and (3) a sequential 45-query, two-round stateful 1-bit delay-latch single-party honest \
    completion witness (n = 1, arbitrary t, maxRounds = 2, wState = 1, wIn = 1, wRand = 0, \
    wOut = 1, Cset = empty) with exact real threshold 172 vs. 173 and ideal completion from 337 \
    on (pairCount 1 = 0 and wRand = 0, so multi-party Dolev-Strong relay, pairwise bit-OT \
    traffic, random-tape XORing, and AND-gate sacrifice are not exercised)."
