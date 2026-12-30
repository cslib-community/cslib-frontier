/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.TypedPushRandOfEUFCMA
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.TypedPushRandOfEUFCMA.Sharpness

/-!
# Collected results: `UC.TypedPush` randomized reactive SFE from EUF-CMA signatures and bit OT
-/

register_result "uc-typedpush-otc-reactivesfe-rand-eufcma-budgets" where
  title := "Per-activation external-query budgets and subroutine-query collapse for the randomized \
    multi-round reactive SFE simulator from EUF-CMA signatures and bit OT"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.isExtQueryBounded_reactiveRandOfEUFCMA_midSim,
    Cslib.Crypto.Protocols.UC.isQueryBounded_reactiveRandSimOfEUFCMA_sub_zero,
    Cslib.Crypto.Protocols.UC.isExtQueryBounded_reactiveRandSimOfEUFCMA
  ]
  review := .recorded
  scope := "Original library result (original := true, sources := []), \
    with no computational hardness assumptions (no S.EUFCMA or corruption threshold), for the \
    pull-based static-corruption simulator reactiveRandSimOfEUFCMA (all WordSignatureScheme S, all \
    n and t including n = 0, arbitrary cfg, wRand, and transition-circuit families C). Proves zero \
    external queries to fReactiveRandSFE on every nested Dolev-Strong/EUF-CMA broadcast (slot 0), \
    commitment-layer broadcast or bit-OT commitment (slot 1), and pairwise bit-OT multiplication \
    (slots e.succ.succ) activation, without unfolding multiDSWordSimOfEUFCMA, multiSyncSigSim, or \
    multiHComSimWord. Proves the linear per-activation external-query budget \
    reactiveRandSimOfEUFCMAExtBound Cset (0 when Cset = univ including n = 0, 3 when n = 1 and \
    Cset = empty, 2 when n >= 2 and Cset = empty, max 3 (|Cset| + 1) for nonempty proper Cset, \
    independent of S, t, kappa, cfg, wRand, and C) for reactiveRandSimOfEUFCMA and (when \
    Cset != univ) its intermediate hybridSim (reactiveSFESimOfEUFCMA ...). Total sampling-call \
    Machine.IsBounded bounds are omitted because multiHComSimWord is not exposed and exports no \
    public IsBounded lemma, and WordSignatureScheme.keyGen and sign carry no \
    OracleComp.IsQueryBounded fields. Pre-state sharpness is registered in \
    uc-typedpush-otc-reactivesfe-rand-eufcma-sharpness. (The forwarding reductions \
    reactiveRandOfEUFCMA_lower_handle_outer and reactiveRandOfEUFCMA_honest_handle_outer are \
    interface lemmas consumed by TypedPushRandOfEUFCMA and TypedPushRandOfEUFCMA.Sharpness.)"

register_result "uc-typedpush-otc-reactivesfe-rand-eufcma-sharpness" where
  title := "Pre-state external-query budget sharpness and initial-state pull-bridge \
    (ucTypedPushSystem) fuel-timeout separations for randomized multi-round reactive SFE from \
    EUF-CMA signatures and bit OT"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.not_isExtQueryBounded_reactiveRandSimOfEUFCMA_one_two,
    Cslib.Crypto.Protocols.UC.not_isExtQueryBounded_reactiveRandSimOfEUFCMA_empty_one,
    Cslib.Crypto.Protocols.UC.not_isExtQueryBounded_reactiveRandSimOfEUFCMA_card,
    Cslib.Crypto.Protocols.UC.not_isExtQueryBounded_reactiveRandSimOfEUFCMA_two,
    Cslib.Crypto.Protocols.UC.not_isExtQueryBounded_reactiveRandSimOfEUFCMA_pred,
    Cslib.Crypto.Protocols.UC.eval_run_ucTypedPush_reactiveRandOfEUFCMA_univ_repeat_threshold,
    Cslib.Crypto.Protocols.UC.eval_run_ucTypedPush_reactiveRandOfEUFCMA_one_startOpen_threshold,
    Cslib.Crypto.Protocols.UC.eval_run_ucTypedPush_reactiveRandOfEUFCMA_abort_repeat_threshold
  ]
  review := .recorded
  scope := "Original library result (original := true, sources := []), \
    holding for every WordSignatureScheme S, t, cfg, wRand, C, and (for fuel separations) F, with \
    no S.EUFCMA, hCeval, or corruption-threshold hypothesis. Proves sharpness of \
    reactiveRandSimOfEUFCMAExtBound (from uc-typedpush-otc-reactivesfe-rand-eufcma-budgets) over \
    arbitrary simulator pre-states whenever 0 < cfg.maxRounds kappa (and 0 < cfg.wOut kappa when \
    |Cset| = 1), refuting reactiveRandSimOfEUFCMAExtBound Cset - 1 across all four \
    non-full-corruption regimes; pre-state reachability from init is not claimed, and when \
    cfg.maxRounds kappa = 0 (or |Cset| = 1 with cfg.wOut kappa = 0) the bound is a sufficient \
    upper bound only. Also proves three initial-state ucTypedPushSystem scheduler fuel-timeout \
    separations (not protocol attacks; pull-bridge embedding only, not native push or ITM UC) \
    reusing repeatPushProbeEnv, pushProbeEnv, and advantage_typedPushGame_of_eval_run_eq_pure \
    (complementing uc-typedpush-pullbridge-fuel-sharpness): univ bZ-query 2*bZ+1 vs 4*bZ+1, n = 1 \
    empty startOpen ideal 6 vs 7 against real 5 when 0 < maxRounds kappa, and corruption-gated \
    abort bZ-query 2*bZ+1 at empty vs 4*bZ+1 at nonempty proper Cset."

register_result "uc-typedpush-otc-reactivesfe-rand-eufcma" where
  title := "Synchronous-barrier intermediate step: statically typed pull-bridge \
    (ucTypedPushSystem) lift of fixed-party single-session randomized multi-round reactive SFE \
    with abort from EUF-CMA signatures, two local fMultiSyncNet instances, and local bit OT, \
    with a single-party 2-round stateful honest run and real-side fuel threshold"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.eval_exec_ucTypedPushSystem_reactiveRandOfEUFCMA_eq_of_univ,
    Cslib.Crypto.Protocols.UC.ucTypedPush_reactiveRandOfEUFCMA_concrete_bound_of_syncBarrier,
    Cslib.Crypto.Protocols.UC.ucTypedPush_reactiveRandOfEUFCMA_exact_indist_of_syncBarrier,
    Cslib.Crypto.Protocols.UC.ucTypedPush_reactiveRandOfEUFCMA_empty_or_univ_indist_of_syncBarrier,
    Cslib.Crypto.Protocols.UC.ucTypedPush_reactiveRandOfEUFCMA_hybrid_hop_of_syncBarrier,
    Cslib.Crypto.Protocols.UC.ucTypedPush_reactiveRandOfEUFCMA_execCut_of_syncBarrier_of_eufCma,
    Cslib.Crypto.Protocols.UC.ucTypedPush_reactiveRandOfEUFCMA_dummy_of_syncBarrier_of_eufCma,
    Cslib.Crypto.Protocols.UC.ucTypedPush_reactiveRandOfEUFCMA_sampled_of_syncBarrier_of_eufCma,
    Cslib.Crypto.Protocols.UC.isPPT_real_exec_ucTypedPushSystem_reactiveRandOfEUFCMA_of_cost,
    Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_ucTypedPushSystem_reactiveRandOfEUFCMA_of_cost,
    Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_ucTypedPushSystem_reactiveRandOfEUFCMA_dummy_of_cost,
    Cslib.Crypto.Protocols.UC.exists_ucTypedPush_reactiveRandSFEOfEUFCMA_of_syncBarrier_of_eufCma,
    Cslib.Crypto.Protocols.UC.isQueryBounded_reactiveRandOfEUFCMALatchEnv,
    Cslib.Crypto.Protocols.UC.eval_exec_reactiveRandOfEUFCMA_latch_honest,
    Cslib.Crypto.Protocols.UC.eval_run_ucTypedPush_reactiveRandOfEUFCMA_latch_threshold
  ]
  review := .recorded
  scope := "Original intermediate step (original := true, \
    sources := []), lifting uc-reactive-rand-sfe-of-eufcma into this library's statically typed \
    three-role pull-to-push embedding ucTypedPushSystem (not native PushComponent adversaries or \
    EnvComponent environments, not adaptive corruptions, not Computational.Realizes, \
    Computational.BoundedEmulation, or Computational.ConcreteEmulates, not OT-only or PKI-free, \
    and not Canetti's ITM UC model). Fixed constants n and t (not functions of kappa), single \
    session, static corruption Cset, exact per-round fixed-length uniform tapes \
    BitString.uniformBits (wRand kappa) (no non-dyadic distributions). Only ideal subroutines are \
    strictly local: two separate fMultiSyncNet instances (per-session round-0 first-write-wins, \
    rogue-key-capable PKI, t + 1 rounds, independent honest n-party key tables, no joint-state \
    merging, 1-bit payload caps) and local bidirectional fot Bool in nested dynamic-SID sessions \
    per unordered pair (no OT reversal), with inline authenticated point-to-point channels and no \
    O(n^2) communication bound; no fMultiBCWord, shared broadcast transcript, fMultiSyncSigWord, \
    or fHCom2Word remains. Retains monolithic AuthGMWNetQ.finalizeWire, Finset.Nonempty-gated \
    AuthGMWNetQ.abort, and slot-1 MultiHComNetQ.abort. Uses separate real and ideal fuels \
    ucPullBridgeFuel bZ tA and ucPullBridgeFuel bZ (tA * reactiveRandSimOfEUFCMAExtBound Cset) \
    from uc-typedpush-otc-reactivesfe-rand-eufcma-budgets (no Machine.IsBounded sampling bounds; \
    pre-state sharpness and probe fuel separations are in \
    uc-typedpush-otc-reactivesfe-rand-eufcma-sharpness). WordSignatureScheme.EUFCMA (standard \
    unrestricted-message EUF-CMA against uniform strict oracle-PPT forgers) is assumed only in the \
    four _of_eufCma theorems (admissible, direct dummy, and support-only ucTypedPushSampled \
    Profile.execCut transfers from reactiveRandOfEUFCMAThresholdSource into \
    reactiveRandExecCutTarget, plus existential compilation; fixed n >= 1, unary-to-unary \
    maxRounds, wState, wIn, wRand, polynomial-time circuit code, plus unary wOut and \
    polynomial-time F for compilation, SteadyAdversaryAdmissible for general adversaries, \
    HasPolyRequestCost over all reply sequences, |Cset| <= t or Cset = univ, uniform strict-PPT \
    samplers, pull-model ExecCap). All other 11 theorems hold for every WordSignatureScheme \
    without S.EUFCMA: full-corruption exactness (no hCeval or threshold), pointwise \
    split/call-indexed/downward-closed authGMWEufCmaErr bounds (no explicit finite-control forger \
    runtime bounds), Cset = empty committed-AND-only bound (eliminating authGMWEufCmaErr), n <= 1 \
    exactness, unconditional Game.IndistinguishableWithin transfers (exact and empty-or-univ), \
    modular coin-sharing hybrid hop through reactiveRandProtocol, three steadiness-free \
    threshold-free IsPPT encBool output laws (transferred by equality of output distributions, not \
    a Turing machine executing the push scheduler), and a 45-query single-party 2-round stateful \
    1-bit latch honest run (n = 1, Cset = empty, wRand = 0, kappa = 0, all S, t, b0, b1, z; exact \
    real threshold 172 vs 173, ideal from 337 on; pairCount 1 = 0 and wRand = 0, so pairwise \
    bit-OT traffic, AND-gate sacrifice, multi-party Dolev-Strong relay, and nontrivial \
    random-tape XORing are not exercised)."
