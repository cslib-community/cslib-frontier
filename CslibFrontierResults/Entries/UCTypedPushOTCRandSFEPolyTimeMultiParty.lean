/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.TypedPushPolyTimeMultiParty
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.TypedPushPolyTimeMultiParty.Thresholds

/-!
# Collected results: `UC.TypedPush` multi-party randomized polynomial-time SFE
-/

register_result "uc-typedpush-otc-randsfe-polytime-multiparty-budgets" where
  title := "Exact per-activation external-query budgets of the three multi-party randomized SFE \
    simulators over broadcast, commitment, and bit-OT hybrids"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.isExtQueryBounded_randSFESimOfHCom2_iff,
    Cslib.Crypto.Protocols.UC.isExtQueryBounded_randSFESimOfHCom2OT_iff,
    Cslib.Crypto.Protocols.UC.isExtQueryBounded_randSFESimOfBC_iff,
    Cslib.Crypto.Protocols.UC.isExtQueryBounded_randSFESimOfBC,
    Cslib.Crypto.Protocols.UC.isExtQueryBounded_randSFESimOfHCom2,
    Cslib.Crypto.Protocols.UC.isExtQueryBounded_randSFESimOfHCom2OT,
    Cslib.Crypto.Protocols.UC.isLeast_extQueryBound_randSFESimOfBC,
    Cslib.Crypto.Protocols.UC.isLeast_extQueryBound_randSFESimOfHCom2,
    Cslib.Crypto.Protocols.UC.isLeast_extQueryBound_randSFESimOfHCom2OT,
    Cslib.Crypto.Protocols.UC.isLeast_extQueryBound_randSFESimOfBC_empty_one,
    Cslib.Crypto.Protocols.UC.isLeast_extQueryBound_randSFESimOfHCom2_empty_one,
    Cslib.Crypto.Protocols.UC.isLeast_extQueryBound_randSFESimOfHCom2OT_empty_one
  ]
  review := .recorded
  scope := "Original library result (original := true, sources := []) supporting #1212 and #5285, \
    with no computational hardness assumptions, for the fixed-n, single-session, \
    static-corruption, pull-based simulators randSFESimOfBC, randSFESimOfHCom2, and \
    randSFESimOfHCom2OT (arbitrary widths and circuit families). For every b, the \
    external-query budget b holds for each simulator exactly when it holds for randSFESimOfBitOT \
    (for randSFESimOfBC when n != 1; at b = 0 both hold iff Cset = univ). The least budget is \
    2 * |Cset| + 4 at every nonempty proper \
    Cset with 0 < wOut kappa, and at n = 1 and empty Cset it is 3 for randSFESimOfBC and 2 for the \
    other two. Upper bounds are 0 at univ and 2 at empty Cset for n >= 2. Sharpness ranges over \
    arbitrary simulator pre-states (reachability from init is not claimed). No lower bound is \
    claimed at empty Cset for n >= 2 or when wOut kappa = 0. Private coins are uncharged and total \
    sampling-call Machine.IsBounded bounds are not stated."

register_result "uc-typedpush-otc-randsfe-polytime-multiparty-thresholds" where
  title := "Exact boundary realizations and exact ucTypedPushSystem fuel thresholds for \
    multi-party randomized SFE over broadcast, commitment, and bit-OT hybrids"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.eval_exec_randSFESimOfHCom2_outerEnv,
    Cslib.Crypto.Protocols.UC.eval_exec_randSFESimOfHCom2OT_outerEnv,
    Cslib.Crypto.Protocols.UC.eval_exec_randSFEOfHCom2_eq_of_empty_or_univ,
    Cslib.Crypto.Protocols.UC.eval_exec_randSFEOfHCom2OT_eq_of_univ_or_le_one,
    Cslib.Crypto.Protocols.UC.eval_run_ucTypedPushSystem_randSFECompose_univ_probe_threshold,
    Cslib.Crypto.Protocols.UC.isQueryBounded_randSFEOuterEnv_honest,
    Cslib.Crypto.Protocols.UC.eval_run_ucTypedPushSystem_randSFEOfHCom2_honest_threshold,
    Cslib.Crypto.Protocols.UC.eval_run_ucTypedPushSystem_randSFEOfHCom2OT_honest_threshold
  ]
  review := .recorded
  scope := "Original library result (original := true, sources := []) supporting #1212 and #5285, \
    with no computational hardness assumptions, for the fixed-n, single-session, \
    static-corruption protocols of RandSFE.OfMultiParty. (1) Outer-scheduling environments have \
    the same ideal output distribution under randSFESimOfHCom2, randSFESimOfHCom2OT, and \
    randSFESimOfBitOT for every corruption set (including univ and n = 0). (2) \
    randSFEProtocolOfHCom2 realizes \
    fsfeRandCircuitFamily with equal output distributions at empty Cset and univ, and \
    randSFEProtocolOfHCom2OT at univ and for n <= 1. (3) At univ, bZ coin-sharing probes \
    complete at ideal fuel exactly 2 * bZ + 1 and real fuel exactly 4 * bZ + 1, for every \
    subprotocol composed into randSFEHybrid. (4) An 18-query honest run of the 1-bit identity \
    function (n = 1, wRand = 0, empty Cset) under dummyAdversary has exact real threshold 68 vs. \
    69 over pairwise commitments and over bit OT, with ideal completion from 101 on; it exercises \
    no pairwise sessions, tape XORing, or AND-gate sacrifice, and excludes the \
    explicit-broadcast protocol. Timeout gaps are scheduler timeouts, not attacks."

register_result "uc-typedpush-otc-randsfe-polytime-multiparty" where
  title := "Synchronous-barrier intermediate step: statically typed pull-bridge \
    (ucTypedPushSystem) unconditional lift of multi-party randomized polynomial-time SFE \
    (fsfeRandPolyTime) over ideal explicit broadcast, pairwise commitments, and local bit OT"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.exists_ucTypedPush_randSFEOfBC_fsfeRandPolyTime_of_syncBarrier,
    Cslib.Crypto.Protocols.UC.exists_ucTypedPush_randSFEOfHCom2_fsfeRandPolyTime_of_syncBarrier,
    Cslib.Crypto.Protocols.UC.exists_ucTypedPush_randSFEOfHCom2OT_fsfeRandPolyTime_of_syncBarrier
  ]
  review := .recorded
  scope := "Original intermediate step toward #1212, #5285, and #5293 (original := true, \
    sources := []), with no computational hardness assumptions, in this library's statically \
    typed three-role pull-to-push embedding ucTypedPushSystem (not native PushComponent \
    adversaries or EnvComponent environments, not adaptive corruptions, not \
    Computational.Realizes or Computational.BoundedEmulation, and not Canetti's ITM UC model). \
    Fixed party count n >= 1, single session, static corruption, uniform-tape one-shot \
    polynomial-time functions fsfeRandPolyTime n wIn wRand wOut F, inheriting the monolithic \
    synchronous barriers and abort activations and inline authenticated point-to-point channels \
    of RandSFE.OfMultiParty over local ideal (fMultiBCWord, fMultiHComWord, fHComMulWord), \
    (fHCom2Word, fHComMulWord), or (fHCom2Word, fot Bool); the last two assume implicit \
    authenticated broadcast. Real and ideal fuels are ucPullBridgeFuel bZ tA and \
    ucPullBridgeFuel bZ (tA * B Cset) with the budgets B of \
    uc-typedpush-otc-randsfe-polytime-multiparty-budgets. Covers: (1) pointwise zero-timeout and \
    advantage bounds, call-indexed for bit OT with a call-free bound at downward-closed Cset, and \
    exact equality at empty Cset and univ (for bit OT, at univ or n <= 1); (2) \
    Game.IndistinguishableWithin transfers over arbitrary resource types; (3) direct \
    dummyAdversary Profile.execCut witnesses, concrete (ucTypedPushSampled) and asymptotic \
    Profile.execCut transfers with SteadyAdversaryAdmissible adversaries, HasPolyRequestCost \
    environments, uniform strict-PPT samplers, and pull-model ExecCap; and (4) steadiness-free \
    IsPPT encBool output laws transferred via equality of output distributions rather than a \
    Turing machine running the push scheduler."
