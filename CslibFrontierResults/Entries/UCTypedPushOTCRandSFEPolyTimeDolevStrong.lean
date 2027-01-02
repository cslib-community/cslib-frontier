/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.TypedPushPolyTimeDolevStrong
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.TypedPushPolyTimeDolevStrong.Budgets
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.TypedPushPolyTimeDolevStrong.Sharpness

/-!
# Collected results: `UC.TypedPush` randomized poly-time SFE over threshold Dolev-Strong
-/

open Cslib.Crypto.Protocols.UC in
register_result "uc-typedpush-otc-randsfe-polytime-dolevstrong-budgets" where
  title := "Concrete per-activation external-query budgets and subroutine-query collapse for \
    threshold Dolev-Strong randomized SFE simulators"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    isExtQueryBounded_randSFEOfDolevStrong_midSim,
    isExtQueryBounded_randSFEOfDolevStrongBitOT_midSim,
    isQueryBounded_randSFESimOfDolevStrong_sub_zero,
    isQueryBounded_randSFESimOfDolevStrongBitOT_sub_zero,
    isExtQueryBounded_randSFESimOfDolevStrong,
    isExtQueryBounded_randSFESimOfDolevStrongBitOT
  ]
  review := .recorded
  scope := "Original library result (original := true, sources := []), \
    with no computational hardness assumptions, for the pull-based fixed-(n, t) static-corruption \
    simulators randSFESimOfDolevStrong and randSFESimOfDolevStrongBitOT (all n including 0, all t, \
    arbitrary widths and circuit families). Proves zero external queries on every nested \
    Dolev-Strong, commitment, multiplication, or bit-OT subroutine activation (without unfolding \
    multiDSWordSim, multiHComSimWord, hCom2BitOTSimWord, or hComMulWordSimOfBitOT), and \
    per-activation external-query budget randSFESimOfDolevStrongExtBound Cset (0 when Cset = univ, \
    3 when n = 1 and Cset = empty, 2 when n >= 2 and Cset = empty, 2 * |Cset| + 4 under partial \
    corruption, independent of kappa, t, widths, and the circuit) for both simulators and (when \
    Cset != univ) their intermediate hybridSim layers. Total sampling-call Machine.IsBounded \
    bounds are omitted because multiHComSimWord is not exposed and exports no public IsBounded \
    lemma."

open Cslib.Crypto.Protocols.UC in
register_result "uc-typedpush-otc-randsfe-polytime-dolevstrong-sharpness" where
  title := "Pre-state sharpness of simulator external-query budgets for threshold Dolev-Strong \
    randomized SFE"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    not_isExtQueryBounded_randSFESimOfDolevStrong_empty_one,
    not_isExtQueryBounded_randSFESimOfDolevStrongBitOT_empty_one,
    not_isExtQueryBounded_randSFESimOfDolevStrong_pred,
    not_isExtQueryBounded_randSFESimOfDolevStrongBitOT_pred
  ]
  review := .recorded
  scope := "Original library result (original := true, sources := []), \
    with no computational hardness assumptions, proving pre-state sharpness of \
    randSFESimOfDolevStrongExtBound for both randSFESimOfDolevStrong and \
    randSFESimOfDolevStrongBitOT: at n = 1, Cset = empty (refuting budget 2 via startOpen on the \
    zero-barrier wire) and at every nonempty proper Cset whenever 0 < wOut kappa (refuting \
    budget 2 * |Cset| + 3 via sendOpen on the first masked output wire). Reachability of the \
    witness pre-states from init is not claimed. (The .abort reductions are interface lemmas \
    consumed by TypedPushPolyTimeDolevStrong.)"

open Cslib.Crypto.Protocols.UC in
register_result "uc-typedpush-otc-randsfe-polytime-dolevstrong" where
  title := "Synchronous-barrier intermediate step: statically typed pull-bridge \
    (ucTypedPushSystem) lift of broadcast-free randomized and deterministic poly-time SFE over \
    threshold Dolev-Strong and local bit OT"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    ucTypedPush_randSFEOfDolevStrong_concrete_bound_of_syncBarrier_of_card_le,
    ucTypedPush_randSFEOfDolevStrong_indistinguishableWithin_of_syncBarrier_of_card_le,
    exists_ucTypedPush_randSFEOfDolevStrong_fsfeRandPolyTime_of_syncBarrier_of_card_le,
    exists_ucTypedPush_randSFEOfDolevStrong_fsfePolyTime_of_syncBarrier_of_card_le,
    ucTypedPush_randSFEOfDolevStrongBitOT_concrete_bound_of_syncBarrier_of_card_le,
    ucTypedPush_randSFEOfDolevStrongBitOT_indistinguishableWithin_of_syncBarrier_of_card_le,
    ucTypedPush_randSFEOfDolevStrongBitOT_indist_of_exact_of_syncBarrier_of_card_le,
    exists_ucTypedPush_randSFEOfDolevStrongBitOT_fsfeRandPolyTime_of_syncBarrier_of_card_le,
    exists_ucTypedPush_randSFEOfDolevStrongBitOT_fsfePolyTime_of_syncBarrier_of_card_le,
    eval_run_ucTypedPushSystem_randSFEOfDolevStrong_univ_probe_threshold,
    eval_run_ucTypedPushSystem_randSFEOfDolevStrongBitOT_univ_probe_threshold,
    eval_run_ucTypedPushSystem_randSFEOfDolevStrong_abort_threshold,
    eval_run_ucTypedPushSystem_randSFEOfDolevStrongBitOT_abort_threshold
  ]
  review := .recorded
  scope := "Original intermediate step (original := true, \
    sources := []), with no computational hardness assumptions, in this library's statically \
    typed three-role pull-to-push embedding ucTypedPushSystem (not native PushComponent \
    adversaries or EnvComponent environments, not adaptive corruptions, not \
    Computational.Realizes or Computational.BoundedEmulation, and not Canetti's ITM UC model). \
    Fixed constant (n, t), single session, static corruption Cset with |Cset| <= t or Cset = univ \
    for emulation (implicit strict-PPT constants can be exponential in n * (t + 2) via \
    DolevStrong.dsGrowthConst). Neither fMultiBCWord nor any shared broadcast transcript remains, \
    but monolithic synchronous AuthGMWNetQ.finalizeWire and Finset.Nonempty-gated \
    AuthGMWNetQ.abort barriers remain (plus slot-1 MultiHComNetQ.abort in the bit-OT variant); \
    remaining ideal subroutines are local (DolevStrong.fMultiSyncSigWord, fMultiHComWord, and \
    pairwise fHComMulWord in the first variant; two separate local DolevStrong.fMultiSyncSigWord \
    instances and local bidirectional fot Bool with inline authenticated point-to-point channels \
    in the second). Uses the shared simulator external-query budgets from \
    uc-typedpush-otc-randsfe-polytime-dolevstrong-budgets (with pre-state sharpness in \
    uc-typedpush-otc-randsfe-polytime-dolevstrong-sharpness; separate real and ideal fuels \
    ucPullBridgeFuel bZ tA and ucPullBridgeFuel bZ (tA * randSFESimOfDolevStrongExtBound Cset); \
    total sampling-call Machine.IsBounded bounds are omitted). Covers pointwise zero-timeout \
    bounds, Game.IndistinguishableWithin transfers, full fsfeRandPolyTime and \
    zero-tape deterministic fsfePolyTime lifts (SteadyAdversaryAdmissible adversaries, \
    HasPolyRequestCost over all reply sequences for Profile.execCut, uniform strict-PPT samplers, \
    and steadiness-free/threshold-free IsPPT encBool output laws via equality of output \
    distributions), and reversed equal-fuel timeout separations (univ: ideal 2 vs. 3, real 4 vs. \
    5; nonempty proper Cset on .abort: real 5, ideal 6 vs. 7). Single-party honest completion \
    witnesses are deferred to a follow-up PR."
