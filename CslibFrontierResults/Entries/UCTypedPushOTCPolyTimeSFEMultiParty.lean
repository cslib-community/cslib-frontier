/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.TypedPushPolyTimeSFEMultiParty

/-!
# Collected results: `UC.TypedPush` multi-party polynomial-time SFE under `syncBarrier`
-/

open Cslib.Crypto.Protocols.UC in
register_result "uc-typedpush-otc-polytime-sfe-multiparty-budgets" where
  title := "Per-activation external-query budgets, subroutine-query collapse, and \
    explicit-broadcast total-call budgets for the three multi-party polytime SFE malicious GMW \
    constructions (OfBC, OfHCom2, OfHCom2OT)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    isExtQueryBounded_polyTimeSFEMultiParty_composeSim_univ,
    isExtQueryBounded_maliciousGMWCircuitFamilySimOfBC,
    isBounded_maliciousGMWCircuitFamilySimOfBC,
    isBounded_maliciousGMWCircuitFamilyProtocolOfBC,
    isExtQueryBounded_maliciousGMWCircuitFamilySimOfHCom2,
    isExtQueryBounded_maliciousGMWCircuitFamilySimOfHCom2OT,
    isQueryBounded_maliciousGMWCircuitFamilySimOfBC_sub_zero,
    isQueryBounded_maliciousGMWCircuitFamilySimOfHCom2_sub_zero,
    isQueryBounded_maliciousGMWCircuitFamilySimOfHCom2OT_sub_zero
  ]
  review := .recorded
  scope := "Original library result (original := true, sources := []), \
    no hardness assumptions, for the fixed-n, single-session, static-corruption, pull-based \
    machines underlying PolyTimeSFEMultiParty (all n including 0, arbitrary widths and circuit \
    families). Proves 0 external queries on every subroutine activation (without unfolding \
    multiHComSimWord or lower simulators), 0 external queries at Cset = univ for every \
    maliciousGMWCircuitFamilyComposeSim, the shared maliciousGMWCircuitFamilySimExtBound Cset \
    (0 at univ, 2 at empty for n >= 1, 2 * |Cset| + 4 otherwise) for OfHCom2 and OfHCom2OT, and \
    maliciousGMWOfBCSimExtBound Cset (same except 3 at n = 1, empty due to relay1OpenReady's two \
    peekSim polls before startOpen) for OfBC, independent of kappa, widths, and C. Pre-state \
    sharpness at n = 1, empty is recorded in uc-typedpush-otc-polytime-sfe-multiparty-witnesses; \
    for n >= 2, the nonzero branches are sufficient and not proved tight here. For OfBC only, \
    proves sufficient Machine.IsBounded budgets authGMWBCProtocolBudget n (not claimed minimal) \
    and maliciousGMWOfBCSimCallBound Cset (1 at univ for n >= 2 covers one unifBool draw on \
    off-image pairwise states). Total-call bounds for OfHCom2 and OfHCom2OT are omitted because \
    multiHComSimWord is not exposed and exports no public IsBounded lemma."

open Cslib.Crypto.Protocols.UC in
register_result "uc-typedpush-otc-polytime-sfe-multiparty-witnesses" where
  title := "Single-party pre-state budget sharpness, embedded UC.TypedPush (ucTypedPushSystem) \
    fuel-timeout separations, and single-party ideal honest completion for multi-party polytime \
    SFE (fsfePolyTime) under syncBarrier (OfBC, OfHCom2, OfHCom2OT)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    not_isExtQueryBounded_maliciousGMWOfBCSim_one_two,
    not_isExtQueryBounded_maliciousGMWOfHCom2Sim_one_one,
    not_isExtQueryBounded_maliciousGMWOfHCom2OTSim_one_one,
    eval_run_ucTypedPush_polyTimeSFEMultiParty_unit_repeat_threshold,
    not_ucTypedPush_polyTimeSFEMultiParty_indist_of_fuel_lt,
    eval_run_ucTypedPush_polyTimeSFEMultiParty_univ_probe_threshold,
    eval_run_ucTypedPush_maliciousGMWOfBC_abort_threshold,
    eval_run_ucTypedPush_maliciousGMWOfHCom2_abort_threshold,
    eval_run_ucTypedPush_maliciousGMWOfHCom2OT_abort_threshold,
    eval_run_ucTypedPush_maliciousGMWOfBC_one_startOpen_threshold,
    isCostBounded_polyTimeSFEMultiPartyHonestEnv,
    isQueryBounded_polyTimeSFEMultiPartyHonestEnv,
    eval_exec_fsfePolyTime_maliciousGMWOfBC_honest_ideal,
    eval_exec_fsfePolyTime_maliciousGMWOfHCom2_honest_ideal,
    eval_exec_fsfePolyTime_maliciousGMWOfHCom2OT_honest_ideal
  ]
  review := .recorded
  scope := "Original library result (original := true, sources := []), \
    no hardness assumptions, in embedded ucTypedPushSystem (not native PushComponent or ITM UC), \
    accompanying uc-typedpush-otc-polytime-sfe-multiparty-budgets and \
    uc-typedpush-otc-polytime-sfe-multiparty. Covers: (1) pre-state sharpness at n = 1, Cset = \
    empty over arbitrary simulator pre-states (reachability from init is not claimed): OfBC \
    refutes 2 for every circuit family (matching 3) and OfHCom2 / OfHCom2OT refute 1 on the \
    explicit 1-bit 0-gate identity circuit (matching 2); for n >= 2, nonzero \
    branches of both bounds are sufficient and not proved tight here; (2) fuel-timeout separations \
    (scheduler timeouts, not attacks) reusing repeatPushProbeEnv, pushProbeEnv, and \
    advantage_typedPushGame_of_eval_run_eq_pure: multi-query Unit-channel thresholds \
    (ucPullBridgeFuel bZ 1 vs. 0) and Game.IndistinguishableWithin refutation, full-corruption \
    pushProbeEnv (ideal 2/3 vs. real 4/5), and initial-state two-hop pushProbeEnv (ideal 6 vs. 7 \
    against real 5) on partial-corruption .abort (all three) and OfBC n = 1, empty .step \
    (.startOpen 0 0 0); and (3) weighted/total budgets (18 calls, 0 coins) and pull-model ideal \
    completion of polyTimeSFEMultiPartyHonestEnv against fsfePolyTime at n = 1, wIn = wOut = 1, \
    Cset = empty, F = Prod.snd on the explicit 0-gate identity circuit (not the compiled circuit; \
    pairCount 1 = 0, so pairwise traffic, broadcast receive, and AND sacrifice are not exercised; \
    real-side typed-push thresholds are in uc-typedpush-otc-polytime-sfe-multiparty)."

open Cslib.Crypto.Protocols.UC in
register_result "uc-typedpush-otc-polytime-sfe-multiparty" where
  title := "Synchronous-barrier intermediate step: embedded UC.TypedPush (ucTypedPushSystem) \
    unconditional realization of fixed-party single-session deterministic multi-party polytime \
    SFE (fsfePolyTime) with abort under syncBarrier (OfBC, OfHCom2, OfHCom2OT), with \
    Profile.execCut, IsPPT, and single-party honest-run thresholds"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    isQueryBounded_run_maliciousGMWOfBC_typedPush,
    ucTypedPush_maliciousGMWOfBC_fsfePolyTime_concrete_of_syncBarrier,
    ucTypedPush_maliciousGMWOfHCom2_fsfePolyTime_concrete_of_syncBarrier,
    ucTypedPush_maliciousGMWOfHCom2OT_fsfePolyTime_concrete_of_syncBarrier,
    ucTypedPush_maliciousGMWOfBC_fsfePolyTime_indist_of_syncBarrier,
    ucTypedPush_maliciousGMWOfHCom2_fsfePolyTime_indist_of_syncBarrier,
    ucTypedPush_maliciousGMWOfHCom2OT_fsfePolyTime_indist_of_syncBarrier,
    ucTypedPush_maliciousGMWOfHCom2OT_fsfePolyTime_indist_exact_of_syncBarrier,
    isPPT_exec_ucTypedPush_maliciousGMWOfBC_fsfePolyTime_of_cost,
    isPPT_exec_ucTypedPush_maliciousGMWOfHCom2_fsfePolyTime_of_cost,
    isPPT_exec_ucTypedPush_maliciousGMWOfHCom2OT_fsfePolyTime_of_cost,
    exists_maliciousGMWOfBC_typedPush_fsfePolyTime_of_syncBarrier,
    exists_maliciousGMWOfHCom2_typedPush_fsfePolyTime_of_syncBarrier,
    exists_maliciousGMWOfHCom2OT_typedPush_fsfePolyTime_of_syncBarrier,
    eval_run_ucTypedPush_maliciousGMWOfBC_honest_threshold,
    eval_run_ucTypedPush_maliciousGMWOfHCom2_honest_threshold,
    eval_run_ucTypedPush_maliciousGMWOfHCom2OT_honest_threshold
  ]
  review := .recorded
  scope := "Original intermediate library result (original := true, sources := []), \
    no hardness assumptions, in embedded ucTypedPushSystem (not native \
    PushComponent/EnvComponent, adaptive corruptions, ITM UC, unrestricted \
    Computational.Realizes, or BoundedEmulation). Fixed n, single session, static Cset, retaining \
    synchronous finalizeWire and abort gated by nonempty Cset: OfBC uses explicit local \
    fMultiBCWord, fMultiHComWord, and pairwise fHComMulWord; OfHCom2 uses pairwise fHCom2Word and \
    fHComMulWord with implicit broadcast; OfHCom2OT uses pairwise fHCom2Word and fot Bool with \
    inline channels and implicit broadcast (none builds broadcast from point-to-point channels). \
    Compiles F directly via exists_circuitFamily_eval_exec_eq_fsfePolyTime and \
    witness_fsfeCircuitFamily_fsfePolyTime to expose hC and explicit compSim D A. Covers: \
    (1) OfBC real/ideal reachable-run sampling bounds; (2) pointwise and \
    Game.IndistinguishableWithin lifts for all n including 0 (exact at empty or univ for OfBC and \
    OfHCom2 via multiHComErr; for OfHCom2OT, coin-free max tA 1 * bZ, call-independent \
    authGMWOfHCom2OTBaseErr when downward closed, exact only at n <= 1); (3) for n >= 1, \
    steadiness-free real/ideal IsPPT encBool laws (by output-law equality, not a TM running the \
    push scheduler), and single-compilation exists_* headlines (dummy Profile.execCut witness, \
    uncapped and Profile.execCut lifts with SteadyAdversaryAdmissible, HasPolyRequestCost over \
    all reply sequences, uniform strict-PPT samplers, pull-model ExecCap, and for OfHCom2OT a \
    polynomial call bound on absorbAdversary unless downward closed); and (4) single-party \
    honest-run thresholds on the explicit 0-gate identity circuit (real 68 vs. 69 < 73, ideal \
    >= 133 < 145 for OfBC or >= 101 < 109 for OfHCom2 and OfHCom2OT; fuel-timeout separations and \
    n = 1, empty pre-state sharpness live in uc-typedpush-otc-polytime-sfe-multiparty-witnesses)."
