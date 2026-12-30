/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.TypedPush
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.TypedPush.Budgets
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.TypedPush.Sharpness

/-!
# Collected results: typed-push (`UC.TypedPush`) single-sender OT-based homomorphic commitment
-/

open Cslib.Crypto.Protocols.UC.TypedPush in
register_result "uc-typedpush-othomcom-hcom-budgets" where
  title := "Exact per-activation simulator external-query budgets and pre-state tightness for \
    single-sender OT-based homomorphic commitment in UC.TypedPush"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    hComSim0Word_isExtQueryBounded_iff,
    hComBitOTSimWord_isExtQueryBounded_iff,
    not_isExtQueryBounded_hComSim0Word_sub_one,
    not_isExtQueryBounded_hComBitOTSimWord_sub_one
  ]
  review := .recorded
  scope := "Independent formulation (original := true, sources := [], zero computational hardness \
    assumptions; background literature: Canetti2020, CanettiFischlin2001) establishing exact \
    per-activation external ideal-network query budgets hComSimExtQueries (0 for {0, 1}, 1 for \
    {1} and empty, 2 for {0}, independent of cap and kappa) over arbitrary simulator pre-states \
    for both hComSim0Word and the bit-OT-composed simulator hComBitOTSimWord, together with sharp \
    pre-state tightness refutations whenever C != Finset.univ. The 2-query witness at C = {0} \
    uses recvOpen [] false (replicate (4 * kappa) false) from setupPassed = true, and the \
    1-query witnesses at empty and {1} use sendCommit 0 from committerSetup = true; all hold \
    without positivity assumptions on cap or kappa. Quantifies over all simulator pre-states \
    rather than only single-step reachable states from {}, and claims no equivalence with \
    polynomial-time ITM UC (Canetti2020)."

open Cslib.Crypto.Protocols.UC.TypedPush in
register_result "uc-typedpush-othomcom-hcom-sharpness" where
  title := "Scheduler-fuel timeout sharpness on party-query and sendCommit probes for embedded \
    UC.TypedPush single-sender OT-based homomorphic commitment"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    hComWord_typedPush_party_fuel_sharpness,
    hComBitOTWord_typedPush_party_fuel_sharpness,
    hComWord_typedPush_sendCommit_fuel_sharpness,
    hComBitOTWord_typedPush_sendCommit_fuel_sharpness,
    not_hComWord_typedPush_indistinguishableWithin_of_fuel_lt,
    not_hComBitOTWord_typedPush_indistinguishableWithin_of_fuel_lt
  ]
  review := .recorded
  scope := "Independent formulation (original := true, sources := [], zero computational hardness \
    assumptions; background literature: Canetti2020) proving exact scheduler-fuel timeout \
    thresholds and advantage-1 truncation separations for hComProtocol0Word and \
    hComBitOTWordProtocol against fHComWord 0 cap (with hComSim0Word and hComBitOTSimWord) in \
    ucTypedPushSystem. On repeatPushProbeEnv (.inl p) bZ, ideal runs complete from \
    ucPullBridgeFuel bZ 0 while real dummy-adversary runs require ucPullBridgeFuel bZ 1, across \
    all cap, C, bZ, kappa, and z. On hComSendCommitProbeEnv bZ (startCommitterSetup followed by \
    bZ copies of sendCommit 0) whenever 0 not in C, ideal runs complete from 4 * bZ + 3 while \
    real dummy-adversary runs require 4 * bZ + 5 = ucPullBridgeFuel (bZ + 1) 1, giving advantage 1 \
    in both truncation directions. Separations reflect scheduler timeout truncation (none mapped \
    to false), not protocol attacks; higher C = {0} query bounds remain sufficient upper bounds. \
    Applies strictly to embedded pull-model wrappers in ucTypedPushSystem, not native push \
    components or ITM UC (Canetti2020)."

open Cslib.Crypto.Protocols.UC.TypedPush in
register_result "uc-typedpush-othomcom-hcom" where
  title := "Statically typed pull-bridge (UC.TypedPush) advantage upper bounds, execution-capped \
    PPT lifts, and honest completion for single-sender OT-based homomorphic commitment"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    hComWord_typedPush_concrete_bound,
    hComWord_exact_dummy_typedPush_indistinguishableWithin,
    hComWord_dummy_typedPush_indistinguishableWithin,
    hComWord_typedPush_indistinguishableWithin,
    hComBitOTWord_typedPush_concrete_bound,
    hComBitOTWord_exact_dummy_typedPush_indistinguishableWithin,
    hComBitOTWord_dummy_typedPush_indistinguishableWithin,
    hComBitOTWord_typedPush_indistinguishableWithin,
    hComWord_typedPush_execCut_concrete_bound,
    hComWord_typedPush_dummy_execCut,
    hComWord_typedPush_admissible_execCut,
    isPPT_real_exec_hComWord_typedPush_execCut,
    isPPT_ideal_exec_hComWord_typedPush_execCut,
    hComBitOTWord_typedPush_dummy_execCut,
    hComBitOTWord_typedPush_admissible_execCut,
    isPPT_real_exec_hComBitOTWord_typedPush_execCut,
    isPPT_ideal_exec_hComBitOTWord_typedPush_execCut,
    eval_run_hCom0HonestEnv_typedPush
  ]
  review := .recorded
  scope := "Independent formulation (original := true, sources := [], zero computational hardness \
    assumptions; background literature: Canetti2020, CanettiFischlin2001) lifting the two-party, \
    single-session, static-corruption word-state realizations of fHComWord 0 cap \
    (hComProtocol0Word over dynamic-SID fotFixedLen and hComBitOTWordProtocol over nested \
    dynamic-SID fot Bool) into the embedded pull-to-push bridge ucTypedPushSystem and \
    ucTypedPushGame. Covers pointwise concrete zero-timeout and advantage upper bounds \
    ((kappa + 1) * 2^(-kappa) for hComProtocol0Word, max (kappa + 1) (2 * kappa) * 2^(-kappa) for \
    hComBitOTWordProtocol), exact zero-error corruption regimes (0 not in C or 1 in C for \
    hComProtocol0Word, 0 in C iff 1 in C for hComBitOTWordProtocol), \
    Game.IndistinguishableWithin transfers with separate real and ideal \
    ucPullBridgeFuel schedules, RuntimeBudget-indexed and asymptotic Profile.execCut lifts with \
    external-query bounds strictly inside Computational.Close (never gating target eligibility or \
    Tests admission), closed uniform strict-PPT IsPPT output-law transfers (steadiness-free for \
    hComProtocol0Word, inheriting hComBitOTExecCutSource for hComBitOTWordProtocol; transferred \
    via eval_exec_ucTypedPushSystem rather than a TM executing the push scheduler directly), and \
    honest-run completion of hCom0HonestEnv at sufficient (not minimal) fuel \
    ucPullBridgeFuel (4 * kappa + 17) 1 for C = empty. Wrapper-only: quantifies strictly over \
    embedded pull-model wrappers (ucProtoComp, ucAdvComp, ucEnvComp), not arbitrary native \
    PushComponent or EnvComponent participants; inherits static corruption C : Finset (Fin 2), \
    inline authenticated outer channels, SteadyAdversaryAdmissible and polynomial-time unary \
    environment request-cost bounds in Profile.execCut sources, and uniform strict-PPT \
    auxiliary-input samplers in Computational.Close; no equivalence with ITM UC (Canetti2020) is \
    claimed."
