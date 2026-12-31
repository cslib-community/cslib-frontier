/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Impossibility.Signature
import CslibFrontier.Crypto.Protocols.UC.Impossibility.Signature.TypedPush

/-!
# Collected results: statistical call-bounded UC impossibility for ideal signatures (`fsig`)
-/

open Cslib.Crypto.Protocols.UC in
register_result "uc-impossibility-signature" where
  title := "Statistical call-bounded plain-model UC impossibility and quantitative trade-off for \
    ideal signatures (fsig)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    PlainSigScheme.toProtocol_isBounded,
    PlainSigScheme.toProtocol_polyBounded,
    isQueryBounded_honestSigEnv,
    eval_exec_honestSigEnv_toProtocol,
    isQueryBounded_sigForgeEnv,
    isExtQueryBounded_sigForgeEnv,
    eval_exec_fsig_sigForgeEnv_eq_pure_false,
    succProbability_exec_fsig_sigForgeEnv_eq_zero,
    isQueryBounded_forgePredictEnv,
    isExtQueryBounded_forgePredictEnv,
    eval_exec_real_forgePredictEnv,
    exists_sigPredictor,
    correctProb_le_advantage_add,
    not_emulatesDummyWithin_fsig,
    not_realizesWithin_fsig,
    not_realizes_fsig
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []; background context: \
    Canetti 2004 ePrint 2003/239 Sections 2.2-2.3, Canetti2020) defining the plain-model own-key \
    signature protocol wrapper PlainSigScheme.toProtocol (with call budgets and honest relaying \
    correctness via honestSigEnv) and proving concrete quantitative trade-offs and statistical \
    call-bounded UC impossibility against fsig at C = empty (Realizes / RealizesWithin / \
    EmulatesDummyWithin, not computational PPT UC). Explicitly notes that computationally, \
    sigProtocol realizes fsig via sig_emulatesOn in UC/Constructions/UCSignature/Realize.lean. \
    In the statistical call-bounded model where local computation is unbounded, even with own-key \
    delivery a constant-budget (6 calls, zero coin draws) predictor environment forgePredictEnv \
    achieves real acceptance probability within arbitrary delta > 0 of scheme.correctProb k \
    (msg k), whereas against fsig every simulator S (even unbounded) forces acceptance \
    probability identically 0. Simulators S k C are fixed before the environment. Includes closed \
    non-vacuous witnesses constSigScheme (correctProb = 1), halfSigScheme \
    (0 < correctProb = 1/2 < 1), and rejectSigScheme (correctProb = 0, exact baseline tightness)."

open Cslib.Crypto.Protocols.UC.TypedPush in
register_result "uc-impossibility-signature-typedpush" where
  title := "Statically typed pull-bridge (UC.TypedPush) lift of statistical UC signature \
    impossibility"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    eval_run_honestSigEnv_typedPush,
    eval_run_forgePredictEnv_real_typedPush,
    eval_run_sigForgeEnv_ideal_typedPush_eq,
    not_plainSig_typedPush_indistinguishableWithin_of_lt
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []; background context: \
    Canetti 2004 ePrint 2003/239, Canetti2020) lifting the statistical call-bounded own-key \
    impossibility for PlainSigScheme.toProtocol against fsig into the embedded three-role \
    pull-to-push wrapper ucTypedPushSystem / ucTypedPushGame. Covers sufficient-fuel \
    (ucPullBridgeFuel) run equivalences for honestSigEnv (fuel >= 37), forgePredictEnv \
    (fuel >= 25), and ideal fsig runs (PMF.pure (some false), requiring simulator external-query \
    bound tS and ideal fuel ucPullBridgeFuel 6 tS because run distinguishes timeout none from \
    some false), together with concrete ucTypedPushGame statistical refutation \
    not_plainSig_typedPush_indistinguishableWithin_of_lt for arbitrary unbounded simulators S and \
    arbitrary ideal fuel schedules fuelI (using \
    eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false) whenever eps k r < correctProb k \
    (msg k). Applies strictly to embedded pull-model wrappers (ucProtoComp, ucAdvComp, \
    ucEnvComp), not arbitrary native PushComponent or EnvComponent participants or ITM UC \
    (Canetti2020); ucPullBridgeFuel bounds are sufficient rather than per-instance minimal."
