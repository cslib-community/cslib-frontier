/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Impossibility.RandomOracle.Defs
import CslibFrontier.Crypto.Protocols.UC.Impossibility.RandomOracle.RealWorld
import CslibFrontier.Crypto.Protocols.UC.Impossibility.RandomOracle.IdealWorld
import CslibFrontier.Crypto.Protocols.UC.Impossibility.RandomOracle.RandomOracle
import CslibFrontier.Crypto.Protocols.UC.Impossibility.RandomOracle.TypedPush

/-!
# Collected results: plain-model unauthenticated-network UC impossibility for `fro`
-/

open Cslib.Crypto.Protocols.UC.RO in
register_result "uc-impossibility-ro-defs" where
  title := "Plain-model unauthenticated-network RO protocol budgets and split-view / \
    unpredictability environment budgets"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    PlainROProtocol.toProtocol_isBounded,
    PlainROProtocol.toProtocol_polyBounded,
    isExtQueryBounded_honestROEnv,
    isExtQueryBounded_splitViewROEnv,
    isExtQueryBounded_predictROEnv,
    isQueryBounded_splitViewROEnv,
    isQueryBounded_predictROEnv
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []; background context: \
    Canetti2020, CanettiDPW2007) defining the plain-model two-party unauthenticated-network \
    protocol wrapper PlainROProtocol.toProtocol (independent per-party init0/init1, O(1) pair \
    state S0 x S1 without closure chaining, empty initial network state, no setup, honest party \
    outputs never overwritten) matching the pull-port (Query, Value) interface of fro 2 sample \
    and froDyadic 2 Query bits, together with protocol call budgets and external/total call \
    budgets of honestROEnv, splitViewROEnv (external 2 * |preSched| + |midSched| + 2), and \
    predictROEnv (external |preSched| + 1)."

open Cslib.Crypto.Protocols.UC.RO in
register_result "uc-impossibility-ro-real" where
  title := "Exact real-world execution laws for plain-model unauthenticated-network RO protocols"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    eval_exec_real_honestROEnv,
    eval_exec_real_splitViewROEnv,
    eval_exec_real_predictROEnv,
    splitAgreeProb_add_splitDisagreeProb
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []; background context: \
    Canetti2020) establishing exact real-world execution distribution equalities against \
    dummyAdversary at C = empty for honestROEnv (matching honestAgreeGame), splitViewROEnv \
    (matching splitDisagreeGame), and predictROEnv (matching splitAgreeGame), together with the \
    exact complementarity splitAgreeProb + splitDisagreeProb = 1."

open Cslib.Crypto.Protocols.UC.RO in
register_result "uc-impossibility-ro-ideal" where
  title := "Exact ideal-world consistency and marginal laws against fro for unbounded simulators"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    eval_exec_fro_honestROEnv_eq_pure_true,
    eval_exec_fro_splitViewROEnv_eq_pure_false,
    eval_exec_fro_predictROEnv,
    succProbability_exec_fro_predictROEnv_le
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []; background context: \
    Canetti2020, CanettiDPW2007) proving exact ideal-world execution laws against fro 2 sample \
    at C = empty for every simulator S (even computationally unbounded): PMF.pure true for \
    honestROEnv, PMF.pure false for splitViewROEnv, exact marginal (sample kappa (q kappa)).eval \
    for predictROEnv (reusing evalRandomOracle_repeat), and the pointwise pMax acceptance bound."

open Cslib.Crypto.Protocols.UC.RO in
register_result "uc-impossibility-ro" where
  title := "Plain-model unauthenticated-network UC impossibility and consistency-vs-\
    unpredictability trade-off for ideal local random oracle (fro)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    advantage_splitViewROEnv_eq_splitDisagreeProb,
    one_sub_le_advantage_splitViewROEnv_add_predictROEnv,
    not_emulatesDummyWithin_fro,
    not_realizesWithin_fro,
    not_realizes_fro,
    not_realizes_froDyadic
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []; background context: \
    Canetti2020, CanettiDPW2007) proving the completeness-free quantitative trade-off 1 - pMax \
    <= adv(splitViewROEnv) + adv(predictROEnv) against fro 2 sample for every unbounded \
    simulator S at C = empty, concrete single-kappa and asymptotic statistical call-bounded UC \
    impossibility (EmulatesDummyWithin, RealizesWithin, Realizes), and the sharp threshold \
    1 <= bits kappa for froDyadic 2 Query bits. Formalized in the statistical call-bounded UC \
    model (simulators S k C are fixed before Z). Includes closed non-vacuous private witnesses \
    (honest-consistent uniform relay protocol, constant-zero protocol, rejecting protocol, \
    fractional 1/4 coin-flip protocol, and two-phase random-mask handshake)."

open Cslib.Crypto.Protocols.UC.RO.TypedPush in
register_result "uc-impossibility-ro-typedpush" where
  title := "Statically typed pull-bridge (UC.TypedPush) lift of plain-model UC random-oracle \
    impossibility"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    eval_run_honestROEnv_real_typedPush,
    eval_run_splitViewROEnv_real_typedPush,
    eval_run_predictROEnv_real_typedPush,
    eval_run_splitViewROEnv_ideal_typedPush_eq,
    one_sub_le_advantage_typedPush_splitView_add_predict,
    not_plainRO_typedPush_indistinguishableWithin_of_lt,
    not_plainRO_typedPush_negligible,
    not_plainRO_typedPush_negligible_froDyadic
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []; background context: \
    Canetti2020) lifting the plain-model unauthenticated-network UC impossibility and 1 - pMax \
    consistency-vs-unpredictability trade-off for PlainROProtocol.toProtocol against fro / \
    froDyadic into the embedded three-role pull-to-push wrapper ucTypedPushSystem / \
    ucTypedPushGame. Covers sufficient-fuel (ucPullBridgeFuel from IsExtQueryBounded) run \
    equivalences, unconditional concrete ucTypedPushGame trade-off and refutations for arbitrary \
    unbounded simulators S and arbitrary ideal fuel schedules fuelI (using \
    eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false and \
    eval_run_ucTypedPushSystem_some_le, with no simulator query bound or ideal fuel assumption), \
    and asymptotic per-(C, Z) impossibility including sharp 1 <= bits kappa for froDyadic. \
    Applies strictly to embedded pull-model wrappers (ucProtoComp, ucAdvComp, ucEnvComp), not \
    arbitrary native PushComponent or EnvComponent participants or ITM UC (Canetti2020); \
    ucPullBridgeFuel bounds are sufficient rather than per-instance minimal."
