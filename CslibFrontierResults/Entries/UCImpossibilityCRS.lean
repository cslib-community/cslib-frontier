/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Impossibility.CRS
import CslibFrontier.Crypto.Protocols.UC.Impossibility.CRS.TypedPush

/-!
# Collected results: plain-model UC impossibility for ideal CRS (`fcrs`)
-/

open Cslib.Crypto.Protocols.UC in
register_result "uc-impossibility-crs" where
  title := "Plain-model UC impossibility and concrete quantitative trade-offs for ideal CRS \
    (fcrs) without setup or authenticated channels"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    eval_exec_fcrs_pollBothEnv,
    eval_exec_fcrs_pollBothEnv_disagree,
    eval_exec_fcrs_pollBothEnv_some,
    eval_exec_fcrs_pollBothEnv_eq,
    isQueryBounded_honestCRSEnv,
    isExtQueryBounded_honestCRSEnv,
    honestCRSEnv_polyBounded,
    eval_exec_real_honestCRSEnv,
    isQueryBounded_splitCRSEnv,
    isExtQueryBounded_splitCRSEnv,
    splitCRSEnv_polyBounded,
    eval_exec_real_splitCRSEnv,
    succProbability_exec_real_splitCRSEnv,
    disagreeProb_le_advantage_split,
    one_sub_maxAtom_le_advantages,
    not_emulatesDummyWithin_fcrs,
    not_realizesWithin_fcrs,
    not_realizes_fcrs
  ]
  corollaries := [
    PlainCRSProtocol.toProtocol_isBounded,
    PlainCRSProtocol.toProtocol_polyBounded
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []; background context: \
    Canetti-Fischlin 2001 Section 3, Canetti2020) proving concrete quantitative plain-model \
    trade-offs and UC impossibility against the two-party local ideal CRS functionality \
    fcrs 2 sample at C = empty in the library's static-corruption, call-bounded, statistical UC \
    execution model (EmulatesDummyWithin, RealizesWithin, Realizes; not computational PPT ITM \
    UC). Models arbitrary r-round two-party protocols PlainCRSProtocol with independent private \
    unauthenticated network ports (CRSNetQ / CRSNetR). The split-execution partition environment \
    splitCRSEnv runs party 0 and party 1 against independent local clones, achieving exact real \
    disagreement probability disagreeProb (honestMarg0 P k (r k)) (honestMarg1 P k (r k)) against \
    exact ideal probability 0 in fcrs 2 sample for every simulator S (even unbounded). Combining \
    with three honest-run checks yields the round-independent bound \
    1 - maxAtom (sample k).eval <= 3 * epsH + epsS, refuting Realizes whenever \
    1 - maxAtom (sample k).eval is eventually bounded below by a positive constant c. Does not \
    cover authenticated-channel impossibility or environment-dependent simulators. Includes closed \
    non-vacuous witnesses constCRSProtocol (0), coinCRSProtocol (2-round XOR coin flip, 1/2), and \
    localCoinCRSProtocol (0-round, 1/2)."

open Cslib.Crypto.Protocols.UC.TypedPush in
register_result "uc-impossibility-crs-typedpush" where
  title := "Statically typed pull-bridge (UC.TypedPush) lift and fuel-deficit separation for \
    plain-model UC CRS impossibility"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    eval_run_honestCRSEnv_real_typedPush,
    eval_run_splitCRSEnv_real_typedPush,
    eval_run_pollBothEnv_ideal_typedPush,
    disagreeProb_le_typedPush_advantage,
    one_sub_maxAtom_le_typedPush_advantage,
    not_plainCRS_typedPush_indistinguishableWithin_of_lt,
    not_plainCRS_typedPush_of_fuel_lt
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []; background context: \
    Canetti-Fischlin 2001 Section 3, Canetti2020) lifting the plain-model fcrs impossibility \
    surface into the embedded three-role pull-to-push wrapper ucTypedPushSystem / ucTypedPushGame. \
    Covers sufficient-fuel (ucPullBridgeFuel) run equivalences for honestCRSEnv, splitCRSEnv, and \
    ideal pollBothEnv runs against fcrs 2 sample, concrete ucTypedPushGame trade-offs \
    disagreeProb <= eps k res and 1 - maxAtom (sample k).eval <= 4 * eps k res, refutation \
    whenever 4 * eps k res < 1 - maxAtom (sample k).eval, and a scheduler fuel-deficit sharpness \
    separation on repeatPushProbeEnv holding even for deterministic constCRSProtocol \
    (1 - maxAtom = 0). Applies strictly to embedded pull-model wrappers (ucProtoComp, ucAdvComp, \
    ucEnvComp), not arbitrary native PushComponent or EnvComponent participants or ITM UC \
    (Canetti2020); ucPullBridgeFuel bounds are sufficient rather than per-instance minimal."
