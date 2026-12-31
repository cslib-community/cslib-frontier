/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Impossibility.APAKE
import CslibFrontier.Crypto.Protocols.UC.Impossibility.APAKE.TypedPush

/-!
# Collected results: plain-model UC impossibility for augmented PAKE (`fapake`)
-/

section
open Cslib.Crypto.Protocols.UC.APAKE
open Cslib.Crypto.Protocols.UC.TypedPush

register_result "uc-impossibility-apake" where
  title := "Plain-model UC impossibility and concrete 2 / (n + 1) quantitative trade-off for \
    augmented PAKE (fapake) without ROM, CRS, or shared setup"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    threePasswords_injective,
    avgServerAcceptProb_le_two_div_add_advantage,
    avgServerAcceptProb_le_of_indistinguishableWithin,
    not_emulatesDummyWithin_fapake,
    not_realizesWithin_fapake,
    not_realizes_fapake,
    not_realizes_fapake_of_perfectlyComplete,
    not_realizes_fapakeUniform_of_perfectlyComplete,
    not_realizes_cleartextAPAKE_fapakeUniform,
    not_realizesWithin_cleartextAPAKE_fapakeUniform
  ]
  review := .recorded
  scope := "Original library result (no external theorem claimed; no hardness assumption; \
    Canetti2020, CanettiFischlin2001, JareckiKrawczykXu2018 cited as background context only) \
    proving plain-model UC impossibility and concrete quantitative trade-offs against fapake \
    and fapakeUniform without ROM, CRS, or any shared setup in cslib-frontier's statistical, \
    call-bounded, computationally unbounded, fixed two-party, static-corruption UC port model \
    (UC.Realizes, UC.RealizesWithin, UC.EmulatesDummyWithin, and pointwise \
    Game.IndistinguishableWithin). No equivalence to Canetti's ITM UC model or computational \
    strict-PPT impossibility is claimed; simulator families are fixed before the environment. \
    Covers arbitrary multi-round, randomized PlainAPAKEProtocol instances with isolated local \
    server (0) and client (1) states, interactive network schedules PlainAPAKESched, and \
    completeness on the storePwdFile + serverSession + clientSession flow: concrete \
    2 / (n + 1) trade-off over any injective dictionary pwd : Fin (n + 1) -> List Bool and \
    any C0 with 1 notin C0 (including C0 = {0} and C0 = empty; independent of S0's call budget, \
    sampleKey, and keyDom), concrete Game.IndistinguishableWithin upper bound and \
    EmulatesDummyWithin / RealizesWithin refutations, asymptotic impossibility for fapake and \
    fapakeUniform (including canonical 3-password dictionary threePasswords for perfectly \
    complete protocols), and closed non-vacuous witnesses via cleartextAPAKE."

register_result "uc-impossibility-apake-typedpush" where
  title := "Embedded UC.TypedPush pull-bridge impossibility, arbitrary-ideal-fuel 2 / (n + 1) \
    trade-off, and exact fuel sharpness for plain-model augmented PAKE (fapake)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    eval_run_corruptClientEnv_typedPush_real,
    eval_run_corruptServerEnv_typedPush_real,
    eval_run_corruptClientEnv_typedPush_ideal_none_eq_zero,
    eval_run_corruptServerEnv_typedPush_ideal_none_eq_zero,
    avgServerAcceptProb_le_two_div_add_typedPush_advantage,
    not_indistinguishableWithin_fapake_typedPush,
    not_negligible_fapake_typedPush,
    cleartextAPAKE_corruptClient_typedPush_fuel_sharpness
  ]
  review := .recorded
  scope := "Original library result (no external theorem claimed; no hardness assumption; \
    Canetti2020 and CanettiFischlin2001 cited as background context only) lifting plain-model \
    UC impossibility of fapake into cslib-frontier's embedded three-role typed-push pull-bridge \
    wrapper ucTypedPushSystem (ucProtoComp, ucAdvComp, ucEnvComp only; not arbitrary native \
    PushComponent or EnvComponent participants; statistical, unbounded-local-computation, fixed \
    two-party, static-corruption model; no ITM UC equivalence claimed). Covers: (1) exact \
    real-world TypedPush.run equivalence at 4 * b0 + 7 <= fuel1Real and 4 * b1 + 3 <= fuel2Real; \
    (2) ideal-world zero-timeout persistence at 2 * b0 * (tS1 + 1) + 7 <= fuel1Ideal and \
    2 * b1 * (tS0 + 1) + 3 <= fuel2Ideal; (3) concrete 2 / (n + 1) ucTypedPushSystem trade-off \
    holding for every ideal fuel pair (no lower bound on ideal fuels, no query budget on S0); \
    (4) concrete typedPushGame (ucTypedPushSystem ...) Game.IndistinguishableWithin and \
    asymptotic refutations; (5) exact 10 vs. 11 scheduler-fuel sharpness and closed non-vacuous \
    witness on cleartextAPAKE."

end
