/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Impossibility.PAKE
import CslibFrontier.Crypto.Protocols.UC.Impossibility.PAKE.Defs
import CslibFrontier.Crypto.Protocols.UC.Impossibility.PAKE.RealExec
import CslibFrontier.Crypto.Protocols.UC.Impossibility.PAKE.Coupling
import CslibFrontier.Crypto.Protocols.UC.Impossibility.PAKE.IdealBounds
import CslibFrontier.Crypto.Protocols.UC.Impossibility.PAKE.TypedPush

/-!
# Collected results: plain-model UC PAKE impossibility against `fpake`
-/

section
open Cslib.Crypto.Protocols.UC.PAKE
open Cslib.Crypto.Protocols.UC.TypedPush

register_result "uc-impossibility-pake-defs" where
  title := "Call and polynomial budgets for PlainPAKEProtocol, pakeMatchEnv, and pakeExtractEnv"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    PlainPAKEProtocol.toProtocol_isBounded,
    PlainPAKEProtocol.toProtocol_polyBounded,
    isQueryBounded_pakeMatchEnv,
    pakeMatchEnv_polyBounded,
    isExtQueryBounded_pakeMatchEnv,
    isQueryBounded_pakeExtractEnv,
    pakeExtractEnv_polyBounded,
    isExtQueryBounded_pakeExtractEnv
  ]
  review := .recorded
  scope := "Per-activation call bounds, PolyBounded witnesses, and external-query budgets for \
    PlainPAKEProtocol.toProtocol, pakeMatchEnv (2 * rounds k + 2 external queries; \
    pPwd + pInit + pFin + rounds k * (pStep + 2) + 2 total calls), and pakeExtractEnv \
    (2 * rounds k + 1 external queries; pPwd + tS + 1 + rounds k * (2 * tS + 2) total calls) \
    in the two-party (0, 1), static-corruption, fixed-round plain-model UC port model."

register_result "uc-impossibility-pake-real-exec" where
  title := "Exact honest and corrupted-party-1 real-world execution laws for PlainPAKEProtocol"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    eval_exec_honestPAKEEnv,
    eval_exec_real_pakeMatchEnv
  ]
  review := .recorded
  scope := "Exact real-world execution laws matching prot.acceptGame for honest (C = empty) \
    honestPAKEEnv and corrupted-party-1 (C = {1}) pakeMatchEnv executions against dummyAdversary \
    in the two-party static-corruption fixed-round plain-model UC port model."

register_result "uc-impossibility-pake-coupling" where
  title := "Ideal C = {1} matching upper bound for plain-model UC PAKE against fpake"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    succProbability_exec_fpake_pakeMatchEnv_le
  ]
  review := .recorded
  scope := "Ideal C = {1} pakeMatchEnv success probability against any simulator S1 is bounded \
    by real C = {0} pakeExtractEnv success probability plus epsKey in the two-party \
    static-corruption fixed-round plain-model UC port model."

register_result "uc-impossibility-pake" where
  title := "Plain-model UC PAKE quantitative trade-off and impossibility against fpake and \
    fpakeUniform for two-party static-corruption protocols"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    acceptProb_le_two_pwd_add_key_add_advantage,
    acceptProb_le_of_indistinguishableWithin,
    not_emulatesDummyWithin_fpake,
    not_realizesWithin_fpake,
    not_realizes_fpake,
    not_realizes_fpakeUniform,
    not_realizes_fpakeUniform_of_perfectlyComplete
  ]
  corollaries := [
    fpake_single_guess_secrecy_corrupt0
  ]
  review := .recorded
  scope := "Original library result (no external theorem claimed; no hardness assumption; \
    plain model without CRS, RO, or PKI) in the two-party (0, 1), static-corruption \
    (C : Finset (Fin 2)), fixed-round PlainPAKEProtocol model against fpake and fpakeUniform. \
    Covers: (1) 2 * epsPwd single-online-guess secrecy of fpake at C = {0} \
    (corollary fpake_single_guess_secrecy_corrupt0, for arbitrary even unbounded simulators S0 \
    and continuations making no party-port queries); (2) concrete quantitative trade-off \
    acceptProb <= 2 * epsPwd + epsKey + adv1 + adv0 against arbitrary simulators S1 (C = {1}) \
    and S0 (C = {0}); (3) Game.IndistinguishableWithin refutations (not_emulatesDummyWithin_fpake, \
    not_realizesWithin_fpake), asymptotic Realizes refutation (not_realizes_fpake) for \
    polynomially round-bounded protocols (rounds k <= pR.eval k, party-1 call bounds only) \
    against PolyBounded simulators, and fpakeUniform specializations (not_realizes_fpakeUniform, \
    not_realizes_fpakeUniform_of_perfectlyComplete). Model scope: single session sid, fixed \
    round schedule prot.rounds k, plain-model straight-line execution (no rewinding, no \
    CRS/RO/PKI setup); does not rule out PAKE under setup assumptions or non-UC definitions."

register_result "uc-typedpush-impossibility-pake" where
  title := "Embedded UC.TypedPush pull-bridge plain-model PAKE trade-off and impossibility \
    against fpake and fpakeUniform"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    eval_exec_fpake_typedPush_guess_le,
    acceptProb_le_two_pwd_add_key_add_typedPush_advantage,
    acceptProb_le_of_typedPush_indistinguishableWithin,
    not_typedPush_indistinguishableWithin_fpake,
    not_typedPush_indistinguishableWithin_fpakeUniform
  ]
  review := .recorded
  scope := "Original library result (no external theorem claimed; no hardness assumption) \
    lifting the plain-model two-party static-corruption PAKE impossibility against fpake and \
    fpakeUniform into the embedded pull-bridge ucTypedPushSystem (wrappers ucProtoComp, \
    ucAdvComp, ucEnvComp only, not native PushComponent or EnvComponent; no ITM UC equivalence \
    claimed). Covers: (1) ideal C = {0} guessing bound 2 * epsPwd for arbitrary fuel, prog \
    (making no party-port queries), and S0 via eval_run_ucTypedPushSystem_some_le; (2) concrete \
    trade-off acceptProb <= 2 * epsPwd + epsKey + adv1 + adv0 under real-world ucPullBridgeFuel \
    thresholds fuelR1 and fuelR0 (against dummyAdversary) for arbitrary S1, S0, fuelI1, and \
    fuelI0; (3) concrete Game.IndistinguishableWithin refutations for fpake and fpakeUniform \
    (holding for arbitrary S0, fuelI1, and fuelI0; S1 takes IsBounded solely because \
    pakeExtractEnv embeds S1 under ucWithinCalls). Same single-session, fixed-round, \
    straight-line plain-model scope as uc-impossibility-pake."

end
