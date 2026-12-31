/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Impossibility.KEM.TypedPush

/-!
# Collected results: plain-model UC KEM impossibility trade-offs
-/

register_result "uc-impossibility-kem-plain" where
  title := "Plain-model impossibility trade-offs against ideal UC KEM (fkem) at C = empty"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.correctProb_le_maxAtom_add_advantage,
    Cslib.Crypto.Protocols.UC.not_emulatesDummyWithin_fkem,
    Cslib.Crypto.Protocols.UC.not_realizesWithin_fkem,
    Cslib.Crypto.Protocols.UC.not_realizes_fkem,
    Cslib.Crypto.Protocols.UC.not_realizes_fkemUniform,
    Cslib.Crypto.Protocols.UC.correctProb_le_maxAtom_add_advantage_unauth,
    Cslib.Crypto.Protocols.UC.not_emulatesDummyWithin_fkem_unauth,
    Cslib.Crypto.Protocols.UC.not_realizesWithin_fkem_unauth,
    Cslib.Crypto.Protocols.UC.not_realizes_fkem_unauth,
    Cslib.Crypto.Protocols.UC.not_realizes_fkemUniform_unauth
  ]
  corollaries := [
    Cslib.Crypto.Protocols.UC.PlainKEMScheme.toProtocolWith_isBounded,
    Cslib.Crypto.Protocols.UC.PlainKEMScheme.toProtocolWith_polyBounded,
    Cslib.Crypto.Protocols.UC.PlainKEMScheme.toProtocol_isBounded,
    Cslib.Crypto.Protocols.UC.PlainKEMScheme.toProtocol_polyBounded,
    Cslib.Crypto.Protocols.UC.PlainKEMScheme.toUnauthProtocol_isBounded,
    Cslib.Crypto.Protocols.UC.PlainKEMScheme.toUnauthProtocol_polyBounded,
    Cslib.Crypto.Protocols.UC.eval_exec_honestKEMEnv_toProtocolWith,
    Cslib.Crypto.Protocols.UC.eval_exec_honestKEMEnv_toProtocol,
    Cslib.Crypto.Protocols.UC.eval_exec_honestKEMEnv_toUnauthProtocol,
    Cslib.Crypto.Protocols.UC.isQueryBounded_kemSessionGuessEnv,
    Cslib.Crypto.Protocols.UC.isExtQueryBounded_kemSessionGuessEnv,
    Cslib.Crypto.Protocols.UC.succProbability_exec_fkem_sessionGuess_le,
    Cslib.Crypto.Protocols.UC.succProbability_exec_fkemUniform_sessionGuess_le,
    Cslib.Crypto.Protocols.UC.isQueryBounded_keyPredictEnv,
    Cslib.Crypto.Protocols.UC.isExtQueryBounded_keyPredictEnv,
    Cslib.Crypto.Protocols.UC.eval_exec_real_keyPredictEnv,
    Cslib.Crypto.Protocols.UC.exists_mapPredictor,
    Cslib.Crypto.Protocols.UC.isQueryBounded_mitmEnv,
    Cslib.Crypto.Protocols.UC.isExtQueryBounded_mitmEnv,
    Cslib.Crypto.Protocols.UC.eval_exec_real_mitmEnv_unauth
  ]
  review := .recorded
  scope := "Library-original plain-model quantitative lower bounds and impossibility theorems \
    against the pull-port ideal UC KEM functionality fkem at static corruption set C = empty \
    (no corrupted parties), without authenticated channels or PKI, in the statistical \
    call-bounded UC execution model (UC.EmulatesWithin, UC.RealizesWithin, UC.Realizes; \
    static simulators fixed before the environment; unbounded local computation). Separates two \
    plain-model attack surfaces matching fkem's (KEMInput, KEMOutput) interface: \
    (1) toProtocol keeps receiver 0's own sampled pk0 across deliverKeyGen and is refuted by \
    the constant-budget (6 queries, 0 private samples) MAP predictor keyPredictEnv, giving \
    correctProb kappa <= maxAtom + advantage (statistical impossibility only, not computational \
    IND-CCA2 impossibility, because environment forwarding of pk0 to 1.encap pk0 acts as an \
    authenticated key channel); (2) toUnauthProtocol mirrors fkem's deliverKeyGen pk transition \
    and is refuted by the query-bounded active MITM environment mitmEnv (budget pKG + pD + 6, \
    no unbounded local computation), giving the same trade-off. Closed witnesses instantiate \
    echoKEMScheme (correctProb = 1 vs maxAtom = 1/4) and randKEMScheme (correctProb = 1/4 = \
    maxAtom, showing exact tightness)."

register_result "uc-impossibility-kem-typedpush" where
  title := "UC.TypedPush lift and low-fuel sharpness for plain-model UC KEM impossibility"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.TypedPush.correctProb_le_maxAtom_add_typedPush_advantage,
    Cslib.Crypto.Protocols.UC.TypedPush.correctProb_le_maxAtom_add_typedPush_advantage_unauth,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_run_ucTypedPush_keyPredictEnv_lowFuel
  ]
  corollaries := [
    Cslib.Crypto.Protocols.UC.TypedPush.eval_exec_ucTypedPush_sessionGuess,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_run_ucTypedPush_sessionGuess_none_eq_zero,
    Cslib.Crypto.Protocols.UC.TypedPush.isQueryBounded_run_ucTypedPush_keyPredictEnv,
    Cslib.Crypto.Protocols.UC.TypedPush.isQueryBounded_run_ucTypedPush_mitmEnv,
    Cslib.Crypto.Protocols.UC.TypedPush.hasMinDummyStepsFor_keyPredictEnv
  ]
  review := .recorded
  scope := "Lifts the plain-model UC KEM quantitative lower bounds and impossibility environments \
    into the statically typed three-role push embedding UC.TypedPush.ucTypedPushSystem over \
    embedded pull-model wrappers (ucAdvComp, ucEnvComp) only; arbitrary native push components \
    are out of scope. Certifies exact output equivalence and zero timeout at sufficient fuel \
    kemDummyFuel = ucPullBridgeFuel 6 1 = 25 (since private draws inside setup and guess cost 0 \
    external queries), reachable-run sampling-call budgets, and an exact 16-step low-fuel \
    sharpness lower bound under UC.dummyAdversary for keyPredictEnv."
