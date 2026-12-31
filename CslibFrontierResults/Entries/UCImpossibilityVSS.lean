/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Impossibility.VSS.Hexagon
import CslibFrontier.Crypto.Protocols.UC.Impossibility.VSS
import CslibFrontier.Crypto.Protocols.UC.Impossibility.VSS.TypedPush

/-!
# Collected results: plain-model impossibility of 3-party UC VSS (`n <= 3t`)
-/

register_result "uc-impossibility-vss-hexagon" where
  title := "6-node hexagon coupling and call/query budgets for 3-party plain-model UC VSS"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.PlainVSSProtocol.toProtocol_isBounded,
    Cslib.Crypto.Protocols.UC.PlainVSSProtocol.toProtocol_polyBounded,
    Cslib.Crypto.Protocols.UC.isExtQueryBounded_hexBadC2Env,
    Cslib.Crypto.Protocols.UC.isExtQueryBounded_hexBadC1Env,
    Cslib.Crypto.Protocols.UC.isExtQueryBounded_hexSplitC0Env,
    Cslib.Crypto.Protocols.UC.isQueryBounded_hexBadC2Env,
    Cslib.Crypto.Protocols.UC.isQueryBounded_hexBadC1Env,
    Cslib.Crypto.Protocols.UC.isQueryBounded_hexSplitC0Env,
    Cslib.Crypto.Protocols.UC.hexBadC2Env_polyBounded,
    Cslib.Crypto.Protocols.UC.hexBadC1Env_polyBounded,
    Cslib.Crypto.Protocols.UC.hexSplitC0Env_polyBounded,
    Cslib.Crypto.Protocols.UC.eval_exec_real_hexBadC2Env,
    Cslib.Crypto.Protocols.UC.eval_exec_real_hexTermC2Env,
    Cslib.Crypto.Protocols.UC.eval_exec_real_hexBadC1Env,
    Cslib.Crypto.Protocols.UC.eval_exec_real_hexTermC1Env,
    Cslib.Crypto.Protocols.UC.eval_exec_real_hexSplitC0Env
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []; no external theorem claimed) \
    defining the plain-model 3-party synchronous point-to-point VSS protocol class \
    PlainVSSProtocol (fixed dealRounds + openRounds rounds, private authenticated point-to-point \
    links, no PKI/CRS/broadcast), the 6-node double-cover hexagon experiment hexGame, the three \
    single-corrupt-party attack environments (C = {2}, {1}, {0}), their exact external-query \
    (5 * (dealRounds + openRounds) + 4) and total-call budgets, and exact real-world execution \
    identities relating exec P.toProtocol (dummyAdversary 3 _ _) {c} to hexGame. Model boundaries: \
    synchronous fixed-round point-to-point protocols with static corruption in this library's \
    pull-based UC execution model (asynchronous protocols and ITM UC are out of scope)."

register_result "uc-impossibility-vss-plain" where
  title := "Plain-model quantitative trade-off and impossibility of 3-party UC VSS (n <= 3t)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.succProbability_exec_fvss_hexBadC2Env,
    Cslib.Crypto.Protocols.UC.succProbability_exec_fvss_hexBadC1Env,
    Cslib.Crypto.Protocols.UC.succProbability_exec_fvss_hexSplitC0Env,
    Cslib.Crypto.Protocols.UC.termProb_add_le_one_add_advantage,
    Cslib.Crypto.Protocols.UC.termProb_add_le_of_indistinguishableWithin_threshold,
    Cslib.Crypto.Protocols.UC.not_indistinguishableWithin_threshold_fvss,
    Cslib.Crypto.Protocols.UC.not_realizes_threshold_fvss,
    Cslib.Crypto.Protocols.UC.not_emulatesDummyWithin_fvss,
    Cslib.Crypto.Protocols.UC.not_realizesWithin_fvss,
    Cslib.Crypto.Protocols.UC.not_realizes_fvss,
    Cslib.Crypto.Protocols.UC.not_realizes_fvss_of_terminating
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []; no external theorem claimed) \
    proving the exact zero ideal success probabilities of the three single-corrupt-party hexagon \
    environments against fvss 3 0 S L leak for every leakage map leak : S -> L (both fvssHiding \
    and fvssCommitted) and arbitrary (possibly call-unbounded) simulators via fvss_validity and \
    fvss_agreement, the tight quantitative trade-off termProb1 + termProb2 <= 1 + adv({2}) + \
    adv({1}) + adv({0}), concrete and asymptotic threshold-1 (C.card <= 1) impossibility against \
    fvss 3 0 S L leak even for call-unbounded simulators \
    (not_indistinguishableWithin_threshold_fvss, not_realizes_threshold_fvss), and the resulting \
    unthresholded library-level corollaries (not_emulatesDummyWithin_fvss, \
    not_realizesWithin_fvss, not_realizes_fvss, not_realizes_fvss_of_terminating). Non-vacuity \
    and tightness are witnessed by echoVSSProtocol and sharpness of the termination hypothesis by \
    stallVSSProtocol."

register_result "uc-impossibility-vss-typedpush" where
  title := "Statically typed UC.TypedPush lift of 3-party plain-model UC VSS impossibility"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.TypedPush.isQueryBounded_run_plainVSS_hexTests_typedPush,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_run_plainVSS_hexTests_typedPush_none_eq_zero,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_run_fvss_hexTests_typedPush_none_eq_zero,
    Cslib.Crypto.Protocols.UC.TypedPush.termProb_add_le_one_add_typedPush_advantage,
    Cslib.Crypto.Protocols.UC.TypedPush.termProb_add_le_of_typedPush_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.TypedPush.not_typedPush_indistinguishableWithin_threshold_fvss,
    Cslib.Crypto.Protocols.UC.TypedPush.not_typedPush_realizes_threshold_fvss
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []; no external theorem claimed) \
    lifting the plain-model 3-party UC VSS trade-off and impossibility against fvss 3 0 S L leak \
    into the statically typed three-role pull-to-push execution model ucTypedPushSystem / \
    ucTypedPushGame with explicit scheduler fuel budget vssHexFuel P tA = ucPullBridgeFuel \
    (hexEnvExtQueries P) tA, zero-timeout completion theorems, and concrete and asymptotic \
    threshold-1 (C.card <= 1) impossibility theorems. Model boundaries: embedded pull components \
    only (ucEnvComp, ucAdvComp, ucProtoComp), not arbitrary native push components or ITM UC."
