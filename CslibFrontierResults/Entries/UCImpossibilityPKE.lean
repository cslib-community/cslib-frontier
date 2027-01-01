/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Impossibility.PKE.TypedPush

/-!
# Collected results: plain-model unauthenticated MITM impossibility for UC PKE
-/

section
open Cslib.Crypto.Protocols.UC

register_result "uc-impossibility-pke-protocol" where
  title := "Plain-model unauthenticated PKE protocol wrapper and call budgets"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    PlainUnauthPKE.toProtocol_isBounded,
    PlainUnauthPKE.toProtocol_polyBounded
  ]
  review := .recorded
  scope := "Original library formalization (original := true, sources := []; no external theorem \
    claimed) defining PlainUnauthPKE.toProtocol over the unauthenticated network interface \
    (UnauthPKENetQ, UnauthPKENetR) and proving its pointwise and polynomial call budgets. \
    deliver0 delivers party 0's own generated public key (never overwriting honest party 0's local \
    0.poll output), while deliverKey sets only party 1's network-received key netPK (party 1 \
    ignores the pk parameter in PKEInput.encrypt pk m that fpke treats as authoritative), so \
    this does not contradict UCPKE.Realize (where the environment transports pk authentically \
    to party 1)."

register_result "uc-impossibility-pke" where
  title := "Plain-model unauthenticated MITM impossibility and trade-off for UC PKE (fpke)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    eval_exec_honestDecryptEnv,
    isQueryBounded_mitmEnv,
    mitmEnv_polyBounded,
    eval_exec_real_mitmEnv_eq,
    eval_exec_real_mitmEnv_true,
    eval_exec_fpke_mitmEnv_eq,
    decryptProb_add_le_one_add_advantage,
    decryptProb_add_le_of_indistinguishableWithin,
    not_emulatesDummyWithin_fpke,
    not_realizesWithin_fpke,
    not_realizes_fpke,
    not_realizes_fpke_of_perfectlyCorrect
  ]
  review := .recorded
  scope := "Original library formalization (original := true, sources := []; no external theorem \
    claimed) proving a plain-model man-in-the-middle (MITM) impossibility theorem and concrete \
    quantitative trade-off against fpke validMsg dummy (single-session pull-port UC PKE \
    functionality) over an unauthenticated network without authenticated channels or PKI. \
    In PlainUnauthPKE.toProtocol, deliver0 delivers party 0's own public key without overwriting \
    0.poll, and party 1 encrypts under netPK delivered via deliverKey (ignoring the pk parameter \
    in PKEInput.encrypt pk m that fpke treats as authoritative), so this does not contradict \
    UCPKE.Realize (where the environment transports pk authentically to party 1). At C = empty \
    with dummyAdversary, \
    mitmEnv substitutes a fresh key pair (pkA, skA) on the network while passing party 0's \
    authentic pk0 to fpke, yielding exact ideal-world equality between distinct equal-leakage \
    valid messages against every simulator S regardless of computation or query budget, and \
    real-world decryption probability decryptProb kappa m1 (and at most 1 - decryptProb kappa m0 \
    on m0). Covers: honest-relay equality with decryptGame, mitmEnv call budget tK + tD + 6, \
    real/ideal execution laws, concrete decryptProb_add_le_one_add_advantage and \
    decryptProb_add_le_of_indistinguishableWithin trade-offs, and concrete/asymptotic \
    impossibility in the statistical call-bounded UC model (static corruptions, fixed two-party \
    session)."

register_result "uc-impossibility-pke-typedpush" where
  title := "UC.TypedPush lift of plain-model unauthenticated PKE MITM impossibility"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    TypedPush.mitmEnv_isExtQueryBounded,
    TypedPush.eval_exec_ucTypedPushSystem_mitmEnv_real,
    TypedPush.eval_exec_ucTypedPushSystem_mitmEnv_fpke,
    TypedPush.typedPush_decryptProb_add_le_of_indistinguishableWithin,
    TypedPush.not_ucTypedPush_fpke_indistinguishableWithin_of_perfectlyCorrect
  ]
  review := .recorded
  scope := "Original library formalization (original := true, sources := []; no external theorem \
    claimed) lifting the concrete quantitative MITM trade-off and impossibility theorem for \
    PlainUnauthPKE.toProtocol against fpke into UC.TypedPush at sufficient scheduler fuel \
    (ucPullBridgeFuel 6 1 = 25 for dummyAdversary and ucPullBridgeFuel 6 tS for any simulator S \
    whose handle has external-query bound tS). Applies strictly to embedded pull-model wrappers \
    (ucProtoComp, ucAdvComp, ucEnvComp) via ucTypedPushGame, not arbitrary native PushComponent \
    adversaries or EnvComponent environments, and inherits PlainUnauthPKE's unauthenticated \
    network model (so it does not contradict UCPKE.TypedPush)."

end
