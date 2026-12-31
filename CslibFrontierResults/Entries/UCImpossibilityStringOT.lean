/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Impossibility.StringOT.Basic
import CslibFrontier.Crypto.Protocols.UC.Impossibility.StringOT
import CslibFrontier.Crypto.Protocols.UC.Impossibility.StringOT.TypedPush

/-!
# Collected results: plain-model UC impossibility for fixed-length string OT
-/

open Cslib.Crypto.Protocols.UC in
register_result "uc-impossibility-string-ot-basic" where
  title := "Privacy factoring views, pre-choice 2^(-len k) guessing bound, and plain-model \
    alternating protocol interface for fotFixedLen len"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    corruptRouter_fotFixedLen_isBounded,
    fotFixedLenSenderView_isBounded,
    runFrom_fotFixedLen_corruptSender,
    runFrom_fotFixedLen_corruptReceiver,
    sampleOTMessages_isQueryBounded,
    succProb_plainStringOTGuessGame_of_select,
    fotFixedLen_preChoice_step,
    succProb_preChoice_fotFixedLen,
    PlainStringOT.runHonestRounds_succ_eq_tail,
    PlainStringOT.toProtocol_isBounded
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []; background literature: \
    CanettiFischlin2001, CanettiKushilevitzLindell2003, Canetti2020) providing foundational \
    definitions and lemmas for plain-model fixed-length 1-out-of-2 string OT (fotFixedLen len): \
    C = {0} receiver-privacy view fotFixedLenSenderView, C = {1} sender-privacy view \
    fotFixedLenSelectedView, uniform l-bit message-pair sampler sampleOTMessages, simultaneous \
    guessing game plainStringOTGuessGame, pre-choice 2^(-len k) guessing bound \
    succProb_preChoice_fotFixedLen, and the finite alternating n-exchange plain-model protocol \
    interface PlainStringOT n with UC compilation PlainStringOT.toProtocol and call budget \
    PlainStringOT.toProtocol_isBounded."

open Cslib.Crypto.Protocols.UC in
register_result "uc-impossibility-string-ot" where
  title := "Plain-model UC impossibility and concrete quantitative trade-off for fixed-length \
    1-out-of-2 string oblivious transfer (fotFixedLen len)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    isQueryBounded_honestStringOTEnv,
    eval_exec_honestStringOTEnv,
    isQueryBounded_simOTStep,
    isQueryBounded_corruptStringOTSenderEnv,
    isQueryBounded_corruptStringOTReceiverEnv,
    exec_ideal_corruptStringOTSenderEnv_eq,
    exec_real_corruptStringOTReceiverEnv_eq,
    succProb_ideal_corruptSender_add_sub_one_le_real,
    succProb_exec_fotFixedLen_corruptReceiverEnv_le,
    eval_exec_real_corruptStringOTSenderEnv,
    acceptProb_add_le_one_add_inv_two_pow_add_advantage,
    acceptProb_add_le_of_indistinguishableWithin_fotFixedLen,
    not_emulatesDummyWithin_fotFixedLen,
    not_realizesWithin_fotFixedLen,
    not_realizes_fotFixedLen_of_tendsto,
    not_realizes_fotFixedLen,
    not_realizes_fotFixedLen_of_perfectlyComplete,
    trivialPlainStringOT_senderBoundedAt,
    trivialPlainStringOT_perfectlyComplete
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []; background literature: \
    CanettiFischlin2001, CanettiKushilevitzLindell2003, Canetti2020) proving a concrete \
    quantitative plain-model trade-off and UC impossibility for fixed-length 1-out-of-2 string \
    oblivious transfer fotFixedLen len against any finite n-exchange alternating plain-model \
    protocol PlainStringOT n (covering n = 0 one-message sender-to-receiver, n = 1 with \
    InitMsg = Unit two-message receiver-then-sender, and general (2n)/(2n+1)-message protocols) \
    under static corruptions C : Finset (Fin 2). Invokes C = {0} indistinguishability at both \
    choice bits b = false and b = true (where simulator S0 interacts with choice-independent \
    fotFixedLenSenderView), coupled with a single-run, zero-rewinding C = {1} corrupt-receiver \
    attack embedding S0 to extract both sender inputs, achieving \
    acceptProb false + acceptProb true <= 1 + 2^(-len k) + adv0(false) + adv0(true) + adv1, \
    plus concrete Game.IndistinguishableWithin, EmulatesDummyWithin, and RealizesWithin \
    impossibility bounds and asymptotic impossibility for growing len or len k >= 1 with \
    acceptance sum >= 3/2 + c (including perfect completeness). Includes explicit \
    non-vacuous 2-message witness trivialPlainStringOT. Model boundaries: fixed alternating \
    round count n, static corruption, call-bounded statistical UC emulation (not polynomial-time \
    ITM UC as in Canetti2020), and straight-line simulator extraction (not rewinding)."

open Cslib.Crypto.Protocols.UC.TypedPush in
register_result "uc-impossibility-string-ot-typedpush" where
  title := "Statically typed pull-bridge (UC.TypedPush) lift and fuel-deficit separation for \
    plain-model UC fixed-length string-OT impossibility"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    eval_run_honestStringOTEnv_typedPush,
    eval_run_corruptStringOTSenderEnv_real_typedPush,
    eval_run_corruptStringOTSenderEnv_ideal_typedPush_eq,
    eval_run_corruptStringOTReceiverEnv_typedPush_eq,
    acceptProb_add_le_typedPush_fotFixedLen,
    not_plainStringOT_typedPush_indistinguishableWithin_of_lt,
    not_plainStringOT_typedPush_of_fuel_lt
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []; background literature: \
    CanettiFischlin2001, CanettiKushilevitzLindell2003, Canetti2020) lifting the plain-model \
    fotFixedLen len impossibility and quantitative trade-off into the embedded three-role \
    pull-to-push wrapper ucTypedPushSystem / ucTypedPushGame. Covers sufficient-fuel \
    (ucPullBridgeFuel) run equivalences for honestStringOTEnv, corruptStringOTSenderEnv, and \
    corruptStringOTReceiverEnv, a general concrete ucTypedPushGame trade-off with separate \
    C = {0} and C = {1} simulators, resource predicates, error bounds, and fuel schedules, \
    single-simulator Game.IndistinguishableWithin refutation above the 1 + 2^(-len k) barrier \
    (when acceptance sum exceeds 1 + 2^(-len k) + 3*eps), \
    and a scheduler fuel-deficit sharpness separation on repeatPushProbeEnv holding even at \
    len = fun _ => 0. Applies strictly to embedded pull-model wrappers (ucProtoComp, ucAdvComp, \
    ucEnvComp), not arbitrary native PushComponent or EnvComponent participants or ITM UC \
    (Canetti2020); ucPullBridgeFuel bounds are sufficient rather than per-instance minimal."
