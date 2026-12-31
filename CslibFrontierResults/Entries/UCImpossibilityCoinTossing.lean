/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Impossibility.CoinTossing.TypedPush

/-!
# Collected results: plain-model impossibility of UC two-party coin tossing
-/

register_result "uc-impossibility-cointossing" where
  title := "Canetti-Fischlin plain-model impossibility of UC two-party coin tossing (fcoin) with \
    concrete quantitative trade-off and UC.TypedPush lift"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.eval_exec_real_corruptParty0Env_eq_exec_fcoinFixed_corruptParty1Env,
    Cslib.Crypto.Protocols.UC.succProbability_exec_fcoin_corruptParty0Env_le_half,
    Cslib.Crypto.Protocols.UC.two_mul_agreeProb_le_one_add_advantage,
    Cslib.Crypto.Protocols.UC.agreeProb_le_of_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.not_emulatesDummyWithin_fcoin,
    Cslib.Crypto.Protocols.UC.not_realizesWithin_fcoin,
    Cslib.Crypto.Protocols.UC.not_realizes_fcoin,
    Cslib.Crypto.Protocols.UC.not_realizes_fcoin_of_perfectlyComplete
  ]
  corollaries := [
    Cslib.Crypto.Protocols.UC.fcoinFixed_isBounded,
    Cslib.Crypto.Protocols.UC.mem_support_corruptRouter_fcoinFixed_coin,
    Cslib.Crypto.Protocols.UC.mem_support_execMachine_fcoinFixed_coin,
    Cslib.Crypto.Protocols.UC.closeEval_corruptRouter_fcoin_bind_eq,
    Cslib.Crypto.Protocols.UC.eval_execMachine_fcoin_runFrom_eq,
    Cslib.Crypto.Protocols.UC.eval_exec_fcoin_eq_bind_fcoinFixed,
    Cslib.Crypto.Protocols.UC.PlainCoinTossScheme.toProtocol_polyBounded,
    Cslib.Crypto.Protocols.UC.eval_exec_honestCoinTossEnv,
    Cslib.Crypto.Protocols.UC.eval_exec_real_corruptParty1Env,
    Cslib.Crypto.Protocols.UC.eval_exec_fcoinFixed_corruptParty1Env_eq,
    Cslib.Crypto.Protocols.UC.eval_exec_real_corruptParty0Env_eq,
    Cslib.Crypto.Protocols.UC.isQueryBounded_corruptParty1Env,
    Cslib.Crypto.Protocols.UC.isExtQueryBounded_corruptParty1Env,
    Cslib.Crypto.Protocols.UC.isQueryBounded_corruptParty0Env,
    Cslib.Crypto.Protocols.UC.isExtQueryBounded_corruptParty0Env,
    Cslib.Crypto.Protocols.UC.half_add_of_two_mul_le,
    Cslib.Crypto.Protocols.UC.senderChoiceCoinScheme_agreeProb,
    Cslib.Crypto.Protocols.UC.TypedPush.two_mul_agreeProb_le_one_add_typedPush_advantage,
    Cslib.Crypto.Protocols.UC.TypedPush.agreeProb_le_of_typedPush_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.TypedPush.not_ucTypedPushGame_indistinguishableWithin_fcoin,
    Cslib.Crypto.Protocols.UC.TypedPush.not_typedPush_emulatesDummy_fcoin
  ]
  review := .recorded
  scope := "Independent formulation (original := true, sources := []) adapting the straight-line \
    equivocation technique of CanettiFischlin2001 to this library's ideal two-party coin-tossing \
    functionality fcoin (CoinTossing.lean, selective delivery and explicit abort) for bilateral \
    three-message plain-model protocols PlainCoinTossScheme over Execution.lean, plus a lift into \
    the statically typed three-role pull-to-push bridge ucTypedPushSystem \
    (TypedPush/PullBridge.lean, Concrete.lean). Proves: (1) exact presampling decomposition of \
    fcoin into unifBool over deterministic fcoinFixed c; (2) unconditional 1 / 2 upper bound on \
    forcing honest party 1 to output .coin c in ideal fcoin at C = {0} for every (even unbounded) \
    simulator S_0; (3) plain-model man-in-the-middle identity equating real C = {0} execution of \
    corruptParty0Env S_1 c with ideal fcoinFixed c execution of corruptParty1Env scheme under S_1; \
    (4) sharp concrete trade-off 2 * agreeProb kappa <= 1 + 2 * adv_1 + adv_0(false) + adv_0(true) \
    and Game.IndistinguishableWithin bound agreeProb kappa <= 1 / 2 + eps_1 kappa (p2 + pF + 5) + \
    eps_0 kappa (4 * tS + 5), together with concrete EmulatesDummyWithin / RealizesWithin and \
    asymptotic Realizes impossibility whenever agreeProb is eventually bounded strictly above \
    1 / 2; and (5) UC.TypedPush lifts at pull-bridge fuel ucPullBridgeFuel 5 1 = 21 (real) and \
    ucPullBridgeFuel 5 t = 10 * t + 11 (ideal). Model boundaries: covers three-message \
    (party 0 -> party 1 -> party 0) PlainCoinTossScheme protocols, not arbitrary-round bilateral \
    protocols; call-bounded statistical budgets (OracleComp.IsQueryBounded / PolyBounded) with \
    unbounded local computation, not polynomial-time ITM UC (Canetti2020); static simulator fixed \
    before the environment; TypedPush lifts apply only to embedded pull-model components \
    (ucEnvComp, ucAdvComp, ucProtoComp), not arbitrary native PushComponent adversaries or \
    EnvComponent environments; no Cleve1986 default-output quitting-bias lower bound is claimed."
