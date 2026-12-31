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
    Cslib.Crypto.Protocols.UC.not_realizes_fcoin
  ]
  corollaries := [
    Cslib.Crypto.Protocols.UC.fcoinFixed_isBounded,
    Cslib.Crypto.Protocols.UC.mem_support_corruptRouter_fcoinFixed_coin,
    Cslib.Crypto.Protocols.UC.mem_support_execMachine_fcoinFixed_coin,
    Cslib.Crypto.Protocols.UC.eval_exec_fcoin_eq_bind_fcoinFixed,
    Cslib.Crypto.Protocols.UC.PlainCoinTossScheme.toProtocol_polyBounded,
    Cslib.Crypto.Protocols.UC.eval_exec_honestCoinTossEnv,
    Cslib.Crypto.Protocols.UC.eval_exec_real_honestDisagreeEnv,
    Cslib.Crypto.Protocols.UC.eval_exec_fcoin_honestDisagreeEnv,
    Cslib.Crypto.Protocols.UC.advantage_honestDisagreeEnv,
    Cslib.Crypto.Protocols.UC.eval_exec_real_corruptParty1Env,
    Cslib.Crypto.Protocols.UC.eval_exec_fcoinFixed_corruptParty1Env_eq,
    Cslib.Crypto.Protocols.UC.eval_exec_real_corruptParty0Env_eq,
    Cslib.Crypto.Protocols.UC.isQueryBounded_honestDisagreeEnv,
    Cslib.Crypto.Protocols.UC.isExtQueryBounded_honestDisagreeEnv,
    Cslib.Crypto.Protocols.UC.isQueryBounded_corruptParty1Env,
    Cslib.Crypto.Protocols.UC.isExtQueryBounded_corruptParty1Env,
    Cslib.Crypto.Protocols.UC.isQueryBounded_corruptParty0Env,
    Cslib.Crypto.Protocols.UC.isExtQueryBounded_corruptParty0Env,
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
    eps_0 kappa (4 * tS + 5), concrete EmulatesDummyWithin / RealizesWithin impossibility, \
    and (via the 10-query C = empty disagreement/abort test honestDisagreeEnv) unconditional \
    asymptotic Realizes impossibility with no completeness hypothesis; and (5) UC.TypedPush lifts \
    at pull-bridge fuel ucPullBridgeFuel 5 1 = 21 (real), ucPullBridgeFuel 5 t = 10 * t + 11 \
    (ideal), and unconditional asymptotic TypedPush impossibility. Model boundaries: covers \
    three-message \
    (party 0 -> party 1 -> party 0) PlainCoinTossScheme protocols, not arbitrary-round bilateral \
    protocols; call-bounded statistical budgets (OracleComp.IsQueryBounded / PolyBounded) with \
    unbounded local computation, not polynomial-time ITM UC (Canetti2020); static simulator fixed \
    before the environment; TypedPush lifts apply only to embedded pull-model components \
    (ucEnvComp, ucAdvComp, ucProtoComp), not arbitrary native PushComponent adversaries or \
    EnvComponent environments; no Cleve1986 default-output quitting-bias lower bound is claimed."
