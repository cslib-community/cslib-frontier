/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Impossibility.NIZK
import CslibFrontier.Crypto.Protocols.UC.Impossibility.NIZK.TypedPush

/-!
# Collected results: plain-model UC NIZK impossibility trade-off and `UC.TypedPush` lift
-/

register_result "uc-impossibility-nizk" where
  title := "Plain-model one-message UC NIZK quantitative impossibility trade-off and unbounded \
    separation for `fnizk`"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.PlainNIZKScheme.toProtocol_polyBounded,
    Cslib.Crypto.Protocols.UC.isQueryBounded_simProve,
    Cslib.Crypto.Protocols.UC.isQueryBounded_simAcceptDist,
    Cslib.Crypto.Protocols.UC.isQueryBounded_corruptVerifierEnv,
    Cslib.Crypto.Protocols.UC.isExtQueryBounded_corruptVerifierEnv,
    Cslib.Crypto.Protocols.UC.corruptVerifierEnv_polyBounded,
    Cslib.Crypto.Protocols.UC.isQueryBounded_corruptProverEnv,
    Cslib.Crypto.Protocols.UC.isExtQueryBounded_corruptProverEnv,
    Cslib.Crypto.Protocols.UC.corruptProverEnv_polyBounded,
    Cslib.Crypto.Protocols.UC.eval_exec_honestNIZKEnv,
    Cslib.Crypto.Protocols.UC.eval_exec_real_corruptVerifierEnv,
    Cslib.Crypto.Protocols.UC.exec_fnizk_corruptVerifierEnv_eq,
    Cslib.Crypto.Protocols.UC.exec_real_corruptProverEnv_eq,
    Cslib.Crypto.Protocols.UC.eval_exec_fnizk_corruptProverEnv_eq_pure_false,
    Cslib.Crypto.Protocols.UC.acceptProbOn_le_add_advantages,
    Cslib.Crypto.Protocols.UC.acceptProbOn_le_of_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.not_emulatesOn_fnizk_of_hardDecision,
    Cslib.Crypto.Protocols.UC.constProofSim_isBounded,
    Cslib.Crypto.Protocols.UC.unboundedDecideSim_isBounded,
    Cslib.Crypto.Protocols.UC.unboundedDecideScheme_separates_lang
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) proving a concrete \
    quantitative trade-off, unbounded-computation separation, and asymptotic computational \
    impossibility corollary for two-party (`n = 1`, prover `0`, verifier `1`) plain-model \
    one-message NIZK schemes (`PlainNIZKScheme`) targeting the ideal concurrent prover-anonymous \
    NIZK functionality `fnizk` (no CRS, no random oracle, no prover-verifier interaction, single \
    prove/verify slot per party, static corruptions, simulator family `S kappa C` fixed before \
    the environment rather than environment-dependent, and no equivalence with cumulative-import \
    ITM UC). In the unbounded-computation call-bounded model (`Realizes` / `PolyBounded`), an \
    unbounded simulator can decide language membership and brute-force witnesses on true \
    statements; on false statements (`IsFalseNoDist`), however, `fnizk` returns `PMF.pure false` \
    against every simulator `S_0` regardless of runtime or query count \
    (`eval_exec_fnizk_corruptProverEnv_eq_pure_false`). Combining honest-prover / \
    corrupt-verifier emulation (`C = {1}`, `corruptVerifierEnv`), the `simAcceptGame` decision \
    gap between `Prod.fst <$> D_yes` and `D_no` (`eps_lang`), and corrupt-prover / \
    honest-verifier emulation (`C = {0}`, `corruptProverEnv`) gives \
    `acceptProbOn <= adv_1 + adv_lang + adv_0` (`acceptProbOn_le_add_advantages`), its concrete \
    `Game.IndistinguishableWithin` specialization with call budgets `pDY + pV + 2`, \
    `2 * tS + pV`, and `pDN + 2 * tS + 3`, and `not_emulatesOn_fnizk_of_hardDecision` under the \
    explicit decision-gap premise `hhard` on `simAcceptGame` (deriving `hhard` from standalone \
    language indistinguishability against `IsPPTOn` additionally requires certifying strict-PPT \
    execution and reply caps for `simProve` on both `D_yes` and `D_no`). \
    `unboundedDecideScheme_separates_lang` shows necessity and exact tightness (`1 = 0 + 1 + 0`) \
    of `eps_lang` against unbounded simulators for every relation `R` with `0 <= proofBound \
    kappa`."

register_result "uc-impossibility-nizk-typedpush" where
  title := "Statically typed `UC.TypedPush` lift of the plain-model UC NIZK impossibility \
    trade-off for `fnizk`"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.eval_exec_real_corruptVerifierEnv_typedPush,
    Cslib.Crypto.Protocols.UC.eval_exec_fnizk_corruptVerifierEnv_typedPush,
    Cslib.Crypto.Protocols.UC.eval_exec_real_corruptProverEnv_typedPush,
    Cslib.Crypto.Protocols.UC.eval_exec_fnizk_corruptProverEnv_typedPush_eq_pure_false,
    Cslib.Crypto.Protocols.UC.acceptProbOn_le_add_advantages_typedPush,
    Cslib.Crypto.Protocols.UC.acceptProbOn_le_of_ucTypedPushGame_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.not_close_fnizk_typedPush_of_hardDecision
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) lifting the plain-model \
    one-message UC NIZK quantitative trade-off, `Game.IndistinguishableWithin` bound, and \
    asymptotic impossibility corollary into `TypedPush.ucTypedPushSystem` over embedded \
    pull-model wrappers (`ucProtoComp`, `ucAdvComp`, `ucEnvComp`, not arbitrary native \
    `PushComponent` or `EnvComponent` participants). Uses explicit pull-bridge fuel thresholds \
    `ucPullBridgeFuel 2 1 = 9` (real `C = {1}`), `ucPullBridgeFuel 2 tS` (ideal `C = {1}` with \
    external-query schedule `tS`), `ucPullBridgeFuel 3 1 = 13` (real `C = {0}`), and unrestricted \
    `fuel_0I` for every simulator `S_0` regardless of runtime or query count. Inherits the \
    single-slot, fixed-simulator, and explicit `hhard` scope caveats from \
    `CslibFrontier.Crypto.Protocols.UC.Impossibility.NIZK`."
