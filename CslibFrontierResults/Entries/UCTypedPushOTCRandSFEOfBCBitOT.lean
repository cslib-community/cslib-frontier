/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.TypedPushOfBCBitOTHonest

/-!
# Collected results: `UC.TypedPush` pull-bridge lift of `RandSFE/OfBCBitOT`
-/

register_result "uc-typedpush-otc-randsfe-bc-bitot-budgets" where
  title := "External-query budgets of the simulator stack for the `UC.TypedPush` lift of \
    `RandSFE/OfBCBitOT` (`randSFEProtocolOfBCBitOT`, synchronous barriers retained)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.fsfeRandCircuitFamily_isBounded,
    Cslib.Crypto.Protocols.UC.randSFEHonestSim_isExtQueryBounded,
    Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilySim_isExtQueryBounded,
    Cslib.Crypto.Protocols.UC.hComSim0Word_isExtQueryBounded,
    Cslib.Crypto.Protocols.UC.hCom2BitOTSimWord_isExtQueryBounded,
    Cslib.Crypto.Protocols.UC.comAndSimWord_isExtQueryBounded,
    Cslib.Crypto.Protocols.UC.hComMulSimWord_isExtQueryBounded,
    Cslib.Crypto.Protocols.UC.hComMulWordSimOfBitOT_isExtQueryBounded,
    Cslib.Crypto.Protocols.UC.multiHComBCRelay_isExtQueryBounded,
    Cslib.Crypto.Protocols.UC.multiHComWordSimOfBCBitOT_isExtQueryBounded,
    Cslib.Crypto.Protocols.UC.authGMWSimWord_isExtQueryBounded,
    Cslib.Crypto.Protocols.UC.authGMWSimWordOfBC_isExtQueryBounded,
    Cslib.Crypto.Protocols.UC.randSFESimOfBCBitOT_isExtQueryBounded
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := [], 0 novel assumptions) proving \
    the total-call bound `1` for `fsfeRandCircuitFamily` and `κ`- and capacity-independent \
    external-query budgets (`Machine.IsExtQueryBounded`, private coin draws cost `0`) across all \
    five layers of the verbatim word-state simulator `randSFESimOfBCBitOT` (reusing \
    `multiHComSimWord_isExtQueryBounded` from `MultiHComSimWord.lean`, retaining synchronous \
    barriers and local ideal subroutines). Full model boundary appears in \
    `uc-typedpush-otc-randsfe-bc-bitot`."

register_result "uc-typedpush-otc-randsfe-bc-bitot" where
  title := "Statically typed pull-bridge push-semantics (`UC.TypedPush`) lift of randomized \
    circuit-family SFE over local explicit broadcast and bit OT (`randSFEProtocolOfBCBitOT`, \
    synchronous barriers retained)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.advantage_randSFEOfBCBitOT_typedPush_le,
    Cslib.Crypto.Protocols.UC.advantage_randSFEOfBCBitOT_typedPush_le_of_exact,
    Cslib.Crypto.Protocols.UC.advantage_randSFEOfBCBitOT_typedPush_le_of_empty,
    Cslib.Crypto.Protocols.UC.eval_exec_randSFEOfBCBitOT_typedPush_eq_of_univ,
    Cslib.Crypto.Protocols.UC.eval_exec_randSFEOfBCBitOT_typedPush_eq_of_le_one,
    Cslib.Crypto.Protocols.UC.isQueryBounded_run_fsfeRandCircuitFamily_typedPush,
    Cslib.Crypto.Protocols.UC.randSFEOfBCBitOT_typedPush_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.randSFEOfBCBitOT_typedPush_indistinguishableWithin_of_exact,
    Cslib.Crypto.Protocols.UC.randSFEOfBCBitOT_typedPush_indistinguishableWithin_of_empty,
    Cslib.Crypto.Protocols.UC.randSFEOfBCBitOT_typedPush_indistinguishableWithin_of_univ,
    Cslib.Crypto.Protocols.UC.close_randSFEOfBCBitOT_typedPush_of_calls,
    Cslib.Crypto.Protocols.UC.close_randSFEOfBCBitOT_typedPush_execCut,
    Cslib.Crypto.Protocols.UC.isPPT_real_exec_randSFEOfBCBitOT_typedPush_of_cost,
    Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_randSFEOfBCBitOT_typedPush_of_cost,
    Cslib.Crypto.Protocols.UC.randSFEOfBCBitOT_univ_fuel_separation
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := [], 0 novel assumptions) lifting \
    `randSFEProtocolOfBCBitOT` and its verbatim five-layer word-state simulator \
    `randSFESimOfBCBitOT` into the statically typed three-role pull-to-push bridge embedding \
    `UC.TypedPush.ucTypedPushSystem` (`ucEnvComp`, `ucAdvComp`, `ucProtoComp` only; not arbitrary \
    native `PushComponent` or `EnvComponent` programs and not interactive Turing machine UC \
    [Canetti2020]). Retains all stand-ins from `RandSFE/OfBCBitOT`: synchronous barriers \
    `AuthGMWNetQ.finalizeWire`, `AuthGMWNetQ.abort`, and slot-`1` `MultiHComNetQ.abort`; local \
    ideal explicit broadcast `fMultiBCWord` and local dynamic bidirectional bit OT `fot Bool`; \
    fixed party count `n`, single session, and static corruption without threshold. Covers \
    pointwise, concrete `Game.IndistinguishableWithin`, and exact-case (`Finset.univ` at ideal \
    fuel `ucPullBridgeFuel bZ 0`, `n ≤ 1`, downward-closed, and empty `Cset`) pull-to-push \
    transfers; reachable-run sampling budget against `dummyAdversary`; asymptotic \
    `Computational.Close` (call-bounded `randSFEOfBCBitOTSource` and `Profile.execCut` \
    `HasPolyRequestCost` forms, retaining `SteadyAdversaryAdmissible`); steadiness-free closed \
    `IsPPT encBool` output laws transferred distributionally via `IsPPT.congr` (certifying \
    output distributions, not a TM compilation of the `TypedPush` scheduler); and full-corruption \
    ideal-vs-real fuel separation (`3` vs. `4`/`5`, advantage `1` at `(4, 3)` and `(4, 4)`, `0` \
    at `(5, 3)`), reusing `pushProbeEnv`, `eval_run_typedPush_pushProbeEnv_four`, and \
    `eval_run_typedPush_pushProbeEnv_five` from `UC/TypedPush/Concrete.lean` (general 1-query \
    4-vs-5 scheduler sharpness is registered separately in \
    `uc-typedpush-pullbridge-fuel-sharpness`)."

register_result "uc-typedpush-otc-randsfe-bc-bitot-honest" where
  title := "Honest pending-state completion, full-delivery completion, and multi-query fuel \
    sharpness for the ideal `fsfeRandCircuitFamily`, and an honest pending-state lower bound for \
    the real `randSFEProtocolOfBCBitOT`, inside `UC.TypedPush`"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.eval_exec_fsfeRandCircuitFamily_typedPush_honest_pending,
    Cslib.Crypto.Protocols.UC.eval_exec_randSFEOfBCBitOT_typedPush_honest_pending_ge,
    Cslib.Crypto.Protocols.UC.fsfeRandCircuitFamily_honest_party_fuel_sharp,
    Cslib.Crypto.Protocols.UC.eval_exec_fsfeRandCircuitFamily_typedPush_deliver_complete,
    Cslib.Crypto.Protocols.UC.fsfeRandCircuitFamily_deliver_fuel_sharp
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := [], 0 novel assumptions). All \
    results are at `Cset = ∅` inside `UC.TypedPush.ucTypedPushSystem`. For the ideal functionality \
    `fsfeRandCircuitFamily`: honest `n`-party pending-state completion (`honestRandSFEEnv`, which \
    submits inputs and checks that undelivered polls return `none`), exact `(4 * n)`-vs-`(4 * n + \
    1)` multi-query party-port fuel sharpness, full-delivery completion (`fsfeRandDeliverEnv` \
    against `dummyAdversary`), and exact `(8 * n)`-vs-`(8 * n + 1)` full-delivery fuel sharpness; \
    tape sampling, `SFEBackdoor.deliver`, and `length_randCircuitEval` are exercised when `n ≥ 1`. \
    For the real protocol `randSFEProtocolOfBCBitOT`: only the pending-state acceptance lower \
    bound `1 - pairCount n * mulExtCap * 2⁻¹ ^ κ` on `honestRandSFEEnv`, against every adversary \
    with a per-activation external-query bound. Full-delivery completion is proved only for the \
    ideal `fsfeRandCircuitFamily`, not for `randSFEProtocolOfBCBitOT`. Full model boundary appears \
    in `uc-typedpush-otc-randsfe-bc-bitot`; general 1-query 4-vs-5 scheduler sharpness is \
    registered separately in `uc-typedpush-pullbridge-fuel-sharpness`."
