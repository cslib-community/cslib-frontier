/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.TypedPush

/-!
# Collected results: typed-push realizations of `syncSigProtocol`
-/

register_result "uc-typedpush-syncsig" where
  title := "Typed-push realizations of syncSigProtocol in the pull-embedded UC port model, with \
    concrete EUF-CMA security and a sharp scheduler-step threshold"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.isExtQueryBounded_syncSigCapSim,
    Cslib.Crypto.Protocols.UC.bufferedCount_syncSigSim_step_le,
    Cslib.Crypto.Protocols.UC.absorbAdversary_syncSigCapSim,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_run_typedPush_syncSigProtocol,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_run_typedPush_syncSigCapSim,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_run_typedPush_syncSig_none_eq_zero,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_syncSigPush_of_exact,
    Cslib.Crypto.Protocols.UC.TypedPush.advantage_syncSigPush_le_eufCma,
    Cslib.Crypto.Protocols.UC.TypedPush.advantage_syncSigPush_fsyncSig_le_eufCma,
    Cslib.Crypto.Protocols.UC.TypedPush.syncSigPush_indistinguishableWithin_of_reduction_within,
    Cslib.Crypto.Protocols.UC.TypedPush.syncSigPush_close_of_eufCma,
    Cslib.Crypto.Protocols.UC.TypedPush.isPPT_syncSigPush,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_run_typedPush_pushProbeEnv_four,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_run_typedPush_pushProbeEnv_five,
    Cslib.Crypto.Protocols.UC.TypedPush.advantage_syncSigPush_pushProbeEnv,
    Cslib.Crypto.Protocols.UC.TypedPush.not_syncSigPush_indistinguishableWithin_four
  ]
  review := .recorded
  scope := "Independent library formulation (original := true, sources := []; no external theorem \
    claimed) in the fixed-party, fixed-round, single-session, static-corruption UC port model. The \
    typed-push systems embed pull-model components only: native push components are out of scope \
    and no equivalence with interactive Turing machine UC is claimed. Budgets count external \
    queries, with private coins free, and are explicit hypotheses (SyncSigPushBudget), not \
    consequences of strict PPT. Covers: (1) syncSigCapSim, which cuts syncSigSim at B κ buffered \
    injections, with budget n + 1 + B κ per activation and program equality after absorption for \
    environments making at most B κ external queries, so the simulator depends on that bound; \
    (2) equality with the pull-model output laws and timeout probability 0 for the real and ideal \
    runs; (3) advantage at most (n - C.card) times the EUF-CMA success of the explicit forger \
    syncSigForger against fSyncSigWord and fsyncSig, error 0 on IsExactSyncSigRegime, and a \
    conditional resource form whose reduction admissibility is supplied by the caller; \
    (4) computational closeness under WordSignatureScheme.EUFCMA on syncSigExecCutSource tests, \
    and strict-PPT output laws without it (output laws only, no scheduler or capped-simulator \
    running-time certificate); (5) for a one-query environment and the dummy adversary, timeout \
    with probability 1 at 4 scheduler steps and completion from 5 = ucPullBridgeFuel 1 1 steps, \
    hence advantage 1 and 0. The gap in (5) is a scheduler timeout, not a protocol attack, and \
    sharpness is shown at that instance only."
