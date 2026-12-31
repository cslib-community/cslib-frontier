/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Impossibility.OPRF
import CslibFrontier.Crypto.Protocols.UC.Impossibility.OPRF.TypedPush

/-!
# Collected results: plain-model UC OPRF impossibility and `UC.TypedPush` lift
-/

register_result "uc-impossibility-oprf" where
  title := "Plain-model UC OPRF impossibility and straight-line extraction trade-off against \
    foprf with a UC.TypedPush lift"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.OPRF.succProbability_exec_foprf_corruptClientEnv_le,
    Cslib.Crypto.Protocols.UC.OPRF.exec_foprf_corruptServerEnv_eq,
    Cslib.Crypto.Protocols.UC.OPRF.sum_succProbability_exec_foprf_corruptServerEnv_le_one,
    Cslib.Crypto.Protocols.UC.OPRF.correctProb_le_ideal_add_advantage,
    Cslib.Crypto.Protocols.UC.OPRF.sum_correctProb_le_one_add_advantage,
    Cslib.Crypto.Protocols.UC.OPRF.sum_correctProb_le_of_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.OPRF.not_emulatesDummyWithin_foprf,
    Cslib.Crypto.Protocols.UC.OPRF.not_realizesWithin_foprf,
    Cslib.Crypto.Protocols.UC.OPRF.not_realizes_foprf,
    Cslib.Crypto.Protocols.UC.OPRF.not_realizes_foprf_of_perfectlyCorrect
  ]
  corollaries := [
    Cslib.Crypto.Protocols.UC.OPRF.PlainOPRFScheme.toProtocol_polyBounded,
    Cslib.Crypto.Protocols.UC.OPRF.corruptRouter_foprf_isBounded,
    Cslib.Crypto.Protocols.UC.OPRF.isQueryBounded_simExtractRaw,
    Cslib.Crypto.Protocols.UC.OPRF.isQueryBounded_honestOPRFEnv,
    Cslib.Crypto.Protocols.UC.OPRF.honestOPRFEnv_isExtQueryBounded,
    Cslib.Crypto.Protocols.UC.OPRF.isQueryBounded_corruptClientEnv,
    Cslib.Crypto.Protocols.UC.OPRF.corruptClientEnv_isExtQueryBounded,
    Cslib.Crypto.Protocols.UC.OPRF.isQueryBounded_corruptServerEnv,
    Cslib.Crypto.Protocols.UC.OPRF.corruptServerEnv_isExtQueryBounded,
    Cslib.Crypto.Protocols.UC.OPRF.eval_exec_honestOPRFEnv,
    Cslib.Crypto.Protocols.UC.OPRF.eval_exec_real_corruptClientEnv,
    Cslib.Crypto.Protocols.UC.OPRF.eval_exec_real_corruptServerEnv,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_exec_typedPush_honestOPRFEnv,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_exec_typedPush_real_corruptClientEnv,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_exec_typedPush_real_corruptServerEnv,
    Cslib.Crypto.Protocols.UC.TypedPush.succProb_typedPush_foprf_corruptClient_le,
    Cslib.Crypto.Protocols.UC.TypedPush.exec_typedPush_foprf_corruptServerEnv_eq,
    Cslib.Crypto.Protocols.UC.TypedPush.sum_succProb_typedPush_foprf_corruptServer_le_one,
    Cslib.Crypto.Protocols.UC.TypedPush.sum_correctProb_le_typedPush_advantage,
    Cslib.Crypto.Protocols.UC.TypedPush.sum_correctProb_le_typedPush_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.TypedPush.not_typedPush_emulatesWithin_foprf,
    Cslib.Crypto.Protocols.UC.TypedPush.not_typedPush_emulates_foprf,
    Cslib.Crypto.Protocols.UC.TypedPush.not_typedPush_emulates_foprf_of_perfectlyCorrect
  ]
  review := .recorded
  scope := "Independent library formulation (original := true, sources := []; no external theorem \
    claimed) proving a plain-model quantitative straight-line extraction trade-off and \
    impossibility theorem against the ticket-counted ideal UC OPRF functionality foprf \
    (CslibFrontier/Crypto/Protocols/UC/Functionality/OPRF.lean), together with a statically typed \
    UC.TypedPush lift via ucTypedPushSystem and ucPullBridgeFuel. For any two-message private-coin \
    scheme PlainOPRFScheme (including non-programmable setup gen : Nat -> ProbComp Param with no \
    simulator trapdoor; pure plain model is Param := Unit, gen := fun _ => pure ()), any \
    output-length schedule outBits : Nat -> Nat, and any finite input set X : Finset (List Bool), \
    honest correctness summed over x in X is bounded above by 1 + |X| * 2^(-outBits kappa) \
    plus the sums over x in X of the dummy-adversary distinguishing advantages of \
    corruptClientEnv (C = {1}, total budget pB + pF + 5, external budget 5) and \
    corruptServerEnv (C = {0}, total budget 5 * tS + 3, external budget 3). In particular, when \
    1 <= outBits kappa eventually, no perfectly correct two-message plain-model scheme with \
    polynomial blind and finalize call budgets UC-realizes foprf (witnessed by \
    X = {[], [false], [true]}). The UC.TypedPush module lifts every execution identity, ideal \
    bound, quantitative trade-off, and impossibility statement to ucTypedPushSystem at explicit \
    ucPullBridgeFuel bZ tA = 2 * bZ * (tA + 1) + 1 step budgets (bZ = 5 for corruptClientEnv, \
    bZ = 3 for corruptServerEnv, external-query simulator bounds IsExtQueryBounded, and separate \
    real/ideal fuel schedules allowed). Model \
    boundaries: two-message protocols with private-coin algorithms only (no programmable random \
    oracle or simulator trapdoor in gen, so this does not contradict CRS-with-trapdoor or \
    programmable-RO protocols such as 2HashDH); statistical call-bounded model with static \
    corruptions and unbounded local computation (computational strict-PPT impossibility and \
    multi-round protocols remain open); UC.TypedPush results cover embedded pull-model components \
    (ucEnvComp, ucAdvComp, ucProtoComp), not arbitrary native push components."
