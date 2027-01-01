/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Impossibility.POPRF
import CslibFrontier.Crypto.Protocols.UC.Impossibility.POPRF.TypedPush

/-!
# Collected results: plain-model UC POPRF impossibility and `UC.TypedPush` lift
-/

register_result "uc-impossibility-poprf" where
  title := "Plain-model UC POPRF impossibility and straight-line extraction trade-off against \
    fpoprf with a UC.TypedPush lift"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.POPRF.succProbability_exec_fpoprf_corruptClientEnv_le,
    Cslib.Crypto.Protocols.UC.POPRF.exec_fpoprf_corruptServerEnv_eq,
    Cslib.Crypto.Protocols.UC.POPRF.sum_succProbability_exec_fpoprf_corruptServerEnv_le_one,
    Cslib.Crypto.Protocols.UC.POPRF.correctProb_le_ideal_add_advantage,
    Cslib.Crypto.Protocols.UC.POPRF.sum_correctProb_le_one_add_advantage,
    Cslib.Crypto.Protocols.UC.POPRF.sum_correctProb_le_of_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.POPRF.not_emulatesDummyWithin_fpoprf,
    Cslib.Crypto.Protocols.UC.POPRF.not_realizesWithin_fpoprf,
    Cslib.Crypto.Protocols.UC.POPRF.not_realizes_fpoprf,
    Cslib.Crypto.Protocols.UC.POPRF.not_realizes_fpoprf_of_perfectlyCorrect
  ]
  corollaries := [
    Cslib.Crypto.Protocols.UC.POPRF.PlainPOPRFScheme.toProtocol_polyBounded,
    Cslib.Crypto.Protocols.UC.POPRF.isQueryBounded_simExtract,
    Cslib.Crypto.Protocols.UC.POPRF.eval_exec_honestPOPRFEnv,
    Cslib.Crypto.Protocols.UC.POPRF.eval_exec_real_corruptClientEnv,
    Cslib.Crypto.Protocols.UC.POPRF.eval_exec_real_corruptServerEnv,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_exec_typedPush_honestPOPRFEnv,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_exec_typedPush_real_poprfCorruptClientEnv,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_exec_typedPush_real_poprfCorruptServerEnv,
    Cslib.Crypto.Protocols.UC.TypedPush.succProb_typedPush_fpoprf_corruptClient_le,
    Cslib.Crypto.Protocols.UC.TypedPush.exec_typedPush_fpoprf_corruptServerEnv_eq,
    Cslib.Crypto.Protocols.UC.TypedPush.sum_succProb_typedPush_fpoprf_corruptServer_le_one,
    Cslib.Crypto.Protocols.UC.TypedPush.sum_poprfCorrectProb_le_typedPush_advantage,
    Cslib.Crypto.Protocols.UC.TypedPush.sum_poprfCorrectProb_le_typedPush_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.TypedPush.not_typedPush_emulatesWithin_fpoprf,
    Cslib.Crypto.Protocols.UC.TypedPush.not_typedPush_emulates_fpoprf,
    Cslib.Crypto.Protocols.UC.TypedPush.not_typedPush_emulates_fpoprf_of_perfectlyCorrect
  ]
  review := .recorded
  scope := "Independent library formulation (original := true, sources := []; no external theorem \
    claimed) proving a plain-model quantitative straight-line extraction trade-off and \
    impossibility theorem against the ideal partially oblivious PRF functionality fpoprf \
    (CslibFrontier/Crypto/Protocols/UC/Functionality/POPRF.lean), together with a statically typed \
    UC.TypedPush lift via ucTypedPushSystem and ucPullBridgeFuel. PlainPOPRFScheme.toProtocol is a \
    multi-session two-message compilation matching the fpoprf interface: per-info multiset ticket \
    logs, a write-once public-key slot (publishPK for an honest server, registerPK for a corrupted \
    one) required before deliverToServer and deliverToClient and supplied to finalize, public \
    metadata info carried with each blinded request, and transient response and pending-session \
    slots cleared on delivery. For any two-message private-coin scheme PlainPOPRFScheme (including \
    non-programmable setup gen : Nat -> ProbComp Param with no simulator trapdoor; pure plain \
    model is Param := Unit, gen := fun _ => pure ()), any output-length schedule outBits : Nat -> \
    Nat, any public metadata info, and any finite input set X : Finset (List Bool), honest \
    correctness summed over x in X is bounded above by 1 + |X| * 2^(-outBits kappa) plus the sums \
    over x in X of the dummy-adversary distinguishing advantages of corruptClientEnv (C = {1}, one \
    allow info ticket, budget pB + pF + 7) and corruptServerEnv (C = {0}, budget 7 * tS + 3). The \
    corrupted-server experiment uses that fpoprf depends on client 1's honest party-port input \
    only through its public metadata info (never the private input). When correctness over X (at \
    fixed info) eventually exceeds 1 + c + |X| * 2^(-outBits kappa) for some c > 0, no scheme \
    with polynomial blind (restricted to x in X at info) and finalize call budgets UC-realizes \
    fpoprf; in particular, when 1 <= outBits kappa eventually, no perfectly correct two-message \
    plain-model scheme with polynomial blind and finalize call budgets UC-realizes fpoprf \
    (witnessed by info = [] and X = {[], [false], [true]}). The UC.TypedPush module lifts the \
    execution identities, the ideal-world input-hiding identity and bounds, the summed \
    quantitative trade-offs (separate real/ideal fuel schedules allowed), and the dummy-adversary \
    emulation impossibility theorems (refuting even a single shared fuel schedule ucPullBridgeFuel \
    (pZ.eval kappa) (max 1 (pS.eval kappa)) <= fuel, matching PullBridge.typedPush_of_emulates, \
    with per-(C, Z) negligible error in the asymptotic statements) to ucTypedPushSystem at \
    explicit ucPullBridgeFuel bZ tA = 2 * bZ * (tA + 1) + 1 step budgets; single-input \
    correctProb_le_ideal_add_advantage and general-adversary Realizes statements are proved in the \
    pull model (Impossibility/POPRF.lean). Model boundaries: two-message protocols with \
    private-coin algorithms only (no programmable random oracle, programmable common reference \
    string, or simulator trapdoor in gen, so this does not contradict random-oracle protocols such \
    as 3HashSDHI); statistical call-bounded model with static corruptions and unbounded local \
    computation (computational strict-PPT impossibility and multi-round protocols remain open); \
    UC.TypedPush results cover embedded pull-model components (ucEnvComp, ucAdvComp, \
    ucProtoComp), not arbitrary native push components."
