/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Impossibility.HomomorphicCommitment.TypedPush

/-!
# Collected results: plain-model UC impossibility for XOR-homomorphic bit commitment
-/

register_result "uc-impossibility-hcom" where
  title := "Plain-model UC impossibility and concrete quantitative trade-off for \
    XOR-homomorphic bit commitment (fHCom 0 cap) in the pull model"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.HComImpossibility.eval_exec_honestHComEnv,
    Cslib.Crypto.Protocols.UC.HComImpossibility.eval_exec_real_corruptReceiverEnv,
    Cslib.Crypto.Protocols.UC.HComImpossibility.exec_fHCom_corruptReceiverEnv_eq,
    Cslib.Crypto.Protocols.UC.HComImpossibility.exec_real_corruptCommitterEnv_eq,
    Cslib.Crypto.Protocols.UC.HComImpossibility.exec_real_corruptCommitterEnv_eq_exec_fHCom,
    Cslib.Crypto.Protocols.UC.HComImpossibility.succProbability_exec_fHCom_corruptCommitterEnv,
    Cslib.Crypto.Protocols.UC.HComImpossibility.acceptProb_add_le_one_add_advantage,
    Cslib.Crypto.Protocols.UC.HComImpossibility.acceptProb_add_le_of_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.HComImpossibility.not_emulatesDummyWithin_fHCom,
    Cslib.Crypto.Protocols.UC.HComImpossibility.not_realizesWithin_fHCom,
    Cslib.Crypto.Protocols.UC.HComImpossibility.not_realizes_fHCom,
    Cslib.Crypto.Protocols.UC.HComImpossibility.not_realizes_fHCom_of_perfectlyComplete
  ]
  review := .recorded
  scope := "Independent library formulation (original := true, sources := []) adapting the \
    Canetti-Fischlin plain-model impossibility argument (CanettiFischlin2001, Theorem 6) to the \
    two-party unidirectional XOR-homomorphic bit-commitment functionality fHCom 0 cap without \
    setup. Covers: (1) real-world completeness equalities matching PlainHComScheme.acceptGame; \
    (2) the man-in-the-middle equivocation identity between ideal corrupted-receiver (C = {1}) \
    and real corrupted-committer (C = {0}) runs through simulatedTranscriptGame; (3) the \
    ideal-world binding inequality bounding the sum of false and true success probabilities by 1; \
    (4) concrete single-(kappa, id) quantitative trade-offs against arbitrary simulators and \
    Game.IndistinguishableWithin; and (5) concrete and asymptotic plain-model impossibility \
    theorems against dummy-adversary emulation and full UC realization (assuming \
    polynomial-call-bounded linear-opening verification hV at slot id, eventually id < cap kappa, \
    and honest acceptance probabilities summing to at least 1 + c with c > 0). \
    Model boundaries: PlainHComScheme models a two-party, single-session plain-model multi-slot \
    commitment and linear-opening protocol with no setup and no shared state; when cap kappa = 0, \
    fHCom 0 cap accepts no commitments and is trivially realizable; PolyBounded counts oracle \
    calls rather than local computation time; no equivalence with interactive Turing machine UC \
    (Canetti2020) is claimed."

register_result "uc-typedpush-impossibility-hcom" where
  title := "Typed-push (UC.TypedPush pull-bridge) plain-model UC impossibility and concrete \
    quantitative trade-off for XOR-homomorphic bit commitment (fHCom 0 cap)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.HComImpossibility.succProbability_typedPush_fHCom_corruptCommitter,
    Cslib.Crypto.Protocols.UC.HComImpossibility.acceptProb_add_le_typedPush_advantage,
    Cslib.Crypto.Protocols.UC.HComImpossibility.not_typedPush_emulates_fHCom_of_envExtBounded,
    Cslib.Crypto.Protocols.UC.HComImpossibility.not_typedPush_emulates_fHCom
  ]
  review := .recorded
  scope := "Independent library formulation (original := true, sources := []) lifting the \
    plain-model UC impossibility and quantitative trade-off for fHCom 0 cap into the statically \
    typed three-role pull-bridge embedding ucTypedPushSystem. Covers: (1) an unconditional \
    ideal-world C = {0} binding bound for all fuels and all simulators S0 (no \
    Machine.IsExtQueryBounded or fuel hypothesis needed, since timeouts map to false); (2) a \
    concrete single-(kappa, id) trade-off requiring only real fuel ucPullBridgeFuel 4 1 <= fuelR \
    and unconstrained ideal fuels fuel1, fuel0 for arbitrary simulators S1, S0; and (3) per-(C, Z) \
    asymptotic impossibility theorems under constant environment external-query bounds alone \
    (arbitrary unbounded simulator S and per-(C, Z) fuel thresholds fuel0) or PolyBounded \
    hypotheses (assuming eventually id < cap kappa and honest acceptance probabilities summing to \
    at least 1 + c with c > 0). \
    Model boundaries: quantifies strictly over embedded pull-model components (ucEnvComp, \
    ucAdvComp, ucProtoComp), not arbitrary native push adversaries or environments; fixed two \
    parties, single session, static corruption, no setup; no equivalence with interactive Turing \
    machine UC (Canetti2020) is claimed."
