/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Impossibility.ZeroKnowledgePlainModelPPT
import CslibFrontier.Crypto.Protocols.UC.Impossibility.ZeroKnowledgeTypedPush

/-!
# Collected results: impossibility of plain-model UC zero knowledge
-/

register_result "uc-impossibility-zero-knowledge" where
  title := "Impossibility of plain-model UC zero knowledge for hard relations, with a concrete \
    witness-extraction bound and its typed-push form"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.PlainZKProtocol.not_emulatesOn_fzk
  ]
  corollaries := [
    Cslib.Crypto.Protocols.UC.exists_cost_relay,
    Cslib.Crypto.Protocols.UC.isEfficient_relay,
    Cslib.Crypto.Protocols.UC.zkSplitAcceptProb_le_extract_add_advantage,
    Cslib.Crypto.Protocols.UC.zkSplitAcceptProb_le_of_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.PlainZKProtocol.acceptProb_le_extract_add_advantage,
    Cslib.Crypto.Protocols.UC.negligible_zkSplitGame_of_close,
    Cslib.Crypto.Protocols.UC.negligible_zkSplitGame_of_emulatesOn,
    Cslib.Crypto.Protocols.UC.canonicalWitnessProtocol_realizes,
    Cslib.Crypto.Protocols.UC.succProbability_extractWitness_canonicalWitnessSim,
    Cslib.Crypto.Protocols.UC.TypedPush.zkSplitAcceptProb_le_extract_add_typedPush_advantage,
    Cslib.Crypto.Protocols.UC.TypedPush.zkSplitAcceptProb_le_of_typedPush_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.TypedPush.negligible_zkSplitGame_of_typedPush_close,
    Cslib.Crypto.Protocols.UC.fzk_isBounded,
    Cslib.Crypto.Protocols.UC.handle_fzk_proved,
    Cslib.Crypto.Protocols.UC.ZKWitnessState.record_valid,
    Cslib.Crypto.Protocols.UC.fzk_witness_invariant,
    Cslib.Crypto.Protocols.UC.exists_fzk_pptCertificate,
    Cslib.Crypto.Protocols.UC.isPPTOn_fzk_onInput,
    Cslib.Crypto.Protocols.UC.isPPTOn_fzk_onBackdoor,
    Cslib.Crypto.Protocols.UC.fzk_isPPT,
    Cslib.Crypto.Protocols.UC.Machine.splitEval_query_inl_bind,
    Cslib.Crypto.Protocols.UC.Machine.splitEval_query_inr_bind,
    Cslib.Crypto.Protocols.UC.Machine.splitEval_bind,
    Cslib.Crypto.Protocols.UC.Machine.closeEval_runFrom_absorbRight,
    Cslib.Crypto.Protocols.UC.Machine.closeEval_runFrom_absorbLeft,
    Cslib.Crypto.Protocols.UC.Machine.eval_run_link_absorbRight,
    Cslib.Crypto.Protocols.UC.Machine.eval_run_link_absorbLeft,
    Cslib.Crypto.Protocols.UC.Machine.runFrom_absorbLeft_eq_swap,
    Cslib.Crypto.Protocols.UC.Machine.link_absorbLeft_eq_swap,
    Cslib.Crypto.Protocols.UC.Machine.runFrom_absorbRight_liftRightProgram,
    Cslib.Crypto.Protocols.UC.Machine.link_absorbRight_comp,
    Cslib.Crypto.Protocols.UC.Machine.isQueryBounded_link_absorbRight,
    Cslib.Crypto.Protocols.UC.Machine.isQueryBounded_link_absorbLeft,
    Cslib.Crypto.Protocols.UC.Machine.IsPPTFamily.absorbRight,
    Cslib.Crypto.Protocols.UC.Machine.isOraclePPTOn_lowerWith_swapProgram,
    Cslib.Crypto.Protocols.UC.Machine.isCostBounded_link_absorbRight,
    Cslib.Crypto.Protocols.UC.Machine.isCostBounded_swapProgram,
    Cslib.Crypto.Protocols.UC.Machine.isPPT_finalState_of_reachable,
    Cslib.Crypto.Protocols.UC.eval_exec_corruptVerifierEnv,
    Cslib.Crypto.Protocols.UC.eval_exec_corruptProverEnv,
    Cslib.Crypto.Protocols.UC.splitRun_fzk_eq_simulatedProver,
    Cslib.Crypto.Protocols.UC.succProbability_ideal_corruptProverEnv_le,
    Cslib.Crypto.Protocols.UC.eval_exec_fzk_corruptVerifierEnv,
    Cslib.Crypto.Protocols.UC.isQueryBounded_zkSplitProgram,
    Cslib.Crypto.Protocols.UC.isQueryBounded_corruptVerifierEnv,
    Cslib.Crypto.Protocols.UC.isQueryBounded_corruptProverEnv,
    Cslib.Crypto.Protocols.UC.isQueryBounded_extractWitness,
    Cslib.Crypto.Protocols.UC.isOraclePPTOn_zkSplitProgram,
    Cslib.Crypto.Protocols.UC.exists_cost_zkSplitProgram,
    Cslib.Crypto.Protocols.UC.isPPT_corruptVerifierEnv,
    Cslib.Crypto.Protocols.UC.run_corruptRouter_fzk_recorded,
    Cslib.Crypto.Protocols.UC.replyCapOn_fzk_simulatedProverStage,
    Cslib.Crypto.Protocols.UC.isPPT_corruptProverEnv,
    Cslib.Crypto.Protocols.UC.isPPT_extractWitness,
    Cslib.Crypto.Protocols.UC.PlainZKProtocol.isCostBounded_relay,
    Cslib.Crypto.Protocols.UC.PlainZKProtocol.splitEval_relay,
    Cslib.Crypto.Protocols.UC.PlainZKProtocol.zkSplitGame_toProtocol,
    Cslib.Crypto.Protocols.UC.canonicalWitnessSim_isBounded,
    Cslib.Crypto.Protocols.UC.exec_canonicalWitnessProtocol_eq,
    Cslib.Crypto.Protocols.UC.acceptGame_canonicalWitnessProtocol,
    Cslib.Crypto.Protocols.UC.TypedPush.isExtQueryBounded_zkSplitProgram,
    Cslib.Crypto.Protocols.UC.TypedPush.isExtQueryBounded_corruptVerifierEnv,
    Cslib.Crypto.Protocols.UC.TypedPush.isExtQueryBounded_corruptProverEnv
  ]
  review := .recorded
  scope := "Independent quantitative formulation in this library's pull-port UC model (static \
    corruption, dummy adversary) and UC.TypedPush extension for the witness-submission \
    zero-knowledge functionality fzk R; Canetti-Fischlin [CanettiFischlin2001] is cited in module \
    docstrings as background motivation only. (1) Unconditional bound: for every protocol, \
    relation, message schedule and pair of simulators, the probability that an honest verifier \
    accepts an honest prover across two independent sessions sharing only the scheduled messages \
    is at most the probability that an extractor given only the statement finds a witness, plus \
    the two distinguishing advantages; also with explicit call budgets. For message-passing \
    protocols without setup this is the completeness of the honest run. (2) Computational \
    impossibility: a strict-PPT message-passing protocol over a finite alphabet with polynomially \
    many rounds and non-negligible completeness does not UC-emulate fzk R \
    (Computational.EmulatesOn) against reply-capped simulators (target profile Profile.execCut) \
    when R has a strict-PPT decider, Gen is a strict-PPT instance generator producing valid \
    pairs, and witnesses are hard to find for uniform strict-PPT algorithms (WitnessHard). \
    Hardness (WitnessHard) is a hypothesis and is not proved for any relation. (3) Positive \
    result: in the call-bounded sense of Realizes, where local computation is free, every \
    relation is realized, and the bound in (1) is attained. (4) Typed-push versions of (1) and \
    of the bound for fixed simulators, for embedded pull components at sufficient scheduler fuel. \
    Not covered: adaptive corruption, non-uniform adversaries, native push adversaries."
