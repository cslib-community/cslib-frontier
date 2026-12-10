/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.BCS.ROM.StateRestoration

/-!
# Collected results: State-restoration IOPs and BCS random-oracle reductions
-/

register_result "iop-rbr-implies-state-restoration" where
  title := "Round-by-round soundness and knowledge soundness imply IOP state-restoration \
    soundness and straight-line knowledge soundness"
  topic := "cryptography"
  sources := [
    { paper := ChiesaYogev2024,
      theorem := "Theorems 31.2.1 and 31.3.1",
      locator := "Version 1.2 (2026-03-25), Chapter 31, printed pp. 388 and 391 (PDF pp. 404 \
        and 407); Definitions 23.2.1–23.2.3, pp. 261–262 (PDF pp. 277–278); Definitions \
        31.1.1–31.1.2 and 31.1.6, pp. 383 and 386 (PDF pp. 399 and 402)" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.BCS.stateRestorationSoundness_of_roundByRound,
    Cslib.Crypto.Protocols.BCS.stateRestorationKnowledgeSoundness_of_roundByRound
  ]
  review := .recorded
  scope := "For any r-round PublicCoinIOP with fixed oracle-table size 2^d and finite nonempty \
    challenge set Chal, IOPStateRestorationSoundness and IOPStateRestorationKnowledgeSoundness \
    (Chapter 23 Definitions 23.2.1–23.2.3 via sriopHandler, sriopSoundnessGame, and \
    sriopKnowledgeGame) quantify over all deterministic b-query state-restoration provers \
    (OracleComp.IsQueryBounded P_SR b) adaptively choosing (x, tr). Randomized ProbOracleComp \
    provers transfer via coin fixing (ProbOracleComp.coinLaw_bind_runWith_fixCoins). Given \
    IOPRoundByRoundSoundness (resp. IOPRoundByRoundKnowledgeSoundness) with per-round escape \
    probability ≤ ε_rbr under uniform Chal, state-restoration error is at most b * ε_rbr. \
    Deviations from Chiesa–Yogev: (1) formalizes only the straight-line branch via deterministic \
    transcript-only iopExtract : Stmt → (Fin r → OracleTable d Sym) → Wit (rewinding SR \
    knowledge soundness Definition 23.2.5 remains open in #6042); (2) \
    IOPRoundByRoundKnowledgeSoundness assumes deterministic extract_of_doomed on complete doomed \
    transcripts, which is stronger than \
    Definition 31.1.6's two-phase per-round experiment; (3) information-theoretic query-bounded \
    model with no runtime bound on provers or iopExtract."

register_result "bcs-rom-of-state-restoration" where
  title := "The BCS transform preserves adaptive soundness and straight-line knowledge soundness \
    in the random-oracle model from state-restoration IOPs"
  topic := "cryptography"
  sources := [
    { paper := ChiesaYogev2024,
      theorem := "Theorems 25.2.1 and 26.1.1",
      locator := "Version 1.2 (2026-03-25), Chapter 25 Theorem 25.2.1, Lemma 25.2.2, and \
        Construction 25.2.3, printed pp. 278–280 (PDF pp. 294–296), Remark 25.1.3, p. 276 \
        (PDF p. 292); Chapter 26 Theorem 26.1.1, Lemma 26.1.2, and Construction 26.1.3, printed \
        pp. 288–290 (PDF pp. 304–306)" },
    { paper := BenSassonChiesaSpooner2016,
      theorem := "BCS transformation soundness and straight-line knowledge extraction",
      locator := "TCC 2016-B, pp. 31–60" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.BCS.bcsROMSoundness_of_stateRestoration,
    Cslib.Crypto.Protocols.BCS.bcsROMSoundness_of_stateRestoration_of_prover_verifier,
    Cslib.Crypto.Protocols.BCS.bcsROMKnowledgeSoundness_of_stateRestoration,
    Cslib.Crypto.Protocols.BCS.bcsROMKnowledgeSoundness_of_stateRestoration_of_prover_verifier
  ]
  review := .recorded
  scope := "Adaptive two-channel BCS ROM soundness (bcsSoundnessGame) and straight-line knowledge \
    soundness (bcsKnowledgeSoundnessGame via bcsExtractWitness on the prover's pre-verifier Merkle \
    trace tr_P with zero rewinding) for any r-round PublicCoinIOP satisfying \
    IOPStateRestorationSoundness (error ε_sr) or IOPStateRestorationKnowledgeSoundness (error \
    κ_sr with deterministic transcript-only iopExtract). Explicit additive error bound \
    err (t_FS + r) + (t_FS + r) * ((t_FS + r) * (1 / |Chal|)) + Q_MT * ((3 * Q_MT + r * \
    (t_FS + r)) * (1 / 2^σ)), where Q_MT is either the combined prover-plus-verifier Merkle budget \
    or t_MT + q_V for separate prover and P.support verifier budgets. Explicit ProbOracleComp \
    reduction bcsToSRProver makes at most t_FS + r state-restoration queries \
    (isQueryBounded_bcsToSRProver). Deviations: (a) unsalted (s_MT = s_FS = 0) two-channel ROM \
    MerkleHashSpec ⊕ₒ BCSFSSpec with transcript-chained Fiat–Shamir (Remark 25.1.3) and additive \
    ROM error formula rather than salted single-oracle BCS; (b) fixed-depth 2^d Merkle trees and \
    Function.LeftInverse decSym encSym; (c) straight-line branch only (rewinding SR knowledge \
    soundness Definition 23.2.5, privacy salts, and BCS zero knowledge remain open in #6042); \
    (d) deterministic extract_of_doomed in the upstream RBR-to-SR route vs Definition 31.1.6; \
    (e) information-theoretic query-bounded provers (OracleComp / ProbOracleComp via coin fixing, \
    no runtime bound here; BCS.ROM.PolyTime certifies bcsExtractWitness separately); (f) adaptive \
    statement choice (x, prf) by P."
