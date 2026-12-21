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
  title := "Round-by-round soundness implies IOP state-restoration soundness"
  topic := "cryptography"
  sources := [
    { paper := ChiesaYogev2024,
      theorem := "Theorem 31.2.1",
      locator := "Version 1.2 (2026-03-25), Chapter 31, printed p. 388 (PDF p. 404); Definitions \
        23.2.1–23.2.2, pp. 261–262 (PDF pp. 277–278); Definitions 31.1.1–31.1.2, pp. 382–383 \
        (PDF pp. 398–399)" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.BCS.stateRestorationSoundness_of_roundByRound
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit by reviewer-t1-1c-shard5 on 2026-12-11 at \
    commit 6234d7e3c2 (not human review). Checked stateRestorationSoundness_of_roundByRound and \
    opened IOPRoundByRoundSoundness, IOPStateRestorationSoundness, sriopHandler, \
    SRTranscriptUnlocked, and sriopSoundnessGame against ChiesaYogev2024 Version 1.2 \
    (2026-03-25, \
    https://raw.githubusercontent.com/hash-based-snargs-book/hash-based-snargs-book/main/snargs-book.pdf, \
    SHA-256 e43198ba): Ch. 23 Defs 23.2.1–23.2.2 (printed pp. 261–262, PDF pp. 277–278), Ch. 31 \
    Defs 31.1.1–31.1.2 (printed pp. 382–383, PDF pp. 398–399), and Thm 31.2.1 (printed p. 388, \
    PDF p. 404)."
  scope := "For any r-round PublicCoinIOP with fixed oracle-table size 2^d and finite nonempty \
    challenge set Chal, IOPStateRestorationSoundness (Chapter 23 Definitions 23.2.1–23.2.2 via \
    sriopHandler and sriopSoundnessGame) quantifies over all deterministic b-query \
    state-restoration provers (OracleComp.IsQueryBounded P_SR b) adaptively choosing (x, tr). \
    Randomized ProbOracleComp provers transfer via coin fixing \
    (ProbOracleComp.coinLaw_bind_runWith_fixCoins). Given IOPRoundByRoundSoundness with per-round \
    escape probability ≤ ε_rbr under uniform Chal, state-restoration soundness error is at most \
    b * ε_rbr. Scope notes: (1) information-theoretic query-bounded model with no runtime bound \
    on provers; (2) Theorem 31.3.1 (RBR knowledge soundness from Definition 31.1.6's two-phase \
    per-round experiment, tracked as open in #6042 and #5293) is not registered here: \
    stateRestorationKnowledgeSoundness_of_deterministicRoundByRound is only a \
    deterministic-extraction special case assuming deterministic extract_of_doomed on \
    complete doomed transcripts; (3) the bound is b * ε_rbr rather than the book's (t + k) * \
    ε_rbr because SRTranscriptUnlocked counts the r transcript-unlocking queries inside the \
    b-query budget (matching bcsToSRProver's t_FS + r budget), and sriopHandler allows adaptive \
    statement choice q.stmt."

register_result "bcs-rom-of-state-restoration" where
  title := "The BCS transform preserves adaptive soundness and straight-line knowledge soundness \
    in the random-oracle model from state-restoration IOPs"
  topic := "cryptography"
  sources := [
    { paper := ChiesaYogev2024,
      theorem := "Theorems 25.2.1 and 26.1.1 (straightline branch)",
      locator := "Version 1.2 (2026-03-25), Chapter 23 Definitions 23.2.1–23.2.3, printed \
        pp. 261–262 (PDF pp. 277–278); Chapter 25 Remark 25.1.3, p. 276 (PDF p. 292), Theorem \
        25.2.1, Lemma 25.2.2, and Construction 25.2.3, pp. 278–280 (PDF pp. 294–296); Chapter \
        26 Theorem 26.1.1, Lemma 26.1.2, and Construction 26.1.3, pp. 288–290 (PDF pp. 304–306)" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.BCS.bcsROMSoundness_of_stateRestoration,
    Cslib.Crypto.Protocols.BCS.bcsROMSoundness_of_stateRestoration_of_prover_verifier,
    Cslib.Crypto.Protocols.BCS.bcsROMKnowledgeSoundness_of_stateRestoration,
    Cslib.Crypto.Protocols.BCS.bcsROMKnowledgeSoundness_of_stateRestoration_of_prover_verifier
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit by reviewer-t1-1c-shard5 on 2026-12-11 at \
    commit 6234d7e3c2 (not human review). Checked all four BCS ROM soundness and straight-line \
    knowledge-soundness theorems and opened bcsSoundnessGame, bcsKnowledgeSoundnessGame, \
    bcsToSRProver, isQueryBounded_bcsToSRProver, IOPStateRestorationSoundness, and \
    IOPStateRestorationKnowledgeSoundness against ChiesaYogev2024 Version 1.2 (2026-03-25, \
    https://raw.githubusercontent.com/hash-based-snargs-book/hash-based-snargs-book/main/snargs-book.pdf, \
    SHA-256 e43198ba). Historical credit BenSassonChiesaSpooner2016 (TCC 2016-B, LNCS 9986, \
    pp. 31–60 / ePrint 2016/116) was not inspected directly and is kept in scope."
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
    (d) information-theoretic query-bounded provers (OracleComp / ProbOracleComp via coin fixing, \
    no runtime bound here; BCS.ROM.PolyTime certifies bcsExtractWitness separately); (e) adaptive \
    statement choice (x, prf) by P. Historical credit: BenSassonChiesaSpooner2016 \
    (TCC 2016-B, pp. 31–60)."
