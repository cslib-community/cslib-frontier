/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.PostQuantum.SyndromeDecoding
import CslibFrontier.Crypto.Computational.PostQuantum.RankSyndromeDecoding
import CslibFrontier.Crypto.Computational.PostQuantum.MQ
import CslibFrontier.Crypto.Computational.PostQuantum.MinRank
import CslibFrontier.Crypto.Computational.PostQuantum.CodeAndMQ

/-!
# Unified code-based and multivariate post-quantum spine (`SD`, `RSD`, `MQ`, `MinRank`)
-/

open Cslib.Crypto.PostQuantum in
register_result "postquantum-code-mq-minrank-spine" where
  title := "Unified code-based and multivariate post-quantum spine (SD, RSD, MQ, MinRank) and \
    cross-scheme bridges"
  topic := "cryptography"
  sources := [
    { paper := BerlekampMcElieceVanTilborg1978, theorem := unverified, locator := unverified },
    { paper := GaboritZemor2016, theorem := unverified, locator := unverified },
    { paper := Patarin1996, theorem := unverified, locator := unverified },
    { paper := BussFrandsenShallit1999, theorem := unverified, locator := unverified },
    { paper := HQC2026, theorem := unverified, locator := unverified },
    { paper := UOV2026, theorem := unverified, locator := unverified },
    { paper := BeullensCamposCeliHessKannwischer2026, theorem := unverified, locator := unverified }
  ]
  theorems := [
    rankWeight_diagonal,
    isSolution_rsdOfSDInstance_diagonal_iff,
    isExactSolution_rsdOfSDInstance_diagonal_iff,
    niederreiterDecrypt_solves_sdOfMcElieceMasked,
    sd_syndrome_matches_mcElieceEncrypt,
    hqcSystematicMatrix_mulVec_append,
    hammingWeight_append_toZModSpace,
    isExactSolution_sdOfHQC,
    exists_sdExactSolution_of_mem_support_realSyndromeLaw,
    advantage_mqOilVanishingDistinguisher_uovIdeal,
    advantage_mqOilVanishingDistinguisher_uovBlock,
    advantage_mqOilVanishingDistinguisher_mayo,
    rank_stackedPolarEvalMatrix_le_of_vanishesOn,
    isSolution_minRankOfMQStackedPolar_of_mem,
    isSolution_minRankOfMQStackedPolar_uovIdeal,
    isSolution_minRankOfMQStackedPolar_uovBlock,
    isSolution_minRankOfMQStackedPolar_mayo
  ]
  corollaries := [
    SyndromeDecoding.succProbability_sdSearchGame_zeroSolver_weight_zero,
    SyndromeDecoding.half_le_advantage_sdZeroDistinguisher_weight_zero,
    SyndromeDecoding.succProbability_sdSearchGame_weightOneSolver,
    SyndromeDecoding.succProbability_sdSearchGame_zeroSolver_lt_one,
    RankSyndromeDecoding.succProbability_rsdSearchGame_zeroSolver_rank_zero,
    RankSyndromeDecoding.half_le_advantage_rsdZeroDistinguisher_rank_zero,
    RankSyndromeDecoding.succProbability_rsdSearchGame_linearPreimageSolver_of_min_le,
    RankSyndromeDecoding.succProbability_rsdSearchGame_zeroSolver_lt_one,
    MQ.eval_sampleUniformMQ_apply_eq_uniform,
    MQ.succProbability_mqSearchGameOf_gf2Identity,
    MQ.half_le_advantage_mqOilVanishingDistinguisher,
    MQ.succProbability_mqSearchGame_zeroSolver_lt_one,
    MinRank.succProbability_minRankSearchGame_zeroRankSolver,
    MinRank.half_le_advantage_minRankSpanDistinguisher_rank_zero,
    MinRank.succProbability_minRankSearchGame_firstUnitSolver_of_min_le,
    MinRank.succProbability_minRankSearchGame_firstUnitSolver_lt_one
  ]
  review := .recorded
  reviewNote := "Unified post-quantum search/decision spine, negative attack witnesses, \
    non-vacuity bounds, and algebraic bridges to existing McEliece, HQC, UOV, and MAYO modules; \
    primary source PDFs were not inspected locally, so internal theorem/section locators are \
    marked unverified."
  scope := "Unified finite-field post-quantum security games (Syndrome Decoding, Rank Syndrome \
    Decoding, Multivariate Quadratic, and MinRank), exact negative attack witnesses, non-vacuity \
    bounds, and structural cross-scheme bridges. (1) Adversary class: concrete game theorems \
    quantify over explicit deterministic/probabilistic solvers and distinguishers in ProbComp \
    without imposing a fixed Turing-machine complexity bound; asymptotic hardness predicates \
    parameterized by abstract adversary classes are defined separately in the four problem modules \
    and are not assumed by any registered theorem here. (2) Randomness: exact finite uniform \
    distributions via PMF.uniformOfFintype and PMF.uniformOfFinset (with probabilities in ℝ via \
    Pr[e] and advantages/success probabilities in ℝ≥0 via Game.advantage and \
    Game.succProbability). (3) Objects proved: faithful metric-preserving n × n diagonal \
    embeddings connecting SD to RSD, masked Niederreiter/McEliece parity checks and decoders, \
    systematic HQC circulant syndromes [I_n | circulant h] over ZMod 2, UOV ideal/block public \
    maps and MAYO whipped maps to MQ oil-vanishing distinguishers, and characteristic-independent \
    stacked c-block (c * m) × n rectangular polar-evaluation matrices from oil-vanishing MQ maps \
    (and UOV/MAYO specializations) to non-degenerate bounded-rank inhomogeneous MinRank \
    solutions, alongside exact attack witnesses (succProbability = 1 or advantage ≥ 1/2) and \
    non-vacuity witnesses (< 1). \
    (4) Quantifiers and parameters: universally quantified over arbitrary finite fields F (and \
    ZMod 2 for McEliece/HQC/GF(2)-linearized MQ) and all valid dimension/weight/rank parameters \
    satisfying the stated guards. (5) Assumptions: unconditional (zero computational hardness \
    premises in all registered theorems and corollaries). (6) Deviations and boundaries: \
    worst-case NP-completeness reductions from Berlekamp–McEliece–van Tilborg, Gaborit–Zémor, \
    Patarin, and Buss–Frandsen–Shallit, as well as scheme-level IND-CPA/EUF-CMA reductions, are \
    outside this entry and remain separate."
