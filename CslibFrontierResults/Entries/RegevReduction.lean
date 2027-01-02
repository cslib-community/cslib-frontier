/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.LWE.VerifyAndAmplify
import CslibFrontier.Crypto.Computational.LWE.WidthSweep
import CslibFrontier.Crypto.Computational.Lattice.Regev2009Headlines
import CslibFrontier.Crypto.Computational.Lattice.RegevDecisionLWE
import CslibFrontier.Crypto.Computational.Lattice.RegevQuantumDecisionLWE
import CslibFrontier.Crypto.Computational.Lattice.RegevQuantumOracleReduction
import CslibFrontier.Crypto.Computational.Lattice.RegevQuantumOracleSweep
import CslibFrontier.Crypto.Computational.Lattice.RegevSingleWidth
import CslibFrontier.Crypto.Computational.Lattice.RegevTorusSampler

/-!
# Collected results: Regev (2009) worst-case to average-case quantum LWE reductions

Registers the verified `[Regev2009]` endpoints (May 2, 2009 author PDF,
`https://cims.nyu.edu/~regev/papers/qcrypto.pdf`, SHA-256
`15cfcb652725246f647a07bf9e993e723daa9207270fb688d342afbf51a0a656`): LWE verification and search
amplification (Lemma 3.6), unknown-width noise sweep (Lemma 3.7), discrete-to-continuous
discretization (Lemma 4.3), and the rank-indexed and general-schedule post-quantum worst-case
`DGS`, `SIVP`, and `GapSVP` to average-case search and decision LWE reductions (Theorem 1.1,
Theorem 3.1, Section 3.3, Lemma 4.4, and Section 5 p. 34 Decision-LWE-to-lattice chain; excludes
the §5 PKE scheme / Lemma 5.4).
-/

register_result "regev-2009-lwe-verification-and-amplification" where
  title := "Regev Lemma 3.6 LWE candidate verification and 1/poly-to-overwhelming search-LWE \
    amplification"
  topic := "cryptography"
  sources := [
    { paper := Regev2009,
      theorem := "Lemma 3.6 (verifying LWE)",
      locator := "May 2, 2009 author PDF, §3.2.1 Lemma 3.6 pp. 20-21 (with §2 pp. 13 and 15 for \
        finite-precision / LWE_{p,φ} definitions and §4 Lemma 4.3 p. 31 for the discretized \
        variant; printed = PDF pp.)" }
  ]
  theorems := [
    Cslib.Crypto.isPPTOn_verifyTorusLWE,
    Cslib.Crypto.verifyTorusLWE_soundness,
    Cslib.Crypto.verifyTorusLWE_completeness
  ]
  corollaries := [
    Cslib.Crypto.isPPTOn_amplifyTorusLWESolver,
    Cslib.Crypto.succProb_amplifyTorusLWESolver_exp_ge,
    Cslib.Crypto.succProb_amplifyTorusLWESolver_discretize_exp_ge
  ]
  review := .recorded
  reviewNote := "AI-authored and self-checked against Regev2009 (May 2, 2009 author PDF, \
    https://cims.nyu.edu/~regev/papers/qcrypto.pdf, 37 pp., SHA-256 \
    15cfcb652725246f647a07bf9e993e723daa9207270fb688d342afbf51a0a656, §2 pp. 13 and 15, Lemma \
    3.6 pp. 20-21, Lemma 4.1 p. 30, and Lemma 4.3 p. 31); awaiting independent non-author 6-point \
    primary-source check (not human review)."
  scope := "Finite-parameter classical strict-PPT Lemma 3.6 LWE verification (theorems) and \
    library-constructed search-LWE amplification (corollaries) on fine-grid torus samples \
    (Fin n → ZMod q) × ZMod (q * 2 ^ g). (1) Machine class: deterministic polynomial-time \
    fixed-point cosine scorer torusSampleCos / verifyTorusLWECheck (using piApprox and fixedCos \
    at threshold 1 / 50 = 0.02) and unconditional strict-PPT verifyTorusLWE (theorems) and \
    amplifyTorusLWESolver (corollaries, IsPPTOn). (2) Randomness: exact product law PMF.pi of \
    torusGridLWESample (or discreteLWESample with roundedGaussian via §4 Lemma 4.3 p. 31 in the \
    discretized corollary) and uniform secret rerandomization via rerandomizeTorusLWESolver. \
    (3) Object proved sound/complete: the same certified ProbComp program verifyTorusLWE \
    satisfies soundness ≤ exp(-m / 20000) for all q ≥ 2, all g, all noise laws χ, and prec ≥ 9, \
    and completeness ≥ 1 - exp(-m / 20000) for all β ^ 2 ≤ 1, 512 ≤ q * 2 ^ g, and prec ≥ 10; \
    the three library-constructed amplification corollaries (isPPTOn_amplifyTorusLWESolver, \
    succProb_amplifyTorusLWESolver_exp_ge, succProb_amplifyTorusLWESolver_discretize_exp_ge) \
    bridge 1 / p-success uniform-secret solvers to §2 p. 15's all-secret overwhelming-success \
    (≥ 1 - (1 / 2) ^ t) definition using Lemma 3.6 verification plus secret rerandomization \
    (adapted from §4 Lemma 4.1 p. 30, and composing §4 Lemma 4.3 p. 31 for the discretized \
    variant). (4) Quantifiers and parameters: arbitrary integer modulus q ≥ 2 (binary encNat), \
    arbitrary β ^ 2 ≤ 1 (slightly generalizing α < 1 to α ≤ 1 since exp(-π) > 1 / 24 > 0.04). \
    (5) Assumptions: none beyond solver success probability. (6) Accepted deviations: operates on \
    discrete fine-grid ZMod (q * 2 ^ g) samples (following Regev §2 p. 13 finite-precision reals) \
    rather than exact real numbers on the torus; amplification is a library-constructed corollary \
    rather than a standalone named theorem in [Regev2009]."

register_result "regev-2009-unknown-width-sweep" where
  title := "Regev Lemma 3.7 unknown-width search-LWE sweep on fine-grid torus samples"
  topic := "cryptography"
  sources := [
    { paper := Regev2009,
      theorem := "Lemma 3.7 (handling Ψ_β for unknown β ≤ α)",
      locator := "May 2, 2009 author PDF, §3.2.1 Lemma 3.7, p. 21 (with Claim 2.2 p. 14, and §4 \
        Lemma 4.3 p. 31 for the discretized corollary; printed = PDF pp.)" }
  ]
  theorems := [
    Cslib.Crypto.isPPTOn_sweepWidthTorusLWESolver,
    Cslib.Crypto.succProb_sweepWidthTorusLWESolver_exp_ge
  ]
  corollaries := [
    Cslib.Crypto.succProb_sweepWidthTorusLWESolver_discretize_exp_ge,
    Cslib.Crypto.exists_sweptQuantumLWESolverCircuit,
    Cslib.Crypto.succProb_sweptQuantumLWESolver_of_seven_eighths
  ]
  review := .recorded
  reviewNote := "AI-authored and self-checked against Regev2009 (May 2, 2009 author PDF, \
    https://cims.nyu.edu/~regev/papers/qcrypto.pdf, 37 pp., SHA-256 \
    15cfcb652725246f647a07bf9e993e723daa9207270fb688d342afbf51a0a656, Claim 2.2 p. 14, Lemma 3.7 \
    p. 21, and Lemma 4.3 p. 31); awaiting independent non-author 6-point primary-source check \
    (not human review)."
  scope := "Concrete unknown-width [0, √alphaSq] search-LWE sweep turning a single-width \
    (1 / p)-success uniform-secret solver at width √alphaSq into an all-secret 1 - (1 / 2) ^ t \
    solver for every unknown width 0 ≤ β ≤ √alphaSq. (1) Machine class: classical strict-PPT \
    sweepWidthTorusLWESolver (IsPPTOn) for classical solvers, lifted in corollaries to fixed-width \
    deferred-measurement QuantumLWESolverCircuit circuits for quantum solvers. (2) Randomness: \
    independent fine-grid torus LWE samples and certified strict-PPT fine-grid Gaussian noise \
    addition sampleTorusGridNoise (short-circuiting j = 0 without calling sampleZ at sSq = 0), \
    reusing trial blocks across grid points with fresh independent Lemma 3.6 verification samples. \
    (3) Object proved correct: the certified solver itself satisfies the concrete 1 - (1 / 2) ^ t \
    all-secret bound. (4) Quantifiers and parameters: arbitrary integer modulus q ≥ 2 (binary \
    encNat), rational 0 < alphaSq ≤ 1, grid depth g ≥ sweepGridDepth m p alphaSq, prec ≥ 10, \
    sweeping j = 0..4 * (m + 1) * (p + 1) across [0, alphaSq]. (5) Assumptions: single-width \
    (1 / p)-success base solver on torusGridGaussian, or on roundedGaussian via §4 Lemma 4.3 \
    p. 31 in the discretized corollary succProb_sweepWidthTorusLWESolver_discretize_exp_ge. \
    (6) Accepted deviations: discrete fine-grid ZMod (q * 2 ^ g) representation instead of \
    unrounded real torus samples, rational alphaSq ≤ 1, and DistanceAndSubspace Gaussian TV bound \
    in place of Claim 2.2."

register_result "regev-2009-discrete-to-continuous-lwe" where
  title := "Regev Lemma 4.3 discrete-to-continuous search-LWE discretization adapter"
  topic := "cryptography"
  sources := [
    { paper := Regev2009,
      theorem := "Lemma 4.3 (reducing LWE_{p,φ} to discretized LWE_{p,φ̄})",
      locator := "May 2, 2009 author PDF, §4 Lemma 4.3, p. 31 (with Eq. (8), p. 15; printed = PDF \
        pp.)" }
  ]
  theorems := [
    Cslib.Crypto.isPPTOn_discretizeTorusSolver,
    Cslib.Crypto.succProb_discretizeTorusSolver_ge,
    Cslib.Crypto.succProb_discretizeTorusSolver_uniform_ge,
    Cslib.Crypto.succProb_discretizeTorusSolver_zero_eq
  ]
  corollaries := [
    Cslib.Crypto.exists_discretizedQuantumLWESolverCircuit
  ]
  review := .recorded
  reviewNote := "AI-authored and self-checked against Regev2009 (May 2, 2009 author PDF, \
    https://cims.nyu.edu/~regev/papers/qcrypto.pdf, 37 pp., SHA-256 \
    15cfcb652725246f647a07bf9e993e723daa9207270fb688d342afbf51a0a656, Eq. (8) p. 15 and Lemma \
    4.3 p. 31); awaiting independent non-author 6-point primary-source check (not human review)."
  scope := "Reduces fine-grid torus search-LWE on ZMod (q * 2 ^ g) to discretized rounded-Gaussian \
    search-LWE on ZMod q via the g = 0-safe rounding map ((2 * b + 2 ^ g) / 2 ^ (g + 1)) % q. \
    (1) Machine class: unconditional strict-PPT adapter discretizeTorusSolver (IsPPTOn) for \
    classical solvers and UniformCircuitFamily wrapper exists_discretizedQuantumLWESolverCircuit \
    for quantum solvers. (2) Randomness: deterministic coordinate rounding applied to exact \
    PMF.pi samples of torusGridLWESample. (3) Object proved correct: discretizeTorusSolver loses \
    at most m * (1 / 2 ^ g + 3 / ((q * 2 ^ g) * α)) in both fixed-secret and uniform-secret \
    recovery probability, with exact equality at g = 0. (4) Quantifiers and parameters: arbitrary \
    NeZero q, arbitrary g : ℕ, arbitrary α > 0. (5) Assumptions: none beyond base solver success \
    probability. (6) Accepted deviations: specializes Lemma 4.3's arbitrary torus density φ to \
    fine-grid torusGridGaussian q g α converging to roundedGaussian q α (Eq. (8))."

register_result "regev-2009-worst-case-to-average-case-lwe" where
  title := "Regev (2009) post-quantum worst-case DGS, SIVP, and GapSVP to average-case search \
    and decision LWE reductions"
  topic := "cryptography"
  sources := [
    { paper := Regev2009,
      theorem := "Theorem 1.1, Theorem 3.1, Section 3.3, Lemma 4.4, and Section 5 (p. 34, \
        Decision-LWE-to-lattice chain; excludes the §5 PKE scheme / Lemma 5.4)",
      locator := "May 2, 2009 author PDF, Theorem 1.1 p. 2, §2 pp. 13-17, Theorem 3.1 p. 18, §3.3 \
        pp. 28-30, Lemma 4.4 p. 31, and §5 p. 34 (printed = PDF pp.)" }
  ]
  theorems := [
    Cslib.Crypto.exists_hybridQPT_dgs_of_quantumTorusLWE_rank,
    Cslib.Crypto.exists_hybridQPT_sivp_of_quantumTorusLWE_rank,
    Cslib.Crypto.exists_hybridQPT_gapSVP_of_quantumTorusLWE_rank,
    Cslib.Crypto.exists_hybridQPT_dgs_of_quantumAvgSearchLWE_rank,
    Cslib.Crypto.exists_hybridQPT_sivp_of_quantumAvgSearchLWE_rank,
    Cslib.Crypto.exists_hybridQPT_gapSVP_of_quantumAvgSearchLWE_rank,
    Cslib.Crypto.exists_hybridQPT_dgs_of_quantumPrimeDecisionLWE_rank,
    Cslib.Crypto.exists_hybridQPT_sivp_of_quantumPrimeDecisionLWE_rank,
    Cslib.Crypto.exists_hybridQPT_gapSVP_of_quantumPrimeDecisionLWE_rank,
    Cslib.Crypto.exists_hybridQPT_sivp_of_goodFraction_quantumPrimeDecisionLWE_rank,
    Cslib.Crypto.quantumPrimeDecisionLWE_of_worstCaseQuantumSIVPHard_rank,
    Cslib.Crypto.quantumPrimeDecisionLWE_of_gapSVP_worstCaseQuantumHard_rank
  ]
  corollaries := [
    Cslib.Crypto.exists_hybridQPT_dgs_of_singleWidth_channelTorusLWE,
    Cslib.Crypto.exists_hybridQPT_sivp_of_singleWidth_channelAvgSearchLWE,
    Cslib.Crypto.exists_hybridQPT_gapSVP_of_singleWidth_channelAvgSearchLWE,
    Cslib.Crypto.exists_hybridQPT_dgs_of_singleWidth_torusLWE,
    Cslib.Crypto.exists_hybridQPT_sivp_of_singleWidth_avgSearchLWE,
    Cslib.Crypto.exists_hybridQPT_gapSVP_of_singleWidth_avgSearchLWE,
    Cslib.Crypto.exists_hybridQPT_dgs_of_quantumPrimeDecisionLWE_advantage,
    Cslib.Crypto.exists_hybridQPT_sivp_of_quantumPrimeDecisionLWE_advantage,
    Cslib.Crypto.exists_hybridQPT_gapSVP_of_quantumPrimeDecisionLWE_advantage,
    Cslib.Crypto.quantumPrimeDecisionLWE_of_worstCaseQuantumSIVPHard,
    Cslib.Crypto.quantumPrimeDecisionLWE_of_gapSVP_worstCaseQuantumHard,
    Cslib.Crypto.primeDecisionLWE_of_worstCaseQuantumSIVPHard,
    Cslib.Crypto.primeDecisionLWE_of_gapSVP_worstCaseQuantumHard
  ]
  review := .recorded
  reviewNote := "AI-authored and self-checked against Regev2009 (May 2, 2009 author PDF, \
    https://cims.nyu.edu/~regev/papers/qcrypto.pdf, 37 pp., SHA-256 \
    15cfcb652725246f647a07bf9e993e723daa9207270fb688d342afbf51a0a656, Theorem 1.1 p. 2, §2 pp. \
    13-17, Theorem 3.1 p. 18, §3.3 pp. 28-30, Lemma 4.4 p. 31, and §5 p. 34; paywalled J. ACM \
    34:1-34:40 pagination not accessed); awaiting independent non-author 6-point primary-source \
    check (not human review)."
  scope := "Rank-indexed (n = id, with general super-logarithmic rank n = ω(log κ) corollaries) \
    post-quantum worst-case to average-case reductions from DGS, SIVP, and GapSVP to single-width \
    search-LWE (fine-grid torus Ψ_α and discretized roundedGaussian Ψ̄_α) and prime-modulus \
    Decision-LWE. (1) Adversary and reduction classes: worst-case solvers are certified uniform \
    hybrid quantum-classical algorithms IsHybridQPTOn (strict oracle-PPT multi-tape TM querying a \
    stateless fresh-register GateCode = {H, NOT, CNOT, Toffoli} measurement oracle, rather than \
    single-circuit BQP); search-LWE oracles are fixed-width UniformCircuitFamily (or deferred \
    UniformChannelCircuitFamily / embedded classical IsPPTOn) solvers; Decision-LWE distinguishers \
    are UniformOracleCircuitFamily (covering unitary, mid-circuit channel, and classical \
    strict-PPT distinguishers without quantum advice or QROM). (2) Randomness: exact PMF laws for \
    LWE games and certified finite-precision strict-PPT / GateCode samplers inside all reductions. \
    (3) Objects proved secure/correct: constructive IsHybridQPTOn DGS samplers within \
    1 / (invErr n + 1) half-L¹ distance, constructive SIVP solvers achieving O(n √(log n) / α) \
    (fixed constant C > 0 per fixed adversary), constructive GapSVP solvers at fixed constant \
    16 * n / α, and contrapositive PrimeLWE.QuantumPrimeDecisionLWE (implying classical \
    PrimeLWE.PrimeDecisionLWE). (4) Quantifiers and parameters: arbitrary binary polynomial-time \
    integer moduli q for search-LWE headlines (Theorems 1.1 and 3.1) and unary polynomial-time \
    prime moduli q ≤ poly(n) for Decision-LWE (Lemma 4.4), rational binary-polytime alphaSq ≤ 1 \
    with 2 * √n ≤ √(alphaSq n) * q n, single width α = √(alphaSq n) and 1 / poly success; \
    contrapositive SIVP hardness uses ω(n √(log n) / α) (matching Lemma 2.12 and MR07Asymptotic) \
    and GapSVP hardness uses 16 * n ≤ √(alphaSq n) * γ n. (5) Assumptions: \
    WorstCaseQuantumSIVPHard and GapSVP.WorstCaseQuantumHard (infinitely-often 2 / 3-success \
    hybrid-QPT hardness on full-rank integer bases, falsification-witnessed in \
    CslibFrontierTests.Crypto.QuantumLatticeHardness). (6) Accepted deviations: IsHybridQPTOn vs. \
    single-circuit BQP; fixed-width quantum-circuit LWE oracles rather than arbitrary stateful \
    hybrid-QPT oracles; fine-grid torusGridGaussian (depth g ≥ sweepGridDepth, matching Regev §2 \
    p. 13) vs. unrounded real Ψ_α; DGS threshold 2 * √n / α vs. √(2 * n) / α (factor √2); all \
    six registered DGS endpoints (exists_hybridQPT_dgs_of_quantumTorusLWE_rank, \
    exists_hybridQPT_dgs_of_quantumAvgSearchLWE_rank, \
    exists_hybridQPT_dgs_of_quantumPrimeDecisionLWE_rank, \
    exists_hybridQPT_dgs_of_singleWidth_channelTorusLWE, \
    exists_hybridQPT_dgs_of_singleWidth_torusLWE, \
    exists_hybridQPT_dgs_of_quantumPrimeDecisionLWE_advantage) also specialize Theorem 3.1's \
    arbitrary negligible ε(n) to ε(n) = 2 ^ (-n) (giving a strictly larger smoothing threshold \
    η_{2 ^ (-n)}(L) than η_{ε(n)}(L) for slower negligible ε(n) = n ^ (-ω(1)) by up to \
    Θ(√(n / ω(log n)))), while the SIVP headlines bypass this specialization internally (via \
    qsw_hdgs_lll with inverse-polynomial ε) to achieve full O(n √(log n) / α) / \
    ω(n √(log n) / α); arbitrary inverse-polynomial 1 / (invErr n + 1) half-L¹ DGS distance \
    (with sampler S depending on invErr) rather than a single algorithm with exponentially small \
    2 ^ (-Ω(n)) / negligible distance ([Regev2009] §2 p. 13, Lemma 3.2 p. 19, and Lemma 3.14 \
    p. 28); rational alphaSq ≤ 1; GapSVP routed through fine-grid primal BDD rather than Lemma \
    3.20 GapCVP'; full-rank integer bases B ∈ ℤ^{n × n} and positive rational squared thresholds \
    dSq and w."
