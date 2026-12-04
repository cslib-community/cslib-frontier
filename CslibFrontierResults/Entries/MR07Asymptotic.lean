/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.SIS.MR07Asymptotic

/-!
# Micciancio–Regev worst-case `SIVP` to average-case `ℓ₂`-SIS and Ajtai collision resistance
-/

register_result "micciancio-regev-sivp-sis-ajtai" where
  title := "Micciancio–Regev worst-case SIVP to average-case ℓ₂-SIS and Ajtai collision resistance"
  topic := "cryptography"
  sources := [
    { paper := MicciancioRegev2007, theorem := "Theorem 5.16 (SIVP branch)",
      locator := "December 27, 2005 copy (Gaussian.pdf), §5.3, printed p. 25 (with Lemma 3.3, \
        pp. 11–12; Definitions 5.1 and 5.3, p. 17; Theorem 5.9, pp. 22–24; Lemma 5.10, p. 24; \
        and Corollary 5.13, pp. 24–25)" },
    { paper := GoldreichGoldwasserHalevi1996, theorem := "Theorem 2",
      locator := "ECCC TR96-042, Section 3, pp. 4–5" }
  ]
  theorems := [
    Cslib.Crypto.SIS.MR07.mr07GIVPReduction_solves_sivp_frequently,
    Cslib.Crypto.SIS.MR07.SISEll2_of_worstCaseSIVPHard,
    Cslib.Crypto.SIS.MR07.collisionResistantForOn_ajtaiWordHash_of_worstCaseSIVPHard,
    Cslib.Crypto.SIS.MR07.collisionResistantForOn_ajtaiWordHash_mr07AjtaiParams
  ]
  scope := "Asymptotic worst-case-to-average-case reduction from SIVP_γ to ℓ₂-SIS and collision \
    resistance of Ajtai's hash family. (1) Adversary class: uniform classical strict PPT Turing \
    machines (SISParams.Solver.IsPPT, CollisionFinderFor via IsPPTOn, and worst-case lattice \
    solvers via IsPPTOn GIVPInput.enc IntTable.enc). (2) Randomness: exact uniform matrix draw \
    ProbComp.uniform / ajtaiSetup in SIS and collision games, with finite-precision strict-PPT \
    samplers inside mr07GIVPReduction. (3) Object proved secure: average-case SISEll2 P and \
    CollisionResistantForOn for ajtaiWordHash P on m-bit words, instantiated concretely on the \
    polytime compressing family mr07AjtaiParams (q^n < 2^m, pigeonhole collisions witnessed in \
    CslibFrontierTests.Crypto.SISMR07Asymptotic). (4) Quantifiers and parameters: for any \
    MR07ParamPolyTime family eventually meeting 1 ≤ n, m, β and 64 n² m β² ≤ q², any \
    γ κ = ω(√(log(κ + 2)) · β · √n) suffices; for mr07AjtaiParams this specializes to \
    Theorem 5.16's exact γ(n) = ω(n log n). (5) Assumption: WorstCaseSIVPHard P.n γ (non-vacuity \
    checked in dimension 1 via the identity solver). (6) Accepted deviations: only the SIVP_γ \
    branch of Theorem 5.16 is formalized (not GDD_γ or GapCRP_γ); the intermediate GIVP step \
    uses the inverse-polynomial accuracy mr07Eps rather than an arbitrary negligible ε(n); \
    P.β κ : ℕ is an integer bound; WorstCaseSIVPHard states infinitely-often hardness on \
    full-rank integer bases B ∈ ℤ^{n×n} (not arbitrary rational bases) with BPP threshold 2/3 \
    and unary security parameter κ in GIVPInput.enc (granting time poly(κ, |B|), matching \
    poly(|B|) when n(κ) grows polynomially in κ); and CollisionResistantForOn treats ajtaiSetup \
    as a distribution without certifying PPT key sampling or polytime evaluation of ajtaiWordHash."
