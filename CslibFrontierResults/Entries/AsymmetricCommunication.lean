/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Communication.Asymmetric

/-!
# Asymmetric communication complexity, Richness Lemma, Round Elimination, and Predecessor bounds
-/

register_result "mnsw-richness-lemma" where
  title := "Richness Lemma for deterministic and one-sided public-coin asymmetric communication"
  topic := "communication complexity"
  sources := [
    { paper := MiltersenNisanSafraWigderson1998, theorem := "Lemma 5",
      locator := "BRICS RS-94-41, Section 3.1, p. 6; Appendix, p. 14" }
  ]
  theorems := [
    Cslib.Communication.Protocol.richness_lemma,
    Cslib.Communication.PublicCoin.oneSided_richness_lemma
  ]
  corollaries := [
    Cslib.Communication.indexFun_asym_lower_bound,
    Cslib.Communication.indexFun_staticCellProbe_lower_bound,
    Cslib.Communication.asymDisj_asym_lower_bound,
    Cslib.Communication.asymDisj_staticCellProbe_lower_bound,
    Cslib.Communication.partialMatch_asym_lower_bound_of_disj,
    Cslib.Communication.partialMatch_asym_lower_bound_of_index,
    Cslib.Communication.partialMatch_staticCellProbe_lower_bound_of_disj,
    Cslib.Communication.partialMatch_staticCellProbe_lower_bound_of_index
  ]
  review := .agentReviewed
  reviewNote := "Independent agent source check by up-srccheck-batch-c against BRICS RS-94-41 \
    (SHA-256 f9fddf00) and arXiv:cs/0309033v1 (SHA-256 15d223a9); not human review."
  scope := "Finite input types [Fintype X] [Fintype Y] and Boolean functions f : X → Y → Bool \
    that are (u, v)-rich (IsRich f u v: at least v columns each have at least u true-entries). \
    Protocol.richness_lemma (1 ≤ u, 1 ≤ v) proves the deterministic step from the Appendix of \
    Lemma 5 (p. 14), producing a monochromatic 1-rectangle A × B with \
    u ≤ 2 ^ p.aliceBits * A.card and v ≤ 2 ^ (p.aliceBits + p.bobBits) * B.card. \
    PublicCoin.oneSided_richness_lemma (4 ≤ u, 4 ≤ v) covers public-coin protocols with zero \
    false-positive error and one-sided false-negative error ≤ 1 / 2, yielding \
    u ≤ 8 * 2 ^ a * A.card and v ≤ 8 * 2 ^ (a + b) * B.card (factor 8 = 2 ^ 3 for error 1 / 2, \
    versus 4 = 2 ^ 2 for error 1 / 3 in BRICS RS-94-41 Lemma 5). Corollaries apply the \
    deterministic Richness Lemma to Index, Asymmetric Set Disjointness (Bob holding an arbitrary \
    BitString n rather than a fixed-size l-subset as in Theorem 9), and Partial Match \
    (disjointness and index regimes), together with deterministic StaticCellProbe transfers via \
    StaticCellProbe.toProtocol (BRICS RS-94-41, Section 2, Lemma 1). Two-sided-error richness \
    bounds and the Span problem (Theorem 10) are not formalized here."

register_result "distributional-round-elimination" where
  title := "Information-theoretic distributional Round Elimination Lemma"
  topic := "communication complexity"
  sources := [
    { paper := SenVenkatesh2008, theorem := "Lemma 4",
      locator := "arXiv:cs/0309033v1, Sec. 4.1, pp. 17–19" },
    { paper := MiltersenNisanSafraWigderson1998, theorem := "Lemma 11",
      locator := "BRICS RS-94-41, Section 4.1, p. 9; Appendix, pp. 14–16" }
  ]
  theorems := [
    Cslib.Communication.dist_round_elim_alice_prefix,
    Cslib.Communication.dist_round_elim_bob
  ]
  corollaries := [
    Cslib.Communication.det_round_elim_alice_prefix,
    Cslib.Communication.det_round_elim_bob
  ]
  review := .agentReviewed
  reviewNote := "Independent agent source check by up-srccheck-batch-c against BRICS RS-94-41 \
    (SHA-256 f9fddf00) and arXiv:cs/0309033v1 (SHA-256 15d223a9); not human review."
  scope := "Alternating (t + 1)-round deterministic [a, b]-bit protocols \
    AsymProto X Y Z a b (t + 1) turn over finite [Fintype X] [Fintype Y] and [DecidableEq Z]. \
    Eliminating Alice's first a-bit message on aliceElimPrefix k f under aliceElimDist k hk ν \
    (0 < k) produces a deterministic t-round Bob-first protocol for f with distributional error \
    under ν at most ε + √(a * Real.log 2 / (2 * k)) (and symmetrically √(b * Real.log 2 / (2 * k)) \
    for dist_round_elim_bob on bobElim k f under bobElimDist k hk ν). This formalizes the exact \
    information-theoretic distributional step of Sen–Venkatesh Lemma 4 \
    ((1 / 2) * √(2 * l₁ * ln 2 / n) = √(l₁ * ln 2 / (2 * n))), strengthening the combinatorial \
    round elimination lemma of Miltersen–Nisan–Safra–Wigderson (BRICS RS-94-41, Lemma 11) without \
    constant-factor blowup in message lengths. Stated in distributional form rather than applying \
    the hard direction of Yao's minimax theorem to output a public-coin protocol; downstream lower \
    bounds apply Yao's averaging principle (PublicCoinAsym.Solves.exists_distError_le) directly. \
    Corollaries give exact zero-error deterministic round elimination for 2 ^ a ≤ k / 2 ^ b ≤ k. \
    Quantum round elimination (Sen–Venkatesh Lemma 5) is not included."

register_result "colored-predecessor-round-elimination-lower-bound" where
  title := "Round-elimination lower bounds for colored predecessor in asymmetric communication and \
    static cell-probe models"
  topic := "communication complexity"
  sources := [
    { paper := SenVenkatesh2008, theorem := "Theorem 1",
      locator := "arXiv:cs/0309033v1, Sec. 5, pp. 20–21" },
    { paper := MiltersenNisanSafraWigderson1998, theorem := "Theorem 13",
      locator := "BRICS RS-94-41, Section 4.2, p. 10" }
  ]
  theorems := [
    Cslib.Communication.colorPred_publicCoin_lower_bound,
    Cslib.Communication.colorPred_staticCellProbe_lower_bound
  ]
  corollaries := [
    Cslib.Communication.colorPred_det_lower_bound
  ]
  review := .agentReviewed
  reviewNote := "Independent agent source check by up-srccheck-batch-c against BRICS RS-94-41 \
    (SHA-256 f9fddf00) and arXiv:cs/0309033v1 (SHA-256 15d223a9); not human review."
  scope := "Exact non-asymptotic trade-offs for colorPred m n on m-bit keys Fin (2 ^ m) and \
    tables S : Fin n → Fin (2 ^ m) × Bool (returning whether the largest key ≤ x has color true, \
    or false if none exists). For 1 ≤ r, 1 ≤ a, 1 ≤ b, every 2 * r-round public-coin [a, b]-bit \
    Alice-first protocol solving colorPred m n with worst-case error ≤ 1 / 6 satisfies \
    m < (2 * Nat.clog 2 kB + 1) * kA ^ r ∨ n < 2 * kB ^ r with kA = 72 * a * r ^ 2 and \
    kB = 72 * b * r ^ 2, following the alternating Alice-prefix / Bob-bucket round-elimination \
    recurrence of Sen–Venkatesh Section 5, Theorem 1 (and the two-sided elimination framework of \
    Miltersen–Nisan–Safra–Wigderson Section 4.2, Theorem 13). \
    colorPred_staticCellProbe_lower_bound transfers the trade-off to deterministic r-probe \
    StaticCellProbe data structures (1 ≤ S, 1 ≤ w) with a = max (Nat.clog 2 S) 1 and r + 1 in \
    place of r. Randomized and quantum cell-probe query schemes, asymptotic Ω(log log U / \
    log log log U) / Ω(√(log n / log log n)) corollaries, and reductions from standard predecessor \
    or rank parity are not separately formalized here."
