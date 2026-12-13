/-
Copyright (c) 2026 Bo Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Peng
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.ProgrammablePRF.SmallDomainParallel

/-!
# Figure 7 on Figure 2 from a one-way function (Corollary 5.4, PRF and privacy claims)
-/

register_result "small-domain-parallel-pprf" where
  title := "From a one-way function, Figure 7 on Figure 2 is a PRF with general functional \
    programming privacy"
  topic := "cryptography"
  sources := [
    { paper := GhoshalZhouShiPeng2025, theorem := "Corollary 5.4 (the PRF and privacy claims)",
      locator := "ePrint 2025/300, PDF of 20 February 2025 (46 pp.), Section 5.2, printed p. 14 \
        (PDF p. 17); the proof of \"Theorem 5.4\" in Appendix B.2, printed p. 32 (PDF p. 35); \
        the choice m = n/δ² in Section 5.1, printed p. 13 (PDF p. 16); Definitions 4.1 and 4.2, \
        printed pp. 11-12 (PDF pp. 14-15)" }
  ]
  theorems := [Cslib.Crypto.OneWay.exists_smallDomainParallel]
  corollaries := [Cslib.Crypto.PseudorandomGenerator.smallDomainParallel_secure,
    Cslib.Crypto.PseudorandomGenerator.smallDomainParallel_generalFunctionalProgPrivate]
  review := .recorded
  scope := "The PRF is Figure 7 (ℓout = outLen(λ) copies XORed with a uniform pad) on Figure 2 \
    on GGM with n = 2^binBits(λ) bins and m = 2^ballBits(λ) balls, as the paper's text before the \
    corollary says (\"Using Theorem 5.2 as the underlying PPPRF\", the paper's Corollary 5.2, \
    proved under that name in Appendix B.1); Figure 2 is as formalized in the entry \
    small-domain-pprf, whose deviations apply: both of its PRFs are GGM trees of one generator on \
    inputs padded with zeros to λ bits, so the tree has depth max(λ, log m); a ball's bin is read \
    from the first log n bits of its λ-bit leaf; and programming draws the ball of a bin with a \
    capped rejection sampler of λ trials, which also outputs ⊥ when every trial fails. The one-way \
    function gives, through the library's construction, a pseudorandom generator stretching s-bit \
    seeds to 3s + 1 bits, from which GGM is built; one generator serves every choice of \
    parameters. Parameters: binBits, ballBits and outLen are computable in unary polynomial time, \
    m is bounded by a polynomial in λ (Theorem 5.1 and Corollary 5.2 bound it by a polynomial in \
    the domain size n, which implies this when n is polynomially bounded in λ, but not \
    conversely), and max(ℓout², 1)·n·λ ≤ m for all large λ, in place of the paper's \
    m = n/δ² (Section 5.1) with δ = δ̃/ℓout, that is m = ℓout²·n/δ̃² for the paper's error δ̃ = \
    ℓout·√(n/m); this implies the m = ω(n log λ) of Theorem 5.1 (proved) and bounds the error \
    ℓout·√(n/m)/2, half the paper's, by 1/(2√λ), which the theorem states, so the error tends to \
    zero. Conclusions: strict PPT, key sizes, pseudorandomness (the paper's \"a PRF\"), \
    programming correctness, a strict-PPT simulator whose output consists, by definition, of \
    uniform components (per copy a uniform ball padded with zeros to λ bits, λ uniform λ-bit \
    co-path seeds, a uniform padding key and a uniform offset, plus a uniform ℓout-bit pad) inside \
    the encoding's framing, which the ideal experiment hands over as some key, and, for every δ′ \
    and every family F of PPT functions that is δ′-random-to-random in the sense of Definition \
    4.1, privacy with that simulator: the advantage of every uniform strict-PPT adversary is at \
    most ℓout·√(n/m)/2 + δ′(λ) plus a negligible function chosen after the adversary. Definition \
    4.1 is read member by member against the library's non-uniform distinguishers \
    (FunctionFamily.NonuniformRandomToRandom: for every sequence of members with polynomially \
    bounded indices, uniform strict-PPT tests with polynomially bounded advice), and the bridge \
    FunctionFamily.NonuniformRandomToRandom.randomToRandom derives the chosen-member form that the \
    proof of Theorem 5.3 uses; one strict-PPT machine evaluates every member of F from its index; \
    F need not preserve length, which Definition 4.2 assumes. Other deviations: the one-way \
    function and the generator are secure against uniform strict-PPT adversaries, and the \
    pseudorandomness and privacy concluded hold against such adversaries, where the paper's \
    adversaries are non-uniform; outLen is computable in unary polynomial time, where the paper \
    asks only that ℓout be polynomially bounded; the setting deviations of ProgrammablePRF.Basic \
    apply (deterministic evaluation, lengths fixed before the simulator, members named by their \
    index, and a programming point outside the domain makes both privacy experiments output \
    false); programming outputs ⊥ when the programming of some copy does. The registered claims \
    are the corollary's PRF and privacy claims. Of its performance bounds, the one on normal keys \
    holds: a master key has at most ℓout·(16λ + 4 log n + 11) + 1 encoded bits, the paper's \
    O(ℓout·λ) when ℓout ≥ 1. The other two are not proved and stay open in #12289: a programmed \
    key has at most ℓout·((16λ + 24)·max(λ, log m) + 8λ + 4 log n + 19) + 1 encoded bits, which \
    is O(ℓout·λ²) instead of the paper's O(λ·ℓout·log n), and strict PPT is proved in place of \
    the running time O(n·log n·ℓout³/δ̃²)·T_PRG(λ). The corollaries are the same statement for \
    every secure length-doubling generator, and privacy in the library's \
    GeneralFunctionalProgPrivate (Definition 4.2 over the length-preserving families that are \
    random-to-random in the chosen-member sense, which by the bridge include those of Definition \
    4.1, with a simulator that may depend on the family) under Theorem 5.1's m = ω(n log λ), with \
    m bounded by a polynomial in λ as above, where the error need not be below one."
