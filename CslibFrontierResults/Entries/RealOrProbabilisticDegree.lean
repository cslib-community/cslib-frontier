/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.ProbabilisticPoly.RealOr.LowerBound
import CslibFrontier.Computability.Circuit.Boolean.ProbabilisticPoly.RealOr.UpperBound
import CslibFrontier.Foundations.BooleanAnalysis.ManyScales

/-! # Collected results: the real probabilistic degree of OR is logarithmic -/

register_result "or-probabilistic-degree-real-lower-bound" where
  title := "Over the reals, OR_n needs probabilistic degree ℓ log₂(2n/ℓ) / 3300 at error 2^(-ℓ), \
    in particular log₂ n / 3300 at error 1/3"
  topic := "circuit complexity"
  sources := [
    { paper := AnthropicCryptoNotes2026OrProbabilisticDegree,
      theorem := "Theorem 1.2, with Definition 1.1 and Lemma 6.1",
      locator := "note 000209 at crypto-notes commit a9d52cd52, tex/intro.tex (Definition 1.1, \
        Theorem 1.2) and tex/or.tex (Section 6, Lemma 6.1); Lean statements LowerBound and \
        Logarithmic in lean/OrDegree/Statements.lean" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.ProbabilisticPoly.ProbPoly.le_degree_of_computesWithError_orBool,
    Cslib.Circuits.Boolean.ProbabilisticPoly.ProbPoly.logb_div_le_degree_of_computesWithError_orBool
  ]
  corollaries := [
    Cslib.Circuits.Boolean.ProbabilisticPoly.ProbPoly.exists_small_support,
    Cslib.Circuits.Boolean.ProbabilisticPoly.ProbPoly.ComputesWithError.exists_distErrorProb_le
  ]
  scope := "SOURCE: for every field of characteristic zero and 2^(-n) ≤ ε ≤ 1/3, the least \
    degree of an ε-error probabilistic polynomial for OR_n (a finitely supported random \
    polynomial, exactly right with probability at least 1 - ε on every input) is at least \
    ℓ log₂(2n/ℓ) / 3300 with ℓ = log₂(1/ε). LEAN: the field is ℝ; a probabilistic polynomial is a \
    ProbPoly ℝ (Fin n) over the basis {0, 1} with the pointwise error ComputesWithError, degree \
    is total degree on the support (DegreeLe), and the bound is stated for every such random \
    polynomial rather than for the least degree; the constant-error form is log₂ n / 3300 for \
    n ≥ 2. Lemma 6.1 (exists_small_support) gives P(0) = 1 as in the source. The pointwise to \
    distributional transfer exists_distErrorProb_le is the unconditioned averaging step. NOT \
    COVERED: fields of characteristic zero other than ℝ, and Corollary 1.3."

register_result "or-probabilistic-degree-classical-construction" where
  title := "OR_n has probabilistic degree 4 s t at error 2^(-t) when n < 2^s, and at most \
    16 log₂ n at error 1/3, over every commutative ring"
  topic := "circuit complexity"
  sources := [
    { paper := AnthropicCryptoNotes2026OrProbabilisticDegree,
      theorem := "Section 1, the construction of Beigel, Reingold and Spielman and of Tarui",
      locator := "note 000209 at crypto-notes commit a9d52cd52, tex/intro.tex (Section 1, the \
        paragraphs after Definition 1.1); Lean statement ClassicalConstruction in \
        lean/OrDegree/Statements.lean" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.ProbabilisticPoly.exists_probPoly_orBool_of_lt_two_pow,
    Cslib.Circuits.Boolean.ProbabilisticPoly.exists_probPoly_orBool_degreeLe_logb
  ]
  corollaries := [Cslib.Circuits.Boolean.ProbabilisticPoly.le_prob_isolates]
  scope := "SOURCE: the classical construction computes 1 - OR_n as a product of factors \
    1 - Σ_{i ∈ A} x_i over independent samples A at the rates 1/2, 1/4, …, 1/n, giving degree \
    O(log n) at constant error; the note's Lean proves degree at most 16 log₂ n at error 1/3 \
    over every field. LEAN: over every commutative ring, n < 2^s gives a ProbPoly of degree \
    s · 4t and error 2^(-t) (4t samples at each rate 1/(4 · 2^a), a < s), and n ≥ 2 gives degree \
    at most 16 log₂ n at error 1/3. NOT COVERED: the construction of Bhandari, Harsha, Molli and \
    Srinivasan of degree O(ℓ log(2n/ℓ)) at error 2^(-ℓ), the note's UpperBound."

register_result "support-growth-real-polynomials" where
  title := "Supports of real polynomials of degree k grow by at most exp(3 k η^(1/3)) when each \
    coordinate is freed with probability at most η"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := AnthropicCryptoNotes2026OrProbabilisticDegree,
      theorem := "Lemma 2.1 (growth of supports) and the chance of an escape; Lemmas 4.1–4.3",
      locator := "note 000209 at crypto-notes commit a9d52cd52, tex/idea.tex (Section 2.1, \
        Lemma 2.1) and tex/growth.tex (Section 4, Lemmas 4.1, 4.2, 4.3); Lean statements \
        GrowthOfSupports and EscapeIsUnlikely in lean/OrDegree/Statements.lean" }
  ]
  theorems := [
    Cslib.BitString.expect_density_cylinder_le,
    Cslib.BitString.escapeProb_le
  ]
  corollaries := [
    Cslib.BitString.hilbert_le,
    Cslib.BitString.expect_explained_le,
    Cslib.BitString.prob_mem_cylinder_le
  ]
  scope := "SOURCE: for the support B of a real polynomial of degree at most k on the cube, \
    0 ≤ η ≤ 1, and a random set R with independent memberships of probability at most η, \
    E_R μ(B^R) ≤ exp(3 k η^(1/3)) μ(B); equivalently, the chance of an escape is at most \
    3 k η^(1/3). LEAN: the same statements for real functions of degree at most k on ι → Bool \
    (BitString.lowDegree), with μ the uniform density and R a randomSubset of rates p i ≤ η. \
    The constant 3 stands for the paper's O(·) as in the note's Lean. NOT COVERED: other fields \
    of characteristic zero, and the failure modulo a prime (Section 2.6)."

register_result "one-polynomial-at-many-scales" where
  title := "A real polynomial of degree at most κ m / 20 that is nonzero at 0 is nonzero with \
    probability at least 1.8 / 3^κ under the m-scale mixture"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := AnthropicCryptoNotes2026OrProbabilisticDegree,
      theorem := "Theorem 5.1, with Lemmas 5.3, 5.4, 5.6 and 5.7",
      locator := "note 000209 at crypto-notes commit a9d52cd52, tex/rounds.tex (Section 5, \
        Theorem 5.1, Definitions 5.2 and 5.5, Lemmas 5.3, 5.4, 5.6, 5.7); Lean statement \
        OnePolynomialAtManyScales in lean/OrDegree/Statements.lean" }
  ]
  theorems := [Cslib.BitString.le_prob_scaleMixture]
  corollaries := [
    Cslib.BitString.card_not_isGoodRound_le,
    Cslib.BitString.expect_totalLoss_le,
    Cslib.BitString.IsGoodRound.le_density_support
  ]
  scope := "SOURCE: for integers κ, m ≥ 1 and a real polynomial P of degree at most κ m / 20 with \
    P(0) ≠ 0, Pr_{x ~ ν_m}[P(x) ≠ 0] ≥ 1.8 · 3^(-κ), where ν_m picks j uniformly in 1, …, m and \
    sets each bit with probability θ^j / 2, θ = 2^(-24). LEAN: the same statement for real \
    functions of degree at most d on ι → Bool with 20 d ≤ κ m and κ ≥ 1, m ≥ 1 (NeZero m), \
    with lifetimes cut off at m rounds as in the note's Lean. NOT COVERED: other fields of \
    characteristic zero."
