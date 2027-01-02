/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.ModThreeCorrelation
import CslibFrontier.Foundations.Combinatorics.SetFamily.WilsonRank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LeadingPart

/-! # Collected results: how well a polynomial modulo 2 can count modulo 3 -/

register_result "mod-three-correlation-polynomials-modulo-two" where
  title := "Polynomials over F₂ of degree less than D = 2^a have correlation at most \
    cos^n(π/3D) with counting modulo 3"
  topic := "circuit complexity"
  sources := [
    { paper := AnthropicCryptoNotes2026ModThreeCorrelation,
      theorem := "Theorem 1.1 (first inequality)",
      locator := "note 000207 at crypto-notes commit a9d52cd52, PDF p. 2 (§1, Theorem 1.1)" }
  ]
  theorems := [Cslib.BitString.norm_expect_neg_one_pow_mul_exp_weight_div_three_le]
  review := .recorded
  scope := "SOURCE: for D ≥ 2 a power of two, every polynomial P over F₂ of degree less than D \
    on n bits satisfies |E_x (-1)^{P(x)} e(|x|/3)| ≤ cos^n(π/3D), with e(t) = exp(2πit) and x \
    uniform. LEAN: the same bound for D = 2^a with every a ≥ 0 (at D = 1 the polynomial is \
    constant and the bound holds with equality), for P : (ι → Bool) → ZMod 2 in \
    lowDegree (ZMod 2) ι (2^a - 1) on any finite coordinate type ι, with (-1)^{P(x)} written \
    (-1)^(P x).val and the mean 𝔼 over the uniform cube. NOT COVERED: the second inequality \
    cos^n(π/3D) ≤ exp(-π² n / 18 D²) and the lower bound (2/π) cos^n(π/3D) attained by a \
    symmetric polynomial of degree at most D/2."

register_result "mod-three-correlation-every-frequency" where
  title := "Polynomials over F₂ of degree less than D = 2^a have correlation at most \
    cos^n(πδ) with every wave e(θ|x|) at distance δ from the multiples of 1/D"
  topic := "circuit complexity"
  sources := [
    { paper := AnthropicCryptoNotes2026ModThreeCorrelation,
      theorem := "Theorem 3.1 (upper bound)",
      locator := "note 000207 at crypto-notes commit a9d52cd52, PDF p. 5 (§3, Theorem 3.1)" }
  ]
  theorems := [Cslib.BitString.norm_expect_neg_one_pow_mul_exp_weight_le]
  review := .recorded
  scope := "SOURCE: for D ≥ 2 a power of two, real θ at distance δ from the nearest multiple of \
    1/D, and P over F₂ of degree less than D, |E (-1)^P e(θ|x|)| ≤ cos^n(πδ). LEAN: for D = 2^a \
    (every a ≥ 0), every integer j and every real δ with |δ| ≤ 1/2D, the correlation with the \
    wave of frequency j/D + δ is at most cos^n(πδ); such a j/D is a nearest multiple of 1/D, so \
    |δ| is the source's distance. NOT COVERED: the lower bound (2/π) cos^n(πδ) attained by a \
    symmetric polynomial of degree at most D/2."

register_result "mod-three-correlation-one-digit" where
  title := "Polynomials over F₂ of degree less than D = 2^a have correlation at most \
    D cos^n(π/2D) with the binary digit of the weight worth D"
  topic := "circuit complexity"
  sources := [
    { paper := AnthropicCryptoNotes2026ModThreeCorrelation,
      theorem := "Theorem 2.3 (second sentence)",
      locator := "note 000207 at crypto-notes commit a9d52cd52, PDF p. 4 (§2.2, Theorem 2.3)" }
  ]
  theorems := [Cslib.BitString.abs_expect_neg_one_pow_choose_add_le]
  review := .recorded
  scope := "SOURCE: every P over F₂ of degree less than D has |E (-1)^{σ_D + P}| ≤ D cos^n(π/2D), \
    where σ_D is the sum of all monomials of degree D. LEAN: the same bound for D = 2^a (every \
    a ≥ 0), with σ_D(x) written as its value C(|x|, D) mod 2. NOT COVERED: the first sentence of \
    Theorem 2.3, that the least number of mistakes is exactly the number of blue inputs; the \
    port proves only the lower bound, as a private step."

register_result "wilson-inclusion-matrix-rank" where
  title := "Wilson's rank formula for the inclusion matrices of t-subsets versus k-subsets"
  topic := "combinatorics"
  sources := [
    { paper := Wilson1990, theorem := unverified, locator := unverified },
    { paper := AnthropicCryptoNotes2026ModThreeCorrelation,
      theorem := "Theorem 2.2 (Wilson)",
      locator := "note 000207 at crypto-notes commit a9d52cd52, PDF p. 3 (§2.2, Theorem 2.2)" }
  ]
  theorems := [Cslib.ForMathlib.Finset.rank_inclusionMatrix_eq_sum]
  corollaries := [Cslib.ForMathlib.Finset.rank_inclusionMatrix_compl]
  review := .recorded
  scope := "SOURCE (note 000207, quoting Wilson): for j ≤ min(k, n - k), the rank of W_{j,k} \
    modulo a prime p is the sum of C(n, i) - C(n, i - 1) over the i ≤ j for which p does not \
    divide C(k - i, j - i), with C(n, -1) = 0. LEAN: the same formula over every field K, with \
    the condition that C(k - i, j - i) is nonzero in K, for the inclusion matrix of a finite set \
    U with t ≤ k and t + k ≤ #U; rows are indexed by the t-subsets. The proof is that of Frankl \
    and Bier, after the Lean of note 000207. The locator in Wilson's paper is not verified."

register_result "staircase-rank-bound" where
  title := "A matrix that raises degrees by at most D has rank at least the sum of the ranks of \
    its leading blocks"
  topic := "linear algebra"
  sources := [
    { paper := AnthropicCryptoNotes2026ModThreeCorrelation,
      theorem := "Lemma 2.1",
      locator := "note 000207 at crypto-notes commit a9d52cd52, PDF p. 3 (§2.1, Lemma 2.1)" }
  ]
  theorems := [Cslib.ForMathlib.Matrix.sum_rank_submatrix_le_rank]
  corollaries := [Cslib.ForMathlib.Matrix.rank_mul_add_rank_mul_le]
  review := .recorded
  scope := "SOURCE: over any field, a map that raises degrees by at most D (in a basis with \
    integer degrees) has rank at least that of its leading part, the entries from degree j to \
    degree j + D. LEAN: the staircase form in which the source's proof uses the lemma, over any \
    field: the rank of a square matrix with A i j = 0 whenever deg j + D < deg i is at least the \
    sum, over any finite set of degrees t, of the ranks of its submatrices from the columns of \
    degree t to the rows of degree t + D. The leading part is the direct sum of these blocks, so \
    its rank is at most that sum, which gives Lemma 2.1; that last step is not stated \
    separately. The corollary is Frobenius's rank inequality, used in the proof."
