/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Algebra.Polynomial.Euclid
import CslibFrontier.Foundations.Data.Code.LeeAlternantCode
import CslibFrontier.Foundations.Data.Code.LeeBounds
import CslibFrontier.Foundations.Data.Code.LeeDecoding
import CslibFrontier.Foundations.RingTheory.PowerSeries.PowerSums

/-!
# Lee-metric codes in Roth’s Chapter 10

The Lee distance of alternant, Reed–Solomon and Berlekamp codes, their decoders, and bounds on codes
in the Lee metric.
-/

register_result "roth-lee-distance-alternant" where
  title := "Lee distance of alternant, Reed–Solomon and Berlekamp codes"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Lemmas 10.1–10.3 and Theorems 10.4, 10.5 and 10.9",
      locator := "Ch. 10, §§10.2–10.3 and 10.6, pp. 300–305, 314 and 316" }
  ]
  theorems := [
    Cslib.Code.two_mul_le_minLeeDist_alternantCode,
    Cslib.Code.two_mul_le_minLeeDist_grs,
    Cslib.Code.two_mul_add_one_le_minLeeDist_berlekampCode]
  corollaries := [
    Cslib.ForMathlib.PowerSeries.derivative_eq_of_mul_eq,
    Cslib.ForMathlib.PowerSeries.prod_mul_powerSumSeries,
    Cslib.ForMathlib.PowerSeries.isNewtonPair_of_mul_eq,
    Cslib.ForMathlib.PowerSeries.ratio_mul_powerSumSeries,
    Cslib.Code.minLeeDist_alternantCode_le]
  review := .agentReviewed
  reviewNote := "Separate primary-source review by roth10-source-check, a separate-context agent \
    of the same account, not a human. \
    https://github.com/cslib-community/cslib-frontier/pull/25775#issuecomment-8299730859 Checked \
    Roth 2006, Ch. 10, Lemmas 10.1–10.3 and Theorems 10.4, 10.5 and 10.9. The zero code has \
    distance ⊤, and the locators may lie in any extension field."
  scope := "The codes are over the integers modulo a prime p and have distinct locators. The \
    alternant and Reed–Solomon codes are normalized, which means that all column multipliers are \
    1. The locators of alternant and Berlekamp codes lie in any extension field. An alternant \
    code with the checks of exponents 0 to ϱ − 1 has Lee distance at least 2ϱ when 2ϱ ≤ p, also \
    if one locator is zero, and p is an upper bound when ϱ < p and the locators contain a \
    translate of the prime field. A Reed–Solomon code with nonzero locators in the prime field \
    and the checks of exponents 0 to ϱ − 1 has Lee distance at least 2ϱ for every ϱ. A Berlekamp \
    code with τ odd checks, nonzero locators and no two locators of sum zero has Lee distance at \
    least 2τ + 1 when 2τ < p. The zero code has distance ⊤. The corollaries are the identities \
    for power series used in the proofs, with the recursion for the coefficients, and the upper \
    bound p."

register_result "roth-lee-decoding" where
  title := "Decoding in the Lee metric from the key equation"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Lemma 10.6, Propositions 10.7 and 10.8 and Figures 10.2 \
        and 10.3",
      locator := "Ch. 10, §§10.4–10.6, pp. 306–317" }
  ]
  theorems := [
    Cslib.Code.leeDecode_eq_some,
    Cslib.Code.eq_rootMultiplicity_of_key_equation,
    Cslib.Code.leeDecode_grs_eq_some,
    Cslib.Code.berlekampDecode_eq_some]
  corollaries := [
    Cslib.PolynomialEuclid.degree_add_degree_lt,
    Cslib.PolynomialEuclid.exists_approximation,
    Cslib.Code.key_equation,
    Cslib.Code.mem_leeDecodeList_iff,
    Cslib.Code.length_leeDecodeList_le_two,
    Cslib.Code.leeDecode_eq_none]
  review := .agentReviewed
  reviewNote := "Separate primary-source review by roth10-source-check, a separate-context agent \
    of the same account, not a human. \
    https://github.com/cslib-community/cslib-frontier/pull/25775#issuecomment-8299730859 Checked \
    Roth 2006, Ch. 10, Lemma 10.6, Propositions 10.7 and 10.8 and Figures 10.2 and 10.3. No \
    running time is stated."
  scope := "The codes are over the integers modulo a prime p, and the alternant and Reed–Solomon \
    codes are normalized. The locators are distinct and nonzero, and for Berlekamp codes no two \
    have sum zero. The decoder for alternant codes returns an error word of Lee weight less than \
    ϱ when 2ϱ ≤ p + 1, and rejects weight ϱ when 2ϱ ≤ p. It tries each row of Euclid’s algorithm \
    that meets the stopping rule, with the second attempt of p. 314, and there are at most two \
    candidates. For locators in the prime field it corrects weight less than ϱ for every ϱ ≤ p, \
    and any coprime solution of the key equation whose two polynomials split over the prime \
    field, with degrees of sum less than ϱ and of difference equal modulo p to the syndrome entry \
    of exponent 0, gives the error values as differences of root multiplicities. The decoder for \
    Berlekamp codes corrects weight at most τ when 2τ < p. The decoders are functions defined by \
    the rows of Euclid’s algorithm; their running time is not stated."

register_result "roth-lee-bounds" where
  title := "Sphere packing and Gilbert–Varshamov bounds in the Lee metric"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Proposition 10.10, Theorems 10.11 and 10.12 and Examples \
        10.4 and 10.5",
      locator := "Ch. 10, §10.7, pp. 317–320" }
  ]
  theorems := [
    Cslib.Code.card_leeBall,
    Cslib.Code.card_mul_card_leeBall_le,
    Cslib.Code.exists_linearCode_le_minLeeDist]
  corollaries := [
    Cslib.Code.card_mul_card_leeBall_eq_iff,
    Cslib.Code.card_mul_card_leeBall_berlekampCode,
    Cslib.Code.card_mul_card_leeBall_pair]
  review := .agentReviewed
  reviewNote := "Separate primary-source review by roth10-source-check, a separate-context agent \
    of the same account, not a human. \
    https://github.com/cslib-community/cslib-frontier/pull/25775#issuecomment-8299730859 Checked \
    Roth 2006, Ch. 10, Proposition 10.10, Theorems 10.11 and 10.12 and Examples 10.4 and 10.5. \
    The hypothesis of Theorem 10.12 is written without division."
  scope := "The size formula is for balls of radius t over the integers modulo q with 2t < q. The \
    sphere-packing bound holds for every q and every code whose Lee distance exceeds 2t, with \
    equality exactly when the balls cover the space. The existence bound gives a linear code of \
    each dimension k ≤ n over an odd prime field, and its hypothesis is written without division. \
    The corollaries include the perfect Berlekamp codes with τ = 1 over an odd prime field and, \
    for each positive t, one perfect code of length two over the integers modulo 2t² + 2t + 1."
