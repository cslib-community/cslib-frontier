/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.Primes.SolovayStrassen

/-!
# Collected results: Solovay–Strassen polynomial-time one-sided-error primality verifier
-/

register_result "solovay-strassen-primality-test" where
  title := "Solovay–Strassen polynomial-time one-sided-error primality verifier"
  topic := "randomized complexity"
  sources := [
    { paper := SolovayStrassen1977,
      theorem := "Abstract (single-round primality test and ≤ 1/2 error bound)",
      locator := "SIAM J. Comput. 6(1), 1977, p. 84 (public abstract at DOI 10.1137/0206006)" }
  ]
  theorems := [
    Cslib.Complexity.SolovayStrassen.decidesWithOneSidedError,
    Cslib.Complexity.SolovayStrassen.verifier_polyTime
  ]
  corollaries := [
    Cslib.Complexity.SolovayStrassen.passes_eq_true_iff,
    Cslib.Complexity.SolovayStrassen.passes_polyTime
  ]
  review := .recorded
  reviewNote := "Awaiting independent non-author statement-against-source check on PR #17755. \
    The single-round algorithm, 0 error on primes, ≤ 1/2 composite error bound, and < 6 log₂ n \
    multiprecision-operation claim were read from the publicly available SIAM abstract of \
    SolovayStrassen1977 (DOI 10.1137/0206006, p. 84); the 2-page journal body (pp. 84–85), \
    1978 erratum (SIAM J. Comput. 7(1):118, DOI 10.1137/0207009), and secondary textbook \
    exposition MotwaniRaghavan95 (§14.6) are paywalled and were not inspected directly."
  scope := "Single-round Solovay–Strassen verifier for non-primality {n : ℕ | ¬ n.Prime} on \
    binary naturals encNat with 2 * |n| fair coin bits (2 * Polynomial.X, raw encBits). \
    Compared with SolovayStrassen1977 (Abstract, p. 84), which treats odd n with a uniform base \
    a ∈ {1, …, n - 1}, verifier is total on ℕ: it deterministically accepts n < 2 and even \
    n ≠ 2, deterministically rejects 2, and on odd n > 2 forms a = 1 + (ofBits r % (n - 1)) and \
    rejects iff passes n a holds. passes n a checks both Nat.gcd a n == 1 (matching gcd(a, n) = 1 \
    and excluding non-units satisfying Euler's congruence such as n = 9, a = 3) and \
    powMod n a ((n - 1) / 2) == (J(a | n) % n).toNat via the counted binary reciprocity loop \
    BinaryJacobi (passes_eq_true_iff relates passes exactly to ZMod.eulerLiars n). \
    decidesWithOneSidedError combines ZMod.eulerLiars_eq_top, ZMod.two_mul_card_eulerLiars_le, \
    and Primes.decidesWithOneSidedError_of_round to absorb the modular-reduction bias against \
    φ(n) ≤ n - 2 via 2 ^ (2 * n.size) ≥ n ^ 2, giving 0 error on primes and ≤ 1/2 error \
    (≥ 1/2 acceptance) on all non-primes; m-fold repetition to error ≤ 2^(-m) is left to \
    generic RP amplification rather than re-proved here. passes_polyTime and verifier_polyTime \
    certify multi-tape Turing machine polynomial time (ComputableInPolyTime) on binary inputs \
    rather than the paper's < 6 log₂ n multiprecision-operation count. Secondary textbook \
    context: MotwaniRaghavan95 (§14.6, paywalled)."
