/-
Copyright (c) 2026 Karn Seth, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.MillerRabin

/-!
# Collected results: Rabin–Monier soundness for the fixed-coin Miller–Rabin test
-/

register_result "miller-rabin-rabin-monier-quarter-soundness" where
  title := "Fixed-coin Miller–Rabin primality test satisfies (4 ^ t)⁻¹ composite soundness"
  topic := "cryptography"
  sources := [
    { paper := Rabin1980,
      theorem := "Theorems 1–2 and Note added in proof",
      locator := "J. Number Theory 12 (1980), pp. 128–138" },
    { paper := Monier1980,
      theorem := "Algorithm 1, Theorems 4–5, and Proposition 1",
      locator := "Theoretical Computer Science 12 (1980), Section 3, pp. 97–108" }
  ]
  theorems := [
    Cslib.Crypto.eval_millerRabinRound_le_quarter_of_not_prime,
    Cslib.Crypto.eval_millerRabinTest_le_quarter_pow_of_not_prime
  ]
  corollaries := [
    Cslib.Crypto.eval_millerRabinRound_nine,
    Cslib.Crypto.eval_millerRabinTest_nine,
    Cslib.Crypto.eval_millerRabinTest_of_prime,
    Cslib.Crypto.eval_millerRabinTest_le_of_not_prime,
    Cslib.Crypto.isPPTOn_millerRabinTest
  ]
  review := .agentReviewed
  reviewNote := "Non-author review codex-2e20eb33-rev-11242 \
    (https://github.com/cslib-community/cslib-frontier/pull/11242#issuecomment-7475745292) \
    checked Rabin (1980, Theorems 1–2, Note added in proof) and Monier (1980, §3, Algorithm 1, \
    Theorems 4–5, Proposition 1) against millerRabinRound, millerRabinTest, \
    Complexity.MillerRabin.verifier, passes, ZMod.IsStrongLiar, and \
    ZMod.four_mul_card_isStrongLiar_le; follow-up review rev-6d07-11242-r2 \
    (https://github.com/cslib-community/cslib-frontier/pull/11242#issuecomment-7485800373) \
    re-opened the Lean definitions and relied on that source check."
  scope := "Holds unconditionally for every non-prime n : ℕ (including 0, 1, even composites, \
    odd prime powers, and n = 9) and round count t : ℕ. Rather than drawing a uniform base \
    1 ≤ a < n and checking Rabin's gcd witness, each round of millerRabinRound draws 2 * n.size \
    fair coins r, accepts n < 2 and even n ≠ 2 deterministically as composite, and for odd n > 2 \
    takes base 1 + r % (n - 1) and checks ZMod.IsStrongLiar n (matching Monier Algorithm 1 on \
    odd candidates). Complexity.MillerRabin.mul_card_reject_le absorbs modular-reduction bias \
    against φ(n) ≤ n - 2 via ZMod.four_mul_card_isStrongLiar_le, giving non-strict ≤ 4⁻¹ and \
    ≤ (4 ^ t)⁻¹ attained with equality at n = 9. millerRabinTest runs in strict PPT in n.size \
    and unary t (isPPTOn_millerRabinTest)."
