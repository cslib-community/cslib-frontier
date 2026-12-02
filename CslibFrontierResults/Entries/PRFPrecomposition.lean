/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.PseudorandomFunction.Precomposition
import CslibFrontier.Crypto.Primitives.PRF.RandPrefixFreeEncoding

register_result "randomized-prefix-free-append-block" where
  title := "Appending a uniform block gives a randomized prefix-free encoding"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023, theorem := "Exercise 6.15",
      locator := "v0.6, Chapter 6 exercises, printed p. 250" }
  ]
  theorems := [Cslib.Crypto.PRF.isRandPrefixFreeEncoding_append_singleton]
  review := .agentReviewed
  reviewNote := "Independent agent source check at 8062bbdbe3 verified Boneh–Shoup v0.6, \
    Definitions 6.5–6.6 and Exercise 6.15, including the key law and bounded-list domain. \
    https://github.com/cslib-community/cslib-frontier/issues/5801#issuecomment-7341933109"
  scope := "The key is a uniform element of the nonempty finite block alphabet. Every message, \
    including the empty one, gains one block. For any two distinct messages the probability \
    that their encodings are prefix-compatible is at most the reciprocal of the alphabet size. \
    The theorem allows all finite lists. Restricting to messages of length at most ℓ gives the \
    exercise's domain and an encoding of length at most ℓ + 1."

register_result "block-wise-to-bit-wise-prf" where
  title := "A secure block-wise PRF extends to bounded bit words"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023, theorem := "Theorem 6.10",
      locator := "v0.6, Section 6.8, printed pp. 239–240" }
  ]
  theorems := [
    Cslib.Crypto.PseudorandomFunctionOn.toBitwise,
    Cslib.Crypto.PseudorandomFunctionOn.precompose_injective
  ]
  scope := "The PRF has uniform bit-string keys and fixed-width word replies at each security \
    parameter. It accepts aligned words of up to ℓ + 1 positive-width bit blocks. The derived \
    PRF accepts all bit words of length at most ℓ times the block width, using the source's \
    10* padding. At width zero it rejects all queries. The width and bound are computable in \
    polynomial time on unary inputs. \
    The explicit strict oracle-PPT reduction preserves the real and ideal game laws, including \
    repeat queries and the empty reply for malformed queries."
