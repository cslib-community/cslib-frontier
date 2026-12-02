/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.PseudorandomFunction.Precomposition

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
