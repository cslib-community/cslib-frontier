/-
Copyright (c) 2027 David Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Golland
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BinaryIrreducible.PowerOfTwo

/-! # Binary irreducibles by degree doubling -/

register_result "binary-power-of-two-irreducible" where
  title := "Binary irreducible polynomials of exact power-of-two degree"
  topic := "finite fields"
  sources := [
    { paper := Ugolini2012,
      theorem := "Theorem 1.2 and the following type-A iteration",
      locator := "arXiv:1204.6692v2, 2012-09-01, §1, pp. 1–2 (PDF pp. 1–2)" }
  ]
  theorems := [Cslib.binaryPowerOfTwoIrreducibleBits_spec]
  corollaries := [Cslib.computableInPolyTime_binaryPowerOfTwoIrreducibleBits]
  scope := "Only the degree and irreducibility conclusions for iteration from X + 1 are covered. \
    The proof checks the degree-one base directly and preserves the absolute trace of \
    a root and its inverse. Neither self-reciprocity nor eventual doubling from arbitrary \
    initial polynomials is asserted. The separate multitape certificate charges the \
    unary requested degree, not the exponent or its binary length."
