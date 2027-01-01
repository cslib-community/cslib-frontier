/-
Copyright (c) 2027 David Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Golland
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BinaryIrreducible.Coprime

/-! # Shoup's coprime-degree combination over the two-element field -/

register_result "shoup-binary-coprime-irreducible" where
  title := "Shoup: combine binary irreducibles of coprime degrees"
  topic := "algorithms"
  sources := [
    { paper := Shoup1990,
      theorem := "Lemma 2.4 and the pairwise case of Step 2 in Theorem 2.1",
      locator := "author manuscript dated 1989-01-31, §2, p. 7 (PDF p. 7)" }
  ]
  theorems := [Cslib.binaryCoprimeIrreducibleBits_spec]
  corollaries := [Cslib.computableInPolyTime_binaryCoprimeIrreducibleBits]
  review := .recorded
  scope := "Given the lower coefficient lists of two monic binary irreducibles of coprime \
    degrees, the program prints a trimmed irreducible modulus of the product degree. It uses \
    binary elimination to recover the minimal polynomial of the sum of the two roots instead \
    of multiplying Frobenius conjugate factors. One deterministic multitape machine runs \
    in time polynomial in the actual input list lengths. This covers the pairwise combination, \
    not construction of its inputs, iteration to all degrees, or Shoup's operation count."
