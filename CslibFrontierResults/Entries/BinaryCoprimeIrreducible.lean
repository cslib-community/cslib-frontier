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
  title := "Combine binary irreducibles of coprime degrees"
  topic := "algorithms"
  original := true
  sources := []
  theorems := [Cslib.binaryCoprimeIrreducibleBits_spec]
  corollaries := [Cslib.computableInPolyTime_binaryCoprimeIrreducibleBits]
  review := .recorded
  scope := "Binary construction after Shoup1990, Lemma 2.4 and the pairwise combination in \
    §2, Step 2 (author manuscript dated 1989-01-31, p. 7). Given the lower coefficient \
    lists of two monic binary irreducibles of coprime \
    degrees, the program prints a trimmed irreducible modulus of the product degree. It uses \
    binary elimination to recover the minimal polynomial of the sum of the two roots instead \
    of multiplying Frobenius conjugate factors. One deterministic multitape machine runs \
    in time polynomial in the actual input list lengths. This covers the pairwise combination, \
    not construction of its inputs, iteration to all degrees, or Shoup's operation count."
