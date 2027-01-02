/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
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
  review := .agentReviewed
  reviewNote := "Separate-context agent source check (0 human reviews) by shoup-coprime-source \
    on 2027-01-02 at dcb24ff7d7bf00431a329523301535c644ef7ab2 \
    (https://github.com/cslib-community/cslib-frontier/pull/25866#issuecomment-8295117534) \
    against Shoup's 1989-01-31 author manuscript (SHA-256 \
    b3cac4c635367732dbc9ab1a2b0e900b74a63a91e9c2f87bbff185374ff6de8a), §2 Lemma 2.4 & Step 2, \
    p. 7."
  scope := "Binary construction after Shoup1990, Lemma 2.4 and the pairwise combination in \
    §2, Step 2 (author manuscript dated 1989-01-31, p. 7). Given the lower coefficient \
    lists of two monic binary irreducibles of coprime \
    degrees, the program prints a trimmed irreducible modulus of the product degree. It uses \
    binary elimination to recover the minimal polynomial of the sum of the two roots instead \
    of multiplying Frobenius conjugate factors. One deterministic multitape machine runs \
    in time polynomial in the actual input list lengths. This covers the pairwise combination, \
    not construction of its inputs, iteration to all degrees, or Shoup's operation count."
