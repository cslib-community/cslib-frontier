/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.BPP.PolyDesignNW

/-!
# Collected results: explicit prime-field polynomial Nisan–Wigderson designs and generators
-/

register_result "explicit-polynomial-nw-design-generator" where
  title := "Explicit prime-field polynomial Nisan–Wigderson design and polynomial-time generator"
  topic := "pseudorandomness and derandomization"
  sources := [
    { paper := Vadhan2012,
      theorem := "Definition 7.21 and Construction 7.23 (combinatorial designs and Nisan–Wigderson \
        generator)",
      locator := "Foundations and Trends in TCS 7(1–3), 2012, Section 7.4 (§7.4.2), printed \
        pp. 233–234 / PDF pp. 236–237" }
  ]
  theorems := [
    Cslib.Complexity.ofFn_restrict_polyNWDesign,
    Cslib.Complexity.ofFn_generator_polyNWDesign,
    Cslib.Complexity.computableInPolyTime_evalPolyMod,
    Cslib.Complexity.computableInPolyTime_polyRestrict,
    Cslib.Complexity.computableInPolyTime_polyNWGen
  ]
  corollaries := [
    Cslib.Complexity.evalPolyMod_lt
  ]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by reviewer-t1-1c-shard8 on 2026-12-11 \
    at 6234d7e3c2 against Vadhan2012 author published PDF (SHA-256 bf2ce542, \
    https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf: \
    §7.4.2 Def. 7.21 & Construction 7.23, printed pp. 233–234 / PDF pp. 236–237; corrected \
    section number from 7.2 to 7.4). Opened evalPolyMod, polyNWDesign, polyRestrict, polyNWGen, \
    and Design."
  scope := "Constructs the explicit prime-field polynomial design polyNWDesign over ZMod p for \
    any prime p ≥ nIn (universe p * p, block size nIn, pairwise intersection at most a, and up to \
    m ≤ p ^ (a + 1) blocks, via Cslib.card_polynomialBlock_inter_le), together with executable \
    block restriction polyRestrict and generator polyNWGen agreeing pointwise with \
    Design.restrict and NisanWigderson.generator. Vadhan2012 §7.4.2 Lemma 7.22 / Problem 3.2 \
    uses a greedy conditional-expectation design, whereas polyNWDesign supplies the explicit \
    prime-field polynomial design instantiating Definition 7.21 and Construction 7.23. Certifies \
    uniform multi-tape ComputableInPolyTime in unary parameters (p, nIn, a, j) / (p, nIn, a, \
    mOut) and seed z (and jointly certified oracle f), avoiding the 2 ^ (p ^ 2) greedy \
    enumeration cost when mOut is polynomial; does not certify poly(nIn, log j) random access \
    for binary j or prove PRG pseudorandomness/uniform derandomization (historical credit: \
    NisanWigderson1994 and ImpagliazzoWigderson2001, paywalled/unverified)."
