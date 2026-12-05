/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.Oracle.Algebrization
import CslibFrontier.Foundations.BooleanAnalysis.MultiquadraticExtension

/-!
# Collected results: the algebrization barrier for P = NP
-/

register_result "aaronson-wigderson-multiquadratic-adversary" where
  title := "Aaronson–Wigderson: multiquadratic extensions over a family of fields can follow any \
    change of the Boolean function outside few points of the cube, keeping their values at \
    boundedly many queried points"
  topic := "query complexity"
  sources := [
    { paper := AaronsonWigderson2009, theorem := "Lemma 4.5",
      locator := "authors' copy of May 2008, pp. 19–20" }
  ]
  theorems := [Cslib.BitString.exists_card_le_forall_exists_mem_restrictDegree_two]
  scope := "Unconditional. Any finite set of variables; fields indexed by an arbitrary type, \
    finite or infinite, with or without repetition; one Boolean function f on the cube; for each \
    index a polynomial of degree at most two in each variable extending f and a finite set of \
    query points, the sizes of these sets summing to at most t over every finite set of indices. \
    Some set B of at most t points of the cube is such that every Boolean function agreeing with \
    f on B has, for each index, an extension of degree at most two in each variable that agrees \
    with the given polynomial on its query points."
  reviewNote := "Not yet checked against the source by a non-author. The authoring agents read \
    the listed pages of the authors' copy, not the journal version."

register_result "aaronson-wigderson-algebrization-p-eq-np" where
  title := "Aaronson–Wigderson: some oracle and an extension of it of degree at most two in each \
    variable are such that NP with the oracle is not contained in P with the extension"
  topic := "relativization"
  sources := [
    { paper := AaronsonWigderson2009, theorem := "Theorem 5.3",
      locator := "authors' copy of May 2008, pp. 23–24; Definitions 2.2 and 2.3, pp. 8–9" }
  ]
  theorems := [
    Cslib.Complexity.exists_not_NPWithOracle_subset_PWithWordOracle_valueOracle,
    Cslib.Complexity.exists_unaryLengthLanguage_notMem_PWithWordOracle_valueOracle,
    Cslib.Complexity.exists_not_NPWithOracle_subset_PWithOracle_extension,
    Cslib.Complexity.exists_unaryLengthLanguage_notMem_PWithOracle_extension
  ]
  scope := "Unconditional, for bit-string instances (encBits). There are one oracle language A \
    and one extension oracle E of A, of degree at most two in each variable, such that under every \
    naming of the finite fields NP relative to A is not contained in P with the extension; the \
    separating language is the unary length language of A (1ⁿ is accepted when A has a word of \
    length n). The source's machines query the polynomial of a field at a point and receive a \
    field element; it fixes no encoding. The convention covered: a query writes out the \
    characteristic p, a monic irreducible polynomial over ZMod p and the coefficients of every \
    coordinate in the power basis, numbers in binary, so that its length is at least the number \
    of variables and the degree of the field, and the reply writes the value the same way \
    (ExtensionOracle.valueOracle; the first two theorems). Written this way, every query with \
    the number of variables polynomial in n and a field of order 2^(O(m)) has polynomial length. \
    The first two theorems follow from the last two, in which one request returns one bit of one \
    coefficient (E.language), because whole values are obtained from that language in polynomial \
    time (ExtensionOracle.PWithWordOracle_valueOracle_subset, with the degree times the bit \
    length of p requests for a value). A naming identifies each named field with GaloisField p \
    of its degree, so that there is one polynomial for each prime, degree and number of \
    variables (including zero variables, which the source omits). Words that code no bit \
    request, for instance with a reducible modulus, are not in E.language. Not covered: queries \
    that name a field by its order alone. The source's proof enumerates oracle machines with \
    time bound n^(log n); here only polynomial clocks are diagonalized against. Not claimed: \
    Theorem 5.1, and the remarks after the proof of Theorem 5.3 separating RP and ZPP with the \
    oracle from P with the extension."
  reviewNote := "Not yet checked against the source by a non-author. The authoring agents read \
    the listed pages of the authors' copy, not the journal version."
