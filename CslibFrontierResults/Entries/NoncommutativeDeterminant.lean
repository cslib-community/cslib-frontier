/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.DeterminantBounds

/-!
# Collected results: the non-commutative determinant and permanent
-/

register_result "nisan-noncommutative-determinant-permanent" where
  title := "Nisan: the Nisan matrices of the non-commutative determinant and permanent have rank \
    C(n, k), and a formula weakly equivalent to either has exponentially many leaves"
  topic := "algebraic complexity"
  sources := [
    { paper := Nisan1991NonCommutative,
      theorem := "Definition 3, Lemma 2, Lemma 3 and Theorem 2",
      locator := "open copy of the extended abstract (pages 1–9, not the ACM pagination), §4.1 \
        (pp. 5–6)" }
  ]
  theorems := [
    Cslib.Circuits.Formula.two_pow_le_two_mul_leafCount_of_weaklyEquivalent_noncommPermanent,
    Cslib.Circuits.Formula.two_pow_le_two_mul_leafCount_of_weaklyEquivalent_cayleyDeterminant
  ]
  corollaries := [
    Cslib.Circuits.Arithmetic.rank_nisanMatrix_noncommPermanent,
    Cslib.Circuits.Arithmetic.rank_nisanMatrix_cayleyDeterminant,
    Cslib.Circuits.Arithmetic.choose_le_rank_nisanMatrix_of_weaklyEquivalent,
    Cslib.Circuits.Arithmetic.weaklyEquivalent_cayleyDeterminant_noncommPermanent,
    Cslib.Circuits.Arithmetic.NoncommABP.two_pow_le_size_of_weaklyEquivalent,
    Cslib.BranchingPrograms.LabelledBP.two_pow_le_of_weaklyEquivalent,
    Cslib.Circuits.Arithmetic.NoncommABP.isLeast_size_noncommPermanent,
    Cslib.Circuits.Arithmetic.NoncommABP.isLeast_size_cayleyDeterminant,
    Cslib.BranchingPrograms.LabelledBP.isLeast_nodes_noncommPermanent,
    Cslib.BranchingPrograms.LabelledBP.isLeast_nodes_cayleyDeterminant
  ]
  scope := "The non-commutative permanent and determinant of an n × n matrix over a field K, the \
    sums over the permutations σ of the products x_{0,σ0} x_{1,σ1} ⋯ x_{n-1,σ(n-1)} in row order, \
    the determinant weighted by sign σ (Definition 3), in the free algebra on the n * n entries, \
    the variable n * i + j being the entry (i, j); the definitions are the library's \
    noncommPermanent and cayleyDeterminant. Two polynomials are weakly equivalent if every word \
    with a nonzero coefficient in one has a rearrangement with a nonzero coefficient in the \
    other; the determinant and the permanent are weakly equivalent to each other. The Nisan \
    matrix M_k, of the words of length k against the words of length n - k, has rank exactly \
    C(n, k) for the permanent and the determinant (Lemma 2), and at least C(n, k) for every \
    polynomial weakly equivalent to them (Lemma 3). Summing over k and using Nisan's theorem \
    (Theorem 1), results that the source does not state in this form: the \
    least size of an algebraic branching program is exactly 2^n for the permanent and for \
    the determinant (n ≥ 1, homogeneous layered ABPs and general ABPs alike), and at least 2^n \
    for any polynomial weakly equivalent to them. A formula over the n * n entries whose \
    polynomial is weakly equivalent to the permanent or the determinant has 2^n ≤ 2ℓ for its ℓ \
    leaves, input leaves and constants alike (Theorem 2, whose F(f) ≥ 2^Ω(n) is made explicit; \
    via the bound ℓ ≤ size + 1 also 2^n ≤ 2 * size + 2). Not covered: the upper bound \
    C(perm) = O(n 2^n) of Theorem 3, circuits other than formulas, and the monotone variants."
