/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Automata.Weighted.Hankel
import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.GeneralABP
import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.Palindrome

/-!
# Nisan's lower bounds for general non-commutative algebraic branching programs
-/

register_result "nisan-general-noncommutative-abp" where
  title := "Nisan's lower bounds for general non-commutative algebraic branching programs"
  topic := "algebraic complexity"
  sources := [
    { paper := Nisan1991NonCommutative,
      theorem := "Theorem 1 and Theorem 4 (the ABP lower bound)",
      locator := "open copy of the extended abstract (pages 1–9, not the ACM pagination), §3 \
        (p. 5) and §4.2 (p. 6)" },
    { paper := FournierMalodSzustermanTavenas2019,
      theorem := "Theorem 1 and the remark on nonhomogeneous ABPs",
      locator := "ECCC TR19-100, p. 2, p. 3 and Appendix A (p. 19)" },
    { paper := FijalkowLagardeOhlmann2018,
      theorem := "Theorem 7 (the lower bound, its first part) and the proof of Theorem 2",
      locator := "ECCC TR18-038, §2, pp. 3–7" },
    { paper := Saptharishi2026Survey,
      theorem := "Theorem 11.4 (the lower bounds for the double and the palindrome)",
      locator := "revision af95c539, chapter 11 (chap_PDM.tex), §11.1.2" }
  ]
  theorems := [
    Cslib.BranchingPrograms.LabelledBP.isLeast_nodes_value_eq,
    Cslib.BranchingPrograms.LabelledBP.exists_noncommABP_size_le,
    Cslib.BranchingPrograms.LabelledBP.rank_nisanMatrix_value_le,
    Cslib.Circuits.Arithmetic.rank_nisanMatrix_le_card,
    Cslib.Circuits.Arithmetic.sum_rank_nisanMatrix_le_card
  ]
  corollaries := [
    Cslib.Automata.Weighted.Rep.cRank_hankel_le,
    Cslib.BranchingPrograms.LabelledBP.pow_le_of_value_eq_palindrome,
    Cslib.BranchingPrograms.LabelledBP.pow_le_of_value_eq_doubled,
    Cslib.Circuits.Arithmetic.palindrome_separation
  ]
  scope := "A general non-commutative ABP is a directed acyclic multigraph with a source and a \
    sink and affine forms in a finite set X of variables on its edges, valued in the free algebra \
    by the sum over source-to-sink paths of the products of the labels in path order; its size is \
    the number of vertices, not of edges. Over a field, for every nonzero homogeneous f of degree \
    d ≥ 1, the least size of such a program computing f is the sum over k ≤ d of the ranks of the \
    Nisan matrices M_k(f), and a program of size s computing f yields a homogeneous layered ABP of \
    size at most s. Over a commutative ring with the strong rank condition, a linear \
    representation with state type Q of the coefficients of any polynomial p, in any set of \
    variables, gives rank M_{k,m}(p) ≤ |Q| for all k and m, and a program of size s computing p \
    gives rank M_{k,m}(p) ≤ s; over a field and for homogeneous p of degree d in finitely many \
    variables, a representation gives that the sum over k ≤ d of rank M_k(p) is at most |Q|. Over \
    a commutative ring with the strong rank condition, the whole Hankel matrix of the series of a \
    linear representation with state type Q, over any alphabet, has rank at most |Q|. Over a \
    field, every general ABP computing the palindrome or the double of degree 2m has at least \
    |X|^m vertices, while the palindrome over n variables has a non-commutative arithmetic \
    circuit with (3n + 1)m + 1 gates. Not covered: the other half of Fliess's theorem, a \
    representation with as many states as the rank of the Hankel matrix, and an exact size for \
    f = 0 or degree 0."
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source checks at 666c0b955. \
    coordinator-codex-21e9f5b9 checked ECCC TR18-038, Definition 6 and the first assertion of \
    Theorem 7 (printed p. 5), against Rep.cRank_hankel_le in \
    https://github.com/cslib-community/cslib-frontier/pull/10856#pullrequestreview-6182543453, \
    and §§3 and 4.2 of Nisan's extended abstract (PDF pp. 5–6) and ECCC TR19-100, Definition 1, \
    Theorem 1, the affine-DAG remark and Appendix A, against the ABP size and palindrome claims \
    in https://github.com/cslib-community/cslib-frontier/pull/10856#pullrequestreview-6182633325. \
    In the whole review, codex-abp-whole read the quoted Nisan, ECCC and survey source passages, \
    in https://github.com/cslib-community/cslib-frontier/pull/10856#pullrequestreview-6184575816. \
    Nisan's paper was read in an open copy of the extended abstract, not in the ACM pagination."
