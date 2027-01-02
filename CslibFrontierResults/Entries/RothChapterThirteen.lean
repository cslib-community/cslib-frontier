/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.Expander.BipartiteCorrelation
import CslibFrontier.Foundations.Combinatorics.Expander.BipartiteSimpleGraph
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.AlonBoppana
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.CayleySpectrum
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.SecondEigenvalue
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.SignlessLaplacian
import CslibFrontier.Foundations.Data.Code.BipartiteGraphDecoding
import CslibFrontier.Foundations.Data.Code.GraphCode
import CslibFrontier.Foundations.Data.Code.GraphOuterCode
import CslibFrontier.Foundations.NumberTheory.CornacchiaPellPowersHurwitzAndJacobiFourSquares.PrimeFourSquares
import CslibFrontier.Foundations.NumberTheory.LogarithmicIntegral

/-!
# Graph codes in Roth’s Chapter 13

Eigenvalues and expansion of regular graphs, the distance and rate of graph codes, and their
iterative decoders.
-/

register_result "roth-regular-graph-spectrum" where
  title := "Eigenvalues of regular graphs and the Alon–Boppana bound"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Lemma 13.2, Corollary 13.3, Proposition 13.4, Corollary \
        13.5, Lemma 13.6, Proposition 13.11 and Theorem 13.12",
      locator := "Ch. 13, §§13.1–13.3, pp. 400–406" }
  ]
  theorems := [
    Cslib.ForMathlib.SimpleGraph.abs_adjMatrix_eigenvalues₀_lt,
    Cslib.ForMathlib.SimpleGraph.isGreatest_abs_adjMatrix_eigenvalues₀]
  corollaries := [
    Cslib.ForMathlib.SimpleGraph.exists_forall_sub_le_secondEigenvalueRatio,
    Cslib.ForMathlib.SimpleGraph.le_liminf_secondEigenvalueRatio,
    Cslib.ForMathlib.SimpleGraph.signedIncidence_mul_transpose,
    Cslib.ForMathlib.SimpleGraph.incMatrix_mul_transpose_eq_degMatrix_add_adjMatrix,
    Cslib.ForMathlib.SimpleGraph.dotProduct_lapMatrix_mulVec_eq_sum_edgeFinset,
    Cslib.ForMathlib.SimpleGraph.dotProduct_degMatrix_add_adjMatrix_mulVec,
    Cslib.ForMathlib.SimpleGraph.adjMatrix_mulVec_one,
    Cslib.ForMathlib.SimpleGraph.adjMatrix_eigenvalues₀_zero,
    Cslib.ForMathlib.SimpleGraph.adjMatrix_eigenvalues₀_of_isBipartite,
    Cslib.ForMathlib.Matrix.IsHermitian.dotProduct_mulVec_le_eigenvalues₀_one,
    Cslib.ForMathlib.SimpleGraph.one_div_sqrt_le_secondEigenvalueRatio]
  review := .agentReviewed
  reviewNote := "Separate primary-source review by roth13-source-check, a separate-context agent \
    of the same account, not a human. \
    https://github.com/cslib-community/cslib-frontier/pull/25776#issuecomment-8299730905 Checked \
    Roth 2006, Ch. 13, pp. 400–406. The limit form of Theorem 13.12 uses graphs on the vertex \
    sets {0, …, k − 1}."
  scope := "The graphs are finite and simple, and eigenvalues are listed in decreasing order with \
    multiplicity. In a connected regular graph of degree n only the first eigenvalue, and the \
    last one for a bipartite graph, has absolute value n. The lower bound for the second \
    eigenvalue ratio holds for each ε and all large graphs of degree n, and as a limit inferior \
    over any sequence of different graphs on the vertex sets {0, …, k − 1}, where k can vary. The \
    lower bound 1/√n assumes two vertices at distance at least 4."

register_result "roth-expander-edge-cuts" where
  title := "Expansion of regular graphs from the second eigenvalue"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Theorem 13.7, Corollary 13.8, Lemma 13.9 and Corollary \
        13.10",
      locator := "Ch. 13, §13.3, pp. 403–405" }
  ]
  theorems := [
    Cslib.ForMathlib.SimpleGraph.le_card_interedges_compl,
    Cslib.ForMathlib.SimpleGraph.isExpander_of_le,
    Cslib.ForMathlib.SimpleGraph.card_interedges_self_le]
  corollaries := [
    Cslib.ForMathlib.SimpleGraph.IsExpander.card_interedges_self_le]
  review := .agentReviewed
  reviewNote := "Separate primary-source review by roth13-source-check, a separate-context agent \
    of the same account, not a human. \
    https://github.com/cslib-community/cslib-frontier/pull/25776#issuecomment-8299730905 Checked \
    Roth 2006, Ch. 13, pp. 403–405. Edges are counted as ordered pairs."
  scope := "The graphs are finite, simple and regular of positive degree. The first theorem \
    bounds the number of edges that leave any set of vertices. The bound for the mean degree \
    inside a nonempty set counts ordered pairs of adjacent vertices."

register_result "roth-cayley-graph-spectrum" where
  title := "Eigenvalues of Cayley graphs of binary codes"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Proposition 13.13, Corollary 13.14 and the character sums \
        in Problem 13.26",
      locator := "Ch. 13, §13.4, p. 407, and Problems, p. 436" }
  ]
  theorems := [
    Cslib.ForMathlib.SimpleGraph.charpoly_adjMatrix_addCayley,
    Cslib.ForMathlib.SimpleGraph.charpoly_adjMatrix_addCayley_columns,
    Cslib.ForMathlib.SimpleGraph.secondEigenvalueRatio_addCayley_columns]
  corollaries := [
    Cslib.ForMathlib.SimpleGraph.charpoly_adjMatrix_addCayley_zmod_two,
    Cslib.ForMathlib.SimpleGraph.connected_addCayley_columns,
    Cslib.ForMathlib.SimpleGraph.isRegularOfDegree_addCayley_columns]
  review := .agentReviewed
  reviewNote := "Separate primary-source review by roth13-source-check, a separate-context agent \
    of the same account, not a human. \
    https://github.com/cslib-community/cslib-frontier/pull/25776#issuecomment-8299730905 Checked \
    Roth 2006, Ch. 13, pp. 406–407 and 436. The explicit sums of Problem 13.26 are not stated."
  scope := "For a symmetric set without zero in a finite abelian group, the characteristic \
    polynomial of the adjacency matrix is the product, over the characters ψ of the group, of X \
    minus the sum of ψ over the set. Problem 13.26 indexes the eigenvalues by vectors; the sums \
    of powers of a root of unity and their cosine form are not stated. For the columns of a \
    generator matrix of a binary code whose dual has distance at least 3, the graph is connected \
    and regular, its eigenvalues are n − 2w for the codeword weights w with multiplicity, and its \
    second eigenvalue ratio is 1 − 2d/n."

register_result "roth-four-squares-prime" where
  title := "Normalized four-square representations and primes in progressions"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Corollary 13.16 and Theorem 13.34",
      locator := "Ch. 13, §13.5, p. 411, and Notes, p. 449" }
  ]
  theorems := [
    Cslib.NumberTheory.QuadraticFormsAndFourSquares.card_oddFirstReps]
  corollaries := [
    Cslib.ForMathlib.Nat.tendsto_card_prime_modEq_div_integral_one_div_log]
  review := .agentReviewed
  reviewNote := "Separate primary-source review by roth13-source-check, a separate-context agent \
    of the same account, not a human. \
    https://github.com/cslib-community/cslib-frontier/pull/25776#issuecomment-8299730905 Checked \
    Roth 2006, Ch. 13, pp. 410–411 and 449."
  scope := "A prime p ≡ 1 mod 4 has p + 1 representations as a sum of four squares with a \
    positive odd first term and even other terms. The number of primes up to x in a residue class \
    prime to a is asymptotic to the integral of 1/log t from 2 to x divided by φ(a). The \
    Ramanujan graphs of Theorem 13.17 are not constructed."

register_result "roth-graph-codes" where
  title := "Rate and distance of graph codes"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Propositions 13.18, 13.19 and 13.24",
      locator := "Ch. 13, §§13.6 and 13.8, pp. 412 and 421" }
  ]
  theorems := [
    Cslib.Code.two_mul_rate_sub_one_le_rate_graphCode,
    Cslib.Code.le_hammingNorm_of_mem_graphCode_of_isExpander,
    Cslib.Code.le_hammingNorm_of_mem_graphCode]
  corollaries := [
    Cslib.BipartiteTanner.le_rate_outerCode,
    Cslib.BipartiteTanner.le_hammingNorm_of_mem_outerCode,
    Cslib.BipartiteRotationMap.secondEigenvalueRatio_eq]
  review := .agentReviewed
  reviewNote := "Separate primary-source review by roth13-source-check, a separate-context agent \
    of the same account, not a human. \
    https://github.com/cslib-community/cslib-frontier/pull/25776#issuecomment-8299730905 Checked \
    Roth 2006, Ch. 13, pp. 412 and 420–421. Proposition 13.24 is for bipartite multigraphs and \
    any upper bound on the singular value."
  scope := "The coordinates of a graph code are the edges of a finite simple regular graph, and \
    the edges at every vertex form a word of an inner code. The rate bound uses one inner code at \
    all vertices, and the distance bounds allow a different one at each vertex. The outer code is \
    for bipartite regular multigraphs with two inner codes, and its symbols are the messages of \
    the first one. It is linear by construction, which is part (i) of Proposition 13.24. Its \
    distance bound is stated with any bound below 1 on the nontrivial singular value, which for a \
    simple graph with more than one vertex on each side is the second eigenvalue ratio."

register_result "roth-graph-code-decoding" where
  title := "Iterative decoding of bipartite graph codes"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Lemmas 13.20–13.22, Propositions 13.23 and 13.25, Problem \
        13.20(1) and Figures 13.3 and 13.5",
      locator := "Ch. 13, §§13.7–13.8, pp. 414–424, and Problems, p. 433" }
  ]
  theorems := [
    Cslib.BipartiteTanner.iterativeDecode_eq]
  corollaries := [
    Cslib.BipartiteTanner.outerDecode_eq,
    Cslib.BipartiteRotationMap.abs_expect_mul_walkLeft_sub_le,
    Cslib.BipartiteRotationMap.card_interedges_le_add_sqrt,
    Cslib.BipartiteRotationMap.card_interedges_le_mul_add_mul_sqrt,
    Cslib.BipartiteRotationMap.two_mul_card_interedges_div_le,
    Cslib.BipartiteRotationMap.sub_div_le_sqrt_div_of_forall_le,
    Cslib.BipartiteTanner.card_wrong_iterativeDecode_le,
    Cslib.BipartiteTanner.iterativeDecode_one_eq,
    Cslib.BipartiteTanner.exists_erasure_within_radius_of_card_le,
    Cslib.BipartiteRotationMap.secondEigenvalueRatio_eq,
    Cslib.BipartiteRotationMap.exists_isSimple_toSimpleGraph_eq]
  review := .agentReviewed
  reviewNote := "Separate primary-source review by roth13-source-check, a separate-context agent \
    of the same account, not a human. \
    https://github.com/cslib-community/cslib-frontier/pull/25776#issuecomment-8299730905 Checked \
    Roth 2006, Ch. 13, pp. 414–424 and 433. The numbers of iterations differ from the printed \
    ones, which the check confirmed can fail."
  scope := "The graphs are bipartite regular multigraphs, and the inner decoders correct fewer \
    than half the distance in errors, or in errors and erasures with an error counted twice. The \
    bounds use the nontrivial singular value or any upper bound on it, which the decoding \
    theorems take below 1. For a simple graph with more than one vertex on each side this value \
    is the second eigenvalue ratio. The first two bounds of Lemma 13.20 are for the number of \
    edges. The first decoder returns the transmitted word when the number of errors is at most \
    the stated bound. It runs at least two iterations, because the floor in their number is a \
    natural number here, and one iteration suffices for short codes. The report of a failure in \
    Figure 13.3 is left out. The decoder of the outer code corrects errors and erasures. Its \
    number ν is at least three, and iteration 1 is skipped as in Figure 13.5. The corollary \
    exists_erasure_within_radius_of_card_le is an example in which the printed number of \
    iterations is one although an erasure is allowed. The running time is not stated."
