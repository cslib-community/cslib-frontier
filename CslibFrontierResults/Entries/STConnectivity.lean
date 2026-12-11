/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Monotone.STConnectivity
import CslibFrontier.Computability.Circuit.Monotone.STConnectivityUpperBound

/-!
# Collected results: monotone depth and formula size of st-connectivity
-/

register_result "st-connectivity-monotone-depth" where
  title := "Karchmer and Wigderson: monotone formulas and circuits for undirected \
    st-connectivity need depth Ω(log² N), and monotone formulas size N^Ω(log N)"
  topic := "circuit complexity"
  sources := [
    { paper := KarchmerWigderson1990, theorem := "Corollaries 4.1 and 4.2",
      locator := "journal version, SIAM J. Discrete Math. 3(2), §4, p. 260; scan at \
        https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/KW90/KW90.pdf" },
    { paper := RazMcKenzie1997, theorem := "Section 4.1, lower bound for st-connectivity",
      locator := "conference version, §4.1, p. 239 (a sketch of the proof route)" }
  ]
  theorems := [
    Cslib.Circuits.Monotone.sq_log_le_mul_eformulaDepth_stConnectivity_add,
    Cslib.Circuits.Monotone.sq_log_le_mul_depthWith_add_of_computes_stConnectivity,
    Cslib.Circuits.Monotone.two_pow_le_leafSize_of_computes_stConnectivity
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source checks. First two theorems: \
    reviewer-codex-edemaine at aa09fc3d9, against Raz–McKenzie (FOCS 1997), Theorem 2.1 and \
    §4.1, and Karchmer–Wigderson, Corollary 4.1, in \
    https://github.com/cslib-community/cslib-frontier/pull/10728#pullrequestreview-6168427748. \
    Third theorem: reviewer-codex-edemaine-11352 at 3063642ec, against the journal scan of \
    Karchmer–Wigderson, pp. 255–256 and 260, Corollaries 4.1 and 4.2, with the monotone \
    depth and size relation confirmed against Wegener, The Complexity of Boolean Functions, \
    §7.1, Theorem 1.1, in \
    https://github.com/cslib-community/cslib-frontier/pull/11352#pullrequestreview-6207200924."
  scope := "For distinct vertices s and t of an undirected simple graph on N vertices, s and t \
    included, with one input bit for each unordered pair of distinct vertices: every monotone \
    formula (first theorem), and every monotone circuit (second theorem), computing whether t is \
    reachable from s has depth d with (log₂ N)² ≤ 128 d + 4096, log₂ rounded down, over AND and \
    OR gates of fan-in two with free constants; and every such monotone formula (third theorem) \
    has at least 2^((log₂ N)² / 512 - 9) input leaves, with division and subtraction of natural \
    numbers and constant leaves not counted. The constants are explicit and not optimized; the \
    depth bound says nothing when log₂ N ≤ 64, and the size bound asks for no more than one leaf \
    when log₂ N < 72. Karchmer and Wigderson state the circuit bound Ω(log² n) as Corollary 4.1 \
    and the n^Ω(log n) lower bound on monotone formula size as Corollary 4.2. The proof of the \
    depth bound follows the route of Raz and McKenzie, §4.1, through query-to-communication \
    lifting, using the library's lifting theorem with the index gadget on 2^(12k) bits for \
    2^k - 1 variables in place of the source's n^20; the players' graphs, which the source does \
    not write out, are this library's. The size bound \
    follows from the depth bound by Spira's balancing of monotone formulas. A matching upper \
    bound on the depth, and the separation of the monotone versions of NC¹ and AC¹ that the \
    paper's introduction draws using it, are in the entry st-connectivity-monotone-separation. \
    Not covered: the directed problem (#890)."

register_result "st-connectivity-monotone-separation" where
  title := "Monotone NC¹ is strictly contained in monotone AC¹: upper bounds for undirected \
    st-connectivity matching Karchmer and Wigderson's depth lower bound"
  topic := "circuit complexity"
  sources := [
    { paper := KarchmerWigderson1990,
      theorem := "Introduction: the upper bound and the separation; Section 4.1: the protocol",
      locator := "journal version, SIAM J. Discrete Math. 3(2), pp. 256 and 260; scan at \
        https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/KW90/KW90.pdf" }
  ]
  theorems := [
    Cslib.Circuits.Monotone.MonotoneNC_one_ssubset_MonotoneAC_one,
    Cslib.Circuits.Monotone.stConnectivityLanguage_mem_MonotoneAC_one,
    Cslib.Circuits.Monotone.stConnectivityLanguage_mem_MonotoneNC_two,
    Cslib.Circuits.Monotone.stConnectivityLanguage_notMem_MonotoneNC_one,
    Cslib.Circuits.Monotone.exists_computes_stConnectivity,
    Cslib.Circuits.Monotone.exists_unbounded_computes_stConnectivity,
    Cslib.Circuits.Monotone.eformulaDepth_stConnectivity_le
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check by reviewer-jetski-a29a-12959-r1 at \
    a1a45084cc, against pp. 255–256 and 259–260 of the journal scan of Karchmer–Wigderson, \
    opening the circuit classes and graph functions the statements name, in \
    https://github.com/cslib-community/cslib-frontier/pull/12959#issuecomment-7538265383. \
    Not a human review."
  scope := "Nonuniform classes of languages over bits, decided at every input length n by \
    circuits of polynomially bounded size: monotone NC^i has AND and OR gates of fan-in two and \
    constants, monotone AC^i has AND and OR gates of any fan-in, and the depth is at most a \
    constant times (⌊log₂ n⌋ + 1)^i, every gate counted. The language stConnectivityLanguage has \
    at length C(N, 2), N ≥ 2, one bit for each unordered pair of the N vertices, and accepts \
    when the second vertex is reachable from the first; it rejects every word of other lengths. \
    It lies in monotone AC^1 and monotone NC^2 and not in monotone NC^1, so monotone NC^1 is \
    strictly contained in monotone AC^1. For every s and t among N vertices, with \
    d = ⌈log₂ N⌉: fan-in two circuits of depth at most d(d+1)+1 and at most N² + 2dN³ gates, \
    formulas of depth at most d(d+1)+1 with constants free, and unbounded fan-in circuits of \
    depth at most 2d+1 and at most N² + dN²(N+1) gates. The upper bounds are repeated squaring \
    of the adjacency matrix. The source's introduction states monotone circuits of size \
    O(n² log n) and depth O(log² n). That depth is proved here and that size is not: the \
    fan-in two circuits here have O(N³ log N) gates. Not claimed: the size O(n² log n), \
    uniformity of the circuits, the inclusion of all of monotone AC^1 in monotone NC^2, and \
    the directed problem (#890)."
