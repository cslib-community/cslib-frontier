/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Monotone.STConnectivity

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
    follows from the depth bound by Spira's balancing of monotone formulas. Not covered: a \
    matching upper bound on the depth, the separation of the monotone versions of NC¹ and AC¹ \
    that the paper's introduction draws using it, and the directed problem (#890)."
