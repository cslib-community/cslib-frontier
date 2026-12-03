/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Monotone.STConnectivity

/-!
# Collected results: monotone depth of st-connectivity
-/

register_result "st-connectivity-monotone-depth" where
  title := "Karchmer and Wigderson: monotone formulas and circuits for undirected \
    st-connectivity need depth Ω(log² N)"
  topic := "circuit complexity"
  sources := [
    { paper := KarchmerWigderson1990, theorem := unverified,
      locator := "journal version, SIAM J. Discrete Math. 3(2), pp. 255–265: abstract only" },
    { paper := RazMcKenzie1997, theorem := "Section 4.1, lower bound for st-connectivity",
      locator := "conference version, §4.1, p. 239 (a sketch of the proof route)" }
  ]
  theorems := [
    Cslib.Circuits.Monotone.sq_log_le_mul_eformulaDepth_stConnectivity_add,
    Cslib.Circuits.Monotone.sq_log_le_mul_depthWith_add_of_computes_stConnectivity
  ]
  scope := "For distinct vertices s and t of an undirected simple graph on N vertices, s and t \
    included, with one input bit for each unordered pair of distinct vertices: every monotone \
    formula (first theorem), and every monotone circuit (second theorem), computing whether t is \
    reachable from s has depth d with (log₂ N)² ≤ 128 d + 4096, log₂ rounded down, over AND and \
    OR gates of fan-in two with free constants. The constants are explicit and not optimized, and \
    the bound says nothing when log₂ N ≤ 64. The abstract of Karchmer and Wigderson states the \
    circuit bound Ω(log² n); the rest of that paper was not consulted. The proof follows the \
    route of Raz and McKenzie, §4.1, through query-to-communication lifting, using the library's \
    lifting theorem with the index gadget on 2^(12k) bits for 2^k - 1 variables in place of the \
    source's n^20; the players' graphs, which the source does not write out, are this library's. \
    Not covered: the consequence that monotone formulas have size N^Ω(log N), a matching upper \
    bound on the depth, and the directed problem (#890)."
