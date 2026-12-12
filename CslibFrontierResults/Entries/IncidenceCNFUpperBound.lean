/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.UpperBound

/-!
# Collected results: a `2 ^ O(√N)` syntactically multilinear circuit for the incidence-graph 2-CNF
-/

register_result "incidence-cnf-sml-upper-bound" where
  title := "A 2^O(√N) syntactically multilinear circuit for the incidence-graph monotone 2-CNF"
  topic := "circuit complexity"
  sources := [
    { paper := Anonymous2026MonotoneCNF, theorem := "Remark 20",
      locator := "multilinear-circuit-lower-bound.tex at 3ab2d8e0feb3883882cebdb79134efc65a828544, \
        Section 12, Remark 20 (with Equation (4) of Section 3 and the prefix simulation of \
        Section 10.1)" }
  ]
  theorems := [Cslib.Circuits.IncidenceCNF.exists_size_le_of_isSyntacticallyMultilinear]
  review := .agentReviewed
  reviewNote := "reviewer-neon-6a8b-pr9611 checked Remark 20, Section 1, Section 3 and \
    Section 10.1 of multilinear-circuit-lower-bound.tex at 3ab2d8e against \
    Circuit.IsSyntacticallyMultilinear, Circuit.ComputesMultilinear, Circuit.size, \
    IncidenceCNF.H, IncidenceCNF.P, IncidenceCNF.fn and Formula.DecomposesOver in \
    https://github.com/cslib-community/cslib-frontier/pull/9611#issuecomment-7296521513."
  scope := "Over every commutative ring and for every n, some syntactically multilinear binary \
    arithmetic circuit (gates add, mul and constants; every multiplication has arguments on \
    disjoint inputs) computes the multilinear representative P_n of the incidence-graph 2-CNF H_n \
    on N = n + n(n-1)/2 bits with at most 2^n (5N + 3) gates, which is 2^O(√N) since \
    n ≤ √(2N). Sizes count gates where the remark counts wires; with fan-in at most two they \
    differ by at most a factor of two. The circuit is a formula adding up, over the 2^n vertex \
    sets, products of one factor per input, read off the value of P_n at every point; the \
    remark's O(2^n N)-edge deterministic, parity and algebraic read-once branching programs and \
    its route through the prefix simulation of Section 10.1 are not formalized. \
    le_half_of_rpow_le_size, an original corollary in the same module, deduces that a \
    2^(N^δ) lower bound for every large n, the form of Theorem 1, has δ ≤ 1/2."
