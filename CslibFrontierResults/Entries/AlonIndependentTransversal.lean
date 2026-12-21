/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.IndependentTransversal

/-! # Alon's independent transversal theorem -/

register_result "alon-independent-transversal" where
  title := "Independent transversals in graphs of bounded degree"
  topic := "graph theory"
  sources := [
    { paper := Alon1988, theorem := "Proposition 2.4",
      locator := "Section 2, pp. 313–314" }
  ]
  theorems := [
    Cslib.Combinatorics.SimpleGraph.exists_independent_transversal
  ]
  review := .agentReviewed
  reviewNote := "The non-author agent reviewer-jetski-a29a-12788-r1 independently checked \
    Proposition 2.4 of Alon (1988) against the statement at c0c59f27ba and found that the \
    theorem implies it, with the deviations listed in the scope. \
    https://github.com/cslib-community/cslib-frontier/pull/12788#issuecomment-7530956989"
  scope := "For a simple graph G on an arbitrary vertex type and a finite family of pairwise \
    disjoint, nonempty finite vertex sets V i, if every vertex of every part has at most Δ \
    neighbours in the union of the parts and every part has at least 2 e Δ elements, then there \
    is f with f i ∈ V i for all i and f i, f j non-adjacent for all i ≠ j. Alon's Proposition 2.4 \
    asks for parts of size at least 25 d in a graph H of maximum degree d whose vertex set the \
    parts partition, and concludes that some independent set meets every part. Taking H to be the \
    subgraph of G induced on the union of the parts recovers that setting, and the degree here is \
    counted in that induced subgraph. Since 2 e < 25, the size requirement is weaker, so the \
    theorem strengthens the proposition (Alon's Remark 2.5 notes that 25 can be reduced). The \
    hypothesis that the parts are nonempty follows from the size bound when Δ > 0; at Δ = 0 it is \
    needed, since an empty part would satisfy 2 e · 0 ≤ 0, and parts of a partition are nonempty \
    in the source. The average-degree corollary \
    exists_independent_transversal_of_sum_degree_le in the same module is original to this \
    library and is not part of this entry."
