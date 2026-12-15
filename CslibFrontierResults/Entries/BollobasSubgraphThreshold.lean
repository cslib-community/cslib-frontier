/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Tim Huber
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Probability.Combinatorics.BinomialRandomGraph.SubgraphThreshold

/-!
# Collected results: Bollobás's small-subgraph threshold theorem
-/

register_result "bollobas-subgraph-threshold" where
  title := "Bollobás's small-subgraph threshold theorem in binomial random graphs"
  topic := "probability"
  sources := [
    { paper := FriezeKaronski2016,
      theorem := "Theorem 5.3",
      locator := "Chapter 5, Section 5.1, Theorem 5.3 (Small Subgraphs: Thresholds)" }
  ]
  theorems := [
    SimpleGraph.tendsto_binomialRandom_real_isContained_threshold,
    SimpleGraph.tendsto_isContained_zero,
    SimpleGraph.tendsto_isContained_one
  ]
  review := .recorded
  scope := "For any finite simple graph H : SimpleGraph W ([Finite W]) and edge-probability \
    sequence p : ℕ → unitInterval, proves both halves of Bollobás's small-subgraph threshold \
    in G(Fin n, p n): the 0-statement if some nonempty-edge subgraph J of H satisfies \
    n ^ v(J) * p(n) ^ e(J) → 0, and the 1-statement if every nonempty-edge subgraph J of H \
    satisfies n ^ v(J) * p(n) ^ e(J) → ∞ (equivalent to the maximum-density form \
    p(n) ≪ n ^ (-1 / m(H)) and p(n) ≫ n ^ (-1 / m(H)) when H has at least one edge). \
    Edgeless boundary (H.edgeSet = ∅): no subgraph J has J.edgeSet.Nonempty, so the \
    0-statement hypothesis is false (vacuously true) and the 1-statement holds with \
    probability 1 for all n ≥ |W| since ⊥ ⊑ G whenever |W| ≤ n. \
    AlonSpencer2016 §4.4 Theorem 4.4.2 covers the balanced-graph special case; print/PDF \
    pagination in FriezeKaronski2016 (Theorem 5.3, §5.1) and the exact theorem number in \
    JansonLuczakRucinski2000 (Chapter 3) await direct PDF inspection."
