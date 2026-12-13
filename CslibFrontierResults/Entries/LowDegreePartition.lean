/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.Digraph.LowDegreePartition

/-! # Low-degree layered DAG partitioning via edge-subdivision cables -/

register_result "shalunov-low-degree-dag-partition" where
  title := "Low-degree layered DAG partition via edge-subdivision cables (combinatorial bounds)"
  topic := "combinatorics"
  sources := [
    { paper := Shalunov2026,
      theorem := "Lemma 5 and Lemma 15 (combinatorial clauses 1–3 only)",
      locator := "LIPIcs.CCC.2026.3 (published HTML), §1 (Lemma 5) and §3 (Lemma 15, §§3.1–3.2)" }
  ]
  theorems := [
    Digraph.exists_lowDegree_dag_partition_two,
    Digraph.exists_lowDegree_dag_partition
  ]
  corollaries := [
    Digraph.cableNumLayers_le,
    Digraph.cableNumLayers_sub_one_lt,
    Digraph.cableNumLayers_eq
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent reviewer-neon-6a8b-pr9330 checked Shalunov2026 \
    (published Dagstuhl LIPIcs HTML LIPIcs.CCC.2026.3.html, SHA-256 \
    f3ff8c4cec12b7fc50a0008e1fbe0ca44cdecf93df11c04fc5abceee0614b616, §§1–3: Lemma 5, §2 \
    definitions, Lemma 15, §§3.1–3.2) against exists_lowDegree_dag_partition_two, \
    exists_lowDegree_dag_partition, quotientDigraph, IsSingleSubdivision, IsSubdivision, \
    initBlockSize, cableNumLayers, Digraph.inDegree, Relation.Acyclic, and Cslib.LayeredDigraph \
    in https://github.com/cslib-community/cslib-frontier/pull/9330."
  scope := "Purely combinatorial digraph formalization over Mathlib's Digraph, Relation.Acyclic, \
    and Cslib.LayeredDigraph: covers all clauses of [Shalunov2026] §1 Lemma 5 \
    (exists_lowDegree_dag_partition_two) and the three combinatorial partition clauses of §3 \
    Lemma 15 (exists_lowDegree_dag_partition), making no O(log s)-space computability claim \
    (deliberate combinatorial boundary of Foundations/Combinatorics/Digraph). Uses the exact \
    integer-rounded layer count cableNumLayers s d d' b = ⌈s / ⌊(d' - 1) * b / d⌋⌉ produced by \
    §3.1, bridged to (d / (d' - 1)) * (s / b) under divisibility (cableNumLayers_sub_one_lt, \
    cableNumLayers_eq) and 2 * d * s / ((d' - 1) * b) + 1 unconditionally (cableNumLayers_le). \
    Slightly generalizes d > 1 to 0 < d and drops b ≤ s."
