/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.MinCC.Reduction

/-! # Combinatorial reduction from Vertex Cover to deterministic communication complexity -/

register_result "mincc-vertex-cover-combinatorial-reduction" where
  title := "Combinatorial reduction from Vertex Cover to deterministic communication complexity"
  topic := "communication complexity"
  sources := [
    { paper := HiraharaIlangoLoff2025, theorem := unverified, locator := unverified },
    { paper := JiangRavikumar1993, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.MinCC.exists_trueCover_le_two_pow_pred,
    Cslib.Complexity.MinCC.ecomplexityFun_reducedMatrix_le_of_cover,
    Cslib.Complexity.MinCC.exists_cover_of_ecomplexityFun_reducedMatrix_le,
    Cslib.Complexity.MinCC.ecomplexityFun_reducedMatrix_le_iff
  ]
  review := .recorded
  scope := "Combinatorial reduction step toward NP-hardness of deterministic communication \
    complexity (MinCC): for every simple graph (n, E) (ValidEdgeList n E) and budget k ≤ n, \
    constructs the explicit Boolean matrix reducedMatrix n E k and threshold \
    reducedDepth n E.length = Nat.clog 2 (n + 4 * E.length + 1) + 2 such that \
    Protocol.ecomplexityFun (reducedMatrix n E k) ≤ reducedDepth n E.length iff (n, E) admits a \
    vertex cover of size ≤ k. This entry is the combinatorial step; the polynomial-time \
    reduction and NP-completeness of the encoded problem are the entry mincc-np-complete."
