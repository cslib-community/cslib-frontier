/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Distributed.LocalGraph.LinialColoring

/-!
# Collected results: Linial `O(Δ²)` coloring and Kuhn–Wattenhofer `(Δ + 1)`-coloring
-/

section
open Cslib.Distributed.LocalGraph

register_result "kuhn-wattenhofer-linial-delta-plus-one-coloring" where
  title := "Linial O(Δ²) coloring and Kuhn–Wattenhofer O(Δ log Δ + log* C) (Δ + 1)-coloring"
  topic := "distributed computing"
  sources := [
    { paper := KuhnWattenhofer2006,
      theorem := "Theorem 5.1 and Corollary 5.2",
      locator := "Section 5, pp. 12–13" },
    { paper := Linial1992,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    linialStepProtocol_run,
    linialColoring_isProperColoring,
    kwDeltaPlusOneRounds_le,
    kwDeltaPlusOneColoring_isProperColoring
  ]
  scope := "Deterministic synchronous broadcast LOCAL vertex-coloring protocols \
    (BroadcastProtocol) on finite simple graphs G : SimpleGraph V ([Fintype V], \
    [DecidableRel G.Adj]) with G.maxDegree ≤ Δ and injective initial node identifiers x : V → ℕ \
    bounded below C. Using Bertrand's postulate (linialPrimeOf) and degree-≤ d polynomial \
    evaluations over ZMod p with Δ * d < p, one round of linialStepProtocol compresses m colors to \
    (linialPrimeOf Δ m)² (≤ 64 * Δ² once m ≤ (4 * Δ + 1)⁵). Iterating for linialRounds C = \
    2 * Nat.logStar C + 4 rounds (linialColoring) yields a proper coloring in < max 1 (64 * Δ²) \
    colors, and iterating kwCompressProtocol from LocalGraph/Coloring.lean for kwPhaseRounds Δ = \
    (Δ + 1) * Nat.clog 2 (64 * Δ² - Δ) rounds produces kwDeltaPlusOneColoring and \
    kwDeltaPlusOneGraphColoring in at most (Δ + 1) * (2 * Nat.clog 2 (Δ + 1) + 7) + \
    2 * Nat.logStar C + 4 rounds (using the Linial1992 cover-free polynomial reduction as \
    summarized in KuhnWattenhofer2006 Section 5). The logarithmic vs iterated-log trade-off and \
    Δ + 1 optimality (Theorem 5.3 / Corollary 5.4), CONGEST message-size constraints, and \
    randomized O(Δ log log n) coloring remain open under #7505."

end
