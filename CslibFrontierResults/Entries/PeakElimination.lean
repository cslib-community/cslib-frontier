/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.AverageCase.PeakElimination

/-!
# Collected results: global peak-elimination code and uniform inversion
-/

register_result "global-peak-elimination-code-and-inverse" where
  title := "Globally injective peak-elimination code with uniform polynomial-time code-only inverse"
  topic := "average-case complexity"
  sources := [
    { paper := AroraBarak07, theorem := "Lemma 15.9 and Chapter 15, Exercise 5",
      locator := "Web draft 2007-01-08: Lemma 15.9, printed p. 275 / PDF p. 291; \
        Ch. 15 Exercise 5, printed p. 279 / PDF p. 295" }
  ]
  theorems := [
    Cslib.Complexity.PeakElimination.exists_peakElimination_code,
    Cslib.Complexity.PeakElimination.exists_compress_inverter
  ]
  scope := "Single distributions μ : PMF (List Bool) on all finite words {0,1}* ordered by length \
    and then lexicographically (Chapter 1, Figure 1.7, indexed by BitString.rankDecode). \
    Polynomial-time computability (GlobalPComp) represents the global cumulative distribution \
    globalCdf μ x = μ({y ≤ x}) as an exact ratio num x / den x of binary polynomial-time natural \
    functions. Dyadic endpoints use the terminating binary expansion (lowerBinaryBit) on the \
    lower side and the non-terminating expansion ending in 1s (upperBinaryBit) on the upper side, \
    so the heavy payload is the exact longest common prefix (heavy_longestCommonPrefix) and its \
    dyadic split point lies strictly inside (a(x), b(x)). The uniform inverter is a single fixed \
    finite-state binary multi-tape Turing machine taking only the code g x as input, running in \
    time and space C * (|x| + 1)^D on every x : List Bool, and halting precisely on Set.range g."
