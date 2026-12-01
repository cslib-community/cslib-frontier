/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.ENPLinearSize

/-! # `E ^ NP` does not have linear-size circuits -/

register_result "enp-not-in-size-linear" where
  title := "E^NP does not have linear-size circuits (Corollary C.1)"
  topic := "circuit complexity"
  sources := [
    { paper := OpenAI2026ETH, theorem := "Corollary C.1",
      locator := "Appendix C.1, p. 51 of the manuscript revised 25 October 2026 (`paper.pdf` of \
        openai/math, MD5 9f37ecb9…)" },
    { paper := Williams2010, theorem := "Theorem 6.1",
      locator := "author's full version dated May 4, 2010, printed pp. 20–21 (proof sketch); the \
        corollary applies it to the subexponential-time k-SAT algorithm of the manuscript" }
  ]
  theorems := [Cslib.Complexity.exists_mem_ENP_forall_not_mem_SIZE_linear]
  corollaries := [Cslib.Complexity.exists_mem_ENP_forall_exists_hard_length]
  scope := "One language L in E^NP (deterministic exponential time 2^O(n) with an NP oracle, \
    queries of exponential length allowed), fixed before the constant C, such that for every C \
    no family of fan-in-two De Morgan circuits (constants, NOT, AND, OR; size is the number of \
    gates) with at most C·n + C gates decides L at every input length n. Circuits are nonuniform. \
    The manuscript defines SIZE(O(n)) as nonuniform circuits with O(n) bounded-fan-in AND, OR \
    and NOT gates, which is the same class up to the constant. The statement has no hypotheses; \
    its proof uses CountingNativeEndpoint.decidableInSubexpTime_KSAT, proved in the library from \
    the interpolation-scale counting bound of Sections 3–6 and Appendices A–B of the manuscript \
    (not the sharper Appendix D runtime of its Theorem 1.1), which has not been peer reviewed. \
    The proof decodes the multi-tape tableau directly (Williams sketches a single-tape \
    tableau). Corollary 1.4 (n·√log n gates) is not covered."
