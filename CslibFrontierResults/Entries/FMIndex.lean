/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.BurrowsWheeler.BackwardSearch

/-!
# Collected results: FM-index backward search and suffix-array correspondence
-/

register_result "fm-index-backward-search" where
  title := "FM-index backward search correctness, suffix-array correspondence, and oracle query \
    complexity"
  topic := "string algorithms"
  sources := [
    { paper := FerraginaGonzalezNavarroVenturini2008,
      theorem := "Algorithm FM-count (Figure 1)",
      locator := "Section 3.1, Figure 1" },
    { paper := FerraginaManzini2005,
      theorem := "Backward search over the BWT",
      locator := unverified },
    { paper := FerraginaManzini2000,
      theorem := "Opportunistic FM-index backward counting",
      locator := unverified }
  ]
  theorems := [
    Cslib.Algorithms.Lean.BurrowsWheeler.bwtMatrix_terminate_eq_map_rotate,
    Cslib.Algorithms.Lean.BurrowsWheeler.backwardStepWith_spec,
    Cslib.Algorithms.Lean.BurrowsWheeler.backwardSearchWith_terminate_spec,
    Cslib.Algorithms.Lean.BurrowsWheeler.fmBackwardSearch_eq_search,
    Cslib.Algorithms.Lean.BurrowsWheeler.fmBackwardSearch_mem_iff_search,
    Cslib.Algorithms.Lean.BurrowsWheeler.Ico_fmBackwardSearch_eq_Ico_search,
    Cslib.Algorithms.Lean.BurrowsWheeler.fmCount_eq_countP_terminate,
    Cslib.Algorithms.Lean.BurrowsWheeler.fmCount_eq_length_occurrences_of_ne_nil,
    Cslib.Query.countInl_backwardSearchQuery,
    Cslib.Query.countInr_backwardSearchQuery
  ]
  review := .recorded
  scope := "Formalizes FM-index backward search over an arbitrary linearly ordered alphabet α \
    using a computable least sentinel ⊥ : WithBot α (terminate w := w.map (↑·) ++ [⊥]), leaving \
    the existing sentinel-free BurrowsWheeler and SuffixArray APIs untouched. Uses zero-based \
    half-open rank intervals [lo, hi) matching SuffixArray.search in place of the 1-based closed \
    intervals [sp, ep] of FerraginaGonzalezNavarroVenturini2008 (Section 3.1, Figure 1), with \
    unconditional endpoint equality (fmBackwardSearch_eq_search) covering absent and overlong \
    patterns as well as matches, and a \
    shift-by-1 rank correspondence with SuffixArray.search on unterminated w for nonempty \
    patterns. The step theorem backwardStepWith_spec and full specification \
    backwardSearchWith_terminate_spec are parameterized over arbitrary (C, Occ) prefix-count \
    oracles, separating the search logic from direct prefix counting (occ) and leaving \
    compressed wavelet-tree rank structures and Word-RAM time/space bounds out of scope. Query \
    complexity is modeled in FreeM (SumQuery (OccQuery β) (CQuery β)), charging 2 * |p| Occ \
    queries and |p| C queries separately from offline index preprocessing and with zero source \
    text access at query time."
