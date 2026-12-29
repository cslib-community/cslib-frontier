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
      locator := "Section 3.1, Figure 1, p. 1.12:10; Section 3.2, p. 1.12:11" }
  ]
  theorems := [
    Cslib.Algorithms.Lean.BurrowsWheeler.backwardStepWith_spec,
    Cslib.Algorithms.Lean.BurrowsWheeler.backwardSearchWith_terminate_spec,
    Cslib.Algorithms.Lean.BurrowsWheeler.fmCount_eq_countP_terminate
  ]
  corollaries := [
    Cslib.Algorithms.Lean.BurrowsWheeler.bwtMatrix_terminate_eq_map_rotate,
    Cslib.Algorithms.Lean.BurrowsWheeler.fmBackwardSearch_eq_search,
    Cslib.Algorithms.Lean.BurrowsWheeler.fmCount_eq_length_occurrences_of_ne_nil,
    Cslib.Query.eval_backwardSearchQuery,
    Cslib.Query.countInl_backwardSearchQuery,
    Cslib.Query.countInr_backwardSearchQuery
  ]
  review := .recorded
  scope := "Formalizes FM-index backward search over an arbitrary linearly ordered alphabet α \
    using a computable least sentinel ⊥ : WithBot α (terminate w := w.map (↑·) ++ [⊥]), leaving \
    the existing sentinel-free BurrowsWheeler and SuffixArray APIs untouched; the FM-index and \
    backward search originate with FerraginaManzini2000 and FerraginaManzini2005 (historical \
    credit only; their locators are not verified in sources). Verified locators refer to the \
    published ACM JEA Vol. 13, Art. 1.12 pagination (the authors' / Navarro manuscript copy uses \
    unprefixed pagination, with Figure 1 on p. 9). Uses zero-based half-open rank intervals \
    [lo, hi) matching SuffixArray.search in place of the 1-based closed intervals [sp, ep] of \
    FerraginaGonzalezNavarroVenturini2008 (Section 3.1, Figure 1, p. 1.12:10; Section 3.2, \
    p. 1.12:11), with supporting Section 2.5 matrix correspondence \
    (bwtMatrix_terminate_eq_map_rotate), unconditional endpoint equality \
    (fmBackwardSearch_eq_search) covering absent and overlong patterns as well as matches, and a \
    shift-by-1 rank correspondence with SuffixArray.search on unterminated w for nonempty \
    patterns (fmCount_eq_length_occurrences_of_ne_nil). Unlike Figure 1 (Algorithm FM-count), \
    which stops early as soon as sp > ep and literally writes two C[c] references per iteration \
    (giving <= 2 * |p| Occ queries and <= |p| C queries, i.e., one C lookup per executed \
    iteration when the shared C[c] entry is reused), backwardSearchWith and backwardSearchQuery \
    always fold over all |p| characters with no early exit so absent and overlong patterns still \
    return the exact (lo, lo) insertion point matching SuffixArray.search, performing one C(c) \
    lookup and two Occ(c, _) lookups per step across all |p| steps (exact 2 * |p| Occ queries \
    and |p| C queries). The step theorem backwardStepWith_spec and full specification \
    backwardSearchWith_terminate_spec are parameterized over arbitrary (C, Occ) prefix-count \
    oracles, separating the search logic from direct prefix counting (occ) and leaving compressed \
    wavelet-tree rank structures and Word-RAM time/space bounds out of scope. Query complexity is \
    modeled in FreeM (SumQuery (OccQuery β) (CQuery β)), linked directly to backwardSearchWith by \
    eval_backwardSearchQuery, charging 2 * |p| Occ queries and |p| C queries separately from \
    offline index preprocessing and with zero source text access at query time."
