/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.FirstOrder.Locality.BoundedDegree

/-! # Collected results: bounded-degree locality and BNDP -/

register_result "locality-bounded-degree-bndp" where
  title := "Hanf-to-Gaifman locality rank bound and BNDP for Gaifman-local and FO queries"
  topic := "descriptive complexity"
  sources := [
    { paper := Libkin2004,
      theorem := "Definitions 4.6–4.7, Theorem 4.11, Definitions 4.14–4.16, Lemma 4.15, \
        Theorem 4.17, Claim 4.18, and Corollary 4.19",
      locator := "Chapter 4, §§4.3–4.4, printed pp. 47–48, 51, 55–57 / PDF pp. 59–60, 63, \
        67–69" }
  ]
  theorems := [
    Cslib.Logic.FO.Locality.IsHanfLocalAt.isGaifmanLocalAt,
    Cslib.Logic.FO.Locality.gaifmanRank_le_of_isHanfLocal,
    Cslib.Logic.FO.Locality.exists_hasBoundedGaifmanDegree_of_relDegree,
    Cslib.Logic.FO.Locality.exists_hasBoundedRelDegree_of_gaifmanDegree,
    Cslib.Logic.FO.Locality.NbhdIso.exists_tupleEquiv,
    Cslib.Logic.FO.Locality.IsGaifmanLocalAt.hasBNDP,
    Cslib.Logic.FO.Locality.IsGaifmanLocal.hasBNDP,
    Cslib.Logic.FO.Locality.Formula.hasBNDP
  ]
  review := .recorded
  reviewNote := "Not yet checked against fmt.pdf directly by a non-author. Locators match \
    results/libkin-2004.md and manual/sources.md (firsthand audit of fmt.pdf on 2026-11-29 UTC)."
  scope := "Finite structures (and finite nonempty structures for IsHanfLocalAt to avoid nullary \
    empty-carrier counterexamples, matching Locality.Hanf). Theorem 4.11 proves \
    IsHanfLocalAt L d Q → IsGaifmanLocalAt L (3 * d + 1) Q and gaifmanRank ≤ 3 * hanfRank + 1 \
    for arbitrary k-ary queries. Lemma 4.15, Theorem 4.17, and hasBNDP_iff_gaifman assume \
    Finite (Σ m, L.Relations m); Corollary 4.19 (Formula.hasBNDP) additionally assumes \
    L.IsRelational. Claim 4.18 (NbhdIso.exists_tupleEquiv) lifts single-point neighborhood \
    isomorphism at radius iterHanfRadius d (k - 1) to a dependent bijection \
    {t : Fin k → M // t i = x} ≃ {t' : Fin k → M // t' i = y} preserving radius-d neighborhood \
    isomorphism of the k-tuples (rather than a single carrier bijection M ≃ M), which suffices \
    for output-degree equality relDeg (Q M) i x = relDeg (Q M) i y and Theorem 4.17."
