/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.AlmostEntropicCone

/-! # Collected results: Closed convex cone and non-polyhedrality of `AlmostEntropicCone` -/

open Cslib.Probability.PMF in
register_result "almost-entropic-cone-convex" where
  title := "The almost-entropic cone is a closed convex cone"
  topic := "probability"
  sources := [
    { paper := ZhangYeung1997, theorem := unverified, locator := unverified },
    { paper := ZhangYeung1998,
      theorem := "Section I (p. 1442) and Section IV, Lemma 3 (p. 1448, restating [39] that \
        closure(Γ*_n) is closed under addition and positive scaling)",
      locator := "IEEE Trans. Inform. Theory 44(4), 1998, 1440–1452 (Cornell PDF, \
        SHA-256 4f61aae8), §I p. 1442 and §IV Lemma 3 p. 1448" },
    { paper := MatusCsirmaz2016,
      theorem := "Section 1 (cl(H^N_ent) is a convex cone, citing [44, Theorem 1])",
      locator := "arXiv:1310.5957v1 (SHA-256 55905b24), §1, p. 1" }
  ]
  theorems := [
    entropicRegion_add_mem,
    almostEntropicCone_add_mem,
    almostEntropicCone_smul_mem,
    convex_almostEntropicCone
  ]
  corollaries := [
    zero_mem_entropicRegion,
    entropicRegion_nsmul_mem,
    almostEntropicCone_zero_mem
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent primary-source statement check posted at \
    https://github.com/cslib-community/cslib-frontier/pull/11746#issuecomment-7461415554 \
    verified mathematical faithfulness against ZhangYeung1998 (Cornell PDF, SHA-256 4f61aae8, \
    §I p. 1442 and §IV Lemma 3 p. 1448) and MatusCsirmaz2016 (arXiv:1310.5957v1, SHA-256 \
    55905b24, §1 p. 1); paywalled ZhangYeung1997 IEEE TIT PDF remains unverified directly."
  scope := "Finite-alphabet random variables modeled as PMF (∀ i : Fin n, α i), matching \
    MatusCsirmaz2016 §1 p. 1 verbatim. Proves EntropicRegion n contains 0 and is closed under \
    addition and ℕ-scaling, and AlmostEntropicCone n = closure (EntropicRegion n) is closed \
    under addition and nonnegative real scalar multiplication (hence Convex ℝ)."

open Cslib.Probability.PMF in
register_result "almost-entropic-cone-non-polyhedral" where
  title := "Matúš's non-polyhedrality theorem: the almost-entropic cone is not polyhedral \
    for n ≥ 4"
  topic := "probability"
  sources := [
    { paper := Matus2007, theorem := unverified, locator := unverified },
    { paper := DoughertyFreilingZeger2011,
      theorem := "Section IX (p. 20, citing Matúš's proof that closure(Γ*_4) is not polyhedral)",
      locator := "arXiv:1104.3602v1 (SHA-256 0e46a170), §IX, p. 20" },
    { paper := MatusCsirmaz2016,
      theorem := "Section 1 (p. 2, cl(H^N_ent) is not polyhedral, citing [35])",
      locator := "arXiv:1310.5957v1 (SHA-256 55905b24), §1, p. 2" }
  ]
  theorems := [
    exists_polymatroid_not_almostEntropic_of_finset,
    almostEntropicCone_not_polyhedral,
    entropicRegion_not_polyhedral
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent primary-source statement check posted at \
    https://github.com/cslib-community/cslib-frontier/pull/11746#issuecomment-7461415554 \
    verified mathematical faithfulness against DoughertyFreilingZeger2011 (arXiv:1104.3602v1, \
    SHA-256 0e46a170, §IX p. 20) and MatusCsirmaz2016 (arXiv:1310.5957v1, SHA-256 55905b24, \
    §1 p. 2); paywalled Matus2007 IEEE ISIT PDF remains unverified directly."
  scope := "Finite-alphabet random variables over Cslib.Probability.PMF for all n ≥ 4. Proves \
    that for every finite family of valid linear information inequalities on AlmostEntropicCone n \
    there exists a Shannon polymatroid satisfying all of them yet outside AlmostEntropicCone n \
    (hence neither AlmostEntropicCone n nor EntropicRegion n is a finite intersection of closed \
    affine half-spaces). The proof pairs matusFirst_ineq_almostEntropic with the explicit i.i.d. \
    Bernoulli(p) tuple (X, Y, X ∧ Y, X ∨ Y) as p → 0⁺ rather than Matúš's adhesive-pasting \
    convolution construction."
