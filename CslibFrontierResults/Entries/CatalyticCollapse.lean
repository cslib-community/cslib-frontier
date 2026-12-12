/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.CompressOrCompute

/-!
# Collected results: Koucký–Mertz–Pyne–Sami catalytic logspace collapses (`CL = CPrL = CNL = coCNL`)
-/

register_result "kmps-catalytic-logspace-collapse" where
  title := "Catalytic logspace collapses unbounded-error randomized and nondeterministic catalytic \
    logspace (CL = CPrL = CNL = coCNL = CBPL)"
  topic := "space complexity"
  sources := [
    { paper := KouckyMertzPyneSami2025,
      theorem := "Theorems 1–2 (CL = CPrL, CL = CNL = coCNL, and CL = CBPL)",
      locator := "arXiv:2504.08444v1, §1.3 Theorems 1–2 and §2 Definitions 1–4" }
  ]
  theorems := [
    Cslib.Complexity.CatalyticStep.CPrL_subset_CL,
    Cslib.Complexity.CatalyticStep.CL_eq_CPrL,
    Cslib.Complexity.CatalyticStep.CNL_subset_CL,
    Cslib.Complexity.CatalyticStep.CL_eq_CNL,
    Cslib.Complexity.CatalyticStep.coCNL_subset_CL,
    Cslib.Complexity.CatalyticStep.CL_eq_coCNL,
    Cslib.Complexity.CatalyticStep.CNL_eq_coCNL,
    Cslib.Complexity.CatalyticStep.CBPL_subset_CL,
    Cslib.Complexity.CatalyticStep.CL_eq_CBPL
  ]
  corollaries := [
    Cslib.Complexity.CatalyticStep.CL_subset_CPrL,
    Cslib.Complexity.CatalyticStep.CNL_subset_CPrL,
    Cslib.Complexity.CatalyticStep.CBPL_subset_CPrL,
    Cslib.Complexity.CatalyticStep.PL_subset_CPrL
  ]
  review := .recorded
  reviewNote := "Recorded from manual/sources.md and issue #2521 (arXiv:2504.08444v1); awaits \
    independent non-author source check of the preprint PDF."
  scope := "Formalized natively on the Cslib.Complexity.CatalyticStep multi-tape model \
    (CleanInWindow / IsBinaryCatalytic with arbitrary binary initial catalyst, absolute \
    branchwise halting and exact catalyst restoration, and c ≤ 2^s addressability on CNSPACE, \
    coCNSPACE, CBPSPACE, and CPrSPACE). Unification with Cslib.Catalytic.ValidRun is tracked in \
    #12546; KMPS Theorems 3–7, §3.2 catalytic hierarchies, and robust/lossy extensions remain open \
    under #2521."
