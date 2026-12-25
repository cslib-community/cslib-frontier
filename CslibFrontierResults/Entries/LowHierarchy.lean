/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.PH.LowHierarchy

/-!
# Low and high hierarchies in NP
-/

register_result "low-high-hierarchy-np" where
  title := "Schöning's low and high hierarchies in NP: base levels, monotonicity, and collapse"
  topic := "structural complexity"
  sources := [
    { paper := Schoening1983, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.LowP_mono,
    Cslib.Complexity.HighP_mono,
    Cslib.Complexity.LowP_zero,
    Cslib.Complexity.LowP_one,
    Cslib.Complexity.mem_HighP_zero_iff_SAT_mem_PWithOracle,
    Cslib.Complexity.NPComplete.mem_HighP_zero,
    Cslib.Complexity.PH_eq_SigmaP_of_mem_LowP_inter_HighP,
    Cslib.Complexity.disjoint_LowP_HighP_iff,
    Cslib.Complexity.LowP_eq_NP_iff,
    Cslib.Complexity.HighP_eq_NP_iff
  ]
  review := .recorded
  reviewNote := "Citation metadata recorded from LowHierarchy.lean; primary Schoening1983 JCSS \
    27(1) theorem numbers and page locators not yet checked on disk."
  scope := "Defines LowP k = {A ∈ NP encBits | SigmaPWithOracle A k encBits ⊆ SigmaP k encBits} \
    and HighP k = {A ∈ NP encBits | SigmaP (k + 1) encBits ⊆ SigmaPWithOracle A k encBits} on \
    raw bit-string oracle languages using the native strict polynomial-time oracle multi-tape TM \
    model. Establishes monotonicity, LowP 0 = P, LowP 1 = NP ∩ coNP, HighP 0 = {A ∈ NP | SAT ∈ \
    P^A} (containing all NP-complete languages), arbitrary-encoding transfer, and the exact \
    equivalences between PH = Σₖ, non-disjointness of LowP k and HighP k, LowP k = NP, and \
    HighP k = NP."

register_result "ko-schoening-sparse-ppoly-low" where
  title := "Ko–Schöning lowness: sparse NP sets lie in Low₂ and NP ∩ P/poly lies in Low₃"
  topic := "structural complexity"
  sources := [
    { paper := KoSchoening1985, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.NP_inter_SPARSE_subset_LowP_two,
    Cslib.Complexity.NP_inter_PPolyOn_subset_LowP_three
  ]
  review := .recorded
  reviewNote := "Citation metadata recorded from LowHierarchy.lean; primary KoSchoening1985 SICOMP \
    14(1) theorem numbers and page locators not yet checked on disk."
  scope := "Proves NP encBits ∩ SPARSE encBits ⊆ LowP 2 (replacing a sparse NP oracle by a \
    guessed certified listing of all short members checked universally) and NP encBits ∩ PPolyOn \
    encBits ⊆ LowP 3 (replacing a P/poly NP oracle by guessed circuit advice certified in Π₂ and \
    replaying the oracle machine in Σ₃)."

register_result "schoening-coam-graph-isomorphism-low-two" where
  title := "Schöning's lowness theorem: NP ∩ coAM ⊆ Low₂ and Graph Isomorphism lies in Low₂"
  topic := "structural complexity"
  sources := [
    { paper := Schoening1988, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.NPWithOracle_subset_AM_of_mem_NP_of_mem_coAM,
    Cslib.Complexity.NP_inter_coAM_subset_LowP_two,
    Cslib.Complexity.image_GraphIsomorphism_mem_LowP_two
  ]
  review := .recorded
  reviewNote := "Citation metadata recorded from LowHierarchy.lean; primary Schoening1988 JCSS \
    37(3) theorem numbers and page locators not yet checked on disk."
  scope := "Proves NP^A ⊆ AM for every A ∈ NP encBits ∩ coAM encBits and every instance encoding, \
    deducing NP encBits ∩ coAM encBits ⊆ LowP 2 via AM ⊆ Π₂. Combining GraphIsomorphism ∈ NP and \
    GraphNonIsomorphism ∈ AM through a polynomial-time decoder for encGraphIsomorphism yields \
    encGraphIsomorphism '' GraphIsomorphism ∈ LowP 2."
