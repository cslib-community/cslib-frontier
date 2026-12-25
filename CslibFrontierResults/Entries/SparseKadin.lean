/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.BooleanHierarchy.Kadin
import CslibFrontier.Computability.Complexity.Classes.Sparse.Kadin
import CslibFrontier.Computability.Complexity.Classes.Sparse.Meyer

/-!
# Collected results: Kadin's sparse-oracle collapse and Boolean-hierarchy sparse oracle
-/

open Cslib.Complexity in
register_result "kadin-sparse-conp-nps-collapse" where
  title := "Kadin's theorem: sparse S ∈ NP with coNP ⊆ NP^S collapses PH to P^{NP[O(log n)]}"
  topic := "structural complexity"
  sources := [
    { paper := Kadin1989, theorem := unverified, locator := unverified },
    { paper := HemaspaandraOgihara2002, theorem := unverified, locator := unverified }
  ]
  theorems := [
    NPWithOracle_subset_PNPLog_of_sparse,
    SigmaP_two_subset_NPWithOracle_of_coNP_subset,
    PH_eq_PNPLog_of_sparse_of_UNSAT_mem_NPWithOracle,
    PH_eq_PNPLog_of_sparse_of_coNP_subset_NPWithOracle
  ]
  corollaries := [
    UNSAT_mem_NPWithOracle_iff_forall_coNP_subset,
    coNP_encBits_subset_NPWithOracle_iff_UNSAT,
    SigmaP_two_subset_PNPLog_of_sparse,
    PH_subset_PNPLog_of_sparse,
    PH_eq_PNPLog_of_sparse
  ]
  review := .recorded
  reviewNote := "Recorded from repository bibliography without direct inspection of the \
    paywalled JCSS 1989 / Springer 2002 full text; theorem numbers and locators left unverified."
  scope := "For every instance encoding enc : α ↪ List Bool: (1) every sparse S ∈ NP encBits \
    satisfies NPWithOracle S enc ⊆ PNPLog enc via census binary search and offline list-oracle \
    simulation (KadinCensus); (2) for any oracle S, coNP ⊆ NP^S on pair encodings gives \
    SigmaP 2 enc ⊆ NPWithOracle S enc; (3) combining (1)-(2) with closure of PNPLog under \
    complement and PNPLog ⊆ SigmaP 2 ∩ PiP 2 collapses PH enc = PNPLog enc from sparse S ∈ NP \
    with UNSAT = SATᶜ ∈ NPWithOracle S encCNF or equivalently coNP encBits ⊆ NPWithOracle S \
    encBits, without invoking Karp-Lipton. The sparse Turing-complete form (SAT ∈ PWithOracle S \
    encCNF) follows as a corollary."

open Cslib.Complexity in
register_result "kadin-bh-collapse-sparse-oracle" where
  title := "Kadin's sparse oracle from Boolean-hierarchy collapse: coBH k ⊆ BH k implies \
    ∃ S ∈ SPARSE, coNP ⊆ NP^S"
  topic := "structural complexity"
  sources := [
    { paper := Kadin1988, theorem := unverified, locator := unverified }
  ]
  theorems := [
    UNSAT_mem_NPPoly_of_coBH_subset_BH,
    exists_mem_SPARSE_coNP_subset_NPWithOracle_of_coBH_subset_BH
  ]
  corollaries := [
    Cslib.Complexity.NPWithOracle_subset_NPPoly,
    Cslib.Complexity.exists_mem_TALLY_mem_NPWithOracle_of_mem_NPPoly,
    Cslib.Complexity.NPPoly_eq_iUnion_NPWithOracle_SPARSE,
    Cslib.Complexity.NPPoly_eq_iUnion_NPWithOracle_TALLY
  ]
  review := .recorded
  reviewNote := "Recorded from repository bibliography without direct inspection of the \
    paywalled SICOMP 1988 full text; theorem numbers and locators left unverified."
  scope := "If coBH encBits k ⊆ BH encBits k for some k : ℕ, Kadin's easy-hard downward \
    induction yields linear-length advice placing UNSAT ∈ NPPoly encCNF, and encoding the framed \
    advice into adviceTally (NP/poly = NP^TALLY = NP^SPARSE) yields a sparse (in fact tally) \
    oracle S ∈ SPARSE encBits with coNP encB ⊆ NPWithOracle S encB for every instance encoding \
    encB. The sparse oracle S is not claimed to lie in NP or NP^NP (cf. Kadin 1991 erratum), and \
    the deeper Δ₃ᴾ collapse of Wagner and Chang-Kadin is not formalized here."
