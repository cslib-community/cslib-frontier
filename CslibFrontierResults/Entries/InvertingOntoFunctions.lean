/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.TFNP.PropositionQ.FewValues
import CslibFrontier.Computability.Complexity.Classes.TFNP.PropositionQ.OneWay

/-! # Fenner, Fortnow, Naik and Rogers: Propositions Q and Q′ -/

register_result "ffnr-q-npmv" where
  title := "Proposition Q holds exactly when total NPMV functions have refinements in PF"
  topic := "structural complexity"
  sources := [
    { paper := FennerFortnowNaikRogers2003, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.propositionQ_iff_NPMV,
    Cslib.Complexity.propositionQ_iff_TFNP_subset_FPSearch
  ]
  review := .recorded
  scope := "Theorem 1, (1) ⇔ (3), of the 6 Nov 1995 version of the paper (the journal version's \
    numbering is not yet checked), stated relative to every oracle language; the source is \
    unrelativized, which is the case of an oracle in P. NPMV is represented by its standard \
    characterization: polynomially balanced relations with graph in NP. The second theorem \
    identifies Q with TFNP ⊆ FPSearch."

register_result "ffnr-q-prime-characterizations" where
  title := "Characterizations of Proposition Q′: total NPbV functions and P-separability of \
    disjoint coNP pairs"
  topic := "structural complexity"
  sources := [
    { paper := FennerFortnowNaikRogers2003, theorem := unverified, locator := unverified },
    { paper := FortnowRogers1994, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.propositionQ'_iff_NPbV,
    Cslib.Complexity.propositionQ'_iff_separable,
    Cslib.Complexity.propositionQ'_iff_TFNP,
    Cslib.Complexity.PWithOracle_eq_NPWithOracle_inter_coNPWithOracle_of_propositionQ'
  ]
  review := .recorded
  scope := "Theorem 3, (1) ⇔ (3) and (1) ⇔ (7) (the latter due to Fortnow and Rogers), and \
    Proposition 9 (i), of the 6 Nov 1995 version of the paper (the journal version's numbering \
    is not yet checked), stated relative to every oracle language; the source is unrelativized, \
    which is the case of an oracle in P. The first bit of a word is its prefix of length at most \
    one, so an empty accepting computation or solution has the empty first bit; the source does \
    not consider empty ones."

register_result "ffnr-q-prime-npsv" where
  title := "Under Proposition Q′, total single-valued NP functions are computable in polynomial \
    time"
  topic := "structural complexity"
  sources := [
    { paper := FennerFortnowNaikRogers2003, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.PropositionQ'.polyTimeSelectable_of_NPSV
  ]
  review := .recorded
  scope := "Lemma 8 of the 6 Nov 1995 version of the paper (the journal version's numbering is \
    not yet checked), stated relative to every oracle language; the source is unrelativized, \
    which is the case of an oracle in P."

register_result "ffnr-npmv-tfnp-refinements" where
  title := "Refinements of total NPMV functions in TFNP lie between Q and Q′; graphs in P give \
    P = NP"
  topic := "structural complexity"
  sources := [
    { paper := FennerFortnowNaikRogers2003, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.PropositionQ.exists_TFNP_refinement,
    Cslib.Complexity.propositionQ'_of_exists_TFNP_refinement,
    Cslib.Complexity.PWithOracle_eq_NPWithOracle_of_graph_mem_PWithOracle
  ]
  review := .recorded
  scope := "Theorem 5 (i) and (ii) and Proposition 4 of the 6 Nov 1995 version of the paper (the \
    journal version's numbering is not yet checked), stated relative to every oracle language; \
    the source is unrelativized, which is the case of an oracle in P. A refinement in TFNP is a \
    total relation in TFNP contained in the given one."

register_result "ffnr-one-bit-many-bits" where
  title := "Under Q′, total NP functions with a bounded number of values have refinements in PF"
  topic := "structural complexity"
  sources := [
    { paper := FennerFortnowNaikRogers2003, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.PropositionQ'.polyTimeSelectable_of_NPkV,
    Cslib.Complexity.propositionQ'_iff_NPkV
  ]
  review := .recorded
  scope := "Theorem 7 of the 6 Nov 1995 version of the paper (the journal version's numbering is \
    not yet checked), stated relative to every oracle language; the source is unrelativized, \
    which is the case of an oracle in P. The source states the equivalence for all k ≥ 0; it is \
    stated here for k ≥ 2, and for every k only the implication from Q′, because a total NPbV \
    function may have two values."

register_result "ffnr-q-prime-no-one-way-permutations" where
  title := "Under Q′ there are no one-way permutations"
  topic := "structural complexity"
  sources := [
    { paper := FennerFortnowNaikRogers2003, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.PropositionQ'.not_oneWayPermutation
  ]
  review := .recorded
  scope := "Proposition 9 (ii) of the 6 Nov 1995 version of the paper, for Q′ relative to an \
    oracle in P (which includes the unrelativized statement) and the library's one-way \
    permutations (negligible inversion against uniform PPT inverters); the source does not fix \
    the notion, and the proof gives a deterministic polynomial-time inverse."
