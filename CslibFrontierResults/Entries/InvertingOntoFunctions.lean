/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.TFNP.PropositionQ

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
