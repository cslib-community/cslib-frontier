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
    { paper := FennerFortnowNaikRogers2003, theorem := "Theorem 1, (1) ⇔ (3)",
      locator := "6 Nov 1995 preliminary version (On Inverting Onto Functions), §3, p. 4" }
  ]
  theorems := [
    Cslib.Complexity.propositionQ_iff_NPMV,
    Cslib.Complexity.propositionQ_iff_TFNP_subset_FPSearch
  ]
  review := .agentReviewed
  reviewNote := "Independent source check on PR #12795 (issuecomment-7531124242) against the \
    6 Nov 1995 preliminary version."
  scope := "Stated relative to every oracle language; the source is unrelativized, which is the \
    case of an oracle in P. NPMV is represented by its standard characterization: polynomially \
    balanced relations with graph in NP. The second theorem identifies Q with TFNP ⊆ FPSearch. \
    Numbering follows the 6 Nov 1995 preliminary version; in the 2003 journal version this is \
    Theorem 2."

register_result "ffnr-q-prime-characterizations" where
  title := "Characterizations of Proposition Q′: total NPbV functions and P-separability of \
    disjoint coNP pairs"
  topic := "structural complexity"
  sources := [
    { paper := FennerFortnowNaikRogers2003,
      theorem := "Theorem 3, (1) ⇔ (3) and (1) ⇔ (7); Proposition 9 (i)",
      locator := "6 Nov 1995 preliminary version (On Inverting Onto Functions), §3, p. 5 and \
        §5, p. 8" }
  ]
  theorems := [
    Cslib.Complexity.propositionQ'_iff_NPbV,
    Cslib.Complexity.propositionQ'_iff_separable,
    Cslib.Complexity.propositionQ'_iff_TFNP,
    Cslib.Complexity.PWithOracle_eq_NPWithOracle_inter_coNPWithOracle_of_propositionQ'
  ]
  review := .agentReviewed
  reviewNote := "Independent source check on PR #12795 (issuecomment-7531124242) against the \
    6 Nov 1995 preliminary version."
  scope := "Stated relative to every oracle language; the source is unrelativized, which is the \
    case of an oracle in P. Theorem 3 (7) is credited there to Fortnow and Rogers \
    (FortnowRogers1994). The first bit of a word is its prefix of length at most one, so an \
    empty accepting computation or solution has the empty first bit; the source does not \
    consider empty ones. Numbering follows the 6 Nov 1995 preliminary version; in the 2003 \
    journal version Theorem 3 is Theorem 4."
