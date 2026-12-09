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

register_result "ffnr-q-prime-npsv" where
  title := "Under Proposition Q′, total single-valued NP functions are computable in polynomial \
    time"
  topic := "structural complexity"
  sources := [
    { paper := FennerFortnowNaikRogers2003, theorem := "Lemma 8",
      locator := "6 Nov 1995 preliminary version (On Inverting Onto Functions), \
        §4, p. 6; proof in \
        Appendix B, p. 14" }
  ]
  theorems := [
    Cslib.Complexity.PropositionQ'.polyTimeSelectable_of_NPSV
  ]
  review := .agentReviewed
  reviewNote := "Independent source check on PR #12802 (issuecomment-7535273028) against the \
    6 Nov 1995 preliminary version."
  scope := "Stated relative to every oracle language; the source is unrelativized, which is the \
    case of an oracle in P. Numbering follows the 6 Nov 1995 preliminary version."

register_result "ffnr-npmv-tfnp-refinements" where
  title := "Refinements of total NPMV functions in TFNP lie between Q and Q′; graphs in P give \
    P = NP"
  topic := "structural complexity"
  sources := [
    { paper := FennerFortnowNaikRogers2003, theorem := "Theorem 5 (i), (ii); Proposition 4",
      locator := "6 Nov 1995 preliminary version (On Inverting Onto Functions), \
        §3, pp. 5–6" }
  ]
  theorems := [
    Cslib.Complexity.PropositionQ.exists_TFNP_refinement,
    Cslib.Complexity.propositionQ'_of_exists_TFNP_refinement,
    Cslib.Complexity.PWithOracle_eq_NPWithOracle_of_graph_mem_PWithOracle
  ]
  review := .agentReviewed
  reviewNote := "Independent source check on PR #12802 (issuecomment-7535273028) against the \
    6 Nov 1995 preliminary version."
  scope := "Stated relative to every oracle language; the source is unrelativized, which is the \
    case of an oracle in P. A refinement in TFNP is a total relation in TFNP contained in the \
    given one. Numbering follows the 6 Nov 1995 preliminary version."

register_result "ffnr-one-bit-many-bits" where
  title := "Under Q′, total NP functions with a bounded number of values have refinements in PF"
  topic := "structural complexity"
  sources := [
    { paper := FennerFortnowNaikRogers2003, theorem := "Theorem 7, with Theorem 3, (1) ⇔ (3)",
      locator := "6 Nov 1995 preliminary version (On Inverting Onto Functions), \
        §4, pp. 6–8; Theorem 3 in §3, p. 5" }
  ]
  theorems := [
    Cslib.Complexity.PropositionQ'.polyTimeSelectable_of_NPkV,
    Cslib.Complexity.propositionQ'_iff_NPkV
  ]
  review := .agentReviewed
  reviewNote := "Independent source check on PR #12802 (issuecomment-7535273028) against the \
    6 Nov 1995 preliminary version."
  scope := "Stated relative to every oracle language; the source is unrelativized, which is the \
    case of an oracle in P. The equivalence with Q′ combines Theorem 7 with Theorem 3, \
    (1) ⇔ (3) (Q′ iff NPbV_t ⊆c PF). The source states the equivalence for all k ≥ 0; it is \
    stated here for k ≥ 2, and for every k only the implication from Q′, because a total NPbV \
    function may have two values. Numbering follows the 6 Nov 1995 preliminary version."

register_result "ffnr-q-prime-no-one-way-permutations" where
  title := "Under Q′ there are no one-way permutations"
  topic := "structural complexity"
  sources := [
    { paper := FennerFortnowNaikRogers2003, theorem := "Proposition 9 (ii)",
      locator := "6 Nov 1995 preliminary version (On Inverting Onto Functions), \
        §5, p. 8" }
  ]
  theorems := [
    Cslib.Complexity.PropositionQ'.not_oneWayPermutation
  ]
  review := .agentReviewed
  reviewNote := "Independent source check on PR #12802 (issuecomment-7535273028) against the \
    6 Nov 1995 preliminary version."
  scope := "For Q′ relative to an oracle in P (which includes the unrelativized statement) and \
    the library's cryptographic one-way permutations (negligible inversion against uniform PPT \
    inverters). The source's §1 (p. 1) defines one-way functions in the worst case (one-to-one, \
    honest, not invertible in polynomial time), and Proposition 9 (ii) does not restate the \
    notion; refuting the cryptographic notion is the weaker statement, although the proof gives \
    a deterministic polynomial-time inverse, which also refutes the worst-case notion. The \
    library has no worst-case notion of one-way permutation. Numbering follows the 6 Nov 1995 \
    preliminary version."
