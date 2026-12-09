/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.TFNP.PropositionQ.Machines

/-! # Fenner, Fortnow, Naik and Rogers: Q and Q′ for pairs of NP machines -/

register_result "ffnr-q-machine-translations" where
  title := "Q and Q′ as translations between accepting computations of NP machines"
  topic := "structural complexity"
  sources := [
    { paper := FennerFortnowNaikRogers2003,
      theorem := "Theorem 1, (1) ⇔ (7) and (1) ⇔ (8); Theorem 3, (1) ⇔ (6)",
      locator := "6 Nov 1995 preliminary version (On Inverting Onto Functions), §3, pp. 4–5" }
  ]
  theorems := [
    Cslib.Complexity.propositionQ_iff_translate,
    Cslib.Complexity.propositionQ_iff_P,
    Cslib.Complexity.propositionQ'_iff_translate
  ]
  review := .agentReviewed
  reviewNote := "Independent source check on PR #12823 (issuecomment-7535221239) against the \
    6 Nov 1995 preliminary version."
  scope := "Stated relative to every oracle language; the source is unrelativized, which is the \
    case of an oracle in P. \
    An NP machine is a verifier with certificates of a polynomial length, and L(M) ⊆ L(N) is the \
    hypothesis that N has an accepting computation wherever M has one. For Q′ the first bit of a \
    certificate d is d.take 1, so an empty certificate has the empty first bit. Numbering follows \
    the 6 Nov 1995 preliminary version; in the 2003 journal version Theorems 1 and 3 are \
    Theorems 2 and 4."

register_result "ffnr-p-eq-np-implies-q" where
  title := "If P = NP, then Proposition Q holds"
  topic := "structural complexity"
  sources := [
    { paper := FennerFortnowNaikRogers2003, theorem := "Proposition 9 (iii)",
      locator := "6 Nov 1995 preliminary version (On Inverting Onto Functions), §5, p. 8" }
  ]
  theorems := [
    Cslib.Complexity.propositionQ_of_NP_subset_P
  ]
  review := .agentReviewed
  reviewNote := "Independent source check on PR #12823 (issuecomment-7535221239) against the \
    6 Nov 1995 preliminary version."
  scope := "Proposition 9 (iii) of the 6 Nov 1995 version of the paper. P = NP is NP ⊆ P for \
    every instance encoding, and Q is concluded relative to every oracle in P, which includes \
    the unrelativized statement."

register_result "ffnr-q-karp-levin" where
  title := "Proposition Q holds exactly when every Karp reduction between NP sets is a Levin \
    reduction"
  topic := "structural complexity"
  sources := [
    { paper := FennerFortnowNaikRogers2003, theorem := "Corollary 2",
      locator := "6 Nov 1995 preliminary version (On Inverting Onto Functions), §3, p. 5" }
  ]
  theorems := [
    Cslib.Complexity.propositionQ_iff_levin
  ]
  review := .agentReviewed
  reviewNote := "Independent source check on PR #12823 (issuecomment-7543788165) against the \
    6 Nov 1995 preliminary version; its scope correction is applied here."
  scope := "Corollary 2 of the 6 Nov 1995 version of the paper, for Q relative to an oracle in P \
    (which includes the unrelativized statement). NP sets are the languages of NP relations, and \
    the conclusion is that every Karp reduction f is the instance map of a LevinReduction. The \
    source's Eq. (1) (p. 4) gives only the forward witness map, taking witnesses of x to \
    witnesses of f x; LevinReduction also carries the backward witness map, which equally follows \
    from Theorem 1, (1) ⇔ (7) (the source's p. 4 cites part (6), which reads as a slip for (7)). \
    So the forward direction is stronger than the source, and the converse is stated with the \
    stronger two-sided hypothesis. Its proof uses only the forward map of a reduction from the \
    trivial relation (whose backward map is automatic), so the source's forward-only converse \
    follows from the same argument but is not the stated theorem."
