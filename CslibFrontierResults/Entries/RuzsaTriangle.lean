/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.Additive.RuzsaTriangle

/-!
# Collected results: entropic Ruzsa distance and triangle inequality
-/

register_result "entropic-ruzsa-triangle-inequality" where
  title := "Entropic Ruzsa distance and triangle inequality on finite additive groups"
  topic := "probability"
  sources := [
    { paper := Tao2010,
      theorem := "Section 1.9, Theorem 1.10 eq. (16) (entropic Ruzsa triangle inequality)",
      locator := "arXiv:0906.4387v5 (6 Apr 2020, SHA-256 e64249fb), §1.9 p. 5 and §2 pp. 8–9" },
    { paper := GowersGreenMannersTao2025,
      theorem := "Section 5 Lemma 5.1 and Appendix A eq. (A.13) (entropic Ruzsa triangle \
        inequality and mutual-information conditioning bound)",
      locator := "arXiv:2311.05762v2 (12 Dec 2023, SHA-256 1e3e7bfb), §5 Lemma 5.1 p. 17 and \
        Appendix A eq. (A.13) p. 27" }
  ]
  theorems := [
    Cslib.Probability.RuzsaTriangle.ruzsaDist_triangle,
    Cslib.Probability.RuzsaTriangle.condRuzsaDist_triangle,
    Cslib.Probability.RuzsaTriangle.sameCondRuzsaDist_triangle,
    Cslib.Probability.RuzsaTriangle.condRuzsaDist_le_ruzsaDist_add_half_mutualInfo
  ]
  review := .agentReviewed
  reviewNote := "Independent agent source and statement audit by reviewer-t1-1c-shard7 on \
    2026-12-11 at commit 6234d7e3c2 (not human review). Checked ruzsaDist, condRuzsaDist, \
    sameCondRuzsaDist, conditionalSnd, and all four registered theorems against Tao2010 \
    arXiv:0906.4387v5 (6 Apr 2020, https://arxiv.org/pdf/0906.4387, 33 pp., SHA-256 e64249fb, \
    §1.9 Thm. 1.10 eq. (16) p. 5 & §2 pp. 8–9) and GowersGreenMannersTao2025 arXiv:2311.05762v2 \
    (12 Dec 2023, https://arxiv.org/pdf/2311.05762, 33 pp., SHA-256 1e3e7bfb, §5 Lemma 5.1 \
    p. 17 & App. A eq. (A.13) p. 27, with conditional-distance definitions (A.14)–(A.15) on \
    pp. 27–28). Publisher CPC 19(4) and Annals 201(2) pagination not inspected."
  scope := "Finite additive groups [AddGroup G] [Finite G] (and any [Sub G] [Finite G] for \
    condRuzsaDist_le_ruzsaDist_add_half_mutualInfo, with finite conditioning alphabets) using \
    base-2 Shannon entropy matching Cslib.Probability.InformationTheory and independent product \
    laws on PMFs (defining conditional Ruzsa distance as in GowersGreenMannersTao2025 Appendix A \
    eqs. (A.14)–(A.15)). Proves the unconditional, independent-conditioning, and shared-condition \
    entropic Ruzsa triangle inequalities and the mutual-information conditioning bound. \
    Infinite-support distributions are not covered."
