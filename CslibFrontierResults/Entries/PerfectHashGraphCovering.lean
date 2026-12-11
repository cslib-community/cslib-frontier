/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.PerfectHashFamily.GraphCovering

/-! # Hansel–Katona–Szemerédi bipartite covering lower bound -/

register_result "hansel-katona-szemeredi-bipartite-covering" where
  title := "Hansel–Katona–Szemerédi bipartite covering lower bound"
  topic := "combinatorics"
  sources := [
    { paper := KatonaSzemeredi1967,
      theorem := "Theorem 1",
      locator := "Studia Sci. Math. Hungar. 2 (1967), Sec. 2, Theorem 1, p. 24 \
        (REAL-MTAK scan 21122)" }
  ]
  theorems := [
    Cslib.hansel_bipartite_covering
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by up-srccheck-batch-b (not human \
    review); separate from ordinary independent code review. Verified against \
    KatonaSzemeredi1967 (REAL-MTAK repository scan http://real.mtak.hu/21122/1/paper_5.pdf, \
    SHA-256 1e16aecc, Sec. 2 Theorem 1 p. 24, matching disjoint complete bipartite pairs and \
    base-2 logarithm from Sec. 1 p. 23; Lean proof specializes the finite-PMF entropy \
    inequality to r_i = 2 and also handles empty V). Hansel1964 and Jukna2011 are \
    inaccessible/paywalled (unverified). Entry multipartite-graph-covering-entropy omitted \
    because FredmanKomlos1984, Korner1986, and Radhakrishnan2003 are all paywalled/404 \
    (unverified)."
  scope := "Historically also attributed to Hansel (1964) and exposited in Jukna (2011) \
    (both inaccessible/paywalled; verified against Katona–Szemerédi 1967 Theorem 1). If a \
    finite family of complete bipartite graphs on disjoint vertex subsets (A_i, B_i) of a \
    finite vertex set V covers every unordered pair of distinct vertices in V, then \
    |V| · log₂ |V| ≤ ∑_i (|A_i| + |B_i|). Derived by specializing \
    card_mul_logb_card_le_sum_card_mul_logb_parts to r_i = 2."
