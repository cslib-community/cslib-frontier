/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.Incidence.SzemerediTrotter

/-!
# Straight-line Crossing Number Inequality, Szemerédi–Trotter, and Elekes sum-product
-/

register_result "szemeredi-trotter-elekes-sum-product" where
  title := "Szemerédi–Trotter point-line incidences, k-rich lines, and Elekes's sum-product bound"
  topic := "combinatorics"
  sources := [
    { paper := Elekes1997,
      theorem := "Theorem 1 and Section 1 Proposition 1",
      locator := "Acta Arithmetica 81(4), pp. 365–366 (open EuDML/ICM scan \
        http://matwbn.icm.edu.pl/ksiazki/aa/aa81/aa8145.pdf, SHA-256 f217314f, PDF pp. 1–2)" }
  ]
  theorems := [
    Cslib.Incidence.elekes_sum_product_ge,
    Cslib.Incidence.richLines_card_le,
    Cslib.Incidence.szemerediTrotter_incidences_le,
    Cslib.Incidence.szemerediTrotter_incidences_le_cube
  ]
  corollaries := [
    Cslib.Incidence.StraightLineDrawing.edgeCount_le_three_mul_sub_six,
    Cslib.Incidence.StraightLineDrawing.cube_le_sixtyfour_mul_sq_mul_crossingCount,
    Cslib.Incidence.crossingCount_completeBipartite_ge
  ]
  review := .agentReviewed
  reviewNote := "Independent agent source and statement audit by reviewer-t1-1c-shard7 on \
    2026-12-11 at commit 6234d7e3c2 (not human review). Checked StraightLineDrawing, \
    AffineLineR2, incidenceCount, richLines, all four primary theorems, and all three corollaries \
    against Elekes1997 open EuDML/ICM scan \
    (http://matwbn.icm.edu.pl/ksiazki/aa/aa81/aa8145.pdf, 3 pp., SHA-256 f217314f), Theorem 1 \
    (p. 365 / PDF p. 1) and §1 Proposition 1 (p. 366 / PDF p. 2). Paywalled historical \
    references AjtaiChvatalNewbornSzemeredi1982, Leighton1983, \
    Szekely1997, and SzemerediTrotter1983 were not inspected and remain historical credits in \
    scope."
  scope := "Proves Elekes's sum-product lower bound unconditionally for every finite A : Finset ℝ \
    (including ∅ and 0 ∈ A) with explicit constant (3 / 8) * |A| ^ (5 / 4) ≤ max(|A + A|, \
    |A * A|), together with explicit-constant forms of the Szemerédi–Trotter point-line incidence \
    theorem I(P, L) ≤ 32 ^ (1 / 3) * |L| ^ (2 / 3) * |P| ^ (2 / 3) + 4 * |P| + |L| and k-rich \
    lines bound |richLines P L k| ≤ 256 * |P| ^ 2 / (k - 1) ^ 3 + 8 * |P| / (k - 1) (2 ≤ k). \
    Derived via Székely's crossing-number method from the straight-line (rectilinear) Crossing \
    Number Inequality |E|^3 ≤ 64 |V|^2 cr(D) (4|V| ≤ |E|) and planar straight-line Euler bound \
    |E| ≤ 3|V| - 6 (3 ≤ |V|). General topological Jordan-arc crossing numbers are outside scope; \
    paywalled/print originals AjtaiChvatalNewbornSzemeredi1982, Leighton1983, Szekely1997, and \
    SzemerediTrotter1983 are credited historically here."
