/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.Discrepancy.Partial

/-!
# Collected results: Partial discrepancy, hereditary partial discrepancy, and spectral lower bound
-/

register_result "vadhan2016-partial-discrepancy-spectral" where
  title := "Partial discrepancy, hereditary partial discrepancy, and spectral lower bound"
  topic := "combinatorics"
  sources := [
    { paper := Vadhan2016,
      theorem := "Section 5.1 Definition 5.4, all-subsets remark, HerPDisc eq. (5) LHS, and \
        Proposition 5.11(1)",
      locator := "August 9, 2016 tutorial manuscript, §5.1, printed pp. 35, 38–39 \
        (PDF pp. 36, 39–40)" }
  ]
  theorems := [
    Cslib.Combinatorics.Discrepancy.singularValues_submatrix_lt_partialDiscrepancy,
    Cslib.Combinatorics.Discrepancy.card_div_twenty_lt_partialDiscrepancy_of_forall_bool
  ]
  corollaries := [
    Cslib.Combinatorics.Discrepancy.partialDiscrepancy_le_matrixDiscrepancy,
    Cslib.Combinatorics.Discrepancy.hereditaryPartialDiscrepancy_le_hereditaryDiscrepancy,
    Cslib.Combinatorics.Discrepancy.partialDiscrepancy_submatrix_le_erase_add_one,
    Cslib.Combinatorics.Discrepancy.sqrt_div_ten_mul_singularValues_lt_partialDiscrepancy,
    Cslib.Combinatorics.Discrepancy.sqrt_div_ten_mul_singularValues_le_partialDiscrepancy,
    Cslib.Combinatorics.Discrepancy.singularValues_submatrix_le_partialDiscrepancy
  ]
  review := .agentReviewed
  reviewNote := "Separate-context 6-point primary-source audit (checker \
    tholop-source-partial-discrepancy-spectral, 2026-12-28, commit 379afd963bc9, verdict SOURCE \
    PASS, not human review): verified firsthand against Vadhan2016 August 9, 2016 tutorial \
    manuscript PDF (SHA-256 f5faee4d46634b9b9ca6c7c655f773ce428fc393ed485d53e4dabfd96da5b692), \
    §5.1 (printed pp. 35, 38–39 / PDF pp. 36, 39–40); opened partialColorings, \
    partialDiscrepancy, hereditaryPartialDiscrepancy, colorDiscrepancy, matrixDiscrepancy, \
    hereditaryDiscrepancy, and singularValues; verified empty-column 0 convention, √10-sharper \
    spectral bound, 0 < σ_min strictness guard, nonempty row/column / 0 guards, and I₂ / \
    zero-matrix / all-subsets witnesses (recorded in \
    https://github.com/cslib-community/cslib-frontier/pull/24185; split from \
    https://github.com/cslib-community/cslib-frontier/pull/23914)."
  scope := "Finite real matrices A : Matrix m n ℝ with partialDiscrepancy returning 0 when n is \
    empty, hereditaryPartialDiscrepancy as the Finset.univ supremum over column subsets J : Finset \
    n, and singular values via Cslib.ForMathlib.Matrix.singularValues. Because {0, ±1} vectors \
    satisfy ‖z‖₂² = ‖z‖₁ > |n| / 10, sqrt_div_ten_mul_singularValues_{lt,le}_partialDiscrepancy \
    export the √10-sharper constant √(|n| / (10 |m|)), from which the printed \
    (1 / 10) √(|S| / |T|) form of Proposition 5.11(1) follows in \
    singularValues_submatrix_{lt,le}_partialDiscrepancy. Strict inequality requires nonempty \
    columns and 0 < σ_min (which implies |S| ≤ |T|, hence T nonempty), because both sides can \
    vanish when σ_min = 0, so strict inequality cannot be guaranteed there; the non-strict \
    companions require nonempty row and column sets to avoid / 0 boundary junk."
