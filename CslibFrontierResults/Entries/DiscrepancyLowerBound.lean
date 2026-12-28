/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.Discrepancy.Partial
import CslibFrontier.Privacy.DifferentialPrivacy.DiscrepancyLowerBound

/-!
# Collected results: Partial discrepancy and discrepancy lower bounds for differential privacy
-/

register_result "vadhan2016-partial-discrepancy-spectral" where
  title := "Partial discrepancy, hereditary partial discrepancy, and spectral lower bound"
  topic := "combinatorics"
  sources := [
    { paper := Vadhan2016,
      theorem := "Section 5.1 Definition 5.4, all-subsets remark, HerPDisc eq. (5), and \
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
    Cslib.Combinatorics.Discrepancy.singularValues_mul_sqrt_lt_partialDiscrepancy,
    Cslib.Combinatorics.Discrepancy.singularValues_mul_sqrt_le_partialDiscrepancy,
    Cslib.Combinatorics.Discrepancy.singularValues_submatrix_le_partialDiscrepancy
  ]
  review := .agentReviewed
  reviewNote := "Separate-context 6-point primary-source audit (checker \
    tholop-source-23914-r2, 2026-12-28, commit ce282746147f, verdict SOURCE PASS, not human \
    review; Round-1 full audit tholop-source-vadhan-discrepancy-dp + Round-2 delta check): \
    verified firsthand against Vadhan2016 August 9, 2016 tutorial manuscript PDF (SHA-256 \
    f5faee4d46634b9b9ca6c7c655f773ce428fc393ed485d53e4dabfd96da5b692), §5.1 (printed pp. 35, \
    38–39 / PDF pp. 36, 39–40); full 6-point audit report and Round-2 delta check recorded in \
    https://github.com/cslib-community/cslib-frontier/pull/23914."
  scope := "Finite real matrices A : Matrix m n ℝ with partialDiscrepancy returning 0 when n is \
    empty, hereditaryPartialDiscrepancy as the Finset.univ supremum over column subsets J : Finset \
    n, and singular values via Cslib.ForMathlib.Matrix.singularValues. In Proposition 5.11(1), \
    singularValues_submatrix_lt_partialDiscrepancy requires S.Nonempty and 0 < σ_min(A_S^T) for \
    strict inequality (which automatically implies |S| ≤ |T|, hence T nonempty), because both \
    sides vanish when σ_min = 0; singularValues_submatrix_le_partialDiscrepancy requires nonempty \
    S and nonempty T (and singularValues_mul_sqrt_le_partialDiscrepancy requires nonempty m and \
    n, avoiding / 0 at |m| = 0 or |T| = 0)."

register_result "vadhan2016-discrepancy-lower-bounds" where
  title := "Partial and hereditary discrepancy lower bounds for differential privacy"
  topic := "differential privacy"
  sources := [
    { paper := Vadhan2016,
      theorem := "Section 5.1 Definition 5.1, Corollary 5.3, Theorems 5.5, 5.8, and 5.9, and \
        Proposition 5.11(2)",
      locator := "August 9, 2016 tutorial manuscript, §5.1, printed pp. 33–39 (PDF pp. 34–40)" }
  ]
  theorems := [
    Cslib.Privacy.blatantlyNonPrivate_of_normInnerProd_accuracy,
    Cslib.Privacy.DifferentiallyPrivate.sup'_partialDiscrepancy_div_two_mul_card_le,
    Cslib.Privacy.DifferentiallyPrivate.hereditaryPartialDiscrepancy_sub_one_div_le,
    Cslib.Privacy.min_vcDim_sub_one_div_twenty_lt_sup'_partialDiscrepancy
  ]
  corollaries := [
    Cslib.Privacy.DifferentiallyPrivate.sum_sum_toOuterMeasure_apply_eq_le,
    Cslib.Privacy.DifferentiallyPrivate.not_blatantlyNonPrivate,
    Cslib.Privacy.DifferentiallyPrivate.not_blatantlyNonPrivate_one_tenth,
    Cslib.Privacy.hammingDist_le_div_ten_of_normInnerProd_within,
    Cslib.Privacy.blatantlyNonPrivate_of_all_normInnerProd_accuracy,
    Cslib.Privacy.DifferentiallyPrivate.partialDiscrepancy_div_two_mul_card_le,
    Cslib.Privacy.DifferentiallyPrivate.partialDiscrepancy_lower_bound_one_tenth,
    Cslib.Privacy.DifferentiallyPrivate.hereditaryPartialDiscrepancy_lower_bound_one_tenth,
    Cslib.Privacy.min_vcDim_sub_one_div_twenty_le_sup'_partialDiscrepancy,
    Cslib.Privacy.DifferentiallyPrivate.singularValues_lower_bound_of_countingQueryVec,
    Cslib.Privacy.DifferentiallyPrivate.vcDim_lower_bound_of_countingQueryVec
  ]
  review := .agentReviewed
  reviewNote := "Separate-context 6-point primary-source audit (checker \
    tholop-source-23914-r2, 2026-12-28, commit ce282746147f, verdict SOURCE PASS, not human \
    review; Round-1 full audit tholop-source-vadhan-discrepancy-dp + Round-2 delta check): \
    verified firsthand against Vadhan2016 August 9, 2016 tutorial manuscript PDF (SHA-256 \
    f5faee4d46634b9b9ca6c7c655f773ce428fc393ed485d53e4dabfd96da5b692), §5.1 (printed pp. 33–39 / \
    PDF pp. 34–40); full 6-point audit report and Round-2 delta check recorded in \
    https://github.com/cslib-community/cslib-frontier/pull/23914."
  scope := "Discrete mechanisms M : (ι → X) → PMF R on fixed-size datasets ι → X under \
    HammingAdjacent. Definition 5.1 (BlatantlyNonPrivate) and its DP impossibility \
    (sum_sum_toOuterMeasure_apply_eq_le, not_blatantlyNonPrivate, \
    not_blatantlyNonPrivate_one_tenth) cover arbitrary finite alphabets X with 2 ≤ |X| (using the \
    sharper |X| - 1 pairing bound so (1, 1 / 10)-DP rules out blatant non-privacy at probability \
    9 / 10 including |X| ∈ {2, 3}, where exp 1 / |X| + 0.1 > 1 is vacuous). Theorem 5.5 \
    (blatantlyNonPrivate_of_normInnerProd_accuracy, requiring [Nonempty ι] to avoid / 0 in \
    PDisc(Q) / (2 |ι|) and 0 ≤ α to exclude vacuous empty Q with α < 0) and Corollary 5.3 \
    (blatantlyNonPrivate_of_all_normInnerProd_accuracy) use the information-theoretic brute-force \
    adversary reconstructByPartialDiscrepancy (computational efficiency is not modeled). Theorems \
    5.8 and 5.9 (partialDiscrepancy_div_two_mul_card_le, \
    sup'_partialDiscrepancy_div_two_mul_card_le, hereditaryPartialDiscrepancy_sub_one_div_le, \
    and (1, 1 / 10)-DP specializations at p = 9 / 10) require [Nonempty ι] and hold for arbitrary \
    (ε, δ, p) with δ ≠ ⊤, 0 ≤ α, and exp ε + δ.toReal < (1 + exp ε) (9 / 10) p; Theorem 5.8 uses \
    even-sized pairing subsets S ⊆ X of size ≤ 2 |ι| (and works over arbitrary X in \
    partialDiscrepancy_div_two_mul_card_le), and Theorem 5.9 requires |X| ≤ 2 |ι|. Proposition \
    5.11(2) (min_vcDim_sub_one_div_twenty_lt_sup'_partialDiscrepancy and unconditional non-strict \
    min_vcDim_sub_one_div_twenty_le_sup'_partialDiscrepancy) requires 2 ≤ VC(Q) and 1 ≤ n for \
    strict inequality (since both sides can equal 0 when VC(Q) ≤ 1 or n = 0); the Proposition \
    5.11 DP corollaries (singularValues_lower_bound_of_countingQueryVec, \
    vcDim_lower_bound_of_countingQueryVec) require [Nonempty ι] (and \
    singularValues_lower_bound_of_countingQueryVec requires nonempty S and nonempty T) without \
    assuming [Finite Q]. Lemma 5.7, Theorem 5.10, and Theorem 5.12 are left for follow-up PRs."
