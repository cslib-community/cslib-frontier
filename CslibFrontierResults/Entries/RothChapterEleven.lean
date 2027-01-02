/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.ExtendedGRSCode
import CslibFrontier.Foundations.Data.Code.GRSThreshold
import CslibFrontier.Foundations.Data.Code.MDSLength
import CslibFrontier.Foundations.Data.Code.MDSProjection
import CslibFrontier.Foundations.Data.Code.MacWilliamsGleasonAndMDS.MDSSystematic
import CslibFrontier.Foundations.Data.Code.SegreMDS
import CslibFrontier.Foundations.Data.Matrix.ExtendedCauchy

/-!
# MDS codes in Roth’s Chapter 11

Criteria for MDS codes, the greatest length of a linear MDS code, and conditions under which every
linear MDS code is an extended generalized Reed–Solomon code.
-/

register_result "roth-mds-criteria" where
  title := "Criteria for MDS codes and extended Cauchy matrices"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Lemma 11.1, Propositions 11.3–11.5 and Problems 11.8 and \
        11.13",
      locator := "Ch. 11, §§11.1–11.2, pp. 333–336, and Problems, pp. 356 and 359" }
  ]
  theorems := [
    Cslib.Code.isLeast_injOn_restrict,
    Cslib.Code.le_minDist_iff_bijective_restrict]
  corollaries := [
    Cslib.Code.MacWilliamsGleason.isMDSCode_tfae,
    Cslib.ForMathlib.Matrix.isExtendedCauchy_iff_minors,
    Cslib.Code.isExtendedGRS_range_fromCols_one_iff,
    Cslib.ForMathlib.Matrix.isExtendedCauchy_option_iff,
    Cslib.ForMathlib.Matrix.IsExtendedCauchy.of_two_deletions]
  review := .agentReviewed
  reviewNote := "Separate primary-source review by roth11-source-check, a separate-context agent \
    of the same account, not a human. \
    https://github.com/cslib-community/cslib-frontier/pull/25763#issuecomment-8299645295 Checked \
    Roth 2006, Ch. 11, pp. 333–336, 356 and 359. Some criteria need more rows or columns than \
    printed, and the question about three columns in Problem 11.13 is not answered."
  scope := "The criteria by projections are for codes that need not be linear. In the one for \
    orthogonal arrays the size q^k is a hypothesis, while Proposition 11.3 includes it in the \
    equivalence. The criterion for extended Cauchy matrices by minors of order two and three is \
    for at least two rows and two columns: as printed it fails for a single row or column when \
    the length exceeds q + 1. A systematic generator matrix gives an extended generalized \
    Reed–Solomon code exactly when its other block is an extended Cauchy matrix. Problem 11.13 is \
    for matrices with at least two rows and more than three columns. Its question about three \
    columns is not answered."

register_result "roth-mds-length" where
  title := "Greatest length of a linear MDS code"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Proposition 11.6, Lemmas 11.7–11.14, Proposition 11.15, \
        Conjecture 11.16 (statement only) and Problem 11.12",
      locator := "Ch. 11, §11.3, pp. 338–342, and Problems, p. 359" }
  ]
  theorems := [
    Cslib.Code.mdsMaxLength_one,
    Cslib.Code.mdsMaxLength_two,
    Cslib.Code.mdsMaxLength_three_of_odd,
    Cslib.Code.mdsMaxLength_three_of_even,
    Cslib.Code.mdsMaxLength_card_sub_one_of_odd,
    Cslib.Code.mdsMaxLength_of_card_le]
  corollaries := [
    Cslib.Code.card_add_one_le_mdsMaxLength,
    Cslib.Code.card_add_two_le_mdsMaxLength,
    Cslib.Code.mdsMaxLength_succ_le,
    Cslib.Code.image_div_eq_compl,
    Cslib.Code.mdsMaxLength_le,
    Cslib.Code.mdsMaxLength_le_of_odd,
    Cslib.Code.mdsMaxLength_sub_add_one_le,
    Cslib.Code.natCast_le_mdsMaxLength_sub_iff,
    Cslib.Code.mdsConjecture_iff]
  review := .agentReviewed
  reviewNote := "Separate primary-source review by roth11-source-check, a separate-context agent \
    of the same account, not a human. \
    https://github.com/cslib-community/cslib-frontier/pull/25763#issuecomment-8299645295 Checked \
    Roth 2006, Ch. 11, pp. 338–342 and 359. Lengths are values in ℕ∞, and Conjecture 11.16 is \
    only stated."
  scope := "The greatest length for dimension k over a field with q elements is a value in ℕ∞. It \
    is ∞ for k = 1, q + 1 for k = 2, for k = 3 with q odd and for k = q − 1 with q odd, q + 2 for \
    k = 3 with q even, and k + 1 for k ≥ q. The MDS conjecture is defined as a proposition and is \
    not proved; the last corollary lists the cases that Proposition 11.15 leaves open."

register_result "roth-grs-threshold" where
  title := "Lengths above which MDS codes are extended Reed–Solomon codes"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Example 11.2, Lemmas 11.17–11.23, Propositions \
        11.24–11.26, the method on p. 345 and Problems 11.14–11.16",
      locator := "Ch. 11, §§11.4–11.5, pp. 342–350, and Problems, pp. 359–360" }
  ]
  theorems := [
    Cslib.Code.IsExtendedGRS.of_two_punctureLinear,
    Cslib.Code.IsExtendedGRS.of_two_shortenLinear,
    Cslib.Code.grsThreshold_le_of_mem_intervals,
    Cslib.Code.mdsMaxLength_eq_of_mem_intervals]
  corollaries := [
    Cslib.Code.isExtendedGRS_of_finrank_eq_three_of_odd,
    Cslib.Code.mdsMaxLength_four_of_odd,
    Cslib.Code.mdsMaxLength_card_sub_two_of_odd,
    Cslib.Code.exists_not_isExtendedGRS_of_punctureLinear,
    Cslib.Code.exists_not_isExtendedGRS_of_shortenLinear,
    Cslib.Code.mdsMaxLength_eq_of_grsThreshold_le,
    Cslib.Code.grsThreshold_two,
    Cslib.Code.grsThreshold_le_of_forall,
    Cslib.Code.grsThreshold_succ_le,
    Cslib.Code.grsThreshold_sub_le,
    Cslib.Code.le_grsThreshold_sub_sub_one,
    Cslib.Code.grsThreshold_three_le_of_odd,
    Cslib.Code.mdsMaxLength_eq_of_forall_isExtendedGRS,
    Cslib.Code.mdsConjecture_of_card_le]
  review := .agentReviewed
  reviewNote := "Separate primary-source review by roth11-source-check, a separate-context agent \
    of the same account, not a human. \
    https://github.com/cslib-community/cslib-frontier/pull/25763#issuecomment-8299645295 Checked \
    Roth 2006, Ch. 11, pp. 342–350 and 359–360. Lemmas 11.19 and 11.20 and the method on p. 345 \
    have added conditions, which the check confirmed are needed."
  scope := "If two codes obtained from a linear MDS code by puncturing one coordinate are \
    extended generalized Reed–Solomon codes, then so is the code, for dimension k ≥ 2 and length \
    n > k + 3; the same holds for shortening for k > 3 and n ≥ k + 2. The source omits k ≥ 2 and \
    n ≥ k + 2, and two corollaries show that they are needed. For odd q every linear MDS code of \
    length q + 1 and dimension 3 is an extended generalized Reed–Solomon code (Segre; the source \
    assumes q ≥ 5, and says doubly-extended, which is the same at this length), and for odd q ≥ 5 \
    the greatest length is q + 1 for dimensions 4 and q − 2, and another entry gives dimensions 3 \
    and q − 1. The threshold is the least N ≥ k such that every linear MDS code of dimension k \
    and length at least N is an extended generalized Reed–Solomon code, capped at q + 2. The \
    method of p. 345 is for a dimension K ≥ 3. The source allows every positive K, but for q = 4, \
    K = 2 and N = 5 it would give greatest length 5 for dimension 3, where the value is 6. The \
    conjecture is a corollary for at most seven elements, a case that the source does not state \
    separately; its notes report a stronger result without proof. Proposition 11.27 and Corollary \
    11.28 are not included."
