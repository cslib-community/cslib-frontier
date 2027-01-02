/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.CyclicCodes
import CslibFrontier.Foundations.Data.Code.GoppaEnsemble
import CslibFrontier.Foundations.Data.Code.LinearConcatenationDistance
import CslibFrontier.Foundations.Data.Code.LinearConcatenationDual
import CslibFrontier.Foundations.Data.Code.LinearConcatenationMatrix
import CslibFrontier.Foundations.Data.Code.ReedSolomonExpansionDistance
import CslibFrontier.Foundations.Data.Code.ShortenedCyclicEnsemble
import CslibFrontier.Foundations.FieldTheory.OreStickelbergerRabin.GaussRabin
import CslibFrontier.Probability.Coding.ErasureAchievability
import CslibFrontier.Probability.Coding.ErasureConverseExponent
import CslibFrontier.Probability.Coding.StructuredEnsembles
import CslibFrontier.Probability.Coding.SymmetricChannel

/-!
# Concatenated codes in Roth’s Chapter 12

Matrices and distances of concatenated codes, and families of codes in which every nonzero word lies
in few members.
-/

register_result "roth-concatenation-matrices" where
  title := "Generator matrices, check matrices and duals of concatenated codes"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 12.2, parts 1–4, and Problem 12.3",
      locator := "Ch. 12, Problems, pp. 382–384" }
  ]
  theorems := [
    Cslib.Code.range_vecMulLinear_concatGeneratorMatrix,
    Cslib.Code.parityCheckCode_concatParityCheckMatrix]
  corollaries := [
    Cslib.Code.min_le_minDist_orthogonal_linearConcatCode,
    Cslib.Code.minDist_orthogonal_linearConcatCode_le,
    Cslib.Code.linearIndependent_row_concatGeneratorMatrix,
    Cslib.Code.exists_mul_transpose_eq_one,
    Cslib.Code.existsUnique_mul_transpose_eq_one_iff,
    Cslib.Code.leftMulMatrix_root_pow,
    Cslib.Code.rank_blockMatrix_submatrix]
  review := .agentReviewed
  reviewNote := "Separate primary-source review by roth12-source-check, a separate-context agent \
    of the same account, not a human. \
    https://github.com/cslib-community/cslib-frontier/pull/25765#issuecomment-8299053203 Checked \
    Roth 2006, Ch. 12, pp. 382–384. Part 5 of Problem 12.2 is not included."
  scope := "The inner code is given by a generator matrix over F and a basis of the extension \
    field E. The check matrix uses any right inverse of the inner generator matrix. The bounds \
    for the dual distance allow a different inner encoder at each position. Part 5 of Problem \
    12.2 is not included."

register_result "roth-concatenation-distance" where
  title := "Upper and lower bounds on the distance of linearly concatenated codes"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problems 12.4 and 12.5",
      locator := "Ch. 12, Problems, pp. 384–386" }
  ]
  theorems := [
    Cslib.Code.mul_le_of_le_minDist_linearConcatCode,
    Cslib.Code.shortenedReedMuller_attains,
    Cslib.Code.limsup_div_le_one_sub_one_div]
  corollaries := [
    Cslib.Code.extendedReedSolomon_shortenedReedMuller_parameters,
    Cslib.Code.tendsto_extendedReedSolomon_shortenedReedMuller,
    Cslib.Code.le_minDist_expansion,
    Cslib.Code.minDist_expansion_reedSolomon_one,
    Cslib.Code.le_minDist_expansion_one,
    Cslib.Code.le_minDist_expansion_two,
    Cslib.Code.card_filter_eval_eq_zero_le_pred,
    Cslib.Code.exists_card_filter_eval_eq_zero,
    Cslib.Code.card_filter_eval_C_eq,
    Cslib.Code.card_filter_mul_eval_eq_zero_le,
    Cslib.Code.card_filter_mul_eval_eq_le,
    Cslib.Code.exists_card_filter_mul_eval_eq,
    Cslib.Code.sum_mul_choose_eq,
    Cslib.Code.finrank_expansion_reedSolomon]
  review := .agentReviewed
  reviewNote := "Separate primary-source review by roth12-source-check, a separate-context agent \
    of the same account, not a human. \
    https://github.com/cslib-community/cslib-frontier/pull/25765#issuecomment-8299053203 Checked \
    Roth 2006, Ch. 12, pp. 384–386. The limit in Problem 12.4(5) is for the formula of the \
    relative distance."
  scope := "For one injective inner encoder at every position, a lower bound on the distance of \
    the concatenated code is compared with the weight of any nonzero outer codeword. Shortened \
    first-order Reed–Muller inner codes attain the bound. The limit superior of the relative \
    distance of codes of growing size is at most 1 − 1/q. The limit in part 5 of Problem 12.4 is \
    stated for the formula of the relative distance. The corollaries on expansions are about the \
    codes obtained by writing the symbols of a Reed–Solomon code in a basis."

register_result "roth-code-ensembles" where
  title := "Shortened cyclic codes and Goppa codes near the Gilbert–Varshamov bound"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problems 12.10 and 12.11",
      locator := "Ch. 12, Problems, pp. 388–390" }
  ]
  theorems := [
    Cslib.Code.exists_le_minDist_cyclicCodeOfGen]
  corollaries := [
    Cslib.Code.exists_le_minDist_goppaCode,
    Cslib.Code.rate_cyclicCodeOfGen,
    Cslib.Code.BerlekampMasseyBCHForney.range_vecMulLinear_cyclicGeneratorMatrix,
    Cslib.Code.exists_cyclicCodeOfGen_eq_shortenLinear,
    Cslib.Code.injOn_cyclicCodeOfGen,
    Cslib.Code.card_filter_mem_cyclicCodeOfGen_le,
    Cslib.Code.exists_card_filter_mem_cyclicCodeOfGen_eq,
    Cslib.FieldTheory.OreStickelberger.pow_lt_mul_card_monicIrredOfDeg_add,
    Cslib.FieldTheory.OreStickelberger.mul_card_monicIrredOfDeg_bounds,
    Cslib.Code.le_rate_goppaCode,
    Cslib.Code.goppaCode_map,
    Cslib.Code.goppaCode_X_add_C_pow_card,
    Cslib.Code.X_add_C_pow_card_ne,
    Cslib.Code.mul_card_goppaPolynomials_le,
    Cslib.Code.card_filter_mem_goppaCode_le]
  review := .agentReviewed
  reviewNote := "Separate primary-source review by roth12-source-check, a separate-context agent \
    of the same account, not a human. \
    https://github.com/cslib-community/cslib-frontier/pull/25765#issuecomment-8299053203 Checked \
    Roth 2006, Ch. 12, pp. 388–390. The Goppa family leaves out polynomials that vanish at a \
    locator."
  scope := "The cyclic codes of length n have an irreducible generator of degree m, and a nonzero \
    word lies in at most (n − 1)/m of them. Such a code is defined as the words whose polynomial \
    is a multiple of the generator; a corollary shows that it is the row space of the banded \
    generator matrix, which is the definition in the source. The Goppa codes have distinct \
    locators and an irreducible Goppa polynomial of degree r that does not vanish at a locator, a \
    condition that the source states for each code and does not repeat for the family. Each \
    existence theorem gives a code of the family with distance at least d from a counting \
    inequality in d. The one for Goppa codes assumes nonzero locators and length at least 2."

register_result "roth-structured-ensemble-errors" where
  title := "Error probability averaged over structured families of codes"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problems 12.12–12.15",
      locator := "Ch. 12, Problems, pp. 390–391" }
  ]
  theorems := [
    Cslib.Code.average_cyclicCodeOfGen_qarySymmetric_le,
    Cslib.Code.existsUnique_average_cyclicCodeOfGen_erasure_lt,
    Cslib.Code.average_wozencraft_qarySymmetric_le,
    Cslib.Code.existsUnique_average_wozencraft_erasure_lt,
    Cslib.Code.average_goppaCode_qarySymmetric_le,
    Cslib.Code.existsUnique_average_goppaCode_erasure_lt]
  corollaries := [
    Cslib.Code.exists_hammingNorm_sub_le_of_decode_ne,
    Cslib.Code.card_filter_misled_le,
    Cslib.Code.sum_misled_hammingNorm_le,
    Cslib.Code.sum_misled_div_le_of_multiplicity_le,
    Cslib.Code.uniqueErasureDecode_erasureObservation_ne_some_iff,
    Cslib.Code.sum_uniqueErasureDecode_failure_given_mask_le,
    Cslib.Code.existsUnique_erasureAchievability_threshold,
    Cslib.Code.eventually_two_mul_le_pow]
  review := .agentReviewed
  reviewNote := "Separate primary-source review by roth12-source-check, a separate-context agent \
    of the same account, not a human. \
    https://github.com/cslib-community/cslib-frontier/pull/25765#issuecomment-8299053203 Checked \
    Roth 2006, Ch. 12, pp. 390–391, and Ch. 4 for the error probabilities and thresholds. The \
    rate of a Goppa code is the designed rate."
  scope := "The families are shortened cyclic codes, Wozencraft codes and Goppa codes. For the \
    q-ary symmetric channel with nearest-codeword decoding, and for the erasure channel with \
    unique decoding, the average error probability, for every choice of a transmitted codeword in \
    each code and hence also for the worst one, decays exponentially in the length below \
    capacity, with the exponent of random linear codes and an explicit factor. The threshold in \
    the erasure exponent is the only solution of its equation in the stated interval, by a \
    separate corollary. The rate of a Goppa code in these bounds is the designed rate. The bounds \
    for a fixed error word are for the event that some nonzero codeword is as close to it as zero \
    is, which contains every error of a nearest-codeword decoder, and the bound for a fixed \
    weight range is for the joint probability. For the erasure channel a corollary bounds the sum \
    over the codes of the probability that unique decoding fails, given the set of erased \
    positions. These corollaries for both channels are for any finite family in which a nonzero \
    word lies in at most L codes; for the cyclic codes L is (n − 1)/m rounded down, by \
    card_filter_mem_cyclicCodeOfGen_le. For a Goppa polynomial of degree one the length is at \
    most half the field size."
