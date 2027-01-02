# Roth (2006), Chapter 12 coverage audit

Ron M. Roth, *Introduction to Coding Theory*, Cambridge University Press, 2006,
Chapter 12, *Concatenated codes*, printed pp. 365–394.
[Publisher chapter](https://doi.org/10.1017/CBO9780511808968.013).
The chapter PDF used for this audit has SHA-256
`301cc8d34a3223b16f6379b7b9fcf2e3ec5a989bc77781d238310b27e3185971`.

Results 12.1–12.6 have Lean routes below, and Theorem 12.7 is partial. Problems 12.6 and 12.7
remain, and Problems 12.1 and 12.2 are partial.

The [Lean registry](../CslibFrontierResults/Entries/RothChapterTwelve.lean) records the main theorems.
Names below are in `Cslib.Code` unless qualified. Topic labels are descriptions, not quotations.

The author's
[second-printing changes](https://ronny.cswp.cs.technion.ac.il/wp-content/uploads/sites/54/2016/05/changes2007.pdf)
and [later errata](https://ronny.cswp.cs.technion.ac.il/wp-content/uploads/sites/54/2025/03/errata.pdf)
do not mention three points, which were checked by hand only. The constraint on p. 373 should read
`θ(1 − R) ≥ δ`. Theorem 12.7(iv) needs a limit superior where a limit inferior is printed. Problem
12.15 names the family of Problem 12.11 with other parameters.

## Numbered results

| Item · page | Topic | Lean route or remaining work |
|---|---|---|
| Lemma 12.1 · 368 | Errors and erasures after a threshold | `sum_gmdPenalty_eq`. |
| Lemma 12.2 · 369 | Mean penalty | `sum_gmdPenalty_le`. |
| Proposition 12.3 · 369 | A good threshold exists | `exists_gmd_threshold`. |
| Theorem 12.4 · 372 | Linear codes on the Gilbert–Varshamov bound | `exists_linearCode_invQaryEntropy`. |
| Lemma 12.5 · 376 | Wozencraft codes with a given word | `Wozencraft.card_mem_range_le`. |
| Proposition 12.6 · 376 | Wozencraft codes of small distance | `Wozencraft.card_minDist_lt`. |
| Theorem 12.7 · 381 | Concatenated codes up to capacity | Partial: `eventually_exists_concat_rate_error` has the rate and the error exponent for positive rates, by another outer code. The construction time in (i), the encoder in (iii) and the decoding time in (iv) remain. |

## Worked examples and main text

| Item · page | Lean route or remaining work |
|---|---|
| Dimension and distance of concatenated codes · 366 | `finrank_linearConcatCode` and `le_minDist_image_concat`. |
| Generalized minimum distance decoding · 370 | `gmdDecode_eq`. |
| Zyablov bound, (12.5) · 373 | `exists_linearConcatCode_zyablov`. |
| Equations (12.6)–(12.7) · 373 | Remaining. |
| Justesen codes · 376–378 | `Justesen.rate_minDist` and `Justesen.eventually_exists_code`. |
| Numerical comparisons · 373–378 | Remaining. |

## Problems

| Problem · page | Status | Lean route or remaining work |
|---|---|---|
| 12.1 · 381 | Partial | `le_minDist_image_concat`. The size of the code follows from `concat_injective` and is not stated on its own. |
| 12.2 · 382 | Partial | `range_vecMulLinear_concatGeneratorMatrix` and `linearIndependent_row_concatGeneratorMatrix` (1), `exists_mul_transpose_eq_one` and `existsUnique_mul_transpose_eq_one_iff` (2), `parityCheckCode_concatParityCheckMatrix` (3) and `leftMulMatrix_root_pow` (4). Part 5 remains. |
| 12.3 · 383 | Covered | `rank_blockMatrix_submatrix` (1), `min_le_minDist_orthogonal_linearConcatCode` (2) and `minDist_orthogonal_linearConcatCode_le` (3). |
| 12.4 · 384 | Covered | `mul_le_of_le_minDist_linearConcatCode`, `shortenedReedMuller_attains`, `extendedReedSolomon_shortenedReedMuller_parameters`, `tendsto_extendedReedSolomon_shortenedReedMuller` and `limsup_div_le_one_sub_one_div`. The limit in part 5 is stated for the formula of the relative distance, not for a sequence of codes. |
| 12.5 · 385 | Covered | `card_filter_eval_eq_zero_le_pred` and `exists_card_filter_eval_eq_zero` (1), `card_filter_eval_C_eq` (2), `card_filter_mul_eval_eq_zero_le`, `card_filter_mul_eval_eq_le` and `exists_card_filter_mul_eval_eq` (3), `finrank_expansion_reedSolomon` (4), `minDist_expansion_reedSolomon_one` (5), `le_minDist_expansion` and `sum_mul_choose_eq` (6), `le_minDist_expansion_one` (7) and `le_minDist_expansion_two` (8). |
| 12.6 · 386 | Remaining |  |
| 12.7 · 386 | Remaining | The existence of a maximizer is `exists_maximizer_concatenatedRateBound`. |
| 12.8 · 387 | Covered | `zyablov_bounds` and `tendsto_zyablov`. |
| 12.9 · 388 | Covered | `Wozencraft.range_encode_injective`. |
| 12.10 · 388 | Covered | `rate_cyclicCodeOfGen` (1), `BerlekampMasseyBCHForney.range_vecMulLinear_cyclicGeneratorMatrix` and `exists_cyclicCodeOfGen_eq_shortenLinear` (2), `injOn_cyclicCodeOfGen` (3), `Cslib.FieldTheory.OreStickelberger.pow_lt_mul_card_monicIrredOfDeg_add` and `Cslib.FieldTheory.OreStickelberger.mul_card_monicIrredOfDeg_bounds` (4), `card_filter_mem_cyclicCodeOfGen_le` and `exists_card_filter_mem_cyclicCodeOfGen_eq` (5) and `exists_le_minDist_cyclicCodeOfGen` (6). |
| 12.11 · 389 | Covered | `le_rate_goppaCode` (1), `goppaCode_X_add_C_pow_card` and `X_add_C_pow_card_ne` (2), `mul_card_goppaPolynomials_le` (3), `card_filter_mem_goppaCode_le` (4) and `exists_le_minDist_goppaCode` (5). Polynomials that vanish at a locator are left out of the family, which matters in degree one only. |
| 12.12 · 390 | Covered | `exists_hammingNorm_sub_le_of_decode_ne` and `card_filter_misled_le` (1), `sum_misled_hammingNorm_le` (2) and `average_cyclicCodeOfGen_qarySymmetric_le` (3). Parts 1 and 2 bound the event that some nonzero codeword is as close to the error word as zero is, which contains every decoding error. Part 2 bounds the joint probability, which is the printed bound times the probability of the condition. |
| 12.13 · 391 | Covered | `uniqueErasureDecode_erasureObservation_ne_some_iff` (1), `sum_uniqueErasureDecode_failure_given_mask_le` (2) and `existsUnique_average_cyclicCodeOfGen_erasure_lt` with `existsUnique_erasureAchievability_threshold` (3). |
| 12.14 · 391 | Covered | `average_wozencraft_qarySymmetric_le` and `existsUnique_average_wozencraft_erasure_lt`. |
| 12.15 · 391 | Covered | `average_goppaCode_qarySymmetric_le` and `existsUnique_average_goppaCode_erasure_lt`. The rate in the exponent is the designed rate. For a linear Goppa polynomial the length is at most half the field size, which `eventually_two_mul_le_pow` gives for large lengths. |

The notes on pp. 392–394 are outside this audit.
