# Roth (2006), Chapter 11 coverage audit

Ron M. Roth, *Introduction to Coding Theory*, Cambridge University Press, 2006,
Chapter 11, *MDS codes*, printed pp. 333–364.
[Publisher chapter](https://doi.org/10.1017/CBO9780511808968.012).
The chapter PDF used for this audit has SHA-256
`dc23ce8a5ef00b978659a6bbd29f8bdd2613d651e61bea1ed1e2ea8961d12e6e`.

Results 11.1–11.15 and 11.17–11.26 have Lean routes below, some of them with a corrected
hypothesis. Conjecture 11.16 is open. It is stated, and proved only for
at most seven elements. Proposition 11.27 is cited by the book without a proof, and it and Corollary 11.28 remain.

The [Lean registry](../CslibFrontierResults/Entries/RothChapterEleven.lean) records the main theorems.
Names below are in `Cslib.Code` unless qualified. Topic labels are descriptions, not quotations.

The author's
[second-printing changes](https://ronny.cswp.cs.technion.ac.il/wp-content/uploads/sites/54/2016/05/changes2007.pdf)
and [later errata](https://ronny.cswp.cs.technion.ac.il/wp-content/uploads/sites/54/2025/03/errata.pdf)
do not mention the corrections listed here: 11.5 fails for a single row or column when the length
exceeds `q + 1`, and its criterion by minors is proved for at least two rows and two columns. 11.19
needs `k ≥ 2`, and 11.20 needs `n ≥ k + 2`. The method on p. 345 needs `K ≥ 3`: for `q = 4`, `K = 2`
and `N = 5` it would give greatest length 5 for dimension 3, where `mdsMaxLength_three_of_even` gives
6. Problem 11.13 fails for a single row of `q + 1` nonzero entries with `q ≥ 3`. Lean has
counterexamples to the printed forms of 11.19 and 11.20. The remarks on 11.5, the method and Problem
11.13 have no counterexample in Lean.

## Numbered results

| Item · page | Topic | Lean route or remaining work |
|---|---|---|
| Lemma 11.1 · 333 | Distance and projections | `isLeast_injOn_restrict`. |
| Corollary 11.2 · 334 | Singleton bound | `card_le_pow_of_le_minDist`. |
| Proposition 11.3 · 334 | MDS codes as orthogonal arrays | `le_minDist_iff_bijective_restrict`, for codes with `q ^ k` words. The book includes this size in the equivalence. |
| Proposition 11.4 · 335 | Criteria for linear MDS codes | `Cslib.Code.MacWilliamsGleason.isMDSCode_tfae`. |
| Proposition 11.5 · 336 | Extended Cauchy matrices | `Cslib.ForMathlib.Matrix.isExtendedCauchy_iff_minors`, for at least two rows and two columns, and `isExtendedGRS_range_fromCols_one_iff`. |
| Proposition 11.6 · 338 | Lower bounds for the length | `mdsMaxLength_one`, `add_one_le_mdsMaxLength`, `card_add_one_le_mdsMaxLength` and `card_add_two_le_mdsMaxLength`. |
| Lemma 11.7 · 339 | Dimension two | `mdsMaxLength_two_le`. |
| Lemma 11.8 · 339 | One more dimension | `mdsMaxLength_succ_le`. |
| Lemma 11.9 · 339 | Ratios of two enumerations | `image_div_eq_compl`. |
| Lemma 11.10 · 340 | Dimension three | `mdsMaxLength_le` and `mdsMaxLength_three_le_of_odd`. |
| Lemma 11.11 · 340 | Upper bounds for the length | `mdsMaxLength_le` and `mdsMaxLength_le_of_odd`. |
| Lemma 11.12 · 341 | Duality | `mdsMaxLength_sub_add_one_le`. |
| Lemma 11.13 · 341 | Large dimensions | `mdsMaxLength_le_add_one`. |
| Lemma 11.14 · 341 | Dimension `q − 1` | `mdsMaxLength_card_sub_one_le_of_odd`. |
| Proposition 11.15 · 341 | Exact values | `mdsMaxLength_one`, `mdsMaxLength_two`, `mdsMaxLength_three_of_odd`, `mdsMaxLength_three_of_even`, `mdsMaxLength_card_sub_one_of_odd` and `mdsMaxLength_of_card_le`. |
| Conjecture 11.16 · 342 | The MDS conjecture | The proposition `MDSConjecture`, which is not asserted. `mdsConjecture_iff` restates it as the cases that Proposition 11.15 leaves open, and `mdsConjecture_of_card_le` proves it for at most seven elements. |
| Lemma 11.17 · 342 | Threshold and length | `mdsMaxLength_eq_of_grsThreshold_le`. |
| Lemma 11.18 · 342 | Threshold for dimension two | `grsThreshold_two`. |
| Lemma 11.19 · 343 | Two punctured codes | `IsExtendedGRS.of_two_punctureLinear` and `exists_not_isExtendedGRS_of_punctureLinear`. |
| Lemma 11.20 · 343 | Two shortened codes | `IsExtendedGRS.of_two_shortenLinear` and `exists_not_isExtendedGRS_of_shortenLinear`. |
| Lemma 11.21 · 343 | Threshold from one length | `grsThreshold_le_of_forall`. |
| Lemma 11.22 · 343 | Threshold of the next dimension | `grsThreshold_succ_le`. |
| Lemma 11.23 · 344 | Duality for the threshold | `grsThreshold_sub_le`. |
| Proposition 11.24 · 344 | Two intervals of dimensions | `grsThreshold_le_of_mem_intervals` and `mdsMaxLength_eq_of_mem_intervals`. |
| Proposition 11.25 · 347 | Segre’s theorem | `isExtendedGRS_of_finrank_eq_three_of_odd`, for every odd `q`. The book assumes `q ≥ 5`. |
| Proposition 11.26 · 350 | Dimensions `4` and `q − 2` | `mdsMaxLength_four_of_odd` and `mdsMaxLength_card_sub_two_of_odd`, for odd `q ≥ 5`. |
| Proposition 11.27 · 351 | Thas’s theorem | Remaining. The book gives no proof. |
| Corollary 11.28 · 351 | Consequences of 11.27 | Remaining. |

## Worked examples and main text

| Item · page | Lean route or remaining work |
|---|---|
| The threshold `Γ_q(k)` · 342 | `grsThreshold`. The minimum is over lengths `N ≥ k`, and it is capped at `q + 2`. Read literally, the printed minimum is `q + 3` for `k = 3` and even `q`, where p. 345 gives `q + 2`. |
| Example 11.1 · 337 | Remaining. |
| Extended GRS codes are MDS · 336 | `IsExtendedGRS.isMDSCode`. |
| Tables 11.1–11.3 · 338, 363–364 | Remaining. |
| Method for the MDS conjecture · 345 | `mdsMaxLength_eq_of_forall_isExtendedGRS`, for `K ≥ 3`. The book allows every positive `K`. |
| Example 11.2 · 345 | `grsThreshold_three_le_of_odd`, with `mdsMaxLength_three_of_odd`, `mdsMaxLength_four_of_odd`, `mdsMaxLength_card_sub_two_of_odd` and `mdsMaxLength_card_sub_one_of_odd`. |

## Problems

| Problem · page | Status | Lean route or remaining work |
|---|---|---|
| 11.1–11.7 · 351–355 | Remaining |  |
| 11.8 · 356 | Covered | `Cslib.ForMathlib.Matrix.isExtendedCauchy_option_iff`. |
| 11.9–11.11 · 356–358 | Remaining |  |
| 11.12 · 359 | Covered | `natCast_le_mdsMaxLength_sub_iff`. |
| 11.13 · 359 | Partial | `Cslib.ForMathlib.Matrix.IsExtendedCauchy.of_two_deletions`, for at least two rows and more than three columns. The question about three columns remains. |
| 11.14 · 359 | Covered | Lemma 11.19, with `k ≥ 2`. |
| 11.15 · 360 | Covered | Lemma 11.20, with `n ≥ k + 2`. |
| 11.16 · 360 | Covered | `le_grsThreshold_sub_sub_one`. |
| 11.17–11.18 · 360 | Remaining |  |

The notes on pp. 361–364 are outside this audit.
