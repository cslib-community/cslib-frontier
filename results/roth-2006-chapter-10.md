# Roth (2006), Chapter 10 coverage audit

Ron M. Roth, *Introduction to Coding Theory*, Cambridge University Press, 2006,
Chapter 10, *Codes in the Lee metric*, printed pp. 298–332.
[Publisher chapter](https://doi.org/10.1017/CBO9780511808968.011).
The chapter PDF used for this audit has SHA-256
`60bad2affcf790b6a2d382d411792a7c299ed5333d96493b5e5c5a5310d75025`.

Results 10.1–10.12 have Lean routes below. Results 10.13–10.15, which are in the notes, and most
problems remain.

The [Lean registry](../CslibFrontierResults/Entries/RothChapterTen.lean) records the main theorems.
Names below are in `Cslib.Code` unless qualified. Topic labels are descriptions, not quotations.

The author's
[second-printing changes](https://ronny.cswp.cs.technion.ac.il/wp-content/uploads/sites/54/2016/05/changes2007.pdf)
and [later errata](https://ronny.cswp.cs.technion.ac.il/wp-content/uploads/sites/54/2025/03/errata.pdf)
have no item that changes a statement used here. They do not mention the index in Example 10.3 noted below.

## Numbered results

| Item · page | Topic | Lean route or remaining work |
|---|---|---|
| Lemma 10.1 · 300 | Derivative of a quotient of power series | `Cslib.ForMathlib.PowerSeries.derivative_eq_of_mul_eq`, without division. |
| Lemma 10.2 · 301 | Newton’s identities | `Cslib.ForMathlib.PowerSeries.prod_mul_powerSumSeries`, and `Cslib.ForMathlib.PowerSeries.isNewtonPair_of_mul_eq` for the recursion on the coefficients. |
| Lemma 10.3 · 301 | Newton’s identities for a ratio | `Cslib.ForMathlib.PowerSeries.ratio_mul_powerSumSeries`. |
| Theorem 10.4 · 303 | Lee distance of alternant codes | `two_mul_le_minLeeDist_alternantCode`, which also allows a zero locator. The zero code has distance `⊤`. |
| Theorem 10.5 · 305 | Lee distance of GRS codes over a prime field | `two_mul_le_minLeeDist_grs`. |
| Lemma 10.6 · 309 | Degrees of the rows of Euclid’s algorithm | `PolynomialEuclid.degree_add_degree_lt`. |
| Proposition 10.7 · 309–310 | Solutions of the key equation among the rows of Euclid’s algorithm | `PolynomialEuclid.exists_approximation`, applied with `key_equation` in `mem_leeDecodeList_iff`. |
| Proposition 10.8 · 312 | Solutions of the key equation for GRS codes | `eq_rootMultiplicity_of_key_equation`, for polynomials that split over the prime field. |
| Theorem 10.9 · 316 | Lee distance of Berlekamp codes | `two_mul_add_one_le_minLeeDist_berlekampCode`. |
| Proposition 10.10 · 318 | Size of a Lee ball | `card_leeBall`. |
| Theorem 10.11 · 318 | Sphere packing | `card_mul_card_leeBall_le`, and `card_mul_card_leeBall_eq_iff` for perfect codes. |
| Theorem 10.12 · 320 | Gilbert–Varshamov bound | `exists_linearCode_le_minLeeDist`, with the hypothesis written without division. |
| Proposition 10.13 · 330 | Johnson bound | Remaining. |
| Lemma 10.14 · 332 | A limit of sequences | Remaining. |
| Theorem 10.15 · 332 | Elias bound | Remaining. |

## Worked examples and main text

| Item · page | Lean route or remaining work |
|---|---|
| Example 10.1 · 299 | Inline example in `LeeMetric.lean`, for the weights only. |
| Example 10.2 · 300 | Remaining. |
| Upper bound `p` for special locators · 304 | `minLeeDist_alternantCode_le`. |
| Figure 10.1 · 309 | `PolynomialEuclid.row`. |
| Figure 10.2 and its error radius · 309–312 | `leeDecode`, `leeDecode_eq_some`, `leeDecode_eq_none` and `length_leeDecodeList_le_two`. The definitions describe the result, not the running time. |
| Example 10.3 · 312 | Remaining as a computation. By hand, the second solution is at `h = 3`, as `4r₃ : 4t₃`; the book prints `h = 4`, and the ratio in the reverse order. `leeDecode_grs_eq_some` covers the decoder for every redundancy up to `p`. |
| Figure 10.3 · 317 | `berlekampDecode` and `berlekampDecode_eq_some`. The hypothesis is `2τ < p`, and the stopping rule is stated with remainders only. |
| Example 10.4 · 319 | `card_mul_card_leeBall_berlekampCode`. |
| Example 10.5 · 319 | `card_mul_card_leeBall_pair`. |

## Problems

| Problem · page | Status | Lean route or remaining work |
|---|---|---|
| 10.1 · 321 | Covered | `leeDist_eq_zero`, `leeDist_comm`, `leeDist_triangle` and `leeDist_eq_hammingDist`. |
| 10.2 · 321 | Covered | `minLeeDist_eq_iInf_leeNorm`. |
| 10.3 · 321 | Remaining | Gray maps. |
| 10.4 · 322 | Partial | The quotient rule is Lemma 10.1. The other rules are in Mathlib’s `PowerSeries.derivative` API. |
| 10.5–10.15 · 322–327 | Remaining | Problem 10.13 is not stated; Example 10.4 has the prime case. |

The remaining notes on pp. 327–332 are outside this audit.
