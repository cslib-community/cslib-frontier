# Roth (2006), Chapter 14 coverage audit

Ron M. Roth, *Introduction to Coding Theory*, Cambridge University Press, 2006,
Chapter 14, *Trellis and convolutional codes*, printed pp. 452–520.
[Publisher chapter](https://doi.org/10.1017/CBO9780511808968.015).
The chapter PDF used for this audit has SHA-256
`4629056f3ef44e75d2d50196ff1a0d3534628a1565ee52f9a418475a9ec51241`.

Results 14.1–14.7 were in the library before this audit, in topic entries of the registry.
Proposition 14.8 is cited by the book without a proof and remains. This audit adds the problems on
realizations, reachability, observability, generators, distance and error bounds.

The [Lean registry](../CslibFrontierResults/Entries/RothChapterFourteen.lean) records the main theorems.
Names below are in `Cslib.Code` unless qualified. Topic labels are descriptions, not quotations.

The author's
[second-printing changes](https://ronny.cswp.cs.technion.ac.il/wp-content/uploads/sites/54/2016/05/changes2007.pdf)
and [later errata](https://ronny.cswp.cs.technion.ac.il/wp-content/uploads/sites/54/2025/03/errata.pdf)
were compared with the chapter. The first corrects the hint of Problem 14.15(2), condition (iii) of
Problem 14.31, whose sequences are vectors of power series, and parts 1 and 3 of Problem 14.32. The
PDF used here already contains these four changes. The second has no item for this chapter. Neither mentions that condition (ii) needs the same change, or that in Problem 14.30(1) the self-loops at
zero have to be counted without the tag weight. Both points were found by hand.

## Numbered results

| Item · page | Topic | Lean route or remaining work |
|---|---|---|
| Proposition 14.1 · 462 | Rates of trellis block codes | `Trellis.Encoder.blockCode_rates`. |
| Proposition 14.2 · 475 | Response of a linear machine | `LinearStateMachine.range_output`. |
| Proposition 14.3 · 476 | Lossless machines | `LinearStateMachine.lossless_iff_rank`. |
| Lemma 14.4 · 493 | Pairwise error bound | `memoryless_likelihood_le_bhattacharyya`. |
| Proposition 14.5 · 498 | Minors of a noncatastrophic generator | `nonCatastrophic_iff_gcd_eq_X_pow`. |
| Proposition 14.6 · 499 | A noncatastrophic generator exists | `exists_nonCatastrophic_generator`. |
| Theorem 14.7 · 500 | Catastrophic machines | `LinearStateMachine.lossless_iff_rank`, `LinearStateMachine.deterministic_iff_rank` and `LinearStateMachine.lossless_and_noCatastrophicCycle_iff`. The matrix step is `nonCatastrophic_iff_fullRank_eval`. |
| Proposition 14.8 · 518 | Cited in the notes | Remaining. |

## Worked examples and main text

| Item · page | Lean route or remaining work |
|---|---|
| Maximum-likelihood decoding, §14.3 · 466–469 | `Trellis.Encoder.exists_viterbi_maximum_likelihood`. |
| Free distance of a linear machine · 478–479 | `LinearStateMachine.freeDist_eq_iInf_streamWeight`. |
| Enumerators, (14.30)–(14.34) · 487–488 | `LinearStateMachine.mk_fundamentalSum`. |
| Bound on the message error, (14.43) · 494 | `LinearStateMachine.off_path_le` bounds the path error, which contains the message error. |
| Examples 14.1–14.4, 14.6, 14.7 and 14.10 · 453–477 | Not checked. |
| Examples 14.5, 14.11 and 14.18 · 463, 479, 494 | In the library before this audit. |
| Examples 14.8 (second generator), 14.9, 14.12–14.17 and 14.19 · 472–496 | Remaining. |

## Problems

| Problem · page | Status | Lean route or remaining work |
|---|---|---|
| 14.1, 14.2, 14.4, 14.7 · 501–504 | Remaining |  |
| 14.3 · 501 | Covered | Mathlib’s `Nat.exists_mem_closure_of_ge`. |
| 14.14 · 507 | Covered | Mathlib’s field structure on `HahnSeries` and its map from `RatFunc` to `LaurentSeries`. |
| 14.5 · 503 | Partial | `Trellis.Encoder.anticipation_eq_zero_iff` (1), `Trellis.Encoder.DeterminesFirstTag.take_eq` (3), and `Trellis.Encoder.lossless_of_anticipation_lt_top` with `LinearStateMachine.lossless_iff_anticipation_lt_top` (4). These cover regular digraphs, with one edge out of each state for each tag; the source allows any labeled digraph. Of part 2, the anticipation of the first graph is a private example in `TrellisAnticipation.lean`, and the graph with infinite anticipation remains. |
| 14.6 · 503 | Partial | The conclusion only, `Trellis.Encoder.blockCode_rates`. The chain of inequalities in part 1 is not stated. |
| 14.15 · 508 | Partial | The conclusion only, `LinearStateMachine.lossless_iff_rank`. |
| 14.8 · 504 | Covered | `LinearStateMachine.isHom_conj`. |
| 14.9 · 505 | Covered | `LinearStateMachine.exists_state_eq_iff`, `LinearStateMachine.irreducible_iff_rank`, `LinearStateMachine.forall_exists_state_eq_iff` and `LinearStateMachine.span_reachMatrix_le`. |
| 14.10 · 505 | Covered | `LinearStateMachine.Irreducible.exists_state_eq`. |
| 14.11 · 505 | Covered | `LinearStateMachine.mem_reachable_iff`, `LinearStateMachine.exists_state_zero_eq_iff`, `LinearStateMachine.nextState_mem_reachable`, `LinearStateMachine.exists_state_eq_of_mem` and `LinearStateMachine.exists_irreducible_isHom`. |
| 14.12 · 506 | Covered | `LinearStateMachine.coe_pathCode` and `LinearStateMachine.le_finrank_pathCode`. |
| 14.13 · 506 | Covered | `LinearStateMachine.span_col_obsMatrix_le`, `LinearStateMachine.distinguishable_tfae`, `LinearStateMachine.observable_iff_rank`, `LinearStateMachine.finrank_unobservable`, `LinearStateMachine.mem_unobservable_iff`, `LinearStateMachine.vecMul_P_mem_unobservable` and `LinearStateMachine.exists_observable_isHom`. |
| 14.16 · 509 | Partial | `LinearStateMachine.determinesFirstTag_of_not_dvd_det` for part 2. The identity in part 1 is not stated. |
| 14.17–14.19 · 509–511 | Covered | `LinearStateMachine.realization`, `LinearStateMachine.coe_mul_response_realization` and `LinearStateMachine.exists_response_eq`. |
| 14.20 · 511 | Partial | `LinearStateMachine.range_output_constant`. It does not state that the machine with one state is lossless, or the dimension of the block code. |
| 14.21 · 511–512 | Covered | `span_row_eq_iff`. |
| 14.22 · 512 | Covered | `freeDist_wynerAsh`. The lower bound alone is `three_le_freeDist_wynerAsh`. |
| 14.23 · 512 | Covered | `LinearStateMachine.exists_freeDist_le_minDist`. |
| 14.24, 14.26, 14.28, 14.29 · 512–514 | Remaining |  |
| 14.25 · 513 | Covered | `LinearStateMachine.fundamentalSum_eq_zero_of_subsingleton` and `LinearStateMachine.fundamentalSum_one_add`. |
| 14.27 · 514 | Covered | `bhattacharyya_erasureChannel`, with the bound from `LinearStateMachine.off_path_le`. |
| 14.30 · 515 | Partial | `LinearStateMachine.off_tag_le` for part 3. Parts 1, 2 and 4 remain. |
| 14.31 · 516 | Covered | `LinearStateMachine.noCatastrophicCycle_iff`. |
| 14.32 · 516 | Partial | The conclusion only, `nonCatastrophic_iff_gcd_eq_X_pow`. |
| 14.33 · 517 | Covered | `systematic_tfae` and `exists_systematic_supercode`. |
| 14.34 · 518 | Covered | `LinearStateMachine.lossless_and_noCatastrophicCycle_iff`. |

The other notes on pp. 518–520 are outside this audit.
