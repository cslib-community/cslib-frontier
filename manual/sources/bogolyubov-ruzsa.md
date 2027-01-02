<a id="crootsisask2010"></a>
## crootsisask2010

Ernie Croot and Olof Sisask.
"A Probabilistic Technique for Finding Almost-Periods of Convolutions."
*Geometric and Functional Analysis* 20(6):1367-1396, 2010 (bibliography key `CrootSisask2010`), https://doi.org/10.1007/s00039-010-0101-8 (paywalled journal edition not directly inspected).
Preprint arXiv:1003.2978v2 [math.NT], 14 September 2010 (29 pp.), https://arxiv.org/abs/1003.2978 (SHA-256 `9f853746080df14de1705ca0f7a252c3917b1e141a923790422b60ce190bec1d`).
Checked firsthand against arXiv:1003.2978v2 on 2027-01-01 UTC: Proposition 1.1 and Corollary 1.2 (local and global `L^2`-almost-periodicity, p. 3), Proposition 1.3 and Corollary 1.4 (local and global `L^p`-almost-periodicity, pp. 3-4), Theorems 1.6-1.8 (pp. 5-6), Proposition 3.1 (pp. 10-11), and Proposition 3.3 (pp. 12-13).
Formalized in general finite additive groups (via Rademacher symmetrization and Khintchine's inequality, following [Sanders](#sanders2012) Lemma 4.3) in [AlmostPeriodicity.lean](../../CslibFrontier/Foundations/Combinatorics/Additive/BogolyubovRuzsa/AlmostPeriodicity.lean).
Applied in [BogolyubovRuzsa.lean](../../CslibFrontier/Foundations/Combinatorics/Additive/BogolyubovRuzsa.lean) to prove Sanders's approximate Bogolyubov lemma.

<a id="lovett2015"></a>
## lovett2015

Shachar Lovett.
"An Exposition of Sanders' Quasi-Polynomial Freiman-Ruzsa Theorem."
*Theory of Computing, Graduate Surveys* 6:1-14, 2015 (bibliography key `Lovett2015`), https://doi.org/10.4086/toc.gs.2015.006 . Open-access CC-BY PDF https://theoryofcomputing.org/articles/gs006/gs006.pdf (14 pp., published 29 July 2015; SHA-256 `c5db04d1603b13f46f020d82243d5bbdec1c7dfdf53d3373502a9f909086edc6`).
Checked firsthand against `gs006.pdf` on 2027-01-01 UTC: Theorems 1.3-1.4 (p. 3), Sections 3.1-3.2 and Claim 3.2 (pp. 6-7), Lemmas 4.1-4.2 and Theorem 4.3 / Corollary 4.4 (pp. 7-10), and Theorem 5.1 / Section 5 (pp. 10-12).
Note two minor discrepancies in `gs006.pdf`: Theorem 1.3 (p. 3) states `|Span(A_0)| <= |A|`, whereas Section 3.1 (p. 6) proves `|Span(A_0)| <= 2 |V| <= 2 K^5 |A_0|` because `V subset 4A` can have `|V| > |A|`, and literal unshifted `|Span(A_0)| <= |A|` fails for `A = {e_0}` with `e_0 != 0` at `K = 1` (where `A_0 = {e_0}` has `|Span({e_0})| = 2 > 1 = |A|`); Lean improves the cover by shrinking `V` to a sub-subspace `V' <= V` of size `min |V| (|A| / 2) <= |V'| <= |A|` and proves the shifted span correction `|Span(s + A_0)| <= |A|`.
Section 4 (Lemmas 4.1-4.2) is formalized in [AlmostPeriodicity.lean](../../CslibFrontier/Foundations/Combinatorics/Additive/BogolyubovRuzsa/AlmostPeriodicity.lean).
Section 3.2 (Claim 3.2 minimal linear Freiman modeling and an order-8 pullback refinement tightening `t = 12` to `t = 8` without translating `0 in A` first) and Section 3.1's coset-cover and shifted small-span extraction (improved via subspace shrinking to `|V'| <= |A|` and the shifted span correction `|Span(s + A_0)| <= |A|`) are formalized in [Modeling.lean](../../CslibFrontier/Foundations/Combinatorics/Additive/BogolyubovRuzsa/Modeling.lean).
In [BogolyubovRuzsa.lean](../../CslibFrontier/Foundations/Combinatorics/Additive/BogolyubovRuzsa.lean), Section 5 and Theorem 1.4 are formalized with explicit constants using the uniform `log_2(2K)` bound of [Sanders](#sanders2012) Appendix A.2 (Lovett's displayed bound in Theorem 1.4 at `K = 1` is `|V| >= |A|`, consistent with a doubling-one coset), and Theorem 1.3 is formalized in the shrunk coset-cover and shifted-span form (`sanders_qpfr_coset_cover`, `sanders_qpfr_subset_span`, `exists_sanders_qpfr_cover_and_span`) rather than the literal unshifted statement.

<a id="sanders2012"></a>
## sanders2012

Tom Sanders.
"On the Bogolyubov-Ruzsa lemma."
*Analysis & PDE* 5(3):627-655, 2012 (bibliography key `Sanders2012`), https://doi.org/10.2140/apde.2012.5.627, public publisher PDF https://msp.org/apde/2012/5-3/apde-v5-n3-p05-p.pdf (SHA-256 `6b8ad6d1a7fb8c265b3263aa995aca37f7d9a2c9659354959e34351523f9f0f7`).
Preprint arXiv:1011.0107v2 [math.CA], 3 December 2012 (28 pp.), https://arxiv.org/abs/1011.0107 (SHA-256 `11c8c48f275adc1f592c2e64a01d68945d95af65cc268beae540e4ee4a6d0aa4`).
Checked firsthand against arXiv:1011.0107v2 on 2027-01-01 UTC (Section 4 Propositions 4.1-4.2 and Lemma 4.3, pp. 5-7; Section 10, p. 17; Theorem 11.1, p. 23; Appendix A Theorem A.1, Corollary A.2, and Lemmas A.3-A.4, pp. 25-27) and against the public publisher PDF `apde-v5-n3-p05-p.pdf` on 2027-01-02 UTC (Section 10, p. 643; Theorem 11.1, p. 649; Appendix, pp. 651-652).
Section 4 (Lemma 4.3 and Propositions 4.1-4.2) and Lemma A.3 are formalized in [AlmostPeriodicity.lean](../../CslibFrontier/Foundations/Combinatorics/Additive/BogolyubovRuzsa/AlmostPeriodicity.lean).
Appendix A's order-8 modeling reduction (extending the order-2 projection argument of Green and Ruzsa, `arXiv:math/0505198v2`, Proposition 6.1, PDF p. 12) and the Lean order-8 subspace pullback refinement are formalized in [Modeling.lean](../../CslibFrontier/Foundations/Combinatorics/Additive/BogolyubovRuzsa/Modeling.lean).
In [BogolyubovRuzsa.lean](../../CslibFrontier/Foundations/Combinatorics/Additive/BogolyubovRuzsa.lean), Appendix A (Theorem A.1 and Corollary A.2) is formalized with explicit constants; Section 10 serves as background for the independent one-set approximate result (`sanders_approximate_bogolyubov_f2`); and Theorem 11.1 is covered only in the finite exponent-two, `S = A`, asymptotically equivalent form (`|A|` vs `|A + A|`, with the factor `<= K` absorbed into the `log^4` exponent).
