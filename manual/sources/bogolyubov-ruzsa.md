<a id="bogolyubov1939"></a>
## bogolyubov1939

N. Bogolyubov.
"Sur quelques propriétés arithmétiques des presque-périodes."
*Annales de la Chaire de Physique Mathématique de Kiev* 4:185-205, 1939 (bibliography key `Bogolyubov1939`).
Historical origin of the Bogolyubov lemma on iterated sumsets; the French text was not directly inspected, and bibliographic metadata was verified against [Sanders](#sanders2012) References (p. 27).

<a id="chang2002"></a>
## chang2002

Mei-Chu Chang.
"A polynomial bound in Freiman's theorem."
*Duke Mathematical Journal* 113(3):399-419, 2002 (bibliography key `Chang2002`), https://doi.org/10.1215/S0012-7094-02-11331-3 . Paywalled journal text not directly inspected; bibliographic metadata verified via Crossref API on 2027-01-01 UTC.
Primary reference for Chang's large-spectrum dimension bound, whose `F_2^n` formulation is verified firsthand in [Sanders](#sanders2012) Lemma A.4 (p. 26) and [Lovett](#lovett2015) Theorem 5.1 (p. 11).

<a id="crootsisask2010"></a>
## crootsisask2010

Ernie Croot and Olof Sisask.
"A Probabilistic Technique for Finding Almost-Periods of Convolutions."
*Geometric and Functional Analysis* 20(6):1367-1396, 2010 (bibliography key `CrootSisask2010`), https://doi.org/10.1007/s00039-010-0101-8 (paywalled journal edition not directly inspected).
Preprint arXiv:1003.2978v2 [math.NT], 14 September 2010 (29 pp.), https://arxiv.org/abs/1003.2978 (SHA-256 `9f853746080df14de1705ca0f7a252c3917b1e141a923790422b60ce190bec1d`).
Checked firsthand against arXiv:1003.2978v2 on 2027-01-01 UTC: Proposition 1.1 and Corollary 1.2 (local and global `L^2`-almost-periodicity, p. 3), Proposition 1.3 and Corollary 1.4 (local and global `L^p`-almost-periodicity, pp. 3-4), Theorems 1.6-1.8 (pp. 5-6), Proposition 3.1 (pp. 10-11), and Proposition 3.3 (pp. 12-13).
Formalized in general finite additive groups (via Rademacher symmetrization and Khintchine's inequality, following [Sanders](#sanders2012) Lemma 4.3) in [AlmostPeriodicity.lean](../../CslibFrontier/Foundations/Combinatorics/Additive/BogolyubovRuzsa/AlmostPeriodicity.lean).

<a id="greenruzsa2007"></a>
## greenruzsa2007

Ben Green and Imre Z. Ruzsa.
"Freiman's theorem in an arbitrary abelian group."
*Journal of the London Mathematical Society* 75(1):163-175, 2007 (bibliography key `GreenRuzsa2007`), https://doi.org/10.1112/jlms/jdl021 . Paywalled journal text not directly inspected; bibliographic metadata verified via Crossref API on 2027-01-01 UTC.
Classical reference for Freiman modeling in bounded-exponent abelian groups (cited in [Sanders](#sanders2012) Appendix A, p. 25, Proposition 6.1).

<a id="kelleymeka2023"></a>
## kelleymeka2023

Zander Kelley and Raghu Meka.
"Strong Bounds for 3-Progressions."
In *2023 IEEE 64th Annual Symposium on Foundations of Computer Science (FOCS)*, pages 933-973, IEEE, 2023 (bibliography key `KelleyMeka2023`), https://doi.org/10.1109/FOCS57990.2023.00059 (paywalled proceedings edition not directly inspected).
Preprint arXiv:2302.05537v6 [math.NT], 28 October 2024 (79 pp.), https://arxiv.org/abs/2302.05537 (SHA-256 `9379ea8589f59471d9cf50daf5c48bde9b6a9adac0d101c7e46e944276c02231`).
SHA-256 verified firsthand on 2027-01-01 UTC; provides approximate Bogolyubov invariance (Theorem 1.11, p. 4) and counting sifting (Section 4.1 Proposition 4.1, Lemma 4.2, and Remark 4.3, pp. 17-20).

<a id="lovett2015"></a>
## lovett2015

Shachar Lovett.
"An Exposition of Sanders' Quasi-Polynomial Freiman-Ruzsa Theorem."
*Theory of Computing, Graduate Surveys* 6:1-14, 2015 (bibliography key `Lovett2015`), https://doi.org/10.4086/toc.gs.2015.006 . Open-access CC-BY PDF https://theoryofcomputing.org/articles/gs006/gs006.pdf (14 pp., published 29 July 2015; SHA-256 `c5db04d1603b13f46f020d82243d5bbdec1c7dfdf53d3373502a9f909086edc6`).
Checked firsthand against `gs006.pdf` on 2027-01-01 UTC: Theorems 1.3-1.4 (p. 3), Sections 3.1-3.2 and Claim 3.2 (pp. 6-7), Lemmas 4.1-4.2 and Theorem 4.3 / Corollary 4.4 (pp. 7-10), and Theorem 5.1 / Section 5 (pp. 10-12).
Note a minor discrepancy in `gs006.pdf`: Theorem 1.3 (p. 3) states `|Span(A_0)| <= |A|`, whereas Section 3.1 (p. 6) proves `|Span(A_0)| <= 2 |V| <= 2 K^5 |A_0|` because `V subset 4A` can have `|V| > |A|`; shrinking `V` to a sub-subspace `V' <= V` of size `|A|/2 < |V'| <= |A|` resolves the gap.
Section 4 (Lemmas 4.1-4.2) is formalized in [AlmostPeriodicity.lean](../../CslibFrontier/Foundations/Combinatorics/Additive/BogolyubovRuzsa/AlmostPeriodicity.lean).

<a id="ruzsa1994"></a>
## ruzsa1994

Imre Z. Ruzsa.
"Generalized arithmetical progressions and sumsets."
*Acta Mathematica Hungarica* 65(4):379-388, 1994 (bibliography key `Ruzsa1994`), https://doi.org/10.1007/BF01876039 . Paywalled journal text not directly inspected; bibliographic metadata verified via Crossref API on 2027-01-01 UTC.
Classical source for Freiman modeling and generalized arithmetic progressions in sumsets.

<a id="ruzsa1999"></a>
## ruzsa1999

Imre Z. Ruzsa.
"An analog of Freiman's theorem in groups."
*Astérisque* 258:323-326, 1999 (bibliography key `Ruzsa1999`), https://www.numdam.org/item/AST_1999__258__323_0/ . Article text not directly inspected; bibliographic metadata verified against [Sanders](#sanders2012) References (p. 28).
Classical reference for the torsion-group Freiman-Ruzsa theorem.

<a id="sanders2011"></a>
## sanders2011

Tom Sanders.
"On Roth's theorem on progressions."
*Annals of Mathematics* 174(1):619-636, 2011 (bibliography key `Sanders2011`), https://doi.org/10.4007/annals.2011.174.1.20 (paywalled journal edition not directly inspected).
Preprint arXiv:1011.0104v3 [math.CA], 30 May 2011 (16 pp.), https://arxiv.org/abs/1011.0104 (SHA-256 `76c7daea1c7b5343175d1b374c46e72969d30bf42911b977dc6dd6a7e3711e4d`).
Disambiguation note: arXiv:1011.0104 is Sanders's Roth's theorem paper (SHA-256 verified firsthand on 2027-01-01 UTC), distinct from Sanders's Bogolyubov-Ruzsa paper [Sanders](#sanders2012) (arXiv:1011.0107).

<a id="sanders2012"></a>
## sanders2012

Tom Sanders.
"On the Bogolyubov-Ruzsa lemma."
*Analysis & PDE* 5(3):627-655, 2012 (bibliography key `Sanders2012`), https://doi.org/10.2140/apde.2012.5.627 (paywalled journal edition not directly inspected).
Preprint arXiv:1011.0107v2 [math.CA], 3 December 2012 (28 pp.), https://arxiv.org/abs/1011.0107 (SHA-256 `11c8c48f275adc1f592c2e64a01d68945d95af65cc268beae540e4ee4a6d0aa4`).
Checked firsthand against arXiv:1011.0107v2 on 2027-01-01 UTC: Section 4 Propositions 4.1-4.2 and Lemma 4.3 (pp. 5-7), Theorem 11.1 (p. 23), and Appendix A Theorem A.1, Corollary A.2, and Lemmas A.3-A.4 (pp. 25-27).
Section 4 (Lemma 4.3 and Propositions 4.1-4.2) and Lemma A.3 are formalized in [AlmostPeriodicity.lean](../../CslibFrontier/Foundations/Combinatorics/Additive/BogolyubovRuzsa/AlmostPeriodicity.lean).

<a id="schoen2011"></a>
## schoen2011

Tomasz Schoen.
"Near optimal bounds in Freiman's theorem."
*Duke Mathematical Journal* 158(1):1-12, 2011 (bibliography key `Schoen2011`), https://doi.org/10.1215/00127094-1276283 . Paywalled journal text not directly inspected; bibliographic metadata verified via Crossref API on 2027-01-01 UTC.
Historical context on quantitative Freiman's theorem bounds preceding [Sanders](#sanders2012).

<a id="schoensisask2016"></a>
## schoensisask2016

Tomasz Schoen and Olof Sisask.
"Roth's theorem for four variables and additive structures in sums of sparse sets."
*Forum of Mathematics, Sigma* 4, 2016 (bibliography key `SchoenSisask2016`), https://doi.org/10.1017/fms.2016.2 , preprint arXiv:1408.2568v1 [math.CO], 11 August 2014, https://arxiv.org/abs/1408.2568 . Full text not directly inspected; bibliographic metadata verified via Crossref and arXiv APIs on 2027-01-01 UTC.
Follow-up paper refining Croot-Sisask almost-periodicity in sparse sumsets.

<a id="taovu2006"></a>
## taovu2006

Terence Tao and Van H. Vu.
*Additive Combinatorics.*
Cambridge Studies in Advanced Mathematics, volume 105, Cambridge University Press, 2006 (bibliography key `TaoVu2006`), ISBN 978-0-521-85386-6, https://doi.org/10.1017/CBO9780511755149 . Monograph text not directly inspected; bibliographic metadata verified via Crossref API on 2027-01-01 UTC.
Standard reference for additive combinatorics conventions, sumsets, and Ruzsa calculus.
