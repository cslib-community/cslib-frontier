<a id="dawar2015"></a>
## dawar2015

Anuj Dawar.
"The nature and power of fixed-point logic with counting."
*ACM SIGLOG News* 2(1), 8–21, 2015 (bibliography key `Dawar2015`), https://doi.org/10.1145/2728816.2728820 ; copy with the journal's page numbers at https://people.cs.umass.edu/~immerman/pub/DawarComplexityColumn1_1_2015.pdf (SHA-256 `36eb31b57b340208360424e34d98cd8c81078aabb71ba929ca061b06eae873db`).
Read firsthand in that copy on 2027-01-02: Section 2, pp. 9–11, with the definition of the logic (two sorts of variables; the number variables range over the natural numbers, and a term bounds each number quantifier) and Theorem 2.3 (p. 11, credited to Immerman and Lander: for each sentence there is a `k` such that structures equivalent in `C^k` agree on it).
Cited in [FiniteVariable/FixedPointCounting.lean](../../CslibFrontier/Logics/FirstOrder/FiniteVariable/FixedPointCounting.lean) for the corresponding statement about a logic with one sort of variables, and in [Operator/FixedPointCounting.lean](../../CslibFrontier/Logics/FirstOrder/Operator/FixedPointCounting.lean) for the range of the number variables.
No translation between the two logics is formalized.

<a id="gradelotto1993"></a>
## gradelotto1993

Erich Grädel and Martin Otto.
"Inductive definability with counting on finite structures."
*Computer Science Logic (CSL '92)*, Lecture Notes in Computer Science 702, 231–247, 1993 (bibliography key `GradelOtto1993`), https://doi.org/10.1007/3-540-56992-8_15 (printed edition not compared).
Authors' preprint (17 pp.): https://www.logic.rwth-aachen.de/pub/graedel/GrOt-csl92.ps (SHA-256 `009cfb29bb5f14e28f66968d7df526c0310de8463464488faba2841662fb7c90`).
Read firsthand in the preprint on 2027-01-02: Section 2.1 (pp. 3–4, the two-sorted logic with the numbers from `0` to the size of the structure, counting terms, and the remark that counting quantifiers give an equivalent definition) and Lemma 3.2 (p. 11, credited to Immerman: the logic is strictly contained in `C^ω_{∞ω}`).
Cited in [FiniteVariable/FixedPointCounting.lean](../../CslibFrontier/Logics/FirstOrder/FiniteVariable/FixedPointCounting.lean) for the inclusion, and in [Operator/FixedPointCounting.lean](../../CslibFrontier/Logics/FirstOrder/Operator/FixedPointCounting.lean) for the definition of the logic.
The library theorem is about a logic with one sort of variables, and the strictness is not formalized.
