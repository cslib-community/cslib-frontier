<a id="dattaetal2018"></a>
## dattaetal2018

Samir Datta, Raghav Kulkarni, Anish Mukherjee, Thomas Schwentick, and Thomas Zeume.
"Reachability is in DynFO."
*Journal of the ACM* 65(5), Article 33, 2018 (bibliography key `DattaEtAl2018`), https://doi.org/10.1145/3212685 (published edition not compared).
Read firsthand on 2027-01-02 in [arXiv:1502.07467v3](https://arxiv.org/abs/1502.07467v3) (33 pp., SHA-256 `2d4077316310fe453143bdc612a16f3b6b6410bca7ff8326b4aea288490a6e91`): the overview of earlier results on p. 4, Section 2.1 (pp. 5–6, databases and queries), Section 3.1 (pp. 7–9, dynamic programs, and the classes DynFO, DynFO(+,×) and non-uniform DynFO), Proposition 4 (p. 11, closure of DynFO under bounded first-order truth-table reductions), and Section 4.4 (pp. 16–21, Proposition 7 with the order of activation on p. 20 and the remark on domains of even size on p. 21).
[Dynamic/Basic.lean](../../CslibFrontier/Logics/FirstOrder/Dynamic/Basic.lean) follows the definition of DynFO in Section 3.1, with a formula for the answer as in its footnote 3.
Page 4 says that reachability in undirected graphs is in DynFO, and credits the 1994 conference version of [PatnaikImmerman1997](#patnaikimmerman1997).
The main result, Theorem 5 (p. 12, reachability in directed graphs is in DynFO), implies this with Proposition 4; neither is formalized.
The order of activation in the proof of Proposition 7 is taken from Etessami (PODS 1998), as cited there; that paper was not read.

<a id="patnaikimmerman1997"></a>
## patnaikimmerman1997

Sushant Patnaik and Neil Immerman.
"Dyn-FO: A Parallel, Dynamic Complexity Class."
*Journal of Computer and System Sciences* 55(2), 199–209, 1997 (bibliography key `PatnaikImmerman1997`), https://doi.org/10.1006/jcss.1997.1520 (published edition not compared).
Read firsthand on 2027-01-02 in the authors' copy, https://people.cs.umass.edu/~immerman/pub/dynfo.pdf (19 pp., SHA-256 `897f39f5ed0de816f2817ca5cf249b4f7af48c7ce380c61fd52db2887b02dc87`): Section 2 (p. 3, first-order logic with order and BIT), Section 3.1 (p. 6, Dyn-C and Dyn-FO), and Section 4 with Theorem 4.1 and its proof (pp. 7–9).
Theorem 4.1 says that reachability in undirected graphs is in Dyn-FO.
Footnote 2 (p. 8) says that the edges can be ordered by their order of insertion if no order of the vertices is given.
[Dynamic/UndirectedReachability.lean](../../CslibFrontier/Logics/FirstOrder/Dynamic/UndirectedReachability.lean) proves a variant without a built-in order, in which one change inserts or deletes one arc of a directed graph.
Its update formulas are not those of the paper.
Three details have to be added to the printed formulas on pp. 8–9: PV must contain the triples `(x, x, x)` at the start, the rule for PV after an insertion needs the condition that `a` and `b` are not connected, which the text before it states, and the new edge must be chosen among the edges that remain after the deletion.
These details do not affect the theorem.
