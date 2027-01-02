<a id="maclagansturmfels2014"></a>
## maclagansturmfels2014

Diane Maclagan and Bernd Sturmfels.
*Introduction to Tropical Geometry*, prepublication draft, 11 August 2014 PDF (363 pages, SHA-256 `04f09c4d5b64bd5f6025be901e3972c32a77c617ae9fb8634a0a98ca670abbe0`).
Checked equation (1.2.6) and Remark 1.2.5 on printed p. 14 (PDF 20) and the singularity criterion in §1.3 on pp. 15–16 (PDF 21–22).
[Assignment/Tropical.lean](../../CslibFrontier/Algorithms/Lean/Assignment/Tropical.lean) uses the min-plus permanent for the assignment value and specializes the nonuniqueness criterion to finite integer costs and the matching returned by the Hungarian method.

For §5.2 see printed pp. 226–235 (PDF 232–241).
[TropicalHull.lean](../../CslibFrontier/Algorithms/ShortestPaths/TropicalHull.lean) uses Definition 5.2.1, the type on p. 230 and Propositions 5.2.6, 5.2.7, 5.2.10 and 5.2.17.
[TropicalCell.lean](../../CslibFrontier/Algorithms/ShortestPaths/TropicalCell.lean) realizes the closed cell of (5.2.5) in Proposition 5.2.14 using shortest distances.

For §1.2 see printed pp. 13–14 (PDF 19–20), equations (1.2.4)–(1.2.5), Proposition 1.2.3 and Example 1.2.4.
[TropicalPolynomial.lean](../../CslibFrontier/Algorithms/Lean/Knapsack/TropicalPolynomial.lean) makes the necessary positive common column sum explicit.
[TropicalDP.lean](../../CslibFrontier/Algorithms/Lean/Knapsack/TropicalDP.lean) computes the coefficients and counts candidate terms.

For §5.3 see printed pp. 241–245 and 249 (PDF 247–251 and 255).
[TropicalRank.lean](../../CslibFrontier/Algorithms/Lean/Assignment/TropicalRank.lean) uses Definitions 5.3.1 and 5.3.3 and Proposition 5.3.5.
It proves the outer inequality of (5.3.1) directly.
[TropicalRankSeparation.lean](../../CslibFrontier/Algorithms/Lean/Assignment/TropicalRankSeparation.lean) treats the ordinary identity matrix (5.3.5) from Proposition 5.3.9 and Examples 5.3.10 and 5.3.18.

For §4.4 see pp. 183–184 (PDF 189–190), (4.4.2) and Definition 4.4.1.
[TropicalPlucker.lean](../../CslibFrontier/Algorithms/Lean/Matroid/TropicalPlucker.lean) relates min-plus basis costs to the negated scores of [Murota's exchange axiom](discrete-convex-analysis.md#murota2003).
For uniform rank two it gives the distinct-label quartet inequality in Lemma 4.3.6, p. 173 (PDF 179).
[FourPoint.lean](../../CslibFrontier/Foundations/Combinatorics/SimpleGraph/MetricGraph/FourPoint.lean) proves necessity for finite trees with positive real edge lengths, including interior points and repeated labels.
The separation formula for two attachments is a library consequence of the median coordinates.
The book permits zero edge lengths on p. 172.
[RemovablePair.lean](../../CslibFrontier/Algorithms/Lean/TreeReconstruction/RemovablePair.lean) implements the maximizing triple search in the induction step on p. 173 for rational tables.
It recovers both nonnegative limb lengths and the off-diagonal entries of the deleted row.
An additional bound for every pair of remaining outside labels avoids identifying an arbitrary three-point limb with the length of the first edge of a realizing tree.

[Graft.lean](../../CslibFrontier/Algorithms/Lean/TreeReconstruction/Graft.lean) gives an independent version of the attachment step on p. 173.
The retained leaf already marks the intended attachment point, so the algorithm replaces it with two leaves on nonnegative rational limbs.
Each old edge separates the new leaf from exactly the same labels as the retained leaf.
The path length update adds the contributions of the two new edges, including when either length is zero.

[Reconstruct.lean](../../CslibFrontier/Algorithms/Lean/TreeReconstruction/Reconstruct.lean) implements the constructive direction of Lemma 4.3.6 on p. 173 (PDF 179) for rational distances.
The input is a nonempty list of distinct labels with a symmetric, zero-diagonal table satisfying the triangle and four-point inequalities.
Unlike the proof on p. 173, the algorithm shortens the retained limb before the recursive call.
The bound for all outside pairs preserves triangles, including when two labels coincide in the reduced table.
Grafting restores every entry and yields exactly the input labels in a rooted binary tree with nonnegative rational lengths.

[Recognition.lean](../../CslibFrontier/Algorithms/Lean/TreeReconstruction/Recognition.lean) tests arbitrary rational tables on nonempty lists of distinct labels.
The four-point condition in Lemma 4.3.6 (2014 draft, p. 173, PDF 179; AMS 2015, p. 172) is background: the book does not give this scan, its rejection witness or its $n^4$ test bound.
Each ordered quartet checks a diagonal entry, symmetry and one four-point inequality.
Repeated endpoints recover the triangle inequality.
Acceptance after exactly $n^4$ tests certifies that a separate call to `reconstruct` returns a tree realizing the table.
On failure, the scan stops within that bound and returns a violating quartet.
[Necessity.lean](../../CslibFrontier/Algorithms/Lean/TreeReconstruction/Necessity.lean) shows why that failure rules out any rooted binary realization with exactly the input labels and nonnegative rational edge lengths: nested or disjoint leaf sets force the inequality even with zero edge lengths.
The test count excludes reconstruction and gives no machine runtime or bit-complexity bound.
Zero-edge contraction and uniqueness remain outside these results.

[Assignment/Valuation.lean](../../CslibFrontier/Algorithms/Lean/Assignment/Valuation.lean) combines the Hungarian certificate for §1.2 with integral transport exchange and the §4.4 characterization.
For a complete integer matrix it evaluates maximal minors and proves the resulting costs satisfy the tropical Plücker relations.
This is a library application of those results.

### Computational follow-up

[Remainder.lean](../../CslibFrontier/Algorithms/Lean/Groebner/Remainder.lean) is an original library algorithm for ordinary rational polynomials.
It sums coefficients at equal exponents before testing divisibility.
Given exactly the leading exponents of the nonzero divisors, `findReducible?` returns a reducible exponent or certifies `IsNormalRem` from [Buchberger.lean](../../CslibFrontier/Foundations/RingTheory/DicksonLemmaBuchbergerGroebnerAndHilbertPolynomial/Buchberger.lean).
The check alone does not establish congruence modulo an ideal or implement valued-field division.

[Leading.lean](../../CslibFrontier/Algorithms/Lean/Groebner/Leading.lean) computes the lexicographic leading term with variable zero first.
It compares only exponents whose combined coefficient survives cancellation.
For a list of sparse divisors, `mem_leadingPowers_iff` discharges the leading-exponent condition of `findReducible?_spec`.
Zero polynomials contribute no exponent, while nonzero constants contribute the zero vector.

[Division.lean](../../CslibFrontier/Algorithms/Lean/Groebner/Division.lean) computes a lexicographic remainder by trying divisors in list order.
For example, dividing `x²` by `2x - y` with `x` first gives `y²/4`.
The output is reduced, and `remainder_spec` proves that the difference is a sum of divisor multiples of degree at most that of the input in lexicographic order.
Only the remainder is computed, with the quotient polynomials supplied existentially in the proof.
A zero result gives `HasZeroRem` for the Buchberger criterion.
For a Gröbner basis the remainder agrees with the canonical normal form, while in general the divisor order can affect the result.

[Criterion.lean](../../CslibFrontier/Algorithms/Lean/Groebner/Criterion.lean) searches ordered pairs for a nonzero S-polynomial remainder.
For nonzero generators, `obstruction?_eq_none_iff` proves that the search returns `none` exactly for Gröbner bases of their generated ideal.
A returned polynomial is reduced, nonzero and in that ideal, so it can be added without changing the ideal.
For example, `2x - y` and `x` yield the obstruction `-y`, and the enlarged list passes the check.
