<a id="dellgroherattan2018"></a>
## dellgroherattan2018

Holger Dell, Martin Grohe, and Gaurav Rattan, *Lovász Meets Weisfeiler and Leman*, ICALP 2018, article 40, [DOI](https://doi.org/10.4230/LIPIcs.ICALP.2018.40) (bibliography key `DellGroheRattan2018`).
Locators use the [proceedings PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol107-icalp2018/LIPIcs.ICALP.2018.40/LIPIcs.ICALP.2018.40.pdf), SHA-256 `87f32e080addef0b4b4cfe4a99abc8e27770672100f2b1064c03b9902f416082`.

Theorem 1(i) iff (ii), p. 40:3, identifies equality of homomorphism counts from every finite tree with indistinguishability by color refinement.
Section 2, pp. 40:5–6, specifies finite, simple, undirected graphs; maps preserve adjacency, not non-adjacency, and need not be injective.
The Lean theorem in [TreeHom.lean](../../CslibFrontier/Foundations/Combinatorics/SimpleGraph/TreeHom.lean) quantifies over all finite source orders using `Fin n`, which represents every finite tree up to relabeling.
The targets have arbitrary finite vertex types, with no equal-order or nonemptiness premise.
In particular, two empty targets have equal counts, and the single-vertex test detects an empty target paired with a nonempty one.

Section 3.1, p. 40:6, initializes a single color and gives the next color as the multiset of previous-round neighbor colors.
The Lean refinement also retains the vertex's previous color.
For the source colors, truncating to the preceding round sends round one to the common initial color, and thereafter maps the previous truncation over the multiset.
Conversely, the source's round `n + 1` color reconstructs the retained color by reconstructing the truncated color and reconstructing each element of the multiset.
These maps are shared by the two targets and preserve equality of their histograms in both directions, as checked in the [color refinement fixtures](../../CslibFrontierTests/Foundations/Combinatorics/SimpleGraph/ColorRefinement.lean).

The Lean proof uses rooted homomorphism counts and finite interpolation instead of the unfolding matrices of §3.2.
It does not claim clause (iii), fractional isomorphism, or the subsequent height and runtime bounds.
