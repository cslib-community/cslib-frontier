<a id="galliot2025"></a>
## galliot2025

Florian Galliot.
"4-uniform Maker-Breaker and Maker-Maker games are PSPACE-complete."
Preprint, 2025 (BibTeX key `Galliot2025`). arXiv: https://arxiv.org/abs/2509.13819 ; checked firsthand on 2027-01-02 UTC against `arXiv:2509.13819v3` (12 April 2026, 29 pages, SHA-256 `d984612e533f053a3314b5c3531242275cc25eec49a8e71b70f226bb5f98a8d1`).
Section 2.2 (p. 6) defines GeneralizedGeography on a simple digraph `(N, A)` with a node `s`: Alice places the token on `s`, Bob moves first, and whoever first moves the token to a visited node loses; the problem asks whether Alice wins.
Theorem 2.6 (p. 6) states PSPACE-completeness on instances with (a) `(N, A)` bipartite, (b) no cycle, oriented or not, of length less than 6, (c) `s` of in-degree 0 and out-degree 1, and (d) every other node of (in, out) degree (1, 1), (2, 1) or (1, 2).
Its proof starts from [Lichtenstein and Sipser](#lichtensteinsipser1980), Corollary, p. 396, adds a two-node lead-in for (c), and subdivides every arc twice for (b); (d) is not derived there.
The Lean predicate `GeneralizedGeographyInstance.IsRestricted` states (a), (c) and (d), with the bipartition given by a colouring and degrees counted as numbers of distinct neighbours; (b) is not formalized.
The Lean results are an independent formulation with this paper as background, not a claimed endpoint: `RestrictedGeographySecond_pspaceHard` is `PSPACE`-hardness under (a), (c) and (d) only, while Theorem 2.6 also has (b) and states `PSPACE`-completeness.
Alice is the second player of `GeneralizedGeography`, so Galliot's problem is `RestrictedGeographySecond`, and `RestrictedGeography` is the same restriction for the first player.
Section 2.1 (pp. 4–5) defines a pairing of a hypergraph (disjoint pairs of vertices, each edge containing one) and proves Lemma 2.1 (Breaker wins on a hypergraph with a pairing); Definition 2.2 and Lemma 2.3 (p. 5) define a `k`-greedy move and prove it optimal for Maker.
`BreakerWinsAt.of_isPairing` states Lemma 2.1 for a position, with disjoint pairs of free cells such that every winning set Maker can still complete contains one of them, and for either player to move.
`makerWinsAt_iff_of_greedy` states Lemma 2.3 as an equivalence, with condition (i) of Definition 2.2 weakened from a win for Maker within `k` moves to a reply no better for Breaker than the kept reply, and condition (ii) asked only of the kept reply.
Cited in [GeneralizedGeography/Restricted.lean](../../CslibFrontier/Computability/Complexity/Problems/GeneralizedGeography/Restricted.lean), [Space/GeneralizedGeography/Restricted.lean](../../CslibFrontier/Computability/Complexity/Classes/Space/GeneralizedGeography/Restricted.lean) and [MakerBreaker/Strategies.lean](../../CslibFrontier/GameTheory/Positional/MakerBreaker/Strategies.lean).

<a id="lichtensteinsipser1980"></a>
## lichtensteinsipser1980

David Lichtenstein and Michael Sipser.
"GO Is Polynomial-Space Hard."
*Journal of the ACM* 27(2), 393–401, 1980 (BibTeX key `LichtensteinSipser1980`).
DOI: https://doi.org/10.1145/322186.322201 ; checked firsthand on 2027-01-02 UTC against the journal edition (SHA-256 `5e2158d6604c9ca148970403a9e558eba89d5c1abad224a82c4bd00254209523`).
The Corollary (p. 396) states that GG is PSPACE-complete even on planar bipartite graphs of maximum degree 3.
Its proof is a sketch of two sentences and a figure: the diamonds of existential variables are lengthened, the clause arcs are attached one node further along so that the graph stays bipartite, and nodes of in-degree above 2 and fan-out are replaced by chains.
It states neither the degree pattern nor the start condition of [Galliot](#galliot2025), Theorem 2.6.
The Lean results are an independent formulation with this paper as background, not a claimed endpoint: `RestrictedGeography_pspaceHard` has no planarity, and its restrictions are Galliot's (a), (c) and (d), which imply bipartiteness and maximum degree 3; the restricted graph is a construction along the lines of the sketch, worked out independently.
Cited in [GeneralizedGeography/Restricted.lean](../../CslibFrontier/Computability/Complexity/Problems/GeneralizedGeography/Restricted.lean) and [Space/GeneralizedGeography/Restricted.lean](../../CslibFrontier/Computability/Complexity/Classes/Space/GeneralizedGeography/Restricted.lean).
