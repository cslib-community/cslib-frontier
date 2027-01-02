<a id="fabrikantpapadimitrioutalwar2004"></a>
## fabrikantpapadimitrioutalwar2004

Alex Fabrikant, Christos Papadimitriou, and Kunal Talwar.
"The Complexity of Pure Nash Equilibria."
Proceedings of STOC 2004, pp. 604–612, doi:10.1145/1007352.1007445.
Checked against the [author PDF](https://www.microsoft.com/en-us/research/wp-content/uploads/2004/01/pub10-pure.pdf) (SHA-256 `1b065822d999559e84abab14f34a4c52e5cbbf4e07ed5bcf95440fba98ff10d8`).

Appendix A, Figure 2 (p. 611), displays positive two- and three-literal clauses, with fixed constants `0` and `1`, from the earlier CircuitFlip reduction.
The figure supplies the clause syntax, not the weights or the correctness proof of that reduction.
`CslibFrontier/Computability/Complexity/Problems/MaxCut/PositiveNAE.lean` uses that syntax in a direct reduction to weighted one-flip Max-Cut.
The formal model uses binary natural weights and permits repeated labels.
It does not formalize that earlier CircuitFlip reduction or Theorem 3.
