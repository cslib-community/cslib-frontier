# Binary irreducible polynomials

<a id="shoup1990-coprime"></a>
## shoup1990-coprime

The [Shoup source record](../sources.md#shoup1990) gives the bibliographic details and the author manuscript dated 1989-01-31 (bibliography key `Shoup1990`).

[Coprime.lean](../../CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/BinaryIrreducible/Coprime.lean) adapts Lemma 2.4 and the pairwise combination in Theorem 2.1, Step 2 (Section 2, page 7 of the manuscript).
For two given binary irreducibles of coprime degrees, it computes the minimal polynomial of the sum of their roots by binary row reduction rather than multiplying the conjugate factors.
It certifies deterministic multitape time polynomial in the actual coefficient list lengths, not Shoup's operation count or the iteration over all prime-power factors.

<a id="ugolini2012"></a>
## ugolini2012

Simone Ugolini, *Sequences of Binary Irreducible Polynomials*, [arXiv:1204.6692v2](https://arxiv.org/abs/1204.6692v2), 1 September 2012.
The PDF SHA-256 is `522b53e114329ca1f881846eb39a056019054b1771899d94ea006b3c9746f70e`.

Theorem 1.1 on p. 1 cites a 1969 irreducibility result for the Q-transform, before the result credited to Meyn in Theorem 1.2.
Theorem 1.2 states that for a monic irreducible binary polynomial of degree `n` with constant coefficient one and coefficients one at degrees `1` and `n - 1`, the polynomial `X ^ n * f (X + X⁻¹)` is self-reciprocal and irreducible of degree `2 * n`.
The type-A paragraph across pp. 1–2 credits Meyn with iterating this case.
Section 2, p. 2, relates the two coefficients to the absolute traces of a root and its inverse (for the inverse coefficient, `n > 1`).

`Cslib.binaryPowerOfTwoIrreducibleBits_spec` proves the degree and irreducibility conclusion for the sequence starting at `X + 1`, checking this degree-one base directly and propagating the two trace conditions.
It does not assert self-reciprocity or the paper's eventual doubling from arbitrary starting polynomials.
The executable coefficient fold and its unary-degree multitape time bound are additional results, not claims about the source's machine model or exact operation count.
