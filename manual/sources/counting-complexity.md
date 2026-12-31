<a id="greenkoblerreganschwenticktoran1995"></a>
## greenkoblerreganschwenticktoran1995

Frederic Green, Johannes Köbler, Kenneth W. Regan, Thomas Schwentick, and Jacobo Torán, *The Power of the Middle Bit of a #P Function*, Journal of Computer and System Sciences 50(3), 456–467, 1995, [DOI](https://doi.org/10.1006/jcss.1995.1036) (bibliography key `GreenKoblerReganSchwentickToran1995`).
Locators use the [author-hosted manuscript](https://www.uni-ulm.de/fileadmin/website_uni_ulm/iui.inst.190/Mitarbeiter/toran/midbit.pdf) (27 pages, printed and PDF page numbers agree; SHA-256 `49fd195df932142c984fb7fd82295709540a36ce983a22a076c4b9f47065c158`).
Section 2, p. 5, fixes efficiently framed binary strings and counts accepting computations of a polynomial-time nondeterministic Turing machine; Lean uses its standard `SharpP` verifier model (`mem_SharpP_iff_exists_machine`) and `encProd enc encUnary` for pairs.
Section 4, Definition 4.1, pp. 9–10, puts both uniform witnesses before `∀ x m > 0`; `f` is in `#P`, `u` is in `FP`, and the block above the `m` high zero slots has no value constraint.
Lean implements the arithmetic definition: the block below the `m` low zero slots is bounded by `2 ^ u`, the numeral may have implicit leading zeroes, and no separate upper-block width or symmetry constraint is required.
Section 4, Proposition 4.2, p. 10, includes both BPP and parity-P, of which only parity-P is treated in [AmpMP.lean](../../CslibFrontier/Computability/Complexity/Classes/AmpMP.lean).
The manuscript adds one to residues `0` on members and `−1` on nonmembers before shifting, whereas the reused Toda test already gives `1` on members and `0` on nonmembers, without the addition.
This is also distinct from the Arora–Barak formula-amplification wrapper, which targets `−1` on members and `0` on nonmembers.
