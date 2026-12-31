## Arora-Barak on oracle machines and counting

In the [January 2007 web draft](../sources.md#arorabarak07), Definition 3.6 (§3.5, printed p. 70, PDF p. 86) defines oracle Turing machines and their unit-time membership-query step.
Definition 9.2 (§9.1, printed p. 172, PDF p. 188) defines `#P` by counting fixed-length witnesses accepted by a polynomial-time predicate.
Remark 9.3 on the same page gives the nondeterministic accepting-path formulation.
[NativeReplay.lean](../../CslibFrontier/Computability/Complexity/Classes/SharpP/Oracle/NativeReplay.lean) uses these passages as background for a library-specific bridge, without attributing its exact native model or uniform resource certificate to the book.

<a id="fennerfortnowkurtz1994"></a>
## fennerfortnowkurtz1994

Stephen A. Fenner, Lance J. Fortnow and Stuart A. Kurtz.
"Gap-Definable Counting Classes."
*Journal of Computer and System Sciences* 48(1), 116–148, 1994 (bibliography key `FennerFortnowKurtz1994`). https://doi.org/10.1016/S0022-0000(05)80024-8 . In the [July 12, 1992 author manuscript](https://lance.fortnow.com/papers/files/gaps.pdf), Definition 2.1 (p. 6) requires one nondeterministic polynomial-time machine with all paths halting in acceptance or rejection.
Definition 2.4 (p. 7) requires a polynomial bound on the number of accepting paths on every input and a polynomial-time predicate of the input and that count.
Definition 5.1 (p. 16) requires an exact characteristic gap, and Corollary 5.10 (p. 20) states `Few ⊆ SPP`.
Definition 5.13 (p. 20) requires an input-dependent target whose range excludes zero.
The discussion on p. 21 allows both the signed integer target and the gap to use the same oracle, first discussing an `LWPP` oracle and then explicitly allowing an arbitrary oracle `X` and target in `FP^X`.
These are manuscript, not journal, page numbers.
[Few.lean](../../CslibFrontier/Computability/Complexity/Classes/Few.lean) uses verifier counts with their native machine characterizations and an alternating-binomial proof of the exact-count indicator.
[GapL.lean](../../CslibFrontier/Computability/Complexity/Classes/LogSpace/GapL.lean) cites the counting framework adapted to logspace (`GapL` and `C=L`).
[WPP/Oracle.lean](../../CslibFrontier/Computability/Complexity/Classes/WPP/Oracle.lean) follows that target convention using verifier-based `GapPWithOracle` and strict polynomial-time oracle computation on encoded inputs, without claiming native oracle-machine equivalence.
Definition 2.4 of [Hemaspaandra et al.](../sources.md#hemaspaandraetal2018) (MFCS 2018, p. 51:3) confirms the signed nonzero target convention for ordinary `WPP`.
Complement closure in the verifier model is proved directly, not attributed to either passage.
