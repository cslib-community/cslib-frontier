/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.Brouwer.Hardness

/-!
# Collected results: `PPAD`-hardness of high-dimensional discrete Brouwer (`BrouwerF1`, `f₁ = 3`)

Registers `PPAD`-hardness for the native three-bit presentation of `BrouwerF1` on `[0, 7]^d`,
following Theorem 4.6 of [ChenDengTeng2009] for `f₁ = 3`. It is proved in
`CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.Brouwer.Hardness` by reducing
`Sperner2D` to `BrouwerF1` via the corrected `b = 1` snake-embedding schedule. Membership in
`PPAD` and full `PPAD`-completeness remain separate.

## Attribution

Primary module `CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.Brouwer.Hardness`
and its `Brouwer.Basic` and `Brouwer.SnakeEmbedding` dependencies were authored by Samuel
Schlesinger (verified via `git log --follow`), building on in-repo `Sperner`, `SpernerHardness`,
`Sperner.Kuhn`, `TFNP`, `OfFnPositions`, and registry/multi-tape polynomial-time infrastructure
authored by Christian Reitwiessner, Erik Demaine, OpenAI, Rasoul, and Samuel Schlesinger.
Greenfield Lean 4 formalization with no external third-party Lean repository adapted.
-/

register_result "brouwer-f1-3-ppad-hard" where
  title := "PPAD-hardness of high-dimensional discrete Brouwer (BrouwerF1, f₁ = 3)"
  topic := "structural complexity"
  original := true
  sources := [
    { paper := ChenDengTeng2009,
      theorem := "Theorem 4.6 (PPAD-hardness direction for f₁ = 3) and Section 7.2 reduction",
      locator := "arXiv:0704.1678v1 (53 pp., SHA-256 \
        c9295aad936cdd685fbb1ff7f19500e2ef2a1c115bad1fab523b71a7d0ac33ed): Section 4.1, \
        Definitions 4.2, 4.4, and 4.5 and Theorem 4.6 (pp. 16-18); Section 7.2, Proof of Theorem \
        4.6 and Figures 8-9 (pp. 32-34); Section 8, three-bit circuit inputs (pp. 34, 36-37)" }
  ]
  theorems := [
    Cslib.Complexity.BrouwerF1_searchHard,
    Cslib.Complexity.Sperner2D_searchReducible_BrouwerF1
  ]
  review := .recorded
  reviewNote := "Registered from manual/sources/ppad-nash.md (ChenDengTeng2009 arXiv:0704.1678v1, \
    53 pp., SHA-256 c9295aad936cdd685fbb1ff7f19500e2ef2a1c115bad1fab523b71a7d0ac33ed, Section 4.1 \
    pp. 16-18 and Section 7.2 pp. 32-34) for subsequent separate source checking. Not yet \
    separately human-reviewed."
  scope := "PPAD-hardness in a native presentation inspired by Chen-Deng-Teng \
    Theorem 4.6 for f₁ = 3 \
    (BrouwerF1_searchHard : SearchHard @PPAD encBrouwerF1 BrouwerF1 via \
    Sperner2D_searchReducible_BrouwerF1 : SearchReducible encSperner2D encBrouwerF1 Sperner2D \
    BrouwerF1 under native multi-tape ComputableInPolyTime); PPAD membership of BrouwerF1, full \
    PPAD-completeness, and other well-behaved functions f ≠ f₁ remain separate (BrouwerF1_mem_TFNP \
    is in Brouwer.Basic). Source search problem: Sperner2D over Sperner2DInstance (unary grid \
    exponent gridExp = m under encUnary and De Morgan Boolean circuit under encCode, packaged as \
    encSperner2D), 3-coloring [0, 2^m]^2 with imposed boundaryColor and m-bit LSB-first interior \
    queries and seeking a (2m + 1)-bit trichromatic GridTriangle; already proved PPAD-hard via \
    Sperner2D_searchHard in SpernerHardness (registered as sperner-2d-ppad-completeness; cf. \
    ChenDeng2006). Because Sperner2D imposes its boundary rather than taking CDT's \
    circuit-promised Brouwer^{f₂} on [0, 2^n - 1]^2, Hardness refines [0, 2^m]^2 to a valid 2D \
    ColoringTriple on [0, 2^(m+1)]^2 (side length 2^(m+1) + 1 >= 3 even at m = 0), matching \
    hypergridBoundaryColor with boundaryColor, making odd-row squares 2-colored, and extracting a \
    trichromatic GridTriangle from any even-row panchromatic simplex. Target search problem: \
    totalized BrouwerF1 on [0, 7]^d ((d + 1)-colored, f₁ = 3, 3 bits per coordinate) over \
    BrouwerF1Instance (unary dim under encUnary and De Morgan Boolean circuit under encCode, \
    packaged as encBrouwerF1), with 3d-bit LSB-first grid-point queries and 2d-bit Definition 4.4 \
    case outputs. The 3d circuit input bits follow Section 8; Definition 4.4 literally gives \
    4d bits for side length 8. The separate unary dimension parameter corresponds to the \
    paper's 0^{3d}; it does not settle circuit arity. No bridge to the literal 4d-input circuit \
    presentation is proved. Witnesses are either true-tagged \
    (d + 1) * (3d)-bit accommodated panchromatic simplices or false-tagged 3d-bit Definition 4.4 \
    violation witnesses. \
    The reduction compiles a single backward-tracing evaluator foldEval via \
    exists_uniformCircuitCodes (querying the Sperner2D circuit at most once) and proves \
    IsValidCircuit, so brouwerF1_of_isValidCircuit_iff rules out all false-tagged violation \
    witnesses and every target solution is a panchromatic simplex in the three-bit presentation. \
    Schedule correction: fixes the omitted '- 5' typo in CDT arXiv:0704.1678v1 Figures \
    8-9 (p. 33) for L3 (snakeEmbed requires r_t = a * (2b + 1) + 5 and shrinks to a + 5) by using \
    a single closed-form b = 1 schedule (buildSchedule m) of dimension scheduleDim m = 2 * m + 4 \
    for every m (including m = 0) with no trailing L2 (addDim) steps: pad both refined 2D sides \
    2^(m+1) + 1 to 3^(m+1) + 5 via L1 (padDim), apply m + 1 snake-embedding rounds on coordinate 0 \
    with exact a = 3^(m - j) (shrinking 3^(m+1) + 5 to 6, padding each newly appended side 7 to 8 \
    and then coordinate 0 from 6 to 8), and repeat identically on coordinate 1 to reach \
    [0, 7]^(2 * m + 4), with polynomial-time backward simplex pullback and triangle extraction. \
    Uses only standard Lean axioms (propext, Classical.choice, Quot.sound)."
