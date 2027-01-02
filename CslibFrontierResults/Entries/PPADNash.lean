/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontier.GameTheory.Bimatrix.PPADCompleteness
import CslibFrontier.GameTheory.Bimatrix.PPADHardness.Padding
import CslibFrontierResults.Registry

/-!
# Collected results: PPAD-completeness of two-player Nash, `BrouwerF1`, and `Poly3GCircuit`

Registers the four flagship `PPAD`-completeness endpoints of Chen, Deng, and Teng
[ChenDengTeng2009] (`arXiv:0704.1678v1`) formalized in
`CslibFrontier.GameTheory.Bimatrix.PPADCompleteness` and
`CslibFrontier.GameTheory.Bimatrix.PPADHardness.Padding`:

* `two-player-nash-ppad-complete` (Theorem 1.1 and Theorem 5.2, `PPAD`-completeness clause);
* `approx-bimatrix-nash-ppad-complete` (Theorems 1.2 and 5.1, Lemma 5.8, Proposition 2.3);
* `brouwer-f1-ppad-complete` (native three-bit presentation of Theorem 4.6 for `f₁ = 3`,
  complementing `brouwer-f1-3-ppad-hard`);
* `gcircuit-ppad-complete` (Lemmas 5.6-5.7, with Theorem 4.6 and `Poly_c-Bimatrix ∈ PPAD`,
  complementing `brouwer-f1-to-poly3-gcircuit`, `poly3-gcircuit-to-poly13-bimatrix`, and
  `gcircuit-approx-solution-exists-pow`).

## References

* [X. Chen, X. Deng, and S.-H. Teng, *Settling the Complexity of Computing Two-Player Nash
  Equilibria*][ChenDengTeng2009], `arXiv:0704.1678v1`.
* Reuses `CslibFrontierResults.Registry` and in-repo `TFNP`/`PPAD` infrastructure authored by
  Christian Reitwiessner and Samuel Schlesinger.
-/

register_result "two-player-nash-ppad-complete" where
  title := "Two-player rational Nash equilibrium is PPAD-complete"
  topic := "game theory"
  sources := [
    { paper := ChenDengTeng2009,
      theorem := "Theorem 1.1 and Theorem 5.2 (PPAD-completeness clause)",
      locator := "arXiv:0704.1678v1 (53 pp., SHA-256 \
        c9295aad936cdd685fbb1ff7f19500e2ef2a1c115bad1fab523b71a7d0ac33ed): Section 1, p. 7; \
        Section 5, p. 21" }
  ]
  theorems := [
    Cslib.GameTheory.BimatrixCode.BimatrixNash_searchComplete
  ]
  corollaries := [
    Cslib.GameTheory.BimatrixCode.BimatrixNash_searchHard
  ]
  review := .recorded
  reviewNote := "Recorded from manual/sources/ppad-nash.md (ChenDengTeng2009 arXiv:0704.1678v1, \
    53 pp., SHA-256 c9295aad936cdd685fbb1ff7f19500e2ef2a1c115bad1fab523b71a7d0ac33ed) during \
    formalization; pending independent non-author 6-point primary-source check."
  scope := "Explicitly presented nonempty rectangular (rows × cols) rational two-player games \
    with unrestricted ℚ payoff entries on BimatrixCode under encBimatrix (malformed \
    non-WellFormed codes totalized with witness []), with rational mixed strategy witnesses under \
    encWitness bounded by witnessPoly. Proves SearchComplete @PPAD encBimatrix BimatrixNash on \
    native multi-tape Turing-machine polynomial-time search reductions by combining Lemke-Howson \
    PPAD membership (BimatrixNash_mem_PPAD) with the full reduction chain EndOfLine ≤ Sperner2D ≤ \
    BrouwerF1 ≤ Poly3GCircuit ≤ BimatrixNash via [0, 1]-normalized square Class L games at \
    M = 4 * K ^ 3 (requiring in2 ≠ out on generalized-circuit subtraction gates). Covers only the \
    exact PPAD-completeness clause of Theorem 5.2 (not its no-FPTAS clause)."

register_result "approx-bimatrix-nash-ppad-complete" where
  title := "Inverse-polynomial approximate two-player Nash equilibrium is PPAD-complete"
  topic := "game theory"
  sources := [
    { paper := ChenDengTeng2009,
      theorem := "Theorems 1.2 and 5.1, Lemma 5.8, and Proposition 2.3",
      locator := "arXiv:0704.1678v1 (53 pp., SHA-256 \
        c9295aad936cdd685fbb1ff7f19500e2ef2a1c115bad1fab523b71a7d0ac33ed): Section 1, p. 7; \
        Section 2, p. 14; Section 5, p. 21; Appendix C, p. 51" }
  ]
  theorems := [
    Cslib.GameTheory.BimatrixCode.PolyBimatrixNash_searchComplete,
    Cslib.GameTheory.BimatrixGame.bitApprox_isApproxNash
  ]
  corollaries := [
    Cslib.GameTheory.BimatrixCode.PolyBimatrixNash_searchHard,
    Cslib.GameTheory.BimatrixCode.PolyBimatrixNash_searchReducible_of_pos,
    Cslib.GameTheory.BimatrixCode.not_PolyBimatrixNash_mem_FPSearch_of_not_PPAD_subset_FPSearch
  ]
  review := .recorded
  reviewNote := "Recorded from manual/sources/ppad-nash.md (ChenDengTeng2009 arXiv:0704.1678v1, \
    53 pp., SHA-256 c9295aad936cdd685fbb1ff7f19500e2ef2a1c115bad1fab523b71a7d0ac33ed) during \
    formalization; pending independent non-author 6-point primary-source check."
  scope := "Explicitly presented positively normalized square rational two-player games on \
    BimatrixCode under encBimatrix (with rational strategy witnesses bounded by witnessPoly; \
    malformed non-IsPosNormalized codes are totalized with witness []). For every 0 < num and \
    den : ℕ, IsRationalPolyApproxNash num den encodes n ^ (-(num / den))-approximate rational \
    Nash equilibria when den > 0 (via (n : ℚ) ^ num * (max 0 r) ^ den ≤ 1, covering all positive \
    rational exponents num / den > 0), whereas for den = 0 it branches to r ≤ 0, i.e., exact \
    rational Nash equilibrium on positively normalized square games (not n ^ (-(num / 0))). Uses \
    the Class L reduction at M = 4 * K ^ 3 (landing in PolyBimatrixNash 13 1) followed by \
    corrected Appendix C block padding (using max_k b_{i,k} in B' rather than the paper's \
    typographical max_k a_{i,k}) and simplex grid rounding (roundSimplex) in \
    PolyBimatrixNash_searchReducible_of_pos (for 0 < den1, 0 < num2, and all den2 : ℕ, with \
    den2 = 0 taking the exact branch). The corollary \
    not_PolyBimatrixNash_mem_FPSearch_of_not_PPAD_subset_FPSearch establishes only the \
    fixed-exponent consequence PolyBimatrixNash num den ∉ FPSearch encBimatrix assuming \
    ¬ PPAD enc ⊆ FPSearch enc, leaving a formal FPTAS definition and witness-length rounding \
    bridge into witnessPoly for den > 0 (CDT Theorems 1.3 and 5.2) open. Also includes \
    Proposition 2.3 bit truncation (bitApprox_isApproxNash) for arbitrary finite M × N \
    [0, 1]-games under the sharp non-degeneracy bounds |M|, |N| ≤ 2 ^ P."

register_result "brouwer-f1-ppad-complete" where
  title := "High-dimensional discrete Brouwer fixed-point problem Brouwer_f1 is PPAD-complete"
  topic := "search problems"
  original := true
  sources := [
    { paper := ChenDengTeng2009,
      theorem := "Theorem 4.6 (for f_1 = 3)",
      locator := "arXiv:0704.1678v1 (53 pp., SHA-256 \
        c9295aad936cdd685fbb1ff7f19500e2ef2a1c115bad1fab523b71a7d0ac33ed): Section 4.1, p. 18; \
        Section 7, pp. 26-34; Section 8, three-bit circuit inputs, pp. 34, 36-37" }
  ]
  theorems := [
    Cslib.Complexity.BrouwerF1_searchComplete
  ]
  corollaries := [
    Cslib.Complexity.BrouwerF1_mem_PPAD
  ]
  review := .recorded
  reviewNote := "Recorded from manual/sources/ppad-nash.md (ChenDengTeng2009 arXiv:0704.1678v1, \
    53 pp., SHA-256 c9295aad936cdd685fbb1ff7f19500e2ef2a1c115bad1fab523b71a7d0ac33ed) during \
    formalization; pending independent non-author 6-point primary-source check."
  scope := "Totalized discrete Brouwer fixed-point search problem BrouwerF1 for the constant \
    function f_1(n) = 3 on [0, 7]^d (with d = 0 handled as a trivial 1-point simplex or format \
    violation) encoded by unary dimension and an explicit Boolean circuit outputting 2d case bits \
    (Definition 4.4). The circuit takes 3d grid-point bits as in Section 8; Definition 4.4 \
    literally assigns 4d bits when the side length is 8. No translation to that literal input \
    width is formalized. Witnesses are true-tagged panchromatic unit-cube simplices or \
    false-tagged Definition 4.4 validity/boundary violations, so BrouwerF1 is total without a \
    promise. Proves \
    SearchComplete @PPAD encBrouwerF1 BrouwerF1 (and PPAD membership BrouwerF1_mem_PPAD) via \
    native multi-tape TM reductions Sperner2D ≤ BrouwerF1 (registered separately in \
    brouwer-f1-3-ppad-hard) and BrouwerF1 ≤ Poly3GCircuit (registered separately in \
    brouwer-f1-to-poly3-gcircuit). General well-behaved functions f beyond f_1 = 3 are outside \
    this module's scope."

register_result "gcircuit-ppad-complete" where
  title := "Generalized circuit approximation Poly_3-Gcircuit is PPAD-complete"
  topic := "search problems"
  sources := [
    { paper := ChenDengTeng2009,
      theorem := "Lemmas 5.6-5.7",
      locator := "arXiv:0704.1678v1 (53 pp., SHA-256 \
        c9295aad936cdd685fbb1ff7f19500e2ef2a1c115bad1fab523b71a7d0ac33ed): Section 3.1, p. 15; \
        Section 4.1, p. 18; Section 4.2, pp. 18-20; Section 5, p. 21; Sections 6 and 8, \
        pp. 22-26, 34-42" }
  ]
  theorems := [
    Cslib.Complexity.Poly3GCircuit_searchComplete
  ]
  corollaries := [
    Cslib.Complexity.Poly3GCircuit_searchHard
  ]
  review := .recorded
  reviewNote := "Recorded from manual/sources/ppad-nash.md (ChenDengTeng2009 arXiv:0704.1678v1, \
    53 pp., SHA-256 c9295aad936cdd685fbb1ff7f19500e2ef2a1c115bad1fab523b71a7d0ac33ed) during \
    formalization; pending independent non-author 6-point primary-source check."
  scope := "Nine-gate generalized circuits GCircuitCode with unary node count K = numNodes and \
    WellFormed requiring 4 ≤ K, distinct gate output nodes, in1 ≠ in2 on binary gates, and \
    in2 ≠ out on subtraction gates (avoiding the Figure 3 column-2k matrix collision in Class L \
    gadgets). Poly3GCircuit searches for 1 / K ^ 3-approximate rational solutions in \
    [0, 1 / K + 1 / K ^ 3]^K (matching CDT Section 4.2 p. 19 P[ε] and Lean's IsApproxSolution, \
    with witnesses bounded by gcircuitWitnessPoly; totalized with [] on malformed inputs). CDT \
    has no separate numbered theorem stating Poly_3-Gcircuit is PPAD-complete; completeness \
    (Poly3GCircuit_searchComplete and Poly3GCircuit_searchHard) follows immediately from \
    Theorem 4.6, Lemmas 5.6-5.7, and Poly_c-Bimatrix ∈ PPAD (p. 15) by composing BrouwerF1 ≤ \
    Poly3GCircuit (registered separately in brouwer-f1-to-poly3-gcircuit) and Poly3GCircuit ≤ \
    PolyBimatrixNash 13 1 (registered separately with Poly3GCircuit_mem_PPAD in \
    poly3-gcircuit-to-poly13-bimatrix); universal 1 / K ^ c approximate-solution existence \
    (Theorem 4.7, Appendix B) is registered separately in gcircuit-approx-solution-exists-pow."
