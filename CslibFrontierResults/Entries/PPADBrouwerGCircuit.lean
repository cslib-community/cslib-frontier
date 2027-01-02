/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.GCircuit.BrouwerReduction

/-!
# Collected results: polynomial-time reduction from `BrouwerF1` to `Poly3GCircuit`

Registers Lemma 5.6 and the Section 8 reduction of [ChenDengTeng2009] reducing the
high-dimensional discrete Brouwer fixed-point search problem `BrouwerF1` (`f₁ = 3`, grid
`[0, 7]^d`) to `Poly3GCircuit` (finding a `1 / K^3`-approximate solution of a `K`-node
generalized circuit), proved in
`CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.GCircuit.BrouwerReduction`.

## Attribution

Primary module
`CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.GCircuit.BrouwerReduction` and
its `EquiangleGeometry`, `GCircuit.Basic`, `Brouwer.Basic`, `Analysis.Brouwer`, and
`Tactic.PolyTime` dependencies were authored by Samuel Schlesinger, building on in-repo
`PolyTime.Rat.Sum` (Edward Lockhart), `PolyTime.Nat.Binary` and `BitString.List.LowBits`
(Karn Seth), and foundational multi-tape Turing-machine, complexity, and registry
infrastructure (Christian Reitwiessner, Samuel Schlesinger). Greenfield Lean 4 formalization
from the public primary paper [ChenDengTeng2009] with no external third-party Lean repository
adapted.
-/

register_result "brouwer-f1-to-poly3-gcircuit" where
  title := "Polynomial-time search reduction from BrouwerF1 to Poly3GCircuit"
  topic := "structural complexity"
  sources := [
    { paper := ChenDengTeng2009,
      theorem := "Lemma 5.6 (FPC to Gcircuit) and Section 8 reduction",
      locator := "arXiv:0704.1678v1 (53 pp., SHA-256 \
        c9295aad936cdd685fbb1ff7f19500e2ef2a1c115bad1fab523b71a7d0ac33ed): Section 5, Lemma 5.6 \
        (p. 21); Section 8, Sections 8.1-8.3, Definition 8.1, Figure 10, and Lemmas 8.2-8.10 \
        (pp. 34-42)" }
  ]
  theorems := [
    Cslib.Complexity.BrouwerF1_searchReducible_Poly3GCircuit
  ]
  corollaries := [
    Cslib.Complexity.GCircuit.compileBrouwerToGCircuit_wellFormed,
    Cslib.Complexity.GCircuit.compileBrouwerToGCircuit_polytime,
    Cslib.Complexity.GCircuit.decodeBrouwerFromGCircuit_polytime,
    Cslib.Complexity.GCircuit.decodeBrouwerFromGCircuit_sound,
    Cslib.Complexity.GCircuit.wellFormed_mem_searchDomain_poly3GCircuit
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent source check (0 human reviews, posted via \
    @orbitingflea) on 2027-01-02 at 6db0c1d9ddc8834da03601ced701fdb932c8510c \
    (https://github.com/cslib-community/cslib-frontier/pull/26178#issuecomment-8306070143) \
    against ChenDengTeng2009 arXiv:0704.1678v1 (SHA-256 \
    c9295aad936cdd685fbb1ff7f19500e2ef2a1c115bad1fab523b71a7d0ac33ed): §4.1-§4.2, §5 Lemma 5.6 \
    (p. 21), and §8 (pp. 34-42)."
  scope := "Formalizes Lemma 5.6 and Section 8 of Chen-Deng-Teng (arXiv:0704.1678v1) as the \
    native multi-tape Turing-machine polynomial-time search reduction \
    BrouwerF1_searchReducible_Poly3GCircuit : SearchReducible encBrouwerF1 encGCircuit \
    BrouwerF1 Poly3GCircuit (with companion compiler well-formedness, compiler and decoder \
    ComputableInPolyTime, decoder soundness, and unconditional Poly3GCircuit witness-existence \
    corollaries). Source problem: totalized BrouwerF1 on [0, 7]^d ((d + 1)-colored, f₁ = 3, \
    3 bits per coordinate) over BrouwerF1Instance (unary dim under encUnary and De Morgan \
    Boolean circuit under encCode, packaged as encBrouwerF1). The separate unary dimension \
    corresponds to CDT's 0^(3d). This reduction uses Section 8's 3d-bit LSB-first grid-point \
    queries, not the 4d input bits from the literal Definition 4.4 formula, and uses the \
    2d-bit Definition 4.4 case outputs (color 0 \
    is CDT's color d + 1 and i.succ is CDT's color i + 1); witnesses are true-tagged \
    (d + 1) * (3 * d)-bit accommodated panchromatic simplices or false-tagged 3d-bit Definition \
    4.4 violation witnesses (on valid three-bit circuits only simplex witnesses remain). \
    Target problem: Poly3GCircuit over GCircuitCode (unary numNodes K under \
    encUnary and list of nine-gate GCircuitGate under encList encGCircuitGate, packaged as \
    encGCircuit), seeking a polynomially bounded encList encRat encoding of a rational \
    1 / K^3-approximate solution to Figure 2's constraints (SatGate, IsApproxSolution), where \
    GCircuitCode.WellFormed enforces 4 <= K, distinct gate outputs, in1 != in2 on binary gates, \
    and in2 != out on sub (avoiding Figure 3's Class L subtraction column collision). \
    Deviations and implementation choices relative to CDT Section 8: (1) dim = 0 boundary: CDT \
    Section 8 assumes n >= 1, whereas BrouwerF1Instance allows inst.dim = 0; \
    compileBrouwerToGCircuit maps inst.dim = 0 to the trivial well-formed empty circuit \
    ⟨4, []⟩, and decodeBrouwerFromGCircuit evaluates inst.circuit on [] and returns [true] if \
    the output is empty (valid 1-point panchromatic simplex) and [false] otherwise (Definition \
    4.4 format violation). (2) Parameter choices for d = inst.dim >= 1: instead of CDT's n^3 \
    samples (which requires large n for Lemma 8.9's margin) and K = 2^(6m) with \
    2^m >= Size[C] > n, compileBrouwerToGCircuit chooses H = HOf inst = (max d 8)^3 (ensuring \
    512 <= H and 2 * d^2 + 5 * d < H uniformly for all d >= 1 without small-d padding) and \
    K = KOf inst = usedNodes d H gLen + 100 * H (where gLen = inst.circuit.1.length and \
    usedNodes d H gLen = 5 + H + 12 * (d * H) + H * gLen + 2 * d), ensuring usedNodes <= K and \
    100 * H <= K with polynomial node count and 100 * H unused slack nodes. (3) Circuit layout \
    and decoding: five shared global constant nodes 0..4 hold 0, 1/K, 1/(2K), 1/(4K), 1/(8K), \
    letting each ExtractBits block use 7 gates instead of duplicating Figure 10's copy and \
    threshold constants; self-input Boolean and/or gates (u = w) compile to G_and(u, oneNode) \
    to satisfy in1 != in2; out-of-range Boolean wire references default to zeroNode; and \
    decodeBrouwerFromGCircuit scans well-positioned samples (|8 * K * x[v] - t| > 80 / K^2 for \
    t in [0, 7]) to emit a false-tagged Definition 4.4 violation witness if any fails \
    IsValidAt, or otherwise a true-tagged panchromatic simplex guaranteed by Lemmas 8.5-8.10. \
    (4) Witness existence on searchDomain Poly3GCircuit is proved for every well-formed \
    GCircuitCode via Brouwer's fixed-point theorem on [0, 1]^K (exists_isFixedPt_cube) and \
    dyadic grid rounding (IsApproxSolutionWith.poly3GCircuit_roundGrid). Covers only the \
    BrouwerF1-to-Poly3GCircuit reduction (PPAD-hardness of BrouwerF1 is registered separately \
    as brouwer-f1-3-ppad-hard; reductions from Poly3GCircuit to Bimatrix remain separate). \
    Uses only standard Lean axioms (propext, Classical.choice, Quot.sound)."
