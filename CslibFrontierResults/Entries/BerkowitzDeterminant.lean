/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.UniformNC.BerkowitzDeterminant

/-!
# Berkowitz (1984) division-free integer determinant in `L`-uniform `NC²` and `NL`-hardness
-/

register_result "berkowitz-determinant-logspace-uniform-nc2" where
  title := "Berkowitz: division-free Toeplitz characteristic polynomial over commutative rings \
    and integer determinant decision languages in L-uniform NC² and DSPACE((log₂ n)²)"
  topic := "circuit complexity"
  sources := [
    { paper := Berkowitz1984,
      theorem := "Section 3, Claims 1–2, equation (*), and Theorem 5 (Toeplitz characteristic \
        polynomial product and logspace-uniform O(log² n)-depth determinant)",
      locator := "Information Processing Letters 18(3):147–150 (30 March 1984), Abstract p. 147, \
        §3 pp. 148–150" },
    { paper := Borodin1977,
      theorem := "Section 3, Lemma 1 and Theorem 4 (uniform depth-S(n) circuits lie in \
        DSPACE(S(n)))",
      locator := "SIAM J. Comput. 6(4):733–744 (December 1977), §3 p. 738" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.Berkowitz.berkowitz_prod_apply_zero,
    Cslib.Circuits.Boolean.Berkowitz.berkowitz_prod_eq_charpoly,
    Cslib.Circuits.Boolean.Berkowitz.boolMatDetZero_mem_LogspaceUniformNC_two,
    Cslib.Circuits.Boolean.Berkowitz.boolMatDetOdd_mem_LogspaceUniformNC_two,
    Cslib.Circuits.Boolean.Berkowitz.signedMatDetZero_mem_LogspaceUniformNC_two,
    Cslib.Circuits.Boolean.Berkowitz.signedMatDetNonneg_mem_LogspaceUniformNC_two,
    Cslib.Circuits.Boolean.Berkowitz.intMatDetZero_mem_LogspaceUniformNC_two,
    Cslib.Circuits.Boolean.Berkowitz.intMatDetNonneg_mem_LogspaceUniformNC_two,
    Cslib.Circuits.Boolean.Berkowitz.intMatDetZero_mem_DSPACE_log2_sq
  ]
  corollaries := [
    Cslib.Circuits.Boolean.Berkowitz.eval_berkowitzDetCircuit_eq,
    Cslib.Circuits.Boolean.Berkowitz.depth_berkowitzDetCircuit_le
  ]
  review := .recorded
  reviewNote := "Primary open-access PDFs for Berkowitz1984 (IPL 18(3):147–150, UWaterloo copy, \
    SHA-256 c7522d07) and Borodin1977 (SIAM J. Comput. 6(4):733–744, UToronto copy, SHA-256 \
    aa959119) inspected by author for locator recording; awaits independent non-author source \
    check."
  scope := "Over any commutative ring [CommRing K] and n : ℕ, berkowitz_prod_apply_zero and \
    berkowitz_prod_eq_charpoly prove that column 0 of ∏_{k < n} berkowitzMatrix A k equals the \
    descending coefficients of A.charpoly and that its (n, 0) entry equals (-1)^n * A.det. Using \
    exact two's-complement ZMod (2 ^ detWordWidth n b) arithmetic without division or primes, all \
    six single-output Boolean/signed/integer determinant decision languages (boolMatDetZero, \
    boolMatDetOdd, signedMatDetZero b, signedMatDetNonneg b, intMatDetZero, intMatDetNonneg) are \
    proved to lie in LogspaceUniformNC 2 (fan-in-2 De Morgan circuits, polynomial size, \
    O((log₂ n)²) depth, logspace generator), and intMatDetZero lies in DSPACE encBits (fun n => \
    Nat.log2 n ^ 2) via Borodin Theorem 4. Deviations from Berkowitz1984: the paper constructs \
    arithmetic circuits of size O(n^3.496) and depth O(log² n) for the characteristic polynomial, \
    determinant, and adjoint using fast matrix multiplication; Lean proves the algebraic Toeplitz \
    identity over arbitrary commutative rings and L-uniform NC² Boolean circuits for the six \
    integer decision languages without the n^3.496 matrix-multiplication exponent or adjoint \
    circuit, and multi-output berkowitzDetCircuit proves exact evaluation and O((log(n + b + 2))²) \
    depth only (no separate size or L-uniformity theorem for the multi-output circuit)."

register_result "integer-determinant-singularity-nl-hard" where
  title := "Integer matrix singularity is NL-hard under deterministic logspace many-one reductions"
  topic := "space complexity"
  sources := [
    { paper := AllenderOgihara1996,
      theorem := "Section 1 Theorem 1 and Section 5 Theorem 14 (NL ⊆ C=L via logspace many-one \
        reduction to singular integer matrices)",
      locator := "RAIRO - Theoretical Informatics and Applications 30(1):1–21 (1996), NUMDAM PDF \
        (ITA_1996__30_1_1_0.pdf), §1 Thm. 1 p. 2 (PDF p. 3), §5 Thm. 14 & remark p. 12 \
        (PDF p. 13)" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.Berkowitz.STCON_compl_logSpaceReducible_intMatDetZero,
    Cslib.Circuits.Boolean.Berkowitz.logSpaceReducible_intMatDetZero_of_mem_NL
  ]
  corollaries := [
    Cslib.Circuits.Boolean.Berkowitz.det_stconToDetMatrix_eq,
    Cslib.Circuits.Boolean.Berkowitz.det_stconToDetMatrix_eq_zero_iff
  ]
  review := .recorded
  reviewNote := "Official NUMDAM PDF for AllenderOgihara1996 (ITA_1996__30_1_1_0.pdf, SHA-256 \
    087687af) inspected by author for locator recording; textbook reference Sipser2013 is \
    paywalled and omitted from sources; awaits independent non-author source check."
  scope := "Proves STCONᶜ ≤_L intMatDetZero and hence LogSpaceReducible enc encBits A \
    intMatDetZero for every A ∈ NL enc via the N × N (N = I.n ^ 2) rank-1 layered-DAG cofactor \
    matrix stconToDetMatrix I with entries in {-1, 0, 1} whose determinant equals the number of \
    directed walks from (0, s) to (n - 1, t), composed with STCON.compl_logSpaceComplete \
    (NL = coNL, Immerman 1988 / Szelepcsényi 1987; Sipser 2013 Theorem 8.25, paywalled). Only the \
    NL-hardness consequence of AllenderOgihara1996 Theorem 14 is formalized here; full \
    C=L-completeness of singular integer matrices and GapL-completeness of the determinant \
    function remain outside this module."
