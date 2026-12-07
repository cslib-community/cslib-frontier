/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Mod3Tseitin
import CslibFrontier.Logics.Propositional.Frege.BoundedDepthCountTwo
import CslibFrontier.Logics.Propositional.Frege.BoundedDepthTseitin
import CslibFrontier.Logics.Propositional.Resolution.ResLin
import CslibFrontier.Logics.Propositional.StabbingPlanes
import CslibFrontier.Logics.Propositional.StabbingPlanes.LowerBounds

/-!
# Collected results: Mod₃-Tseitin, bounded-depth Frege, Res(lin), and Stabbing Planes
-/

register_result "mod3-tseitin-nullstellensatz-degree" where
  title := "Mod₃-Tseitin static Nullstellensatz degree lower bound and field-independent hard \
    constant-width CNFs"
  topic := "proof complexity"
  sources := [
    { paper := BussGrigorievImpagliazzoPitassi2001,
      theorem := "Theorem 10, Corollary 21, and Lemmas 1–2",
      locator := "Author JCSS final manuscript (journalfinal.pdf), §2 pp. 5–6, §3 p. 7, \
        §6 p. 14, §7 p. 19" },
    { paper := Grigoriev1998, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Logic.PL.Tseitin.minBalancedCut_le_of_mod3Tseitin_ns_refutableInDegree,
    Cslib.Logic.PL.CNF.exists_forall_univ_ns_refutableInDegree_le
  ]
  review := .recorded
  scope := "2-bit Mod₃-Tseitin CNFs (CNF.mod3TseitinFormula) on connected finite multigraphs with \
    |V| ≥ 2: over every field K with (3 : K) ≠ 0 (including 𝔽₂), every static Nullstellensatz \
    refutation (NS.RefutableInDegree) with Boolean axioms has degree at least \
    Multigraph.minBalancedCut ends. Formalizes the static Nullstellensatz lower bound for mod-3 \
    Tseitin (whereas BGIP 2001 proves dynamic Polynomial Calculus for mod-p Tseitin and Grigoriev \
    1998 proves mod-2 Nullstellensatz; no char-3 upper bound is formalized here). Combining mod-2 \
    and mod-3 Tseitin on a 120-regular expander via a selector bit yields linear-size CNFs of \
    width ≤ 241 requiring static Nullstellensatz degree Ω(m) simultaneously over every field K."

register_result "bounded-depth-frege-count-two" where
  title := "Ajtai / BIKPP exponential AC⁰-Frege lower bound and Frege separation on Count₂"
  topic := "proof complexity"
  sources := [
    { paper := Ajtai1990, theorem := unverified, locator := unverified },
    { paper := BeameEtAl1996, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Logic.PL.CountTwo.exists_extension_canonTree_height_lt,
    Cslib.Logic.PL.CountTwo.DMFrege.two_pow_le_proofSize_of_countTwo_refutation,
    Cslib.Logic.PL.Frege.two_pow_le_symbolSize_of_countTwo_refutation,
    Cslib.Logic.PL.Frege.exists_isProof_symbolSize_countTwo,
    Cslib.Logic.PL.Frege.not_exists_polynomiallyBounded_bdFrege_simulates_countTwo
  ]
  review := .recorded
  scope := "Odd-set mod-2 counting principle Count₂(2n + 1) (CNF.countTwo): proves the \
    graph-matching switching lemma (exists_extension_canonTree_height_lt), stretched-exponential \
    lower bounds 2^(⌊n^(1 / (2 * 4^d))⌋ / 256) on both unbounded-fan-in DMFrege and \
    bounded-alternation-depth Hilbert Frege proof size (Formula.altDepth ≤ d), polynomial-size \
    ordinary Frege refutations via balanced masked XOR trees, and the unconditional \
    non-simulation AC⁰-Frege <_{exp} Frege. Paywalled/print-only sources remain unverified."

register_result "bounded-depth-frege-grid-tseitin" where
  title := "Ben-Sasson exponential AC⁰-Frege lower bounds and Frege separation on 3-CNF and 4-CNF \
    grid Tseitin"
  topic := "proof complexity"
  sources := [
    { paper := BenSasson2002, theorem := unverified, locator := unverified },
    { paper := BeameEtAl1996, theorem := unverified, locator := unverified },
    { paper := Tseitin1983, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Logic.PL.Tseitin.two_pow_le_proofSize_of_gridTseitin_dmFrege_refutation,
    Cslib.Logic.PL.Tseitin.two_pow_le_proofSize_of_grid3Tseitin_dmFrege_refutation,
    Cslib.Logic.PL.Frege.exists_two_pow_le_symbolSize_of_gridTseitin_refutation,
    Cslib.Logic.PL.Frege.exists_two_pow_le_symbolSize_of_grid3Tseitin_refutation,
    Cslib.Logic.PL.Frege.not_exists_polynomiallyBounded_bdFrege_simulates_gridTseitin,
    Cslib.Logic.PL.Frege.not_exists_polynomiallyBounded_bdFrege_simulates_grid3Tseitin
  ]
  review := .recorded
  scope := "Bounded-width Tseitin CNFs on the odd (2n + 1) × (2n + 1) 2D grid (4-CNF, \
    gridTseitinCNF) and its degree-3 vertex-split grid (3-CNF, grid3TseitinCNF): depth-1 \
    diagonal L-routing reduction from Count₂(2n + 1) yields stretched-exponential lower bounds \
    with exponent 1 / (2 * 4^(d + O(1))) in DMFrege and Hilbert Frege, paired with polynomial \
    ordinary Frege refutations for the 3-CNF and 4-CNF AC⁰-Frege <_{exp} Frege separations. \
    Håstad's sharper 1/d exponent via multi-switching is not formalized here; paywalled/print-only \
    sources remain unverified."

register_result "res-lin-tseitin-and-separations" where
  title := "Res(lin_R) simulation of Resolution, polynomial Res(⊕) Tseitin refutations, and \
    separations"
  topic := "proof complexity"
  sources := [
    { paper := RazTzameret2008,
      theorem := "Definition 3.1, Proposition 1, and Theorem 19",
      locator := "arXiv:0708.1529, §3 pp. 9–10, §6.2 p. 22" },
    { paper := PartTzameret2020,
      theorem := "Definition 5, Proposition 6, and Theorem 16",
      locator := "LIPIcs ITCS 2020 vol. 151, §3 pp. 19:13–19:14, 19:19" },
    { paper := ItsyksonSokolov2020, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Logic.PL.ResLin.toResLin_of_resolution,
    Cslib.Logic.PL.ResLin.refutableInSize_resXor_tseitin,
    Cslib.Logic.PL.ResLin.not_exists_polynomiallyBounded_resolution_simulates_resXor,
    Cslib.Logic.PL.ResLin.not_exists_polynomiallyBounded_bdFrege_simulates_resXor_3cnf
  ]
  review := .recorded
  scope := "Full contraction-enabled DAG-like Res(lin_R) with syntactic weakening over an \
    arbitrary commutative ring R (and Res(⊕) at R = ZMod 2), measured by clause line count on \
    the upper-bound side: simulates Resolution linearly, refutes odd-charge Tseitin CNFs of max \
    degree Δ in |V| * (7 * 2^Δ + 2) + 2 lines (every constructed clause has bounded width and \
    polynomial bit-size over ZMod 2, so polynomial line count implies polynomial bit-size), and \
    unconditionally separates Res(⊕) from both Resolution (on expanders) and bounded-depth \
    Hilbert AC⁰-Frege (on 3-CNF grid3TseitinCNF)."

register_result "res-lin-subset-sum-bit-size" where
  title := "Exponential DAG Res(lin_ℚ) Cook–Reckhow bit-size lower bound for Binary Value \
    Principle and CP ≰ Res(lin_ℚ)"
  topic := "proof complexity"
  sources := [
    { paper := PartTzameret2020,
      theorem := "Theorem 21 (cf. Theorem 18, Lemmas 19–20)",
      locator := "LIPIcs ITCS 2020 vol. 151, §4 pp. 19:20–19:22 \
        (arXiv:1806.09383 Theorem 23 p. 23)" }
  ]
  theorems := [
    Cslib.Logic.PL.ResLin.two_pow_le_bitSize_sq_bvp,
    Cslib.Logic.PL.ResLin.refutableInBitSize_bvp,
    Cslib.Logic.PL.ResLin.not_exists_polynomiallyBounded_simulates_cuttingPlanes_bvp
  ]
  review := .recorded
  scope := "Standard Cook–Reckhow binary proof size (proofBitSize) for full contraction-enabled \
    DAG-like Res(lin_ℚ) refuting BVP_0(n): 1 + ∑_{i=0}^{n-1} 2^i x_i = 0. Proves \
    2^(n - 1) ≤ 24 * (proofBitSize ls)^2 for all n ≥ 2 via an elementary mod-p Cramer-pivot / \
    Hadamard bit-length argument (using weights 2^0, …, 2^{n-1}), paired with an O(n^3)-bit \
    Cutting Planes refutation yielding CP ≰ Res(lin_ℚ) in bit-size. Note that Part–Tzameret \
    Theorem 21 proves the stronger clause-count bound 2^((1 - 0.5 log₂ 3) n) on \
    1 + 2 x_1 + … + 2^n x_n = 0 via Lemma 19 (|I(g)| · |K(g)| ≤ 3^n) and fat-clause translation \
    (Theorem 18), whereas this proof depends on coefficient bit-lengths."

register_result "stabbing-planes-tseitin-quasipoly" where
  title := "Stabbing Planes: simulation of Cutting Planes/Resolution and quasipolynomial Tseitin \
    refutations"
  topic := "proof complexity"
  sources := [
    { paper := BeameEtAl2018StabbingPlanes,
      theorem := "Definition 3, Theorem 6, and Theorem 12",
      locator := "LIPIcs ITCS 2018 vol. 94, §2 p. 10:6, §3 p. 10:9, §4 p. 10:11" }
  ]
  theorems := [
    Cslib.Logic.PL.StabbingPlanes.of_cuttingPlanes,
    Cslib.Logic.PL.StabbingPlanes.of_resolution,
    Cslib.Logic.PL.StabbingPlanes.exists_tseitin_quasipoly,
    Cslib.Logic.PL.StabbingPlanes.exists_tseitinExpander_sp_quasipoly_vs_pc_and_res
  ]
  review := .recorded
  scope := "Stabbing Planes binary decision trees (StabbingPlanes.Tree) with full multi-clause \
    integer [0, 1]^V-Farkas leaf infeasibility certificates (FarkasCert): linearly simulates \
    Cutting Planes and polynomially simulates Resolution, refutes odd-charge Tseitin CNFs on \
    arbitrary finite multigraphs with unit coefficients (maxCoeff ≤ 1) in quasipolynomial size \
    and O(log² |V|) depth, and separates unit-coefficient quasipolynomial SP from linear PC \
    degree and exponential Resolution size on expanders."

register_result "stabbing-planes-communication-depth-lb" where
  title := "Stabbing Planes communication extraction and lifted Tseitin bounded-coefficient depth \
    lower bounds"
  topic := "proof complexity"
  sources := [
    { paper := BeameEtAl2018StabbingPlanes,
      theorem := "Definitions 15–16, Lemma 17, and Theorem 21",
      locator := "LIPIcs ITCS 2018 vol. 94, §5.1 p. 10:13, §5.2 p. 10:16 \
        (arXiv:1710.03219 §6 pp. 20–22)" }
  ]
  theorems := [
    Cslib.Logic.PL.StabbingPlanes.exists_realProtocol_of_tree,
    Cslib.Logic.PL.StabbingPlanes.exists_protocol_of_tree,
    Cslib.Logic.PL.StabbingPlanes.ecomplexity_searchCNF_le,
    Cslib.Logic.PL.StabbingPlanes.boundedCoeff_spDepth_lowerBound_of_decisionTree_search,
    Cslib.Logic.PL.StabbingPlanes.exists_liftedTseitin_boundedCoeff_spDepth_lb
  ]
  review := .recorded
  scope := "Two-party communication extraction for multi-clause-leaf Stabbing Planes trees: \
    compiles any tree to a RealProtocol of depth ≤ T.depth + ⌈log₂ |φ|⌉ (unrestricted, matching \
    ITCS 2018 Lemma 17) and compiles trees with internal maxCoeff ≤ W and leaf maxLeafMul ≤ M \
    to deterministic Protocols solving SearchCNF φ. Inner-product gadget lifting of expander \
    Tseitin CNFs (liftCNF, poly(n) clauses of width O(log n) rather than constant-width \
    Tseitin ∘ VER^n) yields Ω(n) SP depth lower bounds when W = poly(n) and M = 2^o(n / log n); \
    unrestricted SP rank/size lower bounds remain open."
